module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fouad Maouche, "An hybrid
   deterministic-stochastic iterative procedure to solve the heat equation", arXiv:2210.02536 (v1),
   https://arxiv.org/abs/2210.02536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Crank–Nicolson Discretization and Robbins–Monro Iteration for the 1-D Heat Equation

This module formalizes Section 1 (`Methodology`) and the unrolled error recursion of Section 2
from Fouad Maouche, *An hybrid deterministic-stochastic iterative procedure to solve the heat
equation* (`arXiv:2210.02536v1`):

1. **1-D heat equation PDE operator (Eq. (1), `articlef.tex:96-104`)**:
   $\partial_t u(x,t) - D \partial_x^2 u(x,t) = 0$
   with initial condition $u(x,0) = f(x)$ and classical differentiability in $t$ and twice in $x$.
2. **Crank–Nicolson finite-difference stencil and reduced tridiagonal system (Eqs. (2)–(3),
   `articlef.tex:220, 286`)**: equivalence between the second-order Crank–Nicolson difference
   equations with mesh ratio $a = D\,\Delta t / \Delta x^2$ and the $(N - 1) \times (N - 1)$
   symmetric tridiagonal system $A_{m+1} u_{m+1} + r_{m+1} = B_m u_m + w_m \iff
   A_{m+1} u_{m+1} = B_m u_m + w_m - r_{m+1}$.
3. **Coercivity and spectral abscissa lower bound of $A_{m+1}$**: for every $a \ge 0$, the
   Crank–Nicolson left-hand side operator satisfies $\langle v, A_{m+1} v \rangle \ge 2 \|v\|^2$
   and $\mathrm{Re}(z) \ge 2 > 0$ for every $z \in \sigma_{\mathbb{C}}((A_{m+1})_{\mathbb{C}})$.
4. **Robbins–Monro stochastic iteration (Eq. (4), `articlef.tex:294-308`) and unrolled error
   decomposition (Eq. (6), `articlef.tex:345-349`)**:
   $X_{(k+1)} - X_{(ex)} = \prod_{i=1}^k (I - i^{-1} A)(X_{(1)} - X_{(ex)}) +
   \sum_{i=1}^k \prod_{j=i+1}^k (I - j^{-1} A) i^{-1} \xi_{(i)}$.

## Main declarations

- `Papers.arxiv_2210_02536.heatEquationResidual` and
  `Papers.arxiv_2210_02536.IsHeatEquationSolution`: the 1-D heat equation initial-value problem
  (Eq. (1), `articlef.tex:96-104`).
- `Papers.arxiv_2210_02536.crankNicolsonRatio`,
  `Papers.arxiv_2210_02536.crankNicolsonStencilResidual`, and
  `Papers.arxiv_2210_02536.crankNicolsonStencilResidual_eq_zero_iff`: Crank–Nicolson difference
  stencil and algebraic equivalence with the tridiagonal recurrence.
- `Papers.arxiv_2210_02536.crankNicolsonLHS` and `Papers.arxiv_2210_02536.crankNicolsonRHS`:
  bounded linear operators $A_{m+1}$ and $B_m$ on `EuclideanSpace ℝ (Fin M)`.
- `Papers.arxiv_2210_02536.crankNicolson_matrix_system_iff_stencil`: exact equivalence between
  the reduced matrix system (Eqs. (2)–(3)) and the interior finite-difference equations.
- `Papers.arxiv_2210_02536.crankNicolsonLHS_complexify_spectralAbscissa_ge_two`: proof that
  every $z \in \sigma_{\mathbb{C}}((A_{m+1})_{\mathbb{C}})$ satisfies $2 \le \mathrm{Re}(z)$ for
  $a \ge 0$.
- `Papers.arxiv_2210_02536.robbinsMonroSeq` and
  `Papers.arxiv_2210_02536.robbinsMonroSeq_sub_exact`: Robbins–Monro iteration (Eq. (4)) and
  unrolled error expansion (Eq. (6)).

## Source correspondence

Corresponds to `articlef.tex` (`arXiv:2210.02536v1`):
- Introduction Eq. (1) (`articlef.tex:94-104`): `heatEquationResidual`, `IsHeatEquationSolution`.
- Section 1 `Methodology` (`articlef.tex:145-288`, Eq. (3)): `crankNicolsonRatio`,
  `crankNicolsonStencilResidual`, `crankNicolsonLHS`, `crankNicolsonRHS`,
  `crankNicolson_matrix_system_iff_stencil`,
  `crankNicolsonLHS_complexify_spectralAbscissa_ge_two`.
- Section 1 Eq. (4) (`articlef.tex:294-308`) and Section 2 Eq. (6) (`articlef.tex:345-352`):
  `robbinsMonroStep`, `robbinsMonroSeq`, `robbinsMonroSeq_sub_exact`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Corollary 1 Eq. (23) and tacit
hypotheses).
-/

public section

open Filter Topology

namespace Papers.arxiv_2210_02536

/-! ### 1. 1-D Heat Equation PDE Operator (Eq. (1)) -/

section HeatPDE

/-- Differential residual $\partial_t u(x,t) - D \partial_x^2 u(x,t)$ of the 1-D heat equation
with thermal diffusivity $D \in \mathbb{R}$. -/
noncomputable def heatEquationResidual (D : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - D * deriv (deriv (fun y ↦ u y t)) x

theorem heatEquationResidual_def (D : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    heatEquationResidual D u x t =
      deriv (fun s ↦ u x s) t - D * deriv (deriv (fun y ↦ u y t)) x := by
  rfl

/-- Classical solution predicate for the 1-D heat equation initial-value problem (Eq. (1),
`articlef.tex:96-104`): $u$ is differentiable in $t$ and twice differentiable in $x$ on
$I \times (0, \infty)$, $\partial_t u(x,t) - D \partial_x^2 u(x,t) = 0$ on $I \times (0, \infty)$,
and $u(x,0) = f(x)$. -/
def IsHeatEquationSolution (I : Set ℝ) (D : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ I, ∀ t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      heatEquationResidual D u x t = 0) ∧
    (∀ x ∈ I, u x 0 = f x)

theorem isHeatEquationSolution_iff (I : Set ℝ) (D : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsHeatEquationSolution I D f u ↔
      (∀ x ∈ I, ∀ t : ℝ, 0 < t →
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          heatEquationResidual D u x t = 0) ∧
        (∀ x ∈ I, u x 0 = f x) := by
  rfl

end HeatPDE

/-! ### 2. Crank–Nicolson Finite-Difference Discretization (Eqs. (2)–(3)) -/

section CrankNicolsonDiscretization

/-- Dimensionless Crank–Nicolson parabolic mesh ratio $a = D\,\Delta t / \Delta x^2$. -/
noncomputable def crankNicolsonRatio (D dt dx : ℝ) : ℝ :=
  D * dt / dx ^ 2

theorem crankNicolsonRatio_def (D dt dx : ℝ) :
    crankNicolsonRatio D dt dx = D * dt / dx ^ 2 := by
  rfl

theorem crankNicolsonRatio_nonneg {D dt dx : ℝ} (hD : 0 ≤ D) (hdt : 0 ≤ dt) :
    0 ≤ crankNicolsonRatio D dt dx := by
  dsimp [crankNicolsonRatio]
  positivity

/-- Crank–Nicolson finite-difference residual centered at $(x_n, t_{m + 1/2})$:
$$\frac{u_{n,m+1} - u_{n,m}}{\Delta t} - \frac{D}{2}
  \frac{u_{n+1,m+1} - 2 u_{n,m+1} + u_{n-1,m+1} +
    u_{n+1,m} - 2 u_{n,m} + u_{n-1,m}}{\Delta x^2}.$$ -/
noncomputable def crankNicolsonStencilResidual
    (D dt dx : ℝ) (u : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  (u n (m + 1) - u n m) / dt -
    (D / 2) * ((u (n + 1) (m + 1) - 2 * u n (m + 1) + u (n - 1) (m + 1) +
      u (n + 1) m - 2 * u n m + u (n - 1) m) / dx ^ 2)

/-- Vanishing of the Crank–Nicolson finite-difference residual at interior node $n \ge 1$ is
equivalent to the tridiagonal stencil identity
$$a u_{n-1,m} + (2 - 2a) u_{n,m} + a u_{n+1,m} =
  -a u_{n-1,m+1} + (2 + 2a) u_{n,m+1} - a u_{n+1,m+1}$$
with $a = D\,\Delta t / \Delta x^2$. -/
theorem crankNicolsonStencilResidual_eq_zero_iff
    {D dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (u : ℕ → ℕ → ℝ) (n m : ℕ) :
    crankNicolsonStencilResidual D dt dx u n m = 0 ↔
      let a := crankNicolsonRatio D dt dx
      a * u (n - 1) m + (2 - 2 * a) * u n m + a * u (n + 1) m =
        -a * u (n - 1) (m + 1) + (2 + 2 * a) * u n (m + 1) - a * u (n + 1) (m + 1) := by
  dsimp only [crankNicolsonStencilResidual, crankNicolsonRatio]
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  constructor
  · intro h
    have hmul : (2 * dt) * ((u n (m + 1) - u n m) / dt -
        (D / 2) * ((u (n + 1) (m + 1) - 2 * u n (m + 1) + u (n - 1) (m + 1) +
          u (n + 1) m - 2 * u n m + u (n - 1) m) / dx ^ 2)) = 0 := by
      rw [h, mul_zero]
    field_simp [hdt, hdx2] at hmul ⊢
    linarith
  · intro h
    have hmul : (2 * dt) * ((u n (m + 1) - u n m) / dt -
        (D / 2) * ((u (n + 1) (m + 1) - 2 * u n (m + 1) + u (n - 1) (m + 1) +
          u (n + 1) m - 2 * u n m + u (n - 1) m) / dx ^ 2)) = 0 := by
      field_simp [hdt, hdx2] at h ⊢
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hdt)

/-- Symmetric tridiagonal Crank–Nicolson left-hand side matrix $A_{m+1} \in \mathbb{R}^{M \times M}$
with diagonal entries $2 + 2a$ and sub- and super-diagonal entries $-a$. -/
def crankNicolsonLHSMatrix (M : ℕ) (a : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2 + 2 * a
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -a
    else 0

/-- Symmetric tridiagonal Crank–Nicolson right-hand side matrix $B_m \in \mathbb{R}^{M \times M}$
with diagonal entries $2 - 2a$ and sub- and super-diagonal entries $a$. -/
def crankNicolsonRHSMatrix (M : ℕ) (a : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2 - 2 * a
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then a
    else 0

/-- Crank–Nicolson left-hand side operator $A_{m+1}$ on $\mathbb{R}^M$
(`EuclideanSpace ℝ (Fin M)`). -/
noncomputable def crankNicolsonLHS (M : ℕ) (a : ℝ) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (crankNicolsonLHSMatrix M a))

/-- Crank–Nicolson right-hand side operator $B_m$ on $\mathbb{R}^M$
(`EuclideanSpace ℝ (Fin M)`). -/
noncomputable def crankNicolsonRHS (M : ℕ) (a : ℝ) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (crankNicolsonRHSMatrix M a))

/-- Left-hand side boundary contribution vector $r_{m+1} \in \mathbb{R}^M$ carrying the Dirichlet
boundary terms $-a u_{0,m+1}$ and $-a u_{N,m+1}$ (`N = M + 1`). -/
noncomputable def crankNicolsonBoundaryLHS (M : ℕ) (a uLeft uRight : ℝ) :
    EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦
    (if i.1 = 0 then -a * uLeft else 0) + (if i.1 + 1 = M then -a * uRight else 0)

/-- Right-hand side boundary contribution vector $w_m \in \mathbb{R}^M$ carrying the Dirichlet
boundary terms $a u_{0,m}$ and $a u_{N,m}$ (`N = M + 1`). -/
noncomputable def crankNicolsonBoundaryRHS (M : ℕ) (a uLeftPrev uRightPrev : ℝ) :
    EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦
    (if i.1 = 0 then a * uLeftPrev else 0) + (if i.1 + 1 = M then a * uRightPrev else 0)

private lemma tridiag_mulVec_apply {M : ℕ} (d e : ℝ) (v : Fin M → ℝ) (i : Fin M) :
    (Matrix.of fun r c : Fin M ↦
        if r = c then d else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then e else 0).mulVec v i =
      (if h : 0 < i.1 then e * v ⟨i.1 - 1, by omega⟩ else 0) +
        d * v i +
        (if h : i.1 + 1 < M then e * v ⟨i.1 + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  let f : Fin M → ℝ := fun j ↦
    (if i = j then d else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then e else 0) * v j
  have hsum_i : ∑ j : Fin M, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
  have hfi : f i = d * v i := by simp [f]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, f j =
        (if h : 0 < i.1 then e * v ⟨i.1 - 1, by omega⟩ else 0) +
          (if h : i.1 + 1 < M then e * v ⟨i.1 + 1, h⟩ else 0) := by
    by_cases h0 : 0 < i.1
    · let jm : Fin M := ⟨i.1 - 1, by omega⟩
      have hjm_mem : jm ∈ Finset.univ.erase i := by
        rw [Finset.mem_erase]
        refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
        have := congr_arg Fin.val h; dsimp [jm] at this; omega
      have hjm_val : f jm = e * v jm := by
        have hne : i ≠ jm := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [jm] at this; omega
        have hcond : i.1 + 1 = jm.1 ∨ jm.1 + 1 = i.1 := Or.inr (by dsimp [jm]; omega)
        simp [f, hne, hcond]
      rw [← Finset.add_sum_erase _ f hjm_mem, hjm_val]
      simp only [h0, ↓reduceDIte]
      congr 1
      by_cases h1 : i.1 + 1 < M
      · let jp : Fin M := ⟨i.1 + 1, h1⟩
        have hjp_mem : jp ∈ (Finset.univ.erase i).erase jm := by
          rw [Finset.mem_erase, Finset.mem_erase]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_, Finset.mem_univ _⟩
          · have := congr_arg Fin.val h; dsimp [jp, jm] at this; omega
          · have := congr_arg Fin.val h; dsimp [jp] at this; omega
        have hjp_val : f jp = e * v jp := by
          have hne : i ≠ jp := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [jp] at this; omega
          have hcond : i.1 + 1 = jp.1 ∨ jp.1 + 1 = i.1 := Or.inl (by dsimp [jp])
          simp [f, hne, hcond]
        rw [← Finset.add_sum_erase _ f hjp_mem, hjp_val]
        simp only [h1, ↓reduceDIte]
        have hzero : ∑ j ∈ ((Finset.univ.erase i).erase jm).erase jp, f j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
          rcases hj with ⟨hjp', hjm', hi', _⟩
          have hne_i : i ≠ j := Ne.symm hi'
          have hnotcond : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
            rintro (hc | hc)
            · exact hjp' (Fin.ext (by dsimp [jp]; omega))
            · exact hjm' (Fin.ext (by dsimp [jm]; omega))
          simp [f, hne_i, hnotcond]
        rw [hzero, add_zero]
      · simp only [h1, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rcases hj with ⟨hjm', hi', _⟩
        have hne_i : i ≠ j := Ne.symm hi'
        have hnotcond : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
          rintro (hc | hc)
          · omega
          · exact hjm' (Fin.ext (by dsimp [jm]; omega))
        simp [f, hne_i, hnotcond]
    · simp only [h0, ↓reduceDIte, zero_add]
      by_cases h1 : i.1 + 1 < M
      · let jp : Fin M := ⟨i.1 + 1, h1⟩
        have hjp_mem : jp ∈ Finset.univ.erase i := by
          rw [Finset.mem_erase]
          refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
          have := congr_arg Fin.val h; dsimp [jp] at this; omega
        have hjp_val : f jp = e * v jp := by
          have hne : i ≠ jp := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [jp] at this; omega
          have hcond : i.1 + 1 = jp.1 ∨ jp.1 + 1 = i.1 := Or.inl (by dsimp [jp])
          simp [f, hne, hcond]
        rw [← Finset.add_sum_erase _ f hjp_mem, hjp_val]
        simp only [h1, ↓reduceDIte]
        have hzero : ∑ j ∈ (Finset.univ.erase i).erase jp, f j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          rcases hj with ⟨hjp', hi', _⟩
          have hne_i : i ≠ j := Ne.symm hi'
          have hnotcond : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
            rintro (hc | hc)
            · exact hjp' (Fin.ext (by dsimp [jp]; omega))
            · omega
          simp [f, hne_i, hnotcond]
        rw [hzero, add_zero]
      · simp only [h1, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase] at hj
        have hne_i : i ≠ j := Ne.symm hj.1
        have hnotcond : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
          rintro (hc | hc) <;> omega
        simp [f, hne_i, hnotcond]
  rw [hsum_i, hfi, hrest]
  ring

@[simp]
theorem crankNicolsonLHS_apply (M : ℕ) (a : ℝ) (v : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    crankNicolsonLHS M a v i =
      (if h : 0 < i.1 then -a * v ⟨i.1 - 1, by omega⟩ else 0) +
        (2 + 2 * a) * v i +
        (if h : i.1 + 1 < M then -a * v ⟨i.1 + 1, h⟩ else 0) :=
  tridiag_mulVec_apply (2 + 2 * a) (-a) (WithLp.equiv 2 (Fin M → ℝ) v) i

@[simp]
theorem crankNicolsonRHS_apply (M : ℕ) (a : ℝ) (v : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    crankNicolsonRHS M a v i =
      (if h : 0 < i.1 then a * v ⟨i.1 - 1, by omega⟩ else 0) +
        (2 - 2 * a) * v i +
        (if h : i.1 + 1 < M then a * v ⟨i.1 + 1, h⟩ else 0) :=
  tridiag_mulVec_apply (2 - 2 * a) a (WithLp.equiv 2 (Fin M → ℝ) v) i

@[simp]
theorem crankNicolsonBoundaryLHS_apply (M : ℕ) (a uLeft uRight : ℝ) (i : Fin M) :
    crankNicolsonBoundaryLHS M a uLeft uRight i =
      (if i.1 = 0 then -a * uLeft else 0) + (if i.1 + 1 = M then -a * uRight else 0) := by
  simp [crankNicolsonBoundaryLHS]

@[simp]
theorem crankNicolsonBoundaryRHS_apply (M : ℕ) (a uLeftPrev uRightPrev : ℝ) (i : Fin M) :
    crankNicolsonBoundaryRHS M a uLeftPrev uRightPrev i =
      (if i.1 = 0 then a * uLeftPrev else 0) + (if i.1 + 1 = M then a * uRightPrev else 0) := by
  simp [crankNicolsonBoundaryRHS]

private lemma stencil_lhs_coord (M : ℕ) (a : ℝ) (uNext : Fin (M + 2) → ℝ) (i : Fin M) :
    let uₘ₁ : EuclideanSpace ℝ (Fin M) :=
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦ uNext j.castSucc.succ
    let rₘ₁ := crankNicolsonBoundaryLHS M a (uNext 0) (uNext (Fin.last (M + 1)))
    (crankNicolsonLHS M a uₘ₁ + rₘ₁) i =
      -a * uNext i.castSucc.castSucc + (2 + 2 * a) * uNext i.castSucc.succ -
        a * uNext i.succ.succ := by
  intro uₘ₁ rₘ₁
  simp only [PiLp.add_apply, crankNicolsonLHS_apply, crankNicolsonBoundaryLHS_apply, rₘ₁]
  have h0 : (if h : 0 < i.1 then -a * uₘ₁ ⟨i.1 - 1, by omega⟩ else 0) +
      (if i.1 = 0 then -a * uNext 0 else 0) = -a * uNext i.castSucc.castSucc := by
    by_cases hi0 : i.1 = 0
    · have hidx : i.castSucc.castSucc = 0 := Fin.ext hi0
      split_ifs <;> try omega
      rw [hidx]; ring
    · have hidx : ((⟨i.1 - 1, by omega⟩ : Fin M).castSucc.succ : Fin (M + 2)) =
          i.castSucc.castSucc := by
        ext; dsimp; omega
      split_ifs <;> try omega
      change -a * uNext (⟨i.1 - 1, by omega⟩ : Fin M).castSucc.succ + 0 = _
      rw [add_zero]
      exact congr_arg (fun y ↦ -a * uNext y) hidx
  have h1 : (if h : i.1 + 1 < M then -a * uₘ₁ ⟨i.1 + 1, h⟩ else 0) +
      (if i.1 + 1 = M then -a * uNext (Fin.last (M + 1)) else 0) = -a * uNext i.succ.succ := by
    by_cases him : i.1 + 1 = M
    · have hidx : i.succ.succ = Fin.last (M + 1) := by
        ext; dsimp; omega
      split_ifs <;> try omega
      rw [hidx]; ring
    · have hlt : i.1 + 1 < M := by omega
      have hidx : ((⟨i.1 + 1, hlt⟩ : Fin M).castSucc.succ : Fin (M + 2)) = i.succ.succ := rfl
      split_ifs; try omega
      change -a * uNext (⟨i.1 + 1, hlt⟩ : Fin M).castSucc.succ + 0 = _
      rw [add_zero]
      exact congr_arg (fun y ↦ -a * uNext y) hidx
  have hmid : uₘ₁ i = uNext i.castSucc.succ := rfl
  rw [hmid]
  linarith

private lemma stencil_rhs_coord (M : ℕ) (a : ℝ) (uPrev : Fin (M + 2) → ℝ) (i : Fin M) :
    let uₘ : EuclideanSpace ℝ (Fin M) :=
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun j ↦ uPrev j.castSucc.succ
    let wₘ := crankNicolsonBoundaryRHS M a (uPrev 0) (uPrev (Fin.last (M + 1)))
    (crankNicolsonRHS M a uₘ + wₘ) i =
      a * uPrev i.castSucc.castSucc + (2 - 2 * a) * uPrev i.castSucc.succ +
        a * uPrev i.succ.succ := by
  intro uₘ wₘ
  simp only [PiLp.add_apply, crankNicolsonRHS_apply, crankNicolsonBoundaryRHS_apply, wₘ]
  have h0 : (if h : 0 < i.1 then a * uₘ ⟨i.1 - 1, by omega⟩ else 0) +
      (if i.1 = 0 then a * uPrev 0 else 0) = a * uPrev i.castSucc.castSucc := by
    by_cases hi0 : i.1 = 0
    · have hidx : i.castSucc.castSucc = 0 := Fin.ext hi0
      split_ifs <;> try omega
      rw [hidx]; ring
    · have hidx : ((⟨i.1 - 1, by omega⟩ : Fin M).castSucc.succ : Fin (M + 2)) =
          i.castSucc.castSucc := by
        ext; dsimp; omega
      split_ifs <;> try omega
      change a * uPrev (⟨i.1 - 1, by omega⟩ : Fin M).castSucc.succ + 0 = _
      rw [add_zero]
      exact congr_arg (fun y ↦ a * uPrev y) hidx
  have h1 : (if h : i.1 + 1 < M then a * uₘ ⟨i.1 + 1, h⟩ else 0) +
      (if i.1 + 1 = M then a * uPrev (Fin.last (M + 1)) else 0) = a * uPrev i.succ.succ := by
    by_cases him : i.1 + 1 = M
    · have hidx : i.succ.succ = Fin.last (M + 1) := by
        ext; dsimp; omega
      split_ifs <;> try omega
      rw [hidx]; ring
    · have hlt : i.1 + 1 < M := by omega
      have hidx : ((⟨i.1 + 1, hlt⟩ : Fin M).castSucc.succ : Fin (M + 2)) = i.succ.succ := rfl
      split_ifs; try omega
      change a * uPrev (⟨i.1 + 1, hlt⟩ : Fin M).castSucc.succ + 0 = _
      rw [add_zero]
      exact congr_arg (fun y ↦ a * uPrev y) hidx
  have hmid : uₘ i = uPrev i.castSucc.succ := rfl
  rw [hmid]
  linarith

/-- Exact algebraic equivalence between the two reduced matrix-vector formulations (Eq. (2),
`articlef.tex:220` and Eq. (3), `articlef.tex:286`) and the $(N - 1)$ interior Crank–Nicolson
finite-difference equations (`N = M + 1`). -/
theorem crankNicolson_matrix_system_iff_stencil
    (M : ℕ) (a : ℝ) (uPrev uNext : Fin (M + 2) → ℝ) :
    let uₘ : EuclideanSpace ℝ (Fin M) :=
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ uPrev i.castSucc.succ
    let uₘ₁ : EuclideanSpace ℝ (Fin M) :=
      (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ uNext i.castSucc.succ
    let rₘ₁ := crankNicolsonBoundaryLHS M a (uNext 0) (uNext (Fin.last (M + 1)))
    let wₘ := crankNicolsonBoundaryRHS M a (uPrev 0) (uPrev (Fin.last (M + 1)))
    ((crankNicolsonLHS M a uₘ₁ + rₘ₁ = crankNicolsonRHS M a uₘ + wₘ) ↔
        crankNicolsonLHS M a uₘ₁ = crankNicolsonRHS M a uₘ + wₘ - rₘ₁) ∧
      ((crankNicolsonLHS M a uₘ₁ + rₘ₁ = crankNicolsonRHS M a uₘ + wₘ) ↔
        ∀ i : Fin M,
          a * uPrev i.castSucc.castSucc + (2 - 2 * a) * uPrev i.castSucc.succ +
              a * uPrev i.succ.succ =
            -a * uNext i.castSucc.castSucc + (2 + 2 * a) * uNext i.castSucc.succ -
              a * uNext i.succ.succ) := by
  intro uₘ uₘ₁ rₘ₁ wₘ
  refine ⟨⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ add_eq_of_eq_sub h⟩, ?_⟩
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [stencil_lhs_coord, stencil_rhs_coord]
  exact eq_comm

end CrankNicolsonDiscretization

/-! ### 3. Coercivity and Spectral Abscissa Lower Bound for $A_{m+1}$ -/

section SpectralAbscissa

/-- Discrete energy coercivity inequality for the Crank–Nicolson left-hand side matrix
$A_{m+1}$: for every $a \ge 0$ and $v \in \mathbb{R}^M$,
$$\langle v, A_{m+1} v \rangle = 2 \|v\|^2 +
  a \left(v_0^2 + \sum_{k=0}^{M-2} (v_{k+1} - v_k)^2 + v_{M-1}^2\right) \ge 2 \|v\|^2.$$ -/
theorem two_mul_norm_sq_le_inner_crankNicolsonLHS
    {M : ℕ} {a : ℝ} (ha : 0 ≤ a) (v : EuclideanSpace ℝ (Fin M)) :
    2 * ‖v‖ ^ 2 ≤ inner ℝ v (crankNicolsonLHS M a v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.norm_sq_eq]
  simp only [star_trivial, Real.norm_eq_abs, sq_abs]
  simp_rw [mul_comm (crankNicolsonLHS M a v _) (v _)]
  have h_expand :
      ∑ i : Fin M, v i * crankNicolsonLHS M a v i =
        2 * ∑ i : Fin M, v i ^ 2 +
          a * (∑ i : Fin M, (2 * v i ^ 2 -
            (if h : 0 < i.1 then v i * v ⟨i.1 - 1, by omega⟩ else 0) -
            (if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [crankNicolsonLHS_apply]
    split_ifs <;> ring
  rw [h_expand]
  refine le_add_of_nonneg_right (mul_nonneg ha ?_)
  have h_shift :
      ∑ i : Fin M, (if h : 0 < i.1 then v i * v ⟨i.1 - 1, by omega⟩ else 0) =
        ∑ i : Fin M, (if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0) := by
    cases M with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
        Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel,
        Fin.val_castSucc, add_lt_add_iff_right, Fin.is_lt,
        Fin.val_last, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsucc : (⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩ : Fin (m + 1)) = k.succ := rfl
      have hcast : (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (m + 1)) = k.castSucc := rfl
      rw [hsucc, hcast, mul_comm]
  have h_sq_le :
      ∑ i : Fin M, (if h : i.1 + 1 < M then (v i - v ⟨i.1 + 1, h⟩) ^ 2 else 0) ≤
        ∑ i : Fin M, (2 * v i ^ 2 -
          (if h : 0 < i.1 then v i * v ⟨i.1 - 1, by omega⟩ else 0) -
          (if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0)) := by
    have h_v_next :
        ∑ i : Fin M, (if h : i.1 + 1 < M then v ⟨i.1 + 1, h⟩ ^ 2 else 0) =
          ∑ i : Fin M, (if h : 0 < i.1 then v i ^ 2 else 0) := by
      cases M with
      | zero => simp
      | succ m =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        simp only [Fin.val_castSucc, add_lt_add_iff_right, Fin.is_lt, ↓reduceDIte,
          Fin.val_last, lt_self_iff_false, add_zero,
          Fin.val_zero, zero_add, Fin.val_succ, Nat.succ_pos]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsucc : (⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩ : Fin (m + 1)) = k.succ := rfl
        rw [hsucc]
    have h_expand_diff :
        ∑ i : Fin M, (if h : i.1 + 1 < M then (v i - v ⟨i.1 + 1, h⟩) ^ 2 else 0) =
          (∑ i : Fin M, (if h : i.1 + 1 < M then v i ^ 2 else 0)) +
          (∑ i : Fin M, (if h : i.1 + 1 < M then v ⟨i.1 + 1, h⟩ ^ 2 else 0)) -
          2 * ∑ i : Fin M, (if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [h_v_next] at h_expand_diff
    have h_diag :
        (∑ i : Fin M, (if h : i.1 + 1 < M then v i ^ 2 else 0)) +
          (∑ i : Fin M, (if h : 0 < i.1 then v i ^ 2 else 0)) ≤
          ∑ i : Fin M, 2 * v i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs <;> nlinarith [sq_nonneg (v i)]
    have h_sub_eq :
        ∑ i : Fin M, (2 * v i ^ 2 -
          (if h : 0 < i.1 then v i * v ⟨i.1 - 1, by omega⟩ else 0) -
          (if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0)) =
          (∑ i : Fin M, 2 * v i ^ 2) -
            2 * ∑ i : Fin M, (if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h_shift]
      ring
    calc
      (∑ i : Fin M, if h : i.1 + 1 < M then (v i - v ⟨i.1 + 1, h⟩) ^ 2 else 0)
        = (∑ i : Fin M, if h : i.1 + 1 < M then v i ^ 2 else 0) +
            (∑ i : Fin M, if h : 0 < i.1 then v i ^ 2 else 0) -
            2 * ∑ i : Fin M, if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0 := h_expand_diff
      _ ≤ (∑ i : Fin M, 2 * v i ^ 2) -
            2 * ∑ i : Fin M, if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0 :=
          sub_le_sub_right h_diag _
      _ = ∑ i : Fin M, (2 * v i ^ 2 -
            (if h : 0 < i.1 then v i * v ⟨i.1 - 1, by omega⟩ else 0) -
            (if h : i.1 + 1 < M then v i * v ⟨i.1 + 1, h⟩ else 0)) := h_sub_eq.symm
  exact le_trans (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity) h_sq_le

/-- Every complex spectral value $z \in \sigma_{\mathbb{C}}((A_{m+1})_{\mathbb{C}})$ of the
complexified Crank–Nicolson left-hand side operator satisfies $2 \le \mathrm{Re}(z)$ whenever
$a \ge 0$, verifying the spectral abscissa hypothesis $\inf \{\mathrm{Re}(\lambda) : \lambda \in
\sigma(A_{m+1})\} > 0$ unconditionally. -/
theorem crankNicolsonLHS_complexify_spectralAbscissa_ge_two
    {M : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {z : ℂ} (hz : z ∈ spectrum ℂ (crankNicolsonLHS M a).complexify) :
    2 ≤ z.re := by
  let V := TauCeti.Complexification (EuclideanSpace ℝ (Fin M))
  let T := crankNicolsonLHS M a
  let φ : V ≃ₗ[ℂ] (Fin M → ℂ) :=
    { toFun := fun w i ↦ ⟨w.re i, w.im i⟩
      invFun := fun f ↦
        ⟨(WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ (f i).re,
         (WithLp.equiv 2 (Fin M → ℝ)).symm fun i ↦ (f i).im⟩
      left_inv := fun w ↦ by ext i <;> rfl
      right_inv := fun f ↦ funext fun i ↦ Complex.ext rfl rfl
      map_add' := fun _ _ ↦ funext fun _ ↦ Complex.ext rfl rfl
      map_smul' := fun c w ↦ funext fun i ↦ by
        refine Complex.ext ?_ ?_
        · rw [TauCeti.Complexification.smul_re]; simp
        · rw [TauCeti.Complexification.smul_im]; simp; ring }
  have : FiniteDimensional ℂ V := Module.Finite.equiv φ.symm
  have hnot_bij : ¬Function.Bijective (T.complexify - z • (1 : V →L[ℂ] V)) := by
    intro hbij
    apply hz
    rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]
    let e : V ≃ₗ[ℂ] V :=
      LinearEquiv.ofBijective ((z • (1 : V →L[ℂ] V) - T.complexify).toLinearMap)
        ⟨fun x y hxy ↦ hbij.1 (by
          have h1 : z • x - T.complexify x = z • y - T.complexify y := by
            simpa [sub_apply, smul_apply, one_apply_eq_self] using hxy
          have h2 : T.complexify x - z • x = T.complexify y - z • y := by
            calc
              T.complexify x - z • x = -(z • x - T.complexify x) := (neg_sub _ _).symm
              _ = -(z • y - T.complexify y) := congr_arg Neg.neg h1
              _ = T.complexify y - z • y := neg_sub _ _
          simpa [sub_apply, smul_apply, one_apply_eq_self] using h2),
         fun y ↦ by
          obtain ⟨x, hx⟩ := hbij.2 (-y)
          refine ⟨x, ?_⟩
          have h1 : T.complexify x - z • x = -y := by
            simpa [sub_apply, smul_apply, one_apply_eq_self] using hx
          have h2 : z • x - T.complexify x = y := by
            rw [← neg_sub, h1, neg_neg]
          simpa [sub_apply, smul_apply, one_apply_eq_self] using h2⟩
    let u : (V →L[ℂ] V)ˣ :=
      { val := z • (1 : V →L[ℂ] V) - T.complexify
        inv := e.symm.toContinuousLinearMap
        val_inv := ContinuousLinearMap.ext fun w ↦ e.apply_symm_apply w
        inv_val := ContinuousLinearMap.ext fun w ↦ e.symm_apply_apply w }
    exact ⟨u, rfl⟩
  have hnot_inj : ¬Function.Injective (T.complexify - z • (1 : V →L[ℂ] V)).toLinearMap := by
    intro hinj
    exact hnot_bij ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨w, hw_eq, hw_ne⟩
  have hTw : T.complexify w = z • w := sub_eq_zero.mp hw_eq
  have hre_eq : T w.re = z.re • w.re - z.im • w.im := by
    have h1 := congr_arg TauCeti.Complexification.re hTw
    simpa [ContinuousLinearMap.complexify_apply_re, TauCeti.Complexification.smul_re,
      sub_eq_add_neg] using h1
  have him_eq : T w.im = z.im • w.re + z.re • w.im := by
    have h1 := congr_arg TauCeti.Complexification.im hTw
    simpa [ContinuousLinearMap.complexify_apply_im, TauCeti.Complexification.smul_im] using h1
  have hinner_sum :
      inner ℝ w.re (T w.re) + inner ℝ w.im (T w.im) =
        z.re * (‖w.re‖ ^ 2 + ‖w.im‖ ^ 2) := by
    rw [hre_eq, him_eq, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm w.im w.re]
    ring
  have hcoerc : 2 * (‖w.re‖ ^ 2 + ‖w.im‖ ^ 2) ≤
      inner ℝ w.re (T w.re) + inner ℝ w.im (T w.im) := by
    linarith [two_mul_norm_sq_le_inner_crankNicolsonLHS ha w.re,
      two_mul_norm_sq_le_inner_crankNicolsonLHS ha w.im]
  have hnorm_pos : 0 < ‖w.re‖ ^ 2 + ‖w.im‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hre0 : w.re = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w.re‖, sq_nonneg ‖w.im‖])
    have him0 : w.im = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w.re‖, sq_nonneg ‖w.im‖])
    apply hw_ne
    ext <;> simp [hre0, him0]
  nlinarith

end SpectralAbscissa

/-! ### 4. Robbins–Monro Iterative Procedure (Eq. (4)) and Unrolled Error (Eq. (6)) -/

section RobbinsMonro

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Single step of the Robbins–Monro stochastic approximation scheme (Eq. (4),
`articlef.tex:294-308`) at step index $k \ge 1$ for solving $A X = \mathrm{rhs}$ with additive
noise $\xi$:
$$X_{(k+1)} = X_{(k)} - \frac{1}{k}\bigl[A X_{(k)} - \mathrm{rhs} - \xi_{(k)}\bigr].$$ -/
noncomputable def robbinsMonroStep (A : H →L[ℝ] H) (rhs : H) (k : ℕ) (x ξ : H) : H :=
  x - (k : ℝ)⁻¹ • (A x - rhs - ξ)

/-- Robbins–Monro sequence $(X_{(k)})_{k \ge 1}$ (Eq. (4), `articlef.tex:294-308`) initialized at
$X_{(1)} = x_1$ (`robbinsMonroSeq A rhs x₁ ξ 1 = x₁`, and `robbinsMonroSeq A rhs x₁ ξ 0 = x₁`),
satisfying $X_{(k+1)} = X_{(k)} - k^{-1}[A X_{(k)} - \mathrm{rhs} - \xi_{(k)}]$ for all
$k \ge 1$. -/
noncomputable def robbinsMonroSeq (A : H →L[ℝ] H) (rhs x₁ : H) (ξ : ℕ → H) : ℕ → H
  | 0 => x₁
  | 1 => x₁
  | k + 1 => robbinsMonroStep A rhs k (robbinsMonroSeq A rhs x₁ ξ k) (ξ k)

@[simp]
theorem robbinsMonroSeq_zero (A : H →L[ℝ] H) (rhs x₁ : H) (ξ : ℕ → H) :
    robbinsMonroSeq A rhs x₁ ξ 0 = x₁ := by
  simp [robbinsMonroSeq]

@[simp]
theorem robbinsMonroSeq_one (A : H →L[ℝ] H) (rhs x₁ : H) (ξ : ℕ → H) :
    robbinsMonroSeq A rhs x₁ ξ 1 = x₁ := by
  simp [robbinsMonroSeq]

@[simp]
theorem robbinsMonroSeq_succ_of_one_le
    (A : H →L[ℝ] H) (rhs x₁ : H) (ξ : ℕ → H) {k : ℕ} (hk : 1 ≤ k) :
    robbinsMonroSeq A rhs x₁ ξ (k + 1) =
      robbinsMonroSeq A rhs x₁ ξ k -
        (k : ℝ)⁻¹ • (A (robbinsMonroSeq A rhs x₁ ξ k) - rhs - ξ k) := by
  cases k with
  | zero => omega
  | succ m => simp [robbinsMonroSeq, robbinsMonroStep]

/-- Single Euler-product linear contraction factor $I - j^{-1} A$. -/
noncomputable def eulerFactor (A : H →L[ℝ] H) (j : ℕ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - (j : ℝ)⁻¹ • A

private lemma commute_eulerFactor (A : H →L[ℝ] H) (s : Finset ℕ) :
    (s : Set ℕ).Pairwise (Function.onFun Commute (eulerFactor A)) := by
  intro i _ j _ _
  dsimp [Function.onFun, eulerFactor]
  exact (Commute.one_right _).sub_right
    ((Commute.one_left _).sub_left (((Commute.refl A).smul_left _).smul_right _))

/-- Commutative operator Euler product $\prod_{j = i + 1}^{k} (I - j^{-1} A)$ (Eq. (6),
`articlef.tex:345-349`; Lemma 1 Eq. (7), `articlef.tex:354-364`), equal to $I$ when $i = k$
(`Finset.Ioc k k = ∅`). -/
noncomputable def eulerProd (A : H →L[ℝ] H) (i k : ℕ) : H →L[ℝ] H :=
  (Finset.Ioc i k).noncommProd (eulerFactor A) (commute_eulerFactor A (Finset.Ioc i k))

theorem eulerProd_def (A : H →L[ℝ] H) (i k : ℕ) :
    eulerProd A i k =
      (Finset.Ioc i k).noncommProd (fun j ↦ ContinuousLinearMap.id ℝ H - (j : ℝ)⁻¹ • A)
        (fun _ _ _ _ _ ↦ (Commute.one_left _).sub_left
          ((Commute.one_right _).sub_right (((Commute.refl A).smul_left _).smul_right _))) :=
  Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _

@[simp]
theorem eulerProd_self (A : H →L[ℝ] H) (k : ℕ) :
    eulerProd A k k = ContinuousLinearMap.id ℝ H := by
  simp only [eulerProd, Finset.Ioc_self]
  exact Finset.noncommProd_empty _ _

theorem eulerProd_succ_right (A : H →L[ℝ] H) {i k : ℕ} (hik : i ≤ k) :
    eulerProd A i (k + 1) = eulerFactor A (k + 1) * eulerProd A i k := by
  unfold eulerProd
  have hnotmem : k + 1 ∉ Finset.Ioc i k := by simp
  have hinsert : insert (k + 1) (Finset.Ioc i k) = Finset.Ioc i (k + 1) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hcongr :
      (Finset.Ioc i (k + 1)).noncommProd (eulerFactor A)
          (commute_eulerFactor A (Finset.Ioc i (k + 1))) =
        (insert (k + 1) (Finset.Ioc i k)).noncommProd (eulerFactor A)
          (commute_eulerFactor A (insert (k + 1) (Finset.Ioc i k))) :=
    Finset.noncommProd_congr hinsert.symm (fun _ _ ↦ rfl) _
  rw [hcongr, Finset.noncommProd_insert_of_notMem' _ _ _ _ hnotmem]
  refine (Finset.noncommProd_commute _ _ _ _ fun j hj ↦ ?_).symm
  have hj' : i < j ∧ j ≤ k := Finset.mem_Ioc.mp (Finset.mem_coe.mp hj)
  exact commute_eulerFactor A (Finset.Ioc i (k + 1))
    (Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩))
    (Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨hj'.1, by omega⟩))
    (by omega)

theorem eulerProd_zero_right (A : H →L[ℝ] H) {k : ℕ} (hk : 1 ≤ k) :
    eulerProd A 0 k = eulerProd A 1 k * eulerFactor A 1 := by
  unfold eulerProd
  have hIoc : Finset.Ioc 0 k = insert 1 (Finset.Ioc 1 k) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Ioc 1 k := by simp
  have hcongr :
      (Finset.Ioc 0 k).noncommProd (eulerFactor A) (commute_eulerFactor A (Finset.Ioc 0 k)) =
        (insert 1 (Finset.Ioc 1 k)).noncommProd (eulerFactor A)
          (commute_eulerFactor A (insert 1 (Finset.Ioc 1 k))) :=
    Finset.noncommProd_congr hIoc (fun _ _ ↦ rfl) _
  rw [hcongr, Finset.noncommProd_insert_of_notMem _ _ _ _ hnotmem]
  refine Finset.noncommProd_commute _ _ _ _ fun j hj ↦ ?_
  have hj' : 1 < j ∧ j ≤ k := Finset.mem_Ioc.mp (Finset.mem_coe.mp hj)
  exact commute_eulerFactor A (Finset.Ioc 0 k)
    (Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨zero_lt_one, hk⟩))
    (Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, hj'.2⟩))
    (by omega)

theorem eulerProd_id_eq_prod_smul
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (i k : ℕ) (hik : i ≤ k) :
    eulerProd (ContinuousLinearMap.id ℝ E) i k =
      (∏ j ∈ Finset.Ioc i k, (1 - (j : ℝ)⁻¹)) • ContinuousLinearMap.id ℝ E := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hnotmem : k + 1 ∉ Finset.Ioc i k := by simp
    have hIoc : Finset.Ioc i (k + 1) = insert (k + 1) (Finset.Ioc i k) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [eulerProd_succ_right _ hik, ih, hIoc, Finset.prod_insert hnotmem, mul_smul]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [eulerFactor, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_smul]
    rw [← sub_smul]
    congr 1
    ring

/-- Unrolled error expansion (Eq. (6), `articlef.tex:345-349`): for any exact solution
$x_{\mathrm{ex}}$ satisfying $A x_{\mathrm{ex}} = \mathrm{rhs}$ and every $k \ge 1$,
$$X_{(k+1)} - x_{\mathrm{ex}} =
  \prod_{i=1}^k \Bigl(I - \frac{1}{i} A\Bigr)(X_{(1)} - x_{\mathrm{ex}}) +
  \sum_{i=1}^k \prod_{j=i+1}^k \Bigl(I - \frac{1}{j} A\Bigr) \frac{1}{i} \xi_{(i)}.$$ -/
theorem robbinsMonroSeq_sub_exact
    (A : H →L[ℝ] H) {rhs xEx : H} (hex : A xEx = rhs) (x₁ : H) (ξ : ℕ → H)
    {k : ℕ} (hk : 1 ≤ k) :
    robbinsMonroSeq A rhs x₁ ξ (k + 1) - xEx =
      eulerProd A 0 k (x₁ - xEx) +
        ∑ i ∈ Finset.Icc 1 k, eulerProd A i k ((i : ℝ)⁻¹ • ξ i) := by
  have hstep (m : ℕ) (hm : 1 ≤ m) :
      robbinsMonroSeq A rhs x₁ ξ (m + 1) - xEx =
        eulerFactor A m (robbinsMonroSeq A rhs x₁ ξ m - xEx) + (m : ℝ)⁻¹ • ξ m := by
    rw [robbinsMonroSeq_succ_of_one_le A rhs x₁ ξ hm]
    simp only [eulerFactor, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    have hA : A (robbinsMonroSeq A rhs x₁ ξ m) - rhs - ξ m =
        A (robbinsMonroSeq A rhs x₁ ξ m - xEx) - ξ m := by
      rw [map_sub, hex]
    rw [hA, smul_sub]
    abel
  induction k, hk using Nat.le_induction with
  | base =>
    rw [hstep 1 le_rfl, robbinsMonroSeq_one, Finset.Icc_self, Finset.sum_singleton, eulerProd_self]
    have h01 : eulerProd A 0 1 = eulerFactor A 1 := by
      rw [eulerProd_succ_right A (le_refl 0), eulerProd_self]
      exact ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.mul_def]
    rw [h01, ContinuousLinearMap.id_apply]
  | succ k hk ih =>
    rw [hstep (k + 1) (by omega), ih, map_add, map_sum,
      eulerProd_succ_right A (Nat.zero_le k), ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    have hsum :
        ∑ i ∈ Finset.Icc 1 (k + 1), eulerProd A i (k + 1) ((i : ℝ)⁻¹ • ξ i) =
          (∑ i ∈ Finset.Icc 1 k, eulerFactor A (k + 1) (eulerProd A i k ((i : ℝ)⁻¹ • ξ i))) +
            ((k + 1 : ℕ) : ℝ)⁻¹ • ξ (k + 1) := by
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, eulerProd_self, ContinuousLinearMap.id_apply, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      rw [eulerProd_succ_right A hik, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    rw [hsum, add_assoc]

end RobbinsMonro

end Papers.arxiv_2210_02536
