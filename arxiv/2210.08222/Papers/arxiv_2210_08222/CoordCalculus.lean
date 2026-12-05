/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Coordinate Partial Derivatives and Matrix Calculus on $\mathbb{R}^d$

This module provides the coordinate partial derivative operator
`Papers.arxiv_2210_08222.partialDeriv`, together with its algebraic rules (linearity, Leibniz
product rule for matrix and matrix-vector products, conjugate-transpose and transpose
commutation, trace commutation, and Schwarz symmetry of mixed second partial derivatives)
and the matrix commutator `Papers.arxiv_2210_08222.matComm`.

These primitives operate on genuine smooth functions on $\mathbb{R}^d = \mathrm{Fin}\,d \to
\mathbb{R}$ taking values in finite-dimensional normed real spaces—in particular real and
complex matrices `Matrix m n ℝ`, `Matrix m n ℂ`, and vector fields `Fin d → ℝ → (m → 𝕜)`.
All matrix norms use Mathlib's scoped elementwise norm `Matrix.Norms.Elementwise`, whose
induced topology agrees with the product topology on matrices.

## Main declarations

* `Papers.arxiv_2210_08222.partialDeriv`: the coordinate partial derivative
  $\partial_\mu f(x) = Df(x)(e_\mu)$ for a map $f : (\mathrm{Fin}\,d \to \mathbb{R}) \to F$.
* `Papers.arxiv_2210_08222.matComm`: the matrix commutator $[A, B] = A B - B A$.
* `Papers.arxiv_2210_08222.partialDeriv_add`, `Papers.arxiv_2210_08222.partialDeriv_sub`,
  `Papers.arxiv_2210_08222.partialDeriv_neg`, `Papers.arxiv_2210_08222.partialDeriv_smul`,
  `Papers.arxiv_2210_08222.partialDeriv_const`: linearity of $\partial_\mu$.
* `Papers.arxiv_2210_08222.partialDeriv_matrix_mul`,
  `Papers.arxiv_2210_08222.partialDeriv_mulVec`,
  `Papers.arxiv_2210_08222.partialDeriv_dotProduct`: Leibniz product rules for matrices and
  vectors.
* `Papers.arxiv_2210_08222.partialDeriv_conjTranspose`,
  `Papers.arxiv_2210_08222.partialDeriv_transpose`,
  `Papers.arxiv_2210_08222.partialDeriv_trace`: commutation with $A^\dagger$, $A^T$, and
  $\mathrm{Tr}$.
* `Papers.arxiv_2210_08222.partialDeriv_comm`,
  `Papers.arxiv_2210_08222.hasDerivAt_partialDeriv`:
  Schwarz symmetry $\partial_\mu \partial_\nu f = \partial_\nu \partial_\mu f$ and
  $\partial_\varepsilon \partial_\mu F = \partial_\mu \partial_\varepsilon F$ for $C^2$ maps.

## Source correspondence

* `ShapeOp.tex` (Sections 1–4, Appendix A): foundational
  coordinate calculus $\partial_\mu$ and matrix commutator $[\cdot, \cdot]$ used throughout
  the paper (`arXiv:2210.08222`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace Papers.arxiv_2210_08222

/-! ### Matrix commutator -/

section Commutator

variable {R : Type*} [Ring R] {m : Type*} [Fintype m]

/-- The matrix commutator `[A, B] = A * B - B * A`. -/
def matComm (A B : Matrix m m R) : Matrix m m R :=
  A * B - B * A

/-- Definitional unfolding of `matComm`. -/
theorem matComm_def (A B : Matrix m m R) : matComm A B = A * B - B * A := rfl

@[simp]
theorem matComm_self (A : Matrix m m R) : matComm A A = 0 :=
  sub_self _

theorem matComm_antisymm (A B : Matrix m m R) : matComm A B = -matComm B A := by
  simp [matComm, neg_sub]

@[simp]
theorem matComm_zero_left (A : Matrix m m R) : matComm 0 A = 0 := by
  simp [matComm]

@[simp]
theorem matComm_zero_right (A : Matrix m m R) : matComm A 0 = 0 := by
  simp [matComm]

@[simp]
theorem matComm_one_left [DecidableEq m] (A : Matrix m m R) : matComm 1 A = 0 := by
  simp [matComm]

@[simp]
theorem matComm_one_right [DecidableEq m] (A : Matrix m m R) : matComm A 1 = 0 := by
  simp [matComm]

theorem matComm_add_left (A B C : Matrix m m R) :
    matComm (A + B) C = matComm A C + matComm B C := by
  simp [matComm, add_mul, mul_add]
  abel

theorem matComm_add_right (A B C : Matrix m m R) :
    matComm A (B + C) = matComm A B + matComm A C := by
  simp [matComm, add_mul, mul_add]
  abel

theorem matComm_neg_left (A B : Matrix m m R) : matComm (-A) B = -matComm A B := by
  simp [matComm, sub_eq_add_neg, add_comm]

theorem matComm_neg_right (A B : Matrix m m R) : matComm A (-B) = -matComm A B := by
  simp [matComm, sub_eq_add_neg, add_comm]

theorem matComm_smul_left {S : Type*} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    [IsScalarTower S R R] (c : S) (A B : Matrix m m R) :
    matComm (c • A) B = c • matComm A B := by
  simp [matComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem matComm_smul_right {S : Type*} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    [IsScalarTower S R R] (c : S) (A B : Matrix m m R) :
    matComm A (c • B) = c • matComm A B := by
  simp [matComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Jacobi identity for the matrix commutator. -/
theorem matComm_jacobi (A B C : Matrix m m R) :
    matComm A (matComm B C) + matComm B (matComm C A) + matComm C (matComm A B) = 0 := by
  simp only [matComm, mul_sub, sub_mul, Matrix.mul_assoc]
  abel

/-- Conjugating a commutator by an invertible pair `(U, V)` with `V * U = 1` conjugates its
arguments. -/
theorem mul_matComm_mul [DecidableEq m] (U V A B : Matrix m m R) (hUV : V * U = 1) :
    U * matComm A B * V = matComm (U * A * V) (U * B * V) := by
  simp only [matComm, mul_sub, sub_mul, Matrix.mul_assoc]
  have h1 : V * (U * (B * V)) = B * V := by
    rw [← Matrix.mul_assoc V U, hUV, Matrix.one_mul]
  have h2 : V * (U * (A * V)) = A * V := by
    rw [← Matrix.mul_assoc V U, hUV, Matrix.one_mul]
  rw [h1, h2]

end Commutator

/-! ### Coordinate partial derivative -/

section PartialDeriv

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `μ`-th coordinate partial derivative `∂_μ f(x) = fderiv ℝ f x (Pi.single μ 1)` of a map
`f : (Fin d → ℝ) → F`. -/
noncomputable def partialDeriv (μ : Fin d) (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) : F :=
  fderiv ℝ f x (Pi.single μ 1)

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def (μ : Fin d) (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    partialDeriv μ f x = fderiv ℝ f x (Pi.single μ 1) := rfl

@[simp]
theorem partialDeriv_const (μ : Fin d) (c : F) (x : Fin d → ℝ) :
    partialDeriv μ (fun _ ↦ c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_add {f g : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ f y + g y) x = partialDeriv μ f x + partialDeriv μ g x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

theorem partialDeriv_sub {f g : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ f y - g y) x = partialDeriv μ f x - partialDeriv μ g x := by
  simp [partialDeriv, fderiv_fun_sub hf hg]

theorem partialDeriv_neg (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) (μ : Fin d) :
    partialDeriv μ (fun y ↦ -f y) x = -partialDeriv μ f x := by
  simp [partialDeriv, fderiv_fun_neg]

theorem partialDeriv_const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ c • f y) x = c • partialDeriv μ f x := by
  have h : HasFDerivAt (fun y ↦ c • f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_smul c
  rw [partialDeriv, h.fderiv]
  rfl

theorem partialDeriv_smul {c : (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ c y • f y) x =
      partialDeriv μ c x • f x + c x • partialDeriv μ f x := by
  have h : HasFDerivAt (fun y ↦ c y • f y)
      (c x • fderiv ℝ f x + (fderiv ℝ c x).smulRight (f x)) x :=
    hc.hasFDerivAt.smul hf.hasFDerivAt
  rw [partialDeriv, h.fderiv]
  simp [partialDeriv, add_comm]

theorem partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv μ (f i) x := by
  have h : HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt
  rw [partialDeriv, h.fderiv]
  simp [partialDeriv]

theorem partialDeriv_comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ L (f y)) x = L (partialDeriv μ f x) := by
  have h : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply, partialDeriv]

theorem partialDeriv_congr_of_eventuallyEq {f g : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hfg : f =ᶠ[nhds x] g) (μ : Fin d) :
    partialDeriv μ f x = partialDeriv μ g x := by
  simp only [partialDeriv, hfg.fderiv_eq]

/-- Partial derivatives of a coordinate map `y ↦ y ν`. -/
theorem partialDeriv_coord (μ ν : Fin d) (x : Fin d → ℝ) :
    partialDeriv μ (fun y : Fin d → ℝ ↦ y ν) x = if ν = μ then 1 else 0 := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ν
  have h : HasFDerivAt (fun y : Fin d → ℝ ↦ y ν) L x := L.hasFDerivAt
  rw [partialDeriv, h.fderiv]
  change (Pi.single μ (1 : ℝ) : Fin d → ℝ) ν = if ν = μ then 1 else 0
  by_cases hEq : ν = μ
  · subst hEq; simp
  · simp [hEq]

/-- Partial derivative of a real linear functional `y ↦ ∑ ν, c ν * y ν`. -/
theorem partialDeriv_linear (c : Fin d → ℝ) (μ : Fin d) (x : Fin d → ℝ) :
    partialDeriv μ (fun y : Fin d → ℝ ↦ ∑ ν, c ν * y ν) x = c μ := by
  have hproj : ∀ ν : Fin d, DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ y ν) x := fun ν ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ν).differentiableAt
  have hdiff : ∀ ν ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ c ν * y ν) x := fun ν _ ↦
    (differentiableAt_const (c ν)).mul (hproj ν)
  rw [partialDeriv_sum Finset.univ hdiff]
  have hterm : ∀ ν : Fin d,
      partialDeriv μ (fun y : Fin d → ℝ ↦ c ν * y ν) x = if ν = μ then c μ else 0 := by
    intro ν
    have hmul : partialDeriv μ (fun y : Fin d → ℝ ↦ c ν * y ν) x =
        c ν * partialDeriv μ (fun y : Fin d → ℝ ↦ y ν) x :=
      partialDeriv_const_smul (c ν) (hproj ν) μ
    rw [hmul, partialDeriv_coord]
    split_ifs with h <;> simp [h]
  simp [hterm]

/-- Partial derivative of a scalar-valued composition `g ∘ φ` (1D chain rule). -/
theorem partialDeriv_comp_real {g : ℝ → F} {φ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    {g' : F} (hg : HasDerivAt g g' (φ x)) (hφ : DifferentiableAt ℝ φ x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ g (φ y)) x = partialDeriv μ φ x • g' := by
  have hg' : HasFDerivAt g (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') (φ x) :=
    hg.hasFDerivAt
  have h : HasFDerivAt (fun y ↦ g (φ y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp (fderiv ℝ φ x)) x :=
    hg'.comp x hφ.hasFDerivAt
  rw [partialDeriv, h.fderiv]
  simp [partialDeriv]

/-- Schwarz symmetry: for a `C^2` map `f : (Fin d → ℝ) → F`, mixed second coordinate partial
derivatives commute. -/
theorem partialDeriv_comm {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (μ ν : Fin d) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hμ : partialDeriv μ (partialDeriv ν f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single μ 1) (Pi.single ν 1) := by
    have hL : partialDeriv ν f = fun y ↦
        (ContinuousLinearMap.apply ℝ F (Pi.single ν 1)) (fderiv ℝ f y) := rfl
    rw [hL, partialDeriv_comp_clm _ hD μ]
    rfl
  have hν : partialDeriv ν (partialDeriv μ f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single ν 1) (Pi.single μ 1) := by
    have hL : partialDeriv μ f = fun y ↦
        (ContinuousLinearMap.apply ℝ F (Pi.single μ 1)) (fderiv ℝ f y) := rfl
    rw [hL, partialDeriv_comp_clm _ hD ν]
    rfl
  rw [hμ, hν, hsymm.eq]

/-- Joint `C^2` Schwarz symmetry for parameter differentiation vs coordinate partial derivative:
`d/dε |_{ε = ε₀} ∂_μ (Φ ε) x = ∂_μ (y ↦ deriv (fun ε ↦ Φ ε y) ε₀) x`. -/
theorem hasDerivAt_partialDeriv {Φ : ℝ → (Fin d → ℝ) → F} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (ε₀, x)) (μ : Fin d) :
    HasDerivAt (fun ε ↦ partialDeriv μ (Φ ε) x)
      (partialDeriv μ (fun y ↦ deriv (fun ε ↦ Φ ε y) ε₀) x) ε₀ := by
  let u : ℝ × (Fin d → ℝ) → F := Function.uncurry Φ
  have hsymm := hΦ.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ u) (ε₀, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have huev : ∀ᶠ p in nhds (ε₀, x), DifferentiableAt ℝ u p :=
    (hΦ.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  let inrCLM : (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)
  let inlCLM : ℝ →L[ℝ] ℝ × (Fin d → ℝ) := ContinuousLinearMap.inl ℝ ℝ (Fin d → ℝ)
  -- `ε ↦ (ε, x)` is continuous at `ε₀`, so `u` is differentiable at `(ε, x)` near `ε₀`.
  have hε_ev : ∀ᶠ ε in nhds ε₀,
      partialDeriv μ (Φ ε) x = fderiv ℝ u (ε, x) (0, Pi.single μ 1) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (ε, x)) ε₀ := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds huev] with ε hε
    have hy : HasFDerivAt (fun y : Fin d → ℝ ↦ u (ε, y))
        ((fderiv ℝ u (ε, x)).comp inrCLM) x :=
      hε.hasFDerivAt.comp x (hasFDerivAt_const ε x |>.prodMk (hasFDerivAt_id x))
    rw [partialDeriv]
    change fderiv ℝ (fun y ↦ u (ε, y)) x (Pi.single μ 1) = _
    rw [hy.fderiv]
    rfl
  -- `y ↦ (ε₀, y)` is continuous at `x`, so `u` is differentiable at `(ε₀, y)` near `x`.
  have hy_ev : ∀ᶠ y in nhds x,
      deriv (fun ε ↦ Φ ε y) ε₀ = fderiv ℝ u (ε₀, y) (1, 0) := by
    have hcont : ContinuousAt (fun y : Fin d → ℝ ↦ (ε₀, y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds huev] with y hy
    have hy' : DifferentiableAt ℝ u (ε₀, y) := hy
    have hpair : HasFDerivAt (fun ε : ℝ ↦ (ε, y)) inlCLM ε₀ :=
      (hasFDerivAt_id (𝕜 := ℝ) ε₀).prodMk (hasFDerivAt_const y ε₀)
    have hε : HasFDerivAt (fun ε : ℝ ↦ u (ε, y))
        ((fderiv ℝ u (ε₀, y)).comp inlCLM) ε₀ :=
      HasFDerivAt.comp (g := u) ε₀ hy'.hasFDerivAt hpair
    change fderiv ℝ (fun ε ↦ u (ε, y)) ε₀ 1 = _
    rw [hε.fderiv]
    rfl
  have h_deriv : HasDerivAt (fun ε ↦ fderiv ℝ u (ε, x) (0, Pi.single μ 1))
      (fderiv ℝ (fderiv ℝ u) (ε₀, x) (1, 0) (0, Pi.single μ 1)) ε₀ := by
    let L : (ℝ × (Fin d → ℝ) →L[ℝ] F) →L[ℝ] F :=
      ContinuousLinearMap.apply ℝ F (0, Pi.single μ 1)
    have hpair : HasFDerivAt (fun ε : ℝ ↦ (ε, x)) inlCLM ε₀ :=
      (hasFDerivAt_id (𝕜 := ℝ) ε₀).prodMk (hasFDerivAt_const x ε₀)
    have hcomp : HasFDerivAt (fun ε ↦ L (fderiv ℝ u (ε, x)))
        ((L.comp (fderiv ℝ (fderiv ℝ u) (ε₀, x))).comp inlCLM) ε₀ :=
      HasFDerivAt.comp (g := fun p ↦ L (fderiv ℝ u p)) ε₀
        (L.hasFDerivAt.comp (ε₀, x) hD.hasFDerivAt) hpair
    simpa [L, inlCLM] using hcomp.hasDerivAt
  have h_pd : partialDeriv μ (fun y ↦ deriv (fun ε ↦ Φ ε y) ε₀) x =
      fderiv ℝ (fderiv ℝ u) (ε₀, x) (0, Pi.single μ 1) (1, 0) := by
    rw [partialDeriv_congr_of_eventuallyEq hy_ev μ]
    let L : (ℝ × (Fin d → ℝ) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (1, 0)
    have hcomp : HasFDerivAt (fun y ↦ L (fderiv ℝ u (ε₀, y)))
        ((L.comp (fderiv ℝ (fderiv ℝ u) (ε₀, x))).comp inrCLM) x :=
      (L.hasFDerivAt.comp (ε₀, x) hD.hasFDerivAt).comp x
        ((hasFDerivAt_const ε₀ x).prodMk (hasFDerivAt_id x))
    rw [partialDeriv]
    change fderiv ℝ (fun y ↦ L (fderiv ℝ u (ε₀, y))) x (Pi.single μ 1) = _
    rw [hcomp.fderiv]
    rfl
  rw [h_pd, hsymm.eq (0, Pi.single μ 1) (1, 0)]
  exact h_deriv.congr_of_eventuallyEq hε_ev

/-- Differentiability of `partialDeriv μ f` for a `C^2` map `f`. -/
theorem differentiableAt_partialDeriv {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (μ : Fin d) :
    DifferentiableAt ℝ (partialDeriv μ f) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact (ContinuousLinearMap.apply ℝ F (Pi.single μ 1)).differentiableAt.comp x hD

/-- `C^m` regularity of `partialDeriv μ f` for a `C^k` map `f` with `m + 1 ≤ k`. -/
theorem contDiffAt_partialDeriv {k m : ℕ∞ω} {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ k f x) (hkm : m + 1 ≤ k) (μ : Fin d) :
    ContDiffAt ℝ m (partialDeriv μ f) x := by
  change ContDiffAt ℝ m
    (fun y ↦ ContinuousLinearMap.apply ℝ F (Pi.single μ 1) (fderiv ℝ f y)) x
  exact (ContinuousLinearMap.apply ℝ F (Pi.single μ 1)).contDiff.contDiffAt.comp x
    (hf.fderiv_right hkm)

end PartialDeriv

/-! ### Matrix calculus rules for `partialDeriv` and 1D curve derivatives -/

section MatrixCalculus

variable {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Continuous linear map extracting the `(i, j)` entry of a matrix over `𝕜`. -/
private noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n 𝕜 →L[ℝ] 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Continuous linear map extracting the `i`-th entry of a vector `n → 𝕜`. -/
private noncomputable def vecEntryCLM {n : Type*} (i : n) : (n → 𝕜) →L[ℝ] 𝕜 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ 𝕜) i

/-- Real-continuous linear map for matrix conjugate transpose `(·)ᴴ`. -/
private noncomputable def conjTransposeCLM (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n 𝕜 →L[ℝ] Matrix n m 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := fun X Y ↦ Matrix.conjTranspose_add X Y
      map_smul' := fun r X ↦ by
        ext i j
        simp [Matrix.conjTranspose_apply, RCLike.real_smul_eq_coe_mul] }

/-- Real-continuous linear map for matrix transpose `(·)ᵀ`. -/
private noncomputable def transposeCLM (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n 𝕜 →L[ℝ] Matrix n m 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun X Y ↦ Matrix.transpose_add X Y
      map_smul' := fun r X ↦ by
        ext i j
        simp [Matrix.transpose_apply] }

/-- Real-continuous linear map for matrix trace. -/
private noncomputable def traceCLM (n : Type*) [Fintype n] : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := fun X Y ↦ Matrix.trace_add X Y
      map_smul' := fun r X ↦ by simp [Matrix.trace, Matrix.diag, Finset.smul_sum] }

/-- Entrywise characterization of `partialDeriv` on a matrix-valued function. -/
theorem partialDeriv_matrix_apply {m n : Type*} [Fintype m] [Fintype n]
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (μ : Fin d) (i : m) (j : n) :
    partialDeriv μ A x i j = partialDeriv μ (fun y ↦ A y i j) x :=
  (partialDeriv_comp_clm (matrixEntryCLM (𝕜 := 𝕜) i j) hA μ).symm

/-- Entrywise differentiability implies matrix differentiability. -/
theorem differentiableAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ} :
    DifferentiableAt ℝ A x ↔ ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  constructor
  · intro hA i j
    exact (matrixEntryCLM (𝕜 := 𝕜) i j).differentiableAt.comp x hA
  · intro h
    exact differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ h i j

/-- Entrywise `ContDiffAt` implies matrix `ContDiffAt`. -/
theorem contDiffAt_matrix_iff {m n : Type*} [Fintype m] [Fintype n] {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ} :
    ContDiffAt ℝ k A x ↔ ∀ i j, ContDiffAt ℝ k (fun y ↦ A y i j) x := by
  constructor
  · intro hA i j
    exact (matrixEntryCLM (𝕜 := 𝕜) i j).contDiff.contDiffAt.comp x hA
  · intro h
    exact contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ h i j

/-- Entrywise `HasDerivAt` for curves in `Matrix m n 𝕜`. -/
theorem hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n 𝕜} {A' : Matrix m n 𝕜} {t : ℝ} :
    HasDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  constructor
  · intro hA i j
    exact (matrixEntryCLM (𝕜 := 𝕜) i j).hasFDerivAt.comp_hasDerivAt t hA
  · intro h
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j

/-- Product rule for `HasDerivAt` of a matrix product `A * B`. -/
theorem hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m 𝕜} {B : ℝ → Matrix m n 𝕜} {A' : Matrix l m 𝕜} {B' : Matrix m n 𝕜}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  exact ((hasDerivAt_matrix_iff.mp hA) i k).mul ((hasDerivAt_matrix_iff.mp hB) k j)

/-- `HasDerivAt` commutes with matrix conjugate transpose `(·)ᴴ`. -/
theorem hasDerivAt_conjTranspose {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n 𝕜} {A' : Matrix m n 𝕜} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s)ᴴ) (A')ᴴ t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact ((conjTransposeCLM (𝕜 := 𝕜) m n).hasFDerivAt.comp_hasDerivAt t hA)

/-- `HasDerivAt` commutes with matrix trace. -/
theorem hasDerivAt_trace {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s).trace) A'.trace t :=
  ((traceCLM (𝕜 := 𝕜) n).hasFDerivAt.comp_hasDerivAt t hA)

/-- Product rule for scalar-valued functions over `𝕜` (`ℝ` or `ℂ`). -/
private theorem partialDeriv_mul_scalar {f g : (Fin d → ℝ) → 𝕜} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ f y * g y) x =
      partialDeriv μ f x * g x + f x * partialDeriv μ g x := by
  have hprod : HasFDerivAt (fun y ↦ f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  rw [partialDeriv, hprod.fderiv]
  change f x * partialDeriv μ g x + g x * partialDeriv μ f x = _
  ring

/-- Leibniz rule for the coordinate partial derivative of a matrix product `A * B`. -/
theorem partialDeriv_matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {A : (Fin d → ℝ) → Matrix l m 𝕜} {B : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ A y * B y) x =
      partialDeriv μ A x * B x + A x * partialDeriv μ B x := by
  have hAe := differentiableAt_matrix_iff.mp hA
  have hBe := differentiableAt_matrix_iff.mp hB
  have hAB : DifferentiableAt ℝ (fun y ↦ A y * B y) x := by
    rw [differentiableAt_matrix_iff]
    intro i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hAe i k).fun_mul (hBe k j)
  ext i j
  rw [partialDeriv_matrix_apply hAB μ i j]
  simp only [Matrix.add_apply, Matrix.mul_apply]
  have hsum := partialDeriv_sum (f := fun k y ↦ A y i k * B y k j) Finset.univ
    (fun k _ ↦ (hAe i k).fun_mul (hBe k j)) μ
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_mul_scalar (hAe i k) (hBe k j) μ,
    partialDeriv_matrix_apply hA μ i k, partialDeriv_matrix_apply hB μ k j]

/-- Leibniz rule for the coordinate partial derivative of a matrix-vector product `A *ᵥ v`. -/
theorem partialDeriv_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {v : (Fin d → ℝ) → (n → 𝕜)} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ A y *ᵥ v y) x =
      partialDeriv μ A x *ᵥ v x + A x *ᵥ partialDeriv μ v x := by
  have hAe := differentiableAt_matrix_iff.mp hA
  have hve : ∀ k, DifferentiableAt ℝ (fun y ↦ v y k) x := fun k ↦
    (vecEntryCLM (𝕜 := 𝕜) k).differentiableAt.comp x hv
  have hAv : DifferentiableAt ℝ (fun y ↦ A y *ᵥ v y) x := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hAe i k).fun_mul (hve k)
  ext i
  have hcomp_Av : partialDeriv μ (fun y ↦ A y *ᵥ v y) x i =
      partialDeriv μ (fun y ↦ (A y *ᵥ v y) i) x :=
    (partialDeriv_comp_clm (vecEntryCLM (𝕜 := 𝕜) i) hAv μ).symm
  have hcomp_v : ∀ k, partialDeriv μ v x k = partialDeriv μ (fun y ↦ v y k) x := fun k ↦
    (partialDeriv_comp_clm (vecEntryCLM (𝕜 := 𝕜) k) hv μ).symm
  rw [hcomp_Av]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  have hsum := partialDeriv_sum (f := fun k y ↦ A y i k * v y k) Finset.univ
    (fun k _ ↦ (hAe i k).fun_mul (hve k)) μ
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_mul_scalar (hAe i k) (hve k) μ,
    partialDeriv_matrix_apply hA μ i k, hcomp_v k]

/-- Leibniz rule for the coordinate partial derivative of a dot product `u ⬝ᵥ v`. -/
theorem partialDeriv_dotProduct {n : Type*} [Fintype n]
    {u v : (Fin d → ℝ) → (n → 𝕜)} {x : Fin d → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ u y ⬝ᵥ v y) x =
      partialDeriv μ u x ⬝ᵥ v x + u x ⬝ᵥ partialDeriv μ v x := by
  have hue : ∀ k, DifferentiableAt ℝ (fun y ↦ u y k) x := fun k ↦
    (vecEntryCLM (𝕜 := 𝕜) k).differentiableAt.comp x hu
  have hve : ∀ k, DifferentiableAt ℝ (fun y ↦ v y k) x := fun k ↦
    (vecEntryCLM (𝕜 := 𝕜) k).differentiableAt.comp x hv
  have hcomp_u : ∀ k, partialDeriv μ u x k = partialDeriv μ (fun y ↦ u y k) x := fun k ↦
    (partialDeriv_comp_clm (vecEntryCLM (𝕜 := 𝕜) k) hu μ).symm
  have hcomp_v : ∀ k, partialDeriv μ v x k = partialDeriv μ (fun y ↦ v y k) x := fun k ↦
    (partialDeriv_comp_clm (vecEntryCLM (𝕜 := 𝕜) k) hv μ).symm
  simp only [dotProduct]
  have hsum := partialDeriv_sum (f := fun k y ↦ u y k * v y k) Finset.univ
    (fun k _ ↦ (hue k).fun_mul (hve k)) μ
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_mul_scalar (hue k) (hve k) μ, hcomp_u k, hcomp_v k]

/-- `partialDeriv` commutes with conjugate transpose `(·)ᴴ`. -/
theorem partialDeriv_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ (A y)ᴴ) x = (partialDeriv μ A x)ᴴ :=
  partialDeriv_comp_clm (conjTransposeCLM (𝕜 := 𝕜) m n) hA μ

/-- `partialDeriv` commutes with transpose `(·)ᵀ`. -/
theorem partialDeriv_transpose {m n : Type*} [Fintype m] [Fintype n]
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ (A y)ᵀ) x = (partialDeriv μ A x)ᵀ :=
  partialDeriv_comp_clm (transposeCLM (𝕜 := 𝕜) m n) hA μ

/-- `partialDeriv` commutes with `Matrix.trace`. -/
theorem partialDeriv_trace {n : Type*} [Fintype n]
    {A : (Fin d → ℝ) → Matrix n n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ (A y).trace) x = (partialDeriv μ A x).trace :=
  partialDeriv_comp_clm (traceCLM (𝕜 := 𝕜) n) hA μ

/-- Differentiability of a matrix product. -/
theorem differentiableAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : (Fin d → ℝ) → Matrix l m 𝕜} {B : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y ↦ A y * B y) x := by
  rw [differentiableAt_matrix_iff]
  intro i j
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦
    ((differentiableAt_matrix_iff.mp hA) i k).fun_mul ((differentiableAt_matrix_iff.mp hB) k j)

/-- Differentiability of a matrix conjugate transpose. -/
theorem differentiableAt_conjTranspose {m n : Type*} [Finite m] [Finite n]
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y ↦ (A y)ᴴ) x := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact (conjTransposeCLM (𝕜 := 𝕜) m n).differentiableAt.comp x hA

/-- Differentiability of a matrix trace. -/
theorem differentiableAt_trace {n : Type*} [Fintype n]
    {A : (Fin d → ℝ) → Matrix n n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y ↦ (A y).trace) x :=
  (traceCLM (𝕜 := 𝕜) n).differentiableAt.comp x hA

/-- `C^k` regularity of a matrix product. -/
theorem contDiffAt_matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix l m 𝕜} {B : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : ContDiffAt ℝ k A x) (hB : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (fun y ↦ A y * B y) x := by
  rw [contDiffAt_matrix_iff]
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun r _ ↦
    ((contDiffAt_matrix_iff.mp hA) i r).mul ((contDiffAt_matrix_iff.mp hB) r j)

/-- `C^k` regularity of a matrix conjugate transpose. -/
theorem contDiffAt_conjTranspose {m n : Type*} [Fintype m] [Fintype n] {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y ↦ (A y)ᴴ) x :=
  (conjTransposeCLM (𝕜 := 𝕜) m n).contDiff.contDiffAt.comp x hA

/-- `C^k` regularity of a matrix trace. -/
theorem contDiffAt_trace {n : Type*} [Fintype n] {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix n n 𝕜} {x : Fin d → ℝ}
    (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y ↦ (A y).trace) x :=
  (traceCLM (𝕜 := 𝕜) n).contDiff.contDiffAt.comp x hA

/-- `C^k` regularity of a matrix transpose. -/
theorem contDiffAt_transpose {m n : Type*} [Fintype m] [Fintype n] {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y ↦ (A y)ᵀ) x :=
  (transposeCLM (𝕜 := 𝕜) m n).contDiff.contDiffAt.comp x hA

/-- `C^k` regularity of a matrix determinant. -/
theorem contDiffAt_matrix_det {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix n n 𝕜} {x : Fin d → ℝ}
    (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y ↦ (A y).det) x := by
  have hfn : (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, A y (σ i) i := by
    funext y
    exact Matrix.det_apply' (A y)
  rw [hfn]
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ ↦ (contDiffAt_matrix_iff.mp hA) (σ i) i

/-- `C^k` regularity of matrix inversion at a nonsingular matrix. -/
theorem contDiffAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix n n 𝕜} {x : Fin d → ℝ}
    (hA : ContDiffAt ℝ k A x) (hUnit : IsUnit (A x)) :
    ContDiffAt ℝ k (fun y ↦ (A y)⁻¹) x := by
  have hdet : (A x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  have hdet_c : ContDiffAt ℝ k (fun y ↦ ((A y).det)⁻¹) x :=
    (contDiffAt_matrix_det hA).inv hdet
  rw [contDiffAt_matrix_iff]
  intro i j
  have hfn : (fun y ↦ (A y)⁻¹ i j) =
      fun y ↦ ((A y).det)⁻¹ * ((A y).updateRow j (Pi.single i 1)).det := by
    funext y
    simp only [Matrix.inv_def, Matrix.adjugate_apply, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
  rw [hfn]
  refine hdet_c.mul (contDiffAt_matrix_det ?_)
  rw [contDiffAt_matrix_iff]
  intro r c
  by_cases hr : r = j
  · subst hr
    simpa [Matrix.updateRow_self] using contDiffAt_const
  · simpa [Matrix.updateRow_ne hr] using (contDiffAt_matrix_iff.mp hA) r c

/-- Differentiability of `A *ᵥ v`. -/
theorem differentiableAt_mulVec {m n : Type*} [Finite m] [Fintype n]
    {A : (Fin d → ℝ) → Matrix m n 𝕜} {v : (Fin d → ℝ) → (n → 𝕜)} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ A y *ᵥ v y) x := by
  refine differentiableAt_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun k _ ↦
    ((differentiableAt_matrix_iff.mp hA) i k).fun_mul
      ((vecEntryCLM (𝕜 := 𝕜) k).differentiableAt.comp x hv)

/-- Partial derivative of a constant matrix product `C * A`. -/
theorem partialDeriv_const_matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (C : Matrix l m 𝕜) {A : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ C * A y) x = C * partialDeriv μ A x := by
  rw [partialDeriv_matrix_mul (differentiableAt_const C) hA μ, partialDeriv_const,
    Matrix.zero_mul, zero_add]

/-- Partial derivative of a right-multiplied constant matrix `A * C`. -/
theorem partialDeriv_matrix_mul_const {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {A : (Fin d → ℝ) → Matrix l m 𝕜} (C : Matrix m n 𝕜) {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ A y * C) x = partialDeriv μ A x * C := by
  rw [partialDeriv_matrix_mul hA (differentiableAt_const C) μ, partialDeriv_const,
    Matrix.mul_zero, add_zero]

/-- Partial derivative of the commutator `[A, B]`. -/
theorem partialDeriv_matComm {n : Type*} [Fintype n]
    {A B : (Fin d → ℝ) → Matrix n n 𝕜} {x : Fin d → ℝ}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ matComm (A y) (B y)) x =
      matComm (partialDeriv μ A x) (B x) + matComm (A x) (partialDeriv μ B x) := by
  simp only [matComm]
  rw [partialDeriv_sub (differentiableAt_matrix_mul hA hB) (differentiableAt_matrix_mul hB hA),
    partialDeriv_matrix_mul hA hB, partialDeriv_matrix_mul hB hA]
  abel

/-- If `U` is a differentiable unitary-matrix-valued field (`Uᴴ * U = 1`), then
`∂_μ Uᴴ * U + Uᴴ * ∂_μ U = 0`. -/
theorem partialDeriv_conjTranspose_mul_self_of_unitary {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {V : (Fin d → ℝ) → Matrix m n 𝕜} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x) (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    (partialDeriv μ V x)ᴴ * V x + (V x)ᴴ * partialDeriv μ V x = 0 := by
  have h1 : partialDeriv μ (fun y ↦ (V y)ᴴ * V y) x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hIso μ, partialDeriv_const]
  rw [partialDeriv_matrix_mul (differentiableAt_conjTranspose hV) hV μ,
    partialDeriv_conjTranspose hV μ] at h1
  exact h1

/-- If `U` is a differentiable square unitary-matrix-valued field (`U * Uᴴ = 1`), then
`∂_μ U * Uᴴ + U * ∂_μ Uᴴ = 0`. -/
theorem partialDeriv_mul_conjTranspose_self_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : (Fin d → ℝ) → Matrix n n 𝕜} {x : Fin d → ℝ}
    (hU : DifferentiableAt ℝ U x) (hUnit : ∀ᶠ y in nhds x, U y * (U y)ᴴ = 1) (μ : Fin d) :
    partialDeriv μ U x * (U x)ᴴ + U x * (partialDeriv μ U x)ᴴ = 0 := by
  have h1 : partialDeriv μ (fun y ↦ U y * (U y)ᴴ) x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hUnit μ, partialDeriv_const]
  rw [partialDeriv_matrix_mul hU (differentiableAt_conjTranspose hU) μ,
    partialDeriv_conjTranspose hU μ] at h1
  exact h1

end MatrixCalculus

end Papers.arxiv_2210_08222
