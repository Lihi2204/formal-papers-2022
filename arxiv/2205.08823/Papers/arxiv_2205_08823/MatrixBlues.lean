module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method for second-order partial differential equations: application to a nonlinear
   telegrapher equation", arXiv:2205.08823 (v1), https://arxiv.org/abs/2205.08823v1, DOI:
   https://doi.org/10.1016/j.padiff.2022.100392. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix BLUES Function Method for Higher-Order-in-Time PDEs

This module formalizes the matrix BLUES (Beyond Linear Use of Equation Superposition) operator
splitting, matrix exponential Green function kernel, Duhamel integral representation, implicit
residual fixed-point equivalence, residual-channel decoupling, and derivative-tower preservation
from Section 2 and Section 3 of Berx and Indekeu (`arXiv:2205.08823v1`).

## Main declarations

- `Papers.arxiv_2205_08823.companionMatrix`: Companion matrix converting an $n$th-order-in-time
  linear differential operator into a first-order system.
- `Papers.arxiv_2205_08823.linearTimeOp`: First-order linear time evolution operator
  $\mathcal{L}_t \mathbf{U}(x,t) = \partial_t \mathbf{U}(x,t) - A \mathbf{U}(x,t)$.
- `Papers.arxiv_2205_08823.residualOp`: Residual operator
  $\mathcal{R}_x \mathbf{U} = \mathcal{L}_t \mathbf{U} - \mathcal{N}_{t,x} \mathbf{U}$.
- `Papers.arxiv_2205_08823.bluesKernel`: Matrix exponential Green function kernel $\exp(t A)$.
- `Papers.arxiv_2205_08823.bluesDuhamel`: Two-part Duhamel representation combining initial
  conditions $\mathbf{C}(x)$ and external source $\boldsymbol{\varphi}(x,t)$.
- `Papers.arxiv_2205_08823.bluesIter`: Iterative BLUES approximant sequence
  $\mathbf{U}^{(m)}(x,t)$.
- `Papers.arxiv_2205_08823.linearTimeOp_bluesDuhamel`: Verification that `bluesDuhamel` solves
  $\mathcal{L}_t \mathbf{U} = \boldsymbol{\varphi}$ with $\mathbf{U}(x,0) = \mathbf{C}(x)$.
- `Papers.arxiv_2205_08823.blues_fixedPoint_iff_sol`: Exact equivalence between solving the
  nonlinear system $\mathcal{N}_{t,x} \mathbf{U} = \boldsymbol{\psi}$ with initial datum
  $\mathbf{C}$ and solving the implicit BLUES integral equation.
- `Papers.arxiv_2205_08823.bluesIter_channel_decoupling`: Reduction of the BLUES update to
  scalar integration against the last column of the Green function matrix when the residual is
  supported in the final channel.
- `Papers.arxiv_2205_08823.companion_bluesIter_deriv_tower`: Preservation of the time-derivative
  tower $U^{(m)}_{k+1} = \partial_t U^{(m)}_k$ across all BLUES iterates for companion systems.

## Source correspondence

- `BLUES_telegrapher16May_elsarticle.tex`, Section 2 (`sec:BLUES`,
  Eqs. `eq:nonlinear_PDE_scalar`–`eq:zeroth_order`, lines 120–200) and Section 3 channel-decoupling
  remark (line 303).

## Formalization Notes

- In `sec:BLUES` (line 135), the prose writes $U_n = \partial^n u / \partial t^n$ for the last
  component of the $n$-vector $\mathbf{U} = (U_1, \dots, U_n)$; the correct highest derivative in
  an $n$-component first-order companion reduction is $U_n = \partial^{n-1} u / \partial t^{n-1}$
  (as used in Eq. `eq:telegrapher_matrix` for $n = 2$).
-/

namespace Papers.arxiv_2205_08823

open MeasureTheory intervalIntegral
open scoped Matrix

public section

/-- Companion matrix of order `n` with bottom-row coefficients `a : Fin n → ℝ`, placing `1` on
the superdiagonal `i + 1 = j` and `a j` on the last row `i + 1 = n`. -/
def companionMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val then 1
    else if i.val + 1 = n then a j
    else 0

theorem companionMatrix_def {n : ℕ} (a : Fin n → ℝ) :
    companionMatrix a = Matrix.of fun i j ↦
      if i.val + 1 = j.val then 1
      else if i.val + 1 = n then a j
      else 0 := by
  unfold companionMatrix
  rfl

@[simp]
theorem companionMatrix_apply {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    companionMatrix a i j =
      if i.val + 1 = j.val then 1
      else if i.val + 1 = n then a j
      else 0 := by
  unfold companionMatrix
  rfl

/-- Multiplication of `companionMatrix a` by a vector `v` shifts every non-terminal component
`k.castSucc` to `v k.succ`. -/
@[simp]
theorem companionMatrix_mulVec_castSucc {n : ℕ} (a : Fin (n + 1) → ℝ)
    (v : Fin (n + 1) → ℝ) (k : Fin n) :
    (companionMatrix a *ᵥ v) k.castSucc = v k.succ := by
  simp only [Matrix.mulVec, dotProduct, companionMatrix_apply, Fin.val_castSucc]
  have hnot : ¬(k.val + 1 = n + 1) := by omega
  simp only [hnot, ↓reduceIte, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single k.succ]
  · simp
  · intro j _ hj
    have hne : ¬(k.val + 1 = j.val) := by
      intro h
      apply hj
      ext
      exact h.symm
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ k.succ))

/-- Multiplication of `companionMatrix a` by `v` on the last component `Fin.last n` is the inner
product `∑ j, a j * v j`. -/
@[simp]
theorem companionMatrix_mulVec_last {n : ℕ} (a : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    (companionMatrix a *ᵥ v) (Fin.last n) = ∑ j : Fin (n + 1), a j * v j := by
  simp only [Matrix.mulVec, dotProduct, companionMatrix_apply, Fin.val_last]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt : ¬(n + 1 = j.val) := by omega
  simp [hlt]

/-- First-order linear time-evolution operator
$\mathcal{L}_t \mathbf{U}(x,t) = \partial_t \mathbf{U}(x,t) - A \mathbf{U}(x,t)$
(Eq. `eq:linear_operator`). -/
noncomputable def linearTimeOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ) : Fin n → ℝ :=
  deriv (fun s ↦ U x s) t - A *ᵥ U x t

theorem linearTimeOp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → (Fin n → ℝ)) :
    linearTimeOp A U = fun x t ↦ deriv (fun s ↦ U x s) t - A *ᵥ U x t := by
  unfold linearTimeOp
  rfl

@[simp]
theorem linearTimeOp_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ) :
    linearTimeOp A U x t = deriv (fun s ↦ U x s) t - A *ᵥ U x t := by
  unfold linearTimeOp
  rfl

/-- Residual operator $\mathcal{R}_x \mathbf{U} = \mathcal{L} \mathbf{U} - \mathcal{N} \mathbf{U}$
splitting a nonlinear operator $\mathcal{N}$ relative to a linear operator $\mathcal{L}$. -/
def residualOp {n : ℕ} (L N : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (U : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ) : Fin n → ℝ :=
  L U x t - N U x t

theorem residualOp_def {n : ℕ} (L N : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ)) :
    residualOp L N = fun U x t ↦ L U x t - N U x t := by
  unfold residualOp
  rfl

@[simp]
theorem residualOp_apply {n : ℕ} (L N : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (U : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ) :
    residualOp L N U x t = L U x t - N U x t := by
  unfold residualOp
  rfl

/-- Matrix exponential Green function kernel $G(t) = \exp(t A)$ for the constant-coefficient
first-order linear operator $\partial_t - A$. -/
noncomputable def bluesKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • A)

theorem bluesKernel_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bluesKernel A = fun t ↦ NormedSpace.exp (t • A) := by
  unfold bluesKernel
  rfl

@[simp]
theorem bluesKernel_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bluesKernel A 0 = 1 := by
  unfold bluesKernel
  rw [zero_smul]
  exact NormedSpace.exp_zero

theorem bluesKernel_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    bluesKernel A (t + s) = bluesKernel A t * bluesKernel A s := by
  unfold bluesKernel
  rw [add_smul]
  exact Matrix.exp_add_of_commute (t • A) (s • A) (((Commute.refl A).smul_left t).smul_right s)

theorem bluesKernel_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    bluesKernel A (t - s) = bluesKernel A t * bluesKernel A (-s) := by
  rw [sub_eq_add_neg, bluesKernel_add]

@[simp]
theorem bluesKernel_mul_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    bluesKernel A t * bluesKernel A (-t) = 1 := by
  rw [← bluesKernel_add, add_neg_cancel, bluesKernel_zero]

@[simp]
theorem bluesKernel_neg_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    bluesKernel A (-t) * bluesKernel A t = 1 := by
  rw [← bluesKernel_add, neg_add_cancel, bluesKernel_zero]

/-- Right-multiplication derivative $\frac{d}{dt} \exp(t A) = \exp(t A) A$. -/
theorem hasDerivAt_bluesKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (bluesKernel A) (bluesKernel A t * A) t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) A t

/-- Left-multiplication derivative $\frac{d}{dt} \exp(t A) = A \exp(t A)$. -/
theorem hasDerivAt_bluesKernel_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (bluesKernel A) (A * bluesKernel A t) t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t

/-- Derivative of the reversed-time matrix exponential kernel:
$\frac{d}{ds} \exp(-s A) = -\exp(-s A) A$. -/
theorem hasDerivAt_bluesKernel_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    HasDerivAt (fun r ↦ bluesKernel A (-r)) (-(bluesKernel A (-s) * A)) s := by
  have heq : (fun r : ℝ ↦ bluesKernel A (-r)) = fun r ↦ NormedSpace.exp (r • (-A)) := by
    funext r
    simp [bluesKernel, neg_smul, smul_neg]
  rw [heq]
  have hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-A)))
      (NormedSpace.exp (s • (-A)) * (-A)) s := by
    open scoped Matrix.Norms.Operator in
    exact hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
  convert hd using 1
  simp [bluesKernel, neg_smul, smul_neg]

private theorem hasDerivAt_matrix_entry {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (i j : Fin n) :
    HasDerivAt (fun s ↦ M s i j) (M' i j) t :=
  (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j

/-- Entrywise / product continuity of the matrix exponential kernel `bluesKernel A`. -/
theorem continuous_bluesKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (bluesKernel A) :=
  continuous_matrix fun i j ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_matrix_entry (hasDerivAt_bluesKernel A t) i j).continuousAt

private theorem continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_mulVec_of_continuous {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {v : ℝ → (Fin n → ℝ)}
    (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun s ↦ M s *ᵥ v s) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finset_sum_real Finset.univ fun j _ ↦ ?_
  have hMij : Continuous (fun s ↦ M s i j) := hM.matrix_elem i j
  have hvj : Continuous (fun s ↦ v s j) := (continuous_apply j).comp hv
  exact hMij.mul hvj

/-- Duhamel / Green-function solution operator combining initial condition $\mathbf{C}(x)$ and
source $\boldsymbol{\varphi}(x,t)$ (Eq. `eq:linear_solution` in the spatially diagonal case):
$\mathbf{U}(x,t) = \exp(t A)\mathbf{C}(x) + \int_0^t \exp((t-s) A)\boldsymbol{\varphi}(x,s)\,ds$.
-/
noncomputable def bluesDuhamel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → (Fin n → ℝ)) (φ : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ) : Fin n → ℝ :=
  bluesKernel A t *ᵥ C x + ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ φ x s

theorem bluesDuhamel_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → (Fin n → ℝ)) (φ : ℝ → ℝ → (Fin n → ℝ)) :
    bluesDuhamel A C φ = fun x t ↦
      bluesKernel A t *ᵥ C x + ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ φ x s := by
  unfold bluesDuhamel
  rfl

@[simp]
theorem bluesDuhamel_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → (Fin n → ℝ)) (φ : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ) :
    bluesDuhamel A C φ x t =
      bluesKernel A t *ᵥ C x + ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ φ x s := by
  unfold bluesDuhamel
  rfl

theorem bluesDuhamel_init {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → (Fin n → ℝ)) (φ : ℝ → ℝ → (Fin n → ℝ)) (x : ℝ) :
    bluesDuhamel A C φ x 0 = C x := by
  simp [bluesDuhamel]

/-- Factoring $\exp(t A)$ out of `bluesDuhamel` via $\exp((t-s) A) = \exp(t A)\exp(-s A)$. -/
theorem bluesDuhamel_eq_mulVec_factor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → (Fin n → ℝ)) (φ : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ)
    (hφ : Continuous (fun s ↦ φ x s)) :
    bluesDuhamel A C φ x t =
      bluesKernel A t *ᵥ (C x + ∫ s in (0 : ℝ)..t, bluesKernel A (-s) *ᵥ φ x s) := by
  have hint : IntervalIntegrable (fun s ↦ bluesKernel A (-s) *ᵥ φ x s) volume 0 t :=
    (continuous_mulVec_of_continuous
      ((continuous_bluesKernel A).comp continuous_neg) hφ).intervalIntegrable 0 t
  have hcomm :
      ∫ s in (0 : ℝ)..t, bluesKernel A t *ᵥ (bluesKernel A (-s) *ᵥ φ x s) =
      bluesKernel A t *ᵥ (∫ s in (0 : ℝ)..t, bluesKernel A (-s) *ᵥ φ x s) :=
    (Matrix.mulVecLin (bluesKernel A t)).toContinuousLinearMap.intervalIntegral_comp_comm hint
  simp only [bluesDuhamel, Matrix.mulVec_add]
  congr 1
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp [bluesKernel_sub, Matrix.mulVec_mulVec]

private theorem hasDerivAt_mulVec_of_hasDerivAt {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → (Fin n → ℝ)} {v' : Fin n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  have hsum :
      HasDerivAt (fun s ↦ ∑ j : Fin n, M s i j * v s j)
        (∑ j : Fin n, (M' i j * v t j + M t i j * v' j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hMij := hasDerivAt_matrix_entry hM i j
    have hvj : HasDerivAt (fun s ↦ v s j) (v' j) t := (hasDerivAt_pi.mp hv) j
    exact hMij.mul hvj
  convert hsum using 1
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Time-derivative identity for `bluesDuhamel`: when $\boldsymbol{\varphi}(x,\cdot)$ is
continuous, $\partial_t (\text{bluesDuhamel } A\, C\, \varphi\, x)(t) =
A (\text{bluesDuhamel } A\, C\, \varphi\, x\, t) + \boldsymbol{\varphi}(x,t)$. -/
theorem hasDerivAt_bluesDuhamel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → (Fin n → ℝ)) (φ : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ)
    (hφ : Continuous (fun s ↦ φ x s)) :
    HasDerivAt (fun s ↦ bluesDuhamel A C φ x s)
      (A *ᵥ bluesDuhamel A C φ x t + φ x t) t := by
  have heq : (fun s ↦ bluesDuhamel A C φ x s) =
      fun s ↦ bluesKernel A s *ᵥ (C x + ∫ u in (0 : ℝ)..s, bluesKernel A (-u) *ᵥ φ x u) :=
    funext fun s ↦ bluesDuhamel_eq_mulVec_factor A C φ x s hφ
  rw [heq]
  have hcont : Continuous (fun u ↦ bluesKernel A (-u) *ᵥ φ x u) :=
    continuous_mulVec_of_continuous ((continuous_bluesKernel A).comp continuous_neg) hφ
  have hI : HasDerivAt (fun s ↦ C x + ∫ u in (0 : ℝ)..s, bluesKernel A (-u) *ᵥ φ x u)
      (bluesKernel A (-t) *ᵥ φ x t) t :=
    (integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt).const_add (C x)
  have hprod := hasDerivAt_mulVec_of_hasDerivAt (hasDerivAt_bluesKernel_left A t) hI
  convert hprod using 1
  rw [bluesDuhamel_eq_mulVec_factor A C φ x t hφ]
  simp [Matrix.mulVec_mulVec]

/-- `bluesDuhamel` solves the inhomogeneous linear system $\mathcal{L}_t \mathbf{U} =
\boldsymbol{\varphi}$ (Eq. `eq:linear_operator_dirac` for $t \ge 0$). -/
theorem linearTimeOp_bluesDuhamel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → (Fin n → ℝ)) (φ : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ)
    (hφ : Continuous (fun s ↦ φ x s)) :
    linearTimeOp A (bluesDuhamel A C φ) x t = φ x t := by
  rw [linearTimeOp_apply, (hasDerivAt_bluesDuhamel A C φ x t hφ).deriv]
  abel

/-- Fundamental uniqueness / representation identity: any differentiable-in-time trajectory
`U x ·` with continuous $\mathcal{L}_t \mathbf{U}(x,\cdot)$ equals `bluesDuhamel` applied to
its initial value `U x 0` and source $\mathcal{L}_t \mathbf{U}$. -/
theorem eq_bluesDuhamel_of_differentiable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → ℝ → (Fin n → ℝ)) (x t : ℝ)
    (hdiff : ∀ s, DifferentiableAt ℝ (fun r ↦ U x r) s)
    (hcont : Continuous (fun s ↦ linearTimeOp A U x s)) :
    U x t = bluesDuhamel A (fun y ↦ U y 0) (linearTimeOp A U) x t := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ bluesKernel A (-r) *ᵥ U x r)
        (bluesKernel A (-s) *ᵥ linearTimeOp A U x s) s := by
    intro s _
    have hprod := hasDerivAt_mulVec_of_hasDerivAt (hasDerivAt_bluesKernel_neg A s)
      (hdiff s).hasDerivAt
    convert hprod using 1
    rw [linearTimeOp_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.neg_mulVec]
    abel
  have hint : IntervalIntegrable
      (fun s ↦ bluesKernel A (-s) *ᵥ linearTimeOp A U x s) volume 0 t :=
    (continuous_mulVec_of_continuous
      ((continuous_bluesKernel A).comp continuous_neg) hcont).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [neg_zero, bluesKernel_zero, Matrix.one_mulVec] at hftc
  rw [bluesDuhamel_eq_mulVec_factor A (fun y ↦ U y 0) (linearTimeOp A U) x t hcont]
  rw [hftc]
  simp [Matrix.mulVec_mulVec]

/-- BLUES implicit residual equation and fixed-point equivalence (Eqs. `eq:residual_operator_action`
and `eq:nth_order`): for any trajectory $\mathbf{U}$ differentiable in time, $\mathbf{U}$ solves the
nonlinear initial-value problem $\mathcal{N}_{t,x} \mathbf{U} = \boldsymbol{\psi}$ with
$\mathbf{U}(x,0) = \mathbf{C}(x)$ if and only if $\mathbf{U}$ satisfies the BLUES integral
equation $\mathbf{U}(x,t) = \mathbf{U}^{(0)}(x,t) + \int_0^t \exp((t-s) A)
(\mathcal{R}_x \mathbf{U})(x,s)\,ds$ with $\mathcal{R}_x = \mathcal{L}_t - \mathcal{N}_{t,x}$. -/
theorem blues_fixedPoint_iff_sol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (C : ℝ → (Fin n → ℝ)) (ψ : ℝ → ℝ → (Fin n → ℝ))
    (U : ℝ → ℝ → (Fin n → ℝ)) (x : ℝ)
    (hdiff : ∀ t, DifferentiableAt ℝ (fun s ↦ U x s) t)
    (hψ : Continuous (fun t ↦ ψ x t))
    (hR : Continuous (fun t ↦ residualOp (linearTimeOp A) N U x t)) :
    (U x 0 = C x ∧ ∀ t, N U x t = ψ x t) ↔
      ∀ t, U x t = bluesDuhamel A C ψ x t +
        ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ residualOp (linearTimeOp A) N U x s := by
  have hsum_eq : ∀ t,
      bluesDuhamel A C ψ x t +
        ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ residualOp (linearTimeOp A) N U x s =
      bluesDuhamel A C (fun y s ↦ ψ y s + residualOp (linearTimeOp A) N U y s) x t := by
    intro t
    have hk_cont : Continuous (fun s ↦ bluesKernel A (t - s)) :=
      (continuous_bluesKernel A).comp (continuous_const.sub continuous_id)
    have hi1 : IntervalIntegrable (fun s ↦ bluesKernel A (t - s) *ᵥ ψ x s) volume 0 t :=
      (continuous_mulVec_of_continuous hk_cont hψ).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable
        (fun s ↦ bluesKernel A (t - s) *ᵥ residualOp (linearTimeOp A) N U x s) volume 0 t :=
      (continuous_mulVec_of_continuous hk_cont hR).intervalIntegrable 0 t
    simp only [bluesDuhamel_apply, Matrix.mulVec_add]
    rw [intervalIntegral.integral_add hi1 hi2]
    abel
  constructor
  · rintro ⟨hinit, hsol⟩ t
    rw [hsum_eq t]
    have hL : ∀ s, linearTimeOp A U x s = ψ x s + residualOp (linearTimeOp A) N U x s := by
      intro s
      simp [residualOp_apply, hsol s]
    have hL_cont : Continuous (fun s ↦ linearTimeOp A U x s) := by
      simp_rw [hL]
      exact hψ.add hR
    have hrep := eq_bluesDuhamel_of_differentiable A U x t hdiff hL_cont
    rw [hrep]
    simp only [bluesDuhamel_apply, hinit]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hL s]
  · intro hfp
    refine ⟨?_, ?_⟩
    · have h0 := hfp 0
      simp only [bluesDuhamel_init, intervalIntegral.integral_same, add_zero] at h0
      exact h0
    · intro t
      have heq_fun : (fun s ↦ U x s) =
          fun s ↦ bluesDuhamel A C
            (fun y r ↦ ψ y r + residualOp (linearTimeOp A) N U y r) x s :=
        funext fun s ↦ by rw [hfp s, hsum_eq s]
      have hd := hasDerivAt_bluesDuhamel A C
        (fun y r ↦ ψ y r + residualOp (linearTimeOp A) N U y r) x t (hψ.add hR)
      have hderiv_eq : deriv (fun s ↦ U x s) t =
          A *ᵥ U x t + (ψ x t + residualOp (linearTimeOp A) N U x t) := by
        rw [heq_fun, hd.deriv, congrFun heq_fun t]
      funext i
      have hi := congrFun hderiv_eq i
      simp only [residualOp_apply, linearTimeOp_apply, Pi.add_apply, Pi.sub_apply] at hi
      linarith

/-- Iterative BLUES approximant sequence $\mathbf{U}^{(m)}(x,t)$ (Eqs. `eq:nth_order` and
`eq:zeroth_order`):
- $\mathbf{U}^{(0)}(x,t) = \text{bluesDuhamel } A\, \mathbf{C}\, \boldsymbol{\psi}\, x\, t$,
- $\mathbf{U}^{(m+1)}(x,t) = \mathbf{U}^{(0)}(x,t) +
  \int_0^t \exp((t-s) A) (\mathcal{R}_x \mathbf{U}^{(m)})(x,s)\,ds$. -/
noncomputable def bluesIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (C : ℝ → (Fin n → ℝ)) (ψ : ℝ → ℝ → (Fin n → ℝ)) :
    ℕ → ℝ → ℝ → (Fin n → ℝ)
  | 0 => bluesDuhamel A C ψ
  | m + 1 => fun x t ↦ bluesDuhamel A C ψ x t +
      ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ R (bluesIter A R C ψ m) x s

@[simp]
theorem bluesIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (C : ℝ → (Fin n → ℝ)) (ψ : ℝ → ℝ → (Fin n → ℝ)) :
    bluesIter A R C ψ 0 = bluesDuhamel A C ψ := by
  conv_lhs => unfold bluesIter

@[simp]
theorem bluesIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (C : ℝ → (Fin n → ℝ)) (ψ : ℝ → ℝ → (Fin n → ℝ)) (m : ℕ) (x t : ℝ) :
    bluesIter A R C ψ (m + 1) x t =
      bluesDuhamel A C ψ x t +
        ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ R (bluesIter A R C ψ m) x s := by
  conv_lhs => unfold bluesIter

@[simp]
theorem bluesIter_init {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (C : ℝ → (Fin n → ℝ)) (ψ : ℝ → ℝ → (Fin n → ℝ)) (m : ℕ) (x : ℝ) :
    bluesIter A R C ψ m x 0 = C x := by
  cases m with
  | zero => simp
  | succ m => simp

/-- When $\boldsymbol{\psi}$ vanishes on all non-terminal channels `j ≠ Fin.last n`, component `i`
of the zeroth BLUES approximant reduces to the initial contribution plus a scalar integral
against the last column of `bluesKernel A (t - s)`. -/
theorem bluesDuhamel_channel_decoupling {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (C : ℝ → (Fin (n + 1) → ℝ)) (ψ : ℝ → ℝ → (Fin (n + 1) → ℝ))
    (x t : ℝ) (i : Fin (n + 1))
    (hψ_last : ∀ s (j : Fin (n + 1)), j ≠ Fin.last n → ψ x s j = 0)
    (hψ_cont : Continuous (fun s ↦ ψ x s (Fin.last n))) :
    bluesDuhamel A C ψ x t i =
      (bluesKernel A t *ᵥ C x) i +
        ∫ s in (0 : ℝ)..t, bluesKernel A (t - s) i (Fin.last n) * ψ x s (Fin.last n) := by
  have hint_pi : IntervalIntegrable
      (fun s ↦ bluesKernel A (t - s) *ᵥ ψ x s) volume 0 t := by
    have hvec_cont : Continuous (fun s ↦ ψ x s) := by
      rw [continuous_pi_iff]
      intro j
      by_cases hj : j = Fin.last n
      · subst hj; exact hψ_cont
      · have h0 : (fun s ↦ ψ x s j) = fun _ ↦ 0 :=
          funext fun s ↦ hψ_last s j hj
        rw [h0]
        exact continuous_const
    have hk_cont : Continuous (fun s ↦ bluesKernel A (t - s)) :=
      (continuous_bluesKernel A).comp (continuous_const.sub continuous_id)
    exact (continuous_mulVec_of_continuous hk_cont hvec_cont).intervalIntegrable 0 t
  simp only [bluesDuhamel_apply, Pi.add_apply]
  congr 1
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).intervalIntegral_comp_comm
      hint_pi
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i)
      (∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ ψ x s) = _
  rw [← hproj]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (Fin.last n)]
  · intro j _ hj
    rw [hψ_last s j hj, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (Fin.last n)))

/-- Every BLUES iterate $\mathbf{U}^{(m+1)}$ solves the linear problem
$\mathcal{L}_t \mathbf{U}^{(m+1)} = \boldsymbol{\psi} + \mathcal{R}_x \mathbf{U}^{(m)}$. -/
theorem linearTimeOp_bluesIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (R : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (C : ℝ → (Fin n → ℝ)) (ψ : ℝ → ℝ → (Fin n → ℝ)) (m : ℕ) (x t : ℝ)
    (hψ : Continuous (fun s ↦ ψ x s))
    (hR : Continuous (fun s ↦ R (bluesIter A R C ψ m) x s)) :
    linearTimeOp A (bluesIter A R C ψ (m + 1)) x t =
      ψ x t + R (bluesIter A R C ψ m) x t := by
  have heq : (fun s ↦ bluesIter A R C ψ (m + 1) x s) =
      fun s ↦ bluesDuhamel A C (fun y r ↦ ψ y r + R (bluesIter A R C ψ m) y r) x s := by
    funext s
    have hk_cont : Continuous (fun r ↦ bluesKernel A (s - r)) :=
      (continuous_bluesKernel A).comp (continuous_const.sub continuous_id)
    have hi1 : IntervalIntegrable (fun r ↦ bluesKernel A (s - r) *ᵥ ψ x r) volume 0 s :=
      (continuous_mulVec_of_continuous hk_cont hψ).intervalIntegrable 0 s
    have hi2 : IntervalIntegrable
        (fun r ↦ bluesKernel A (s - r) *ᵥ R (bluesIter A R C ψ m) x r) volume 0 s :=
      (continuous_mulVec_of_continuous hk_cont hR).intervalIntegrable 0 s
    simp only [bluesIter_succ, bluesDuhamel_apply, Matrix.mulVec_add]
    rw [intervalIntegral.integral_add hi1 hi2]
    abel
  have hd := hasDerivAt_bluesDuhamel A C
    (fun y r ↦ ψ y r + R (bluesIter A R C ψ m) y r) x t (hψ.add hR)
  rw [linearTimeOp_apply, heq, hd.deriv, congrFun heq t]
  abel

/-- Exact nonlinear PDE residual defect of the $(m+1)$-th BLUES iterate:
$\mathcal{N}_{t,x} \mathbf{U}^{(m+1)} - \boldsymbol{\psi} =
\mathcal{R}_x \mathbf{U}^{(m)} - \mathcal{R}_x \mathbf{U}^{(m+1)}$. -/
theorem bluesIter_defect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : (ℝ → ℝ → (Fin n → ℝ)) → ℝ → ℝ → (Fin n → ℝ))
    (C : ℝ → (Fin n → ℝ)) (ψ : ℝ → ℝ → (Fin n → ℝ)) (m : ℕ) (x t : ℝ)
    (hψ : Continuous (fun s ↦ ψ x s))
    (hR : Continuous (fun s ↦ residualOp (linearTimeOp A) N
      (bluesIter A (residualOp (linearTimeOp A) N) C ψ m) x s)) :
    N (bluesIter A (residualOp (linearTimeOp A) N) C ψ (m + 1)) x t - ψ x t =
      residualOp (linearTimeOp A) N
        (bluesIter A (residualOp (linearTimeOp A) N) C ψ m) x t -
      residualOp (linearTimeOp A) N
        (bluesIter A (residualOp (linearTimeOp A) N) C ψ (m + 1)) x t := by
  have hL := linearTimeOp_bluesIter_succ A (residualOp (linearTimeOp A) N) C ψ m x t hψ hR
  funext i
  have hi := congrFun hL i
  simp only [residualOp_apply, Pi.add_apply, Pi.sub_apply] at hi ⊢
  linarith

/-- Channel decoupling (Section 3, line 303): when the residual operator vanishes on all
non-terminal channels `j ≠ Fin.last n`, each component `i` of $\mathbf{U}^{(m+1)}$ reduces to a
single scalar integral against the `(i, Fin.last n)` entry in the last column of the Green
function matrix `bluesKernel A (t - s)`. -/
theorem bluesIter_channel_decoupling {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (R : (ℝ → ℝ → (Fin (n + 1) → ℝ)) → ℝ → ℝ → (Fin (n + 1) → ℝ))
    (C : ℝ → (Fin (n + 1) → ℝ)) (ψ : ℝ → ℝ → (Fin (n + 1) → ℝ))
    (m : ℕ) (x t : ℝ) (i : Fin (n + 1))
    (hR_last : ∀ s (j : Fin (n + 1)), j ≠ Fin.last n → R (bluesIter A R C ψ m) x s j = 0)
    (hR_cont : Continuous (fun s ↦ R (bluesIter A R C ψ m) x s (Fin.last n))) :
    bluesIter A R C ψ (m + 1) x t i =
      bluesDuhamel A C ψ x t i +
        ∫ s in (0 : ℝ)..t,
          bluesKernel A (t - s) i (Fin.last n) * R (bluesIter A R C ψ m) x s (Fin.last n) := by
  have hint_pi : IntervalIntegrable
      (fun s ↦ bluesKernel A (t - s) *ᵥ R (bluesIter A R C ψ m) x s) volume 0 t := by
    have hvec_cont : Continuous (fun s ↦ R (bluesIter A R C ψ m) x s) := by
      rw [continuous_pi_iff]
      intro j
      by_cases hj : j = Fin.last n
      · subst hj; exact hR_cont
      · have h0 : (fun s ↦ R (bluesIter A R C ψ m) x s j) = fun _ ↦ 0 :=
          funext fun s ↦ hR_last s j hj
        rw [h0]
        exact continuous_const
    have hk_cont : Continuous (fun s ↦ bluesKernel A (t - s)) :=
      (continuous_bluesKernel A).comp (continuous_const.sub continuous_id)
    exact (continuous_mulVec_of_continuous hk_cont hvec_cont).intervalIntegrable 0 t
  simp only [bluesIter_succ, Pi.add_apply]
  congr 1
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).intervalIntegral_comp_comm
      hint_pi
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i)
      (∫ s in (0 : ℝ)..t, bluesKernel A (t - s) *ᵥ R (bluesIter A R C ψ m) x s) = _
  rw [← hproj]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (Fin.last n)]
  · intro j _ hj
    rw [hR_last s j hj, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (Fin.last n)))

/-- Derivative-tower preservation for companion systems (Section 3, line 300 & line 303): when
$A = \text{companionMatrix } a$ on `Fin (n + 2)` and both $\boldsymbol{\psi}$ and $\mathcal{R}_x$
vanish in the derivative-definition channels `0, ..., n` (being supported solely in channel
`Fin.last (n + 1)`), every BLUES iterate $\mathbf{U}^{(m)}$ satisfies
$U^{(m)}_{k+1}(x,t) = \partial_t U^{(m)}_k(x,t)$ for all $k \in \{0, \dots, n\}$ and $m \ge 0$. -/
theorem companion_bluesIter_deriv_tower {n : ℕ} (a : Fin (n + 2) → ℝ)
    (R : (ℝ → ℝ → (Fin (n + 2) → ℝ)) → ℝ → ℝ → (Fin (n + 2) → ℝ))
    (C : ℝ → (Fin (n + 2) → ℝ)) (ψ : ℝ → ℝ → (Fin (n + 2) → ℝ))
    (hψ_zero : ∀ x s (k : Fin (n + 1)), ψ x s k.castSucc = 0)
    (hR_zero : ∀ U x s (k : Fin (n + 1)), R U x s k.castSucc = 0)
    (hψ_cont : ∀ x, Continuous (fun s ↦ ψ x s))
    (hR_cont : ∀ m x, Continuous (fun s ↦ R (bluesIter (companionMatrix a) R C ψ m) x s))
    (m : ℕ) (x t : ℝ) (k : Fin (n + 1)) :
    HasDerivAt (fun s ↦ bluesIter (companionMatrix a) R C ψ m x s k.castSucc)
      (bluesIter (companionMatrix a) R C ψ m x t k.succ) t := by
  cases m with
  | zero =>
    have hd := hasDerivAt_bluesDuhamel (companionMatrix a) C ψ x t (hψ_cont x)
    have hcomp := (hasDerivAt_pi.mp hd) k.castSucc
    simp only [Pi.add_apply, companionMatrix_mulVec_castSucc, hψ_zero x t k, add_zero] at hcomp
    exact hcomp
  | succ m =>
    have heq : (fun s ↦ bluesIter (companionMatrix a) R C ψ (m + 1) x s) =
        fun s ↦ bluesDuhamel (companionMatrix a) C
          (fun y r ↦ ψ y r + R (bluesIter (companionMatrix a) R C ψ m) y r) x s := by
      funext s
      have hk_cont : Continuous (fun r ↦ bluesKernel (companionMatrix a) (s - r)) :=
        (continuous_bluesKernel (companionMatrix a)).comp (continuous_const.sub continuous_id)
      have hi1 : IntervalIntegrable
          (fun r ↦ bluesKernel (companionMatrix a) (s - r) *ᵥ ψ x r) volume 0 s :=
        (continuous_mulVec_of_continuous hk_cont (hψ_cont x)).intervalIntegrable 0 s
      have hi2 : IntervalIntegrable
          (fun r ↦ bluesKernel (companionMatrix a) (s - r) *ᵥ
            R (bluesIter (companionMatrix a) R C ψ m) x r) volume 0 s :=
        (continuous_mulVec_of_continuous hk_cont (hR_cont m x)).intervalIntegrable 0 s
      simp only [bluesIter_succ, bluesDuhamel_apply, Matrix.mulVec_add]
      rw [intervalIntegral.integral_add hi1 hi2]
      abel
    have hd := hasDerivAt_bluesDuhamel (companionMatrix a) C
      (fun y r ↦ ψ y r + R (bluesIter (companionMatrix a) R C ψ m) y r) x t
      ((hψ_cont x).add (hR_cont m x))
    rw [← heq, ← congrFun heq t] at hd
    have hcomp := (hasDerivAt_pi.mp hd) k.castSucc
    simp only [Pi.add_apply, companionMatrix_mulVec_castSucc,
      hψ_zero x t k, hR_zero _ x t k, add_zero] at hcomp
    exact hcomp

end

end Papers.arxiv_2205_08823
