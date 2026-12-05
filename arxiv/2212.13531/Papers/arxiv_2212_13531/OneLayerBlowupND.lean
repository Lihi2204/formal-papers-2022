module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.OneLayerArchitecture
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Higher-Dimensional ($n > 1$) Elliptic Operator and Single-Layer NTK Blow-Up

This module formalizes the `n`-dimensional oscillatory divergence-form elliptic operator
`ellipticOpND`, its product-rule expansion, the `n`-dimensional single-hidden-layer network
(`OneLayerNDParam`, `oneLayerNDNet`, `oneLayerNDRealize`) on `NeuralNetwork.ANN.singleHiddenLayer`,
readout-weight linearity, the sequential `n`-dimensional NTK blow-up theorem
`nD_oneLayer_ntk_blowup_sequential`, and a concrete `n = 2 > 1` non-vacuity witness from Section 3
(`ntk_theory.tex:437–462`) of Arnav Gangal, Luis Kim, and Sean P. Carney, *Physics informed neural
networks for elliptic equations with oscillatory differential operators*, `arXiv:2212.13531v2`
(2023). All results are proved under standard Lean axioms.

## Main declarations

- **Higher-dimensional elliptic operator**: `Papers.arxiv_2212_13531.ellipticOpND`,
  `ellipticOpND_def`, `ellipticOpND_const`, `ellipticOpND_smul`, `ellipticOpND_add`,
  `ellipticOpND_expanded`.
- **$n$-dimensional 1-hidden-layer network**: `OneLayerNDParam`, `oneLayerNDW0`, `oneLayerNDB0`,
  `oneLayerNDW1`, `oneLayerNDB1`, `oneLayerNDNet`, `oneLayerNDRealize`, `oneLayerNDFeature`,
  `oneLayerNDRealize_eq`, `coordDeriv_ellipticOpND_singleHiddenLayer`,
  `coordDeriv_ellipticOpND_oneLayerNDW1`.
- **Higher-dimensional NTK blow-up & non-vacuity**: `nD_oneLayer_ntk_blowup_sequential`,
  `nD_oneLayer_ntk_blowup_nonvacuity`.

## Source correspondence

- `ntk_theory.tex:437–462` (higher-dimensional $n > 1$ remark): `ellipticOpND`,
  `ellipticOpND_expanded`, `OneLayerNDParam`, `coordDeriv_ellipticOpND_singleHiddenLayer`,
  `nD_oneLayer_ntk_blowup_sequential`, `nD_oneLayer_ntk_blowup_nonvacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Matrix Topology

/-! ### Higher-Dimensional $n > 1$ Elliptic Operator and NTK Blow-Up Extension -/

section HigherDimensional

/-- Higher-dimensional oscillatory divergence-form elliptic operator
`L^ε φ(x) = -∑_i ∂_{x_i} (∑_j a_{ij}(x / ε) ∂_{x_j} φ(x))`. -/
noncomputable def ellipticOpND {n : ℕ} (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (eps : ℝ) (phi : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, coordDeriv (fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv phi y j) x i

lemma ellipticOpND_def {n : ℕ} (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (eps : ℝ) (phi : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ellipticOpND a eps phi x =
      -∑ i : Fin n, coordDeriv (fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv phi y j) x i :=
  rfl

/-- `ellipticOpND` annihilates constant functions. -/
theorem ellipticOpND_const {n : ℕ} (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (eps c : ℝ) (x : Fin n → ℝ) : ellipticOpND a eps (fun _ ↦ c) x = 0 := by
  have hcd : ∀ y : Fin n → ℝ, ∀ j : Fin n, coordDeriv (fun _ ↦ c) y j = 0 := fun _ _ ↦ by
    rw [coordDeriv_def, deriv_const]
  have hzero : ∀ i : Fin n, coordDeriv (fun _ : Fin n → ℝ ↦ (0 : ℝ)) x i = 0 := fun _ ↦ by
    rw [coordDeriv_def, deriv_const]
  rw [ellipticOpND_def]; simp_rw [hcd, mul_zero, Finset.sum_const_zero]; simp [hzero]

private lemma coordDeriv_smul {ι_p : Type*} [DecidableEq ι_p] (c : ℝ)
    (phi : (ι_p → ℝ) → ℝ) (y : ι_p → ℝ) (j : ι_p) :
    coordDeriv (c • phi) y j = c * coordDeriv phi y j := by
  rw [coordDeriv_def, coordDeriv_def]; exact deriv_const_mul_field c

/-- `ellipticOpND` commutes with scalar multiplication. -/
theorem ellipticOpND_smul {n : ℕ} (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (eps c : ℝ) (phi : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ellipticOpND a eps (c • phi) x = c * ellipticOpND a eps phi x := by
  rw [ellipticOpND_def, ellipticOpND_def]
  have hterm : ∀ i : Fin n,
      coordDeriv (fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv (c • phi) y j) x i =
        c * coordDeriv
          (fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv phi y j) x i := fun i ↦ by
    rw [show (fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv (c • phi) y j) =
        c • fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv phi y j by
      ext y; simp only [coordDeriv_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring, coordDeriv_smul]
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma diff_proj_nd {ι : Type*} (p : ι) : Differentiable ℝ (fun w : ι → ℝ ↦ w p) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p).differentiable

private lemma differentiableAt_coord_update {ι_p : Type*} [Finite ι_p] [DecidableEq ι_p]
    {phi : (ι_p → ℝ) → ℝ} {y : ι_p → ℝ} (hphi : DifferentiableAt ℝ phi y) (j : ι_p) :
    DifferentiableAt ℝ (fun w ↦ phi (Function.update y j w)) (y j) := by
  let _ := Fintype.ofFinite ι_p
  have hphi' : HasFDerivAt phi (fderiv ℝ phi y) (Function.update y j (y j)) := by
    simpa only [Function.update_eq_self] using hphi.hasFDerivAt
  exact (hphi'.comp (y j) (hasFDerivAt_update (𝕜 := ℝ) (i := j) y (y j))).differentiableAt

private lemma coordDeriv_add {ι_p : Type*} [Finite ι_p] [DecidableEq ι_p]
    {phi psi : (ι_p → ℝ) → ℝ} {y : ι_p → ℝ}
    (hphi : DifferentiableAt ℝ phi y) (hpsi : DifferentiableAt ℝ psi y) (j : ι_p) :
    coordDeriv (phi + psi) y j = coordDeriv phi y j + coordDeriv psi y j := by
  rw [coordDeriv_def, coordDeriv_def, coordDeriv_def]
  exact deriv_add (differentiableAt_coord_update hphi j) (differentiableAt_coord_update hpsi j)

private lemma coordDeriv_sum {ι ι_p : Type*} [Finite ι_p] [DecidableEq ι_p]
    (s : Finset ι) {f : ι → (ι_p → ℝ) → ℝ} {y : ι_p → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) y) (j : ι_p) :
    coordDeriv (∑ k ∈ s, f k) y j = ∑ k ∈ s, coordDeriv (f k) y j := by
  rw [coordDeriv_def, show (fun w ↦ (∑ k ∈ s, f k) (Function.update y j w)) =
      fun w ↦ ∑ k ∈ s, f k (Function.update y j w) by ext w; simp]
  exact deriv_fun_sum fun k hk ↦ differentiableAt_coord_update (hf k hk) j

/-- Additivity of `ellipticOpND` for functions differentiable near `x` with differentiable flux
components along coordinate lines. -/
theorem ellipticOpND_add {n : ℕ} {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {eps : ℝ} {x : Fin n → ℝ} {phi psi : (Fin n → ℝ) → ℝ}
    (hphi : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ phi y)
    (hpsi : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ psi y)
    (hfl₁ : ∀ i : Fin n, DifferentiableAt ℝ (fun w ↦
      ∑ j : Fin n, a (eps⁻¹ • Function.update x i w) i j *
        coordDeriv phi (Function.update x i w) j) (x i))
    (hfl₂ : ∀ i : Fin n, DifferentiableAt ℝ (fun w ↦
      ∑ j : Fin n, a (eps⁻¹ • Function.update x i w) i j *
        coordDeriv psi (Function.update x i w) j) (x i)) :
    ellipticOpND a eps (phi + psi) x =
      ellipticOpND a eps phi x + ellipticOpND a eps psi x := by
  rw [ellipticOpND_def, ellipticOpND_def, ellipticOpND_def]
  have hterm : ∀ i : Fin n,
      coordDeriv (fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv (phi + psi) y j) x i =
        coordDeriv (fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv phi y j) x i +
          coordDeriv (fun y ↦ ∑ j : Fin n, a (eps⁻¹ • y) i j * coordDeriv psi y j) x i :=
    fun i ↦ by
      have htend : Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) := by
        simpa only [Function.update_eq_self] using
          (hasFDerivAt_update (𝕜 := ℝ) (i := i) x (x i)).continuousAt.tendsto
      have hev : (fun w ↦ ∑ j : Fin n, a (eps⁻¹ • Function.update x i w) i j *
            coordDeriv (phi + psi) (Function.update x i w) j) =ᶠ[𝓝 (x i)]
          fun w ↦ (∑ j : Fin n, a (eps⁻¹ • Function.update x i w) i j *
              coordDeriv phi (Function.update x i w) j) +
            ∑ j : Fin n, a (eps⁻¹ • Function.update x i w) i j *
              coordDeriv psi (Function.update x i w) j := by
        filter_upwards [htend hphi, htend hpsi] with w hw₁ hw₂
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [coordDeriv_add hw₁ hw₂ j, mul_add]
      rw [coordDeriv_def, coordDeriv_def, coordDeriv_def, hev.deriv_eq]
      exact deriv_add (hfl₁ i) (hfl₂ i)
  simp_rw [hterm, Finset.sum_add_distrib]; ring

private lemma smul_update_eq {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (i : Fin n) (w : ℝ) :
    c • Function.update x i w = Function.update (c • x) i (c * w) := by
  ext k; by_cases hk : k = i <;> simp [hk]

private lemma hasDerivAt_coord_comp {n : ℕ} {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g y) (i : Fin n) :
    HasDerivAt (fun u ↦ g (Function.update y i u)) (coordDeriv g y i) (y i) := by
  have hg' : HasFDerivAt g (fderiv ℝ g y) (Function.update y i (y i)) := by
    simpa only [Function.update_eq_self] using hg.hasFDerivAt
  have hvec : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) 1 =
      Pi.single (M := fun _ ↦ ℝ) i 1 := by ext j; by_cases hji : j = i <;> simp [hji]
  refine (hg'.comp (y i) (hasFDerivAt_update (𝕜 := ℝ) (i := i) y (y i))).hasDerivAt.congr_deriv ?_
  change (fderiv ℝ g y) ((ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) 1) = _
  rw [hvec, coordDeriv_eq_fderiv_single hg.hasFDerivAt i]

private lemma hasDerivAt_scaled_matrix_entry {n : ℕ}
    {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {eps : ℝ} {x : Fin n → ℝ}
    {i j : Fin n} (ha : DifferentiableAt ℝ (fun z ↦ a z i j) (eps⁻¹ • x)) :
    HasDerivAt (fun w ↦ a (eps⁻¹ • Function.update x i w) i j)
      (eps⁻¹ * coordDeriv (fun z ↦ a z i j) (eps⁻¹ • x) i) (x i) := by
  rw [show (fun w ↦ a (eps⁻¹ • Function.update x i w) i j) =
      fun w ↦ a (Function.update (eps⁻¹ • x) i (eps⁻¹ * w)) i j by ext w; rw [smul_update_eq]]
  have hlin : HasDerivAt (fun w : ℝ ↦ eps⁻¹ * w) eps⁻¹ (x i) := by
    simpa using (hasDerivAt_id (x i)).const_mul eps⁻¹
  exact ((hasDerivAt_coord_comp ha i).comp (x i) hlin).congr_deriv (by simp [mul_comm])

/-- Product-rule expansion of the higher-dimensional oscillatory divergence operator:
`L^ε φ(x) = -∑_{i,j} (a_{ij}(x/ε) ∂_{x_i} ∂_{x_j} φ(x) + ε⁻¹ (∂_{y_i} a_{ij})(x/ε) ∂_{x_j} φ(x))`.
-/
theorem ellipticOpND_expanded {n : ℕ} {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {phi : (Fin n → ℝ) → ℝ} {eps : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ a z i j) (eps⁻¹ • x))
    (hphi : ∀ j : Fin n, DifferentiableAt ℝ (fun y ↦ coordDeriv phi y j) x) :
    ellipticOpND a eps phi x =
      -∑ i : Fin n, ∑ j : Fin n,
        (a (eps⁻¹ • x) i j * coordDeriv (fun y ↦ coordDeriv phi y j) x i +
          eps⁻¹ * coordDeriv (fun z ↦ a z i j) (eps⁻¹ • x) i * coordDeriv phi x j) := by
  rw [ellipticOpND_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordDeriv_def]
  exact (HasDerivAt.fun_sum fun j _ ↦ by
    have hmul := (hasDerivAt_scaled_matrix_entry (ha i j)).mul (hasDerivAt_coord_comp (hphi j) i)
    simp only [Function.update_eq_self] at hmul
    exact hmul.congr_deriv (by ring)).deriv

/-- Parameter index set for an `n`-dimensional single-hidden-layer neural network of hidden width
`d`, comprising `W^{(0)} ∈ ℝ^{d × n}`, `b^{(0)} ∈ ℝ^d`, `W^{(1)} ∈ ℝ^d`, and `b^{(1)} ∈ ℝ`. -/
abbrev OneLayerNDParam (d n : ℕ) : Type := (Fin d × Fin n) ⊕ Fin d ⊕ Fin d ⊕ Unit

namespace OneLayerNDParam
/-- Hidden weight parameter index `W^{(0)}_{k,l}`. -/
def w0 {d n : ℕ} (k : Fin d) (l : Fin n) : OneLayerNDParam d n := Sum.inl (k, l)
/-- Hidden bias parameter index `b^{(0)}_k`. -/
def b0 {d n : ℕ} (k : Fin d) : OneLayerNDParam d n := Sum.inr (Sum.inl k)
/-- Output weight parameter index `W^{(1)}_k`. -/
def w1 {d n : ℕ} (k : Fin d) : OneLayerNDParam d n := Sum.inr (Sum.inr (Sum.inl k))
/-- Output bias parameter index `b^{(1)}`. -/
def b1 {d n : ℕ} : OneLayerNDParam d n := Sum.inr (Sum.inr (Sum.inr Unit.unit))
lemma w0_def {d n : ℕ} (k : Fin d) (l : Fin n) : w0 k l = Sum.inl (k, l) := rfl
lemma b0_def {d n : ℕ} (k : Fin d) : (b0 k : OneLayerNDParam d n) = Sum.inr (Sum.inl k) := rfl
lemma w1_def {d n : ℕ} (k : Fin d) :
    (w1 k : OneLayerNDParam d n) = Sum.inr (Sum.inr (Sum.inl k)) := rfl
lemma b1_def {d n : ℕ} : (b1 : OneLayerNDParam d n) = Sum.inr (Sum.inr (Sum.inr Unit.unit)) := rfl
end OneLayerNDParam

/-- Extract hidden weight matrix `W^{(0)} : Matrix (Fin d) (Fin n) ℝ`. -/
def oneLayerNDW0 {d n : ℕ} (th : OneLayerNDParam d n → ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun k l ↦ th (OneLayerNDParam.w0 k l)
/-- Extract hidden bias vector `b^{(0)} : Fin d → ℝ`. -/
def oneLayerNDB0 {d n : ℕ} (th : OneLayerNDParam d n → ℝ) (k : Fin d) : ℝ :=
  th (OneLayerNDParam.b0 k)
/-- Extract output weight vector `W^{(1)} : Fin d → ℝ`. -/
def oneLayerNDW1 {d n : ℕ} (th : OneLayerNDParam d n → ℝ) (k : Fin d) : ℝ :=
  th (OneLayerNDParam.w1 k)
/-- Extract scalar output bias `b^{(1)} : ℝ`. -/
def oneLayerNDB1 {d n : ℕ} (th : OneLayerNDParam d n → ℝ) : ℝ := th OneLayerNDParam.b1

@[simp, grind =] lemma oneLayerNDW0_apply {d n : ℕ} (th : OneLayerNDParam d n → ℝ) (k : Fin d)
    (l : Fin n) : oneLayerNDW0 th k l = th (OneLayerNDParam.w0 k l) := rfl
@[simp, grind =] lemma oneLayerNDB0_apply {d n : ℕ} (th : OneLayerNDParam d n → ℝ) (k : Fin d) :
    oneLayerNDB0 th k = th (OneLayerNDParam.b0 k) := rfl
@[simp, grind =] lemma oneLayerNDW1_apply {d n : ℕ} (th : OneLayerNDParam d n → ℝ) (k : Fin d) :
    oneLayerNDW1 th k = th (OneLayerNDParam.w1 k) := rfl
@[simp, grind =] lemma oneLayerNDB1_apply {d n : ℕ} (th : OneLayerNDParam d n → ℝ) :
    oneLayerNDB1 th = th OneLayerNDParam.b1 := rfl

/-- Canonical `n`-dimensional single-hidden-layer `NeuralNetwork.ANN`. -/
def oneLayerNDNet {d n : ℕ} (th : OneLayerNDParam d n → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer
    (oneLayerNDW0 th) (oneLayerNDB0 th) (oneLayerNDW1 th) (oneLayerNDB1 th)

lemma oneLayerNDNet_def {d n : ℕ} (th : OneLayerNDParam d n → ℝ) :
    oneLayerNDNet th = NeuralNetwork.ANN.singleHiddenLayer
      (oneLayerNDW0 th) (oneLayerNDB0 th) (oneLayerNDW1 th) (oneLayerNDB1 th) := rfl

/-- `outDim` of `oneLayerNDNet th` is `1 ≠ 0`. -/
instance instNeZeroOutDimOneLayerNDNet {d n : ℕ} (th : OneLayerNDParam d n → ℝ) :
    NeZero (oneLayerNDNet th).outDim := ⟨Nat.one_ne_zero⟩

/-- Scalar realization `u(x; θ)` of `oneLayerNDNet th` with activation `sigma`. -/
def oneLayerNDRealize {d n : ℕ} (sigma : ℝ → ℝ) (th : OneLayerNDParam d n → ℝ)
    (x : Fin n → ℝ) : ℝ := (oneLayerNDNet th).realize sigma x 0

lemma oneLayerNDRealize_def {d n : ℕ} (sigma : ℝ → ℝ) (th : OneLayerNDParam d n → ℝ)
    (x : Fin n → ℝ) : oneLayerNDRealize sigma th x = (oneLayerNDNet th).realize sigma x 0 := rfl

/-- Hidden-unit feature function `g_μ(x; θ) = σ((W^{(0)} x)_μ + b^{(0)}_μ)`. -/
def oneLayerNDFeature {d n : ℕ} (sigma : ℝ → ℝ) (th : OneLayerNDParam d n → ℝ)
    (μ : Fin d) (x : Fin n → ℝ) : ℝ :=
  sigma ((oneLayerNDW0 th).mulVec x μ + oneLayerNDB0 th μ)

lemma oneLayerNDFeature_def {d n : ℕ} (sigma : ℝ → ℝ) (th : OneLayerNDParam d n → ℝ)
    (μ : Fin d) (x : Fin n → ℝ) :
    oneLayerNDFeature sigma th μ x = sigma ((oneLayerNDW0 th).mulVec x μ + oneLayerNDB0 th μ) := rfl

/-- Explicit expansion of `oneLayerNDRealize` in terms of `oneLayerNDFeature`. -/
theorem oneLayerNDRealize_eq {d n : ℕ} (sigma : ℝ → ℝ) (th : OneLayerNDParam d n → ℝ)
    (x : Fin n → ℝ) :
    oneLayerNDRealize sigma th x =
      ∑ k : Fin d, oneLayerNDW1 th k * oneLayerNDFeature sigma th k x + oneLayerNDB1 th := by
  change (NeuralNetwork.ANN.singleHiddenLayer
    (oneLayerNDW0 th) (oneLayerNDB0 th) (oneLayerNDW1 th) (oneLayerNDB1 th)).realize
    sigma x 0 = _
  rw [NeuralNetwork.ANN.realize_singleHiddenLayer]; rfl

private lemma hasDerivAt_singleLayerAffine {n : ℕ} (w : Fin n → ℝ) (b : ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun u ↦ w ⬝ᵥ Function.update x j u + b) (w j) (x j) := by
  have hfun : (fun u ↦ w ⬝ᵥ Function.update x j u + b) =
      fun u ↦ (∑ k ∈ Finset.univ.erase j, w k * x k) + w j * u + b := by
    ext u
    simp only [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    ring
  rw [hfun]
  simpa using (((hasDerivAt_id (x j)).const_mul (w j)).const_add
    (∑ k ∈ Finset.univ.erase j, w k * x k)).add_const b

private lemma differentiable_singleLayerFeature {n : ℕ} {sigma : ℝ → ℝ}
    (hσ : Differentiable ℝ sigma) (w : Fin n → ℝ) (b : ℝ) :
    Differentiable ℝ (fun y : Fin n → ℝ ↦ sigma (w ⬝ᵥ y + b)) :=
  hσ.comp ((Differentiable.fun_sum fun j _ ↦ (diff_proj_nd j).const_mul (w j)).add
    (differentiable_const b))

private lemma coordDeriv_singleLayerFeature {n : ℕ} {sigma : ℝ → ℝ}
    (hσ : Differentiable ℝ sigma) (w : Fin n → ℝ) (b : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    coordDeriv (fun z ↦ sigma (w ⬝ᵥ z + b)) y j = deriv sigma (w ⬝ᵥ y + b) * w j := by
  rw [coordDeriv_def]
  simpa only [Function.comp_def, Function.update_eq_self] using
    ((hσ (w ⬝ᵥ Function.update y j (y j) + b)).hasDerivAt.comp (y j)
      (hasDerivAt_singleLayerAffine w b y j)).deriv

private lemma differentiable_coordDeriv_singleLayerFeature {n : ℕ} {sigma : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 sigma) (w : Fin n → ℝ) (b : ℝ) (j : Fin n) :
    Differentiable ℝ (fun y : Fin n → ℝ ↦ coordDeriv (fun z ↦ sigma (w ⬝ᵥ z + b)) y j) := by
  rw [show (fun y : Fin n → ℝ ↦ coordDeriv (fun z ↦ sigma (w ⬝ᵥ z + b)) y j) =
      fun y ↦ deriv sigma (w ⬝ᵥ y + b) * w j from
      funext fun y ↦ coordDeriv_singleLayerFeature (hσ.differentiable (by norm_num)) w b y j]
  exact (differentiable_singleLayerFeature hσ.differentiable_deriv_two w b).mul_const (w j)

private lemma coordDeriv_coordDeriv_singleLayerFeature {n : ℕ} {sigma : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 sigma) (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    coordDeriv (fun y ↦ coordDeriv (fun z ↦ sigma (w ⬝ᵥ z + b)) y j) x i =
      deriv (deriv sigma) (w ⬝ᵥ x + b) * w j * w i := by
  rw [show (fun y ↦ coordDeriv (fun z ↦ sigma (w ⬝ᵥ z + b)) y j) =
      fun y ↦ deriv sigma (w ⬝ᵥ y + b) * w j from
      funext fun y ↦ coordDeriv_singleLayerFeature (hσ.differentiable (by norm_num)) w b y j,
    coordDeriv_def]
  have hd : HasDerivAt (fun u ↦ deriv sigma (w ⬝ᵥ Function.update x i u + b))
      (deriv (deriv sigma) (w ⬝ᵥ x + b) * w i) (x i) := by
    simpa only [Function.comp_def, Function.update_eq_self] using
      (hσ.differentiable_deriv_two (w ⬝ᵥ Function.update x i (x i) + b)).hasDerivAt.comp (x i)
        (hasDerivAt_singleLayerAffine w b x i)
  exact ((hd.mul_const (w j)).deriv).trans (by ring)

private lemma ellipticOpND_singleHiddenLayer_eq {d n : ℕ}
    {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {sigma : ℝ → ℝ}
    (W₁ : Matrix (Fin d) (Fin n) ℝ) (b₁ w₂ : Fin d → ℝ) (b₂ : ℝ) {eps : ℝ}
    {x : Fin n → ℝ} (ha : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ a z i j) (eps⁻¹ • x))
    (hσ : ContDiff ℝ 2 sigma) :
    ellipticOpND a eps
        (fun y ↦ (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realize sigma y 0) x =
      ∑ k : Fin d, w₂ k * ellipticOpND a eps (fun y ↦ sigma ((W₁.mulVec y) k + b₁ k)) x := by
  have hσ1 : Differentiable ℝ sigma := hσ.differentiable (by norm_num)
  let feat : Fin d → (Fin n → ℝ) → ℝ := fun k y ↦ sigma (W₁ k ⬝ᵥ y + b₁ k)
  let u : (Fin n → ℝ) → ℝ := fun y ↦ ∑ k : Fin d, w₂ k * feat k y + b₂
  have hreal : (fun y : Fin n → ℝ ↦
      (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realize sigma y 0) = u := by
    ext y; rw [NeuralNetwork.ANN.realize_singleHiddenLayer]; rfl
  have hfeat_diff : ∀ k : Fin d, Differentiable ℝ (feat k) := fun k ↦
    differentiable_singleLayerFeature hσ1 (W₁ k) (b₁ k)
  have hu_cd : ∀ y j, coordDeriv u y j = ∑ k : Fin d, w₂ k * coordDeriv (feat k) y j := fun y j ↦ by
    rw [show u = (∑ k : Fin d, w₂ k • feat k) + fun _ ↦ b₂ by
        ext z; simp [u, Pi.smul_apply, smul_eq_mul],
      coordDeriv_add (DifferentiableAt.sum fun k _ ↦ (hfeat_diff k y).const_smul (w₂ k))
        (differentiableAt_const b₂) j, show coordDeriv (fun _ : Fin n → ℝ ↦ b₂) y j = 0 by
        rw [coordDeriv_def, deriv_const], add_zero,
      coordDeriv_sum Finset.univ fun k _ ↦ (hfeat_diff k y).const_smul _]
    exact Finset.sum_congr rfl fun k _ ↦ coordDeriv_smul (w₂ k) (feat k) y j
  have hu_cd_diff : ∀ j : Fin n, DifferentiableAt ℝ (fun y ↦ coordDeriv u y j) x := fun j ↦ by
    rw [show (fun y ↦ coordDeriv u y j) = fun y ↦ ∑ k : Fin d, w₂ k * coordDeriv (feat k) y j
      from funext fun y ↦ hu_cd y j]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiable_coordDeriv_singleLayerFeature hσ (W₁ k) (b₁ k) j x).const_mul (w₂ k)
  have hu_cd2 : ∀ i j : Fin n, coordDeriv (fun y ↦ coordDeriv u y j) x i =
      ∑ k : Fin d, w₂ k * coordDeriv (fun y ↦ coordDeriv (feat k) y j) x i := fun i j ↦ by
    rw [show (fun y ↦ coordDeriv u y j) = ∑ k : Fin d, w₂ k • fun y ↦ coordDeriv (feat k) y j
        from by ext y; simp [hu_cd y j, Pi.smul_apply, smul_eq_mul],
      coordDeriv_sum Finset.univ fun k _ ↦
        (differentiable_coordDeriv_singleLayerFeature hσ (W₁ k) (b₁ k) j x).const_smul _]
    exact Finset.sum_congr rfl fun k _ ↦ coordDeriv_smul _ _ x i
  rw [hreal, ellipticOpND_expanded ha hu_cd_diff]; simp_rw [hu_cd2, hu_cd, Finset.mul_sum]
  have h1 : ∀ i j : Fin n,
      ((∑ k : Fin d, a (eps⁻¹ • x) i j *
          (w₂ k * coordDeriv (fun y ↦ coordDeriv (feat k) y j) x i)) +
        ∑ k : Fin d, (eps⁻¹ * coordDeriv (fun z ↦ a z i j) (eps⁻¹ • x) i) *
          (w₂ k * coordDeriv (feat k) x j)) =
      ∑ k : Fin d, w₂ k * (a (eps⁻¹ • x) i j *
          coordDeriv (fun y ↦ coordDeriv (feat k) y j) x i +
        eps⁻¹ * coordDeriv (fun z ↦ a z i j) (eps⁻¹ • x) i * coordDeriv (feat k) x j) :=
    fun _ _ ↦ (Finset.sum_add_distrib (s := Finset.univ)).symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [h1]
  rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, w₂ k * (a (eps⁻¹ • x) i j *
      coordDeriv (fun y ↦ coordDeriv (feat k) y j) x i +
      eps⁻¹ * coordDeriv (fun z ↦ a z i j) (eps⁻¹ • x) i * coordDeriv (feat k) x j)) =
      ∑ k : Fin d, w₂ k * ∑ i : Fin n, ∑ j : Fin n, (a (eps⁻¹ • x) i j *
        coordDeriv (fun y ↦ coordDeriv (feat k) y j) x i +
        eps⁻¹ * coordDeriv (fun z ↦ a z i j) (eps⁻¹ • x) i * coordDeriv (feat k) x j) by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm]
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ = w₂ k * ellipticOpND a eps (feat k) x
  rw [ellipticOpND_expanded ha fun j ↦
    differentiable_coordDeriv_singleLayerFeature hσ (W₁ k) (b₁ k) j x]; ring

/-- Partial derivative with respect to output weight `w₂ μ` of `ANN.singleHiddenLayer`:
`∂_{w₂ μ} L^ε u(x; θ) = L^ε g_μ(x; θ)`. -/
theorem coordDeriv_ellipticOpND_singleHiddenLayer {d n : ℕ}
    {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {sigma : ℝ → ℝ}
    (W₁ : Matrix (Fin d) (Fin n) ℝ) (b₁ w₂ : Fin d → ℝ) (b₂ : ℝ) {eps : ℝ}
    {x : Fin n → ℝ} (ha : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ a z i j) (eps⁻¹ • x))
    (hσ : ContDiff ℝ 2 sigma) (μ : Fin d) :
    coordDeriv (fun w ↦ ellipticOpND a eps
      (fun y ↦ (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w b₂).realize sigma y 0) x) w₂ μ =
      ellipticOpND a eps (fun y ↦ sigma ((W₁.mulVec y) μ + b₁ μ)) x := by
  rw [coordDeriv_def]
  have hfn : (fun v ↦ ellipticOpND a eps (fun y ↦
      (NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ (Function.update w₂ μ v) b₂).realize sigma y 0)
      x) = fun v ↦ (∑ k ∈ Finset.univ.erase μ,
        w₂ k * ellipticOpND a eps (fun y ↦ sigma ((W₁.mulVec y) k + b₁ k)) x) +
      v * ellipticOpND a eps (fun y ↦ sigma ((W₁.mulVec y) μ + b₁ μ)) x := by
    ext v
    rw [ellipticOpND_singleHiddenLayer_eq W₁ b₁ (Function.update w₂ μ v) b₂ ha hσ,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ), Function.update_self, add_comm]
    exact congrArg (· + v * _) (Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  rw [hfn]
  exact (((hasDerivAt_id (w₂ μ)).mul_const
    (ellipticOpND a eps (fun y ↦ sigma ((W₁.mulVec y) μ + b₁ μ)) x)).const_add _ |>.congr_deriv
    (by simp)).deriv

/-- Partial derivative of `ellipticOpND a eps (oneLayerNDRealize sigma w) x` with respect to
output weight `W^{(1)}_μ`. -/
theorem coordDeriv_ellipticOpND_oneLayerNDW1 {d n : ℕ}
    {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {sigma : ℝ → ℝ}
    (th : OneLayerNDParam d n → ℝ) {eps : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ a z i j) (eps⁻¹ • x))
    (hσ : ContDiff ℝ 2 sigma) (μ : Fin d) :
    coordDeriv (fun w ↦ ellipticOpND a eps (oneLayerNDRealize sigma w) x)
        th (OneLayerNDParam.w1 μ) =
      ellipticOpND a eps (oneLayerNDFeature sigma th μ) x := by
  have hfn : (fun v ↦ ellipticOpND a eps
      (oneLayerNDRealize sigma (Function.update th (OneLayerNDParam.w1 μ) v)) x) =
      fun v ↦ ellipticOpND a eps (fun y ↦ (NeuralNetwork.ANN.singleHiddenLayer
        (oneLayerNDW0 th) (oneLayerNDB0 th) (Function.update (oneLayerNDW1 th) μ v)
        (oneLayerNDB1 th)).realize sigma y 0) x := by
    ext v; congr 1; ext y
    change (NeuralNetwork.ANN.singleHiddenLayer (oneLayerNDW0 _) (oneLayerNDB0 _)
      (oneLayerNDW1 _) (oneLayerNDB1 _)).realize sigma y 0 = _
    rw [NeuralNetwork.ANN.realize_singleHiddenLayer, NeuralNetwork.ANN.realize_singleHiddenLayer]
    rw [show oneLayerNDW1 (Function.update th (OneLayerNDParam.w1 μ) v) =
        Function.update (oneLayerNDW1 th) μ v by
      ext k; by_cases hk : k = μ
      · subst hk; simp
      · have hne : (OneLayerNDParam.w1 k : OneLayerNDParam d n) ≠ OneLayerNDParam.w1 μ := by
          simp [OneLayerNDParam.w1, hk]
        simp [hne, hk]]; rfl
  rw [coordDeriv_def, hfn]
  exact coordDeriv_ellipticOpND_singleHiddenLayer
    (oneLayerNDW0 th) (oneLayerNDB0 th) (oneLayerNDW1 th) (oneLayerNDB1 th) ha hσ μ

private lemma continuous_bound_Icc_nd {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |z| ≤ R → |f z| ≤ M := by
  by_cases hR : 0 ≤ R
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have hfz : |f z| ≤ M := by simpa [Real.norm_eq_abs] using hM z (abs_le.mp hz)
    exact hfz.trans (le_max_left M 0)
  · exact ⟨0, le_rfl, fun z hz ↦ False.elim (hR ((abs_nonneg z).trans hz))⟩

open scoped Matrix.Norms.Frobenius in
private lemma tendsto_nd_ntk_of_abs_coordDeriv {ι_c ι_b ι_p ι : Type*}
    [Fintype ι_c] [Fintype ι_b] [Fintype ι_p] [DecidableEq ι_p]
    {N_c : ℝ} (hNc : 0 < N_c) (N_b lam : ℝ) {F : Filter ι}
    (opPts : ι → (ι_p → ℝ) → ι_c → ℝ) (bPts : ι → (ι_p → ℝ) → ι_b → ℝ)
    (th : ι → ι_p → ℝ) (α : ι_c) (l : ι_p) (feat : ι → ℝ)
    (hfeat_top : Tendsto (fun x ↦ |feat x|) F atTop)
    (hfeat_eq : ∀ x : ι, coordDeriv (fun w ↦ opPts x w α) (th x) l = feat x) :
    Tendsto (fun x ↦ ntkUU N_c (opPts x) (th x) α α) F atTop ∧
      Tendsto (fun x ↦ ‖ntkMatrix N_c N_b lam (opPts x) (bPts x) (th x)‖) F atTop := by
  have hsq_top : Tendsto (fun x ↦ (feat x) ^ 2 / N_c) F atTop := by
    have hpow : Tendsto (fun x ↦ |feat x| ^ 2 / N_c) F atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hfeat_top).atTop_div_const hNc
    simpa only [Function.comp_apply, sq_abs] using hpow
  have huu_top : Tendsto (fun x ↦ ntkUU N_c (opPts x) (th x) α α) F atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) hsq_top
    rw [← hfeat_eq x]; exact sq_coordDeriv_div_le_ntkUU_diag hNc (opPts x) (th x) α l
  exact ⟨huu_top, tendsto_atTop_mono (fun x ↦ (le_abs_self _).trans
    (abs_ntkUU_diag_le_frobenius_ntkMatrix N_c N_b lam (opPts x) (bPts x) (th x) α)) huu_top⟩

open scoped Matrix.Norms.Frobenius in
/-- Higher-dimensional ($n > 1$) extension of the oscillatory NTK blow-up theorem: along a
sequence `ε_k ↓ 0` at which `a(x_α / ε_k)` remains bounded, parameters stay uniformly bounded,
and `|(1 / ε_k) ∑_ν (∑_i ∂_{y_i} a_{iν}(x_α / ε_k)) σ'(...) W^{(0)}_{μν}| → ∞`, both
`(K^{ε_k}_{uu})_{αα}(t)` and `‖K^{ε_k}(t)‖_F` diverge to `∞`. -/
theorem nD_oneLayer_ntk_blowup_sequential {d n : ℕ} {ι_c ι_b : Type*}
    [Fintype ι_c] [Fintype ι_b] (N_b lam : ℝ) (pts_b : ι_b → Fin n → ℝ)
    {N_c : ℝ} {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {sigma : ℝ → ℝ}
    {pts_c : ι_c → Fin n → ℝ} {th : ℝ → ℝ → OneLayerNDParam d n → ℝ}
    {epsSeq : ℕ → ℝ} {eps0 T C t : ℝ} {α : ι_c}
    (hNc : 0 < N_c) (hσ : ContDiff ℝ 2 sigma)
    (ha : ∀ k : ℕ, ∀ i j : Fin n,
      DifferentiableAt ℝ (fun z ↦ a z i j) ((epsSeq k)⁻¹ • pts_c α))
    (ha_bd : ∃ Ma : ℝ, ∀ k : ℕ, ∀ i j : Fin n, |a ((epsSeq k)⁻¹ • pts_c α) i j| ≤ Ma)
    (heps0 : 0 < eps0) (ht : t ∈ Set.Icc 0 T)
    (hseq_tend : Tendsto epsSeq atTop (𝓝[>] 0))
    (hbound : ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T,
      ∀ p : OneLayerNDParam d n, |th eps τ p| ≤ C)
    (μ : Fin d)
    (hdiv_top : Tendsto (fun k : ℕ ↦ |(1 / epsSeq k) * ∑ nu : Fin n,
      (∑ i : Fin n, coordDeriv (fun y ↦ a y i nu) ((epsSeq k)⁻¹ • pts_c α) i) *
        deriv sigma (((oneLayerNDW0 (th (epsSeq k) t)).mulVec (pts_c α)) μ +
          oneLayerNDB0 (th (epsSeq k) t) μ) *
        oneLayerNDW0 (th (epsSeq k) t) μ nu|) atTop atTop) :
    Tendsto (fun k ↦ ntkUU N_c
        (fun w i ↦ ellipticOpND a (epsSeq k) (oneLayerNDRealize sigma w) (pts_c i))
        (th (epsSeq k) t) α α) atTop atTop ∧
      Tendsto (fun k ↦ ‖ntkMatrix N_c N_b lam
        (fun w i ↦ ellipticOpND a (epsSeq k) (oneLayerNDRealize sigma w) (pts_c i))
        (fun w j ↦ oneLayerNDRealize sigma w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop := by
  obtain ⟨Ma, hMa⟩ := ha_bd
  have hσ1 : Differentiable ℝ sigma := hσ.differentiable (by norm_num)
  have hev_eps : ∀ᶠ k : ℕ in atTop, epsSeq k ∈ Set.Ioo 0 eps0 :=
    hseq_tend (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds heps0))
  let R : ℝ := max C 0 * (∑ l : Fin n, |pts_c α l|) + max C 0
  obtain ⟨M₂, hM₂_nn, hM₂⟩ :=
    continuous_bound_Icc_nd ((hσ.deriv' (n := 1)).continuous_deriv (by norm_num)) R
  let B : ℝ := ((n : ℝ) * (n : ℝ)) * (max Ma 0 * (M₂ * (max C 0) ^ 2))
  have hlin_top : Tendsto (fun k : ℕ ↦ |(1 / epsSeq k) * ∑ nu : Fin n,
      (∑ i : Fin n, coordDeriv (fun y ↦ a y i nu) ((epsSeq k)⁻¹ • pts_c α) i) *
        deriv sigma (((oneLayerNDW0 (th (epsSeq k) t)).mulVec (pts_c α)) μ +
          oneLayerNDB0 (th (epsSeq k) t) μ) *
        oneLayerNDW0 (th (epsSeq k) t) μ nu| - B) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hdiv_top (Filter.Ici_mem_atTop (M + B))] with k hk
    change M + B ≤ _ at hk; linarith
  have hle_op : ∀ᶠ k : ℕ in atTop, |(1 / epsSeq k) * ∑ nu : Fin n,
        (∑ i : Fin n, coordDeriv (fun y ↦ a y i nu) ((epsSeq k)⁻¹ • pts_c α) i) *
          deriv sigma (((oneLayerNDW0 (th (epsSeq k) t)).mulVec (pts_c α)) μ +
            oneLayerNDB0 (th (epsSeq k) t) μ) *
          oneLayerNDW0 (th (epsSeq k) t) μ nu| - B ≤
        |ellipticOpND a (epsSeq k) (oneLayerNDFeature sigma (th (epsSeq k) t) μ) (pts_c α)| := by
    filter_upwards [hev_eps] with k hk
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbound (epsSeq k) hk t ht OneLayerNDParam.b1)
    have hCmax : max C 0 = C := max_eq_left hC0
    let w := oneLayerNDW0 (th (epsSeq k) t) μ
    let b := oneLayerNDB0 (th (epsSeq k) t) μ
    have hw_bd : ∀ j : Fin n, |w j| ≤ C := fun j ↦
      hbound (epsSeq k) hk t ht (OneLayerNDParam.w0 μ j)
    have hb_bd : |b| ≤ C := hbound (epsSeq k) hk t ht (OneLayerNDParam.b0 μ)
    let z := w ⬝ᵥ pts_c α + b
    have hzR : |z| ≤ R := by
      dsimp only [z, R]; rw [hCmax]
      calc |w ⬝ᵥ pts_c α + b| ≤ |w ⬝ᵥ pts_c α| + |b| := abs_add_le _ _
        _ ≤ (∑ j : Fin n, C * |pts_c α j|) + C := by
            gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw_bd j) (abs_nonneg _))
        _ = C * (∑ j : Fin n, |pts_c α j|) + C := by rw [← Finset.mul_sum]
    rw [show oneLayerNDFeature sigma (th (epsSeq k) t) μ = fun y ↦ sigma (w ⬝ᵥ y + b) from rfl,
      ellipticOpND_expanded (ha k) fun j ↦
        differentiable_coordDeriv_singleLayerFeature hσ w b j (pts_c α), abs_neg]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
          (a ((epsSeq k)⁻¹ • pts_c α) i j *
            coordDeriv (fun y ↦ coordDeriv (fun z ↦ sigma (w ⬝ᵥ z + b)) y j) (pts_c α) i +
            (epsSeq k)⁻¹ * coordDeriv (fun z ↦ a z i j) ((epsSeq k)⁻¹ • pts_c α) i *
              coordDeriv (fun z ↦ sigma (w ⬝ᵥ z + b)) (pts_c α) j)) =
        (∑ i : Fin n, ∑ j : Fin n,
          a ((epsSeq k)⁻¹ • pts_c α) i j * (deriv (deriv sigma) z * w j * w i)) +
        (1 / epsSeq k) * ∑ nu : Fin n, (∑ i : Fin n,
          coordDeriv (fun y ↦ a y i nu) ((epsSeq k)⁻¹ • pts_c α) i) * deriv sigma z * w nu := by
      simp_rw [Finset.sum_add_distrib, coordDeriv_coordDeriv_singleLayerFeature hσ w b,
        coordDeriv_singleLayerFeature hσ1 w b]
      congr 1; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun nu _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [one_div]; ring
    have h2_bd : |∑ i : Fin n, ∑ j : Fin n,
        a ((epsSeq k)⁻¹ • pts_c α) i j * (deriv (deriv sigma) z * w j * w i)| ≤ B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum (g := fun _ ↦ max Ma 0 * (M₂ * (max C 0) ^ 2)) fun j _ ↦ ?_).trans_eq
        (by simp [B, mul_assoc])))
      rw [abs_mul, abs_mul, abs_mul, hCmax]
      have ha_ij := (hMa k i j).trans (le_max_left Ma 0)
      have hd2 := hM₂ z hzR; have hwj := hw_bd j; have hwi := hw_bd i
      have hM₂C : 0 ≤ M₂ * C := mul_nonneg hM₂_nn hC0
      calc |a ((epsSeq k)⁻¹ • pts_c α) i j| * (|deriv (deriv sigma) z| * |w j| * |w i|)
            ≤ max Ma 0 * (M₂ * C * C) := by gcongr
        _ = max Ma 0 * (M₂ * C ^ 2) := by ring
    rw [hsplit]
    have hrev := abs_sub_abs_le_abs_add
      ((1 / epsSeq k) * ∑ nu : Fin n, (∑ i : Fin n,
        coordDeriv (fun y ↦ a y i nu) ((epsSeq k)⁻¹ • pts_c α) i) * deriv sigma z * w nu)
      (∑ i : Fin n, ∑ j : Fin n,
        a ((epsSeq k)⁻¹ • pts_c α) i j * (deriv (deriv sigma) z * w j * w i))
    rw [add_comm] at hrev
    change |1 / epsSeq k * ∑ nu : Fin n, (∑ i : Fin n,
      coordDeriv (fun y ↦ a y i nu) ((epsSeq k)⁻¹ • pts_c α) i) * deriv sigma z * w nu| - B ≤ _
    linarith
  exact tendsto_nd_ntk_of_abs_coordDeriv hNc N_b lam
    (fun k w i ↦ ellipticOpND a (epsSeq k) (oneLayerNDRealize sigma w) (pts_c i))
    (fun _ w j ↦ oneLayerNDRealize sigma w (pts_b j))
    (fun k ↦ th (epsSeq k) t) α (OneLayerNDParam.w1 μ)
    (fun k ↦ ellipticOpND a (epsSeq k) (oneLayerNDFeature sigma (th (epsSeq k) t) μ) (pts_c α))
    (tendsto_atTop_mono' atTop hle_op hlin_top)
    (fun k ↦ coordDeriv_ellipticOpND_oneLayerNDW1 (th (epsSeq k) t) (ha k) hσ μ)

private noncomputable def ndOscMatrix (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 + Real.cos (2 * Real.pi * y 0)
    else if i = j then 1 else 0

private def ndZeroOutParam : OneLayerNDParam 1 2 → ℝ :=
  Sum.elim (fun kl ↦ if kl.2 = 0 then 1 else 0) (fun _ ↦ 0)

open scoped Matrix.Norms.Frobenius in
/-- Intended-domain non-vacuity witness for `nD_oneLayer_ntk_blowup_sequential` in genuine
higher dimension `n = 2 > 1`, with diagonal oscillatory conductivity `ndOscMatrix`, `Real.tanh`
activation, collocation point `(1, 0)`, and `ε_k = 1 / (k + 1 / 4) ↓ 0`. -/
theorem nD_oneLayer_ntk_blowup_nonvacuity :
    ∃ (n : ℕ) (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (pts_c : Fin 1 → Fin n → ℝ) (pts_b : Fin 2 → Fin n → ℝ)
      (th : ℝ → ℝ → OneLayerNDParam 1 n → ℝ) (epsSeq : ℕ → ℝ),
      1 < n ∧
      (∀ k : ℕ, ∀ i j : Fin n,
        DifferentiableAt ℝ (fun z ↦ a z i j) ((epsSeq k)⁻¹ • pts_c 0)) ∧
      (∃ Ma : ℝ, ∀ k : ℕ, ∀ i j : Fin n, |a ((epsSeq k)⁻¹ • pts_c 0) i j| ≤ Ma) ∧
      Tendsto epsSeq atTop (𝓝[>] 0) ∧
      (∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ∀ p : OneLayerNDParam 1 n, |th eps τ p| ≤ 1) ∧
      Tendsto (fun k : ℕ ↦ |(1 / epsSeq k) * ∑ nu : Fin n,
        (∑ i : Fin n, coordDeriv (fun y ↦ a y i nu) ((epsSeq k)⁻¹ • pts_c 0) i) *
          deriv Real.tanh (((oneLayerNDW0 (th (epsSeq k) 0)).mulVec (pts_c 0)) 0 +
            oneLayerNDB0 (th (epsSeq k) 0) 0) *
          oneLayerNDW0 (th (epsSeq k) 0) 0 nu|) atTop atTop ∧
      Tendsto (fun k ↦ ntkUU (1 : ℝ)
        (fun w i ↦ ellipticOpND a (epsSeq k) (oneLayerNDRealize Real.tanh w) (pts_c i))
        (th (epsSeq k) 0) 0 0) atTop atTop ∧
      Tendsto (fun k ↦ ‖ntkMatrix (1 : ℝ) (2 : ℝ) 1
        (fun w i ↦ ellipticOpND a (epsSeq k) (oneLayerNDRealize Real.tanh w) (pts_c i))
        (fun w j ↦ oneLayerNDRealize Real.tanh w (pts_b j)) (th (epsSeq k) 0)‖) atTop atTop := by
  let pts_c : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let pts_b : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 1]]
  let th : ℝ → ℝ → OneLayerNDParam 1 2 → ℝ := fun _ _ ↦ ndZeroOutParam
  let epsSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1 / 4)
  have hdiff_a : ∀ (i j : Fin 2),
      Differentiable ℝ (fun y : Fin 2 → ℝ ↦ ndOscMatrix y i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [ndOscMatrix, Matrix.of_apply]
    · exact (differentiable_const 2).add (Real.differentiable_cos.comp
        ((diff_proj_nd (0 : Fin 2)).const_mul (2 * Real.pi)))
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact differentiable_const 1
  have ha_bd : ∃ Ma : ℝ, ∀ k : ℕ, ∀ i j : Fin 2,
      |ndOscMatrix ((epsSeq k)⁻¹ • pts_c 0) i j| ≤ Ma := by
    refine ⟨3, fun k i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp only [ndOscMatrix, Matrix.of_apply]
    · have hcos : |Real.cos (2 * Real.pi * ((epsSeq k)⁻¹ * pts_c 0 0))| ≤ 1 :=
        Real.abs_cos_le_one _
      exact (abs_add_le _ _).trans (by norm_num; linarith)
    · norm_num
    · norm_num
    · norm_num
  have hden_pos : ∀ k : ℕ, 0 < (k : ℝ) + 1 / 4 := fun k ↦ by positivity
  have hseq_tend : Tendsto epsSeq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ?_,
      Eventually.of_forall fun k ↦ div_pos zero_lt_one (hden_pos k)⟩
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hbd : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : OneLayerNDParam 1 2, |th eps τ p| ≤ 1 := fun _ _ _ _ p ↦ by
    rcases p with ⟨k, l⟩ | _ | _ | ⟨⟩ <;> simp only [th, ndZeroOutParam, Sum.elim_inl,
      Sum.elim_inr] <;> (try split_ifs) <;> norm_num
  have hcd_00 : ∀ k : ℕ, coordDeriv (fun y ↦ ndOscMatrix y 0 0)
      ((epsSeq k)⁻¹ • pts_c 0) 0 = -2 * Real.pi := fun k ↦ by
    rw [coordDeriv_def]
    have hfun : (fun w ↦ ndOscMatrix (Function.update ((epsSeq k)⁻¹ • pts_c 0) 0 w) 0 0) =
        fun w ↦ 2 + Real.cos (2 * Real.pi * w) := by
      ext w; simp [ndOscMatrix]
    have hval : ((epsSeq k)⁻¹ • pts_c 0) 0 = (k : ℝ) + 1 / 4 := by
      simp [epsSeq, pts_c]
    rw [hfun, hval]
    have hcos : HasDerivAt (fun w ↦ 2 + Real.cos (2 * Real.pi * w))
        (-2 * Real.pi * Real.sin (2 * Real.pi * ((k : ℝ) + 1 / 4))) ((k : ℝ) + 1 / 4) := by
      have hc := (Real.hasDerivAt_cos (2 * Real.pi * ((k : ℝ) + 1 / 4))).comp ((k : ℝ) + 1 / 4)
        (by simpa using (hasDerivAt_id ((k : ℝ) + 1 / 4)).const_mul (2 * Real.pi))
      exact ((hasDerivAt_const _ (2 : ℝ)).add hc).congr_deriv (by ring)
    rw [hcos.deriv]
    have harg : 2 * Real.pi * ((k : ℝ) + 1 / 4) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]; ring
  have hcd_10 : ∀ k : ℕ, coordDeriv (fun y ↦ ndOscMatrix y 1 0)
      ((epsSeq k)⁻¹ • pts_c 0) 1 = 0 := fun k ↦ by
    rw [coordDeriv_def]
    have hfun : (fun w ↦ ndOscMatrix (Function.update ((epsSeq k)⁻¹ • pts_c 0) 1 w) 1 0) =
        fun _ ↦ 0 := by
      ext w; simp [ndOscMatrix]
    rw [hfun, deriv_const]
  have hmulvec : ∀ k : ℕ, ((oneLayerNDW0 (th (epsSeq k) 0)).mulVec (pts_c 0)) 0 +
      oneLayerNDB0 (th (epsSeq k) 0) 0 = 1 := fun k ↦ by
    simp [Matrix.mulVec, dotProduct, th, ndZeroOutParam, OneLayerNDParam.w0,
      OneLayerNDParam.b0, pts_c]
  have hdiv_top : Tendsto (fun k : ℕ ↦ |(1 / epsSeq k) * ∑ nu : Fin 2,
      (∑ i : Fin 2, coordDeriv (fun y ↦ ndOscMatrix y i nu) ((epsSeq k)⁻¹ • pts_c 0) i) *
        deriv Real.tanh (((oneLayerNDW0 (th (epsSeq k) 0)).mulVec (pts_c 0)) 0 +
          oneLayerNDB0 (th (epsSeq k) 0) 0) *
        oneLayerNDW0 (th (epsSeq k) 0) 0 nu|) atTop atTop := by
    have hdt_pos : 0 < deriv Real.tanh 1 := by rw [Real.deriv_tanh]; positivity
    have hsimp : (fun k : ℕ ↦ |(1 / epsSeq k) * ∑ nu : Fin 2,
        (∑ i : Fin 2, coordDeriv (fun y ↦ ndOscMatrix y i nu) ((epsSeq k)⁻¹ • pts_c 0) i) *
          deriv Real.tanh (((oneLayerNDW0 (th (epsSeq k) 0)).mulVec (pts_c 0)) 0 +
            oneLayerNDB0 (th (epsSeq k) 0) 0) *
          oneLayerNDW0 (th (epsSeq k) 0) 0 nu|) =
        fun k : ℕ ↦ (2 * Real.pi * deriv Real.tanh 1) * ((k : ℝ) + 1 / 4) := by
      ext k
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hcd_00 k, hcd_10 k, hmulvec k]
      have hw0 : oneLayerNDW0 (th (epsSeq k) 0) 0 0 = 1 := by
        simp [th, ndZeroOutParam, OneLayerNDParam.w0]
      have hw1 : oneLayerNDW0 (th (epsSeq k) 0) 0 1 = 0 := by
        simp [th, ndZeroOutParam, OneLayerNDParam.w0]
      rw [hw0, hw1]
      have h1eps : 1 / epsSeq k = (k : ℝ) + 1 / 4 := by dsimp [epsSeq]; simp
      rw [h1eps, mul_zero, add_zero, add_zero, mul_one,
        show (-(2 : ℝ)) * Real.pi * deriv Real.tanh 1 = -(2 * Real.pi * deriv Real.tanh 1) by ring,
        abs_mul, abs_neg, abs_of_pos (hden_pos k),
        abs_of_pos (by positivity : 0 < 2 * Real.pi * deriv Real.tanh 1)]
      ring
    rw [hsimp]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
      (by positivity)
  obtain ⟨huu, hmat⟩ := nD_oneLayer_ntk_blowup_sequential (2 : ℝ) 1 pts_b
    zero_lt_one (Real.contDiff_tanh (n := 2)) (fun _ i j ↦ hdiff_a i j _) ha_bd
    zero_lt_one ⟨le_rfl, zero_le_one⟩ hseq_tend hbd 0 hdiv_top
  exact ⟨2, ndOscMatrix, pts_c, pts_b, th, epsSeq, by decide, fun _ i j ↦ hdiff_a i j _,
    ha_bd, hseq_tend, hbd, hdiv_top, huu, hmat⟩

end HigherDimensional

end Papers.arxiv_2212_13531
