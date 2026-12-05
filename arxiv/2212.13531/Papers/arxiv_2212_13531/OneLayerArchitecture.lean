module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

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
# Single-Hidden-Layer 1D Neural Network Architecture and NTK Bounds

This module formalizes the 1D single-hidden-layer neural network parameterization
(`OneLayerParam`), its canonical representation on `NeuralNetwork.ANN.singleHiddenLayer1D`,
first and second spatial derivatives of the hidden features, parameter smoothness, readout-weight
linearity of `ellipticOp1D`, and basic `ntkUU` / `ntkMatrix` Frobenius lower bounds from Arnav
Gangal, Luis Kim, and Sean P. Carney, *Physics informed neural networks for elliptic equations
with oscillatory differential operators*, `arXiv:2212.13531v2` (2023). All results are proved
under standard Lean axioms.

## Main declarations

- **1-hidden-layer 1D parameterization**: `Papers.arxiv_2212_13531.OneLayerParam`,
  `oneLayerW0`, `oneLayerB0`, `oneLayerW1`, `oneLayerB1`, `oneLayerNet`, `oneLayerRealize`,
  `oneLayerFeature`, `oneLayerRealize_eq`.
- **Spatial derivatives & parameter smoothness**: `contDiff_oneLayerFeature`,
  `hasDerivAt_oneLayerFeature`, `deriv_oneLayerFeature_eq`, `hasDerivAt_deriv_oneLayerFeature`,
  `deriv_deriv_oneLayerFeature_eq`, `differentiable_oneLayerRealize`,
  `contDiff_oneLayerRealize_param`, `differentiable_ellipticOp1D_oneLayerRealize`.
- **Readout linearity & NTK bounds**: `ellipticOp1D_oneLayerRealize`,
  `coordDeriv_ellipticOp1D_oneLayerW1`, `oneOverNc_ellipticOp1D_sq_eq`,
  `abs_ntkUU_diag_le_frobenius_ntkMatrix`, `sq_coordDeriv_div_le_ntkUU_diag`.

## Source correspondence

- `ntk_theory.tex:231–239, 331–380`:
  `OneLayerParam`, `oneLayerNet`, `oneLayerRealize`, `oneLayerFeature`,
  `deriv_oneLayerFeature_eq`, `deriv_deriv_oneLayerFeature_eq`,
  `coordDeriv_ellipticOp1D_oneLayerW1`, `oneOverNc_ellipticOp1D_sq_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

/-! ### 1-Hidden-Layer 1D Parameterization and Spatial Calculus -/

section OneLayer1D

/-- Parameter index set for a 1D single-hidden-layer neural network of hidden width `d`,
comprising hidden weights `W^{(0)}`, hidden biases `b^{(0)}`, output weights `W^{(1)}`, and
output bias `b^{(1)}`. -/
abbrev OneLayerParam (d : ℕ) : Type := Fin d ⊕ Fin d ⊕ Fin d ⊕ Unit

namespace OneLayerParam
/-- Hidden weight parameter index `W^{(0)}_k`. -/
def w0 {d : ℕ} (k : Fin d) : OneLayerParam d := Sum.inl k
/-- Hidden bias parameter index `b^{(0)}_k`. -/
def b0 {d : ℕ} (k : Fin d) : OneLayerParam d := Sum.inr (Sum.inl k)
/-- Output weight parameter index `W^{(1)}_k`. -/
def w1 {d : ℕ} (k : Fin d) : OneLayerParam d := Sum.inr (Sum.inr (Sum.inl k))
/-- Output bias parameter index `b^{(1)}`. -/
def b1 {d : ℕ} : OneLayerParam d := Sum.inr (Sum.inr (Sum.inr Unit.unit))
lemma w0_def {d : ℕ} (k : Fin d) : w0 k = Sum.inl k := rfl
lemma b0_def {d : ℕ} (k : Fin d) : b0 k = Sum.inr (Sum.inl k) := rfl
lemma w1_def {d : ℕ} (k : Fin d) : w1 k = Sum.inr (Sum.inr (Sum.inl k)) := rfl
lemma b1_def {d : ℕ} : (b1 : OneLayerParam d) = Sum.inr (Sum.inr (Sum.inr Unit.unit)) := rfl
end OneLayerParam

/-- Extract the hidden weight vector `W^{(0)} : Fin d → ℝ` from `th : OneLayerParam d → ℝ`. -/
def oneLayerW0 {d : ℕ} (th : OneLayerParam d → ℝ) (k : Fin d) : ℝ := th (OneLayerParam.w0 k)

/-- Extract the hidden bias vector `b^{(0)} : Fin d → ℝ` from `th : OneLayerParam d → ℝ`. -/
def oneLayerB0 {d : ℕ} (th : OneLayerParam d → ℝ) (k : Fin d) : ℝ := th (OneLayerParam.b0 k)

/-- Extract the output weight vector `W^{(1)} : Fin d → ℝ` from `th : OneLayerParam d → ℝ`. -/
def oneLayerW1 {d : ℕ} (th : OneLayerParam d → ℝ) (k : Fin d) : ℝ := th (OneLayerParam.w1 k)

/-- Extract the scalar output bias `b^{(1)} : ℝ` from `th : OneLayerParam d → ℝ`. -/
def oneLayerB1 {d : ℕ} (th : OneLayerParam d → ℝ) : ℝ := th OneLayerParam.b1

lemma oneLayerW0_def {d : ℕ} (th : OneLayerParam d → ℝ) (k : Fin d) :
    oneLayerW0 th k = th (OneLayerParam.w0 k) := rfl
lemma oneLayerB0_def {d : ℕ} (th : OneLayerParam d → ℝ) (k : Fin d) :
    oneLayerB0 th k = th (OneLayerParam.b0 k) := rfl
lemma oneLayerW1_def {d : ℕ} (th : OneLayerParam d → ℝ) (k : Fin d) :
    oneLayerW1 th k = th (OneLayerParam.w1 k) := rfl
lemma oneLayerB1_def {d : ℕ} (th : OneLayerParam d → ℝ) :
    oneLayerB1 th = th OneLayerParam.b1 := rfl

@[simp, grind =] lemma oneLayerW0_update_w1 {d : ℕ} (th : OneLayerParam d → ℝ) (l k : Fin d)
    (w : ℝ) : oneLayerW0 (Function.update th (OneLayerParam.w1 l) w) k = oneLayerW0 th k := rfl
@[simp, grind =] lemma oneLayerB0_update_w1 {d : ℕ} (th : OneLayerParam d → ℝ) (l k : Fin d)
    (w : ℝ) : oneLayerB0 (Function.update th (OneLayerParam.w1 l) w) k = oneLayerB0 th k := rfl
@[simp, grind =] lemma oneLayerB1_update_w1 {d : ℕ} (th : OneLayerParam d → ℝ) (l : Fin d)
    (w : ℝ) : oneLayerB1 (Function.update th (OneLayerParam.w1 l) w) = oneLayerB1 th := rfl

@[simp, grind =]
lemma oneLayerW1_update_w1 {d : ℕ} (th : OneLayerParam d → ℝ) (l k : Fin d) (w : ℝ) :
    oneLayerW1 (Function.update th (OneLayerParam.w1 l) w) k =
      if k = l then w else oneLayerW1 th k := by
  rw [oneLayerW1_def, oneLayerW1_def]
  by_cases hkl : k = l <;> simp [hkl, OneLayerParam.w1_def]

/-- Canonical 1D single-hidden-layer `NeuralNetwork.ANN` associated to `th : OneLayerParam d → ℝ`.
-/
def oneLayerNet {d : ℕ} (th : OneLayerParam d → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer1D
    (oneLayerW0 th) (oneLayerB0 th) (oneLayerW1 th) (oneLayerB1 th)

lemma oneLayerNet_def {d : ℕ} (th : OneLayerParam d → ℝ) :
    oneLayerNet th = NeuralNetwork.ANN.singleHiddenLayer1D
      (oneLayerW0 th) (oneLayerB0 th) (oneLayerW1 th) (oneLayerB1 th) := rfl

@[simp, grind =]
lemma inDim_oneLayerNet {d : ℕ} (th : OneLayerParam d → ℝ) : (oneLayerNet th).inDim = 1 := rfl
@[simp, grind =]
lemma outDim_oneLayerNet {d : ℕ} (th : OneLayerParam d → ℝ) : (oneLayerNet th).outDim = 1 := rfl
/-- `inDim` of `oneLayerNet th` is `1 ≠ 0`. -/
instance instNeZeroInDimOneLayerNet {d : ℕ} (th : OneLayerParam d → ℝ) :
    NeZero (oneLayerNet th).inDim := ⟨Nat.one_ne_zero⟩
/-- `outDim` of `oneLayerNet th` is `1 ≠ 0`. -/
instance instNeZeroOutDimOneLayerNet {d : ℕ} (th : OneLayerParam d → ℝ) :
    NeZero (oneLayerNet th).outDim := ⟨Nat.one_ne_zero⟩

/-- Scalar realization `u(x; θ)` of `oneLayerNet th` with activation `sigma`. -/
def oneLayerRealize {d : ℕ} (sigma : ℝ → ℝ) (th : OneLayerParam d → ℝ) (x : ℝ) : ℝ :=
  (oneLayerNet th).realize sigma (fun _ ↦ x) 0

lemma oneLayerRealize_def {d : ℕ} (sigma : ℝ → ℝ) (th : OneLayerParam d → ℝ) (x : ℝ) :
    oneLayerRealize sigma th x = (oneLayerNet th).realize sigma (fun _ ↦ x) 0 := rfl

/-- Hidden-unit feature function `g_k(x; θ) = σ(W^{(0)}_k x + b^{(0)}_k)`. -/
def oneLayerFeature {d : ℕ} (sigma : ℝ → ℝ) (th : OneLayerParam d → ℝ) (k : Fin d) (x : ℝ) : ℝ :=
  sigma (oneLayerW0 th k * x + oneLayerB0 th k)

lemma oneLayerFeature_def {d : ℕ} (sigma : ℝ → ℝ) (th : OneLayerParam d → ℝ) (k : Fin d) (x : ℝ) :
    oneLayerFeature sigma th k x = sigma (oneLayerW0 th k * x + oneLayerB0 th k) := rfl

/-- Explicit expansion of `oneLayerRealize` in terms of `oneLayerFeature`. -/
theorem oneLayerRealize_eq {d : ℕ} (sigma : ℝ → ℝ) (th : OneLayerParam d → ℝ) (x : ℝ) :
    oneLayerRealize sigma th x =
      ∑ k : Fin d, oneLayerW1 th k * oneLayerFeature sigma th k x + oneLayerB1 th := by
  change (NeuralNetwork.ANN.singleHiddenLayer1D
    (oneLayerW0 th) (oneLayerB0 th) (oneLayerW1 th) (oneLayerB1 th)).realize
    sigma (fun _ ↦ x) 0 = _
  rw [NeuralNetwork.ANN.realize_singleHiddenLayer1D]; rfl

/-- Smoothness (`ContDiff`) of the hidden-unit feature `oneLayerFeature sigma th k`. -/
theorem contDiff_oneLayerFeature {d : ℕ} {n : WithTop ℕ∞} {sigma : ℝ → ℝ}
    (hσ : ContDiff ℝ n sigma) (th : OneLayerParam d → ℝ) (k : Fin d) :
    ContDiff ℝ n (oneLayerFeature sigma th k) :=
  hσ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- Pointwise first derivative of `oneLayerFeature sigma th k`. -/
theorem hasDerivAt_oneLayerFeature {d : ℕ} {sigma : ℝ → ℝ} (th : OneLayerParam d → ℝ) (k : Fin d)
    {x : ℝ} (hσ : DifferentiableAt ℝ sigma (oneLayerW0 th k * x + oneLayerB0 th k)) :
    HasDerivAt (oneLayerFeature sigma th k)
      (deriv sigma (oneLayerW0 th k * x + oneLayerB0 th k) * oneLayerW0 th k) x :=
  hσ.hasDerivAt.comp x
    (by simpa using ((hasDerivAt_id x).const_mul (oneLayerW0 th k)).add_const (oneLayerB0 th k))

/-- First derivative formula `d/dx g_k(x; θ) = σ'(W^{(0)}_k x + b^{(0)}_k) W^{(0)}_k`. -/
theorem deriv_oneLayerFeature_eq {d : ℕ} {sigma : ℝ → ℝ} (th : OneLayerParam d → ℝ) (k : Fin d)
    {x : ℝ} (hσ : DifferentiableAt ℝ sigma (oneLayerW0 th k * x + oneLayerB0 th k)) :
    deriv (oneLayerFeature sigma th k) x =
      deriv sigma (oneLayerW0 th k * x + oneLayerB0 th k) * oneLayerW0 th k :=
  (hasDerivAt_oneLayerFeature th k hσ).deriv

/-- Pointwise second derivative (`HasDerivAt` of `deriv`) of `oneLayerFeature`. -/
theorem hasDerivAt_deriv_oneLayerFeature {d : ℕ} {sigma : ℝ → ℝ} (th : OneLayerParam d → ℝ)
    (k : Fin d) {x : ℝ} (hσ : ContDiff ℝ 2 sigma) :
    HasDerivAt (deriv (oneLayerFeature sigma th k))
      (deriv (deriv sigma) (oneLayerW0 th k * x + oneLayerB0 th k) * oneLayerW0 th k ^ 2) x := by
  have hσ1 : Differentiable ℝ sigma := hσ.differentiable (by norm_num)
  rw [show deriv (oneLayerFeature sigma th k) =
      fun y ↦ deriv sigma (oneLayerW0 th k * y + oneLayerB0 th k) * oneLayerW0 th k
      from funext fun y ↦ deriv_oneLayerFeature_eq th k (hσ1 _)]
  have haff : HasDerivAt (fun y : ℝ ↦ oneLayerW0 th k * y + oneLayerB0 th k)
      (oneLayerW0 th k) x := by
    simpa using ((hasDerivAt_id x).const_mul (oneLayerW0 th k)).add_const (oneLayerB0 th k)
  exact (((hσ.differentiable_deriv_two _).hasDerivAt.comp x haff).mul_const
    (oneLayerW0 th k)).congr_deriv (by ring)

/-- Second derivative formula
`d^2/dx^2 g_k(x; θ) = σ''(W^{(0)}_k x + b^{(0)}_k) (W^{(0)}_k)^2`. -/
theorem deriv_deriv_oneLayerFeature_eq {d : ℕ} {sigma : ℝ → ℝ} (th : OneLayerParam d → ℝ)
    (k : Fin d) {x : ℝ} (hσ : ContDiff ℝ 2 sigma) :
    deriv (deriv (oneLayerFeature sigma th k)) x =
      deriv (deriv sigma) (oneLayerW0 th k * x + oneLayerB0 th k) * oneLayerW0 th k ^ 2 :=
  (hasDerivAt_deriv_oneLayerFeature th k hσ).deriv

/-- Linearity of `ellipticOp1D` across the output-layer linear combination of `oneLayerRealize`.
-/
theorem ellipticOp1D_oneLayerRealize {d : ℕ} {a sigma : ℝ → ℝ}
    (th : OneLayerParam d → ℝ) {eps x : ℝ} (ha : DifferentiableAt ℝ a (x / eps))
    (hσ : ContDiff ℝ 2 sigma) :
    ellipticOp1D a eps (oneLayerRealize sigma th) x =
      ∑ k : Fin d, oneLayerW1 th k * ellipticOp1D a eps (oneLayerFeature sigma th k) x := by
  have hσ1 : Differentiable ℝ sigma := hσ.differentiable (by norm_num)
  have hreal : oneLayerRealize sigma th =
      fun y ↦ ∑ k : Fin d, oneLayerW1 th k * oneLayerFeature sigma th k y + oneLayerB1 th :=
    funext (oneLayerRealize_eq sigma th)
  have hderiv : deriv (oneLayerRealize sigma th) =
      fun y ↦ ∑ k : Fin d, oneLayerW1 th k * deriv (oneLayerFeature sigma th k) y := by
    ext y; rw [hreal]
    exact ((HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_oneLayerFeature th k
      (hσ1 _)).const_mul _).congr_deriv (by rw [deriv_oneLayerFeature_eq th k (hσ1 _)])).add_const
      (oneLayerB1 th)).deriv
  have hd2 : HasDerivAt (deriv (oneLayerRealize sigma th))
      (∑ k : Fin d, oneLayerW1 th k * deriv (deriv (oneLayerFeature sigma th k)) x) x := by
    rw [hderiv]
    exact HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_deriv_oneLayerFeature th k
      hσ).const_mul _).congr_deriv (by rw [deriv_deriv_oneLayerFeature_eq th k hσ])
  rw [ellipticOp1D_expanded ha hd2.differentiableAt, hd2.deriv, hderiv]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ellipticOp1D_expanded ha (hasDerivAt_deriv_oneLayerFeature th k hσ).differentiableAt]; ring

private lemma diff_proj_1d {ι : Type*} (p : ι) : Differentiable ℝ (fun w : ι → ℝ ↦ w p) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p).differentiable

/-- Parameter differentiability of `w ↦ oneLayerRealize sigma w x` when `sigma` is `C^2`. -/
theorem differentiable_oneLayerRealize {d : ℕ} {sigma : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 sigma) (x : ℝ) :
    Differentiable ℝ (fun w : OneLayerParam d → ℝ ↦ oneLayerRealize sigma w x) := by
  rw [show (fun w : OneLayerParam d → ℝ ↦ oneLayerRealize sigma w x) = fun w ↦ ∑ k : Fin d,
      w (OneLayerParam.w1 k) * sigma (w (OneLayerParam.w0 k) * x + w (OneLayerParam.b0 k)) +
      w OneLayerParam.b1 from funext fun w ↦ oneLayerRealize_eq sigma w x]
  exact (Differentiable.fun_sum fun k _ ↦ (diff_proj_1d _).mul ((hσ.differentiable
    (by norm_num)).comp (((diff_proj_1d (OneLayerParam.w0 k)).mul_const x).add
      (diff_proj_1d _)))).add (diff_proj_1d _)

/-- Parameter `C^1` smoothness of `w ↦ oneLayerRealize sigma w x` when `sigma` is `C^1`. -/
theorem contDiff_oneLayerRealize_param {d : ℕ} {sigma : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 sigma) (x : ℝ) :
    ContDiff ℝ 1 (fun w : OneLayerParam d → ℝ ↦ oneLayerRealize sigma w x) := by
  rw [show (fun w : OneLayerParam d → ℝ ↦ oneLayerRealize sigma w x) = fun w ↦ ∑ k : Fin d,
      w (OneLayerParam.w1 k) * sigma (w (OneLayerParam.w0 k) * x + w (OneLayerParam.b0 k)) +
      w OneLayerParam.b1 from funext fun w ↦ by rw [oneLayerRealize_eq]; rfl]
  have hp : ∀ p : OneLayerParam d, ContDiff ℝ 1 (fun w : OneLayerParam d → ℝ ↦ w p) :=
    fun p ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).contDiff
  exact (ContDiff.sum fun k _ ↦ (hp _).mul
    (hσ.comp (((hp _).mul contDiff_const).add (hp _)))).add (hp _)

/-- Parameter differentiability of `w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) x` when
`a` is differentiable and `sigma` is `C^3`. -/
theorem differentiable_ellipticOp1D_oneLayerRealize {d : ℕ} {a sigma : ℝ → ℝ}
    (ha : Differentiable ℝ a) (hσ : ContDiff ℝ 3 sigma) (eps x : ℝ) :
    Differentiable ℝ (fun w : OneLayerParam d → ℝ ↦
      ellipticOp1D a eps (oneLayerRealize sigma w) x) := by
  have hσ2 : ContDiff ℝ 2 sigma := hσ.of_le (by norm_num)
  have hfun : (fun w : OneLayerParam d → ℝ ↦ ellipticOp1D a eps (oneLayerRealize sigma w) x) =
      fun w ↦ ∑ k : Fin d, w (OneLayerParam.w1 k) *
        (-(a (x / eps) * (deriv (deriv sigma) (w (OneLayerParam.w0 k) * x +
          w (OneLayerParam.b0 k)) * w (OneLayerParam.w0 k) ^ 2) +
          (1 / eps) * deriv a (x / eps) * (deriv sigma (w (OneLayerParam.w0 k) * x +
            w (OneLayerParam.b0 k)) * w (OneLayerParam.w0 k)))) := by
    ext w; rw [ellipticOp1D_oneLayerRealize w (ha (x / eps)) hσ2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ellipticOp1D_expanded (ha (x / eps))
        (hasDerivAt_deriv_oneLayerFeature w k hσ2).differentiableAt,
      deriv_deriv_oneLayerFeature_eq w k hσ2,
      deriv_oneLayerFeature_eq w k ((hσ.differentiable (by norm_num)) _)]; rfl
  rw [hfun]
  refine Differentiable.fun_sum fun k _ ↦ ?_
  have hw0 := diff_proj_1d (OneLayerParam.w0 k)
  have harg := (hw0.mul_const x).add (diff_proj_1d (OneLayerParam.b0 k))
  exact (diff_proj_1d (OneLayerParam.w1 k)).mul
    ((((((hσ.deriv' (n := 2)).differentiable_deriv_two.comp harg).mul (hw0.pow 2)).const_mul
      (a (x / eps))).add (((hσ2.differentiable_deriv_two.comp harg).mul hw0).const_mul
        ((1 / eps) * deriv a (x / eps)))).neg)

/-- Partial derivative with respect to output weight `W^{(1)}_k`:
`∂_{W^{(1)}_k} L^ε u(x; θ) = L^ε g_k(x; θ)`. -/
theorem coordDeriv_ellipticOp1D_oneLayerW1 {d : ℕ} {a sigma : ℝ → ℝ}
    (th : OneLayerParam d → ℝ) {eps x : ℝ} (ha : DifferentiableAt ℝ a (x / eps))
    (hσ : ContDiff ℝ 2 sigma) (k : Fin d) :
    coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) x) th (OneLayerParam.w1 k) =
      ellipticOp1D a eps (oneLayerFeature sigma th k) x := by
  rw [coordDeriv_def]
  have hupd_feat : ∀ j w,
      oneLayerFeature sigma (Function.update th (OneLayerParam.w1 k) w) j =
        oneLayerFeature sigma th j := fun _ _ ↦ rfl
  have hfn : (fun w ↦ ellipticOp1D a eps
      (oneLayerRealize sigma (Function.update th (OneLayerParam.w1 k) w)) x) =
      fun w ↦ (∑ j ∈ Finset.univ.erase k,
          oneLayerW1 th j * ellipticOp1D a eps (oneLayerFeature sigma th j) x) +
        w * ellipticOp1D a eps (oneLayerFeature sigma th k) x := by
    ext w
    rw [ellipticOp1D_oneLayerRealize (Function.update th (OneLayerParam.w1 k) w) ha hσ]
    simp_rw [hupd_feat, oneLayerW1_update_w1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), add_comm]
    simp only [↓reduceIte]
    exact congrArg (· + w * _) (Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.ne_of_mem_erase hj, ↓reduceIte])
  rw [hfn]
  exact (((hasDerivAt_id (th (OneLayerParam.w1 k))).mul_const
    (ellipticOp1D a eps (oneLayerFeature sigma th k) x)).const_add _ |>.congr_deriv
    (by simp)).deriv

/-- Expanded square formula for `(1 / N_c) * (L^ε g_k(x; θ))^2`. -/
theorem oneOverNc_ellipticOp1D_sq_eq {d : ℕ} {a sigma : ℝ → ℝ} (N_c : ℝ)
    (th : OneLayerParam d → ℝ) {eps x : ℝ} (ha : DifferentiableAt ℝ a (x / eps))
    (hσ : ContDiff ℝ 2 sigma) (k : Fin d) :
    (1 / N_c) * (ellipticOp1D a eps (oneLayerFeature sigma th k) x) ^ 2 =
      (1 / N_c) * ((a (x / eps) * deriv (deriv (oneLayerFeature sigma th k)) x) ^ 2 +
        (2 / eps) * (a (x / eps) * deriv (deriv (oneLayerFeature sigma th k)) x *
          deriv a (x / eps) * deriv (oneLayerFeature sigma th k) x) +
        (1 / eps ^ 2) * (deriv a (x / eps) * deriv (oneLayerFeature sigma th k) x) ^ 2) := by
  rw [ellipticOp1D_expanded ha (hasDerivAt_deriv_oneLayerFeature th k hσ).differentiableAt]
  congr 1; ring

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

/-- Every diagonal entry of `ntkUU` is bounded in absolute value by the Frobenius norm of
`ntkMatrix`. -/
theorem abs_ntkUU_diag_le_frobenius_ntkMatrix {ι_c ι_b ι_p : Type*}
    [Fintype ι_c] [Fintype ι_b] [Fintype ι_p] [DecidableEq ι_p]
    (N_c N_b lam : ℝ) (opPts : (ι_p → ℝ) → ι_c → ℝ) (bPts : (ι_p → ℝ) → ι_b → ℝ)
    (th : ι_p → ℝ) (i : ι_c) :
    |ntkUU N_c opPts th i i| ≤ ‖ntkMatrix N_c N_b lam opPts bPts th‖ := by
  rw [← Real.norm_eq_abs, show ntkUU N_c opPts th i i =
    ntkMatrix N_c N_b lam opPts bPts th (Sum.inl i) (Sum.inl i) by
    rw [ntkMatrix_def, Matrix.fromBlocks_apply₁₁]]
  exact Matrix.norm_apply_le_frobenius_norm _ (Sum.inl i) (Sum.inl i)

/-- Each squared parameter partial derivative divided by `N_c` is bounded above by the
corresponding diagonal entry of `ntkUU` when `0 < N_c`. -/
theorem sq_coordDeriv_div_le_ntkUU_diag {ι_c ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    {N_c : ℝ} (hNc : 0 < N_c) (opPts : (ι_p → ℝ) → ι_c → ℝ) (th : ι_p → ℝ)
    (i : ι_c) (l : ι_p) :
    (coordDeriv (fun w ↦ opPts w i) th l) ^ 2 / N_c ≤ ntkUU N_c opPts th i i := by
  rw [ntkUU_apply, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNc.le)
  simpa [sq] using Finset.single_le_sum (fun p _ ↦ mul_self_nonneg _) (Finset.mem_univ l)

end FrobeniusBounds

end OneLayer1D

end Papers.arxiv_2212_13531
