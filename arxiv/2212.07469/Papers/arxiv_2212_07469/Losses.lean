module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v1), https://arxiv.org/abs/2212.07469v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.WithBot
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Single-Neuron Loss Assumptions and Elementary Properties

Formalization in Lean with standard axioms of the single-neuron linear network objective
$f(x, y) = \ell(x y)$ on $\mathbb{R}^2$, its gradient, Hessian, and sharpness at $(0, y)$,
gradient descent updates, gradient flow conservation law, invariant lines $y = \pm x$, and the
loss assumptions `(A1)`, `(A2)`, `(A2+)`, and `(A3)` with their elementary consequences.

## Main declarations

- `singleNeuronObj`, `singleNeuronHessian`, `gradient_singleNeuronObj`,
  `hasFDerivAt_gradient_singleNeuronObj`, `fderiv_gradient_singleNeuronObj`,
  `isSymmetric_hessian_singleNeuronObj`, `maxEigenvalue_hessian_singleNeuronObj_zero_left`:
  objective $f(z) = \ell(z_0 z_1)$ on `EuclideanSpace ℝ (Fin 2)`, exact gradient and Hessian,
  symmetry, and top eigenvalue $y^2$ at $(0, y)$.
- `gdStepX`, `gdStepY`, `gdIterate`, `gdX`, `gdY`, `gdIterate_eq_vec_gd`: gradient descent
  iterates on $f$ and equivalence with Euclidean vector gradient descent.
- `IsSingleNeuronLoss`, `HasOriginRate`, `HasLowerOriginRate`, `eosRateExponent`: loss class
  `(A1)`, upper origin-rate assumption `(A2)`, lower origin-rate assumption `(A3)`, and EoS
  sharpness exponent $1 / (\beta - 1)$ (with `0` at `⊤`).
- `conserved_quantity_singleNeuron`, `conserved_quantity_gradientFlow`: conservation of
  $y^2 - x^2$ along gradient flow.
- `invariant_line_pos`, `invariant_line_neg`, `invariant_line_reduced_gd`,
  `invariant_line_neg_reduced_gd`: invariance of $y = \pm x$ and reduction to 1D gradient descent
  on $u \mapsto \frac{1}{2}\ell(u^2)$.
- `even_deriv_odd`, `deriv_zero_eq_zero`, `minimal_at_zero`, `abs_deriv_le_one`,
  `deriv_nonneg_of_nonneg`, `deriv_pos_of_pos`, `deriv_mul_nonneg`, `deriv_div_nonneg`,
  `abs_deriv_le_abs_of_hasOriginRate`, `deriv_div_le_one_of_hasOriginRate`,
  `fourthDeriv_nonpos_of_hasOriginRate`, `hasOriginRate_two_local_of_fourthDeriv_neg`,
  `hasOriginRate_two_of_fourthDeriv_neg`, `hasOriginRate_strong`,
  `hasOriginRate_strong_of_lipschitz_deriv`, `exists_pos_linear_lower_bound_deriv`,
  `exists_pos_lower_bound_deriv_of_ge`, `tendsto_deriv_div_zero`: derivative, monotonicity,
  Taylor/origin-rate bounds, and sharp repairs of the global origin-rate implications.
- `counterexample_hasOriginRate_two_of_fourthDeriv_neg`,
  `counterexample_hasOriginRate_strong`: smooth ($C^\infty$) counterexamples showing why the
  global conditions $\ell'(s)/s \le 1$ and $\ell'(s)/s < 1$ are needed for the global claims.

## Source correspondence

`main_neurips.tex` (Sections 3.1, 3.2, and Appendix C):
- `\label{A:cvx_lips}`: `IsSingleNeuronLoss`.
- `\label{A:origin_rate}`: `HasOriginRate`, `hasOriginRate_coe_iff`, `hasOriginRate_top_iff`.
- `\label{eq:A3}`: `HasLowerOriginRate`.
- `\label{eq:hessian_lxy}`: `singleNeuronHessian`, `hasFDerivAt_gradient_singleNeuronObj`,
  `maxEigenvalue_hessian_singleNeuronObj_zero_left`.
- `\label{eq:y_update}`: `gdStepX`, `gdStepY`, `gdIterate`, `gdX`, `gdY`, `gdIterate_eq_vec_gd`.
- `\label{lemma:conserverd_quantity}`: `conserved_quantity_singleNeuron`,
  `conserved_quantity_gradientFlow`.
- `\label{lemma:invariant_lines}`: `invariant_line_pos`, `invariant_line_neg`,
  `invariant_line_reduced_gd`, `invariant_line_neg_reduced_gd`.
- `\label{lemma:properties_ell}`: `minimal_at_zero`, `deriv_zero_eq_zero`,
  `fourthDeriv_nonpos_of_hasOriginRate`, `hasOriginRate_two_local_of_fourthDeriv_neg`,
  `hasOriginRate_two_of_fourthDeriv_neg`.
- `\label{eq:A2_strong}`: `hasOriginRate_strong`, `hasOriginRate_strong_of_lipschitz_deriv`.

## Formalization Notes

Two statements in `arXiv:2212.07469v1` are slightly stronger than `(A1)` alone implies without an
additional global bound away from the origin (such as `LipschitzWith 1 (deriv ℓ)` or direct
bounds on `deriv ℓ s / s`):
1. `main_neurips.tex` (`\label{lemma:properties_ell}` part 2, converse direction): `(A1)` and
   `ℓ^{(4)}(0) < 0` yield the quadratic decay `ℓ'(s)/s ≤ 1 - c |s|^2` locally near `0`
   (`hasOriginRate_two_local_of_fourthDeriv_neg`), whereas global `(A2)` requires
   `ℓ'(s)/s ≤ 1` for all `s ≠ 0`; `counterexample_hasOriginRate_two_of_fourthDeriv_neg` exhibits
   a $C^\infty$ strictly convex even $1$-Lipschitz function with `ℓ''(0) = 1` and
   `ℓ^{(4)}(0) = -3 < 0` yet `ℓ'(1/2)/(1/2) = √2 > 1`.
2. `main_neurips.tex` (`\label{eq:A2_strong}`, `(A2+)`): the remark invokes "1-Lipschitzness of
   `ℓ'`", whereas `(A1)` only assumes `ℓ` itself is `1`-Lipschitz (`|ℓ'(s)| ≤ 1`). Under `(A1)`
   and `(A2)` with `β = 2`, `ℓ'(s)/s` can still reach `1` at an intermediate `s ∈ (c, 1)`
   (`counterexample_hasOriginRate_strong`). Adding `∀ s ≠ 0, ℓ'(s)/s < 1` (sharp iff) or
   `LipschitzWith 1 (deriv ℓ)` restores `(A2+)` (`hasOriginRate_strong`,
   `hasOriginRate_strong_of_lipschitz_deriv`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Module Real Set
open scoped ContDiff Gradient NNReal Topology

namespace Papers.arxiv_2212_07469

/-! ### Single-Neuron Objective, Gradient, Hessian, and Sharpness -/

section ObjectiveAndHessian

/-- The single-neuron linear network objective $f(z_0, z_1) = \ell(z_0 z_1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def singleNeuronObj (ℓ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ℓ (z 0 * z 1)

/-- Definitional unfolding of `singleNeuronObj`. -/
theorem singleNeuronObj_def (ℓ : ℝ → ℝ) :
    singleNeuronObj ℓ = fun z : EuclideanSpace ℝ (Fin 2) ↦ ℓ (z 0 * z 1) :=
  rfl

/-- Evaluation formula for `singleNeuronObj`. -/
@[simp]
theorem singleNeuronObj_apply (ℓ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    singleNeuronObj ℓ z = ℓ (z 0 * z 1) :=
  rfl

/-- Coordinate swap linear operator $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def swapVec : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 1, v 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  cont := by
    refine PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ) |>.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

/-- Pointwise evaluation of `swapVec`. -/
@[simp]
theorem swapVec_apply (v : EuclideanSpace ℝ (Fin 2)) :
    swapVec v = !₂[v 1, v 0] :=
  rfl

/-- Hessian operator of the single-neuron objective at `z`:
$\ell''(z_0 z_1)\langle [z_1, z_0], \cdot\rangle [z_1, z_0] +
\ell'(z_0 z_1)\begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix}$. -/
def singleNeuronHessian (ℓ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  deriv (deriv ℓ) (z 0 * z 1) •
      (innerSL ℝ (!₂[z 1, z 0] : EuclideanSpace ℝ (Fin 2))).smulRight !₂[z 1, z 0] +
    deriv ℓ (z 0 * z 1) • swapVec

/-- Pointwise evaluation of `singleNeuronHessian`. -/
@[simp]
theorem singleNeuronHessian_apply (ℓ : ℝ → ℝ) (z v : EuclideanSpace ℝ (Fin 2)) :
    singleNeuronHessian ℓ z v =
      deriv (deriv ℓ) (z 0 * z 1) •
          (⟪!₂[z 1, z 0], v⟫_ℝ • (!₂[z 1, z 0] : EuclideanSpace ℝ (Fin 2))) +
        deriv ℓ (z 0 * z 1) • !₂[v 1, v 0] :=
  rfl

private theorem hasGradientAt_prod_coord (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 1) !₂[z 1, z 0] z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0) z :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) z :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  refine (h0.mul h1).congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The single-neuron objective has gradient `ℓ' • !₂[z 1, z 0]` when `ℓ` has derivative `ℓ'` at
`z 0 * z 1`. -/
theorem hasGradientAt_singleNeuronObj {ℓ : ℝ → ℝ} {ℓ' : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hℓ : HasDerivAt ℓ ℓ' (z 0 * z 1)) :
    HasGradientAt (singleNeuronObj ℓ) (ℓ' • !₂[z 1, z 0]) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (HasDerivAt.comp_hasFDerivAt z hℓ (hasGradientAt_prod_coord z).hasFDerivAt).congr_fderiv ?_
  ext v
  simp

/-- Gradient formula $\nabla f(z) = \ell'(z_0 z_1) [z_1, z_0]^\top$ at points where $\ell$ is
differentiable at $z_0 z_1$. -/
theorem gradient_singleNeuronObj {ℓ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hℓ : DifferentiableAt ℝ ℓ (z 0 * z 1)) :
    gradient (singleNeuronObj ℓ) z = deriv ℓ (z 0 * z 1) • !₂[z 1, z 0] :=
  (hasGradientAt_singleNeuronObj hℓ.hasDerivAt).gradient

private theorem eventually_differentiableAt_prod_coord {ℓ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hℓ : ContDiffAt ℝ 2 ℓ (z 0 * z 1)) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ ℓ (w 0 * w 1) := by
  have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 1) z :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.mul
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt
  exact hcont.eventually (hℓ.eventually_differentiableAt (by norm_num))

/-- When `ℓ` is $C^2$ at `z 0 * z 1`, the gradient of `singleNeuronObj ℓ` is Fréchet
differentiable at `z` with derivative `singleNeuronHessian ℓ z`. -/
theorem hasFDerivAt_gradient_singleNeuronObj {ℓ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hℓ : ContDiffAt ℝ 2 ℓ (z 0 * z 1)) :
    HasFDerivAt (gradient (singleNeuronObj ℓ)) (singleNeuronHessian ℓ z) z := by
  have hgrad_ev : gradient (singleNeuronObj ℓ) =ᶠ[𝓝 z]
      fun w ↦ deriv ℓ (w 0 * w 1) • !₂[w 1, w 0] :=
    (eventually_differentiableAt_prod_coord hℓ).mono fun w hw ↦ gradient_singleNeuronObj hw
  have hd2 : HasDerivAt (deriv ℓ) (deriv (deriv ℓ) (z 0 * z 1)) (z 0 * z 1) :=
    hℓ.differentiableAt_deriv_two.hasDerivAt
  have hprod : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 * w 1)
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[z 1, z 0]) z :=
    (hasGradientAt_prod_coord z).hasFDerivAt
  have hcoef : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ deriv ℓ (w 0 * w 1))
      (deriv (deriv ℓ) (z 0 * z 1) •
        innerSL ℝ (!₂[z 1, z 0] : EuclideanSpace ℝ (Fin 2))) z := by
    refine (HasDerivAt.comp_hasFDerivAt z hd2 hprod).congr_fderiv ?_
    ext v
    simp
  have hmap : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ deriv ℓ (w 0 * w 1) • !₂[w 1, w 0])
      (singleNeuronHessian ℓ z) z := by
    refine (hcoef.smul swapVec.hasFDerivAt).congr_fderiv ?_
    ext v i
    simp [singleNeuronHessian]
    ring
  exact hmap.congr_of_eventuallyEq hgrad_ev

/-- Exact Fréchet derivative of `gradient (singleNeuronObj ℓ)` when `ℓ` is $C^2$ at `z 0 * z 1`.
-/
theorem fderiv_gradient_singleNeuronObj {ℓ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hℓ : ContDiffAt ℝ 2 ℓ (z 0 * z 1)) :
    fderiv ℝ (gradient (singleNeuronObj ℓ)) z = singleNeuronHessian ℓ z :=
  (hasFDerivAt_gradient_singleNeuronObj hℓ).fderiv

/-- Symmetry of the Hessian operator `fderiv ℝ (gradient (singleNeuronObj ℓ)) z`. -/
theorem isSymmetric_hessian_singleNeuronObj {ℓ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hℓ : ContDiffAt ℝ 2 ℓ (z 0 * z 1)) :
    (fderiv ℝ (gradient (singleNeuronObj ℓ)) z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
  have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (singleNeuronObj ℓ) w :=
    (eventually_differentiableAt_prod_coord hℓ).mono fun w hw ↦
      (hasGradientAt_singleNeuronObj hw.hasDerivAt).differentiableAt
  rw [fderiv_gradient_singleNeuronObj hℓ]
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff (hasFDerivAt_gradient_singleNeuronObj hℓ)

/-- At `z = !₂[0, y]`, if `ℓ` is $C^2$ at `0` with `ℓ'(0) = 0` and `ℓ''(0) = 1`, the largest
eigenvalue of the Hessian of `singleNeuronObj ℓ` equals `y ^ 2`. -/
theorem maxEigenvalue_hessian_singleNeuronObj_zero_left {ℓ : ℝ → ℝ} (y : ℝ)
    (hℓ : ContDiffAt ℝ 2 ℓ 0) (hℓ₁ : deriv ℓ 0 = 0) (hℓ₂ : deriv (deriv ℓ) 0 = 1) :
    ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y])
      (by simpa using hℓ)).eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y ^ 2 := by
  set z : EuclideanSpace ℝ (Fin 2) := !₂[0, y]
  have hz0 : z 0 * z 1 = 0 := by simp [z]
  have hSym := isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := z) (by simpa [hz0] using hℓ)
  set hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  set T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (fderiv ℝ (gradient (singleNeuronObj ℓ)) z).toLinearMap
  have hT_apply : ∀ v : EuclideanSpace ℝ (Fin 2), T v = !₂[y ^ 2 * v 0, 0] := by
    intro v
    change (fderiv ℝ (gradient (singleNeuronObj ℓ)) z) v = _
    rw [fderiv_gradient_singleNeuronObj (by simpa [hz0] using hℓ), singleNeuronHessian_apply,
      hz0, hℓ₁, hℓ₂]
    ext i
    fin_cases i <;> simp [z, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have heig : Module.End.HasEigenvalue T (y ^ 2) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, hT_apply]
      ext i
      fin_cases i <;> simp
    · intro h0
      have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp at h0'
  obtain ⟨i, hi⟩ := hSym.exists_eigenvalues_eq hn heig
  have hle : y ^ 2 ≤ hSym.eigenvalues hn 0 := by
    rw [← hi]
    exact hSym.eigenvalues_antitone hn (Fin.zero_le i)
  have hge : hSym.eigenvalues hn 0 ≤ y ^ 2 := by
    set v : EuclideanSpace ℝ (Fin 2) := hSym.eigenvectorBasis hn 0
    have hv_norm : ‖v‖ = 1 := (hSym.eigenvectorBasis hn).orthonormal.1 0
    have hv_eig : T v = hSym.eigenvalues hn 0 • v := hSym.apply_eigenvectorBasis hn 0
    have hinner_eig : ⟪v, T v⟫_ℝ = hSym.eigenvalues hn 0 := by
      rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
      ring
    have hinner_T : ⟪v, T v⟫_ℝ = y ^ 2 * v 0 ^ 2 := by
      rw [hT_apply v, PiLp.inner_apply, Fin.sum_univ_two]
      simp
      ring
    have hv0_le : v 0 ^ 2 ≤ 1 := by
      have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hv_norm] using
          (EuclideanSpace.real_norm_sq_eq v).symm
      nlinarith [sq_nonneg (v 1)]
    rw [← hinner_eig, hinner_T]
    nlinarith [sq_nonneg y]
  exact le_antisymm hge hle

end ObjectiveAndHessian

/-! ### Gradient Descent Iterates -/

section GradientDescent

/-- One gradient descent update step for the first coordinate $x$. -/
def gdStepX (ℓ : ℝ → ℝ) (η x y : ℝ) : ℝ :=
  x - η * deriv ℓ (x * y) * y

/-- Definitional unfolding of `gdStepX`. -/
theorem gdStepX_def (ℓ : ℝ → ℝ) (η x y : ℝ) :
    gdStepX ℓ η x y = x - η * deriv ℓ (x * y) * y :=
  rfl

/-- One gradient descent update step for the second coordinate $y$. -/
def gdStepY (ℓ : ℝ → ℝ) (η x y : ℝ) : ℝ :=
  y - η * deriv ℓ (x * y) * x

/-- Definitional unfolding of `gdStepY`. -/
theorem gdStepY_def (ℓ : ℝ → ℝ) (η x y : ℝ) :
    gdStepY ℓ η x y = y - η * deriv ℓ (x * y) * x :=
  rfl

/-- Gradient descent trajectory $(x_t, y_t)_{t \ge 0}$ on $(x, y) \mapsto \ell(x y)$ with step
size $\eta$ starting at $(x_0, y_0)$. -/
def gdIterate (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | t + 1 =>
    let p := gdIterate ℓ η x₀ y₀ t
    (gdStepX ℓ η p.1 p.2, gdStepY ℓ η p.1 p.2)

/-- First coordinate $x_t$ of `gdIterate`. -/
def gdX (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) : ℝ :=
  (gdIterate ℓ η x₀ y₀ t).1

/-- Second coordinate $y_t$ of `gdIterate`. -/
def gdY (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) : ℝ :=
  (gdIterate ℓ η x₀ y₀ t).2

/-- Definitional characterization of `gdX`. -/
theorem gdX_def (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdX ℓ η x₀ y₀ t = (gdIterate ℓ η x₀ y₀ t).1 :=
  rfl

/-- Definitional characterization of `gdY`. -/
theorem gdY_def (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdY ℓ η x₀ y₀ t = (gdIterate ℓ η x₀ y₀ t).2 :=
  rfl

/-- Initial pair of `gdIterate`. -/
@[simp]
theorem gdIterate_zero (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) :
    gdIterate ℓ η x₀ y₀ 0 = (x₀, y₀) :=
  rfl

/-- Recurrence relation for `gdIterate`. -/
@[simp]
theorem gdIterate_succ (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdIterate ℓ η x₀ y₀ (t + 1) =
      (gdStepX ℓ η (gdX ℓ η x₀ y₀ t) (gdY ℓ η x₀ y₀ t),
       gdStepY ℓ η (gdX ℓ η x₀ y₀ t) (gdY ℓ η x₀ y₀ t)) :=
  rfl

/-- Definitional recurrence form for `gdIterate`. -/
theorem gdIterate_def (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdIterate ℓ η x₀ y₀ t =
      Nat.rec (x₀, y₀) (fun _ p ↦ (gdStepX ℓ η p.1 p.2, gdStepY ℓ η p.1 p.2)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [gdIterate_succ, gdX_def, gdY_def, ih]

/-- Initial value of `gdX`. -/
@[simp]
theorem gdX_zero (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) : gdX ℓ η x₀ y₀ 0 = x₀ :=
  rfl

/-- Recurrence step for `gdX`. -/
@[simp]
theorem gdX_succ (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdX ℓ η x₀ y₀ (t + 1) = gdStepX ℓ η (gdX ℓ η x₀ y₀ t) (gdY ℓ η x₀ y₀ t) :=
  rfl

/-- Initial value of `gdY`. -/
@[simp]
theorem gdY_zero (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) : gdY ℓ η x₀ y₀ 0 = y₀ :=
  rfl

/-- Recurrence step for `gdY`. -/
@[simp]
theorem gdY_succ (ℓ : ℝ → ℝ) (η x₀ y₀ : ℝ) (t : ℕ) :
    gdY ℓ η x₀ y₀ (t + 1) = gdStepY ℓ η (gdX ℓ η x₀ y₀ t) (gdY ℓ η x₀ y₀ t) :=
  rfl

/-- Equivalence between the coordinate GD recurrence and Euclidean vector gradient descent on
`singleNeuronObj ℓ` when `ℓ` is differentiable. -/
theorem gdIterate_eq_vec_gd {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ) (η x₀ y₀ : ℝ) (t : ℕ) :
    !₂[gdX ℓ η x₀ y₀ (t + 1), gdY ℓ η x₀ y₀ (t + 1)] =
      !₂[gdX ℓ η x₀ y₀ t, gdY ℓ η x₀ y₀ t] -
        η • gradient (singleNeuronObj ℓ) !₂[gdX ℓ η x₀ y₀ t, gdY ℓ η x₀ y₀ t] := by
  set z : EuclideanSpace ℝ (Fin 2) := !₂[gdX ℓ η x₀ y₀ t, gdY ℓ η x₀ y₀ t]
  rw [gradient_singleNeuronObj (hℓ (z 0 * z 1))]
  ext i
  fin_cases i
  · simp [z, gdX_succ, gdStepX_def]; ring
  · simp [z, gdY_succ, gdStepY_def]; ring

end GradientDescent

/-! ### Assumptions on the Loss Function -/

section Assumptions

/-- Standing assumption on the scalar loss function $\ell : \mathbb{R} \to \mathbb{R}$: convex,
even, $1$-Lipschitz, differentiable, $C^2$ near $0$, and normalized by $\ell''(0) = 1$. -/
class IsSingleNeuronLoss (ℓ : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ ℓ
  even : Function.Even ℓ
  lipschitz : LipschitzWith 1 ℓ
  differentiable : Differentiable ℝ ℓ
  contDiffAt_zero : ContDiffAt ℝ 2 ℓ 0
  secondDeriv_zero : deriv (deriv ℓ) 0 = 1

/-- Origin-rate decay assumption on $\ell'(s) / s$ with exponent $\beta \in (1, \infty]$: for
finite $\beta = b$, $\ell'(s)/s \le 1 - c |s|^b \mathbf{1}_{|s| \le c}$ for some $c > 0$; for
$\beta = \infty$, $\ell'(s)/s \le 1$ for all $s \ne 0$. -/
def HasOriginRate (ℓ : ℝ → ℝ) (β : WithTop ℝ) : Prop :=
  (1 : WithTop ℝ) < β ∧
    match β with
    | (b : ℝ) =>
      ∃ c > 0, ∀ s ≠ 0, deriv ℓ s / s ≤ 1 - if |s| ≤ c then c * |s| ^ b else 0
    | ⊤ => ∀ s ≠ 0, deriv ℓ s / s ≤ 1

/-- Characterization of `HasOriginRate` at a finite exponent `b : ℝ`. -/
theorem hasOriginRate_coe_iff {ℓ : ℝ → ℝ} {b : ℝ} :
    HasOriginRate ℓ (b : WithTop ℝ) ↔
      1 < b ∧ ∃ c > 0, ∀ s ≠ 0, deriv ℓ s / s ≤ 1 - if |s| ≤ c then c * |s| ^ b else 0 := by
  simp [HasOriginRate]

/-- Characterization of `HasOriginRate` at `β = ⊤`. -/
theorem hasOriginRate_top_iff {ℓ : ℝ → ℝ} :
    HasOriginRate ℓ ⊤ ↔ ∀ s ≠ 0, deriv ℓ s / s ≤ 1 := by
  simp [HasOriginRate]

/-- Lower origin-rate bound $\ell'(s)/s \ge 1 - C |s|^\beta$ with exponent $\beta > 1$ for the
quasi-static analysis. -/
def HasLowerOriginRate (ℓ : ℝ → ℝ) (β : ℝ) : Prop :=
  1 < β ∧ ∃ C > 0, ∀ s ≠ 0, 1 - C * |s| ^ β ≤ deriv ℓ s / s

/-- Definitional characterization of `HasLowerOriginRate`. -/
theorem hasLowerOriginRate_def (ℓ : ℝ → ℝ) (β : ℝ) :
    HasLowerOriginRate ℓ β ↔
      1 < β ∧ ∃ C > 0, ∀ s ≠ 0, 1 - C * |s| ^ β ≤ deriv ℓ s / s :=
  Iff.rfl

/-- Equivalence form of `HasLowerOriginRate`. -/
theorem hasLowerOriginRate_iff {ℓ : ℝ → ℝ} {β : ℝ} :
    HasLowerOriginRate ℓ β ↔
      1 < β ∧ ∃ C > 0, ∀ s ≠ 0, 1 - C * |s| ^ β ≤ deriv ℓ s / s :=
  Iff.rfl

/-- Exponent $1 / (\beta - 1)$ governing the edge-of-stability sharpness gap
$O(\eta^{1/(\beta-1)})$, taking value $0$ when $\beta = \top$. -/
def eosRateExponent (β : WithTop ℝ) : ℝ :=
  match β with
  | (b : ℝ) => 1 / (b - 1)
  | ⊤ => 0

/-- Simplification of `eosRateExponent` at a finite exponent `b : ℝ`. -/
@[simp]
theorem eosRateExponent_coe (b : ℝ) : eosRateExponent (b : WithTop ℝ) = 1 / (b - 1) :=
  rfl

/-- Simplification of `eosRateExponent` at `⊤`. -/
@[simp]
theorem eosRateExponent_top : eosRateExponent ⊤ = 0 :=
  rfl

end Assumptions

/-! ### Conserved Quantity and Invariant Lines -/

section FlowAndInvariance

/-- Along any solution $(x(t), y(t))$ to the gradient flow of $(x, y) \mapsto \ell(x y)$, the
quantity $y(t)^2 - x(t)^2$ is conserved. -/
theorem conserved_quantity_singleNeuron {ℓ : ℝ → ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-deriv ℓ (x t * y t) * y t) t)
    (hy : ∀ t, HasDerivAt y (-deriv ℓ (x t * y t) * x t) t) (t : ℝ) :
    y t ^ 2 - x t ^ 2 = y 0 ^ 2 - x 0 ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ y s ^ 2 - x s ^ 2
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hy2 := (hy s).pow 2
    have hx2 := (hx s).pow 2
    exact (hy2.sub hx2).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0

/-- Vector gradient-flow corollary: along any curve $z : \mathbb{R} \to \mathbb{R}^2$ with
$z'(t) = -\nabla f(z(t))$, $z(t)_1^2 - z(t)_0^2$ is conserved. -/
theorem conserved_quantity_gradientFlow {ℓ : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ t, HasDerivAt z (-gradient (singleNeuronObj ℓ) (z t)) t) (t : ℝ) :
    z t 1 ^ 2 - z t 0 ^ 2 = z 0 1 ^ 2 - z 0 0 ^ 2 := by
  have horth : ∀ w : EuclideanSpace ℝ (Fin 2),
      w 0 * gradient (singleNeuronObj ℓ) w 0 - w 1 * gradient (singleNeuronObj ℓ) w 1 = 0 := by
    intro w
    by_cases hdiff : DifferentiableAt ℝ (singleNeuronObj ℓ) w
    · let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
        (w 0 * Real.exp τ) • !₂[1, 0] + (w 1 * Real.exp (-τ)) • !₂[0, 1]
      have hγ0 : HasDerivAt (fun τ ↦ w 0 * Real.exp τ) (w 0) 0 := by
        simpa using (Real.hasDerivAt_exp 0).const_mul (w 0)
      have hγ1 : HasDerivAt (fun τ ↦ w 1 * Real.exp (-τ)) (-w 1) 0 := by
        have hneg : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-1) 0 :=
          ((Real.hasDerivAt_exp (-0 : ℝ)).comp 0 (hasDerivAt_neg 0)).congr_deriv (by simp)
        exact (hneg.const_mul (w 1)).congr_deriv (by ring)
      have hγ : HasDerivAt γ (w 0 • !₂[1, 0] + (-w 1) • !₂[0, 1]) 0 :=
        (hγ0.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add (hγ1.smul_const !₂[0, 1])
      have hγ_0 : γ 0 = w := by ext i; fin_cases i <;> simp [γ]
      have hvec : w 0 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + (-w 1) • !₂[0, 1] =
          !₂[w 0, -w 1] := by
        ext i; fin_cases i <;> simp
      have hconst : (singleNeuronObj ℓ ∘ γ) = fun _ ↦ ℓ (w 0 * w 1) := by
        ext τ
        simp only [Function.comp_apply, singleNeuronObj_apply]
        congr 1
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        calc
          (w 0 * Real.exp τ * 1 + w 1 * Real.exp (-τ) * 0) *
              (w 0 * Real.exp τ * 0 + w 1 * Real.exp (-τ) * 1)
            = (w 0 * w 1) * (Real.exp τ * Real.exp (-τ)) := by ring
          _ = w 0 * w 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have h0 : HasDerivAt (singleNeuronObj ℓ ∘ γ) 0 0 := hconst ▸ hasDerivAt_const 0 _
      have hdiff' : DifferentiableAt ℝ (singleNeuronObj ℓ) (γ 0) := hγ_0 ▸ hdiff
      have h1' : HasDerivAt (singleNeuronObj ℓ ∘ γ)
          (fderiv ℝ (singleNeuronObj ℓ) (γ 0) !₂[w 0, -w 1]) 0 :=
        hdiff'.hasFDerivAt.comp_hasDerivAt 0 (hvec ▸ hγ)
      have h1 : HasDerivAt (singleNeuronObj ℓ ∘ γ)
          (fderiv ℝ (singleNeuronObj ℓ) w !₂[w 0, -w 1]) 0 := hγ_0 ▸ h1'
      have heq := h1.unique h0
      rw [← toDual_gradient (𝕜 := ℝ)] at heq
      simp only [toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      linarith
    · simp [gradient_eq_zero_of_not_differentiableAt hdiff]
  let g : ℝ → ℝ := fun s ↦ z s 1 ^ 2 - z s 0 ^ 2
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hz0 : HasDerivAt (fun u ↦ z u 0) (-gradient (singleNeuronObj ℓ) (z s) 0) s :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s
        (hz s)).congr_deriv rfl
    have hz1 : HasDerivAt (fun u ↦ z u 1) (-gradient (singleNeuronObj ℓ) (z s) 1) s :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt s
        (hz s)).congr_deriv rfl
    refine ((hz1.pow 2).sub (hz0.pow 2)).congr_deriv ?_
    have hs := horth (z s)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linarith
  exact is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0

/-- The diagonal line $y = x$ is invariant under gradient descent on $(x, y) \mapsto \ell(x y)$. -/
theorem invariant_line_pos (ℓ : ℝ → ℝ) (η x₀ : ℝ) (t : ℕ) :
    gdY ℓ η x₀ x₀ t = gdX ℓ η x₀ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [gdY_succ, gdX_succ, gdStepY_def, gdStepX_def, ih]

/-- The anti-diagonal line $y = -x$ is invariant under gradient descent on
$(x, y) \mapsto \ell(x y)$. -/
theorem invariant_line_neg (ℓ : ℝ → ℝ) (η x₀ : ℝ) (t : ℕ) :
    gdY ℓ η x₀ (-x₀) t = -gdX ℓ η x₀ (-x₀) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [gdY_succ, gdX_succ, gdStepY_def, gdStepX_def, ih]; ring

/-- Along the invariant line $y_0 = x_0$, the $x_t$ iterates coincide with 1D gradient descent on
$u \mapsto \frac{1}{2}\ell(u^2)$. -/
theorem invariant_line_reduced_gd {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ) (η x₀ : ℝ) (t : ℕ) :
    gdX ℓ η x₀ x₀ (t + 1) =
      gdX ℓ η x₀ x₀ t - η * deriv (fun u ↦ (1 / 2 : ℝ) * ℓ (u ^ 2)) (gdX ℓ η x₀ x₀ t) := by
  set x := gdX ℓ η x₀ x₀ t
  have hy : gdY ℓ η x₀ x₀ t = x := invariant_line_pos ℓ η x₀ t
  have hd : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ℓ (u ^ 2)) (deriv ℓ (x ^ 2) * x) x := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (((hℓ (x ^ 2)).hasDerivAt.comp x hsq).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  rw [gdX_succ, gdStepX_def, hy, hd.deriv]
  change x - η * deriv ℓ (x * x) * x = x - η * (deriv ℓ (x ^ 2) * x)
  simp [sq, mul_assoc]

private theorem deriv_neg_of_even {ℓ : ℝ → ℝ} (hℓ : Function.Even ℓ) (s : ℝ) :
    deriv ℓ (-s) = -deriv ℓ s := by
  by_cases hs : DifferentiableAt ℝ ℓ (-s)
  · have hcomp : HasDerivAt (fun u ↦ ℓ (-u)) (-deriv ℓ (-s)) s :=
      (hs.hasDerivAt.comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    have hfun : (fun u ↦ ℓ (-u)) = ℓ := funext hℓ
    rw [hfun] at hcomp
    linarith [hcomp.deriv]
  · have hs' : ¬DifferentiableAt ℝ ℓ s := by
      intro hds
      have hds' : DifferentiableAt ℝ ℓ (-(-s)) := by rwa [neg_neg]
      have hcomp : DifferentiableAt ℝ (fun u ↦ ℓ (-u)) (-s) :=
        hds'.comp (-s) (hasDerivAt_neg (-s)).differentiableAt
      have hfun : (fun u ↦ ℓ (-u)) = ℓ := funext hℓ
      rw [hfun] at hcomp
      exact hs hcomp
    simp [deriv_zero_of_not_differentiableAt hs, deriv_zero_of_not_differentiableAt hs']

private theorem deriv_neg_of_odd {g : ℝ → ℝ} (hg : Function.Odd g) (s : ℝ) :
    deriv g (-s) = deriv g s := by
  by_cases hs : DifferentiableAt ℝ g (-s)
  · have hcomp : HasDerivAt (fun u ↦ -g (-u)) (deriv g (-s)) s :=
      (hs.hasDerivAt.comp s (hasDerivAt_neg s)).neg.congr_deriv (by ring)
    have hfun : (fun u ↦ -g (-u)) = g := funext fun u ↦ by rw [hg u, neg_neg]
    rw [hfun] at hcomp
    exact hcomp.deriv.symm
  · have hs' : ¬DifferentiableAt ℝ g s := by
      intro hds
      have hds' : DifferentiableAt ℝ g (-(-s)) := by rwa [neg_neg]
      have hcomp : DifferentiableAt ℝ (fun u ↦ -g (-u)) (-s) :=
        (hds'.comp (-s) (hasDerivAt_neg (-s)).differentiableAt).neg
      have hfun : (fun u ↦ -g (-u)) = g := funext fun u ↦ by rw [hg u, neg_neg]
      rw [hfun] at hcomp
      exact hs hcomp
    simp [deriv_zero_of_not_differentiableAt hs, deriv_zero_of_not_differentiableAt hs']

/-- Along the invariant line $y_0 = -x_0$, when $\ell$ is even and differentiable, the $x_t$
iterates also follow 1D gradient descent on $u \mapsto \frac{1}{2}\ell(u^2)$. -/
theorem invariant_line_neg_reduced_gd {ℓ : ℝ → ℝ} (hEven : Function.Even ℓ)
    (hDiff : Differentiable ℝ ℓ) (η x₀ : ℝ) (t : ℕ) :
    gdX ℓ η x₀ (-x₀) (t + 1) =
      gdX ℓ η x₀ (-x₀) t -
        η * deriv (fun u ↦ (1 / 2 : ℝ) * ℓ (u ^ 2)) (gdX ℓ η x₀ (-x₀) t) := by
  set x := gdX ℓ η x₀ (-x₀) t
  have hy : gdY ℓ η x₀ (-x₀) t = -x := invariant_line_neg ℓ η x₀ t
  have hd : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ℓ (u ^ 2)) (deriv ℓ (x ^ 2) * x) x := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (((hDiff (x ^ 2)).hasDerivAt.comp x hsq).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  rw [gdX_succ, gdStepX_def, hy, hd.deriv]
  change x - η * deriv ℓ (x * -x) * -x = x - η * (deriv ℓ (x ^ 2) * x)
  have hxy : x * -x = -(x ^ 2) := by ring
  rw [hxy, deriv_neg_of_even hEven]
  ring

end FlowAndInvariance

/-! ### Elementary Properties of Single-Neuron Losses -/

section LossProperties

/-- For an even single-neuron loss, $\ell'$ is odd. -/
theorem even_deriv_odd {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ] (s : ℝ) :
    deriv ℓ (-s) = -deriv ℓ s :=
  deriv_neg_of_even hℓ.even s

/-- For a single-neuron loss, $\ell'(0) = 0$. -/
theorem deriv_zero_eq_zero {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] : deriv ℓ 0 = 0 := by
  have h := even_deriv_odd (ℓ := ℓ) 0
  rw [neg_zero] at h
  linarith

/-- Every single-neuron loss is globally minimized at the origin. -/
theorem minimal_at_zero {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ] (s : ℝ) : ℓ 0 ≤ ℓ s := by
  have ha0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcvx := hℓ.convex.2 (mem_univ s) (mem_univ (-s)) ha0 ha0 (by norm_num)
  have hzero : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • (-s) = 0 := by simp [smul_eq_mul]
  rw [hzero, hℓ.even s, smul_eq_mul] at hcvx
  linarith

/-- For a single-neuron loss, $|\ell'(s)| \le 1$ everywhere. -/
theorem abs_deriv_le_one {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ] (s : ℝ) : |deriv ℓ s| ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (x₀ := s) hℓ.lipschitz

/-- The derivative of a single-neuron loss is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_deriv {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ] : Monotone (deriv ℓ) :=
  monotone_iff_forall_lt.mpr fun _ _ hab ↦
    hℓ.convex.monotoneOn_deriv (fun x _ ↦ hℓ.differentiable x) (mem_univ _) (mem_univ _) hab.le

/-- The derivative of a single-neuron loss is continuous on $\mathbb{R}$ (by convexity and
Darboux's theorem). -/
theorem continuous_deriv {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ] : Continuous (deriv ℓ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmono := monotone_deriv (ℓ := ℓ)
  have hdr : ∀ a b, a ≤ b → ∀ y ∈ Icc a b,
      HasDerivWithinAt ℓ (deriv ℓ y) (Icc a b) y := fun _ _ _ y _ ↦
    (hℓ.differentiable y).hasDerivAt.hasDerivWithinAt
  have hright : ∃ b > x, deriv ℓ b ≤ deriv ℓ x + ε / 2 := by
    by_cases h : deriv ℓ (x + 1) ≤ deriv ℓ x + ε / 2
    · exact ⟨x + 1, by linarith, h⟩
    · push Not at h
      obtain ⟨b, hbmem, hbeq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt (by linarith)
        (hdr x (x + 1) (by linarith)) (by linarith : deriv ℓ x < deriv ℓ x + ε / 2) h
      exact ⟨b, hbmem.1, hbeq.le⟩
  have hleft : ∃ a < x, deriv ℓ x - ε / 2 ≤ deriv ℓ a := by
    by_cases h : deriv ℓ x - ε / 2 ≤ deriv ℓ (x - 1)
    · exact ⟨x - 1, by linarith, h⟩
    · push Not at h
      obtain ⟨a, hamem, haeq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt (by linarith)
        (hdr (x - 1) x (by linarith)) h (by linarith : deriv ℓ x - ε / 2 < deriv ℓ x)
      exact ⟨a, hamem.2, haeq.ge⟩
  obtain ⟨b, hbx, hble⟩ := hright
  obtain ⟨a, hax, hale⟩ := hleft
  refine ⟨min (b - x) (x - a), lt_min (sub_pos.mpr hbx) (sub_pos.mpr hax), fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hyab : a ≤ y ∧ y ≤ b := by
    have h1 := lt_of_lt_of_le hy (min_le_left _ _)
    have h2 := lt_of_lt_of_le hy (min_le_right _ _)
    cases abs_lt.mp h1; cases abs_lt.mp h2; constructor <;> linarith
  have hy_lo : deriv ℓ a ≤ deriv ℓ y := hmono hyab.1
  have hy_hi : deriv ℓ y ≤ deriv ℓ b := hmono hyab.2
  rw [abs_lt]
  constructor <;> linarith

/-- Limit $\lim_{s \to 0} \ell'(s)/s = 1$. -/
theorem tendsto_deriv_div_zero {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ] :
    Tendsto (fun s ↦ deriv ℓ s / s) (𝓝[≠] 0) (𝓝 1) := by
  have hd2 : HasDerivAt (deriv ℓ) 1 0 := by
    rw [← hℓ.secondDeriv_zero]
    exact hℓ.contDiffAt_zero.differentiableAt_deriv_two.hasDerivAt
  refine (hasDerivAt_iff_tendsto_slope.mp hd2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [slope, deriv_zero_eq_zero, div_eq_inv_mul]

/-- For $s \ge 0$, $\ell'(s) \ge 0$. -/
theorem deriv_nonneg_of_nonneg {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ deriv ℓ s := by
  rw [← deriv_zero_eq_zero (ℓ := ℓ)]
  exact monotone_deriv hs

/-- For $s > 0$, $\ell'(s) > 0$. -/
theorem deriv_pos_of_pos {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {s : ℝ} (hs : 0 < s) :
    0 < deriv ℓ s := by
  have hev : ∀ᶠ u in 𝓝[≠] 0, (1 / 2 : ℝ) < deriv ℓ u / u :=
    (tendsto_deriv_div_zero (ℓ := ℓ)).eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set t := min s (δ / 2)
  have htpos : 0 < t := lt_min hs (half_pos hδ)
  have htball : t ∈ Metric.ball (0 : ℝ) δ ∩ {0}ᶜ := by
    refine ⟨?_, htpos.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact (min_le_right s (δ / 2)).trans_lt (half_lt_self hδ)
  have hlt : (1 / 2 : ℝ) < deriv ℓ t / t := hball htball
  have hdt : (1 / 2 : ℝ) * t < deriv ℓ t := (lt_div_iff₀ htpos).mp hlt
  exact lt_of_lt_of_le (lt_trans (mul_pos (by norm_num) htpos) hdt)
    (monotone_deriv (min_le_left s (δ / 2)))

/-- Symmetry sign identity: $|\ell'(s)| = \ell'(|s|)$ for all $s \in \mathbb{R}$. -/
private theorem abs_deriv_eq_deriv_abs {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] (s : ℝ) :
    |deriv ℓ s| = deriv ℓ |s| := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, abs_of_nonneg (deriv_nonneg_of_nonneg hs)]
  · have hneg : 0 ≤ -s := neg_nonneg.mpr hs
    have hodd : deriv ℓ s = -deriv ℓ (-s) := by rw [even_deriv_odd, neg_neg]
    rw [abs_of_nonpos hs, hodd, abs_neg, abs_of_nonneg (deriv_nonneg_of_nonneg hneg)]

/-- Sign alignment: $0 \le \ell'(s) s$ for all $s \in \mathbb{R}$. -/
theorem deriv_mul_nonneg {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] (s : ℝ) : 0 ≤ deriv ℓ s * s := by
  rcases le_total 0 s with hs | hs
  · exact mul_nonneg (deriv_nonneg_of_nonneg hs) hs
  · have hle : deriv ℓ s ≤ 0 := by
      have := deriv_nonneg_of_nonneg (ℓ := ℓ) (neg_nonneg.mpr hs)
      rw [even_deriv_odd] at this
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos hle hs

/-- Nonnegativity of the secant ratio $\ell'(s) / s \ge 0$ for all $s \in \mathbb{R}$. -/
theorem deriv_div_nonneg {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] (s : ℝ) : 0 ≤ deriv ℓ s / s := by
  rcases eq_or_ne s 0 with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hs | hs
    · have hle : deriv ℓ s ≤ 0 := by
        have := deriv_nonneg_of_nonneg (ℓ := ℓ) (neg_nonneg.mpr hs.le)
        rw [even_deriv_odd] at this
        linarith
      exact div_nonneg_of_nonpos hle hs.le
    · exact div_nonneg (deriv_nonneg_of_nonneg hs.le) hs.le

/-- From `HasOriginRate ℓ β`, $\ell'(s) / s \le 1$ for all $s \in \mathbb{R}$. -/
theorem deriv_div_le_one_of_hasOriginRate {ℓ : ℝ → ℝ} {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) (s : ℝ) : deriv ℓ s / s ≤ 1 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · cases β with
    | top => exact (hasOriginRate_top_iff.mp hβ) s hs
    | coe b =>
      obtain ⟨_, c, hc, hbound⟩ := hasOriginRate_coe_iff.mp hβ
      refine (hbound s hs).trans ?_
      split_ifs
      · have hnn : 0 ≤ c * |s| ^ b := mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg s) b)
        linarith
      · norm_num

/-- From `HasOriginRate ℓ β`, $|\ell'(s)| \le |s|$ for all $s \in \mathbb{R}$. -/
theorem abs_deriv_le_abs_of_hasOriginRate {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) (s : ℝ) : |deriv ℓ s| ≤ |s| := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [deriv_zero_eq_zero]
  · have hnonneg := deriv_div_nonneg (ℓ := ℓ) s
    have hle := deriv_div_le_one_of_hasOriginRate hβ s
    have habs : |deriv ℓ s / s| ≤ 1 := by rwa [abs_of_nonneg hnonneg]
    rwa [abs_div, div_le_one (abs_pos.mpr hs)] at habs

/-- Linear lower bound $|\ell'(s)| \ge \frac{1}{2}|s|$ on a neighborhood $|s| < \varepsilon_0$ of
the origin. -/
theorem exists_pos_linear_lower_bound_deriv {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] :
    ∃ ε₀ > 0, ∀ s, |s| < ε₀ → (1 / 2 : ℝ) * |s| ≤ |deriv ℓ s| := by
  have hev : ∀ᶠ s in 𝓝[≠] 0, (1 / 2 : ℝ) < deriv ℓ s / s :=
    (tendsto_deriv_div_zero (ℓ := ℓ)).eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨ε₀, hε₀, fun s hs ↦ ?_⟩
  rcases eq_or_ne s 0 with rfl | hne
  · simp
  · have hmem : s ∈ Metric.ball (0 : ℝ) ε₀ ∩ {0}ᶜ :=
      ⟨by simpa [Real.dist_eq] using hs, hne⟩
    have hlt : (1 / 2 : ℝ) < deriv ℓ s / s := hball hmem
    have hgt : (1 / 2 : ℝ) ≤ |deriv ℓ s| / |s| := by
      have h1 := hlt.le
      rwa [← abs_of_nonneg (deriv_div_nonneg (ℓ := ℓ) s), abs_div] at h1
    exact (le_div_iff₀ (abs_pos.mpr hne)).mp hgt

/-- Uniform positive lower bound $|\ell'(s)| \ge c_1 > 0$ for $|s| \ge r > 0$. -/
theorem exists_pos_lower_bound_deriv_of_ge {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {r : ℝ} (hr : 0 < r) : ∃ c₁ > 0, ∀ s, r ≤ |s| → c₁ ≤ |deriv ℓ s| := by
  refine ⟨deriv ℓ r, deriv_pos_of_pos hr, fun s hs ↦ ?_⟩
  rw [abs_deriv_eq_deriv_abs]
  exact monotone_deriv hs

end LossProperties

/-! ### Higher-Order Origin Rate, Sharp Repairs, and Counterexamples -/

section HigherOrderAndRepairs

private theorem iteratedDeriv_two_even {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] :
    Function.Even (iteratedDeriv 2 ℓ) := by
  intro s
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_neg_of_odd (even_deriv_odd (ℓ := ℓ)) s

private theorem iteratedDeriv_three_zero {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] :
    iteratedDeriv 3 ℓ 0 = 0 := by
  have hodd : Function.Odd (iteratedDeriv 3 ℓ) := by
    intro s
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
    exact deriv_neg_of_even (iteratedDeriv_two_even (ℓ := ℓ)) s
  have h := hodd 0
  rw [neg_zero] at h
  linarith

private theorem tendsto_deriv_sub_linear_div_cube {ℓ : ℝ → ℝ} [hℓ : IsSingleNeuronLoss ℓ]
    (h4 : ContDiffAt ℝ 4 ℓ 0) :
    Tendsto (fun s ↦ (deriv ℓ s - s) / s ^ 3) (𝓝[≠] 0) (𝓝 (iteratedDeriv 4 ℓ 0 / 6)) := by
  have hev : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ 4 ℓ x := h4.eventually (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hc4 : ContDiffOn ℝ 4 ℓ (Metric.ball 0 δ) := fun x hx ↦ (hball hx).contDiffWithinAt
  have hc3_ball : ContDiffOn ℝ 3 (deriv ℓ) (Metric.ball 0 δ) := by
    simpa using hc4.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hr_eq : r = δ / 2 := rfl
  have hsub : Icc (-r) r ⊆ Metric.ball (0 : ℝ) δ := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hr_eq]
  have hc3 : ContDiffOn ℝ 3 (deriv ℓ) (Icc (-r) r) := hc3_ball.mono hsub
  have htay := Real.taylor_tendsto (x₀ := (0 : ℝ)) (convex_Icc (-r) r)
    ⟨by linarith, by linarith⟩ hc3
  have hnhds : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  rw [nhdsWithin_eq_nhds.mpr hnhds] at htay
  have hpoly : ∀ s, taylorWithinEval (deriv ℓ) 3 (Icc (-r) r) 0 s =
      s + (iteratedDeriv 4 ℓ 0 / 6) * s ^ 3 := by
    intro s
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hk : ∀ k ≤ 3, iteratedDerivWithin k (deriv ℓ) (Icc (-r) r) 0 =
        iteratedDeriv (k + 1) ℓ 0 := by
      intro k hk
      have hcd : ContDiffAt ℝ k (deriv ℓ) 0 := (hc3.contDiffAt hnhds).of_le (mod_cast hk)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) hcd
        ⟨by linarith, by linarith⟩, iteratedDeriv_succ']
    rw [hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), hk 3 (by omega)]
    have h1 : iteratedDeriv 1 ℓ 0 = 0 := by simp [deriv_zero_eq_zero]
    have h2 : iteratedDeriv 2 ℓ 0 = 1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hℓ.secondDeriv_zero]
    have h3 : iteratedDeriv 3 ℓ 0 = 0 := iteratedDeriv_three_zero
    simp only [sub_zero, smul_eq_mul, h1, h2, h3]
    norm_num [Nat.factorial]
    ring
  have hlim0 : Tendsto (fun s ↦ (deriv ℓ s - s) / s ^ 3 - iteratedDeriv 4 ℓ 0 / 6)
      (𝓝[≠] 0) (𝓝 0) := by
    refine (htay.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [hpoly s]
    field_simp
    ring
  simpa using hlim0.add_const (iteratedDeriv 4 ℓ 0 / 6)

/-- If $\ell$ satisfies `(A1)`, is $C^4$ near $0$, and satisfies `(A2)` for some $\beta$, then
$\ell^{(4)}(0) \le 0$. -/
theorem fourthDeriv_nonpos_of_hasOriginRate {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    (h4 : ContDiffAt ℝ 4 ℓ 0) {β : WithTop ℝ} (hβ : HasOriginRate ℓ β) :
    iteratedDeriv 4 ℓ 0 ≤ 0 := by
  have ht := tendsto_deriv_sub_linear_div_cube (ℓ := ℓ) h4
  have hle : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (deriv ℓ s - s) / s ^ 3 ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have hsub : deriv ℓ s / s - 1 ≤ 0 := sub_nonpos.mpr (deriv_div_le_one_of_hasOriginRate hβ s)
    have heq : (deriv ℓ s - s) / s ^ 3 = (deriv ℓ s / s - 1) / s ^ 2 := by field_simp
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg hsub (sq_nonneg s)
  linarith [le_of_tendsto ht hle]

/-- Local converse under `(A1)` and $\ell^{(4)}(0) < 0$: there exists $c > 0$ such that
$\ell'(s)/s \le 1 - c |s|^2$ for all $0 < |s| \le c$. -/
theorem hasOriginRate_two_local_of_fourthDeriv_neg {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    (h4 : ContDiffAt ℝ 4 ℓ 0) (hneg : iteratedDeriv 4 ℓ 0 < 0) :
    ∃ c > 0, ∀ s, 0 < |s| → |s| ≤ c → deriv ℓ s / s ≤ 1 - c * |s| ^ (2 : ℝ) := by
  set a := -iteratedDeriv 4 ℓ 0 / 12
  have ha : 0 < a := by simp only [a]; linarith
  have ht := tendsto_deriv_sub_linear_div_cube (ℓ := ℓ) h4
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (deriv ℓ s - s) / s ^ 3 < -a :=
    ht.eventually (Iio_mem_nhds (by simp only [a]; linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min a (ρ / 2), lt_min ha (half_pos hρ), fun s hs_pos hs_le ↦ ?_⟩
  have hs_ne : s ≠ 0 := abs_pos.mp hs_pos
  have hs_mem : s ∈ Metric.ball (0 : ℝ) ρ ∩ {0}ᶜ := by
    refine ⟨?_, hs_ne⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hs_le.trans_lt ((min_le_right a (ρ / 2)).trans_lt (half_lt_self hρ))
  have hlt : (deriv ℓ s - s) / s ^ 3 < -a := hball hs_mem
  have heq : (deriv ℓ s - s) / s ^ 3 = (deriv ℓ s / s - 1) / s ^ 2 := by field_simp
  rw [heq, div_lt_iff₀ (sq_pos_of_ne_zero hs_ne)] at hlt
  have hc_le : min a (ρ / 2) ≤ a := min_le_left _ _
  have hpow : |s| ^ (2 : ℝ) = s ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hpow]
  nlinarith [sq_nonneg s]

/-- Repaired converse of the fourth-derivative criterion: under `(A1)`, $C^4$ at $0$, and
$\ell^{(4)}(0) < 0$, `(A2)` holds with $\beta = 2$ provided the global bound $\ell'(s)/s \le 1$
holds for all $s \ne 0$. -/
theorem hasOriginRate_two_of_fourthDeriv_neg {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    (h4 : ContDiffAt ℝ 4 ℓ 0) (hneg : iteratedDeriv 4 ℓ 0 < 0)
    (h_top : ∀ s ≠ 0, deriv ℓ s / s ≤ 1) :
    HasOriginRate ℓ (2 : ℝ) := by
  obtain ⟨c, hc, hloc⟩ := hasOriginRate_two_local_of_fourthDeriv_neg (ℓ := ℓ) h4 hneg
  rw [hasOriginRate_coe_iff]
  refine ⟨by norm_num, c, hc, fun s hs ↦ ?_⟩
  split_ifs with hsc
  · exact hloc s (abs_pos.mpr hs) hsc
  · simpa using h_top s hs

/-- Exact equivalence characterization: under `(A1)`, $C^4$ at $0$, and $\ell^{(4)}(0) < 0$,
`(A2)` holds with $\beta = 2$ if and only if $\ell'(s)/s \le 1$ for all $s \ne 0$. -/
theorem hasOriginRate_two_iff_of_fourthDeriv_neg {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    (h4 : ContDiffAt ℝ 4 ℓ 0) (hneg : iteratedDeriv 4 ℓ 0 < 0) :
    HasOriginRate ℓ (2 : ℝ) ↔ ∀ s ≠ 0, deriv ℓ s / s ≤ 1 :=
  ⟨fun h s _ ↦ deriv_div_le_one_of_hasOriginRate h s,
   hasOriginRate_two_of_fourthDeriv_neg h4 hneg⟩

/-- Corollary when $\ell'$ is $1$-Lipschitz: `(A1)`, $C^4$ at $0$, and $\ell^{(4)}(0) < 0$ imply
`(A2)` with $\beta = 2$. -/
theorem hasOriginRate_two_of_lipschitz_deriv_of_fourthDeriv_neg {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    (hlip' : LipschitzWith 1 (deriv ℓ)) (h4 : ContDiffAt ℝ 4 ℓ 0)
    (hneg : iteratedDeriv 4 ℓ 0 < 0) :
    HasOriginRate ℓ (2 : ℝ) := by
  refine hasOriginRate_two_of_fourthDeriv_neg h4 hneg fun s hs ↦ ?_
  have hdist : dist (deriv ℓ s) (deriv ℓ 0) ≤ (1 : ℝ≥0) * dist s 0 := hlip'.dist_le_mul s 0
  rw [deriv_zero_eq_zero, NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_zero,
    sub_zero] at hdist
  calc
    deriv ℓ s / s ≤ |deriv ℓ s / s| := le_abs_self _
    _ = |deriv ℓ s| / |s| := abs_div _ _
    _ ≤ 1 := (div_le_one (abs_pos.mpr hs)).mpr hdist

/-- Repaired `(A2+)` bound on compact intervals $|s| \le r$: under `(A1)` and finite-exponent
`(A2)`, `(A2+)` holds if $\ell'(s)/s < 1$ for all $s \ne 0$. -/
theorem hasOriginRate_strong {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) (h_lt : ∀ s ≠ 0, deriv ℓ s / s < 1) (r : ℝ) :
    ∃ c > 0, ∀ s, 0 < |s| → |s| ≤ r → deriv ℓ s / s ≤ 1 - c * |s| ^ b := by
  obtain ⟨_, c₀, hc₀, hbound⟩ := hasOriginRate_coe_iff.mp hb
  by_cases hrc : r ≤ c₀
  · refine ⟨c₀, hc₀, fun s hs_pos hs_le ↦ ?_⟩
    have h1 := hbound s (abs_pos.mp hs_pos)
    split_ifs at h1 with hsc
    · exact h1
    · exact absurd (hs_le.trans hrc) hsc
  · push Not at hrc
    let φ : ℝ → ℝ := fun s ↦ (1 - deriv ℓ s / s) / s ^ b
    have hcont : ContinuousOn φ (Icc c₀ r) := by
      refine ContinuousOn.div (continuousOn_const.sub ?_) ?_ ?_
      · exact continuous_deriv.continuousOn.div continuousOn_id fun s hs ↦
          (lt_of_lt_of_le hc₀ (mem_Icc.mp hs).1).ne'
      · exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le hc₀ hs.1).ne'
      · intro s hs
        exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hc₀ hs.1) b).ne'
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hrc.le) hcont
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hc₀ hs₀_mem.1
    have hφ_pos : 0 < φ s₀ :=
      div_pos (sub_pos.mpr (h_lt s₀ hs₀_pos.ne')) (Real.rpow_pos_of_pos hs₀_pos b)
    refine ⟨min c₀ (φ s₀), lt_min hc₀ hφ_pos, fun s hs_pos hs_le ↦ ?_⟩
    have hpow_nn : 0 ≤ |s| ^ b := Real.rpow_nonneg (abs_nonneg s) b
    by_cases hsc : |s| ≤ c₀
    · have h1 := hbound s (abs_pos.mp hs_pos)
      split_ifs at h1
      exact h1.trans (by nlinarith [min_le_left c₀ (φ s₀)])
    · push Not at hsc
      have hmin := hs₀_min ⟨hsc.le, hs_le⟩
      have hratio : deriv ℓ s / s = deriv ℓ |s| / |s| := by
        rcases le_total 0 s with hs | hs
        · rw [abs_of_nonneg hs]
        · rw [abs_of_nonpos hs, even_deriv_odd, div_neg, neg_div, neg_neg]
      have hle_φ : min c₀ (φ s₀) ≤ (1 - deriv ℓ |s| / |s|) / |s| ^ b :=
        (min_le_right c₀ (φ s₀)).trans hmin
      have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hs_pos b)).mp hle_φ
      linarith

/-- Sharp necessary and sufficient characterization of `(A2+)` under `(A1)` and `(A2)`. -/
theorem hasOriginRate_strong_iff {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hb : HasOriginRate ℓ (b : WithTop ℝ)) :
    (∀ r > 0, ∃ c > 0, ∀ s, 0 < |s| → |s| ≤ r → deriv ℓ s / s ≤ 1 - c * |s| ^ b) ↔
      (∀ s ≠ 0, deriv ℓ s / s < 1) := by
  refine ⟨fun h s hs ↦ ?_, fun h r _ ↦ hasOriginRate_strong hb h r⟩
  obtain ⟨c, hc, hbound⟩ := h |s| (abs_pos.mpr hs)
  have h1 := hbound s (abs_pos.mpr hs) le_rfl
  have h2 : 0 < c * |s| ^ b := mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr hs) b)
  linarith

/-- `(A2+)` holds under `(A1)`, finite-exponent `(A2)`, and $1$-Lipschitzness of $\ell'$. -/
theorem hasOriginRate_strong_of_lipschitz_deriv {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {b : ℝ}
    (hlip' : LipschitzWith 1 (deriv ℓ)) (hb : HasOriginRate ℓ (b : WithTop ℝ)) (r : ℝ) :
    ∃ c > 0, ∀ s, 0 < |s| → |s| ≤ r → deriv ℓ s / s ≤ 1 - c * |s| ^ b := by
  refine hasOriginRate_strong hb ?_ r
  obtain ⟨_, c₀, hc₀, hbound⟩ := hasOriginRate_coe_iff.mp hb
  have hc₀_lt : deriv ℓ c₀ < c₀ := by
    have h1 := hbound c₀ hc₀.ne'
    split_ifs at h1 with hc₀_le
    · have hpos : 0 < c₀ * |c₀| ^ b := mul_pos hc₀ (Real.rpow_pos_of_pos (abs_pos.mpr hc₀.ne') b)
      exact (div_lt_one hc₀).mp (lt_of_le_of_lt h1 (by linarith))
    · exact absurd (by simp [abs_of_pos hc₀]) hc₀_le
  intro s hs
  by_cases hsc : |s| ≤ c₀
  · have h1 := hbound s hs
    split_ifs at h1
    have hpos : 0 < c₀ * |s| ^ b := mul_pos hc₀ (Real.rpow_pos_of_pos (abs_pos.mpr hs) b)
    linarith
  · push Not at hsc
    have hratio : deriv ℓ s / s = deriv ℓ |s| / |s| := by
      rcases le_total 0 s with hle | hle
      · rw [abs_of_nonneg hle]
      · rw [abs_of_nonpos hle, even_deriv_odd, div_neg, neg_div, neg_neg]
    have hdist : dist (deriv ℓ |s|) (deriv ℓ c₀) ≤ (1 : ℝ≥0) * dist |s| c₀ :=
      hlip'.dist_le_mul |s| c₀
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hsc)] at hdist
    have hle_diff : deriv ℓ |s| - deriv ℓ c₀ ≤ |s| - c₀ := (le_abs_self _).trans hdist
    rw [hratio, div_lt_one (abs_pos.mpr hs)]
    linarith

private def squashDeriv (a b s : ℝ) : ℝ :=
  (s + a * s ^ 3 + b * s ^ 5) / √(1 + (s + a * s ^ 3 + b * s ^ 5) ^ 2)

private def squashLoss (a b s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, squashDeriv a b t

private lemma squashDeriv_contDiff (a b : ℝ) : ContDiff ℝ ∞ (squashDeriv a b) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have hnz : 1 + (s + a * s ^ 3 + b * s ^ 5) ^ 2 ≠ 0 := by positivity
  have hp : ContDiffAt ℝ ∞ (fun x : ℝ ↦ x + a * x ^ 3 + b * x ^ 5) s := by fun_prop
  have hsq : ContDiffAt ℝ ∞ (fun x : ℝ ↦ √(1 + (x + a * x ^ 3 + b * x ^ 5) ^ 2)) s :=
    (Real.contDiffAt_sqrt hnz).comp s (by fun_prop)
  exact hp.div hsq (Real.sqrt_ne_zero'.mpr (by positivity))

private lemma squashLoss_prop (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsSingleNeuronLoss (squashLoss a b) ∧ ContDiff ℝ ∞ (squashLoss a b) ∧
      ∀ s, deriv (squashLoss a b) s = squashDeriv a b s := by
  have hg_cd : ContDiff ℝ ∞ (squashDeriv a b) := squashDeriv_contDiff a b
  have hg_cont : Continuous (squashDeriv a b) := hg_cd.continuous
  have hderiv : ∀ s, HasDerivAt (squashLoss a b) (squashDeriv a b s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hderiv_eq : ∀ s, deriv (squashLoss a b) s = squashDeriv a b s := fun s ↦ (hderiv s).deriv
  have hg_odd : Function.Odd (squashDeriv a b) := fun s ↦ by
    dsimp [squashDeriv]
    have hp : -s + a * (-s) ^ 3 + b * (-s) ^ 5 = -(s + a * s ^ 3 + b * s ^ 5) := by ring
    simp only [hp, neg_sq]
    ring
  have hℓ_even : Function.Even (squashLoss a b) := fun s ↦ by
    dsimp [squashLoss]
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (squashDeriv a b)
    simp only [neg_zero] at hcomp
    rw [intervalIntegral.integral_symm (-s) 0, ← hcomp]
    calc
      -(∫ x in (0 : ℝ)..s, squashDeriv a b (-x))
        = -(∫ x in (0 : ℝ)..s, -squashDeriv a b x) := by
          congr 1; exact intervalIntegral.integral_congr fun t _ ↦ hg_odd t
      _ = ∫ t in (0 : ℝ)..s, squashDeriv a b t := by rw [intervalIntegral.integral_neg, neg_neg]
  have hg_mono : Monotone (squashDeriv a b) := by
    refine monotone_of_deriv_nonneg (hg_cd.differentiable (by simp)) fun s ↦ ?_
    set p : ℝ → ℝ := fun x ↦ x + a * x ^ 3 + b * x ^ 5
    have hp_d : HasDerivAt p (1 + 3 * a * s ^ 2 + 5 * b * s ^ 4) s := by
      have hd := ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).const_mul a)).add
        ((hasDerivAt_pow 5 s).const_mul b)
      exact hd.congr_deriv (by ring)
    have h1p : 1 + p s ^ 2 ≠ 0 := by positivity
    have hsq_d : HasDerivAt (fun x ↦ √(1 + p x ^ 2))
        ((2 * p s * (1 + 3 * a * s ^ 2 + 5 * b * s ^ 4)) / (2 * √(1 + p s ^ 2))) s := by
      have hinner : HasDerivAt (fun x ↦ 1 + p x ^ 2)
          (2 * p s * (1 + 3 * a * s ^ 2 + 5 * b * s ^ 4)) s := by
        simpa [mul_comm, mul_assoc] using (hp_d.pow 2).const_add 1
      exact hinner.sqrt h1p
    have hg_d := HasDerivAt.div hp_d hsq_d (Real.sqrt_ne_zero'.mpr (by positivity))
    change 0 ≤ deriv (p / fun x ↦ √(1 + p x ^ 2)) s
    rw [hg_d.deriv]
    have hrt : 0 < √(1 + p s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq_rt : √(1 + p s ^ 2) ^ 2 = 1 + p s ^ 2 := Real.sq_sqrt (by positivity)
    have hdp_ge : 1 ≤ 1 + 3 * a * s ^ 2 + 5 * b * s ^ 4 := by
      nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
    have hnum : (1 + 3 * a * s ^ 2 + 5 * b * s ^ 4) * √(1 + p s ^ 2) -
        p s * (2 * p s * (1 + 3 * a * s ^ 2 + 5 * b * s ^ 4) / (2 * √(1 + p s ^ 2))) =
        (1 + 3 * a * s ^ 2 + 5 * b * s ^ 4) / √(1 + p s ^ 2) := by
      field_simp
      rw [hsq_rt]
      ring
    rw [hnum]
    exact div_nonneg (div_nonneg (by linarith) hrt.le) (sq_nonneg _)
  have hg_abs : ∀ s, |squashDeriv a b s| ≤ 1 := fun s ↦ by
    dsimp [squashDeriv]
    have hrt : 0 < √(1 + (s + a * s ^ 3 + b * s ^ 5) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hrt, div_le_one hrt, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hℓ_diff : Differentiable ℝ (squashLoss a b) := fun s ↦ (hderiv s).differentiableAt
  have hℓ_cvx : ConvexOn ℝ Set.univ (squashLoss a b) :=
    Monotone.convexOn_univ_of_deriv hℓ_diff (fun s t hst ↦ by simpa [hderiv_eq] using hg_mono hst)
  have hℓ_lip : LipschitzWith 1 (squashLoss a b) :=
    lipschitzWith_of_nnNorm_deriv_le hℓ_diff fun s ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hderiv_eq]
      exact hg_abs s
  have hℓ_cd : ContDiff ℝ ∞ (squashLoss a b) :=
    contDiff_infty_iff_deriv.mpr ⟨hℓ_diff, by simpa [funext hderiv_eq] using hg_cd⟩
  have hg_d0 : deriv (deriv (squashLoss a b)) 0 = 1 := by
    rw [funext hderiv_eq]
    set p : ℝ → ℝ := fun x ↦ x + a * x ^ 3 + b * x ^ 5
    have hp_d : HasDerivAt p 1 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul a)).add
        ((hasDerivAt_pow 5 (0 : ℝ)).const_mul b)
      exact hd.congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun x ↦ √(1 + p x ^ 2)) 0 0 := by
      have hinner : HasDerivAt (fun x ↦ 1 + p x ^ 2) 0 0 := by
        simpa [p] using (hp_d.pow 2).const_add 1
      simpa [p] using hinner.sqrt (by norm_num [p])
    exact (HasDerivAt.div hp_d hsq_d (by norm_num [p])).deriv.trans (by norm_num [p])
  exact ⟨⟨hℓ_cvx, hℓ_even, hℓ_lip, hℓ_diff, hℓ_cd.contDiffAt.of_le (by simp), hg_d0⟩,
    hℓ_cd, hderiv_eq⟩

/-- Smooth ($C^\infty$) counterexample to the un-repaired converse of the fourth-derivative
criterion: $\ell$ satisfies `(A1)`, is $C^\infty$ everywhere, and has $\ell^{(4)}(0) = -3 < 0$,
yet $\ell'(1/2)/(1/2) = \sqrt{2} > 1$, so `(A2)` fails for every $\beta \in (1, \infty]$. -/
theorem counterexample_hasOriginRate_two_of_fourthDeriv_neg :
    ∃ ℓ : ℝ → ℝ, IsSingleNeuronLoss ℓ ∧ ContDiff ℝ ∞ ℓ ∧ iteratedDeriv 4 ℓ 0 < 0 ∧
      ∀ β : WithTop ℝ, ¬HasOriginRate ℓ β := by
  obtain ⟨hloss, hcd, hder⟩ := squashLoss_prop 0 16 (by norm_num) (by norm_num)
  have ht1 := @tendsto_deriv_sub_linear_div_cube (squashLoss 0 16) hloss
    (hcd.contDiffAt.of_le (by simp))
  have ht2 : Tendsto (fun s ↦ (deriv (squashLoss 0 16) s - s) / s ^ 3)
      (𝓝[≠] 0) (𝓝 (-1 / 2 : ℝ)) := by
    have hlim : Tendsto (fun s : ℝ ↦
        -(1 + 16 * s ^ 4) ^ 2 / (√(1 + (s + 16 * s ^ 5) ^ 2) *
          (1 + √(1 + (s + 16 * s ^ 5) ^ 2))) +
        16 * s ^ 2 / √(1 + (s + 16 * s ^ 5) ^ 2)) (𝓝 0) (𝓝 (-1 / 2 : ℝ)) := by
      have h0 : (-(1 + 16 * (0 : ℝ) ^ 4) ^ 2 / (√(1 + ((0 : ℝ) + 16 * 0 ^ 5) ^ 2) *
          (1 + √(1 + ((0 : ℝ) + 16 * 0 ^ 5) ^ 2))) +
          16 * (0 : ℝ) ^ 2 / √(1 + ((0 : ℝ) + 16 * 0 ^ 5) ^ 2) : ℝ) = -1 / 2 := by
        norm_num
      rw [← h0]
      refine ContinuousAt.tendsto (Continuous.continuousAt ?_)
      refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_)
        (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_)
      · have hpos : 0 < √(1 + (x + 16 * x ^ 5) ^ 2) := Real.sqrt_pos.mpr (by positivity)
        positivity
      · exact (Real.sqrt_pos.mpr (by positivity)).ne'
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [hder s]
    dsimp [squashDeriv]
    have h0p : s + 0 * s ^ 3 + 16 * s ^ 5 = s + 16 * s ^ 5 := by ring
    rw [h0p]
    set r := √(1 + (s + 16 * s ^ 5) ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = 1 + (s + 16 * s ^ 5) ^ 2 := Real.sq_sqrt (by positivity)
    have h1r : 1 + r ≠ 0 := by linarith
    field_simp
    calc
      s ^ 2 * (-(1 + 16 * s ^ 4) ^ 2 + 16 * s ^ 2 * (1 + r))
        = 1 - r ^ 2 + 16 * s ^ 4 * (1 + r) := by rw [hr_sq]; ring
      _ = (1 + r) * (1 + 16 * s ^ 4 - r) := by ring
  have h4 : iteratedDeriv 4 (squashLoss 0 16) 0 = -3 := by
    linarith [tendsto_nhds_unique ht1 ht2]
  refine ⟨squashLoss 0 16, hloss, hcd, by linarith, fun β hβ ↦ ?_⟩
  have hle := deriv_div_le_one_of_hasOriginRate hβ (1 / 2)
  rw [hder (1 / 2)] at hle
  have hval : squashDeriv 0 16 (1 / 2) / (1 / 2) = √2 := by
    have h1 : (1 / 2 : ℝ) + 0 * (1 / 2 : ℝ) ^ 3 + 16 * (1 / 2 : ℝ) ^ 5 = 1 := by norm_num
    rw [squashDeriv, h1]
    calc
      1 / √(1 + 1 ^ 2) / (1 / 2) = 2 / √2 := by
        rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]; ring
      _ = √2 := Real.div_sqrt
  rw [hval] at hle
  have hgt : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Smooth ($C^\infty$) counterexample to the un-repaired `(A2+)` implication: $\ell$ satisfies
`(A1)`, is $C^\infty$ everywhere, and satisfies `(A2)` with $\beta = 2$, yet at
$s_0 = \sqrt{5}/3 \in (0, 1)$, $\ell'(s_0)/s_0 = 1$, so `(A2+)` fails for $r = 1$. -/
theorem counterexample_hasOriginRate_strong :
    ∃ ℓ : ℝ → ℝ, IsSingleNeuronLoss ℓ ∧ ContDiff ℝ ∞ ℓ ∧ HasOriginRate ℓ (2 : ℝ) ∧
      ∃ r > 0, ¬∃ c > 0, ∀ s, 0 < |s| → |s| ≤ r → deriv ℓ s / s ≤ 1 - c * |s| ^ (2 : ℝ) := by
  let a : ℝ := 9 / 80
  let b : ℝ := 567 / 400
  have ha_val : a = 9 / 80 := rfl
  have hb_val : b = 567 / 400 := rfl
  obtain ⟨hloss, hcd, hder⟩ := squashLoss_prop a b (by norm_num [a]) (by norm_num [b])
  have hP : ∀ u : ℝ, 1 - (1 - u) * (1 + a * u + b * u ^ 2) ^ 2 =
      u * (u - 5 / 9) ^ 2 *
        (2511 / 1000 + (86751 / 160000) * u + (321489 / 160000) * u ^ 2) := fun u ↦ by
    dsimp [a, b]; ring
  have hgs_div : ∀ s ≠ 0, squashDeriv a b s / s =
      (1 + a * s ^ 2 + b * s ^ 4) / √(1 + (s + a * s ^ 3 + b * s ^ 5) ^ 2) := fun s hs ↦ by
    have hmul : squashDeriv a b s =
        s * (1 + a * s ^ 2 + b * s ^ 4) / √(1 + (s + a * s ^ 3 + b * s ^ 5) ^ 2) := by
      dsimp [squashDeriv]; ring_nf
    rw [hmul, mul_div_assoc, mul_div_cancel_left₀ _ hs]
  have hle_one : ∀ s ≠ 0, squashDeriv a b s / s ≤ 1 := fun s hs ↦ by
    have hsq_pos : 0 < √(1 + (s + a * s ^ 3 + b * s ^ 5) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hgs_div s hs, div_le_one hsq_pos]
    rcases le_or_gt 1 (s ^ 2) with hs1 | hs1
    · have hrt_le : 1 + a * s ^ 2 + b * s ^ 4 ≤ |s| * (1 + a * s ^ 2 + b * s ^ 4) := by
        have h1s : 1 ≤ |s| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hs1
        have hpos : 0 ≤ 1 + a * s ^ 2 + b * s ^ 4 := by positivity
        nlinarith
      have hsq_le : (s + a * s ^ 3 + b * s ^ 5) ^ 2 =
          s ^ 2 * (1 + a * s ^ 2 + b * s ^ 4) ^ 2 := by ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + a * s ^ 2 + b * s ^ 4)]
      refine Real.sqrt_le_sqrt ?_
      rw [hsq_le]
      nlinarith [sq_nonneg (1 + a * s ^ 2 + b * s ^ 4), sq_abs s]
    · have hPu : 0 ≤ 1 - (1 - s ^ 2) * (1 + a * s ^ 2 + b * s ^ 4) ^ 2 := by
        rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hP (s ^ 2)]
        have hq : 0 ≤ 2511 / 1000 + (86751 / 160000) * s ^ 2 +
            (321489 / 160000) * (s ^ 2) ^ 2 := by positivity
        exact mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg _)) hq
      have hsq_le : (1 + a * s ^ 2 + b * s ^ 4) ^ 2 ≤ 1 + (s + a * s ^ 3 + b * s ^ 5) ^ 2 := by
        have hid : (1 + a * s ^ 2 + b * s ^ 4) ^ 2 - (s + a * s ^ 3 + b * s ^ 5) ^ 2 =
            (1 - s ^ 2) * (1 + a * s ^ 2 + b * s ^ 4) ^ 2 := by ring
        linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + a * s ^ 2 + b * s ^ 4)]
      exact Real.sqrt_le_sqrt hsq_le
  have hloc : ∀ s, 0 < |s| → |s| ≤ (1 / 8 : ℝ) →
      squashDeriv a b s / s ≤ 1 - (1 / 8 : ℝ) * |s| ^ (2 : ℝ) := by
    intro s hs_pos hs_le
    have hpow : |s| ^ (2 : ℝ) = s ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hpow]
    set u := s ^ 2
    have hsu : u ≤ 1 / 64 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg s) hs_le 2
      rw [sq_abs] at h1
      linarith
    have hu : 0 ≤ u ∧ u ≤ 1 / 64 := ⟨sq_nonneg s, hsu⟩
    have hnum_pos : 0 ≤ 1 - (1 / 8 : ℝ) * u := by linarith [hu.1, hu.2]
    have hsq_pos : 0 < √(1 + (s + a * s ^ 3 + b * s ^ 5) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hgs_div s (abs_pos.mp hs_pos), div_le_iff₀ hsq_pos]
    have hp_ge : 1 ≤ 1 + a * u + b * u ^ 2 := by
      have hpos : 0 ≤ (9 / 80 : ℝ) * u + (567 / 400) * u ^ 2 := by positivity
      dsimp only [a, b]
      linarith
    have hp_le : 1 + a * u + b * u ^ 2 ≤ 1 + (1 / 5 : ℝ) * u := by
      have hu2 : u ^ 2 ≤ (1 / 64) * u := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hu.2 hu.1
      dsimp only [a, b]
      linarith
    have hp_sq_le : (1 + a * u + b * u ^ 2) ^ 2 ≤ 1 + (1 / 2 : ℝ) * u := by
      have hp_nn : 0 ≤ 1 + a * u + b * u ^ 2 := by linarith
      have hsq1 : (1 + a * u + b * u ^ 2) ^ 2 ≤ (1 + (1 / 5 : ℝ) * u) ^ 2 :=
        pow_le_pow_left₀ hp_nn hp_le 2
      have hu2 : u ^ 2 ≤ (1 / 64) * u := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hu.2 hu.1
      have hquad : (1 + (1 / 5 : ℝ) * u) ^ 2 = 1 + (2 / 5 : ℝ) * u + (1 / 25 : ℝ) * u ^ 2 := by ring
      linarith
    have hrhs_ge : 1 + (1 / 2 : ℝ) * u ≤
        (1 - (1 / 8 : ℝ) * u) ^ 2 * (1 + u * (1 + a * u + b * u ^ 2) ^ 2) := by
      have hp_sq_ge : 1 ≤ (1 + a * u + b * u ^ 2) ^ 2 := by nlinarith [hp_ge]
      have hu_mul : u ≤ u * (1 + a * u + b * u ^ 2) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hp_sq_ge hu.1
      have h1 : (1 - (1 / 8 : ℝ) * u) ^ 2 * (1 + u) ≤
          (1 - (1 / 8 : ℝ) * u) ^ 2 * (1 + u * (1 + a * u + b * u ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have hu3 : 0 ≤ u ^ 3 := by positivity
      have h2 : 1 + (1 / 2 : ℝ) * u ≤ (1 - (1 / 8 : ℝ) * u) ^ 2 * (1 + u) := by
        nlinarith [hu.1, hu.2, hu3]
      linarith
    have hpoly_ineq : (1 + a * u + b * u ^ 2) ^ 2 ≤
        (1 - (1 / 8 : ℝ) * u) ^ 2 * (1 + u * (1 + a * u + b * u ^ 2) ^ 2) :=
      hp_sq_le.trans hrhs_ge
    have hsq_p : (s + a * s ^ 3 + b * s ^ 5) ^ 2 = u * (1 + a * u + b * u ^ 2) ^ 2 := by
      dsimp [u]; ring
    have hsqrt_ineq : 1 + a * u + b * u ^ 2 ≤
        (1 - (1 / 8 : ℝ) * u) * √(1 + u * (1 + a * u + b * u ^ 2) ^ 2) :=
      calc
        1 + a * u + b * u ^ 2 = √((1 + a * u + b * u ^ 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ √((1 - (1 / 8 : ℝ) * u) ^ 2 * (1 + u * (1 + a * u + b * u ^ 2) ^ 2)) :=
          Real.sqrt_le_sqrt hpoly_ineq
        _ = (1 - (1 / 8 : ℝ) * u) * √(1 + u * (1 + a * u + b * u ^ 2) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnum_pos]
    have hu4 : u ^ 2 = s ^ 4 := by dsimp [u]; ring
    simpa [hsq_p, hu4] using hsqrt_ineq
  have hrate : HasOriginRate (squashLoss a b) (2 : ℝ) := by
    rw [hasOriginRate_coe_iff]
    refine ⟨by norm_num, 1 / 8, by norm_num, fun s hs ↦ ?_⟩
    rw [hder s]
    split_ifs with hsc
    · exact hloc s (abs_pos.mpr hs) hsc
    · exact (hle_one s hs).trans (by norm_num)
  refine ⟨squashLoss a b, hloss, hcd, hrate, 1, by norm_num, fun ⟨c, hc, hbound⟩ ↦ ?_⟩
  set s₀ : ℝ := √(5 / 9)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by norm_num)
  have hs₀_sq : s₀ ^ 2 = 5 / 9 := Real.sq_sqrt (by norm_num)
  have hs₀_le : |s₀| ≤ 1 := by
    rw [abs_of_pos hs₀_pos, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hfail := hbound s₀ (by rwa [abs_of_pos hs₀_pos]) hs₀_le
  have hval : deriv (squashLoss a b) s₀ / s₀ = 1 := by
    rw [hder s₀, hgs_div s₀ hs₀_pos.ne']
    have hnum : (1 + a * s₀ ^ 2 + b * s₀ ^ 4 : ℝ) = 3 / 2 := by
      rw [show s₀ ^ 4 = (s₀ ^ 2) ^ 2 by ring, hs₀_sq]
      dsimp [a, b]; norm_num
    have hden : (1 + (s₀ + a * s₀ ^ 3 + b * s₀ ^ 5) ^ 2 : ℝ) = 9 / 4 := by
      have hp : (s₀ + a * s₀ ^ 3 + b * s₀ ^ 5) ^ 2 =
          s₀ ^ 2 * (1 + a * s₀ ^ 2 + b * s₀ ^ 4) ^ 2 := by ring
      rw [hp, hnum, hs₀_sq]; norm_num
    rw [hnum, hden, Real.sqrt_div (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hpow : |s₀| ^ (2 : ℝ) = 5 / 9 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, hs₀_sq]
  rw [hval, hpow] at hfail
  linarith

end HigherOrderAndRepairs

end Papers.arxiv_2212_07469

end
end
