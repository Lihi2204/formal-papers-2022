module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eike Cramer, Leonard Paeleke, Alexander
   Mitsos, and Manuel Dahmen, "Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for
   Profitable and Reliable Delivery Commitments by Wind Farm Operators", arXiv:2204.02242 (v1),
   https://arxiv.org/abs/2204.02242. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2204_02242.Defs

import Mathlib.Tactic.Ring

/-!
# Conditional Normalizing Flows and RealNVP Coupling Layers (`arXiv:2204.02242v1`)

Formalization of Section 2 of Eike Cramer, Leonard Paeleke, Alexander Mitsos, and Manuel Dahmen,
*Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for Profitable and Reliable
Delivery Commitments by Wind Farm Operators* (`arXiv:2204.02242v1`), in
`namespace Papers.arxiv_2204_02242` using only standard Lean axioms:

1. **Unconditional and conditional normalizing flow densities**: change-of-variables probability
   densities $p_X(\mathbf{x}) = \phi(T^{-1}(\mathbf{x}))
   \lvert\det \mathbf{J}_{T^{-1}}(\mathbf{x})\rvert$ and
   $p_{X\mid Y}(\mathbf{x}\mid\mathbf{y}) = \phi(T^{-1}(\mathbf{x},\mathbf{y}))
   \lvert\det \mathbf{J}_{T^{-1}}(\mathbf{x},\mathbf{y})\rvert$, exact Gaussian measure
   pushforward, unit probability mass, positivity, and log-likelihood expansion.
2. **Conditional RealNVP coupling layers and alternating architectures**: conditional RealNVP
   layers with prefix-dependent conditioners, identical conditioner inputs on forward and inverse
   passes, lower-triangular Jacobians, exact log-determinant and pushforward density formulas,
   half-swap involutions, and two-layer alternating RealNVP composition.

## Main declarations

* `Papers.arxiv_2204_02242.uncondFlowDensity`,
  `Papers.arxiv_2204_02242.map_stdGaussianPiMeasure_uncondFlow_eq_withDensity`,
  `Papers.arxiv_2204_02242.condFlowDensity`, `Papers.arxiv_2204_02242.condFlowLogLikelihood`,
  `Papers.arxiv_2204_02242.map_stdGaussianPiMeasure_condFlow_eq_withDensity`,
  `Papers.arxiv_2204_02242.integral_condFlowDensity_eq_one`,
  `Papers.arxiv_2204_02242.condFlowDensity_nonneg`,
  `Papers.arxiv_2204_02242.condFlowDensity_pos`,
  `Papers.arxiv_2204_02242.condFlowLogLikelihood_eq`: unconditional and conditional
  change-of-variables densities and log-likelihoods.
* `Papers.arxiv_2204_02242.condRealNVPForward`, `Papers.arxiv_2204_02242.condRealNVPInverse`,
  `Papers.arxiv_2204_02242.condRealNVPHomeomorph`, `Papers.arxiv_2204_02242.condRealNVPLogDet`,
  `Papers.arxiv_2204_02242.condRealNVPDet`,
  `Papers.arxiv_2204_02242.condRealNVPDet_eq_exp_logDet`,
  `Papers.arxiv_2204_02242.condRealNVPDet_pos`, `Papers.arxiv_2204_02242.log_condRealNVPDet`,
  `Papers.arxiv_2204_02242.condRealNVPInverse_condRealNVPForward`,
  `Papers.arxiv_2204_02242.condRealNVPForward_condRealNVPInverse`,
  `Papers.arxiv_2204_02242.condRealNVP_scale_eval_forward`,
  `Papers.arxiv_2204_02242.condRealNVP_shift_eval_forward`,
  `Papers.arxiv_2204_02242.hasFDerivAt_condRealNVPForward`,
  `Papers.arxiv_2204_02242.toMatrix'_condRealNVPForwardDeriv_isLowerTriangular`,
  `Papers.arxiv_2204_02242.det_condRealNVPForwardDeriv`,
  `Papers.arxiv_2204_02242.log_abs_det_condRealNVPForwardDeriv`,
  `Papers.arxiv_2204_02242.log_det_condRealNVPForwardDeriv`,
  `Papers.arxiv_2204_02242.det_condRealNVPInverseDeriv_eq_exp_neg`,
  `Papers.arxiv_2204_02242.map_stdGaussianPiMeasure_condRealNVP`: conditional RealNVP coupling
  layer API.
* `Papers.arxiv_2204_02242.halfSwapPerm`, `Papers.arxiv_2204_02242.halfSwapPerm_sq`,
  `Papers.arxiv_2204_02242.abs_det_permLayerCLM_halfSwapPerm`,
  `Papers.arxiv_2204_02242.alternatingTwoLayerRealNVPLayers`,
  `Papers.arxiv_2204_02242.alternatingTwoLayerRealNVP`,
  `Papers.arxiv_2204_02242.alternatingTwoLayerRealNVP_symm_left_right`,
  `Papers.arxiv_2204_02242.alternatingTwoLayerRealNVP_apply_lt`,
  `Papers.arxiv_2204_02242.alternatingTwoLayerRealNVP_apply_ge`,
  `Papers.arxiv_2204_02242.log_abs_det_invDeriv_alternatingTwoLayerRealNVP`,
  `Papers.arxiv_2204_02242.map_stdGaussianPiMeasure_alternatingTwoLayerRealNVP`: half-swap
  permutation and two-layer alternating conditional RealNVP flow.

## Source correspondence

* `ms.tex`:
  - Section 2, Eq.  (lines 163–179): `uncondFlowDensity`,
    `map_stdGaussianPiMeasure_uncondFlow_eq_withDensity`.
  - Section 2, Eq.  (lines 182–193):
    `condFlowDensity`, `condFlowLogLikelihood`,
    `map_stdGaussianPiMeasure_condFlow_eq_withDensity`, `integral_condFlowDensity_eq_one`,
    `condFlowDensity_nonneg`, `condFlowDensity_pos`, `condFlowLogLikelihood_eq`.
  - Section 2, Eq.  and lines 208–224: `condRealNVPForward`,
    `condRealNVPInverse`, `condRealNVPHomeomorph`, `condRealNVPLogDet`, `condRealNVPDet`,
    `condRealNVPDet_eq_exp_logDet`, `condRealNVPDet_pos`, `log_condRealNVPDet`,
    `condRealNVP_scale_eval_forward`, `condRealNVP_shift_eval_forward`,
    `hasFDerivAt_condRealNVPForward`, `toMatrix'_condRealNVPForwardDeriv_isLowerTriangular`,
    `det_condRealNVPForwardDeriv`, `log_abs_det_condRealNVPForwardDeriv`,
    `log_det_condRealNVPForwardDeriv`, `det_condRealNVPInverseDeriv_eq_exp_neg`,
    `map_stdGaussianPiMeasure_condRealNVP`.
  - Section 2, Fig.  (lines 195–207, 225): `halfSwapPerm`,
    `halfSwapPerm_sq`, `abs_det_permLayerCLM_halfSwapPerm`, `alternatingTwoLayerRealNVPLayers`,
    `alternatingTwoLayerRealNVP`, `alternatingTwoLayerRealNVP_symm_left_right`,
    `alternatingTwoLayerRealNVP_apply_lt`, `alternatingTwoLayerRealNVP_apply_ge`,
    `log_abs_det_invDeriv_alternatingTwoLayerRealNVP`,
    `map_stdGaussianPiMeasure_alternatingTwoLayerRealNVP`.

## Notation notes

* `ms.tex` line 223: the unnumbered log-determinant display writes
  $\log \det \mathbf{J}_{\mathrm{RealNVP}}(\mathbf{z}) =
  \sum_{k = D/2+1}^{D} \mathbf{s}(\mathbf{z}_{1:D/2}, \mathbf{y})$,
  omitting the coordinate subscript $k$ on the conditioner output $\mathbf{s}$ (and the conditional
  argument $\mathbf{y}$ on the left-hand side); `condRealNVPLogDet`,
  `log_abs_det_condRealNVPForwardDeriv`, and `log_det_condRealNVPForwardDeriv` sum the scalar
  coordinates `s z y k` over `d ≤ k.val`.
-/

public section

namespace Papers.arxiv_2204_02242

open PaperLib MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

/-! ### 1. Unconditional & Conditional Normalizing Flow Change-of-Variables Densities -/

section ChangeOfVariables

/-- Unconditional normalizing flow probability density function
$p_X(\mathbf{x}) = \phi(T^{-1}(\mathbf{x})) \lvert\det \mathbf{J}_{T^{-1}}(\mathbf{x})\rvert$
on `Fin D → ℝ` (`ms.tex` Eq. `Eq:ChangeOfVariablesInverse`). -/
noncomputable def uncondFlowDensity {D : ℕ}
    (inv : (Fin D → ℝ) → (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (x : Fin D → ℝ) : ℝ :=
  Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal D) inv invDeriv x

theorem uncondFlowDensity_def {D : ℕ}
    (inv : (Fin D → ℝ) → (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (x : Fin D → ℝ) :
    uncondFlowDensity inv invDeriv x =
      Analysis.stdGaussianPiPDFReal D (inv x) * |(invDeriv x).det| :=
  Analysis.pushforwardDensity_def (Analysis.stdGaussianPiPDFReal D) inv invDeriv x

/-- Exact Gaussian pushforward measure identity for an unconditional normalizing flow `T`
(`ms.tex` Eq. `Eq:ChangeOfVariablesInverse`). -/
theorem map_stdGaussianPiMeasure_uncondFlow_eq_withDensity {D : ℕ}
    (T : (Fin D → ℝ) ≃ₜ (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (hderiv : ∀ x, HasFDerivAt T.symm (invDeriv x) x) :
    (Analysis.stdGaussianPiMeasure D).map T =
      volume.withDensity (fun x ↦ ENNReal.ofReal (uncondFlowDensity T.symm invDeriv x)) :=
  Analysis.map_stdGaussianPiMeasure_eq_withDensity T invDeriv hderiv

/-- Conditional normalizing flow probability density function
$p_{X\mid Y}(\mathbf{x}\mid\mathbf{y}) = \phi(T^{-1}(\mathbf{x},\mathbf{y}))
\lvert\det \mathbf{J}_{T^{-1}}(\mathbf{x},\mathbf{y})\rvert$ on `Fin D → ℝ` given conditional input
`y : Y` (`ms.tex` Eq. `Eq:ChangeOfVariablesConditionalInverse`). -/
noncomputable def condFlowDensity {D : ℕ} {Y : Type*}
    (inv : (Fin D → ℝ) → Y → (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (x : Fin D → ℝ) (y : Y) : ℝ :=
  Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal D)
    (fun x' ↦ inv x' y) (fun x' ↦ invDeriv x' y) x

theorem condFlowDensity_def {D : ℕ} {Y : Type*}
    (inv : (Fin D → ℝ) → Y → (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (x : Fin D → ℝ) (y : Y) :
    condFlowDensity inv invDeriv x y =
      Analysis.stdGaussianPiPDFReal D (inv x y) * |(invDeriv x y).det| :=
  Analysis.pushforwardDensity_def (Analysis.stdGaussianPiPDFReal D)
    (fun x' ↦ inv x' y) (fun x' ↦ invDeriv x' y) x

/-- Conditional log-likelihood
$\log p_{X\mid Y}(\mathbf{x}\mid\mathbf{y}) = \log \phi(T^{-1}(\mathbf{x},\mathbf{y})) +
\log \lvert\det \mathbf{J}_{T^{-1}}(\mathbf{x},\mathbf{y})\rvert$ (`ms.tex` lines 178, 190–192). -/
noncomputable def condFlowLogLikelihood {D : ℕ} {Y : Type*}
    (inv : (Fin D → ℝ) → Y → (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (x : Fin D → ℝ) (y : Y) : ℝ :=
  Real.log (Analysis.stdGaussianPiPDFReal D (inv x y)) + Real.log |(invDeriv x y).det|

theorem condFlowLogLikelihood_def {D : ℕ} {Y : Type*}
    (inv : (Fin D → ℝ) → Y → (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (x : Fin D → ℝ) (y : Y) :
    condFlowLogLikelihood inv invDeriv x y =
      Real.log (Analysis.stdGaussianPiPDFReal D (inv x y)) + Real.log |(invDeriv x y).det| := by
  rfl

/-- Exact measure pushforward identity for a conditional normalizing flow (`ms.tex` Eq.
`Eq:ChangeOfVariablesConditionalInverse`). -/
theorem map_stdGaussianPiMeasure_condFlow_eq_withDensity {D : ℕ} {Y : Type*}
    (T : Y → ((Fin D → ℝ) ≃ₜ (Fin D → ℝ)))
    (invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (y : Y) (hderiv : ∀ x, HasFDerivAt (T y).symm (invDeriv x y) x) :
    (Analysis.stdGaussianPiMeasure D).map (T y) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (condFlowDensity (fun x' y' ↦ (T y').symm x') invDeriv x y)) :=
  Analysis.map_stdGaussianPiMeasure_conditional_eq_withDensity T
    (fun y' x' ↦ invDeriv x' y') y hderiv

/-- Total-probability normalization: for fixed `y : Y`, `condFlowDensity` integrates to `1`. -/
theorem integral_condFlowDensity_eq_one {D : ℕ} {Y : Type*}
    (T : Y → ((Fin D → ℝ) ≃ₜ (Fin D → ℝ)))
    (invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (y : Y) (hderiv : ∀ x, HasFDerivAt (T y).symm (invDeriv x y) x) :
    ∫ x : Fin D → ℝ, condFlowDensity (fun x' y' ↦ (T y').symm x') invDeriv x y = 1 :=
  Analysis.integral_pushforwardDensity_stdGaussianPi_eq_one (T y) (fun x ↦ invDeriv x y) hderiv

/-- The conditional flow density is everywhere nonnegative. -/
theorem condFlowDensity_nonneg {D : ℕ} {Y : Type*}
    (inv : (Fin D → ℝ) → Y → (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    (x : Fin D → ℝ) (y : Y) :
    0 ≤ condFlowDensity inv invDeriv x y :=
  Analysis.pushforwardDensity_nonneg (Analysis.stdGaussianPiPDFReal_nonneg D (inv x y))

/-- Whenever `(invDeriv x y).det ≠ 0`, `condFlowDensity` is strictly positive. -/
theorem condFlowDensity_pos {D : ℕ} {Y : Type*}
    {inv : (Fin D → ℝ) → Y → (Fin D → ℝ)}
    {invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)}
    {x : Fin D → ℝ} {y : Y} (hdet : (invDeriv x y).det ≠ 0) :
    0 < condFlowDensity inv invDeriv x y :=
  Analysis.pushforwardDensity_pos (Analysis.stdGaussianPiPDFReal_pos D (inv x y)) hdet

/-- Exact conditional log-likelihood expansion into the quadratic Gaussian log-density plus
log-absolute inverse Jacobian determinant when `(invDeriv x y).det ≠ 0`. -/
theorem condFlowLogLikelihood_eq {D : ℕ} {Y : Type*}
    (inv : (Fin D → ℝ) → Y → (Fin D → ℝ))
    (invDeriv : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ))
    {x : Fin D → ℝ} {y : Y} (hdet : (invDeriv x y).det ≠ 0) :
    Real.log (condFlowDensity inv invDeriv x y) = condFlowLogLikelihood inv invDeriv x y ∧
      condFlowLogLikelihood inv invDeriv x y =
        -(D : ℝ) / 2 * Real.log (2 * Real.pi) - (∑ i : Fin D, (inv x y i) ^ 2) / 2 +
          Real.log |(invDeriv x y).det| := by
  have hlog : Real.log (condFlowDensity inv invDeriv x y) =
      condFlowLogLikelihood inv invDeriv x y :=
    Analysis.log_pushforwardDensity (Analysis.stdGaussianPiPDFReal_pos D (inv x y)).ne' hdet
  have hll : condFlowLogLikelihood inv invDeriv x y =
      -(D : ℝ) / 2 * Real.log (2 * Real.pi) - (∑ i : Fin D, (inv x y i) ^ 2) / 2 +
        Real.log |(invDeriv x y).det| := by
    rw [← hlog]
    exact Analysis.log_pushforwardDensity_stdGaussianPi (fun x' ↦ inv x' y)
      (fun x' ↦ invDeriv x' y) hdet
  exact ⟨hlog, hll⟩

end ChangeOfVariables

/-! ### 2. Conditional RealNVP Affine Coupling Layers & Alternating Composition -/

section ConditionalRealNVP

/-- Forward conditional RealNVP affine coupling transformation (`ms.tex` Eq.
`Eq:RealNVPConditional`), leaving indices `i.val < d` unchanged and mapping `d ≤ i.val` to
`z i * exp (s z y i) + t z y i`. -/
noncomputable def condRealNVPForward {D : ℕ} {Y : Type*} (d : ℕ)
    (s t : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) : Fin D → ℝ :=
  Analysis.affineCouplingForward d (fun z' ↦ s z' y) (fun z' ↦ t z' y) z

theorem condRealNVPForward_def {D : ℕ} {Y : Type*} (d : ℕ)
    (s t : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) :
    condRealNVPForward d s t z y =
      Analysis.affineCouplingForward d (fun z' ↦ s z' y) (fun z' ↦ t z' y) z := by
  rfl

theorem condRealNVPForward_of_lt {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ} {z : Fin D → ℝ} {y : Y} {i : Fin D}
    (hi : i.val < d) :
    condRealNVPForward d s t z y i = z i :=
  Analysis.affineCouplingForward_of_lt hi

theorem condRealNVPForward_of_le {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ} {z : Fin D → ℝ} {y : Y} {i : Fin D}
    (hi : d ≤ i.val) :
    condRealNVPForward d s t z y i = z i * Real.exp (s z y i) + t z y i :=
  Analysis.affineCouplingForward_of_le hi

/-- Exact inverse conditional RealNVP affine coupling transformation. -/
noncomputable def condRealNVPInverse {D : ℕ} {Y : Type*} (d : ℕ)
    (s t : (Fin D → ℝ) → Y → Fin D → ℝ) (x : Fin D → ℝ) (y : Y) : Fin D → ℝ :=
  Analysis.affineCouplingInverse d (fun x' ↦ s x' y) (fun x' ↦ t x' y) x

theorem condRealNVPInverse_def {D : ℕ} {Y : Type*} (d : ℕ)
    (s t : (Fin D → ℝ) → Y → Fin D → ℝ) (x : Fin D → ℝ) (y : Y) :
    condRealNVPInverse d s t x y =
      Analysis.affineCouplingInverse d (fun x' ↦ s x' y) (fun x' ↦ t x' y) x := by
  rfl

theorem condRealNVPInverse_of_lt {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ} {x : Fin D → ℝ} {y : Y} {i : Fin D}
    (hi : i.val < d) :
    condRealNVPInverse d s t x y i = x i :=
  Analysis.affineCouplingInverse_of_lt hi

theorem condRealNVPInverse_of_le {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ} {x : Fin D → ℝ} {y : Y} {i : Fin D}
    (hi : d ≤ i.val) :
    condRealNVPInverse d s t x y i = Real.exp (-(s x y i)) * (x i - t x y i) :=
  Analysis.affineCouplingInverse_of_le hi

/-- Conditional RealNVP self-homeomorphism of `Fin D → ℝ` for fixed conditional input `y : Y`. -/
noncomputable def condRealNVPHomeomorph {D : ℕ} {Y : Type*} (d : ℕ)
    (s t : (Fin D → ℝ) → Y → Fin D → ℝ) (y : Y)
    (hs : Analysis.DependsOnlyOnPrefix d (fun z ↦ s z y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z ↦ t z y))
    (hcs : Continuous (fun z ↦ s z y)) (hct : Continuous (fun z ↦ t z y)) :
    (Fin D → ℝ) ≃ₜ (Fin D → ℝ) :=
  Analysis.affineCouplingHomeomorph d (fun z ↦ s z y) (fun z ↦ t z y) hs ht hcs hct

/-- Forward log-Jacobian determinant $\sum_{k:\, d \le k} s(z, y)_k$ (`ms.tex` line 223). -/
def condRealNVPLogDet {D : ℕ} {Y : Type*} (d : ℕ)
    (s : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) : ℝ :=
  Analysis.affineCouplingLogDet d (fun z' ↦ s z' y) z

/-- Forward Jacobian determinant of a conditional RealNVP coupling layer. -/
noncomputable def condRealNVPDet {D : ℕ} {Y : Type*} (d : ℕ)
    (s : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) : ℝ :=
  Analysis.affineCouplingDet d (fun z' ↦ s z' y) z

@[simp]
theorem condRealNVPHomeomorph_apply {D : ℕ} {Y : Type*} (d : ℕ)
    (s t : (Fin D → ℝ) → Y → Fin D → ℝ) (y : Y)
    (hs : Analysis.DependsOnlyOnPrefix d (fun z ↦ s z y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z ↦ t z y))
    (hcs : Continuous (fun z ↦ s z y)) (hct : Continuous (fun z ↦ t z y)) (z : Fin D → ℝ) :
    condRealNVPHomeomorph d s t y hs ht hcs hct z = condRealNVPForward d s t z y := by
  rfl

@[simp]
theorem condRealNVPHomeomorph_symm_apply {D : ℕ} {Y : Type*} (d : ℕ)
    (s t : (Fin D → ℝ) → Y → Fin D → ℝ) (y : Y)
    (hs : Analysis.DependsOnlyOnPrefix d (fun z ↦ s z y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z ↦ t z y))
    (hcs : Continuous (fun z ↦ s z y)) (hct : Continuous (fun z ↦ t z y)) (x : Fin D → ℝ) :
    (condRealNVPHomeomorph d s t y hs ht hcs hct).symm x = condRealNVPInverse d s t x y := by
  rfl

theorem condRealNVPLogDet_def {D : ℕ} {Y : Type*} (d : ℕ)
    (s : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) :
    condRealNVPLogDet d s z y = Analysis.affineCouplingLogDet d (fun z' ↦ s z' y) z := by
  rfl

theorem condRealNVPLogDet_eq_sum {D : ℕ} {Y : Type*} (d : ℕ)
    (s : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) :
    condRealNVPLogDet d s z y = ∑ k : Fin D, if d ≤ k.val then s z y k else 0 :=
  Analysis.affineCouplingLogDet_def d (fun z' ↦ s z' y) z

theorem condRealNVPDet_def {D : ℕ} {Y : Type*} (d : ℕ)
    (s : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) :
    condRealNVPDet d s z y =
      ∏ k : Fin D, if k.val < d then (1 : ℝ) else Real.exp (s z y k) :=
  Analysis.affineCouplingDet_def d (fun z' ↦ s z' y) z

/-- The conditional RealNVP Jacobian determinant equals `exp (condRealNVPLogDet d s z y)`. -/
theorem condRealNVPDet_eq_exp_logDet {D : ℕ} {Y : Type*} (d : ℕ)
    (s : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) :
    condRealNVPDet d s z y = Real.exp (condRealNVPLogDet d s z y) :=
  Analysis.affineCouplingDet_eq_exp_logDet d (fun z' ↦ s z' y) z

/-- The conditional RealNVP Jacobian determinant is strictly positive everywhere. -/
theorem condRealNVPDet_pos {D : ℕ} {Y : Type*} (d : ℕ)
    (s : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) :
    0 < condRealNVPDet d s z y :=
  Analysis.affineCouplingDet_pos d (fun z' ↦ s z' y) z

/-- Taking the natural logarithm of `condRealNVPDet` recovers `condRealNVPLogDet`. -/
@[simp]
theorem log_condRealNVPDet {D : ℕ} {Y : Type*} (d : ℕ)
    (s : (Fin D → ℝ) → Y → Fin D → ℝ) (z : Fin D → ℝ) (y : Y) :
    Real.log (condRealNVPDet d s z y) = condRealNVPLogDet d s z y :=
  Analysis.log_affineCouplingDet d (fun z' ↦ s z' y) z

/-- Exact left-invertibility of `condRealNVPForward` by `condRealNVPInverse`. -/
theorem condRealNVPInverse_condRealNVPForward {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ} {y : Y}
    (hs : Analysis.DependsOnlyOnPrefix d (fun z ↦ s z y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z ↦ t z y)) (z : Fin D → ℝ) :
    condRealNVPInverse d s t (condRealNVPForward d s t z y) y = z :=
  Analysis.affineCouplingInverse_affineCouplingForward hs ht z

/-- Exact right-invertibility of `condRealNVPForward` by `condRealNVPInverse`. -/
theorem condRealNVPForward_condRealNVPInverse {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ} {y : Y}
    (hs : Analysis.DependsOnlyOnPrefix d (fun z ↦ s z y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z ↦ t z y)) (x : Fin D → ℝ) :
    condRealNVPForward d s t (condRealNVPInverse d s t x y) y = x :=
  Analysis.affineCouplingForward_affineCouplingInverse hs ht x

/-- Identical scale conditioner evaluation on forward and inverse passes (`ms.tex` line 220). -/
theorem condRealNVP_scale_eval_forward {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ} {y : Y}
    (hs : Analysis.DependsOnlyOnPrefix d (fun z ↦ s z y)) (z : Fin D → ℝ) :
    s (condRealNVPForward d s t z y) y = s z y :=
  hs (condRealNVPForward d s t z y) z fun _ hi ↦ Analysis.affineCouplingForward_of_lt hi

/-- Identical shift conditioner evaluation on forward and inverse passes (`ms.tex` line 220). -/
theorem condRealNVP_shift_eval_forward {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ} {y : Y}
    (ht : Analysis.DependsOnlyOnPrefix d (fun z ↦ t z y)) (z : Fin D → ℝ) :
    t (condRealNVPForward d s t z y) y = t z y :=
  ht (condRealNVPForward d s t z y) z fun _ hi ↦ Analysis.affineCouplingForward_of_lt hi

/-- Exact Fréchet derivative of `z ↦ condRealNVPForward d s t z y` for fixed `y : Y`. -/
theorem hasFDerivAt_condRealNVPForward {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ}
    {s' t' : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)} {z : Fin D → ℝ} {y : Y}
    (hs' : HasFDerivAt (fun z' ↦ s z' y) (s' z y) z)
    (ht' : HasFDerivAt (fun z' ↦ t z' y) (t' z y) z) :
    HasFDerivAt (fun z' ↦ condRealNVPForward d s t z' y)
      (Analysis.affineCouplingForwardDeriv d (fun z' ↦ s z' y) (fun z' ↦ t z' y)
        (fun z' ↦ s' z' y) (fun z' ↦ t' z' y) z) z :=
  Analysis.hasFDerivAt_affineCouplingForward hs' ht'

/-- Lower-triangularity of the Jacobian matrix of `condRealNVPForward` (`ms.tex` line 221). -/
theorem toMatrix'_condRealNVPForwardDeriv_isLowerTriangular {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ}
    {s' t' : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)} {z : Fin D → ℝ} {y : Y}
    (hs : Analysis.DependsOnlyOnPrefix d (fun z' ↦ s z' y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z' ↦ t z' y))
    (hs' : HasFDerivAt (fun z' ↦ s z' y) (s' z y) z)
    (ht' : HasFDerivAt (fun z' ↦ t z' y) (t' z y) z) :
    (LinearMap.toMatrix'
      (Analysis.affineCouplingForwardDeriv d (fun z' ↦ s z' y) (fun z' ↦ t z' y)
        (fun z' ↦ s' z' y) (fun z' ↦ t' z' y) z :
        (Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ))).IsLowerTriangular :=
  Analysis.toMatrix'_affineCouplingForwardDeriv_isLowerTriangular hs ht hs' ht'

/-- Exact forward Jacobian determinant of a conditional RealNVP coupling layer (`ms.tex` line
221): the determinant of the Fréchet derivative equals `condRealNVPDet d s z y`. -/
theorem det_condRealNVPForwardDeriv {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ}
    {s' t' : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)} {z : Fin D → ℝ} {y : Y}
    (hs : Analysis.DependsOnlyOnPrefix d (fun z' ↦ s z' y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z' ↦ t z' y))
    (hs' : HasFDerivAt (fun z' ↦ s z' y) (s' z y) z)
    (ht' : HasFDerivAt (fun z' ↦ t z' y) (t' z y) z) :
    (Analysis.affineCouplingForwardDeriv d (fun z' ↦ s z' y) (fun z' ↦ t z' y)
      (fun z' ↦ s' z' y) (fun z' ↦ t' z' y) z).det = condRealNVPDet d s z y :=
  Analysis.det_affineCouplingForwardDeriv hs ht hs' ht'

/-- Exact forward log-absolute-Jacobian determinant identity:
$\log \lvert\det \mathbf{J}_{\mathrm{RealNVP}}(\mathbf{z}, \mathbf{y})\rvert =
\sum_{k:\, d \le k} s(\mathbf{z}, \mathbf{y})_k$. -/
theorem log_abs_det_condRealNVPForwardDeriv {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ}
    {s' t' : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)} {z : Fin D → ℝ} {y : Y}
    (hs : Analysis.DependsOnlyOnPrefix d (fun z' ↦ s z' y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z' ↦ t z' y))
    (hs' : HasFDerivAt (fun z' ↦ s z' y) (s' z y) z)
    (ht' : HasFDerivAt (fun z' ↦ t z' y) (t' z y) z) :
    Real.log |(Analysis.affineCouplingForwardDeriv d (fun z' ↦ s z' y) (fun z' ↦ t z' y)
      (fun z' ↦ s' z' y) (fun z' ↦ t' z' y) z).det| =
      ∑ k : Fin D, if d ≤ k.val then s z y k else 0 := by
  rw [Analysis.log_abs_det_affineCouplingForwardDeriv hs ht hs' ht',
    Analysis.affineCouplingLogDet_def]

/-- Exact forward log-Jacobian determinant identity without absolute value (`ms.tex` line 223):
$\log \det \mathbf{J}_{\mathrm{RealNVP}}(\mathbf{z}, \mathbf{y}) =
\sum_{k:\, d \le k} s(\mathbf{z}, \mathbf{y})_k$. -/
theorem log_det_condRealNVPForwardDeriv {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ}
    {s' t' : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)} {z : Fin D → ℝ} {y : Y}
    (hs : Analysis.DependsOnlyOnPrefix d (fun z' ↦ s z' y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z' ↦ t z' y))
    (hs' : HasFDerivAt (fun z' ↦ s z' y) (s' z y) z)
    (ht' : HasFDerivAt (fun z' ↦ t z' y) (t' z y) z) :
    Real.log (Analysis.affineCouplingForwardDeriv d (fun z' ↦ s z' y) (fun z' ↦ t z' y)
      (fun z' ↦ s' z' y) (fun z' ↦ t' z' y) z).det =
      ∑ k : Fin D, if d ≤ k.val then s z y k else 0 := by
  rw [det_condRealNVPForwardDeriv hs ht hs' ht', log_condRealNVPDet, condRealNVPLogDet_eq_sum]

/-- Exact inverse Jacobian determinant `exp (-condRealNVPLogDet d s x y)`. -/
theorem det_condRealNVPInverseDeriv_eq_exp_neg {D : ℕ} {Y : Type*} {d : ℕ}
    {s t : (Fin D → ℝ) → Y → Fin D → ℝ}
    {s' t' : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)} {x : Fin D → ℝ} {y : Y}
    (hs : Analysis.DependsOnlyOnPrefix d (fun z' ↦ s z' y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z' ↦ t z' y))
    (hs' : HasFDerivAt (fun z' ↦ s z' y) (s' x y) x)
    (ht' : HasFDerivAt (fun z' ↦ t z' y) (t' x y) x) :
    (Analysis.affineCouplingInverseDeriv d (fun z' ↦ s z' y) (fun z' ↦ t z' y)
      (fun z' ↦ s' z' y) (fun z' ↦ t' z' y) x).det =
      Real.exp (-condRealNVPLogDet d s x y) :=
  Analysis.det_affineCouplingInverseDeriv_eq_exp_neg hs ht hs' ht'

/-- Exact conditional Gaussian pushforward density for a single conditional RealNVP layer. -/
theorem map_stdGaussianPiMeasure_condRealNVP {D : ℕ} {Y : Type*} (d : ℕ)
    (s t : (Fin D → ℝ) → Y → Fin D → ℝ)
    (s' t' : (Fin D → ℝ) → Y → (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)) (y : Y)
    (hs : Analysis.DependsOnlyOnPrefix d (fun z ↦ s z y))
    (ht : Analysis.DependsOnlyOnPrefix d (fun z ↦ t z y))
    (hcs : Continuous (fun z ↦ s z y)) (hct : Continuous (fun z ↦ t z y))
    (hs' : ∀ z, HasFDerivAt (fun z' ↦ s z' y) (s' z y) z)
    (ht' : ∀ z, HasFDerivAt (fun z' ↦ t z' y) (t' z y) z) :
    (Analysis.stdGaussianPiMeasure D).map (condRealNVPHomeomorph d s t y hs ht hcs hct) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal
          (Analysis.stdGaussianPiPDFReal D (condRealNVPInverse d s t x y) *
            Real.exp (-condRealNVPLogDet d s x y))) :=
  Analysis.map_stdGaussianPiMeasure_affineCouplingHomeomorph d
    (fun z ↦ s z y) (fun z ↦ t z y) (fun z ↦ s' z y) (fun z ↦ t' z y) hs ht hcs hct hs' ht'

/-- Half-swap coordinate permutation on `Fin (2 * h)` exchanging `0 .. h - 1` with
`h .. 2 * h - 1` via `(i + h) % (2 * h)` (`ms.tex` Fig. `fig:CondRealNVP`). -/
def halfSwapPerm (h : ℕ) : Equiv.Perm (Fin (2 * h)) where
  toFun i := ⟨(i.val + h) % (2 * h), Nat.mod_lt _ (by have := i.isLt; omega)⟩
  invFun i := ⟨(i.val + h) % (2 * h), Nat.mod_lt _ (by have := i.isLt; omega)⟩
  left_inv i := by
    apply Fin.ext
    have hlt : i.val < 2 * h := i.isLt
    by_cases hi : i.val < h
    · simp only [Nat.mod_eq_of_lt (show i.val + h < 2 * h by omega),
        show i.val + h + h = 2 * h + i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    · simp only [show i.val + h = 2 * h + (i.val - h) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (show i.val - h < 2 * h by omega),
        show i.val - h + h = i.val by omega, Nat.mod_eq_of_lt hlt]
  right_inv i := by
    apply Fin.ext
    have hlt : i.val < 2 * h := i.isLt
    by_cases hi : i.val < h
    · simp only [Nat.mod_eq_of_lt (show i.val + h < 2 * h by omega),
        show i.val + h + h = 2 * h + i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    · simp only [show i.val + h = 2 * h + (i.val - h) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (show i.val - h < 2 * h by omega),
        show i.val - h + h = i.val by omega, Nat.mod_eq_of_lt hlt]

@[simp]
theorem halfSwapPerm_apply_val {h : ℕ} (i : Fin (2 * h)) :
    (halfSwapPerm h i).val = (i.val + h) % (2 * h) := by
  rfl

/-- `halfSwapPerm h` is an involution (`halfSwapPerm h * halfSwapPerm h = 1`). -/
@[simp]
theorem halfSwapPerm_sq (h : ℕ) : halfSwapPerm h * halfSwapPerm h = 1 := by
  ext i
  exact congrArg Fin.val ((halfSwapPerm h).left_inv i)

@[simp]
theorem halfSwapPerm_inv (h : ℕ) : (halfSwapPerm h)⁻¹ = halfSwapPerm h := by
  rfl

private theorem halfSwapPerm_val_of_lt {h : ℕ} {i : Fin (2 * h)} (hi : i.val < h) :
    (halfSwapPerm h i).val = i.val + h := by
  rw [halfSwapPerm_apply_val, Nat.mod_eq_of_lt (by omega)]

private theorem halfSwapPerm_val_of_ge {h : ℕ} {i : Fin (2 * h)} (hi : h ≤ i.val) :
    (halfSwapPerm h i).val = i.val - h := by
  have hlt := i.isLt
  rw [halfSwapPerm_apply_val, show i.val + h = 2 * h + (i.val - h) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

private theorem halfSwapPerm_self {h : ℕ} (i : Fin (2 * h)) :
    halfSwapPerm h (halfSwapPerm h i) = i :=
  (halfSwapPerm h).left_inv i

/-- `halfSwapPerm h` induces a volume-preserving linear layer with unit absolute determinant. -/
theorem abs_det_permLayerCLM_halfSwapPerm (h : ℕ) :
    |(Analysis.permLayerCLM (halfSwapPerm h)).det| = 1 :=
  Analysis.abs_det_permLayerCLM (halfSwapPerm h)

/-- Four-stage `Analysis.FlowLayer` list `[coupling¹, perm, coupling², perm]` implementing the
two-coupling-layer alternating conditional RealNVP architecture of `ms.tex` Fig. `fig:CondRealNVP`
with conditioner models `(s₁, t₁)` and `(s₂, t₂)` for fixed conditioning vector `y : Y`. -/
noncomputable def alternatingTwoLayerRealNVPLayers {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z) :
    List (Analysis.FlowLayer (2 * h)) :=
  [Analysis.FlowLayer.coupling h (fun z ↦ s₁ z y) (fun z ↦ t₁ z y)
      (fun z ↦ s₁' z y) (fun z ↦ t₁' z y) hs₁ ht₁ hs₁' ht₁',
   Analysis.FlowLayer.perm (halfSwapPerm h),
   Analysis.FlowLayer.coupling h (fun z ↦ s₂ z y) (fun z ↦ t₂ z y)
      (fun z ↦ s₂' z y) (fun z ↦ t₂' z y) hs₂ ht₂ hs₂' ht₂',
   Analysis.FlowLayer.perm (halfSwapPerm h)]

theorem alternatingTwoLayerRealNVPLayers_def {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z) :
    alternatingTwoLayerRealNVPLayers s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
        hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂' =
      [Analysis.FlowLayer.coupling h (fun z ↦ s₁ z y) (fun z ↦ t₁ z y)
          (fun z ↦ s₁' z y) (fun z ↦ t₁' z y) hs₁ ht₁ hs₁' ht₁',
       Analysis.FlowLayer.perm (halfSwapPerm h),
       Analysis.FlowLayer.coupling h (fun z ↦ s₂ z y) (fun z ↦ t₂ z y)
          (fun z ↦ s₂' z y) (fun z ↦ t₂' z y) hs₂ ht₂ hs₂' ht₂',
       Analysis.FlowLayer.perm (halfSwapPerm h)] := by
  rfl

/-- Composite self-homeomorphism of `Fin (2 * h) → ℝ` induced by `alternatingTwoLayerRealNVPLayers`
(`ms.tex` Fig. `fig:CondRealNVP`). -/
noncomputable def alternatingTwoLayerRealNVP {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z) :
    (Fin (2 * h) → ℝ) ≃ₜ (Fin (2 * h) → ℝ) :=
  Analysis.FlowLayer.composeHomeomorph
    (alternatingTwoLayerRealNVPLayers s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
      hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂')

theorem alternatingTwoLayerRealNVP_def {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z) :
    alternatingTwoLayerRealNVP s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
        hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂' =
      Analysis.FlowLayer.composeHomeomorph
        (alternatingTwoLayerRealNVPLayers s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
          hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂') := by
  rfl

/-- Exact left and right invertibility of `alternatingTwoLayerRealNVP`. -/
theorem alternatingTwoLayerRealNVP_symm_left_right {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z)
    (z x : Fin (2 * h) → ℝ) :
    let T := alternatingTwoLayerRealNVP s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
      hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂'
    T.symm (T z) = z ∧ T (T.symm x) = x :=
  ⟨Homeomorph.symm_apply_apply _ z, Homeomorph.apply_symm_apply _ x⟩

/-- Explicit coordinate formula for `alternatingTwoLayerRealNVP` on the first half `i.val < h`
(`ms.tex` Fig. `fig:CondRealNVP`): the second coupling layer transforms `z i` using the
half-swapped output of the first coupling layer. -/
theorem alternatingTwoLayerRealNVP_apply_lt {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z)
    (z : Fin (2 * h) → ℝ) {i : Fin (2 * h)} (hi : i.val < h) :
    alternatingTwoLayerRealNVP s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
        hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂' z i =
      z i * Real.exp (s₂ (Analysis.permLayerFun (halfSwapPerm h)
        (condRealNVPForward h s₁ t₁ z y)) y (halfSwapPerm h i)) +
        t₂ (Analysis.permLayerFun (halfSwapPerm h)
          (condRealNVPForward h s₁ t₁ z y)) y (halfSwapPerm h i) := by
  simp only [alternatingTwoLayerRealNVP, alternatingTwoLayerRealNVPLayers,
    Analysis.FlowLayer.composeHomeomorph_cons, Analysis.FlowLayer.composeHomeomorph_nil,
    Homeomorph.trans_apply, Homeomorph.refl_apply]
  change Analysis.permLayerFun (halfSwapPerm h)
    (condRealNVPForward h s₂ t₂
      (Analysis.permLayerFun (halfSwapPerm h) (condRealNVPForward h s₁ t₁ z y)) y) i = _
  rw [Analysis.permLayerFun_def]
  have hge : h ≤ (halfSwapPerm h i).val := by rw [halfSwapPerm_val_of_lt hi]; omega
  rw [condRealNVPForward_of_le hge, Analysis.permLayerFun_def, halfSwapPerm_self,
    condRealNVPForward_of_lt hi]

/-- Explicit coordinate formula for `alternatingTwoLayerRealNVP` on the second half `h ≤ i.val`
(`ms.tex` Fig. `fig:CondRealNVP`): the first coupling layer transforms `z i` using the prefix of
`z`, and the second coupling layer passes that half through unchanged. -/
theorem alternatingTwoLayerRealNVP_apply_ge {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z)
    (z : Fin (2 * h) → ℝ) {i : Fin (2 * h)} (hi : h ≤ i.val) :
    alternatingTwoLayerRealNVP s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
        hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂' z i =
      z i * Real.exp (s₁ z y i) + t₁ z y i := by
  simp only [alternatingTwoLayerRealNVP, alternatingTwoLayerRealNVPLayers,
    Analysis.FlowLayer.composeHomeomorph_cons, Analysis.FlowLayer.composeHomeomorph_nil,
    Homeomorph.trans_apply, Homeomorph.refl_apply]
  change Analysis.permLayerFun (halfSwapPerm h)
    (condRealNVPForward h s₂ t₂
      (Analysis.permLayerFun (halfSwapPerm h) (condRealNVPForward h s₁ t₁ z y)) y) i = _
  rw [Analysis.permLayerFun_def]
  have hlt : (halfSwapPerm h i).val < h := by
    have hilt := i.isLt
    rw [halfSwapPerm_val_of_ge hi]; omega
  rw [condRealNVPForward_of_lt hlt, Analysis.permLayerFun_def, halfSwapPerm_self,
    condRealNVPForward_of_le hi]

/-- Exact inverse log-Jacobian determinant of `alternatingTwoLayerRealNVP`: minus the sum of both
coupling layers' `condRealNVPLogDet` evaluated at the intermediate inverse-pass states. -/
theorem log_abs_det_invDeriv_alternatingTwoLayerRealNVP {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z)
    (x : Fin (2 * h) → ℝ) :
    let ls := alternatingTwoLayerRealNVPLayers s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
      hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂'
    let xSwap := Analysis.permLayerFun (halfSwapPerm h) x
    let zMid := Analysis.permLayerFun (halfSwapPerm h) (condRealNVPInverse h s₂ t₂ xSwap y)
    Real.log |(Analysis.FlowLayer.invDeriv ls x).det| =
      -(condRealNVPLogDet h s₁ zMid y + condRealNVPLogDet h s₂ xSwap y) := by
  intro ls xSwap zMid
  rw [Analysis.FlowLayer.log_abs_det_invDeriv]
  congr 1
  let L1 := Analysis.FlowLayer.coupling h (fun z ↦ s₁ z y) (fun z ↦ t₁ z y)
    (fun z ↦ s₁' z y) (fun z ↦ t₁' z y) hs₁ ht₁ hs₁' ht₁'
  let L2 := Analysis.FlowLayer.coupling h (fun z ↦ s₂ z y) (fun z ↦ t₂ z y)
    (fun z ↦ s₂' z y) (fun z ↦ t₂' z y) hs₂ ht₂ hs₂' ht₂'
  let P := Analysis.FlowLayer.perm (halfSwapPerm h)
  change L1.layerLogDet ((Analysis.FlowLayer.composeHomeomorph [P, L2, P]).symm x) +
    (P.layerLogDet _ + (L2.layerLogDet ((Analysis.FlowLayer.composeHomeomorph [P]).symm x) +
      (P.layerLogDet _ + 0))) =
    condRealNVPLogDet h s₁ zMid y + condRealNVPLogDet h s₂ xSwap y
  have hpLog : ∀ w, P.layerLogDet w = 0 := fun _ ↦ rfl
  have hc1Log : ∀ w, L1.layerLogDet w = condRealNVPLogDet h s₁ w y := fun _ ↦ rfl
  have hc2Log : ∀ w, L2.layerLogDet w = condRealNVPLogDet h s₂ w y := fun _ ↦ rfl
  rw [hpLog, hpLog, hc1Log, hc2Log, zero_add, add_zero]
  have hsymm1 : (Analysis.FlowLayer.composeHomeomorph [P]).symm x = xSwap := by
    simp only [Analysis.FlowLayer.composeHomeomorph_cons, Analysis.FlowLayer.composeHomeomorph_nil,
      Homeomorph.symm_trans_apply, Homeomorph.refl_symm, Homeomorph.refl_apply]
    rfl
  have hsymm2 : (Analysis.FlowLayer.composeHomeomorph [P, L2, P]).symm x = zMid := by
    simp only [Analysis.FlowLayer.composeHomeomorph_cons, Analysis.FlowLayer.composeHomeomorph_nil,
      Homeomorph.symm_trans_apply, Homeomorph.refl_symm, Homeomorph.refl_apply]
    rfl
  rw [hsymm1, hsymm2, add_zero]

/-- Exact conditional Gaussian pushforward density of `alternatingTwoLayerRealNVP`. -/
theorem map_stdGaussianPiMeasure_alternatingTwoLayerRealNVP {h : ℕ} {Y : Type*}
    (s₁ t₁ s₂ t₂ : (Fin (2 * h) → ℝ) → Y → Fin (2 * h) → ℝ)
    (s₁' t₁' s₂' t₂' :
      (Fin (2 * h) → ℝ) → Y → (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ)) (y : Y)
    (hs₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₁ z y))
    (ht₁ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₁ z y))
    (hs₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ s₂ z y))
    (ht₂ : Analysis.DependsOnlyOnPrefix h (fun z ↦ t₂ z y))
    (hs₁' : ∀ z, HasFDerivAt (fun z' ↦ s₁ z' y) (s₁' z y) z)
    (ht₁' : ∀ z, HasFDerivAt (fun z' ↦ t₁ z' y) (t₁' z y) z)
    (hs₂' : ∀ z, HasFDerivAt (fun z' ↦ s₂ z' y) (s₂' z y) z)
    (ht₂' : ∀ z, HasFDerivAt (fun z' ↦ t₂ z' y) (t₂' z y) z) :
    let ls := alternatingTwoLayerRealNVPLayers s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
      hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂'
    let T := alternatingTwoLayerRealNVP s₁ t₁ s₂ t₂ s₁' t₁' s₂' t₂' y
      hs₁ ht₁ hs₂ ht₂ hs₁' ht₁' hs₂' ht₂'
    (Analysis.stdGaussianPiMeasure (2 * h)).map T =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal
          (Analysis.stdGaussianPiPDFReal (2 * h) (T.symm x) *
            Real.exp (-Analysis.FlowLayer.totalLogDetAlongInv ls x))) :=
  Analysis.FlowLayer.map_stdGaussianPiMeasure_composeHomeomorph _

end ConditionalRealNVP

end Papers.arxiv_2204_02242
