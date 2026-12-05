module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2206_11675.GalerkinMatrices
public import Papers.arxiv_2206_11675.NonlinearReaction

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuous Logarithmic Transformation and Modal Galerkin Projection

This module formalizes the logarithmic transformation eliminating the unknown attenuation
coefficient $a(\mathbf{x})$ from the stationary radiative transport equation (RTE) and the
resulting coupled nonlinear system of Galerkin integro-differential equations from Section 3 of
`arXiv:2206.11675v1`.

## Main declarations

* `rteBoundaryData`: combined Dirichlet boundary function $g_1(\mathbf{x}, \alpha)$ equal to the
  incident ballistic radiance $u_0$ on $\partial_1 \Omega$ and the measured boundary radiance $g$ on
  $\partial \Omega \setminus \partial_1 \Omega$.
* `log_rte_iff`, `log_rte_iff_on_prism`, `aCoeff_eq_integral_of_log_rte`: exact equivalence between
  the stationary RTE `(2.7)` and the log-transformed equation `(3.2)` for positive radiance fields
  $u = \exp(w)$, together with the $\alpha$-averaged recovery formula for $a(\mathbf{x})$.
* `rteLogEliminatedLHS`, `log_rte_deriv_alpha`, `rteLogEliminatedLHS_eq_zero_of_log_rte`:
  elimination of $a(\mathbf{x})$ by $\alpha$-differentiation `(3.5)` and division by the vertical
  ray component $\nu_{n+1}(\mathbf{x}, \alpha) > 0$ `(3.8)`.
* `rteSpatialDerivY`, `rteSpatialDerivX`, `rteLogEliminatedLHS_modalExpansion`,
  `rteLogEliminatedLHS_modalExpansion_eq_sum`, `galerkin_projection_eq`: substitution of the
  truncated modal ansatz `rteModalExpansion` `(3.19)` into `(3.8)` yielding `(3.22)`, and exact
  $L^2(-d, d)$ Galerkin projection onto `klibanovBasis` yielding `(3.26)`.
* `rteBoundaryFourierCoeff_eq_of_modalExpansion`: exact boundary Fourier projection
  `(3.23)`–`(3.25)` when $w(\mathbf{x}, \alpha) = \ln g_1(\mathbf{x}, \alpha)$ on
  $\partial \Omega \times (-d, d)$.
* `rteGalerkinSystemLHS`, `rteNormalizedGalerkinSystemLHS`,
  `rteGalerkinSystemLHS_eq_zero_iff_normalized`: equivalence of the continuous Galerkin system
  `(3.26)` with its normalized form above the distance threshold `rteInvertibilityThreshold`.

## Source correspondence

* `arXiv:2206.11675v1`, Section 3.1 (`\label{sec:3.1}`), `(3.1)`–`(3.10)` and Section 3.4,
  `(3.48)`: `log_rte_iff`, `log_rte_iff_on_prism`, `rteBoundaryData`, `log_rte_deriv_alpha`,
  `rteLogEliminatedLHS`, `rteLogEliminatedLHS_eq_zero_of_log_rte`,
  `aCoeff_eq_integral_of_log_rte`.
* `arXiv:2206.11675v1`, Section 3.3 (`\label{sec:3.3}`), `(3.19)`–`(3.29)`:
  `rteSpatialDerivY`, `rteSpatialDerivX`, `rteLogEliminatedLHS_modalExpansion`,
  `galerkin_projection_eq`, `rteBoundaryFourierCoeff_eq_of_modalExpansion`,
  `rteGalerkinSystemLHS`, `rteNormalizedGalerkinSystemLHS`,
  `rteGalerkinSystemLHS_eq_zero_iff_normalized`.

## Formalization notes

* Minor typographical slips in `arXiv:2206.11675v1`, Section 3.1 and Section 3.3:
  line 703 cites `(3.3)` when differentiating `(3.2)` with respect to $\alpha$; `(3.19)` and
  `(3.25)` print dummy summation index $n$ alongside $w_s$ (`(3.25)` also prints $n = 0, \dots,
  N-1$ for $s = 0, \dots, N-1$); and `(3.22)` prints $\partial_y w_{sy}(\mathbf{x}) \Psi_n(\alpha)$
  in the second term where differentiation of `(3.19)` and consistency with `(3.8)` and `(3.26)`
  require $\partial_y w_s(\mathbf{x}) \Psi_s(\alpha)$.
* As documented in `GalerkinMatrices.lean`, the Galerkin projection of `(3.22)` onto
  `klibanovBasis d k` yields `rtePrincipalMatrix` $= M_N^T + A_{n+1}(\mathbf{x})$ rather than
  the transposed $M_N + A_{n+1}(\mathbf{x})$ printed in `(3.26)` and `(3.28)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11675

open Filter Finset MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Interval Matrix Topology

/-! ### Section 1: Logarithmic Transformation, Boundary Data, and Attenuation Recovery -/

/-- Combined boundary data $g_1(\mathbf{x}, \alpha)$ in `(3.4)`: equals $u_0(\mathbf{x}, \alpha)$
on $\partial_1 \Omega$ (`rteBottomBoundary n A a`) and $g(\mathbf{x}, \alpha)$ elsewhere. -/
def rteBoundaryData (n : ℕ) (A a : ℝ)
    (g u0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) : ℝ :=
  @ite ℝ (x ∈ rteBottomBoundary n A a) (Classical.propDecidable _) (u0 x α) (g x α)

theorem rteBoundaryData_def (n : ℕ) (A a : ℝ)
    (g u0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteBoundaryData n A a g u0 x α =
      @ite ℝ (x ∈ rteBottomBoundary n A a) (Classical.propDecidable _) (u0 x α) (g x α) := by rfl

@[simp, grind =]
theorem rteBoundaryData_of_mem_bottom {n : ℕ} {A a : ℝ}
    (g u0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteBottomBoundary n A a) (α : ℝ) :
    rteBoundaryData n A a g u0 x α = u0 x α := by
  rw [rteBoundaryData_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hx h

@[simp, grind =]
theorem rteBoundaryData_of_notMem_bottom {n : ℕ} {A a : ℝ}
    (g u0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ rteBottomBoundary n A a) (α : ℝ) :
    rteBoundaryData n A a g u0 x α = g x α := by
  rw [rteBoundaryData_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hx

/-- Boundary consistency `(3.3)` / `(3.10)`: if `u` agrees with `u0` on $\partial_1 \Omega$ and
with `g` on $\partial \Omega \setminus \partial_1 \Omega$, and $w = \ln u$ on $\partial \Omega$,
then `w x α = Real.log (rteBoundaryData n A a g u0 x α)` on $\partial \Omega$. -/
theorem eq_log_rteBoundaryData_of_boundary {n : ℕ} {A a b : ℝ}
    {g u0 u w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier (rtePrism n A a b)) {α : ℝ}
    (hbot : ∀ y ∈ rteBottomBoundary n A a, u y α = u0 y α)
    (hother : ∀ y ∈ frontier (rtePrism n A a b) \ rteBottomBoundary n A a, u y α = g y α)
    (hw : w x α = Real.log (u x α)) :
    w x α = Real.log (rteBoundaryData n A a g u0 x α) := by
  by_cases hmem : x ∈ rteBottomBoundary n A a
  · rw [hw, hbot x hmem, rteBoundaryData_of_mem_bottom _ _ hmem]
  · rw [hw, hother x ⟨hx, hmem⟩, rteBoundaryData_of_notMem_bottom _ _ hmem]

private lemma differentiableAt_exp_comp_iff {n : ℕ}
    {u w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hloc : ∀ᶠ z in 𝓝 x, u z α = Real.exp (w z α)) :
    DifferentiableAt ℝ (fun z ↦ u z α) x ↔ DifferentiableAt ℝ (fun z ↦ w z α) x := by
  constructor
  · intro hu
    have hlog : DifferentiableAt ℝ (fun z ↦ Real.log (u z α)) x :=
      hu.log (by rw [hloc.self_of_nhds]; exact (Real.exp_pos _).ne')
    have heq : (fun z ↦ w z α) =ᶠ[𝓝 x] fun z ↦ Real.log (u z α) := by
      filter_upwards [hloc] with z hz
      rw [hz, Real.log_exp]
    exact hlog.congr_of_eventuallyEq heq
  · intro hw
    exact (hw.exp).congr_of_eventuallyEq hloc

private lemma gradient_eq_exp_smul_gradient {n : ℕ}
    {u w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hloc : ∀ᶠ z in 𝓝 x, u z α = Real.exp (w z α)) :
    ∇ (fun z ↦ u z α) x = Real.exp (w x α) • ∇ (fun z ↦ w z α) x := by
  by_cases hw : DifferentiableAt ℝ (fun z ↦ w z α) x
  · have hgrad : HasGradientAt (fun z ↦ Real.exp (w z α))
        (Real.exp (w x α) • ∇ (fun z ↦ w z α) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa only [Function.comp_def, map_smul, ContinuousLinearMap.smulRight_apply] using
        (Real.hasDerivAt_exp (w x α)).comp_hasFDerivAt x
          (hasGradientAt_iff_hasFDerivAt.mp hw.hasGradientAt)
    exact (hgrad.congr_of_eventuallyEq hloc).gradient
  · have hu : ¬DifferentiableAt ℝ (fun z ↦ u z α) x :=
      fun h ↦ hw ((differentiableAt_exp_comp_iff hloc).mp h)
    rw [gradient_eq_zero_of_not_differentiableAt hw,
      gradient_eq_zero_of_not_differentiableAt hu, smul_zero]

/-- Exact logarithmic transformation equivalence `(3.1)`–`(3.2)` at $(\mathbf{x}, \alpha)$: if
$u(\cdot, \alpha) = \exp(w(\cdot, \alpha))$ near $\mathbf{x}$ and
$u(\mathbf{x}, \beta) = \exp(w(\mathbf{x}, \beta))$ for $\beta \in [-d, d]$, then $u$ satisfies the
homogeneous stationary RTE at $(\mathbf{x}, \alpha)$ if and only if $w$ satisfies `(3.2)` at
$(\mathbf{x}, \alpha)$. -/
theorem log_rte_iff {n : ℕ} {d : ℝ}
    {a μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {u w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hloc : ∀ᶠ z in 𝓝 x, u z α = Real.exp (w z α))
    (hβ : ∀ β ∈ Set.uIcc (-d) d, u x β = Real.exp (w x β)) :
    ⟪rteRayDir n x α, ∇ (fun z ↦ u z α) x⟫_ℝ + a x * u x α =
        μs x * ∫ β in (-d)..d, K x α β * u x β ↔
      ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ + a x =
        Real.exp (-w x α) * μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β) := by
  have hux : u x α = Real.exp (w x α) := hloc.self_of_nhds
  have hexp_pos : 0 < Real.exp (w x α) := Real.exp_pos (w x α)
  have hgrad : ⟪rteRayDir n x α, ∇ (fun z ↦ u z α) x⟫_ℝ =
      Real.exp (w x α) * ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ := by
    rw [gradient_eq_exp_smul_gradient hloc, real_inner_smul_right]
  have hint : (∫ β in (-d)..d, K x α β * u x β) =
      ∫ β in (-d)..d, K x α β * Real.exp (w x β) :=
    intervalIntegral.integral_congr fun β hmem ↦ by rw [hβ β hmem]
  rw [hgrad, hux, hint]
  have hfactor : Real.exp (w x α) * (Real.exp (-w x α) * μs x *
      ∫ β in (-d)..d, K x α β * Real.exp (w x β)) =
      μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β) := by
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  constructor
  · intro h
    apply mul_left_cancel₀ hexp_pos.ne'
    calc Real.exp (w x α) * (⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ + a x)
        = Real.exp (w x α) * ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ +
            a x * Real.exp (w x α) := by ring
      _ = μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β) := h
      _ = Real.exp (w x α) * (Real.exp (-w x α) * μs x *
            ∫ β in (-d)..d, K x α β * Real.exp (w x β)) := hfactor.symm
  · intro h
    calc Real.exp (w x α) * ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ + a x * Real.exp (w x α)
        = Real.exp (w x α) * (⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ + a x) := by ring
      _ = Real.exp (w x α) * (Real.exp (-w x α) * μs x *
            ∫ β in (-d)..d, K x α β * Real.exp (w x β)) := congrArg (Real.exp (w x α) * ·) h
      _ = μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β) := hfactor

/-- Prism equivalence `(2.7)` $\leftrightarrow$ `(3.2)` for positive radiance $u > 0$ on
$\Omega \times [-d, d]$ with $w = \ln u$ when $0 < \varepsilon \le a$ (so the regularized source
term `rteSourceMollifier n ε (x - rteSourcePoint n α)` vanishes on $\Omega$). -/
theorem log_rte_iff_on_prism {n : ℕ} {A a b d ε : ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hε : 0 < ε) (hεa : ε ≤ a)
    {aCoeff μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {u w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rtePrism n A a b)
    {α : ℝ} (hα : α ∈ Set.Ioo (-d) d)
    (hpos : ∀ z ∈ rtePrism n A a b, ∀ β ∈ Set.Icc (-d) d, 0 < u z β)
    (hw : ∀ z ∈ rtePrism n A a b, ∀ β ∈ Set.Icc (-d) d, w z β = Real.log (u z β)) :
    ⟪rteRayDir n x α, ∇ (fun z ↦ u z α) x⟫_ℝ + aCoeff x * u x α =
        (μs x * ∫ β in (-d)..d, K x α β * u x β) +
          rteSourceMollifier n ε (x - rteSourcePoint n α) ↔
      ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ + aCoeff x =
        Real.exp (-w x α) * μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β) := by
  have hsrc : rteSourceMollifier n ε (x - rteSourcePoint n α) = 0 :=
    rteSourceMollifier_sub_eq_zero_of_mem_rteClosedPrism hn hε hεa
      (rtePrism_subset_rteClosedPrism n A a b hx) α
  have hα_Icc : α ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self hα
  have hloc : ∀ᶠ z in 𝓝 x, u z α = Real.exp (w z α) := by
    filter_upwards [(isOpen_rtePrism n A a b).mem_nhds hx] with z hz
    rw [hw z hz α hα_Icc, Real.exp_log (hpos z hz α hα_Icc)]
  have hβ : ∀ β ∈ Set.uIcc (-d) d, u x β = Real.exp (w x β) := fun β hmem ↦ by
    rw [Set.uIcc_of_le (by linarith : -d ≤ d)] at hmem
    rw [hw x hx β hmem, Real.exp_log (hpos x hx β hmem)]
  rw [hsrc, add_zero]
  exact log_rte_iff hloc hβ

/-- Continuous attenuation recovery identity (continuous analog of `(3.48)` obtained by integrating
`(3.2)` over $\alpha \in (-d, d)$): if `w` satisfies `(3.2)` on `(-d, d)` at $\mathbf{x}$ and
the transport term is interval-integrable on `(-d)..d`, then $a(\mathbf{x})$ is explicitly
recovered as the $(-d, d)$-average difference. -/
theorem aCoeff_eq_integral_of_log_rte {n : ℕ} {d : ℝ} (hd : 0 < d)
    {a μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : ∀ α ∈ Set.Ioo (-d) d,
      ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ + a x =
        Real.exp (-w x α) * μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β))
    (hint1 : IntervalIntegrable
      (fun α ↦ ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ) volume (-d) d) :
    a x = -(2 * d)⁻¹ * (∫ α in (-d)..d, ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ) +
      (2 * d)⁻¹ * ∫ α in (-d)..d,
        Real.exp (-w x α) * μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β) := by
  have hlt : -d < d := by linarith
  have hae : ∀ᵐ α ∂volume, α ∈ Ι (-d) d →
      ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ + a x =
        Real.exp (-w x α) * μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton d)] with α hαd hα_mem
    rw [Set.uIoc_of_le hlt.le] at hα_mem
    exact hw α ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hαd⟩
  have hint_eq := intervalIntegral.integral_congr_ae hae
  rw [intervalIntegral.integral_add hint1 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, show d - -d = 2 * d by ring] at hint_eq
  have hd2 : (2 * d) ≠ 0 := by positivity
  calc a x = (2 * d)⁻¹ * (2 * d * a x) := by field_simp
    _ = (2 * d)⁻¹ * ((∫ α in (-d)..d,
          Real.exp (-w x α) * μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β)) -
          ∫ α in (-d)..d, ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ) := by
        rw [← hint_eq]; ring
    _ = -(2 * d)⁻¹ * (∫ α in (-d)..d, ⟪rteRayDir n x α, ∇ (fun z ↦ w z α) x⟫_ℝ) +
          (2 * d)⁻¹ * ∫ α in (-d)..d,
            Real.exp (-w x α) * μs x * ∫ β in (-d)..d, K x α β * Real.exp (w x β) := by ring

/-! ### Section 2: Eliminating `a(x)` by `α`-Differentiation `(3.5)` and `(3.8)` -/

private lemma hasDerivWithinAt_kernel_slice {n : ℕ} {d : ℝ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    {α β : ℝ} (hα : α ∈ Set.Icc (-d) d) (hβ : β ∈ Set.Icc (-d) d) :
    HasDerivWithinAt (fun τ ↦ K x τ β)
      (fderivWithin ℝ (fun q : ℝ × ℝ ↦ K x q.1 q.2)
        (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) (α, β) (1, 0)) (Set.Icc (-d) d) α := by
  have hdiff : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ ↦ K x q.1 q.2)
      (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) (α, β) :=
    hK.differentiableOn one_ne_zero (α, β) ⟨hα, hβ⟩
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hι : HasFDerivAt (fun τ : ℝ ↦ (τ, β)) L α := by
    have h1 : (fun τ : ℝ ↦ (τ, β)) = fun τ ↦ L τ + (0, β) := by ext <;> simp [L]
    rw [h1]; exact L.hasFDerivAt.add_const (0, β)
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ (τ, β)) (Set.Icc (-d) d)
      (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) := fun _ hτ ↦ ⟨hτ, hβ⟩
  simpa only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.inl_apply,
    L] using (hdiff.hasFDerivWithinAt.comp α hι.hasFDerivWithinAt hmaps).hasDerivWithinAt

private lemma continuousOn_kernel_derivWithin {n : ℕ} {d : ℝ} (hd : 0 < d)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ K x τ q.2) (Set.Icc (-d) d) q.1)
      (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) := by
  have hlt : -d < d := by linarith
  refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
    (hK.continuousOn_fderivWithin ((uniqueDiffOn_Icc hlt).prod (uniqueDiffOn_Icc hlt))
      le_rfl)).congr fun q hq ↦ ?_
  exact (hasDerivWithinAt_kernel_slice hK hq.1 hq.2).derivWithin
    (uniqueDiffOn_Icc hlt q.1 hq.1)

private lemma differentiableAt_exp_neg_mul_integral_kernel {n : ℕ} {d : ℝ} (hd : 0 < d)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-d) d))
    {α : ℝ} (hα : α ∈ Set.Ioo (-d) d) (hf_diff : DifferentiableAt ℝ f α) :
    DifferentiableAt ℝ (fun α' ↦ Real.exp (-f α') *
      ∫ β in (-d)..d, K x α' β * Real.exp (f β)) α := by
  let S : Set (ℝ × ℝ) := Set.Icc (-d) d ×ˢ Set.Icc (-d) d
  have hlt : -d < d := by linarith
  have hK_cont : ContinuousOn (fun q : ℝ × ℝ ↦ K x q.1 q.2) S := hK.continuousOn
  have hKα_cont := continuousOn_kernel_derivWithin hd hK
  let E : ℝ → ℝ := fun β ↦ Real.exp (f β)
  have hE_cont : ContinuousOn E (Set.Icc (-d) d) := Real.continuous_exp.comp_continuousOn hf_cont
  obtain ⟨BK, hBK⟩ := ((isCompact_Icc (a := -d) (b := d)).prod
    (isCompact_Icc (a := -d) (b := d))).exists_bound_of_continuousOn hKα_cont
  obtain ⟨BE, hBE⟩ := (isCompact_Icc (a := -d) (b := d)).exists_bound_of_continuousOn hE_cont
  have hα_Icc : α ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self hα
  have hInt_deriv : HasDerivAt (fun α' ↦ ∫ β in (-d)..d, K x α' β * E β)
      (∫ β in (-d)..d, derivWithin (fun τ ↦ K x τ β) (Set.Icc (-d) d) α * E β) α := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
      (μ := volume) (a := -d) (b := d) (F := fun α' β ↦ K x α' β * E β)
      (F' := fun α' β ↦ derivWithin (fun τ ↦ K x τ β) (Set.Icc (-d) d) α' * E β)
      (s := Set.Ioo (-d) d) (bound := fun _ ↦ max (BK * BE) 0) (Ioo_mem_nhds hα.1 hα.2)
      ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Ioo_mem_nhds hα.1 hα.2] with α' hα'
      exact (((hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun β hβ ↦ ⟨Set.Ioo_subset_Icc_self hα', hβ⟩).mul hE_cont).mono
        (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le hlt.le]))).aestronglyMeasurable
        measurableSet_uIoc
    · exact ContinuousOn.intervalIntegrable_of_Icc hlt.le <|
        (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun β hβ ↦ ⟨hα_Icc, hβ⟩).mul hE_cont
    · exact (((hKα_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun β hβ ↦ ⟨hα_Icc, hβ⟩).mul hE_cont).mono
        (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le hlt.le]))).aestronglyMeasurable
        measurableSet_uIoc
    · refine Eventually.of_forall fun β hβ α' hα' ↦ ?_
      have hβ_Icc : β ∈ Set.Icc (-d) d := by
        have := Set.uIoc_subset_uIcc hβ; rwa [Set.uIcc_of_le hlt.le] at this
      have hα'_Icc : α' ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self hα'
      rw [norm_mul]
      exact (mul_le_mul (hBK (α', β) ⟨hα'_Icc, hβ_Icc⟩) (hBE β hβ_Icc)
        (norm_nonneg _) ((norm_nonneg _).trans (hBK (α', β) ⟨hα'_Icc, hβ_Icc⟩))).trans
        (le_max_left _ _)
    · refine Eventually.of_forall fun β hβ α' hα' ↦ ?_
      have hβ_Icc : β ∈ Set.Icc (-d) d := by
        have := Set.uIoc_subset_uIcc hβ; rwa [Set.uIcc_of_le hlt.le] at this
      have hα'_Icc : α' ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self hα'
      have hw := hasDerivWithinAt_kernel_slice hK hα'_Icc hβ_Icc
      rw [← hw.derivWithin (uniqueDiffOn_Icc hlt α' hα'_Icc)] at hw
      exact (hw.hasDerivAt (Icc_mem_nhds hα'.1 hα'.2)).mul_const (E β)
  exact hf_diff.neg.exp.mul hInt_deriv.differentiableAt

private lemma fderiv_comp_inl_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F} {x : E} {α : ℝ}
    (hg : DifferentiableAt ℝ g (x, α)) :
    fderiv ℝ (fun z ↦ g (z, α)) x =
      (fderiv ℝ g (x, α)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  let inl : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  have hι : HasFDerivAt (fun z : E ↦ (z, α)) inl x := by
    have h1 : (fun z : E ↦ (z, α)) = fun z ↦ inl z + (0, α) := by ext <;> simp [inl]
    rw [h1]; exact inl.hasFDerivAt.add_const (0, α)
  exact (hg.hasFDerivAt.comp x hι).fderiv

/-- Symmetry of mixed $(\alpha, \mathbf{x})$ derivatives for $C^2$ scalar fields:
$\partial_\alpha \nabla_{\mathbf{x}} w(\mathbf{x}, \alpha) = \nabla_{\mathbf{x}}
\partial_\alpha w(\mathbf{x}, \alpha)$. -/
theorem hasDerivAt_gradient_eq_gradient_deriv_of_contDiffAt {n : ℕ}
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {α : ℝ}
    (hw : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ w p.1 p.2) (x, α)) :
    HasDerivAt (fun α' ↦ ∇ (fun z ↦ w z α') x)
      (∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x) α := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let F : E × ℝ → ℝ := fun p ↦ w p.1 p.2
  let inl : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  have hw_nhds : ∀ᶠ p in 𝓝 (x, α), ContDiffAt ℝ 2 F p :=
    hw.eventually (by simp)
  have hF_diff_nhds : ∀ᶠ p in 𝓝 (x, α), DifferentiableAt ℝ F p := by
    filter_upwards [hw_nhds] with p hp
    exact hp.differentiableAt (by simp)
  have hF_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ F) (x, α) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ F (x, α) := hw.isSymmSndFDerivAt (by simp)
  have hderiv_α : HasDerivAt (fun α' : ℝ ↦ (x, α')) ((0 : E), (1 : ℝ)) α := by
    have h0 : HasFDerivAt (fun _ : ℝ ↦ x) (0 : ℝ →L[ℝ] E) α := hasFDerivAt_const x α
    have h1 : HasFDerivAt (fun α' : ℝ ↦ α') (ContinuousLinearMap.id ℝ ℝ) α := hasFDerivAt_id α
    simpa using (h0.prodMk h1).hasDerivAt
  have hfderiv_α : HasDerivAt (fun α' : ℝ ↦ fderiv ℝ F (x, α'))
      (fderiv ℝ (fderiv ℝ F) (x, α) (0, 1)) α :=
    hF_fderiv_diff.hasFDerivAt.comp_hasDerivAt α hderiv_α
  let toDualSymm := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hcomp_deriv : HasDerivAt (fun α' ↦ (fderiv ℝ F (x, α')).comp inl)
      ((fderiv ℝ (fderiv ℝ F) (x, α) (0, 1)).comp inl) α := by
    simpa using hfderiv_α.clm_comp (hasDerivAt_const α inl)
  have hgrad_deriv : HasDerivAt
      (fun α' ↦ toDualSymm ((fderiv ℝ F (x, α')).comp inl))
      (toDualSymm ((fderiv ℝ (fderiv ℝ F) (x, α) (0, 1)).comp inl)) α :=
    toDualSymm.hasFDerivAt.comp_hasDerivAt α hcomp_deriv
  have hgrad_eq : (fun α' ↦ ∇ (fun z ↦ F (z, α')) x) =ᶠ[𝓝 α]
      fun α' ↦ toDualSymm ((fderiv ℝ F (x, α')).comp inl) := by
    have hα_nhds : ∀ᶠ α' in 𝓝 α, DifferentiableAt ℝ F (x, α') :=
      hderiv_α.continuousAt.eventually hF_diff_nhds
    filter_upwards [hα_nhds] with α' hα'
    have hι : HasFDerivAt (fun z : E ↦ (z, α')) inl x := by
      have h1 : (fun z : E ↦ (z, α')) = fun z ↦ inl z + (0, α') := by ext <;> simp [inl]
      rw [h1]; exact inl.hasFDerivAt.add_const (0, α')
    have hdiff_z : DifferentiableAt ℝ (fun z ↦ F (z, α')) x :=
      hα'.comp (f := fun z ↦ (z, α')) x hι.differentiableAt
    have hfd := fderiv_comp_inl_eq hα'
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [← hfd]
    have hdual : (InnerProductSpace.toDual ℝ E) (∇ (fun z ↦ F (z, α')) x) =
        fderiv ℝ (fun z ↦ F (z, α')) x :=
      (hasGradientAt_iff_hasFDerivAt.mp hdiff_z.hasGradientAt).fderiv.symm
    rw [hdual]
    simp [toDualSymm]
  have hfderiv_z : HasFDerivAt (fun z ↦ fderiv ℝ F (z, α))
      ((fderiv ℝ (fderiv ℝ F) (x, α)).comp inl) x := by
    have hz : HasFDerivAt (fun z : E ↦ (z, α)) inl x := by
      have h1 : (fun z : E ↦ (z, α)) = fun z ↦ inl z + (0, α) := by ext <;> simp [inl]
      rw [h1]; exact inl.hasFDerivAt.add_const (0, α)
    exact hF_fderiv_diff.hasFDerivAt.comp x hz
  have heval_z : HasFDerivAt (fun z ↦ fderiv ℝ F (z, α) (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).comp
        ((fderiv ℝ (fderiv ℝ F) (x, α)).comp inl)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).hasFDerivAt.comp x hfderiv_z
  have hderiv_eq_z : (fun z ↦ deriv (fun α' ↦ F (z, α')) α) =ᶠ[𝓝 x]
      fun z ↦ fderiv ℝ F (z, α) (0, 1) := by
    have hz_nhds : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ F (z, α) :=
      ((continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun z : E ↦ (z, α)) x)).eventually hF_diff_nhds
    filter_upwards [hz_nhds] with z hz
    have hdz : HasDerivAt (fun α' : ℝ ↦ (z, α')) ((0 : E), (1 : ℝ)) α := by
      have h0 : HasFDerivAt (fun _ : ℝ ↦ z) (0 : ℝ →L[ℝ] E) α := hasFDerivAt_const z α
      have h1 : HasFDerivAt (fun α' : ℝ ↦ α') (ContinuousLinearMap.id ℝ ℝ) α := hasFDerivAt_id α
      simpa using (h0.prodMk h1).hasDerivAt
    exact (hz.hasFDerivAt.comp_hasDerivAt α hdz).deriv
  have hgrad_rhs : ∇ (fun z ↦ deriv (fun α' ↦ F (z, α')) α) x =
      toDualSymm ((fderiv ℝ (fderiv ℝ F) (x, α) (0, 1)).comp inl) := by
    rw [Filter.EventuallyEq.gradient_eq hderiv_eq_z]
    apply (InnerProductSpace.toDual ℝ E).injective
    have hdual : (InnerProductSpace.toDual ℝ E) (∇ (fun z ↦ fderiv ℝ F (z, α) (0, 1)) x) =
        fderiv ℝ (fun z ↦ fderiv ℝ F (z, α) (0, 1)) x :=
      (hasGradientAt_iff_hasFDerivAt.mp heval_z.differentiableAt.hasGradientAt).fderiv.symm
    rw [hdual, heval_z.fderiv]
    ext v
    change (fderiv ℝ (fderiv ℝ F) (x, α) (v, 0)) (0, 1) =
      (InnerProductSpace.toDual ℝ E)
        ((InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ F) (x, α) (0, 1)).comp inl)) v
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hsymm.eq (v, 0) (0, 1)
  rw [hgrad_rhs]
  exact hgrad_deriv.congr_of_eventuallyEq hgrad_eq

/-- Equation `(3.5)` obtained by differentiating `(3.2)` with respect to $\alpha \in (-d, d)$,
eliminating the unknown attenuation coefficient $a(\mathbf{x})$. -/
theorem log_rte_deriv_alpha {n : ℕ} {d : ℝ} (hd : 0 < d)
    {a μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hn : 1 ≤ n) (hy : 0 < x (Fin.last n))
    {α : ℝ} (hα : α ∈ Set.Ioo (-d) d)
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    (hw_cont : ContinuousOn (w x) (Set.Icc (-d) d))
    (hw_c2 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ w p.1 p.2) (x, α))
    (hw_rte : ∀ᶠ α' in 𝓝 α,
      ⟪rteRayDir n x α', ∇ (fun z ↦ w z α') x⟫_ℝ + a x =
        Real.exp (-w x α') * μs x * ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) :
    ⟪rteRayDir n x α, ∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x⟫_ℝ +
        ⟪deriv (fun α' ↦ rteRayDir n x α') α, ∇ (fun z ↦ w z α) x⟫_ℝ =
      μs x * deriv (fun α' ↦ Real.exp (-w x α') *
        ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) α := by
  have hne : x ≠ rteSourcePoint n α := rteSourcePoint_ne_of_last_pos hn hy
  have hν_deriv : HasDerivAt (fun α' ↦ rteRayDir n x α')
      (deriv (fun α' ↦ rteRayDir n x α') α) α :=
    ((contDiffAt_rteRayDir hne).differentiableAt (by simp) |>.comp α
      ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
  have hgrad_deriv := hasDerivAt_gradient_eq_gradient_deriv_of_contDiffAt hw_c2
  have hLHS : HasDerivAt (fun α' ↦ ⟪rteRayDir n x α', ∇ (fun z ↦ w z α') x⟫_ℝ + a x)
      (⟪rteRayDir n x α, ∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x⟫_ℝ +
        ⟪deriv (fun α' ↦ rteRayDir n x α') α, ∇ (fun z ↦ w z α) x⟫_ℝ) α :=
    (hν_deriv.inner ℝ hgrad_deriv).add_const (a x)
  have hw_diff : DifferentiableAt ℝ (w x) α :=
    (hw_c2.differentiableAt (by simp)).comp α
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hsc_diff := differentiableAt_exp_neg_mul_integral_kernel hd hK hw_cont hα hw_diff
  have hRHS : HasDerivAt (fun α' ↦ Real.exp (-w x α') * μs x *
        ∫ β in (-d)..d, K x α' β * Real.exp (w x β))
      (μs x * deriv (fun α' ↦ Real.exp (-w x α') *
        ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) α) α := by
    have hfun : (fun α' ↦ Real.exp (-w x α') * μs x *
          ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) =
        fun α' ↦ μs x * (Real.exp (-w x α') *
          ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) := by
      ext α'; ring
    rw [hfun]
    exact hsc_diff.hasDerivAt.const_mul (μs x)
  exact hLHS.deriv.symm.trans ((Filter.EventuallyEq.deriv_eq hw_rte).trans hRHS.deriv)

/-- Left-hand side of the $a(\mathbf{x})$-eliminated integro-differential equation `(3.8)`. -/
def rteLogEliminatedLHS (n : ℕ) (d : ℝ)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) : ℝ :=
  deriv (fun α' ↦ (∇ (fun z ↦ w z α') x) (Fin.last n)) α +
    (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
      (∇ (fun z ↦ w z α) x) (Fin.last n) +
    ∑ k : Fin n,
      ((rteRayDir n x α k.castSucc / rteRayDir n x α (Fin.last n)) *
          deriv (fun α' ↦ (∇ (fun z ↦ w z α') x) k.castSucc) α +
        (deriv (fun β ↦ rteRayDir n x β k.castSucc) α / rteRayDir n x α (Fin.last n)) *
          (∇ (fun z ↦ w z α) x) k.castSucc) -
    (μs x / rteRayDir n x α (Fin.last n)) *
      deriv (fun α' ↦ Real.exp (-w x α') *
        ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) α

theorem rteLogEliminatedLHS_def (n : ℕ) (d : ℝ)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (α : ℝ) :
    rteLogEliminatedLHS n d μs K w x α =
      deriv (fun α' ↦ (∇ (fun z ↦ w z α') x) (Fin.last n)) α +
        (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
          (∇ (fun z ↦ w z α) x) (Fin.last n) +
        ∑ k : Fin n,
          ((rteRayDir n x α k.castSucc / rteRayDir n x α (Fin.last n)) *
              deriv (fun α' ↦ (∇ (fun z ↦ w z α') x) k.castSucc) α +
            (deriv (fun β ↦ rteRayDir n x β k.castSucc) α / rteRayDir n x α (Fin.last n)) *
              (∇ (fun z ↦ w z α) x) k.castSucc) -
        (μs x / rteRayDir n x α (Fin.last n)) *
          deriv (fun α' ↦ Real.exp (-w x α') *
            ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) α := by rfl

private lemma deriv_coord_eq_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {α : ℝ} (hf : HasDerivAt f f' α) (L : E →L[ℝ] ℝ) :
    deriv (fun α' ↦ L (f α')) α = L f' := (L.hasFDerivAt.comp_hasDerivAt α hf).deriv

/-- Exact equivalence `(3.5)` $\leftrightarrow$ `(3.8)` under $n \ge 1$, $y > 0$, and mixed
derivative commutativity $\partial_\alpha \nabla_{\mathbf{x}} w = \nabla_{\mathbf{x}}
\partial_\alpha w$. -/
theorem rteLogEliminatedLHS_eq_zero_iff {n : ℕ} (d : ℝ)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hn : 1 ≤ n) (hy : 0 < x (Fin.last n)) (α : ℝ)
    (hgrad : HasDerivAt (fun α' ↦ ∇ (fun z ↦ w z α') x)
      (∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x) α) :
    rteLogEliminatedLHS n d μs K w x α = 0 ↔
      ⟪rteRayDir n x α, ∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x⟫_ℝ +
          ⟪deriv (fun α' ↦ rteRayDir n x α') α, ∇ (fun z ↦ w z α) x⟫_ℝ =
        μs x * deriv (fun α' ↦ Real.exp (-w x α') *
          ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) α := by
  have hne : x ≠ rteSourcePoint n α := rteSourcePoint_ne_of_last_pos hn hy
  have hν_last_pos : 0 < rteRayDir n x α (Fin.last n) := rteRayDir_last_pos hn hy α
  have hν_deriv : HasDerivAt (fun α' ↦ rteRayDir n x α')
      (deriv (fun α' ↦ rteRayDir n x α') α) α :=
    ((contDiffAt_rteRayDir hne).differentiableAt (by simp) |>.comp α
      ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
  have hdg : ∀ j : Fin (n + 1), deriv (fun α' ↦ (∇ (fun z ↦ w z α') x) j) α =
      (∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x) j := fun j ↦
    deriv_coord_eq_apply hgrad (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hdν : ∀ j : Fin (n + 1), deriv (fun β ↦ rteRayDir n x β j) α =
      (deriv (fun β ↦ rteRayDir n x β) α) j := fun j ↦
    deriv_coord_eq_apply hν_deriv (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hinner1 : ⟪rteRayDir n x α, ∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x⟫_ℝ =
      (∑ k : Fin n, rteRayDir n x α k.castSucc *
        (∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x) k.castSucc) +
        rteRayDir n x α (Fin.last n) * (∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x) (Fin.last n) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [mul_comm]
  have hinner2 : ⟪deriv (fun α' ↦ rteRayDir n x α') α, ∇ (fun z ↦ w z α) x⟫_ℝ =
      (∑ k : Fin n, (deriv (fun α' ↦ rteRayDir n x α') α) k.castSucc *
        (∇ (fun z ↦ w z α) x) k.castSucc) +
        (deriv (fun α' ↦ rteRayDir n x α') α) (Fin.last n) *
          (∇ (fun z ↦ w z α) x) (Fin.last n) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [mul_comm]
  have hmul_lhs : rteRayDir n x α (Fin.last n) * rteLogEliminatedLHS n d μs K w x α =
      ⟪rteRayDir n x α, ∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x⟫_ℝ +
        ⟪deriv (fun α' ↦ rteRayDir n x α') α, ∇ (fun z ↦ w z α) x⟫_ℝ -
        μs x * deriv (fun α' ↦ Real.exp (-w x α') *
          ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) α := by
    rw [rteLogEliminatedLHS_def, hinner1, hinner2]
    simp_rw [hdg, hdν, mul_sub, mul_add, Finset.mul_sum, mul_add]
    have hsum_eq : ∑ k : Fin n,
        (rteRayDir n x α (Fin.last n) *
          ((rteRayDir n x α k.castSucc / rteRayDir n x α (Fin.last n)) *
            (∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x) k.castSucc) +
        rteRayDir n x α (Fin.last n) *
          (((deriv (fun β ↦ rteRayDir n x β) α) k.castSucc / rteRayDir n x α (Fin.last n)) *
            (∇ (fun z ↦ w z α) x) k.castSucc)) =
        (∑ k : Fin n, rteRayDir n x α k.castSucc *
          (∇ (fun z ↦ deriv (fun α' ↦ w z α') α) x) k.castSucc) +
        ∑ k : Fin n, (deriv (fun β ↦ rteRayDir n x β) α) k.castSucc *
          (∇ (fun z ↦ w z α) x) k.castSucc := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hν_last_pos.ne']
    rw [hsum_eq]; field_simp [hν_last_pos.ne']; ring
  rw [← mul_eq_zero_iff_left hν_last_pos.ne', hmul_lhs, sub_eq_zero]

/-- Deduction of the $a(\mathbf{x})$-eliminated equation `(3.8)` directly from `(3.2)`. -/
theorem rteLogEliminatedLHS_eq_zero_of_log_rte {n : ℕ} {d : ℝ} (hd : 0 < d)
    {a μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hn : 1 ≤ n) (hy : 0 < x (Fin.last n))
    {α : ℝ} (hα : α ∈ Set.Ioo (-d) d)
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    (hw_cont : ContinuousOn (w x) (Set.Icc (-d) d))
    (hw_c2 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ w p.1 p.2) (x, α))
    (hw_rte : ∀ᶠ α' in 𝓝 α,
      ⟪rteRayDir n x α', ∇ (fun z ↦ w z α') x⟫_ℝ + a x =
        Real.exp (-w x α') * μs x * ∫ β in (-d)..d, K x α' β * Real.exp (w x β)) :
    rteLogEliminatedLHS n d μs K w x α = 0 :=
  (rteLogEliminatedLHS_eq_zero_iff d μs K w hn hy α
      (hasDerivAt_gradient_eq_gradient_deriv_of_contDiffAt hw_c2)).mpr
    (log_rte_deriv_alpha hd hn hy hα hK hw_cont hw_c2 hw_rte)

/-! ### Section 3: Modal Expansion Ansatz `(3.19)`, `(3.22)`, and Galerkin Projection `(3.26)` -/

/-- Spatial $y$-partial derivative vector $W_y(\mathbf{x}) \in \mathbb{R}^N$. -/
def rteSpatialDerivY {n N : ℕ}
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin N) :=
  fderiv ℝ W x (EuclideanSpace.single (Fin.last n) 1)

theorem rteSpatialDerivY_def {n N : ℕ}
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteSpatialDerivY W x = fderiv ℝ W x (EuclideanSpace.single (Fin.last n) 1) := by rfl

/-- Spatial $x_i$-partial derivative vector $W_{x_i}(\mathbf{x}) \in \mathbb{R}^N$ for
$i \in \mathrm{Fin}\,n$. -/
def rteSpatialDerivX {n N : ℕ} (i : Fin n)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin N) :=
  fderiv ℝ W x (EuclideanSpace.single i.castSucc 1)

theorem rteSpatialDerivX_def {n N : ℕ} (i : Fin n)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteSpatialDerivX i W x = fderiv ℝ W x (EuclideanSpace.single i.castSucc 1) := by rfl

private lemma fderiv_coord_single_eq_gradient {n N : ℕ}
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x)
    (s : Fin N) (j : Fin (n + 1)) :
    (fderiv ℝ W x (EuclideanSpace.single j 1)) s = (∇ (fun z ↦ W z s) x) j := by
  have hcomp : fderiv ℝ (fun z ↦ W z s) x =
      (EuclideanSpace.proj (𝕜 := ℝ) s).toContinuousLinearMap.comp (fderiv ℝ W x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) s).hasFDerivAt.comp x hW.hasFDerivAt).fderiv
  have hgrad := inner_gradient_left (𝕜 := ℝ) (f := fun z ↦ W z s) (x := x)
    (y := EuclideanSpace.single j 1)
  have hcomp_apply : (fderiv ℝ (fun z ↦ W z s) x) (EuclideanSpace.single j 1) =
      (fderiv ℝ W x (EuclideanSpace.single j 1)) s := by
    rw [hcomp, ContinuousLinearMap.comp_apply]; rfl
  rw [← hcomp_apply, ← hgrad, EuclideanSpace.inner_single_right]
  simp

@[simp, grind =]
theorem rteSpatialDerivY_apply {n N : ℕ}
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x) (s : Fin N) :
    rteSpatialDerivY W x s = (∇ (fun z ↦ W z s) x) (Fin.last n) :=
  fderiv_coord_single_eq_gradient hW s (Fin.last n)

@[simp, grind =]
theorem rteSpatialDerivX_apply {n N : ℕ} (i : Fin n)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x) (s : Fin N) :
    rteSpatialDerivX i W x s = (∇ (fun z ↦ W z s) x) i.castSucc :=
  fderiv_coord_single_eq_gradient hW s i.castSucc

/-- Spatial gradient of the truncated modal expansion `(3.19)`:
$\nabla_{\mathbf{x}} \bigl(\sum_{s=0}^{N-1} w_s(\mathbf{x}) \Psi_s(\alpha)\bigr)
= \sum_{s=0}^{N-1} \Psi_s(\alpha) \nabla_{\mathbf{x}} w_s(\mathbf{x})$. -/
theorem gradient_rteModalExpansion {n N : ℕ} (d : ℝ)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x) (α : ℝ) :
    ∇ (fun z ↦ rteModalExpansion d (fun s ↦ W z s) α) x =
      ∑ s : Fin N, klibanovBasis d s α • ∇ (fun z ↦ W z s) x := by
  have hWs : ∀ s : Fin N, HasGradientAt (fun z ↦ W z s) (∇ (fun z ↦ W z s) x) x := fun s ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) s).differentiableAt.comp x hW).hasGradientAt
  have hsum : HasGradientAt (fun z ↦ ∑ s : Fin N, W z s * klibanovBasis d s α)
      (∑ s : Fin N, klibanovBasis d s α • ∇ (fun z ↦ W z s) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt (fun z ↦ ∑ s : Fin N, W z s * klibanovBasis d s α)
        (∑ s : Fin N, (klibanovBasis d s α •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (∇ (fun z ↦ W z s) x)))
        x := by
      refine HasFDerivAt.fun_sum fun s _ ↦ ?_
      have hterm := (hasGradientAt_iff_hasFDerivAt.mp (hWs s)).mul_const (klibanovBasis d s α)
      simpa only [mul_comm (klibanovBasis d s α)] using hterm
    simpa only [map_sum, map_smul] using hfd
  simpa only [rteModalExpansion_apply] using hsum.gradient

/-- Vertical spatial derivative of the modal expansion `(3.19)`:
$\partial_y w(\mathbf{x}, \alpha) = \mathrm{rteModalExpansion}\,d\,(W_y(\mathbf{x}))\,\alpha$. -/
theorem gradient_rteModalExpansion_last {n N : ℕ} (d : ℝ)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x) (α : ℝ) :
    (∇ (fun z ↦ rteModalExpansion d (fun s ↦ W z s) α) x) (Fin.last n) =
      rteModalExpansion d (rteSpatialDerivY W x) α := by
  rw [gradient_rteModalExpansion d hW α, rteModalExpansion_apply]
  simp [rteSpatialDerivY_apply hW, Finset.sum_apply, mul_comm]

/-- Horizontal spatial derivative of the modal expansion `(3.19)`:
$\partial_{x_i} w(\mathbf{x}, \alpha) =
\mathrm{rteModalExpansion}\,d\,(W_{x_i}(\mathbf{x}))\,\alpha$. -/
theorem gradient_rteModalExpansion_castSucc {n N : ℕ} (d : ℝ) (i : Fin n)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x) (α : ℝ) :
    (∇ (fun z ↦ rteModalExpansion d (fun s ↦ W z s) α) x) i.castSucc =
      rteModalExpansion d (rteSpatialDerivX i W x) α := by
  rw [gradient_rteModalExpansion d hW α, rteModalExpansion_apply]
  simp [rteSpatialDerivX_apply i hW, Finset.sum_apply, mul_comm]

/-- Mixed derivative commutativity for the modal expansion `(3.19)` requiring only spatial
differentiability of $W$ at $\mathbf{x}$. -/
theorem hasDerivAt_gradient_rteModalExpansion {n N : ℕ} (d : ℝ)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x) (α : ℝ) :
    HasDerivAt (fun α' ↦ ∇ (fun z ↦ rteModalExpansion d (fun s ↦ W z s) α') x)
      (∇ (fun z ↦ deriv (fun α' ↦ rteModalExpansion d (fun s ↦ W z s) α') α) x) α := by
  have hfun : (fun α' ↦ ∇ (fun z ↦ rteModalExpansion d (fun s ↦ W z s) α') x) =
      fun α' ↦ ∑ s : Fin N, klibanovBasis d s α' • ∇ (fun z ↦ W z s) x :=
    funext fun α' ↦ gradient_rteModalExpansion d hW α'
  have hWs : ∀ s : Fin N, HasGradientAt (fun z ↦ W z s) (∇ (fun z ↦ W z s) x) x := fun s ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) s).differentiableAt.comp x hW).hasGradientAt
  have hrhs : ∇ (fun z ↦ deriv (fun α' ↦ rteModalExpansion d (fun s ↦ W z s) α') α) x =
      ∑ s : Fin N, deriv (klibanovBasis d s) α • ∇ (fun z ↦ W z s) x := by
    have heq : (fun z ↦ deriv (fun α' ↦ rteModalExpansion d (fun s ↦ W z s) α') α) =
        fun z ↦ ∑ s : Fin N, W z s * deriv (klibanovBasis d s) α :=
      funext fun z ↦ deriv_rteModalExpansion d (fun s ↦ W z s) α
    rw [heq]
    have hsum : HasGradientAt (fun z ↦ ∑ s : Fin N, W z s * deriv (klibanovBasis d s) α)
        (∑ s : Fin N, deriv (klibanovBasis d s) α • ∇ (fun z ↦ W z s) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd : HasFDerivAt (fun z ↦ ∑ s : Fin N, W z s * deriv (klibanovBasis d s) α)
          (∑ s : Fin N, (deriv (klibanovBasis d s) α •
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (∇ (fun z ↦ W z s) x)))
          x := by
        refine HasFDerivAt.fun_sum fun s _ ↦ ?_
        have hterm := (hasGradientAt_iff_hasFDerivAt.mp (hWs s)).mul_const
          (deriv (klibanovBasis d s) α)
        simpa only [mul_comm (deriv (klibanovBasis d s) α)] using hterm
      simpa only [map_sum, map_smul] using hfd
    exact hsum.gradient
  rw [hfun, hrhs]
  exact HasDerivAt.fun_sum fun s _ ↦
    ((differentiable_klibanovBasis d s α).hasDerivAt).smul_const (∇ (fun z ↦ W z s) x)

/-- Substituting the modal expansion `(3.19)` into the $a(\mathbf{x})$-eliminated PDE `(3.8)`
yields `rteLinearTransport` minus the nonlinear scattering derivative term `(3.22)`. -/
theorem rteLogEliminatedLHS_modalExpansion {n N : ℕ} (d : ℝ)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x) (α : ℝ) :
    rteLogEliminatedLHS n d μs K (fun z α' ↦ rteModalExpansion d (fun s ↦ W z s) α') x α =
      rteLinearTransport n d x (rteSpatialDerivY W x) (fun i ↦ rteSpatialDerivX i W x) α -
        (μs x / rteRayDir n x α (Fin.last n)) *
          deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, W x s * klibanovBasis d s α')) *
            ∫ β in (-d)..d, K x α' β *
              Real.exp (∑ s : Fin N, W x s * klibanovBasis d s β)) α := by
  have hy_fun : (fun α' ↦ (∇ (fun z ↦ rteModalExpansion d (fun s ↦ W z s) α') x) (Fin.last n)) =
      rteModalExpansion d (rteSpatialDerivY W x) :=
    funext fun α' ↦ gradient_rteModalExpansion_last d hW α'
  have hx_fun : ∀ i : Fin n,
      (fun α' ↦ (∇ (fun z ↦ rteModalExpansion d (fun s ↦ W z s) α') x) i.castSucc) =
        rteModalExpansion d (rteSpatialDerivX i W x) := fun i ↦
    funext fun α' ↦ gradient_rteModalExpansion_castSucc d i hW α'
  rw [rteLogEliminatedLHS_def, rteLinearTransport_def, hy_fun]
  simp_rw [hx_fun, gradient_rteModalExpansion_last d hW α,
    gradient_rteModalExpansion_castSucc d _ hW α, rteModalExpansion_apply]

/-- Explicit modal sum formula `(3.22)` for `rteLogEliminatedLHS` evaluated on
`rteModalExpansion`. -/
theorem rteLogEliminatedLHS_modalExpansion_eq_sum {n N : ℕ} (d : ℝ)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hW : DifferentiableAt ℝ W x) (α : ℝ) :
    rteLogEliminatedLHS n d μs K (fun z α' ↦ rteModalExpansion d (fun s ↦ W z s) α') x α =
      (∑ s : Fin N, rteSpatialDerivY W x s * deriv (klibanovBasis d s) α) +
        (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
          (∑ s : Fin N, rteSpatialDerivY W x s * klibanovBasis d s α) +
        ∑ i : Fin n,
          ((rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) *
              (∑ s : Fin N, rteSpatialDerivX i W x s * deriv (klibanovBasis d s) α) +
            (deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)) *
              (∑ s : Fin N, rteSpatialDerivX i W x s * klibanovBasis d s α)) -
        (μs x / rteRayDir n x α (Fin.last n)) *
          deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, W x s * klibanovBasis d s α')) *
            ∫ β in (-d)..d, K x α' β *
              Real.exp (∑ s : Fin N, W x s * klibanovBasis d s β)) α := by
  rw [rteLogEliminatedLHS_modalExpansion d μs K hW α, rteLinearTransport_eq_sum]

/-- Continuous Galerkin system left-hand side `(3.26)`:
$D_N(\mathbf{x}) W_y(\mathbf{x}) + \sum_{i=1}^n A_i(\mathbf{x}) W_{x_i}(\mathbf{x})
+ F(W(\mathbf{x}), \mathbf{x})$. -/
def rteGalerkinSystemLHS (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (rtePrincipalMatrix n d N x) (rteSpatialDerivY W x) +
    ∑ i : Fin n, Matrix.toEuclideanLin (rteGalerkinMatrixX n d N i x) (rteSpatialDerivX i W x) +
    rteNonlinearReaction n d μs K (W x) x

theorem rteGalerkinSystemLHS_def (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteGalerkinSystemLHS n d μs K W x =
      Matrix.toEuclideanLin (rtePrincipalMatrix n d N x) (rteSpatialDerivY W x) +
        ∑ i : Fin n, Matrix.toEuclideanLin (rteGalerkinMatrixX n d N i x)
          (rteSpatialDerivX i W x) +
        rteNonlinearReaction n d μs K (W x) x := by rfl

@[simp, grind =]
theorem rteGalerkinSystemLHS_apply (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin N) :
    rteGalerkinSystemLHS n d μs K W x k =
      ((rtePrincipalMatrix n d N x).mulVec (rteSpatialDerivY W x) +
        ∑ i : Fin n, (rteGalerkinMatrixX n d N i x).mulVec (rteSpatialDerivX i W x)) k +
        rteNonlinearReaction n d μs K (W x) x k := by
  simp [rteGalerkinSystemLHS_def, Matrix.toLpLin_apply]

private lemma continuous_rteRayDir_coord_at {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b) (j : Fin (n + 1)) :
    Continuous (fun α : ℝ ↦ rteRayDir n x α j) := by
  have hy : 0 < x (Fin.last n) := ha.trans_le (mem_rteClosedPrism.mp hx).2.1
  exact continuous_iff_continuousAt.mpr fun α ↦ (PiLp.continuous_apply 2 _ j).continuousAt.comp
    ((contDiffAt_rteRayDir (rteSourcePoint_ne_of_last_pos hn hy)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id))

private lemma continuous_deriv_rteRayDir_div_last_at' {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (c : Fin (n + 1)) :
    Continuous (fun α : ℝ ↦
      deriv (fun β ↦ rteRayDir n x β c) α / rteRayDir n x α (Fin.last n)) := by
  have hy : 0 < x (Fin.last n) := ha.trans_le (mem_rteClosedPrism.mp hx).2.1
  have hfun : (fun α : ℝ ↦
      deriv (fun β ↦ rteRayDir n x β c) α / rteRayDir n x α (Fin.last n)) =
      fun α ↦ (-(if c = 0 then (1 : ℝ) else 0) +
        rteRayDir n x α 0 * rteRayDir n x α c) / x (Fin.last n) := by
    ext α
    have hne := rteSourcePoint_ne_of_last_pos hn hy (α := α)
    have : ‖x - rteSourcePoint n α‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    rw [deriv_rteRayDir_coord hne c, rteRayDir_last_eq hn x α]; field_simp
  rw [hfun]
  exact (continuous_const.add
    ((continuous_rteRayDir_coord_at hn ha hx 0).mul
      (continuous_rteRayDir_coord_at hn ha hx c))).div_const (x (Fin.last n))

private lemma continuous_rteLinearTransport {n : ℕ} {A a b : ℝ} (d : ℝ) {N : ℕ} (hn : 1 ≤ n)
    (ha : 0 < a) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (wy : Fin N → ℝ) (wx : Fin n → Fin N → ℝ) :
    Continuous (rteLinearTransport n d x wy wx) := by
  have hy : 0 < x (Fin.last n) := ha.trans_le (mem_rteClosedPrism.mp hx).2.1
  have hfun : rteLinearTransport n d x wy wx =
      fun α ↦ (∑ s : Fin N, wy s * deriv (klibanovBasis d s) α) +
        (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
          (∑ s : Fin N, wy s * klibanovBasis d s α) +
        ∑ i : Fin n,
          ((rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) *
              (∑ s : Fin N, wx i s * deriv (klibanovBasis d s) α) +
            (deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)) *
              (∑ s : Fin N, wx i s * klibanovBasis d s α)) :=
    funext fun α ↦ rteLinearTransport_eq_sum n d x wy wx α
  rw [hfun]
  have h1 : Continuous (fun α ↦ ∑ s : Fin N, wy s * deriv (klibanovBasis d s) α) :=
    continuous_finsetSum _ fun s _ ↦
      continuous_const.mul (continuous_deriv_klibanovBasis d s)
  have h2 : Continuous (fun α ↦ ∑ s : Fin N, wy s * klibanovBasis d s α) :=
    continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_klibanovBasis d s)
  have h3 := continuous_deriv_rteRayDir_div_last_at' hn ha hx (Fin.last n)
  refine (h1.add (h3.mul h2)).add (continuous_finsetSum _ fun i _ ↦ ?_)
  have hi1 : Continuous (fun α ↦ rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) :=
    (continuous_rteRayDir_coord_at hn ha hx i.castSucc).div
      (continuous_rteRayDir_coord_at hn ha hx (Fin.last n))
      fun α ↦ (rteRayDir_last_pos hn hy α).ne'
  have hi2 := continuous_deriv_rteRayDir_div_last_at' hn ha hx i.castSucc
  have hi3 : Continuous (fun α ↦ ∑ s : Fin N, wx i s * deriv (klibanovBasis d s) α) :=
    continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_deriv_klibanovBasis d s)
  have hi4 : Continuous (fun α ↦ ∑ s : Fin N, wx i s * klibanovBasis d s α) :=
    continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_klibanovBasis d s)
  exact (hi1.mul hi3).add (hi2.mul hi4)

private lemma continuousOn_intervalIntegral' {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun α ↦ ∫ β in a..b, f α β) (Set.Icc a b) := by
  intro α₀ hα₀
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_mul_lt hε |b - a|
  obtain ⟨U, hU_mem, hU⟩ := (isCompact_Icc (a := a) (b := b)).mem_uniformity_of_prod
    hf hα₀ (Metric.dist_mem_uniformity hδ_pos)
  have hint : ∀ α ∈ Set.Icc a b, IntervalIntegrable (f α) volume a b := fun α hα ↦
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hf.comp (continuousOn_const.prodMk continuousOn_id) fun β hβ ↦ ⟨hα, hβ⟩)
  filter_upwards [hU_mem, self_mem_nhdsWithin] with α hα_U hα_s
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint α hα_s) (hint α₀ hα₀)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun β hβ ↦ ?_).trans_lt
    (by linarith [mul_comm δ |b - a|])
  have hβ_Icc : β ∈ Set.Icc a b := by
    have := Set.uIoc_subset_uIcc hβ; rwa [Set.uIcc_of_le hab] at this
  exact dist_eq_norm (f α β) (f α₀ β) ▸ (hU α hα_U β hβ_Icc).le

private lemma intervalIntegrable_scattering_deriv {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (ha : 0 < a) (hd : 0 < d) (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    (v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    IntervalIntegrable (fun α ↦ (μs x / rteRayDir n x α (Fin.last n)) *
      deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α')) *
        ∫ β in (-d)..d, K x α' β * Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) α *
      klibanovBasis d k α) volume (-d) d := by
  have hlt : -d < d := by linarith
  have hy : 0 < x (Fin.last n) := ha.trans_le (mem_rteClosedPrism.mp hx).2.1
  have hray := continuous_rteRayDir_coord_at hn ha hx (Fin.last n)
  have hKα_cont := continuousOn_kernel_derivWithin hd hK
  let H : ℝ → ℝ → ℝ := fun α β ↦
    (derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
      (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
      Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)
  have hH_cont : ContinuousOn (Function.uncurry H) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) := by
    have hc1 : Continuous (fun q : ℝ × ℝ ↦ ∑ s : Fin N, v s * deriv (klibanovBasis d s) q.1) :=
      continuous_finsetSum _ fun s _ ↦
        continuous_const.mul ((continuous_deriv_klibanovBasis d s).comp continuous_fst)
    have hc2 : Continuous (fun q : ℝ × ℝ ↦ Real.exp (∑ s : Fin N, v s * klibanovBasis d s q.2)) :=
      Real.continuous_exp.comp <| continuous_finsetSum _ fun s _ ↦
        continuous_const.mul ((continuous_klibanovBasis d s).comp continuous_snd)
    exact (hKα_cont.sub (hc1.continuousOn.mul hK.continuousOn)).mul hc2.continuousOn
  let g : ℝ → ℝ := fun α ↦ (μs x / rteRayDir n x α (Fin.last n)) *
    (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) * ∫ β in (-d)..d, H α β) *
    klibanovBasis d k α
  have hg_cont : ContinuousOn g (Set.Icc (-d) d) := by
    have hinner := continuousOn_intervalIntegral' hlt.le hH_cont
    have hdiv : ContinuousOn (fun α ↦ μs x / rteRayDir n x α (Fin.last n)) (Set.Icc (-d) d) :=
      continuousOn_const.div hray.continuousOn fun α _ ↦ (rteRayDir_last_pos hn hy α).ne'
    have hexp : Continuous (fun α ↦ Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α))) :=
      Real.continuous_exp.comp <| continuous_neg.comp <| continuous_finsetSum _ fun s _ ↦
        continuous_const.mul (continuous_klibanovBasis d s)
    exact (hdiv.mul (hexp.continuousOn.mul hinner)).mul (continuous_klibanovBasis d k).continuousOn
  refine (ContinuousOn.intervalIntegrable_of_Icc hlt.le hg_cont).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton d)] with α hαd hα_mem
  rw [Set.uIoc_of_le hlt.le] at hα_mem
  simp only [g, H, deriv_exp_neg_mul_integral_kernel_eq hd hK v
    ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hαd⟩]

/-- Exact Galerkin projection equivalence `(3.22)` $\to$ `(3.26)`: for $n \ge 1$, $a > 0$,
$d > 0$, $\mathbf{x} \in \overline{\Omega}$, $C^1$ phase kernel $K(\mathbf{x}, \cdot, \cdot)$ on
$[-d, d]^2$, and spatially differentiable $W$, testing the modal residual `(3.22)` against
`klibanovBasis d k` over $(-d, d)$ produces the $k$-th coordinate of
`rteGalerkinSystemLHS n d μs K W x`. -/
theorem galerkin_projection_eq {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (ha : 0 < a) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    (hW : DifferentiableAt ℝ W x) (k : Fin N) :
    ∫ α in (-d)..d,
        rteLogEliminatedLHS n d μs K
          (fun z α' ↦ rteModalExpansion d (fun s ↦ W z s) α') x α *
          klibanovBasis d k α =
      rteGalerkinSystemLHS n d μs K W x k := by
  let wy : Fin N → ℝ := rteSpatialDerivY W x
  let wx : Fin n → Fin N → ℝ := fun i ↦ rteSpatialDerivX i W x
  have hfun : (fun α ↦
      rteLogEliminatedLHS n d μs K
        (fun z α' ↦ rteModalExpansion d (fun s ↦ W z s) α') x α *
        klibanovBasis d k α) =
      fun α ↦
        rteLinearTransport n d x wy wx α * klibanovBasis d k α -
          (μs x / rteRayDir n x α (Fin.last n)) *
            deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, W x s * klibanovBasis d s α')) *
              ∫ β in (-d)..d, K x α' β *
                Real.exp (∑ s : Fin N, W x s * klibanovBasis d s β)) α *
            klibanovBasis d k α := by
    ext α; rw [rteLogEliminatedLHS_modalExpansion d μs K hW α, sub_mul]
  have hint_lin : IntervalIntegrable
      (fun α ↦ rteLinearTransport n d x wy wx α * klibanovBasis d k α) volume (-d) d :=
    ((continuous_rteLinearTransport d hn ha hx wy wx).mul
      (continuous_klibanovBasis d k)).intervalIntegrable (-d) d
  have hint_sc := intervalIntegrable_scattering_deriv hn ha hd μs hx hK (W x) k
  rw [hfun, intervalIntegral.integral_sub hint_lin hint_sc,
    intervalIntegral_rteLinearTransport_mul_klibanovBasis d hn ha hx wy wx k,
    rteGalerkinSystemLHS_apply, rteNonlinearReaction_apply_eq_galerkin hd μs hK (W x) k,
    ← rtePrincipalMatrix_def]
  change (((rtePrincipalMatrix n d N x).mulVec wy +
      ∑ i : Fin n, (rteGalerkinMatrixX n d N i x).mulVec (wx i)) k) - _ = _
  ring

/-- If the modal residual `(3.22)` vanishes for all $\alpha \in (-d, d)$ at $\mathbf{x} \in
\overline{\Omega}$, then the continuous Galerkin system `(3.26)` vanishes at $\mathbf{x}$. -/
theorem rteGalerkinSystemLHS_eq_zero_of_rteLogEliminatedLHS {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (ha : 0 < a) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    (hW : DifferentiableAt ℝ W x)
    (hres : ∀ α ∈ Set.Ioo (-d) d,
      rteLogEliminatedLHS n d μs K
        (fun z α' ↦ rteModalExpansion d (fun s ↦ W z s) α') x α = 0) :
    rteGalerkinSystemLHS n d μs K W x = 0 := by
  ext k
  rw [← galerkin_projection_eq hn ha hd μs hx hK hW k]
  have hlt : -d < d := by linarith
  have hae : ∀ᵐ α ∂volume, α ∈ Ι (-d) d →
      rteLogEliminatedLHS n d μs K
        (fun z α' ↦ rteModalExpansion d (fun s ↦ W z s) α') x α *
        klibanovBasis d k α = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton d)] with α hαd hα_mem
    rw [Set.uIoc_of_le hlt.le] at hα_mem
    rw [hres α ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hαd⟩, zero_mul]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]; rfl

/-! ### Section 4: Boundary Projection `(3.23)`–`(3.25)` and Normalized System Equivalence -/

/-- Boundary Fourier projection `(3.23)`–`(3.25)`: if the modal expansion `(3.19)` equals
$\ln g_1(\mathbf{x}, \alpha)$ for $\alpha \in (-d, d)$ ($d > 0$), then the coefficient vector
$W(\mathbf{x})$ equals `rteBoundaryFourierCoeff d N g1 x`. -/
theorem rteBoundaryFourierCoeff_eq_of_modalExpansion {n N : ℕ} {d : ℝ} (hd : 0 < d)
    (g1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    {W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hbnd : ∀ α ∈ Set.Ioo (-d) d,
      rteModalExpansion d (fun s ↦ W x s) α = Real.log (g1 x α)) (s : Fin N) :
    W x s = rteBoundaryFourierCoeff d N g1 x s := by
  have hlt : -d < d := by linarith
  rw [rteBoundaryFourierCoeff_apply]
  have hae : ∀ᵐ α ∂volume, α ∈ Ι (-d) d →
      rteModalExpansion d (fun r ↦ W x r) α * klibanovBasis d s α =
        Real.log (g1 x α) * klibanovBasis d s α := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton d)] with α hαd hα_mem
    rw [Set.uIoc_of_le hlt.le] at hα_mem
    rw [hbnd α ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hαd⟩]
  rw [← intervalIntegral.integral_congr_ae hae,
    intervalIntegral_rteModalExpansion_mul_klibanovBasis hd _ s]

/-- Normalized continuous Galerkin system left-hand side obtained by multiplying `(3.26)` on the
left by $D_N(\mathbf{x})^{-1}$:
$W_y(\mathbf{x}) + \sum_{i=1}^n G_i(\mathbf{x}) W_{x_i}(\mathbf{x})
+ D_N(\mathbf{x})^{-1} F(W(\mathbf{x}), \mathbf{x})$. -/
def rteNormalizedGalerkinSystemLHS (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin N) :=
  rteSpatialDerivY W x +
    (∑ i : Fin n, Matrix.toEuclideanLin (rteNormalizedMatrixG n d N i x)
      (rteSpatialDerivX i W x)) +
    Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹ (rteNonlinearReaction n d μs K (W x) x)

theorem rteNormalizedGalerkinSystemLHS_def (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNormalizedGalerkinSystemLHS n d μs K W x =
      rteSpatialDerivY W x +
        (∑ i : Fin n, Matrix.toEuclideanLin (rteNormalizedMatrixG n d N i x)
          (rteSpatialDerivX i W x)) +
        Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹
          (rteNonlinearReaction n d μs K (W x) x) := by rfl

@[simp, grind =]
theorem rteNormalizedGalerkinSystemLHS_apply (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin N) :
    rteNormalizedGalerkinSystemLHS n d μs K W x k =
      rteSpatialDerivY W x k +
        (∑ i : Fin n, (rteNormalizedMatrixG n d N i x).mulVec (rteSpatialDerivX i W x) k) +
        (rtePrincipalMatrix n d N x)⁻¹.mulVec (rteNonlinearReaction n d μs K (W x) x) k := by
  simp [rteNormalizedGalerkinSystemLHS_def, Matrix.toLpLin_apply]

/-- Factorization `D_N(x) * rteNormalizedGalerkinSystemLHS = rteGalerkinSystemLHS` on
$\overline{\Omega}$ for $a \ge \mathrm{rteInvertibilityThreshold}\,A\,d\,N$. -/
theorem toEuclideanLin_principal_rteNormalizedGalerkinSystemLHS_eq {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b) :
    Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)
        (rteNormalizedGalerkinSystemLHS n d μs K W x) =
      rteGalerkinSystemLHS n d μs K W x :=
  toEuclideanLin_principal_transport_add_eq hn hd ha hx
    (rteSpatialDerivY W x) (fun i ↦ rteSpatialDerivX i W x)
    (rteNonlinearReaction n d μs K (W x) x)

/-- Exact equivalence between the continuous Galerkin system `(3.26)` and the normalized system on
$\overline{\Omega}$ whenever $a \ge \mathrm{rteInvertibilityThreshold}\,A\,d\,N$. -/
theorem rteGalerkinSystemLHS_eq_zero_iff_normalized {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b) :
    rteGalerkinSystemLHS n d μs K W x = 0 ↔
      rteNormalizedGalerkinSystemLHS n d μs K W x = 0 := by
  rw [← toEuclideanLin_principal_rteNormalizedGalerkinSystemLHS_eq hn hd ha μs K W hx]
  have hunit := isUnit_rtePrincipalMatrix hn hd ha hx
  have hdet : IsUnit (rtePrincipalMatrix n d N x).det :=
    (Matrix.isUnit_iff_isUnit_det (rtePrincipalMatrix n d N x)).mp hunit
  constructor
  · intro h
    have hinv := congrArg (Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹) h
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply, map_zero] at hinv
    exact hinv
  · intro h; rw [h, map_zero]

/-- Vanishing benchmark for the continuous and normalized Galerkin systems when $\mu_s = 0$ and
$W = 0$. -/
theorem rteGalerkinSystemLHS_zero {n N : ℕ} (d : ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteGalerkinSystemLHS n d (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) K
      (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)) x = 0 ∧
      rteNormalizedGalerkinSystemLHS n d (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) K
        (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)) x = 0 := by
  have hy : rteSpatialDerivY (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)) x =
      0 := by simp [rteSpatialDerivY_def]
  have hx : ∀ i : Fin n,
      rteSpatialDerivX i (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)) x =
      0 := fun i ↦ by simp [rteSpatialDerivX_def]
  simp [rteGalerkinSystemLHS_def, rteNormalizedGalerkinSystemLHS_def, hy, hx]

end Papers.arxiv_2206_11675
end
