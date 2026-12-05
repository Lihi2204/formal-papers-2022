module

/- Source paper attribution (adapted work):
   Adapted from: Kyung Soo Rim, "Analytic Implicit Functions", arXiv:2207.04605 (v1),
   https://arxiv.org/abs/2207.04605.
   Copyright (c) 2022 Kyung Soo Rim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2207_04605.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Representation of Implicit Functions

Formalization of the classical and real-analytic implicit function theorems on compact rectangles
and Section 2 (`\label{implicit functions}`) of Kyung Soo Rim's *Analytic Implicit Functions*
(`arXiv:2207.04605v1`), establishing orientation constancy, volume-element integration, and the
Heaviside step-function integral representation of continuous implicit functions without
differentiability assumptions.

## Main declarations

* `jacobianY`, `jacobianY_mulVec`,
  `det_jacobianY_ne_zero_iff_isInvertible`: vertical Jacobian matrix and
  equivalence of nonvanishing determinant with invertibility of the vertical Fréchet derivative.
* `classical_implicit_function_rect`,
  `analytic_implicit_function_rect`: $C^1$ and real-analytic implicit function
  theorems on compact rectangles `boxRect ξ η × boxRect c d`, including uniqueness and the matrix
  partial-derivative formula.
* `lemma_fixing`, `lemma_fixing_of_hasSingleJumpOn`: constancy of
  the jump orientation `n_y(f) ∈ {1, -1}` across `boxRect ξ η`.
* `implicitRootFun`, `implicitRootFun_spec`,
  `implicitRootFun_spec_of_hasSingleJumpOn`,
  `exists_unique_implicit_of_hasOrientedUniqueRootOn`,
  `exists_unique_implicit_of_hasSingleJumpOn`,
  `exists_boxRect_hasSingleJumpOn_of_contDiffAt`: canonical Heaviside formula for
  the implicit root function, existence, uniqueness, and continuity under both
  `HasOrientedUniqueRootOn` and `HasSingleJumpOn`, and the $C^1$ sufficient condition for a single
  interior jump discontinuity.
* `lemma_sign_measurableSet`, `lemma_sign`,
  `lemma_sign_of_hasSingleJumpOn`,
  `theorem_integral_representation`,
  `theorem_integral_representation_of_hasSingleJumpOn`,
  `integral_representation_indep_of_rect`: relation between `v_{R' × I}` and
  `∫_{R'} g`, the pointwise Heaviside integral representation of `g`, and rectangle independence.
* `ex21Circle`, `ex21Circle_signY_const_at_one`,
  `ex21Circle_not_hasSingleJumpOn`,
  `ex21Circle_hasOrientedUniqueRootOn`,
  `ex21Circle_hasSingleJumpOn`: unit-circle implicit branch `x^2 + y^2 - 1 = 0`,
  boundary-corner analysis at `x = 1`, and repaired jump/root statements.
* `ex21Quartic`, `ex21Quartic_origin_and_deriv`,
  `ex21Quartic_signY_const_at_zero`,
  `ex21Quartic_not_hasSingleJumpOn`,
  `ex21Quartic_not_hasOrientedUniqueRootOn_of_neg_pos`,
  `ex21Quartic_hasSingleJumpOn_pos`,
  `ex21Quartic_hasSingleJumpOn_neg`,
  `ex21Quartic_upper_branch_representation`,
  `ex21Quartic_lower_branch_representation`: singular quartic curve
  `y^2 - x^4 = 0`, origin-fiber analysis at `x = 0`, off-origin interior jump verification, and
  global Heaviside integral representations of `y = x^2` and `y = -x^2` on `[-1, 1]`.

## Source correspondence

* `Implicit_function_theorem2022-v12_final.tex` (`arXiv:2207.04605v1`), lines 312–322:
  unnumbered classical $C^1$ and real-analytic implicit function theorems
  (`classical_implicit_function_rect`, `analytic_implicit_function_rect`).
* Section 2 (`\label{implicit functions}`, lines 325–490): Assumption 1 consequences and $C^1$
  sufficient condition (lines 345–353); Example 2.1(i)–(ii) (lines 354–374); Lemma 2.1
  (`\label{fixing}`, `lemma_fixing`); Lemma 2.2 (`\label{sign}`,
  `\eqref{summary of volume element}`, `lemma_sign`); Theorem 2.3
  (`\label{coro of representation}`, `\eqref{int repre}`, `theorem_integral_representation`); and
  rectangle independence (lines 475–476, `integral_representation_indep_of_rect`).

## Formalization notes

In `Implicit_function_theorem2022-v12_final.tex` (`arXiv:2207.04605v1`), Example 2.1 (lines
356–374) states that `sign_y f(x, y)` (defined at line 332 as `1` if `f(x, y) ≥ 0` and `-1`
otherwise) has a single jump discontinuity on `I` for every `x ∈ R` in two cases where a root lies
on the boundary of `I` without `f(x, ·)` taking negative values:
1. Example 2.1(i) (`f(x, y) = x^2 + y^2 - 1` on `[-1, 1] × [0, 2]`): at `x = ±1`,
   `f(±1, y) = y^2 ≥ 0` on `[0, 2]`, so `sign_y f(±1, y) = 1` is constant on `[0, 2]`
   (`ex21Circle_signY_const_at_one`, `ex21Circle_not_hasSingleJumpOn`). Restricting to
   `[-r, r] × [0, 2]` (`r ∈ (0, 1)`) gives `HasSingleJumpOn` (`ex21Circle_hasSingleJumpOn`), while
   `HasOrientedUniqueRootOn` holds on `[-1, 1] × [0, 2]` (`ex21Circle_hasOrientedUniqueRootOn`).
2. Example 2.1(ii) (`f(x, y) = y^2 - x^4` on `[-1, 1] × [0, 1]` or `[-1, 1] × [-1, 0]`): at
   `x = 0`, `f(0, y) = y^2 ≥ 0` on `ℝ`, so `sign_y f(0, y) = 1` is constant
   (`ex21Quartic_signY_const_at_zero`, `ex21Quartic_not_hasSingleJumpOn`), and
   `HasOrientedUniqueRootOn` also fails on `[c, d]` whenever `c < 0 < d`
   (`ex21Quartic_not_hasOrientedUniqueRootOn_of_neg_pos`). On `[a, b] ⊂ (0, 1)` or `(-1, 0)`,
   `HasSingleJumpOn` holds (`ex21Quartic_hasSingleJumpOn_pos`,
   `ex21Quartic_hasSingleJumpOn_neg`), and on `[-1, 1] × [0, 1]` and `[-1, 1] × [-1, 0]`,
   `HasOrientedUniqueRootOn` yields the global Heaviside integral formulas for `x^2` and `-x^2`
   (`ex21Quartic_upper_branch_representation`, `ex21Quartic_lower_branch_representation`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2207_04605

/-! ### Classical $C^1$ and Real-Analytic Implicit Function Theorems on Rectangles -/

section ClassicalAndAnalyticIFT

private theorem boxRect_centered_subset_ball {k : ℕ} (a : Fin k → ℝ) {r ε : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < ε) :
    boxRect (fun i ↦ a i - r) (fun i ↦ a i + r) ⊆ Metric.ball a ε := by
  intro x hx
  rw [mem_boxRect] at hx
  rw [Metric.mem_ball]
  refine ((dist_pi_le_iff hr_pos.le).mpr fun i ↦ ?_).trans_lt hr_lt
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private theorem hasDerivAt_update {m : ℕ} (b : Fin m → ℝ) (j : Fin m) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update b j t) (Pi.single j 1) t₀ := by
  let ej : Fin m → ℝ := Pi.single j 1
  have heq : (fun t : ℝ ↦ Function.update b j t) =
      fun t : ℝ ↦ Function.update b j t₀ + (t - t₀) • ej := by
    ext t k
    by_cases hk : k = j
    · subst hk; simp [ej]
    · simp [ej, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - t₀) • ej) ((1 : ℝ) • ej) t₀ :=
    ((hasDerivAt_id' t₀).sub_const t₀).smul_const ej
  rw [one_smul] at h1
  simpa [ej] using h1.const_add (Function.update b j t₀)

private theorem hasDerivAt_pi_apply {m : ℕ} {φ : ℝ → Fin m → ℝ} {v : Fin m → ℝ} {t₀ : ℝ}
    (h : HasDerivAt φ v t₀) (i : Fin m) :
    HasDerivAt (fun t ↦ φ t i) (v i) t₀ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t₀ h

/-- Vertical Jacobian matrix `(\partial_{y_j} f_i(a, b))_{i, j}` of `f : ℝ^n × ℝ^m → ℝ^m` at
`(a, b)`. -/
noncomputable def jacobianY {n m : ℕ} (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (a : Fin n → ℝ) (b : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ deriv (fun t ↦ f (a, Function.update b j t) i) (b j)

theorem jacobianY_def {n m : ℕ} (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    jacobianY f a b = Matrix.of fun i j ↦ deriv (fun t ↦ f (a, Function.update b j t) i) (b j) :=
  rfl

@[simp, grind =]
theorem jacobianY_apply {n m : ℕ} (f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (a : Fin n → ℝ) (b : Fin m → ℝ) (i j : Fin m) :
    jacobianY f a b i j = deriv (fun t ↦ f (a, Function.update b j t) i) (b j) :=
  rfl

private theorem jacobianY_eq_toMatrix {n m : ℕ} {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hf : DifferentiableAt ℝ f (a, b)) :
    jacobianY f a b = LinearMap.toMatrix'
      ((fderiv ℝ f (a, b) ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).toLinearMap) := by
  ext i j
  rw [jacobianY_apply, LinearMap.toMatrix'_apply]
  have hcurve : HasDerivAt (fun t : ℝ ↦ (a, Function.update b j t)) (0, Pi.single j 1) (b j) :=
    (hasDerivAt_const (b j) a).prodMk (hasDerivAt_update b j (b j))
  have hf_at : HasFDerivAt f (fderiv ℝ f (a, b)) (a, Function.update b j (b j)) := by
    simpa [Function.update_self] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (a, Function.update b j t))
      (fderiv ℝ f (a, b) (0, Pi.single j 1)) (b j) :=
    hf_at.comp_hasDerivAt (b j) hcurve
  rw [(hasDerivAt_pi_apply hcomp i).deriv]
  rfl

/-- When `f` is differentiable at `(a, b)`, multiplying `jacobianY f a b` by a vector `v` evaluates
the vertical Fréchet derivative `fderiv ℝ f (a, b) (0, v)`. -/
theorem jacobianY_mulVec {n m : ℕ} {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hf : DifferentiableAt ℝ f (a, b)) (v : Fin m → ℝ) :
    (jacobianY f a b).mulVec v = fderiv ℝ f (a, b) (0, v) := by
  rw [jacobianY_eq_toMatrix hf, LinearMap.toMatrix'_mulVec]
  rfl

/-- When `f` is differentiable at `(a, b)`, nonvanishing of `(jacobianY f a b).det` is equivalent
to invertibility of the vertical partial Fréchet derivative
`fderiv ℝ f (a, b) ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)`. -/
theorem det_jacobianY_ne_zero_iff_isInvertible {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f (a, b)) :
    (jacobianY f a b).det ≠ 0 ↔
      (fderiv ℝ f (a, b) ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).IsInvertible := by
  set L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    fderiv ℝ f (a, b) ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)
  have hJ : jacobianY f a b = LinearMap.toMatrix' L.toLinearMap := jacobianY_eq_toMatrix hf
  constructor
  · intro hdet
    have hunit : IsUnit (jacobianY f a b).det := isUnit_iff_ne_zero.mpr hdet
    let K : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
      (Matrix.toLin' (jacobianY f a b)⁻¹).toContinuousLinearMap
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := K) ?_ ?_
    · ext v i
      have hKv : K v = (jacobianY f a b)⁻¹.mulVec v := rfl
      have hLv : L (K v) = (jacobianY f a b).mulVec (K v) := by
        rw [hJ]; exact (LinearMap.toMatrix'_mulVec L.toLinearMap (K v)).symm
      change (L (K v)) i = v i
      rw [hLv, hKv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    · ext v i
      have hLv : L v = (jacobianY f a b).mulVec v := by
        rw [hJ]; exact (LinearMap.toMatrix'_mulVec L.toLinearMap v).symm
      have hKLv : K (L v) = (jacobianY f a b)⁻¹.mulVec (L v) := rfl
      change (K (L v)) i = v i
      rw [hKLv, hLv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  · rintro ⟨e, he⟩
    let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : jacobianY f a b * M = 1 := by
      rw [hJ, ← LinearMap.toMatrix'_comp]
      have hcomp : L.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext v i
        change (L (e.symm _)) i = _
        rw [← he]
        simp
      rw [hcomp, LinearMap.toMatrix'_id]
    have hdet_one : (jacobianY f a b).det * M.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet_one

private theorem partialDeriv_implicit_eq {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} (j : Fin n) (hgx : DifferentiableAt ℝ g x)
    (hfx : DifferentiableAt ℝ f (x, g x)) (hunit : IsUnit (jacobianY f x (g x)).det)
    (hzero : ∀ᶠ z in 𝓝 x, f (z, g z) = 0) :
    (fun i ↦ deriv (fun t ↦ g (Function.update x j t) i) (x j)) =
      -((jacobianY f x (g x))⁻¹.mulVec
        (fun i ↦ deriv (fun t ↦ f (Function.update x j t, g x) i) (x j))) := by
  let dg : Fin m → ℝ := fderiv ℝ g x (Pi.single j 1)
  let dfx : Fin m → ℝ := fderiv ℝ f (x, g x) (Pi.single j 1, 0)
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x j t) (Pi.single j 1) (x j) :=
    hasDerivAt_update x j (x j)
  have hgx_at : HasFDerivAt g (fderiv ℝ g x) (Function.update x j (x j)) := by
    simpa [Function.update_self] using hgx.hasFDerivAt
  have hg_comp : HasDerivAt (fun t : ℝ ↦ g (Function.update x j t)) dg (x j) :=
    hgx_at.comp_hasDerivAt (x j) hupd
  have hdg_eq : (fun i ↦ deriv (fun t ↦ g (Function.update x j t) i) (x j)) = dg :=
    funext fun i ↦ (hasDerivAt_pi_apply hg_comp i).deriv
  have hfx_at1 : HasFDerivAt f (fderiv ℝ f (x, g x)) (Function.update x j (x j), g x) := by
    simpa [Function.update_self] using hfx.hasFDerivAt
  have hfx_comp : HasDerivAt (fun t : ℝ ↦ f (Function.update x j t, g x)) dfx (x j) :=
    hfx_at1.comp_hasDerivAt (x j) (hupd.prodMk (hasDerivAt_const (x j) (g x)))
  have hdfx_eq : (fun i ↦ deriv (fun t ↦ f (Function.update x j t, g x) i) (x j)) = dfx :=
    funext fun i ↦ (hasDerivAt_pi_apply hfx_comp i).deriv
  have hfx_at2 : HasFDerivAt f (fderiv ℝ f (x, g x))
      (Function.update x j (x j), g (Function.update x j (x j))) := by
    simpa [Function.update_self] using hfx.hasFDerivAt
  have hfull : HasDerivAt (fun t : ℝ ↦ f (Function.update x j t, g (Function.update x j t)))
      (fderiv ℝ f (x, g x) (Pi.single j 1, dg)) (x j) :=
    hfx_at2.comp_hasDerivAt (x j) (hupd.prodMk hg_comp)
  have hev_zero : (fun t : ℝ ↦ f (Function.update x j t, g (Function.update x j t))) =ᶠ[𝓝 (x j)]
      fun _ ↦ (0 : Fin m → ℝ) := by
    have htend : Tendsto (fun t : ℝ ↦ Function.update x j t) (𝓝 (x j)) (𝓝 x) := by
      simpa [ContinuousAt, Function.update_eq_self] using hupd.continuousAt
    exact htend.eventually hzero
  have hsum_zero : fderiv ℝ f (x, g x) (Pi.single j 1, dg) = 0 :=
    hfull.unique ((hasDerivAt_const (x j) (0 : Fin m → ℝ)).congr_of_eventuallyEq hev_zero)
  have hsplit : (Pi.single j 1, dg) =
      ((Pi.single j 1 : Fin n → ℝ), (0 : Fin m → ℝ)) + ((0 : Fin n → ℝ), dg) := by
    ext <;> simp
  have hlin : dfx + (jacobianY f x (g x)).mulVec dg = 0 := by
    rw [jacobianY_mulVec hfx]
    change fderiv ℝ f (x, g x) (Pi.single j 1, 0) + fderiv ℝ f (x, g x) (0, dg) = 0
    rw [← map_add, ← hsplit, hsum_zero]
  rw [hdg_eq, hdfx_eq]
  calc dg = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec dg := (Matrix.one_mulVec dg).symm
    _ = ((jacobianY f x (g x))⁻¹ * jacobianY f x (g x)).mulVec dg := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (jacobianY f x (g x))⁻¹.mulVec ((jacobianY f x (g x)).mulVec dg) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (jacobianY f x (g x))⁻¹.mulVec (-dfx) := by rw [eq_neg_of_add_eq_zero_right hlin]
    _ = -((jacobianY f x (g x))⁻¹.mulVec dfx) := Matrix.mulVec_neg _ _

private theorem contDiffAt_implicit_function_rect {n m : ℕ} {r : ℕ∞ω}
    (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hf : ContDiffAt ℝ r f (a, b)) (hfab : f (a, b) = 0)
    (hdet : (jacobianY f a b).det ≠ 0) :
    ∃ (ξ η : Fin n → ℝ) (c d : Fin m → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ)),
      (∀ k, ξ k < a k ∧ a k < η k) ∧ (∀ i, c i < b i ∧ b i < d i) ∧ g a = b ∧
      ContDiffOn ℝ r g (boxRect ξ η) ∧ (∀ x ∈ boxRect ξ η, ContDiffAt ℝ r g x) ∧
      (∀ x ∈ boxRect ξ η, g x ∈ boxRect c d ∧ f (x, g x) = 0) ∧
      (∀ x ∈ boxRect ξ η, ∀ y ∈ boxRect c d, f (x, y) = 0 → y = g x) ∧
      (∀ x ∈ boxRect ξ η, ∀ j : Fin n,
        IsUnit (jacobianY f x (g x)).det ∧
          (fun i ↦ deriv (fun t ↦ g (Function.update x j t) i) (x j)) =
            -((jacobianY f x (g x))⁻¹.mulVec
              (fun i ↦ deriv (fun t ↦ f (Function.update x j t, g x) i) (x j)))) := by
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr1
  have hinv_ab := (det_jacobianY_ne_zero_iff_isInvertible (hf.differentiableAt hr0)).mp hdet
  let g : (Fin n → ℝ) → (Fin m → ℝ) := hf.implicitFunction hr0 hinv_ab
  have hga : g a = b := hf.implicitFunction_apply_self hr0 hinv_ab
  have hg_cd_a : ContDiffAt ℝ r g a := hf.contDiffAt_implicitFunction hr0 hinv_ab
  have hev_iff : ∀ᶠ v in 𝓝 (a, b), f v = 0 ↔ g v.1 = v.2 := by
    simpa [g, hfab] using hf.eventually_apply_eq_iff_implicitFunction hr0 hinv_ab
  obtain ⟨f', u, hu_nhds, hf'_cont, hf_fderiv⟩ := contDiffAt_one_iff.mp (hf.of_le hr1)
  have hev_det : ∀ᶠ v in 𝓝 (a, b), (jacobianY f v.1 v.2).det ≠ 0 := by
    let detFun : (Fin n → ℝ) × (Fin m → ℝ) → ℝ :=
      fun z ↦ (Matrix.of fun i j ↦ f' z (0, Pi.single j 1) i).det
    have hdet_contOn : ContinuousOn detFun u := by
      have hexp : detFun = fun z ↦ ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, f' z (0, Pi.single i 1) (σ i) := by
        ext z; simp [detFun, Matrix.det_apply']
      rw [hexp]
      refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul ?_
      refine continuousOn_finsetProd _ fun i _ ↦ ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) (σ i)).comp
        (ContinuousLinearMap.apply ℝ (Fin m → ℝ)
          ((0 : Fin n → ℝ), (Pi.single i 1 : Fin m → ℝ)))).continuous.comp_continuousOn hf'_cont
    have hdet_eq : ∀ z ∈ u, (jacobianY f z.1 z.2).det = detFun z := fun z hz ↦ by
      rw [jacobianY_eq_toMatrix (hf_fderiv z hz).differentiableAt, (hf_fderiv z hz).fderiv]; rfl
    have hdet_ca : ContinuousAt detFun (a, b) :=
      (hdet_contOn.continuousWithinAt (mem_of_mem_nhds hu_nhds)).continuousAt hu_nhds
    have hdet_ab : detFun (a, b) ≠ 0 := by rwa [← hdet_eq (a, b) (mem_of_mem_nhds hu_nhds)]
    filter_upwards [hu_nhds, hdet_ca.eventually_ne hdet_ab] with z hzu hzdet
    rwa [hdet_eq z hzu]
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := mem_nhds_prod_iff.mp
    (hev_iff.and ((hf.eventually hr_top).and hev_det))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp hV₀
  let c : Fin m → ℝ := fun i ↦ b i - δ₁ / 2
  let d : Fin m → ℝ := fun i ↦ b i + δ₁ / 2
  have hcd : ∀ i, c i < b i ∧ b i < d i := fun i ↦ by
    dsimp only [c, d]; exact ⟨by linarith, by linarith⟩
  have hbox_cd_V₀ : boxRect c d ⊆ V₀ :=
    (boxRect_centered_subset_ball b (half_pos hδ₁_pos) (half_lt_self hδ₁_pos)).trans hδ₁_ball
  have hg_mem_ev : ∀ᶠ x in 𝓝 a, g x ∈ boxRect c d := by
    have hop : (Set.univ.pi fun i ↦ Ioo (c i) (d i)) ∈ 𝓝 b :=
      set_pi_mem_nhds Set.finite_univ fun i _ ↦ Ioo_mem_nhds (hcd i).1 (hcd i).2
    refine (hg_cd_a.continuousAt.eventually (hga.symm ▸ hop)).mono fun x hx ↦
      mem_boxRect.mpr fun i ↦ ⟨(hx i (Set.mem_univ i)).1.le, (hx i (Set.mem_univ i)).2.le⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.mem_nhds_iff.mp
    ((Filter.eventually_mem_set.mpr hU₀).and (hg_mem_ev.and (hg_cd_a.eventually hr_top)))
  let ξ : Fin n → ℝ := fun k ↦ a k - ε₁ / 2
  let η : Fin n → ℝ := fun k ↦ a k + ε₁ / 2
  have hbox_ξη_ball : boxRect ξ η ⊆ Metric.ball a ε₁ :=
    boxRect_centered_subset_ball a (half_pos hε₁_pos) (half_lt_self hε₁_pos)
  have hball_prop : ∀ z ∈ Metric.ball a ε₁,
      g z ∈ boxRect c d ∧ f (z, g z) = 0 ∧ ContDiffAt ℝ r g z ∧
        ContDiffAt ℝ r f (z, g z) ∧ (jacobianY f z (g z)).det ≠ 0 := by
    intro z hz
    obtain ⟨hzU, hgz_box, hgz_cd⟩ := hε₁_ball hz
    have hzW := hUV (show (z, g z) ∈ U₀ ×ˢ V₀ from ⟨hzU, hbox_cd_V₀ hgz_box⟩)
    exact ⟨hgz_box, hzW.1.mpr rfl, hgz_cd, hzW.2.1, hzW.2.2⟩
  refine ⟨ξ, η, c, d, g, fun k ↦ by dsimp only [ξ, η]; exact ⟨by linarith, by linarith⟩, hcd, hga,
    fun x hx ↦ (hball_prop x (hbox_ξη_ball hx)).2.2.1.contDiffWithinAt,
    fun x hx ↦ (hball_prop x (hbox_ξη_ball hx)).2.2.1,
    fun x hx ↦ ⟨(hball_prop x (hbox_ξη_ball hx)).1, (hball_prop x (hbox_ξη_ball hx)).2.1⟩,
    fun x hx y hy hfy ↦
      ((hUV (show (x, y) ∈ U₀ ×ˢ V₀ from
        ⟨(hε₁_ball (hbox_ξη_ball hx)).1, hbox_cd_V₀ hy⟩)).1.mp hfy).symm,
    fun x hx j ↦ ?_⟩
  obtain ⟨_, _, hgx_cd, hfx_cd, hdet_x⟩ := hball_prop x (hbox_ξη_ball hx)
  have hunit_x : IsUnit (jacobianY f x (g x)).det := isUnit_iff_ne_zero.mpr hdet_x
  refine ⟨hunit_x, partialDeriv_implicit_eq j (hgx_cd.differentiableAt hr0)
    (hfx_cd.differentiableAt hr0) hunit_x ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (hbox_ξη_ball hx)] with z hz
  exact (hball_prop z hz).2.1

/-- Classical $C^1$ implicit function theorem on compact rectangles: if `f : ℝ^n × ℝ^m → ℝ^m` is
$C^1$ at `(a, b)` with `f (a, b) = 0` and `(jacobianY f a b).det ≠ 0`, then there exist a compact
rectangle `boxRect ξ η × boxRect c d` containing `(a, b)` in its interior and a $C^1$ function
`g` on `boxRect ξ η` that uniquely solves `f (x, y) = 0` in `boxRect c d` and satisfies the
inverse-Jacobian partial-derivative formula throughout `boxRect ξ η`. -/
theorem classical_implicit_function_rect {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hf : ContDiffAt ℝ 1 f (a, b)) (hfab : f (a, b) = 0)
    (hdet : (jacobianY f a b).det ≠ 0) :
    ∃ (ξ η : Fin n → ℝ) (c d : Fin m → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ)),
      (∀ k, ξ k < a k ∧ a k < η k) ∧ (∀ i, c i < b i ∧ b i < d i) ∧ g a = b ∧
      ContDiffOn ℝ 1 g (boxRect ξ η) ∧ (∀ x ∈ boxRect ξ η, ContDiffAt ℝ 1 g x) ∧
      (∀ x ∈ boxRect ξ η, g x ∈ boxRect c d ∧ f (x, g x) = 0) ∧
      (∀ x ∈ boxRect ξ η, ∀ y ∈ boxRect c d, f (x, y) = 0 → y = g x) ∧
      (∀ x ∈ boxRect ξ η, ∀ j : Fin n,
        IsUnit (jacobianY f x (g x)).det ∧
          (fun i ↦ deriv (fun t ↦ g (Function.update x j t) i) (x j)) =
            -((jacobianY f x (g x))⁻¹.mulVec
              (fun i ↦ deriv (fun t ↦ f (Function.update x j t, g x) i) (x j)))) :=
  contDiffAt_implicit_function_rect le_rfl (by simp) hf hfab hdet

/-- Real-analytic implicit function theorem on compact rectangles: if `f : ℝ^n × ℝ^m → ℝ^m` is
real-analytic at `(a, b)` with `f (a, b) = 0` and `(jacobianY f a b).det ≠ 0`, then the unique
local implicit function `g` on `boxRect ξ η` into `boxRect c d` is real-analytic at every point of
`boxRect ξ η` in addition to satisfying all $C^1$ conclusions. -/
theorem analytic_implicit_function_rect {n m : ℕ}
    {f : (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (hf : AnalyticAt ℝ f (a, b)) (hfab : f (a, b) = 0)
    (hdet : (jacobianY f a b).det ≠ 0) :
    ∃ (ξ η : Fin n → ℝ) (c d : Fin m → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ)),
      (∀ k, ξ k < a k ∧ a k < η k) ∧ (∀ i, c i < b i ∧ b i < d i) ∧ g a = b ∧
      ContDiffOn ℝ 1 g (boxRect ξ η) ∧ (∀ x ∈ boxRect ξ η, ContDiffAt ℝ 1 g x) ∧
      (∀ x ∈ boxRect ξ η, AnalyticAt ℝ g x) ∧
      (∀ x ∈ boxRect ξ η, g x ∈ boxRect c d ∧ f (x, g x) = 0) ∧
      (∀ x ∈ boxRect ξ η, ∀ y ∈ boxRect c d, f (x, y) = 0 → y = g x) ∧
      (∀ x ∈ boxRect ξ η, ∀ j : Fin n,
        IsUnit (jacobianY f x (g x)).det ∧
          (fun i ↦ deriv (fun t ↦ g (Function.update x j t) i) (x j)) =
            -((jacobianY f x (g x))⁻¹.mulVec
              (fun i ↦ deriv (fun t ↦ f (Function.update x j t, g x) i) (x j)))) := by
  obtain ⟨ξ, η, c, d, g, hξη, hcd, hga, hg_on, hg_at, hg_zero, hg_uniq, hg_jac⟩ :=
    contDiffAt_implicit_function_rect (r := ω) le_top (by simp) hf.contDiffAt hfab hdet
  exact ⟨ξ, η, c, d, g, hξη, hcd, hga, hg_on.of_le le_top,
    fun x hx ↦ (hg_at x hx).of_le le_top, fun x hx ↦ (hg_at x hx).analyticAt,
    hg_zero, hg_uniq, hg_jac⟩

end ClassicalAndAnalyticIFT

/-! ### Orientation Constancy, Existence, Uniqueness, Continuity, and $C^1$ Jump Criterion -/

section OrientationAndImplicitExistence

private theorem cross_sign_mul_sub_pos {X : Type*} {f : X × ℝ → ℝ} {c d : ℝ} {x : X}
    {s y₀ : ℝ} (hcd : c < d) (hy₀ : y₀ ∈ Icc c d) (hcross : IsOrientedCrossAt f c d x s y₀) :
    0 < s * (f (x, d) - f (x, c)) := by
  rw [isOrientedCrossAt_def] at hcross
  have hfc : s * f (x, c) ≤ 0 := by
    rcases eq_or_lt_of_le hy₀.1 with rfl | hcy
    · rw [hcross.2.2.1, mul_zero]
    · exact (hcross.2.1 c ⟨le_rfl, hcy⟩).le
  have hfd : 0 ≤ s * f (x, d) := by
    rcases eq_or_lt_of_le hy₀.2 with rfl | hyd
    · rw [hcross.2.2.1, mul_zero]
    · exact (hcross.2.2.2 d ⟨hyd, le_rfl⟩).le
  rcases eq_or_lt_of_le hy₀.1 with hcy | hcy
  · linarith [hcross.2.2.2 d ⟨hcy ▸ hcd, le_rfl⟩]
  · linarith [hcross.2.1 c ⟨le_rfl, hcy⟩]

/-- Under `HasOrientedUniqueRootOn f (boxRect ξ η) c d` and continuity of `f` on
`boxRect ξ η × [c, d]`, the jump orientation `jumpOrientation f ξ η c d` belongs to `{1, -1}` and
`pointwiseJumpSign f c d` is constant on `boxRect ξ η`. -/
theorem lemma_fixing {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d) :
    (jumpOrientation f ξ η c d = 1 ∨ jumpOrientation f ξ η c d = -1) ∧
      ∀ x ∈ boxRect ξ η, pointwiseJumpSign f c d x = jumpOrientation f ξ η c d := by
  rw [hasOrientedUniqueRootOn_def] at hroot
  have hcd : c < d := hroot.1
  have hξ_mem : ξ ∈ boxRect ξ η := left_mem_boxRect hξη
  obtain ⟨yξ, hyξ, sξ, hcrossξ⟩ := hroot.2 ξ hξ_mem
  have hsξ_eq : jumpOrientation f ξ η c d = sξ := by
    rw [jumpOrientation_def]
    exact pointwiseJumpSign_eq_of_isOrientedCrossAt hcd hyξ hcrossξ
  have hsξ_or := (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp hcrossξ).1
  refine ⟨hsξ_eq ▸ hsξ_or, fun x hx_mem ↦ ?_⟩
  obtain ⟨yx, hyx, sx, hcrossx⟩ := hroot.2 x hx_mem
  rw [pointwiseJumpSign_eq_of_isOrientedCrossAt hcd hyx hcrossx, hsξ_eq]
  by_contra hne
  have hsx_or := (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp hcrossx).1
  have hsx_opp : sx = -sξ := by
    rcases hsξ_or with rfl | rfl <;> rcases hsx_or with rfl | rfl <;> simp_all
  have hsξ_pos : 0 < sξ * (f (ξ, d) - f (ξ, c)) := cross_sign_mul_sub_pos hcd hyξ hcrossξ
  have hx_neg : sξ * (f (x, d) - f (x, c)) < 0 := by
    have h := cross_sign_mul_sub_pos hcd hyx hcrossx
    rw [hsx_opp, neg_mul] at h; linarith
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • ξ + t • x
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ boxRect ξ η := fun t ht ↦
    (convex_boxRect ξ η) hξ_mem hx_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let ψ : ℝ → ℝ := fun t ↦ sξ * (f (γ t, d) - f (γ t, c))
  have hγ_cont : Continuous γ := by fun_prop
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    continuousOn_const.mul
      ((hf.comp (hγ_cont.continuousOn.prodMk continuousOn_const)
          fun t ht ↦ ⟨hγ_mem t ht, ⟨hcd.le, le_rfl⟩⟩).sub
        (hf.comp (hγ_cont.continuousOn.prodMk continuousOn_const)
          fun t ht ↦ ⟨hγ_mem t ht, ⟨le_rfl, hcd.le⟩⟩))
  have hψ0 : ψ 0 = sξ * (f (ξ, d) - f (ξ, c)) := by simp [ψ, γ]
  have hψ1 : ψ 1 = sξ * (f (x, d) - f (x, c)) := by simp [ψ, γ]
  obtain ⟨t₀, ht₀, hψt₀⟩ := intermediate_value_Icc' zero_le_one hψ_cont
    ⟨hψ1 ▸ hx_neg.le, hψ0 ▸ hsξ_pos.le⟩
  obtain ⟨yz, hyz, sz, hcrossz⟩ := hroot.2 (γ t₀) (hγ_mem t₀ ht₀)
  have hz_pos := cross_sign_mul_sub_pos hcd hyz hcrossz
  have hsξ_ne : sξ ≠ 0 := by rcases hsξ_or with rfl | rfl <;> norm_num
  rw [(mul_eq_zero.mp hψt₀).resolve_left hsξ_ne, mul_zero] at hz_pos
  exact lt_irrefl 0 hz_pos

/-- Specialization of `lemma_fixing` to `HasSingleJumpOn`: the jump orientation belongs to
`{1, -1}` and `pointwiseJumpSign f c d` is constant on `boxRect ξ η`. -/
theorem lemma_fixing_of_hasSingleJumpOn {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η : Fin n → ℝ} {c d : ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect ξ η) c d) :
    (jumpOrientation f ξ η c d = 1 ∨ jumpOrientation f ξ η c d = -1) ∧
      ∀ x ∈ boxRect ξ η, pointwiseJumpSign f c d x = jumpOrientation f ξ η c d :=
  lemma_fixing hξη hf hjump.hasOrientedUniqueRootOn

private theorem setIntegral_Icc_heavisideY_of_isOrientedCrossAt {X : Type*}
    {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {s y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc c d) (hcross : IsOrientedCrossAt f c d x s y₀) :
    (s = 1 → ∫ y in Icc c d, heavisideY f x y = d - y₀) ∧
      (s = -1 → ∫ y in Icc c d, heavisideY f x y = y₀ - c) := by
  rw [isOrientedCrossAt_def] at hcross
  constructor
  · rintro rfl
    have hcongr : EqOn (heavisideY f x) ((Icc y₀ d).indicator (fun _ ↦ (1 : ℝ))) (Icc c d) := by
      intro y hy
      by_cases hyy₀ : y < y₀
      · rw [heavisideY_of_neg (by simpa using hcross.2.1 y ⟨hy.1, hyy₀⟩), Set.indicator_of_notMem]
        exact fun h ↦ not_le.mpr hyy₀ h.1
      · have hyge : y₀ ≤ y := not_lt.mp hyy₀
        have hnn : 0 ≤ f (x, y) := by
          rcases eq_or_lt_of_le hyge with rfl | hgt
          · exact le_of_eq hcross.2.2.1.symm
          · exact (by simpa using hcross.2.2.2 y ⟨hgt, hy.2⟩ : 0 < f (x, y)).le
        rw [heavisideY_of_nonneg hnn, Set.indicator_of_mem]
        exact ⟨hyge, hy.2⟩
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc hy₀.1 le_rfl), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy₀.2)]
  · rintro rfl
    have hcongr : EqOn (heavisideY f x) ((Icc c y₀).indicator (fun _ ↦ (1 : ℝ))) (Icc c d) := by
      intro y hy
      by_cases hyy₀ : y ≤ y₀
      · have hnn : 0 ≤ f (x, y) := by
          rcases eq_or_lt_of_le hyy₀ with rfl | hlt
          · exact le_of_eq hcross.2.2.1.symm
          · linarith [hcross.2.1 y ⟨hy.1, hlt⟩]
        rw [heavisideY_of_nonneg hnn, Set.indicator_of_mem]
        exact ⟨hy.1, hyy₀⟩
      · have hygt : y₀ < y := not_le.mp hyy₀
        have hneg : f (x, y) < 0 := by linarith [hcross.2.2.2 y ⟨hygt, hy.2⟩]
        rw [heavisideY_of_neg hneg, Set.indicator_of_notMem]
        exact fun h ↦ not_le.mpr hygt h.2
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc le_rfl hy₀.2), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy₀.1)]

/-- Canonical Heaviside integral formula for the implicit root function `g(x)` on `[c, d]`:
`((1 + n_y(f)(x)) / 2) d + ((1 - n_y(f)(x)) / 2) c - n_y(f)(x) ∫_{y ∈ [c, d]} \Theta_y f(x, y)`. -/
noncomputable def implicitRootFun {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (c d : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ((1 + pointwiseJumpSign f c d x) / 2) * d +
    ((1 - pointwiseJumpSign f c d x) / 2) * c -
    pointwiseJumpSign f c d x * ∫ y in Icc c d, heavisideY f x y

theorem implicitRootFun_def {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ) (c d : ℝ) (x : Fin n → ℝ) :
    implicitRootFun f c d x =
      ((1 + pointwiseJumpSign f c d x) / 2) * d +
        ((1 - pointwiseJumpSign f c d x) / 2) * c -
        pointwiseJumpSign f c d x * ∫ y in Icc c d, heavisideY f x y :=
  rfl

/-- Whenever `c < d` and `f (x, ·)` has an oriented crossing root `y₀ ∈ [c, d]`,
`implicitRootFun f c d x` evaluates exactly to `y₀`. -/
theorem implicitRootFun_eq_of_isOrientedCrossAt {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {c d : ℝ} {x : Fin n → ℝ} {s y₀ : ℝ}
    (hcd : c < d) (hy₀ : y₀ ∈ Icc c d) (hcross : IsOrientedCrossAt f c d x s y₀) :
    implicitRootFun f c d x = y₀ := by
  rw [implicitRootFun_def, pointwiseJumpSign_eq_of_isOrientedCrossAt hcd hy₀ hcross]
  have hint := setIntegral_Icc_heavisideY_of_isOrientedCrossAt hy₀ hcross
  rcases (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp hcross).1 with rfl | rfl
  · rw [hint.1 rfl]; ring
  · rw [hint.2 rfl]; ring

private theorem eq_of_isOrientedCrossAt_and_zero {X : Type*} {f : X × ℝ → ℝ} {c d : ℝ} {x : X}
    {s y₀ y : ℝ} (hcross : IsOrientedCrossAt f c d x s y₀) (hy : y ∈ Icc c d)
    (hfy : f (x, y) = 0) : y = y₀ := by
  rw [isOrientedCrossAt_def] at hcross
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hcross.2.1 y ⟨hy.1, hlt⟩; rw [hfy, mul_zero] at h; exact lt_irrefl 0 h
  · have h := hcross.2.2.2 y ⟨hgt, hy.2⟩; rw [hfy, mul_zero] at h; exact lt_irrefl 0 h

/-- Under `HasOrientedUniqueRootOn f (boxRect ξ η) c d` and continuity of `f` on
`boxRect ξ η × [c, d]`, `implicitRootFun f c d` is continuous on `boxRect ξ η` and at each
`x ∈ boxRect ξ η` gives the unique root of `f (x, ·) = 0` in `[c, d]`. -/
theorem implicitRootFun_spec {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d) :
    ContinuousOn (implicitRootFun f c d) (boxRect ξ η) ∧
      (∀ x ∈ boxRect ξ η,
        implicitRootFun f c d x ∈ Icc c d ∧ f (x, implicitRootFun f c d x) = 0) ∧
      (∀ x ∈ boxRect ξ η, ∀ y ∈ Icc c d, f (x, y) = 0 → y = implicitRootFun f c d x) := by
  obtain ⟨_, hs_const⟩ := lemma_fixing hξη hf hroot
  rw [hasOrientedUniqueRootOn_def] at hroot
  have hcd : c < d := hroot.1
  let s₀ : ℝ := jumpOrientation f ξ η c d
  have hcross_all : ∀ x ∈ boxRect ξ η,
      implicitRootFun f c d x ∈ Icc c d ∧
        IsOrientedCrossAt f c d x s₀ (implicitRootFun f c d x) := by
    intro x hx
    obtain ⟨y₀, hy₀, sx, hcross⟩ := hroot.2 x hx
    have heq_y := implicitRootFun_eq_of_isOrientedCrossAt hcd hy₀ hcross
    have heq_s : sx = s₀ := by
      rw [← pointwiseJumpSign_eq_of_isOrientedCrossAt hcd hy₀ hcross, hs_const x hx]
    rw [heq_y, ← heq_s]
    exact ⟨hy₀, hcross⟩
  have hcont : ContinuousOn (implicitRootFun f c d) (boxRect ξ η) := by
    intro x₀ hx₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨hy₀_mem, hcross₀⟩ := hcross_all x₀ hx₀
    set y₀ := implicitRootFun f c d x₀ with hy₀_def
    have hupper : ∃ δ₁ > 0, ∀ x ∈ boxRect ξ η, dist x x₀ < δ₁ →
        implicitRootFun f c d x < y₀ + ε := by
      by_cases hd_lt : d < y₀ + ε
      · exact ⟨1, one_pos, fun x hx _ ↦ lt_of_le_of_lt (hcross_all x hx).1.2 hd_lt⟩
      · push Not at hd_lt
        set yp : ℝ := y₀ + ε / 2 with hyp_def
        have hyp_Icc : yp ∈ Icc c d := ⟨by linarith [hy₀_mem.1], by linarith⟩
        have hpos₀ : 0 < s₀ * f (x₀, yp) :=
          (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp hcross₀).2.2.2 yp ⟨by linarith, by linarith⟩
        have hcs : ContinuousWithinAt (fun x ↦ s₀ * f (x, yp)) (boxRect ξ η) x₀ :=
          continuousWithinAt_const.mul
            ((hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hyp_Icc⟩) x₀ hx₀)
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp hcs (s₀ * f (x₀, yp)) hpos₀
        refine ⟨δ₁, hδ₁, fun x hx hdist ↦ ?_⟩
        have hpos_x : 0 < s₀ * f (x, yp) := by
          have hc := hball₁ hx hdist; rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).1]
        have hcx := (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp (hcross_all x hx).2)
        have hlt_yp : implicitRootFun f c d x < yp := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · rw [heq, hcx.2.2.1, mul_zero] at hpos_x; exact lt_irrefl 0 hpos_x
          · linarith [hcx.2.1 yp ⟨hyp_Icc.1, hgt⟩]
        linarith
    have hlower : ∃ δ₂ > 0, ∀ x ∈ boxRect ξ η, dist x x₀ < δ₂ →
        y₀ - ε < implicitRootFun f c d x := by
      by_cases hc_gt : y₀ - ε < c
      · exact ⟨1, one_pos, fun x hx _ ↦ lt_of_lt_of_le hc_gt (hcross_all x hx).1.1⟩
      · push Not at hc_gt
        set ym : ℝ := y₀ - ε / 2 with hym_def
        have hym_Icc : ym ∈ Icc c d := ⟨by linarith, by linarith [hy₀_mem.2]⟩
        have hneg₀ : s₀ * f (x₀, ym) < 0 :=
          (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp hcross₀).2.1 ym ⟨by linarith, by linarith⟩
        have hcs : ContinuousWithinAt (fun x ↦ s₀ * f (x, ym)) (boxRect ξ η) x₀ :=
          continuousWithinAt_const.mul
            ((hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hym_Icc⟩) x₀ hx₀)
        obtain ⟨δ₂, hδ₂, hball₂⟩ :=
          Metric.continuousWithinAt_iff.mp hcs (-(s₀ * f (x₀, ym))) (neg_pos.mpr hneg₀)
        refine ⟨δ₂, hδ₂, fun x hx hdist ↦ ?_⟩
        have hneg_x : s₀ * f (x, ym) < 0 := by
          have hc := hball₂ hx hdist; rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).2]
        have hcx := (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp (hcross_all x hx).2)
        have hgt_ym : ym < implicitRootFun f c d x := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [← heq, hcx.2.2.1, mul_zero] at hneg_x; exact lt_irrefl 0 hneg_x
          · linarith [hcx.2.2.2 ym ⟨hlt, hym_Icc.2⟩]
        linarith
    obtain ⟨δ₁, hδ₁, hup⟩ := hupper
    obtain ⟨δ₂, hδ₂, hlo⟩ := hlower
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlo x hx (lt_of_lt_of_le hdist (min_le_right _ _))],
      by linarith [hup x hx (lt_of_lt_of_le hdist (min_le_left _ _))]⟩
  exact ⟨hcont, fun x hx ↦ ⟨(hcross_all x hx).1,
    (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp (hcross_all x hx).2).2.2.1⟩,
    fun x hx _ hy hfy ↦ eq_of_isOrientedCrossAt_and_zero (hcross_all x hx).2 hy hfy⟩

/-- Under `HasSingleJumpOn f (boxRect ξ η) c d` and continuity of `f` on `boxRect ξ η × [c, d]`,
`implicitRootFun f c d` is continuous on `boxRect ξ η`, maps every `x ∈ boxRect ξ η` into the open
interval `(c, d)`, and gives the unique root of `f (x, ·) = 0` in `[c, d]`. -/
theorem implicitRootFun_spec_of_hasSingleJumpOn {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η : Fin n → ℝ} {c d : ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect ξ η) c d) :
    ContinuousOn (implicitRootFun f c d) (boxRect ξ η) ∧
      (∀ x ∈ boxRect ξ η,
        implicitRootFun f c d x ∈ Ioo c d ∧ f (x, implicitRootFun f c d x) = 0) ∧
      (∀ x ∈ boxRect ξ η, ∀ y ∈ Icc c d, f (x, y) = 0 → y = implicitRootFun f c d x) := by
  obtain ⟨hcont, hmem_zero, huniq⟩ := implicitRootFun_spec hξη hf hjump.hasOrientedUniqueRootOn
  rw [hasSingleJumpOn_def] at hjump
  refine ⟨hcont, fun x hx ↦ ?_, huniq⟩
  obtain ⟨y₀, hy₀, s, hcross⟩ := hjump.2 x hx
  exact ⟨(implicitRootFun_eq_of_isOrientedCrossAt hjump.1 (Ioo_subset_Icc_self hy₀) hcross) ▸ hy₀,
    (hmem_zero x hx).2⟩

/-- Existence, continuity, and uniqueness on `boxRect ξ η` of the implicit function `g` into
`[c, d]` under `HasOrientedUniqueRootOn`. -/
theorem exists_unique_implicit_of_hasOrientedUniqueRootOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d) :
    ∃ g : (Fin n → ℝ) → ℝ,
      ContinuousOn g (boxRect ξ η) ∧
      (∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0) ∧
      (∀ g' : (Fin n → ℝ) → ℝ,
        (∀ x ∈ boxRect ξ η, g' x ∈ Icc c d ∧ f (x, g' x) = 0) → EqOn g' g (boxRect ξ η)) := by
  obtain ⟨hcont, hmem, huniq⟩ := implicitRootFun_spec hξη hf hroot
  exact ⟨implicitRootFun f c d, hcont, hmem,
    fun g' hg' x hx ↦ huniq x hx _ (hg' x hx).1 (hg' x hx).2⟩

/-- Existence, continuity, and uniqueness on `boxRect ξ η` of the implicit function `g` into
`(c, d)` under `HasSingleJumpOn` (Assumption 1). -/
theorem exists_unique_implicit_of_hasSingleJumpOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect ξ η) c d) :
    ∃ g : (Fin n → ℝ) → ℝ,
      ContinuousOn g (boxRect ξ η) ∧
      (∀ x ∈ boxRect ξ η, g x ∈ Ioo c d ∧ f (x, g x) = 0) ∧
      (∀ g' : (Fin n → ℝ) → ℝ,
        (∀ x ∈ boxRect ξ η, g' x ∈ Icc c d ∧ f (x, g' x) = 0) → EqOn g' g (boxRect ξ η)) := by
  obtain ⟨hcont, hmem, huniq⟩ := implicitRootFun_spec_of_hasSingleJumpOn hξη hf hjump
  exact ⟨implicitRootFun f c d, hcont, hmem,
    fun g' hg' x hx ↦ huniq x hx _ (hg' x hx).1 (hg' x hx).2⟩

/-- Sufficient $C^1$ condition for Assumption 1: if `f` is $C^1$ at `(a, b)` with `f (a, b) = 0`
and `deriv (fun y ↦ f (a, y)) b ≠ 0`, then there exists a compact rectangle
`boxRect ξ η × [c, d]` containing `(a, b)` in its interior on which `f` is continuous and satisfies
`HasSingleJumpOn f (boxRect ξ η) c d`. -/
theorem exists_boxRect_hasSingleJumpOn_of_contDiffAt {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {a : Fin n → ℝ} {b : ℝ}
    (hf : ContDiffAt ℝ 1 f (a, b)) (hfab : f (a, b) = 0)
    (hderiv : deriv (fun y ↦ f (a, y)) b ≠ 0) :
    ∃ (ξ η : Fin n → ℝ) (c d : ℝ),
      (∀ k, ξ k < a k ∧ a k < η k) ∧ c < b ∧ b < d ∧
      ContinuousOn f (boxRect ξ η ×ˢ Icc c d) ∧ HasSingleJumpOn f (boxRect ξ η) c d := by
  obtain ⟨f', u, hu_nhds, hf'_cont, hf_fderiv⟩ := contDiffAt_one_iff.mp hf
  have hpair_ab : HasDerivAt (fun y : ℝ ↦ (a, y)) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  have hderiv_eq : deriv (fun y ↦ f (a, y)) b = f' (a, b) (0, 1) :=
    ((hf_fderiv (a, b) (mem_of_mem_nhds hu_nhds)).comp_hasDerivAt b hpair_ab).deriv
  let s : ℝ := if 0 < f' (a, b) (0, 1) then 1 else -1
  have hs_cases : s = 1 ∨ s = -1 := by by_cases h : 0 < f' (a, b) (0, 1) <;> simp [s, h]
  have hs_pos : 0 < s * f' (a, b) (0, 1) := by
    have hne : f' (a, b) (0, 1) ≠ 0 := hderiv_eq ▸ hderiv
    by_cases h : 0 < f' (a, b) (0, 1)
    · simp [s, h]
    · have hlt := lt_of_le_of_ne (not_lt.mp h) hne; simp [s, h]; linarith
  have hcsf' : ContinuousWithinAt (fun z ↦ s * f' z (0, 1)) u (a, b) :=
    continuousWithinAt_const.mul
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (1 : ℝ))).continuous.comp_continuousOn
        hf'_cont).continuousWithinAt (mem_of_mem_nhds hu_nhds))
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := mem_nhds_prod_iff.mp
    (Filter.inter_mem hu_nhds ((hcsf'.continuousAt hu_nhds).eventually (Ioi_mem_nhds hs_pos)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp hV₀
  set c : ℝ := b - δ₁ / 2 with hc_def
  set d : ℝ := b + δ₁ / 2 with hd_def
  have hcb : c < b := by linarith
  have hbd : b < d := by linarith
  have hIcc_V₀ : Icc c d ⊆ V₀ := fun y hy ↦ hδ₁_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, hδ₁_pos], by linarith [hy.2, hδ₁_pos]⟩
  have hmono : ∀ x ∈ U₀, StrictMonoOn (fun t ↦ s * f (x, t)) (Icc c d) := by
    intro x hxU
    refine strictMonoOn_of_deriv_pos (convex_Icc c d) ?_ ?_
    · refine continuousOn_const.mul fun t ht ↦ ?_
      have hfca : ContinuousAt f (x, t) := (hf_fderiv (x, t) (hUV ⟨hxU, hIcc_V₀ ht⟩).1).continuousAt
      exact (ContinuousAt.comp (g := f) (f := fun y ↦ (x, y)) hfca
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro y hy
      have hxy : (x, y) ∈ U₀ ×ˢ V₀ := ⟨hxU, hIcc_V₀ (interior_subset hy)⟩
      have hpair_xy : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
      have hdy : HasDerivAt (fun t ↦ s * f (x, t)) (s * f' (x, y) (0, 1)) y := by
        simpa using ((hf_fderiv (x, y) (hUV hxy).1).comp_hasDerivAt y hpair_xy).const_mul s
      rw [hdy.deriv]; exact (hUV hxy).2
  have haU : a ∈ U₀ := mem_of_mem_nhds hU₀
  have hfac_neg : s * f (a, c) < 0 := by
    have hlt := hmono a haU ⟨le_rfl, (lt_trans hcb hbd).le⟩ ⟨hcb.le, hbd.le⟩ hcb
    dsimp only at hlt; rwa [hfab, mul_zero] at hlt
  have hfad_pos : 0 < s * f (a, d) := by
    have hlt := hmono a haU ⟨hcb.le, hbd.le⟩ ⟨(lt_trans hcb hbd).le, le_rfl⟩ hbd
    dsimp only at hlt; rwa [hfab, mul_zero] at hlt
  have hca_slice : ∀ y ∈ Icc c d, ContinuousAt (fun x ↦ s * f (x, y)) a := fun y hy ↦
    continuousAt_const.mul (ContinuousAt.comp (g := f) (f := fun x ↦ (x, y))
      (hf_fderiv (a, y) (hUV ⟨haU, hIcc_V₀ hy⟩).1).continuousAt
      (continuousAt_id.prodMk continuousAt_const))
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.mem_nhds_iff.mp
    ((Filter.eventually_mem_set.mpr hU₀).and
      (((hca_slice c ⟨le_rfl, (lt_trans hcb hbd).le⟩).eventually (Iio_mem_nhds hfac_neg)).and
        ((hca_slice d ⟨(lt_trans hcb hbd).le, le_rfl⟩).eventually (Ioi_mem_nhds hfad_pos))))
  let ξ : Fin n → ℝ := fun k ↦ a k - ε₁ / 2
  let η : Fin n → ℝ := fun k ↦ a k + ε₁ / 2
  have hbox_ball : boxRect ξ η ⊆ Metric.ball a ε₁ :=
    boxRect_centered_subset_ball a (half_pos hε₁_pos) (half_lt_self hε₁_pos)
  have hcont_f : ContinuousOn f (boxRect ξ η ×ˢ Icc c d) := fun z hz ↦
    (hf_fderiv z (hUV ⟨(hε₁_ball (hbox_ball hz.1)).1, hIcc_V₀ hz.2⟩).1)
      |>.continuousAt.continuousWithinAt
  refine ⟨ξ, η, c, d, fun k ↦ by dsimp only [ξ, η]; exact ⟨by linarith, by linarith⟩,
    hcb, hbd, hcont_f, ?_⟩
  rw [hasSingleJumpOn_def]
  refine ⟨lt_trans hcb hbd, fun x hx ↦ ?_⟩
  obtain ⟨hxU, hxc_neg, hxd_pos⟩ := hε₁_ball (hbox_ball hx)
  have hcs : ContinuousOn (fun t ↦ s * f (x, t)) (Icc c d) :=
    continuousOn_const.mul
      (hcont_f.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩)
  obtain ⟨y₀, hy₀_Icc, hy₀_zero⟩ := intermediate_value_Icc (lt_trans hcb hbd).le hcs
    ⟨hxc_neg.le, hxd_pos.le⟩
  dsimp only at hy₀_zero
  have hs_ne : s ≠ 0 := by rcases hs_cases with hs | hs <;> norm_num [hs]
  have hy₀_gt_c : c < y₀ := lt_of_le_of_ne hy₀_Icc.1 fun h ↦ by
    rw [h, hy₀_zero] at hxc_neg; exact lt_irrefl 0 hxc_neg
  have hy₀_lt_d : y₀ < d := lt_of_le_of_ne hy₀_Icc.2 fun h ↦ by
    rw [← h, hy₀_zero] at hxd_pos; exact lt_irrefl 0 hxd_pos
  refine ⟨y₀, ⟨hy₀_gt_c, hy₀_lt_d⟩, s, ?_⟩
  rw [isOrientedCrossAt_def]
  refine ⟨hs_cases, fun y hy ↦ ?_, (mul_eq_zero.mp hy₀_zero).resolve_left hs_ne, fun y hy ↦ ?_⟩
  · have hlt := hmono x hxU ⟨hy.1, le_trans hy.2.le hy₀_Icc.2⟩ hy₀_Icc hy.2
    dsimp only at hlt; rwa [hy₀_zero] at hlt
  · have hlt := hmono x hxU hy₀_Icc ⟨le_trans hy₀_Icc.1 hy.1.le, hy.2⟩ hy.1
    dsimp only at hlt; rwa [hy₀_zero] at hlt

end OrientationAndImplicitExistence

/-! ### Heaviside Volume Element Identity and Pointwise Integral Representation -/

section VolumeAndIntegralRepresentation

private theorem integrableOn_heavisideY_prod_of_continuousOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ} {R' : Set (Fin n → ℝ)}
    (hR'_sub : R' ⊆ boxRect ξ η) (hR'_meas : MeasurableSet R')
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d)) :
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) (R' ×ˢ Icc c d) volume := by
  let S : Set ((Fin n → ℝ) × ℝ) := R' ×ˢ Icc c d
  let μ : Measure ((Fin n → ℝ) × ℝ) := volume.restrict S
  have hf_aem : AEMeasurable f μ :=
    ((hf.mono (Set.prod_mono hR'_sub Subset.rfl)).aestronglyMeasurable
      (hR'_meas.prod measurableSet_Icc)).aemeasurable
  have hm_meas : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ if 0 ≤ hf_aem.mk f p then (1 : ℝ) else 0) :=
    Measurable.ite (hf_aem.measurable_mk measurableSet_Ici) measurable_const measurable_const
  have hae_eq : (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) =ᵐ[μ]
      fun p : (Fin n → ℝ) × ℝ ↦ if 0 ≤ hf_aem.mk f p then (1 : ℝ) else 0 := by
    filter_upwards [hf_aem.ae_eq_mk] with p hp
    rw [heavisideY_def, hp]
  have hR'_lt_top : volume R' < ⊤ :=
    lt_of_le_of_lt (measure_mono hR'_sub)
      (by rw [volume_boxRect]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
  have hS_lt_top : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hR'_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt_top⟩
  refine (memLp_top_of_bound (hm_meas.aestronglyMeasurable.congr hae_eq.symm) 1
    (Eventually.of_forall fun p ↦ ?_)).integrable le_top
  rw [Real.norm_eq_abs, abs_of_nonneg (heavisideY_nonneg f p.1 p.2)]
  exact heavisideY_le_one f p.1 p.2

/-- Pointwise Heaviside integral representation and automatic continuity of the implicit function:
if `f` is continuous on `boxRect ξ η × [c, d]` and satisfies `HasOrientedUniqueRootOn`, then any
function `g` solving `g x ∈ [c, d]` and `f (x, g x) = 0` on `boxRect ξ η` is continuous on
`boxRect ξ η` and given pointwise by the Heaviside integral formula. -/
theorem theorem_integral_representation {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η : Fin n → ℝ} {c d : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0) :
    ContinuousOn g (boxRect ξ η) ∧
      ∀ x ∈ boxRect ξ η,
        g x = ((1 + jumpOrientation f ξ η c d) / 2) * d +
          ((1 - jumpOrientation f ξ η c d) / 2) * c -
          jumpOrientation f ξ η c d * ∫ y in Icc c d, heavisideY f x y := by
  obtain ⟨_, hs_const⟩ := lemma_fixing hξη hf hroot
  obtain ⟨hcont_root, _, huniq⟩ := implicitRootFun_spec hξη hf hroot
  have heq : EqOn g (implicitRootFun f c d) (boxRect ξ η) := fun x hx ↦
    huniq x hx (g x) (hg x hx).1 (hg x hx).2
  refine ⟨hcont_root.congr heq, fun x hx ↦ ?_⟩
  rw [heq hx, implicitRootFun_def, hs_const x hx]

/-- Specialization of `theorem_integral_representation` to `HasSingleJumpOn` (Assumption 1). -/
theorem theorem_integral_representation_of_hasSingleJumpOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect ξ η) c d)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0) :
    ContinuousOn g (boxRect ξ η) ∧
      ∀ x ∈ boxRect ξ η,
        g x = ((1 + jumpOrientation f ξ η c d) / 2) * d +
          ((1 - jumpOrientation f ξ η c d) / 2) * c -
          jumpOrientation f ξ η c d * ∫ y in Icc c d, heavisideY f x y :=
  theorem_integral_representation hξη hf hjump.hasOrientedUniqueRootOn hg

/-- General measurable-subset form of the Heaviside volume element identity: under
`HasOrientedUniqueRootOn` and continuity of `f` on `boxRect ξ η × [c, d]`, any function `g`
solving `g x ∈ [c, d]` and `f (x, g x) = 0` on `boxRect ξ η` is automatically integrable and
satisfies the volume-element relation on every measurable subset `R' ⊆ boxRect ξ η`. -/
theorem lemma_sign_measurableSet {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η : Fin n → ℝ} {c d : ℝ} {g : (Fin n → ℝ) → ℝ} {R' : Set (Fin n → ℝ)}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0)
    (hR'_meas : MeasurableSet R') (hR'_sub : R' ⊆ boxRect ξ η) :
    volumeElement f R' c d =
      ((jumpOrientation f ξ η c d + 1) / 2) * volume.real R' * d +
        ((jumpOrientation f ξ η c d - 1) / 2) * volume.real R' * c -
        jumpOrientation f ξ η c d * ∫ x in R', g x := by
  obtain ⟨hg_cont, hg_repre⟩ := theorem_integral_representation hξη hf hroot hg
  obtain ⟨hs_cases, _⟩ := lemma_fixing hξη hf hroot
  have hg_int : IntegrableOn g R' volume :=
    (hg_cont.integrableOn_compact (isCompact_boxRect ξ η)).mono_set hR'_sub
  have hvol_int := integrableOn_heavisideY_prod_of_continuousOn hR'_sub hR'_meas hf
  have hvol_fubini :
      volumeElement f R' c d = ∫ x in R', ∫ y in Icc c d, heavisideY f x y := by
    rw [volumeElement_def, Measure.volume_eq_prod]
    exact setIntegral_prod (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2)
      (by rwa [← Measure.volume_eq_prod])
  have hR'_lt_top : volume R' < ⊤ :=
    lt_of_le_of_lt (measure_mono hR'_sub)
      (by rw [volume_boxRect]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict R') :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hR'_lt_top⟩
  rw [hvol_fubini]
  rcases hs_cases with hs1 | hs_neg1
  · rw [hs1]
    have hinner : EqOn (fun x ↦ ∫ y in Icc c d, heavisideY f x y) (fun x ↦ d - g x) R' := by
      intro x hx; have h := hg_repre x (hR'_sub hx); rw [hs1] at h; linarith
    rw [setIntegral_congr_fun hR'_meas hinner, integral_sub integrableOn_const hg_int,
      setIntegral_const, smul_eq_mul]
    ring
  · rw [hs_neg1]
    have hinner : EqOn (fun x ↦ ∫ y in Icc c d, heavisideY f x y) (fun x ↦ g x - c) R' := by
      intro x hx; have h := hg_repre x (hR'_sub hx); rw [hs_neg1] at h; linarith
    rw [setIntegral_congr_fun hR'_meas hinner, integral_sub hg_int integrableOn_const,
      setIntegral_const, smul_eq_mul]
    ring

/-- Sub-rectangle Heaviside volume element identity under `HasOrientedUniqueRootOn`: for every
sub-rectangle `boxRect ξ' η' ⊆ boxRect ξ η`, `volumeElement f (boxRect ξ' η') c d` is expressed in
terms of `volume.real (boxRect ξ' η')` and `∫ x in boxRect ξ' η', g x`. -/
theorem lemma_sign {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η ξ' η' : Fin n → ℝ} {c d : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0)
    (hsub : boxRect ξ' η' ⊆ boxRect ξ η) :
    volumeElement f (boxRect ξ' η') c d =
      ((jumpOrientation f ξ η c d + 1) / 2) * volume.real (boxRect ξ' η') * d +
        ((jumpOrientation f ξ η c d - 1) / 2) * volume.real (boxRect ξ' η') * c -
        jumpOrientation f ξ η c d * ∫ x in boxRect ξ' η', g x :=
  lemma_sign_measurableSet hξη hf hroot hg (measurableSet_boxRect ξ' η') hsub

/-- Sub-rectangle Heaviside volume element identity under `HasSingleJumpOn` (Assumption 1). -/
theorem lemma_sign_of_hasSingleJumpOn {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η ξ' η' : Fin n → ℝ} {c d : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect ξ η) c d)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0)
    (hsub : boxRect ξ' η' ⊆ boxRect ξ η) :
    volumeElement f (boxRect ξ' η') c d =
      ((jumpOrientation f ξ η c d + 1) / 2) * volume.real (boxRect ξ' η') * d +
        ((jumpOrientation f ξ η c d - 1) / 2) * volume.real (boxRect ξ' η') * c -
        jumpOrientation f ξ η c d * ∫ x in boxRect ξ' η', g x :=
  lemma_sign hξη hf hjump.hasOrientedUniqueRootOn hg hsub

/-- Rectangle independence of the Heaviside integral representation: for any two enclosing
rectangles `boxRect ξ₁ η₁ × [c₁, d₁]` and `boxRect ξ₂ η₂ × [c₂, d₂]` containing the same implicit
branch `g`, the right-hand sides of the Heaviside integral representation coincide on
`boxRect ξ₁ η₁ ∩ boxRect ξ₂ η₂`. -/
theorem integral_representation_indep_of_rect {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ₁ η₁ ξ₂ η₂ : Fin n → ℝ} {c₁ d₁ c₂ d₂ : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hξη₁ : ∀ k, ξ₁ k ≤ η₁ k) (hf₁ : ContinuousOn f (boxRect ξ₁ η₁ ×ˢ Icc c₁ d₁))
    (hroot₁ : HasOrientedUniqueRootOn f (boxRect ξ₁ η₁) c₁ d₁)
    (hg₁ : ∀ x ∈ boxRect ξ₁ η₁, g x ∈ Icc c₁ d₁ ∧ f (x, g x) = 0)
    (hξη₂ : ∀ k, ξ₂ k ≤ η₂ k) (hf₂ : ContinuousOn f (boxRect ξ₂ η₂ ×ˢ Icc c₂ d₂))
    (hroot₂ : HasOrientedUniqueRootOn f (boxRect ξ₂ η₂) c₂ d₂)
    (hg₂ : ∀ x ∈ boxRect ξ₂ η₂, g x ∈ Icc c₂ d₂ ∧ f (x, g x) = 0) :
    ∀ x ∈ boxRect ξ₁ η₁ ∩ boxRect ξ₂ η₂,
      ((1 + jumpOrientation f ξ₁ η₁ c₁ d₁) / 2) * d₁ +
        ((1 - jumpOrientation f ξ₁ η₁ c₁ d₁) / 2) * c₁ -
        jumpOrientation f ξ₁ η₁ c₁ d₁ * ∫ y in Icc c₁ d₁, heavisideY f x y =
      ((1 + jumpOrientation f ξ₂ η₂ c₂ d₂) / 2) * d₂ +
        ((1 - jumpOrientation f ξ₂ η₂ c₂ d₂) / 2) * c₂ -
        jumpOrientation f ξ₂ η₂ c₂ d₂ * ∫ y in Icc c₂ d₂, heavisideY f x y := by
  intro x ⟨hx₁, hx₂⟩
  exact ((theorem_integral_representation hξη₁ hf₁ hroot₁ hg₁).2 x hx₁).symm.trans
    ((theorem_integral_representation hξη₂ hf₂ hroot₂ hg₂).2 x hx₂)

end VolumeAndIntegralRepresentation

/-! ### Unit-Circle and Singular-Quartic Examples and Boundary/Origin Counterexamples -/

section Examples21

private theorem branch_representation_of_cross {f : (Fin 1 → ℝ) × ℝ → ℝ}
    {c d s : ℝ} {g : (Fin 1 → ℝ) → ℝ} (hcd : c < d)
    (hf : ContinuousOn f (boxRect ![-1] ![1] ×ˢ Icc c d))
    (hcross : ∀ x : Fin 1 → ℝ, |x 0| ≤ 1 → g x ∈ Icc c d ∧ IsOrientedCrossAt f c d x s (g x)) :
    HasOrientedUniqueRootOn f (boxRect ![-1] ![1]) c d ∧
      jumpOrientation f ![-1] ![1] c d = s ∧
      ∀ x ∈ boxRect ![-1] ![1],
        g x ∈ Icc c d ∧ f (x, g x) = 0 ∧ (∀ y ∈ Icc c d, f (x, y) = 0 → y = g x) ∧
          g x = ((1 + s) / 2) * d + ((1 - s) / 2) * c - s * ∫ y in Icc c d, heavisideY f x y := by
  have hx_abs : ∀ x ∈ boxRect (![-1] : Fin 1 → ℝ) ![1], |x 0| ≤ 1 := fun x hx ↦ by
    rw [mem_boxRect] at hx; simpa [abs_le] using hx 0
  have hroot : HasOrientedUniqueRootOn f (boxRect ![-1] ![1]) c d := by
    rw [hasOrientedUniqueRootOn_def]
    exact ⟨hcd, fun x hx ↦ ⟨g x, (hcross x (hx_abs x hx)).1, s, (hcross x (hx_abs x hx)).2⟩⟩
  have hξη : ∀ k : Fin 1, (![-1] : Fin 1 → ℝ) k ≤ (![1] : Fin 1 → ℝ) k := fun k ↦ by
    fin_cases k; norm_num
  have hξ_abs : |(![-1] : Fin 1 → ℝ) 0| ≤ 1 := hx_abs ![-1] (left_mem_boxRect hξη)
  have horient : jumpOrientation f ![-1] ![1] c d = s := by
    rw [jumpOrientation_def]
    exact pointwiseJumpSign_eq_of_isOrientedCrossAt hcd (hcross ![-1] hξ_abs).1
      (hcross ![-1] hξ_abs).2
  have hg : ∀ x ∈ boxRect (![-1] : Fin 1 → ℝ) ![1], g x ∈ Icc c d ∧ f (x, g x) = 0 := fun x hx ↦
    ⟨(hcross x (hx_abs x hx)).1,
      (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp (hcross x (hx_abs x hx)).2).2.2.1⟩
  have hrep := (theorem_integral_representation hξη hf hroot hg).2
  refine ⟨hroot, horient, fun x hx ↦ ⟨(hg x hx).1, (hg x hx).2,
    fun y hy hfy ↦ eq_of_isOrientedCrossAt_and_zero (hcross x (hx_abs x hx)).2 hy hfy, ?_⟩⟩
  have h := hrep x hx; rwa [horient] at h

/-- Defining function `f(x, y) = x^2 + y^2 - 1` for the unit-circle implicit branch. -/
def ex21Circle (p : (Fin 1 → ℝ) × ℝ) : ℝ :=
  (p.1 0) ^ 2 + p.2 ^ 2 - 1

theorem ex21Circle_def (p : (Fin 1 → ℝ) × ℝ) :
    ex21Circle p = (p.1 0) ^ 2 + p.2 ^ 2 - 1 :=
  rfl

@[simp, grind =]
theorem ex21Circle_apply (x : Fin 1 → ℝ) (y : ℝ) :
    ex21Circle (x, y) = (x 0) ^ 2 + y ^ 2 - 1 :=
  rfl

/-- Verification of the base point `ex21Circle (![0], 1) = 0` and vertical derivative
`∂_y ex21Circle (![0], 1) = 2`. -/
theorem ex21Circle_base_and_deriv :
    ex21Circle (![0], 1) = 0 ∧ deriv (fun y ↦ ex21Circle (![0], y)) 1 = 2 := by
  refine ⟨by norm_num [ex21Circle], ?_⟩
  have heq : (fun y : ℝ ↦ ex21Circle (![0], y)) = fun y : ℝ ↦ y ^ 2 - 1 := by
    ext y; simp [ex21Circle]
  rw [heq, ((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).deriv]
  norm_num

/-- At the boundary endpoint `x = ![1] ∈ boxRect ![-1] ![1]`, `signY ex21Circle ![1]` is
identically `1` on `[0, 2]` and therefore continuous on `[0, 2]` with zero jump discontinuities. -/
theorem ex21Circle_signY_const_at_one :
    (![1] : Fin 1 → ℝ) ∈ boxRect ![-1] ![1] ∧
      (∀ y ∈ Icc (0 : ℝ) 2, signY ex21Circle ![1] y = 1) ∧
      ContinuousOn (signY ex21Circle ![1]) (Icc 0 2) := by
  have hmem : (![1] : Fin 1 → ℝ) ∈ boxRect ![-1] ![1] := by
    rw [mem_boxRect]; intro k; fin_cases k; norm_num
  have hconst : ∀ y : ℝ, signY ex21Circle ![1] y = 1 := fun y ↦
    signY_of_nonneg (by simp only [ex21Circle_apply, Matrix.cons_val_zero]; nlinarith [sq_nonneg y])
  exact ⟨hmem, fun y _ ↦ hconst y, continuousOn_const.congr fun y _ ↦ hconst y⟩

/-- `ex21Circle` does not satisfy `HasSingleJumpOn` on the full closed rectangle
`[-1, 1] × [0, 2]`, because at `x = ![1]` its unique root `y = 0` lies on the boundary of `[0, 2]`
and `signY ex21Circle ![1]` has no jump discontinuity on `[0, 2]`. -/
theorem ex21Circle_not_hasSingleJumpOn :
    ¬ HasSingleJumpOn ex21Circle (boxRect ![-1] ![1]) 0 2 := by
  intro hjump
  rw [hasSingleJumpOn_def] at hjump
  obtain ⟨y₀, hy₀, _, hcross⟩ := hjump.2 ![1] ex21Circle_signY_const_at_one.1
  exact hcross.not_continuousWithinAt_signY hy₀
    (ex21Circle_signY_const_at_one.2.2 y₀ (Ioo_subset_Icc_self hy₀))

private theorem ex21Circle_cross_on_unit {x : Fin 1 → ℝ} (hx : |x 0| ≤ 1) :
    Real.sqrt (1 - (x 0) ^ 2) ∈ Icc (0 : ℝ) 2 ∧
      IsOrientedCrossAt ex21Circle 0 2 x 1 (Real.sqrt (1 - (x 0) ^ 2)) := by
  have hx2 : (x 0) ^ 2 ≤ 1 := by cases abs_le.mp hx; nlinarith
  let y₀ := Real.sqrt (1 - (x 0) ^ 2)
  have hy₀_nn : 0 ≤ y₀ := Real.sqrt_nonneg _
  have hy₀_le : y₀ ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (x 0)])
  have hy₀_sq : y₀ ^ 2 = 1 - (x 0) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx2)
  refine ⟨⟨hy₀_nn, by linarith⟩, ?_⟩
  rw [isOrientedCrossAt_def]
  refine ⟨Or.inl rfl, fun y hy ↦ ?_, ?_, fun y hy ↦ ?_⟩
  · simp only [ex21Circle_apply, one_mul]
    have hlt : y ^ 2 < y₀ ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hy.1, abs_of_nonneg hy₀_nn]; exact hy.2)
    linarith
  · simp only [ex21Circle_apply]; linarith
  · simp only [ex21Circle_apply, one_mul]
    have hgt : y₀ ^ 2 < y ^ 2 := sq_lt_sq.mpr
      (by rw [abs_of_nonneg hy₀_nn, abs_of_nonneg (le_trans hy₀_nn hy.1.le)]; exact hy.1)
    linarith

/-- On the full rectangle `[-1, 1] × [0, 2]`, `ex21Circle` satisfies the boundary-inclusive
condition `HasOrientedUniqueRootOn` with orientation `1` and gives the Heaviside integral
representation of `Real.sqrt (1 - (x 0) ^ 2)` for all `x ∈ boxRect ![-1] ![1]`. -/
theorem ex21Circle_hasOrientedUniqueRootOn :
    HasOrientedUniqueRootOn ex21Circle (boxRect ![-1] ![1]) 0 2 ∧
      jumpOrientation ex21Circle ![-1] ![1] 0 2 = 1 ∧
      ∀ x ∈ boxRect ![-1] ![1],
        Real.sqrt (1 - (x 0) ^ 2) ∈ Icc 0 2 ∧
          ex21Circle (x, Real.sqrt (1 - (x 0) ^ 2)) = 0 ∧
          Real.sqrt (1 - (x 0) ^ 2) = 2 - ∫ y in Icc 0 2, heavisideY ex21Circle x y := by
  have hcont : ContinuousOn ex21Circle (boxRect ![-1] ![1] ×ˢ Icc 0 2) := by
    unfold ex21Circle; fun_prop
  obtain ⟨hroot, hor, hbranch⟩ := branch_representation_of_cross (by norm_num) hcont
    (fun _ hx ↦ ex21Circle_cross_on_unit hx)
  refine ⟨hroot, hor, fun x hx ↦ ?_⟩
  obtain ⟨hm, hz, _, hrep⟩ := hbranch x hx
  exact ⟨hm, hz, by linarith⟩

/-- On every strictly smaller symmetric interval `[-r, r] × [0, 2]` with `r ∈ (0, 1)`,
`ex21Circle` satisfies `HasSingleJumpOn` with orientation `1`. -/
theorem ex21Circle_hasSingleJumpOn {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasSingleJumpOn ex21Circle (boxRect ![-r] ![r]) 0 2 ∧
      jumpOrientation ex21Circle ![-r] ![r] 0 2 = 1 := by
  have hx_lt : ∀ x ∈ boxRect (![-r] : Fin 1 → ℝ) ![r], |x 0| < 1 := fun x hx ↦ by
    rw [mem_boxRect] at hx; exact lt_of_le_of_lt (abs_le.mpr (by simpa using hx 0)) hr.2
  refine ⟨?_, ?_⟩
  · rw [hasSingleJumpOn_def]
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    have hlt := hx_lt x hx
    have hx2 : (x 0) ^ 2 < 1 := by cases abs_lt.mp hlt; nlinarith
    have hpos : 0 < Real.sqrt (1 - (x 0) ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hx2)
    have hle1 : Real.sqrt (1 - (x 0) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (x 0)])
    exact ⟨Real.sqrt (1 - (x 0) ^ 2), ⟨hpos, by linarith⟩, 1, (ex21Circle_cross_on_unit hlt.le).2⟩
  · rw [jumpOrientation_def]
    have hξ : (![-r] : Fin 1 → ℝ) ∈ boxRect ![-r] ![r] :=
      left_mem_boxRect fun k ↦ by fin_cases k; simp; linarith [hr.1]
    have hlt := hx_lt ![-r] hξ
    exact pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (ex21Circle_cross_on_unit hlt.le).1 (ex21Circle_cross_on_unit hlt.le).2

/-- Defining function `f(x, y) = y^2 - x^4` for the singular quartic implicit branches. -/
def ex21Quartic (p : (Fin 1 → ℝ) × ℝ) : ℝ :=
  p.2 ^ 2 - (p.1 0) ^ 4

theorem ex21Quartic_def (p : (Fin 1 → ℝ) × ℝ) :
    ex21Quartic p = p.2 ^ 2 - (p.1 0) ^ 4 :=
  rfl

@[simp, grind =]
theorem ex21Quartic_apply (x : Fin 1 → ℝ) (y : ℝ) :
    ex21Quartic (x, y) = y ^ 2 - (x 0) ^ 4 :=
  rfl

/-- At the origin `(![0], 0)`, both `ex21Quartic` and its vertical partial derivative vanish. -/
theorem ex21Quartic_origin_and_deriv :
    ex21Quartic (![0], 0) = 0 ∧ deriv (fun y ↦ ex21Quartic (![0], y)) 0 = 0 := by
  refine ⟨by norm_num [ex21Quartic], ?_⟩
  have heq : (fun y : ℝ ↦ ex21Quartic (![0], y)) = fun y : ℝ ↦ y ^ 2 := by
    ext y; simp [ex21Quartic]
  rw [heq, (hasDerivAt_pow 2 (0 : ℝ)).deriv]
  norm_num

/-- At the singular origin fiber `x = ![0] ∈ boxRect ![-1] ![1]`, `signY ex21Quartic ![0]` equals
`1` everywhere on `ℝ` and is therefore continuous on both `[0, 1]` and `[-1, 0]`. -/
theorem ex21Quartic_signY_const_at_zero :
    (![0] : Fin 1 → ℝ) ∈ boxRect ![-1] ![1] ∧
      (∀ y : ℝ, signY ex21Quartic ![0] y = 1) ∧
      ContinuousOn (signY ex21Quartic ![0]) (Icc 0 1) ∧
      ContinuousOn (signY ex21Quartic ![0]) (Icc (-1) 0) := by
  have hmem : (![0] : Fin 1 → ℝ) ∈ boxRect ![-1] ![1] := by
    rw [mem_boxRect]; intro k; fin_cases k; norm_num
  have hconst : ∀ y : ℝ, signY ex21Quartic ![0] y = 1 := fun y ↦
    signY_of_nonneg
      (by simp only [ex21Quartic_apply, Matrix.cons_val_zero]; nlinarith [sq_nonneg y])
  exact ⟨hmem, hconst, continuousOn_const.congr fun y _ ↦ hconst y,
    continuousOn_const.congr fun y _ ↦ hconst y⟩

/-- Because `signY ex21Quartic ![0]` is constant `1` on `ℝ`, `ex21Quartic` does not satisfy
`HasSingleJumpOn` on either `[-1, 1] × [0, 1]` or `[-1, 1] × [-1, 0]`. -/
theorem ex21Quartic_not_hasSingleJumpOn :
    ¬ HasSingleJumpOn ex21Quartic (boxRect ![-1] ![1]) 0 1 ∧
      ¬ HasSingleJumpOn ex21Quartic (boxRect ![-1] ![1]) (-1) 0 := by
  obtain ⟨h0, _, hcu, hcl⟩ := ex21Quartic_signY_const_at_zero
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨y₀, hy₀, _, hc⟩ := (hasSingleJumpOn_def _ _ _ _ |>.mp hj).2 ![0] h0
    exact hc.not_continuousWithinAt_signY hy₀ (hcu y₀ (Ioo_subset_Icc_self hy₀))
  · obtain ⟨y₀, hy₀, _, hc⟩ := (hasSingleJumpOn_def _ _ _ _ |>.mp hj).2 ![0] h0
    exact hc.not_continuousWithinAt_signY hy₀ (hcl y₀ (Ioo_subset_Icc_self hy₀))

/-- On any vertical interval `[c, d]` containing `0` in its interior (`c < 0 < d`), `ex21Quartic`
does not satisfy `HasOrientedUniqueRootOn` on `boxRect ![-1] ![1]`, since `f(0, y) = y^2 > 0` has
the same sign on `[c, 0)` and `(0, d]`. -/
theorem ex21Quartic_not_hasOrientedUniqueRootOn_of_neg_pos {c d : ℝ} (hc : c < 0) (hd : 0 < d) :
    ¬ HasOrientedUniqueRootOn ex21Quartic (boxRect ![-1] ![1]) c d := by
  intro hroot
  obtain ⟨y₀, _, s, hcross⟩ :=
    (hasOrientedUniqueRootOn_def _ _ _ _ |>.mp hroot).2 ![0] ex21Quartic_signY_const_at_zero.1
  rw [isOrientedCrossAt_def] at hcross
  have hy₀ : y₀ = 0 := by
    have h0 := hcross.2.2.1; simp only [ex21Quartic_apply, Matrix.cons_val_zero] at h0; nlinarith
  subst hy₀
  have hleft := hcross.2.1 c ⟨le_rfl, hc⟩
  have hright := hcross.2.2.2 d ⟨hd, le_rfl⟩
  simp only [ex21Quartic_apply, Matrix.cons_val_zero] at hleft hright
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc.ne
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd.ne'
  rcases hcross.1 with rfl | rfl <;> nlinarith

private theorem ex21Quartic_cross_upper {x : Fin 1 → ℝ} (hx : |x 0| ≤ 1) :
    (x 0) ^ 2 ∈ Icc (0 : ℝ) 1 ∧ IsOrientedCrossAt ex21Quartic 0 1 x 1 ((x 0) ^ 2) := by
  have hx2_le : (x 0) ^ 2 ≤ 1 := by cases abs_le.mp hx; nlinarith
  have hx2_nn : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
  refine ⟨⟨hx2_nn, hx2_le⟩, ?_⟩
  rw [isOrientedCrossAt_def]
  refine ⟨Or.inl rfl, fun y hy ↦ ?_, by simp [ex21Quartic]; ring, fun y hy ↦ ?_⟩
  · simp only [ex21Quartic_apply, one_mul]
    have hlt : y ^ 2 < ((x 0) ^ 2) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hy.1, abs_of_nonneg hx2_nn]; exact hy.2)
    linarith
  · simp only [ex21Quartic_apply, one_mul]
    have hgt : ((x 0) ^ 2) ^ 2 < y ^ 2 := sq_lt_sq.mpr
      (by rw [abs_of_nonneg hx2_nn, abs_of_nonneg (le_trans hx2_nn hy.1.le)]; exact hy.1)
    linarith

private theorem ex21Quartic_cross_lower {x : Fin 1 → ℝ} (hx : |x 0| ≤ 1) :
    -(x 0) ^ 2 ∈ Icc (-1 : ℝ) 0 ∧ IsOrientedCrossAt ex21Quartic (-1) 0 x (-1) (-(x 0) ^ 2) := by
  have hx2_le : (x 0) ^ 2 ≤ 1 := by cases abs_le.mp hx; nlinarith
  have hx2_nn : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [isOrientedCrossAt_def]
  refine ⟨Or.inr rfl, fun y hy ↦ ?_, by simp [ex21Quartic]; ring, fun y hy ↦ ?_⟩
  · simp only [ex21Quartic_apply]
    have hy_neg : y < 0 := lt_of_lt_of_le hy.2 (by linarith)
    have hgt : ((x 0) ^ 2) ^ 2 < y ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hx2_nn, abs_of_neg hy_neg]; linarith [hy.2])
    linarith
  · simp only [ex21Quartic_apply]
    have hlt : y ^ 2 < ((x 0) ^ 2) ^ 2 := sq_lt_sq.mpr
      (by rw [abs_of_nonpos hy.2, abs_of_nonneg hx2_nn]; linarith [hy.1])
    linarith

private theorem ex21Quartic_hasSingleJumpOn_of_abs_bounds {a b : ℝ} (hab : a ≤ b)
    (habs : ∀ x ∈ boxRect (![a] : Fin 1 → ℝ) ![b], 0 < |x 0| ∧ |x 0| < 1) :
    (HasSingleJumpOn ex21Quartic (boxRect ![a] ![b]) 0 1 ∧
      jumpOrientation ex21Quartic ![a] ![b] 0 1 = 1) ∧
    (HasSingleJumpOn ex21Quartic (boxRect ![a] ![b]) (-1) 0 ∧
      jumpOrientation ex21Quartic ![a] ![b] (-1) 0 = -1) := by
  have hξ : (![a] : Fin 1 → ℝ) ∈ boxRect ![a] ![b] :=
    left_mem_boxRect fun k ↦ by fin_cases k; exact hab
  have hlt_ξ := (habs ![a] hξ).2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hasSingleJumpOn_def]
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    obtain ⟨hpos, hlt⟩ := habs x hx
    have hx2_pos : 0 < (x 0) ^ 2 := sq_pos_iff.mpr (abs_pos.mp hpos)
    have hx2_lt : (x 0) ^ 2 < 1 := by cases abs_lt.mp hlt; nlinarith
    exact ⟨(x 0) ^ 2, ⟨hx2_pos, hx2_lt⟩, 1, (ex21Quartic_cross_upper hlt.le).2⟩
  · rw [jumpOrientation_def]
    exact pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (ex21Quartic_cross_upper hlt_ξ.le).1 (ex21Quartic_cross_upper hlt_ξ.le).2
  · rw [hasSingleJumpOn_def]
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    obtain ⟨hpos, hlt⟩ := habs x hx
    have hx2_pos : 0 < (x 0) ^ 2 := sq_pos_iff.mpr (abs_pos.mp hpos)
    have hx2_lt : (x 0) ^ 2 < 1 := by cases abs_lt.mp hlt; nlinarith
    exact ⟨-(x 0) ^ 2, ⟨by linarith, by linarith⟩, -1, (ex21Quartic_cross_lower hlt.le).2⟩
  · rw [jumpOrientation_def]
    exact pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (ex21Quartic_cross_lower hlt_ξ.le).1 (ex21Quartic_cross_lower hlt_ξ.le).2

/-- On any compact interval `[a, b] ⊂ (0, 1)`, `ex21Quartic` satisfies `HasSingleJumpOn` on both
`[a, b] × [0, 1]` (with orientation `1` and root `x^2`) and `[a, b] × [-1, 0]` (with orientation
`-1` and root `-x^2`). -/
theorem ex21Quartic_hasSingleJumpOn_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (HasSingleJumpOn ex21Quartic (boxRect ![a] ![b]) 0 1 ∧
      jumpOrientation ex21Quartic ![a] ![b] 0 1 = 1) ∧
    (HasSingleJumpOn ex21Quartic (boxRect ![a] ![b]) (-1) 0 ∧
      jumpOrientation ex21Quartic ![a] ![b] (-1) 0 = -1) := by
  refine ex21Quartic_hasSingleJumpOn_of_abs_bounds hab fun x hx ↦ ?_
  rw [mem_boxRect] at hx
  have hx0 := hx 0; simp only [Matrix.cons_val_zero] at hx0
  rw [abs_of_pos (lt_of_lt_of_le ha hx0.1)]
  exact ⟨lt_of_lt_of_le ha hx0.1, lt_of_le_of_lt hx0.2 hb⟩

/-- On any compact interval `[a, b] ⊂ (-1, 0)`, `ex21Quartic` satisfies `HasSingleJumpOn` on both
`[a, b] × [0, 1]` (with orientation `1` and root `x^2`) and `[a, b] × [-1, 0]` (with orientation
`-1` and root `-x^2`). -/
theorem ex21Quartic_hasSingleJumpOn_neg {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 0) :
    (HasSingleJumpOn ex21Quartic (boxRect ![a] ![b]) 0 1 ∧
      jumpOrientation ex21Quartic ![a] ![b] 0 1 = 1) ∧
    (HasSingleJumpOn ex21Quartic (boxRect ![a] ![b]) (-1) 0 ∧
      jumpOrientation ex21Quartic ![a] ![b] (-1) 0 = -1) := by
  refine ex21Quartic_hasSingleJumpOn_of_abs_bounds hab fun x hx ↦ ?_
  rw [mem_boxRect] at hx
  have hx0 := hx 0; simp only [Matrix.cons_val_zero] at hx0
  rw [abs_of_neg (lt_of_le_of_lt hx0.2 hb)]
  exact ⟨by linarith, by linarith⟩

/-- Global upper-branch theorem on `[-1, 1] × [0, 1]`: `ex21Quartic` satisfies
`HasOrientedUniqueRootOn` with orientation `1`, and `(x 0) ^ 2` is the unique root in `[0, 1]`
and satisfies `(x 0) ^ 2 = 1 - ∫ y in Icc 0 1, heavisideY ex21Quartic x y` for every
`x ∈ boxRect ![-1] ![1]`. -/
theorem ex21Quartic_upper_branch_representation :
    HasOrientedUniqueRootOn ex21Quartic (boxRect ![-1] ![1]) 0 1 ∧
      jumpOrientation ex21Quartic ![-1] ![1] 0 1 = 1 ∧
      ∀ x ∈ boxRect ![-1] ![1],
        (x 0) ^ 2 ∈ Icc 0 1 ∧
          ex21Quartic (x, (x 0) ^ 2) = 0 ∧
          (∀ y ∈ Icc 0 1, ex21Quartic (x, y) = 0 → y = (x 0) ^ 2) ∧
          (x 0) ^ 2 = 1 - ∫ y in Icc 0 1, heavisideY ex21Quartic x y := by
  have hcont : ContinuousOn ex21Quartic (boxRect ![-1] ![1] ×ˢ Icc 0 1) := by
    unfold ex21Quartic; fun_prop
  obtain ⟨hroot, hor, hbranch⟩ := branch_representation_of_cross (by norm_num) hcont
    (fun _ hx ↦ ex21Quartic_cross_upper hx)
  refine ⟨hroot, hor, fun x hx ↦ ?_⟩
  obtain ⟨hm, hz, hu, hrep⟩ := hbranch x hx
  exact ⟨hm, hz, hu, by linarith⟩

/-- Global lower-branch theorem on `[-1, 1] × [-1, 0]`: `ex21Quartic` satisfies
`HasOrientedUniqueRootOn` with orientation `-1`, and `-(x 0) ^ 2` is the unique root in `[-1, 0]`
and satisfies `-(x 0) ^ 2 = -1 + ∫ y in Icc (-1) 0, heavisideY ex21Quartic x y` for every
`x ∈ boxRect ![-1] ![1]`. -/
theorem ex21Quartic_lower_branch_representation :
    HasOrientedUniqueRootOn ex21Quartic (boxRect ![-1] ![1]) (-1) 0 ∧
      jumpOrientation ex21Quartic ![-1] ![1] (-1) 0 = -1 ∧
      ∀ x ∈ boxRect ![-1] ![1],
        -(x 0) ^ 2 ∈ Icc (-1) 0 ∧
          ex21Quartic (x, -(x 0) ^ 2) = 0 ∧
          (∀ y ∈ Icc (-1) 0, ex21Quartic (x, y) = 0 → y = -(x 0) ^ 2) ∧
          -(x 0) ^ 2 = -1 + ∫ y in Icc (-1) 0, heavisideY ex21Quartic x y := by
  have hcont : ContinuousOn ex21Quartic (boxRect ![-1] ![1] ×ˢ Icc (-1) 0) := by
    unfold ex21Quartic; fun_prop
  obtain ⟨hroot, hor, hbranch⟩ := branch_representation_of_cross (by norm_num) hcont
    (fun _ hx ↦ ex21Quartic_cross_lower hx)
  refine ⟨hroot, hor, fun x hx ↦ ?_⟩
  obtain ⟨hm, hz, hu, hrep⟩ := hbranch x hx
  exact ⟨hm, hz, hu, by linarith⟩

end Examples21

end Papers.arxiv_2207_04605
