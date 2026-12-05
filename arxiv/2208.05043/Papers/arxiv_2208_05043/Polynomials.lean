module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quinn T. Kolt, Steven J. Kilner, David L.
   Farnsworth, "A table of Legendre-transformation pairs with methodologies for construction,
   authentication, and approximation of pairs", arXiv:2208.05043 (v1),
   https://arxiv.org/abs/2208.05043. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2208_05043.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Approximating Polynomials, Clairaut's Equation, and Alternative Dual Spaces

This module formalizes Sections 6 and 7 of Quinn T. Kolt, Steven J. Kilner, and David L.
Farnsworth, *"A table of Legendre-transformation pairs with methodologies for construction,
authentication, and approximation of pairs"* (`arXiv:2208.05043v1`).

When a Legendre-transformation pair `(f, g)` cannot be expressed in elementary closed form, Taylor
polynomials approximating `g` near `m₀ = deriv f x₀` can be computed directly from derivatives of
`f` at `x₀` whenever `iteratedDeriv 2 f x₀ ≠ 0`. Dividing consecutive `x`-derivatives by
`iteratedDeriv 2 f` yields a recursive operator `legendreJetDeriv` whose values agree with all
higher derivatives of `g` at `deriv f x₀` up to the smoothness order of `f`. This machinery is
illustrated on the transcendental product `x ↦ x * sin x` around `x₀ = 0`, producing the degree-4
Taylor polynomial `m ^ 2 / 4 + m ^ 4 / 96`.

Section 7 connects differentiable Legendre pairs to Clairaut's first-order differential equation
`y = x * y' + h(y')` (relating the general linear family of tangent lines to the singular Legendre
envelope and the definite integration-by-parts identity) and compares the `(m, d)`-representation
against the `(m, b)` slope-intercept transform and the `(u, v)` polar-reciprocal line coordinates
`u * x + v * y = 1`.

## Main declarations

* `LegendreTransform.IsLegendrePairOn.contDiffOn_dual`,
  `LegendreTransform.IsLegendrePairOn.contDiffAt_dual` — transfer of `C^(n + 1)` regularity from
  `f` to its Legendre dual `g` under nonvanishing second derivative.
* `LegendreTransform.IsLegendrePairOn.iteratedDeriv_succ_dual_eq` — higher-derivative chain-rule
  recursion `iteratedDeriv (n + 1) g (deriv f x) = (iteratedDeriv 2 f x)⁻¹ *
  deriv (fun t ↦ iteratedDeriv n g (deriv f t)) x`.
* `LegendreTransform.legendreJetDeriv`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_dual_eq_legendreJetDeriv`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_three_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_four_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_five_dual_eq` — purely primal recursive jet
  operator and closed-form expressions for the third, fourth, and fifth derivatives of `g` at
  `deriv f x₀`.
* `LegendreTransform.IsLegendrePairOn.taylorWithinEval_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.taylor_dual_isLittleO` — representation of the degree-`n`
  Taylor polynomial of `g` at `deriv f x₀` in terms of `legendreJetDeriv` together with its Peano
  asymptotic remainder bound.
* `LegendreTransform.hasSum_mul_sin`,
  `LegendreTransform.iteratedDeriv_odd_mul_sin_zero`,
  `LegendreTransform.iteratedDeriv_even_mul_sin_zero`,
  `LegendreTransform.isLegendrePairOn_mul_sin_Ioo`,
  `LegendreTransform.taylorWithinEval_four_legendreTransformOn_mul_sin` — power series, derivatives
  at `0`, local Legendre-pair structure on `(-π / 4, π / 4)`, and degree-4 Taylor polynomial
  `m ^ 2 / 4 + m ^ 4 / 96` for `x ↦ x * sin x`.
* `LegendreTransform.IsClairautSolutionOn`,
  `LegendreTransform.isClairautSolutionOn_linear`,
  `LegendreTransform.IsLegendrePairOn.isClairautSolutionOn_neg`,
  `LegendreTransform.IsLegendrePairOn.isClairautSolutionOn_of_neg_primal`,
  `LegendreTransform.IsLegendrePairOn.clairaut_linear_eq_tangentLine`,
  `LegendreTransform.IsLegendrePairOn.integral_deriv_eq_sub_integral_deriv_dual` — Clairaut's
  differential equation, general linear tangent-line solutions, singular Legendre solutions, and
  integration-by-parts duality.
* `LegendreTransform.legendreBIntercept`,
  `LegendreTransform.IsLegendrePairOn.legendreBIntercept_legendreBIntercept`,
  `LegendreTransform.legendreBIntercept_twice_quad_add_id_ne`,
  `LegendreTransform.uvLine_iff_slopeIntercept_d_of_ne_zero`,
  `LegendreTransform.not_exists_uvLine_iff_origin_line` — `(m, b)`-space intercept transform,
  loss of involutivity on asymmetric functions, `(u, v)`-space polar-reciprocal line conversion,
  and non-representability of lines through the origin.

## Source correspondence

* Section 6, higher-derivative recursion and Taylor approximation:
  `LegendreTransform.IsLegendrePairOn.contDiffOn_dual`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_succ_dual_eq`,
  `LegendreTransform.legendreJetDeriv`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_dual_eq_legendreJetDeriv`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_two_dual_eq_one_div`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_three_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_four_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.iteratedDeriv_five_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.taylorWithinEval_dual_eq`,
  `LegendreTransform.IsLegendrePairOn.taylor_dual_isLittleO`.
* Section 6, worked example `y = x sin x` around `x = 0`:
  `LegendreTransform.hasSum_mul_sin`,
  `LegendreTransform.iteratedDeriv_odd_mul_sin_zero`,
  `LegendreTransform.iteratedDeriv_even_mul_sin_zero`,
  `LegendreTransform.isLegendrePairOn_mul_sin_Ioo`,
  `LegendreTransform.legendreTransformOn_mul_sin_jets_zero`,
  `LegendreTransform.taylorWithinEval_four_legendreTransformOn_mul_sin`,
  `LegendreTransform.taylor_four_legendreTransformOn_mul_sin_isLittleO`.
* Section 7, Clairaut's equation `\eqref{clair}` and integration by parts:
  `LegendreTransform.IsClairautSolutionOn`,
  `LegendreTransform.isClairautSolutionOn_linear`,
  `LegendreTransform.IsLegendrePairOn.isClairautSolutionOn_neg`,
  `LegendreTransform.IsLegendrePairOn.isClairautSolutionOn_of_neg_primal`,
  `LegendreTransform.IsClairautSolutionOn.isLegendrePairOn_neg`,
  `LegendreTransform.IsLegendrePairOn.clairaut_linear_eq_tangentLine`,
  `LegendreTransform.IsLegendrePairOn.integral_deriv_eq_sub_integral_deriv_dual`.
* Section 7, `(m, b)`-space and `(u, v)`-space `\eqref{uv}`:
  `LegendreTransform.legendreBIntercept`,
  `LegendreTransform.IsLegendrePairOn.legendreBIntercept_eq_neg`,
  `LegendreTransform.IsLegendrePairOn.legendreBIntercept_legendreBIntercept`,
  `LegendreTransform.legendreBIntercept_twice_quad_add_id`,
  `LegendreTransform.legendreBIntercept_twice_quad_add_id_ne`,
  `LegendreTransform.uvLine_iff_slopeIntercept_b_of_ne_zero`,
  `LegendreTransform.uvLine_iff_slopeIntercept_d_of_ne_zero`,
  `LegendreTransform.uvLine_not_iff_slopeIntercept_pos_inv`,
  `LegendreTransform.not_exists_uvLine_iff_origin_line`,
  `LegendreTransform.not_exists_mdLine_iff_vertical_line`.

## Formalization Notes

Formalization note on a sign convention slip in `arXiv:2208.05043v1` Section 7:
* In the final paragraph of Section 7, converting equation `\eqref{uv}` (`u x + v y = 1`) to the
  paper's `(m, d)`-space convention `y = m x - d` is written with `m = -u / v` and `d = 1 / v`.
  Solving `u x + v y = 1` for `y` when `v ≠ 0` gives `y = (-u / v) x + 1 / v`, so `1 / v` is the
  `y`-intercept `b` in `y = m x + b`, whereas the negated intercept in `y = m x - d` satisfies
  `d = -1 / v` (inversely `u = m / d` and `v = -1 / d` for `d ≠ 0`). Both the `(m, b)` identity
  `b = 1 / v`, the repaired `(m, d)` identity `d = -1 / v`, and the non-equivalence of `d = 1 / v`
  for every `v ≠ 0` (`uvLine_not_iff_slopeIntercept_pos_inv`) are formalized below.
-/

public section

noncomputable section

open scoped ContDiff Topology
open Filter

namespace Papers.arxiv_2208_05043.LegendreTransform

/-! ### Section 6: Smoothness transfer and higher-derivative recursion -/

private lemma iteratedDeriv_two_eq_deriv_deriv (φ : ℝ → ℝ) :
    iteratedDeriv 2 φ = deriv (deriv φ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma continuousAt_iteratedDeriv_of_contDiffAt {φ : ℝ → ℝ} {k n : ℕ} {x : ℝ}
    (hφ : ContDiffAt ℝ (n : ℕ) φ x) (hk : k ≤ n) :
    ContinuousAt (iteratedDeriv k φ) x := by
  have hle : (k : ℕ∞ω) ≤ (n : ℕ) := by exact_mod_cast hk
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
    (hφ.continuousAt_iteratedFDeriv hle)

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {φ : ℝ → ℝ} (k : ℕ) {n : ℕ} {x : ℝ}
    (hφ : ContDiffAt ℝ (n : ℕ) φ x) (hk : k + 1 ≤ n) :
    HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ x) x := by
  have hlt : (k : ℕ∞ω) < (n : ℕ) := by exact_mod_cast hk
  have hd : DifferentiableAt ℝ (iteratedDeriv k φ) x := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.comp_differentiableAt_iff.mpr
      (hφ.differentiableAt_iteratedFDeriv hlt)
  rw [iteratedDeriv_succ]; exact hd.hasDerivAt

private lemma eventually_contDiffAt_and_iteratedDeriv_two_ne_zero {φ : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    (hn : 2 ≤ n) (hφ : ContDiffAt ℝ (n : ℕ) φ x₀) (hne : iteratedDeriv 2 φ x₀ ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (n : ℕ) φ x ∧ iteratedDeriv 2 φ x ≠ 0 :=
  (hφ.eventually (by simp)).and
    ((continuousAt_iteratedDeriv_of_contDiffAt hφ hn).tendsto.eventually_ne hne)

/-- Restrict a differentiable Legendre pair `(f, g)` on `(U, V)` to any subset `W ⊆ U` with dual
domain `deriv f '' W`. -/
theorem IsLegendrePairOn.restrict {f g : ℝ → ℝ} {U V W : Set ℝ} (h : IsLegendrePairOn f g U V)
    (hW : W ⊆ U) : IsLegendrePairOn f g W (deriv f '' W) :=
  isLegendrePairOn_iff.mpr
    ⟨fun _ hx ↦ h.differentiableAt (hW hx), (h.bijOn_deriv.injOn.mono hW).bijOn_image,
      fun _ hx ↦ h.dual_deriv_eq (hW hx)⟩

/-- If `(f, g)` is a Legendre pair on `(U, V)` with `U` open and `f` continuously differentiable
on `U`, then the dual function `g` is continuously differentiable on `V`. -/
theorem IsLegendrePairOn.contDiffOn_one_dual {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 g V := by
  have hcont : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hU le_rfl
  have hV : IsOpen V := h.isOpen_dual hU hcont
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hV]
  refine ⟨(h.symm hU hcont).differentiableOn, by simp, contDiffOn_zero.mpr ?_⟩
  refine ContinuousOn.congr (f := Function.invFunOn (deriv f) U) ?_
    (fun m hm ↦ h.deriv_dual_eq_invFunOn hU hcont hm)
  exact fun m hm ↦ (h.continuousAt_invFunOn_deriv hU hcont hm).continuousWithinAt

/-- Smoothness transfer for Legendre pairs: if `(f, g)` is a Legendre pair on `(U, V)` with `U`
open, `f` of class `C^(n + 1)` on `U`, and `iteratedDeriv 2 f` nonvanishing throughout `U`, then
`g` is of class `C^(n + 1)` on `V`. -/
theorem IsLegendrePairOn.contDiffOn_dual {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (hne : ∀ x ∈ U, iteratedDeriv 2 f x ≠ 0) :
    ContDiffOn ℝ (n + 1 : ℕ) g V := by
  cases n with
  | zero =>
    simpa using h.contDiffOn_one_dual hU (by simpa using hf)
  | succ k =>
    have hcont : ContinuousOn (deriv f) U :=
      hf.continuousOn_deriv_of_isOpen hU (by exact_mod_cast Nat.succ_pos (k + 1))
    have hV : IsOpen V := h.isOpen_dual hU hcont
    rw [show ((k + 1 + 1 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hV]
    refine ⟨(h.symm hU hcont).differentiableOn, by simp, fun m hm ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := h.bijOn_deriv.surjOn hm
    have hdf : ContDiffAt ℝ (k + 1 : ℕ) (deriv f) x :=
      ((hf.deriv_of_isOpen hU le_rfl) x hx).contDiffAt (hU.mem_nhds hx)
    have hne_x : deriv (deriv f) x ≠ 0 := by
      rw [← iteratedDeriv_two_eq_deriv_deriv]; exact hne x hx
    have hd2 : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
      (differentiableAt_of_deriv_ne_zero hne_x).hasDerivAt
    have hfderiv := hd2.hasFDerivAt_equiv hne_x
    have hk_ne : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
    have hloc : ContDiffAt ℝ (k + 1 : ℕ) (hdf.localInverse hfderiv hk_ne) (deriv f x) :=
      hdf.to_localInverse hfderiv hk_ne
    have hleft : ∀ᶠ z in 𝓝 x, Function.invFunOn (deriv f) U (deriv f z) = z := by
      filter_upwards [hU.mem_nhds hx] with z hz using h.invFunOn_deriv_eq hz
    have heq_inv : Function.invFunOn (deriv f) U =ᶠ[𝓝 (deriv f x)]
        hdf.localInverse hfderiv hk_ne :=
      (hdf.hasStrictFDerivAt hfderiv hk_ne).localInverse_unique hleft
    have heq_dg : deriv g =ᶠ[𝓝 (deriv f x)] hdf.localInverse hfderiv hk_ne := by
      filter_upwards [h.dual_mem_nhds hU hcont hx, heq_inv] with y hyV hyEq
      rw [h.deriv_dual_eq_invFunOn hU hcont hyV, hyEq]
    exact (hloc.congr_of_eventuallyEq heq_dg).contDiffWithinAt

/-- Pointwise smoothness transfer at `x₀ ∈ U`: if `(f, g)` is a Legendre pair on `(U, V)` with `U`
open, `f` of class `C^(n + 1)` on `U`, and `iteratedDeriv 2 f x₀ ≠ 0`, then `g` is `C^(n + 1)` at
`deriv f x₀`. -/
theorem IsLegendrePairOn.contDiffAt_dual {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    ContDiffAt ℝ (n + 1 : ℕ) g (deriv f x₀) := by
  cases n with
  | zero =>
    have hcont : ContinuousOn (deriv f) U :=
      hf.continuousOn_deriv_of_isOpen hU (by exact_mod_cast Nat.succ_pos 0)
    exact ((h.contDiffOn_one_dual hU (by simpa using hf)) (deriv f x₀)
      (h.bijOn_deriv.mapsTo hx₀)).contDiffAt (h.dual_mem_nhds hU hcont hx₀)
  | succ k =>
    have hf_at : ContDiffAt ℝ (k + 2 : ℕ) f x₀ := (hf x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)
    have hev := eventually_contDiffAt_and_iteratedDeriv_two_ne_zero (by omega) hf_at hne
    obtain ⟨W₀, hW₀_sub, hW₀_open, hx₀W₀⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx₀) hev)
    have hWU : W₀ ⊆ U := fun z hz ↦ (hW₀_sub hz).1
    have hneW : ∀ z ∈ W₀, iteratedDeriv 2 f z ≠ 0 := fun z hz ↦ (hW₀_sub hz).2.2
    have hpairW := h.restrict hWU
    have hcontW : ContinuousOn (deriv f) W₀ :=
      (hf.mono hWU).continuousOn_deriv_of_isOpen hW₀_open (by exact_mod_cast Nat.succ_pos (k + 1))
    have hgW := hpairW.contDiffOn_dual hW₀_open (hf.mono hWU) hneW
    exact (hgW (deriv f x₀) (Set.mem_image_of_mem _ hx₀W₀)).contDiffAt
      (hpairW.dual_mem_nhds hW₀_open hcontW hx₀W₀)

/-- Chain-rule recursion for higher derivatives of the Legendre dual: on an open set `U` where `f`
is `C^(n + 1)` with nonvanishing second derivative,
`iteratedDeriv (n + 1) g (deriv f x) = (iteratedDeriv 2 f x)⁻¹ *
deriv (fun t ↦ iteratedDeriv n g (deriv f t)) x`. -/
theorem IsLegendrePairOn.iteratedDeriv_succ_dual_eq {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (hne : ∀ y ∈ U, iteratedDeriv 2 f y ≠ 0)
    {x : ℝ} (hx : x ∈ U) :
    iteratedDeriv (n + 1) g (deriv f x) =
      (iteratedDeriv 2 f x)⁻¹ * deriv (fun t ↦ iteratedDeriv n g (deriv f t)) x := by
  have hcont : ContinuousOn (deriv f) U :=
    hf.continuousOn_deriv_of_isOpen hU (by exact_mod_cast Nat.succ_pos n)
  have hg_at : ContDiffAt ℝ (n + 1 : ℕ) g (deriv f x) :=
    ((h.contDiffOn_dual hU hf hne) (deriv f x) (h.bijOn_deriv.mapsTo hx)).contDiffAt
      (h.dual_mem_nhds hU hcont hx)
  have hdg : HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g (deriv f x)) (deriv f x) :=
    hasDerivAt_iteratedDeriv_of_contDiffAt n hg_at le_rfl
  have hne_x : deriv (deriv f) x ≠ 0 := by
    rw [← iteratedDeriv_two_eq_deriv_deriv]; exact hne x hx
  have hdf : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact (differentiableAt_of_deriv_ne_zero hne_x).hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ iteratedDeriv n g (deriv f t))
      (iteratedDeriv (n + 1) g (deriv f x) * iteratedDeriv 2 f x) x := hdg.comp x hdf
  rw [hcomp.deriv]
  have h2ne : iteratedDeriv 2 f x ≠ 0 := hne x hx
  field_simp [h2ne]

/-! ### Section 6: Purely primal recursive jet operator and closed-form derivatives -/

/-- Purely primal recursive operator computing the `k`-th derivative of the Legendre dual of `f`
at `m = f'(x)` directly from `x`, `f(x)`, and derivatives of `f` near `x`, without solving for the
dual function `g`. -/
def legendreJetDeriv : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => x * deriv f x - f x
  | 1, _, x => x
  | n + 2, f, x => (iteratedDeriv 2 f x)⁻¹ * deriv (legendreJetDeriv (n + 1) f) x

theorem legendreJetDeriv_def :
    ∀ (k : ℕ) (f : ℝ → ℝ) (x : ℝ),
      legendreJetDeriv k f x =
        match k with
        | 0 => x * deriv f x - f x
        | 1 => x
        | n + 2 => (iteratedDeriv 2 f x)⁻¹ * deriv (legendreJetDeriv (n + 1) f) x
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, _, _ => rfl

@[simp, grind =]
theorem legendreJetDeriv_zero (f : ℝ → ℝ) (x : ℝ) :
    legendreJetDeriv 0 f x = x * deriv f x - f x := by rfl

@[simp, grind =]
theorem legendreJetDeriv_one (f : ℝ → ℝ) (x : ℝ) :
    legendreJetDeriv 1 f x = x := by rfl

@[simp, grind =]
theorem legendreJetDeriv_add_two (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    legendreJetDeriv (n + 2) f x =
      (iteratedDeriv 2 f x)⁻¹ * deriv (legendreJetDeriv (n + 1) f) x := by rfl

/-- Order-zero `legendreJetDeriv` coincides with `legendreIntercept`. -/
theorem legendreJetDeriv_zero_eq_legendreIntercept (f : ℝ → ℝ) (x : ℝ) :
    legendreJetDeriv 0 f x = legendreIntercept f x := by
  rw [legendreJetDeriv_zero, legendreIntercept_def]

/-- Order-two `legendreJetDeriv` equals `(iteratedDeriv 2 f x)⁻¹`. -/
theorem legendreJetDeriv_two (f : ℝ → ℝ) (x : ℝ) :
    legendreJetDeriv 2 f x = (iteratedDeriv 2 f x)⁻¹ := by
  rw [legendreJetDeriv_add_two]
  have hid : legendreJetDeriv 1 f = id := funext (legendreJetDeriv_one f)
  rw [hid, deriv_id, mul_one]

/-- Closed-form formula for `legendreJetDeriv 3 f x₀` when `f` is `C^3` at `x₀` with
`iteratedDeriv 2 f x₀ ≠ 0`. -/
theorem legendreJetDeriv_three {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 3 f x₀)
    (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    legendreJetDeriv 3 f x₀ = -iteratedDeriv 3 f x₀ / (iteratedDeriv 2 f x₀) ^ 3 := by
  have h2 : legendreJetDeriv 2 f = (iteratedDeriv 2 f)⁻¹ := funext (legendreJetDeriv_two f)
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiffAt 2 (n := 3) hf (by omega)
  rw [legendreJetDeriv_add_two, h2, (hd2.inv hne).deriv]
  field_simp [hne]

/-- Closed-form formula for `legendreJetDeriv 4 f x₀` when `f` is `C^4` at `x₀` with
`iteratedDeriv 2 f x₀ ≠ 0`. -/
theorem legendreJetDeriv_four {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 4 f x₀)
    (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    legendreJetDeriv 4 f x₀ =
      (3 * (iteratedDeriv 3 f x₀) ^ 2 - iteratedDeriv 2 f x₀ * iteratedDeriv 4 f x₀) /
        (iteratedDeriv 2 f x₀) ^ 5 := by
  have hev_prop := eventually_contDiffAt_and_iteratedDeriv_two_ne_zero (n := 4) (by omega) hf hne
  have hev : legendreJetDeriv 3 f =ᶠ[𝓝 x₀] (-iteratedDeriv 3 f / iteratedDeriv 2 f ^ 3) := by
    filter_upwards [hev_prop] with x ⟨hfx, hnex⟩
    exact legendreJetDeriv_three (hfx.of_le (by norm_num)) hnex
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiffAt 2 (n := 4) hf (by omega)
  have hd3 := hasDerivAt_iteratedDeriv_of_contDiffAt 3 (n := 4) hf (by omega)
  have hd_quot := hd3.neg.div (hd2.pow 3) (pow_ne_zero 3 hne)
  rw [legendreJetDeriv_add_two, hev.deriv_eq, hd_quot.deriv]
  simp only [Pi.pow_apply, Pi.neg_apply]; field_simp [hne]; ring

/-- Closed-form formula for `legendreJetDeriv 5 f x₀` when `f` is `C^5` at `x₀` with
`iteratedDeriv 2 f x₀ ≠ 0`. -/
theorem legendreJetDeriv_five {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 5 f x₀)
    (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    legendreJetDeriv 5 f x₀ =
      (10 * iteratedDeriv 2 f x₀ * iteratedDeriv 3 f x₀ * iteratedDeriv 4 f x₀ -
          15 * (iteratedDeriv 3 f x₀) ^ 3 -
          (iteratedDeriv 2 f x₀) ^ 2 * iteratedDeriv 5 f x₀) /
        (iteratedDeriv 2 f x₀) ^ 7 := by
  have hev_prop := eventually_contDiffAt_and_iteratedDeriv_two_ne_zero (n := 5) (by omega) hf hne
  have hev : legendreJetDeriv 4 f =ᶠ[𝓝 x₀]
      (((fun y ↦ 3 * (iteratedDeriv 3 f ^ 2) y) - iteratedDeriv 2 f * iteratedDeriv 4 f) /
        iteratedDeriv 2 f ^ 5) := by
    filter_upwards [hev_prop] with x ⟨hfx, hnex⟩
    exact legendreJetDeriv_four (hfx.of_le (by norm_num)) hnex
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiffAt 2 (n := 5) hf (by omega)
  have hd3 := hasDerivAt_iteratedDeriv_of_contDiffAt 3 (n := 5) hf (by omega)
  have hd4 := hasDerivAt_iteratedDeriv_of_contDiffAt 4 (n := 5) hf (by omega)
  have hd_num := ((hd3.pow 2).const_mul 3).sub (hd2.mul hd4)
  have hd_quot := hd_num.div (hd2.pow 5) (pow_ne_zero 5 hne)
  rw [legendreJetDeriv_add_two, hev.deriv_eq, hd_quot.deriv]
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]; field_simp [hne]; ring

/-- Agreement of the `k`-th derivative of the Legendre dual `g` at `deriv f x` with the purely
primal recursive operator `legendreJetDeriv k f x` for all `k ≤ n + 1`. -/
theorem IsLegendrePairOn.iteratedDeriv_dual_eq_legendreJetDeriv {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (hne : ∀ y ∈ U, iteratedDeriv 2 f y ≠ 0) :
    ∀ {k : ℕ}, k ≤ n + 1 → ∀ {x : ℝ}, x ∈ U →
      iteratedDeriv k g (deriv f x) = legendreJetDeriv k f x
  | 0, _, x, hx => by
    rw [iteratedDeriv_zero, legendreJetDeriv_zero]
    exact h.dual_deriv_eq hx
  | 1, _, x, hx => by
    have hcont : ContinuousOn (deriv f) U :=
      hf.continuousOn_deriv_of_isOpen hU (by exact_mod_cast Nat.succ_pos n)
    rw [iteratedDeriv_one, legendreJetDeriv_one]
    exact h.deriv_dual_eq hU hcont hx
  | m + 2, hk, x, hx => by
    have hfm : ContDiffOn ℝ (m + 1 + 1 : ℕ) f U := hf.of_le (by exact_mod_cast hk)
    rw [show m + 2 = (m + 1) + 1 from rfl, h.iteratedDeriv_succ_dual_eq hU hfm hne hx,
      legendreJetDeriv_add_two]
    have hev : (fun t ↦ iteratedDeriv (m + 1) g (deriv f t)) =ᶠ[𝓝 x]
        legendreJetDeriv (m + 1) f := by
      filter_upwards [hU.mem_nhds hx] with t ht
      exact h.iteratedDeriv_dual_eq_legendreJetDeriv hU hf hne (by omega) ht
    rw [hev.deriv_eq]

/-- Pointwise agreement of `iteratedDeriv k g (deriv f x₀)` with `legendreJetDeriv k f x₀` for all
`k ≤ n + 1` assuming nonvanishing of `iteratedDeriv 2 f` only at `x₀ ∈ U`. -/
theorem IsLegendrePairOn.iteratedDeriv_dual_eq_legendreJetDeriv_of_ne_zero
    {f g : ℝ → ℝ} {U V : Set ℝ} (h : IsLegendrePairOn f g U V) (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hne : iteratedDeriv 2 f x₀ ≠ 0) {k : ℕ} (hk : k ≤ n + 1) :
    iteratedDeriv k g (deriv f x₀) = legendreJetDeriv k f x₀ := by
  cases n with
  | zero =>
    have hcont : ContinuousOn (deriv f) U :=
      hf.continuousOn_deriv_of_isOpen hU (by exact_mod_cast Nat.succ_pos 0)
    interval_cases k
    · rw [iteratedDeriv_zero, legendreJetDeriv_zero]; exact h.dual_deriv_eq hx₀
    · rw [iteratedDeriv_one, legendreJetDeriv_one]; exact h.deriv_dual_eq hU hcont hx₀
  | succ m =>
    have hf_at : ContDiffAt ℝ (m + 2 : ℕ) f x₀ := (hf x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)
    have hev := eventually_contDiffAt_and_iteratedDeriv_two_ne_zero (by omega) hf_at hne
    obtain ⟨W₀, hW₀_sub, hW₀_open, hx₀W₀⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx₀) hev)
    have hWU : W₀ ⊆ U := fun z hz ↦ (hW₀_sub hz).1
    have hneW : ∀ z ∈ W₀, iteratedDeriv 2 f z ≠ 0 := fun z hz ↦ (hW₀_sub hz).2.2
    exact (h.restrict hWU).iteratedDeriv_dual_eq_legendreJetDeriv hW₀_open (hf.mono hWU) hneW hk
      hx₀W₀

section ClosedFormDualDerivatives

variable {f g : ℝ → ℝ} {U V : Set ℝ} {x₀ : ℝ}

/-- Reciprocal second-derivative formula at `deriv f x₀` written as `1 / iteratedDeriv 2 f x₀`. -/
theorem IsLegendrePairOn.iteratedDeriv_two_dual_eq_one_div (h : IsLegendrePairOn f g U V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx₀ : x₀ ∈ U) (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    iteratedDeriv 2 g (deriv f x₀) = 1 / iteratedDeriv 2 f x₀ := by
  rw [h.iteratedDeriv_dual_eq_legendreJetDeriv_of_ne_zero (n := 1) hU hf hx₀ hne le_rfl,
    legendreJetDeriv_two, one_div]

/-- Closed-form third derivative of the Legendre dual at `deriv f x₀`:
`iteratedDeriv 3 g (deriv f x₀) = -iteratedDeriv 3 f x₀ / (iteratedDeriv 2 f x₀) ^ 3`. -/
theorem IsLegendrePairOn.iteratedDeriv_three_dual_eq (h : IsLegendrePairOn f g U V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (hx₀ : x₀ ∈ U) (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    iteratedDeriv 3 g (deriv f x₀) = -iteratedDeriv 3 f x₀ / (iteratedDeriv 2 f x₀) ^ 3 := by
  rw [h.iteratedDeriv_dual_eq_legendreJetDeriv_of_ne_zero (n := 2) hU hf hx₀ hne le_rfl]
  exact legendreJetDeriv_three ((hf x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)) hne

/-- Closed-form fourth derivative of the Legendre dual at `deriv f x₀`:
`iteratedDeriv 4 g (deriv f x₀) = (3 * (iteratedDeriv 3 f x₀) ^ 2 -
iteratedDeriv 2 f x₀ * iteratedDeriv 4 f x₀) / (iteratedDeriv 2 f x₀) ^ 5`. -/
theorem IsLegendrePairOn.iteratedDeriv_four_dual_eq (h : IsLegendrePairOn f g U V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 4 f U) (hx₀ : x₀ ∈ U) (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    iteratedDeriv 4 g (deriv f x₀) =
      (3 * (iteratedDeriv 3 f x₀) ^ 2 - iteratedDeriv 2 f x₀ * iteratedDeriv 4 f x₀) /
        (iteratedDeriv 2 f x₀) ^ 5 := by
  rw [h.iteratedDeriv_dual_eq_legendreJetDeriv_of_ne_zero (n := 3) hU hf hx₀ hne le_rfl]
  exact legendreJetDeriv_four ((hf x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)) hne

/-- Closed-form fifth derivative of the Legendre dual at `deriv f x₀`:
`iteratedDeriv 5 g (deriv f x₀) = (10 * iteratedDeriv 2 f x₀ * iteratedDeriv 3 f x₀ *
iteratedDeriv 4 f x₀ - 15 * (iteratedDeriv 3 f x₀) ^ 3 -
(iteratedDeriv 2 f x₀) ^ 2 * iteratedDeriv 5 f x₀) / (iteratedDeriv 2 f x₀) ^ 7`. -/
theorem IsLegendrePairOn.iteratedDeriv_five_dual_eq (h : IsLegendrePairOn f g U V)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 5 f U) (hx₀ : x₀ ∈ U) (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    iteratedDeriv 5 g (deriv f x₀) =
      (10 * iteratedDeriv 2 f x₀ * iteratedDeriv 3 f x₀ * iteratedDeriv 4 f x₀ -
          15 * (iteratedDeriv 3 f x₀) ^ 3 -
          (iteratedDeriv 2 f x₀) ^ 2 * iteratedDeriv 5 f x₀) /
        (iteratedDeriv 2 f x₀) ^ 7 := by
  rw [h.iteratedDeriv_dual_eq_legendreJetDeriv_of_ne_zero (n := 4) hU hf hx₀ hne le_rfl]
  exact legendreJetDeriv_five ((hf x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)) hne

end ClosedFormDualDerivatives

/-! ### Section 6: Approximating Taylor polynomial of the Legendre dual -/

/-- Purely primal expansion of the degree-`n` Taylor polynomial `taylorWithinEval g n Set.univ`
of a Legendre dual `g` about `deriv f x₀` in terms of `legendreJetDeriv j f x₀`. -/
theorem IsLegendrePairOn.taylorWithinEval_dual_eq {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ (n : ℕ) f U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hne : iteratedDeriv 2 f x₀ ≠ 0) (m : ℝ) :
    taylorWithinEval g n Set.univ (deriv f x₀) m =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.factorial j : ℝ)⁻¹ * legendreJetDeriv j f x₀ * (m - deriv f x₀) ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDerivWithin_univ,
    h.iteratedDeriv_dual_eq_legendreJetDeriv_of_ne_zero hU hf hx₀ hne hjk, smul_eq_mul]
  ring

/-- Peano asymptotic approximation of a Legendre dual `g` near `deriv f x₀` by its degree-`n`
Taylor polynomial when `f` is `C^n` on `U` (`1 ≤ n`) and `iteratedDeriv 2 f x₀ ≠ 0`. -/
theorem IsLegendrePairOn.taylor_dual_isLittleO {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ (n : ℕ) f U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hne : iteratedDeriv 2 f x₀ ≠ 0) :
    (fun m ↦ g m - taylorWithinEval g n Set.univ (deriv f x₀) m) =o[𝓝 (deriv f x₀)]
      fun m ↦ (m - deriv f x₀) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set m₀ := deriv f x₀
  have hg_at : ContDiffAt ℝ (k + 1 : ℕ) g m₀ := h.contDiffAt_dual hU hf hx₀ hne
  obtain ⟨u, hu_nhds, hgu⟩ := hg_at.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  set s := Set.Ioo (m₀ - δ) (m₀ + δ)
  have hs_sub : s ⊆ u := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hm₀s : m₀ ∈ s := ⟨by linarith, by linarith⟩
  have hpeano := taylor_isLittleO (convex_Ioo (m₀ - δ) (m₀ + δ)) hm₀s (hgu.mono hs_sub)
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hm₀s)] at hpeano
  have hfun : (fun m ↦ g m - taylorWithinEval g (k + 1) (Set.Ioo (m₀ - δ) (m₀ + δ)) m₀ m) =
      fun m ↦ g m - taylorWithinEval g (k + 1) Set.univ m₀ m := funext fun m ↦ by
    rw [taylor_within_apply, taylor_within_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hm₀s, iteratedDerivWithin_univ]
  rwa [← hfun]

/-! ### Section 6: Worked example `f(x) = x * sin x` around `x₀ = 0` -/

/-- Convergent Maclaurin series expansion of `x ↦ x * sin x` on `ℝ`:
`∑_{i=0}^∞ (-1)^i * x^(2i + 2) / (2i + 1)! = x * sin x`. -/
theorem hasSum_mul_sin (x : ℝ) :
    HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * x ^ (2 * i + 2) / (Nat.factorial (2 * i + 1) : ℝ))
      (x * Real.sin x) := by
  refine ((Real.hasSum_sin x).mul_left x).congr_fun fun i ↦ ?_
  ring

private lemma iteratedDeriv_succ_mul_sin_zero (k : ℕ) :
    iteratedDeriv (k + 1) (fun x : ℝ ↦ x * Real.sin x) 0 =
      (k + 1 : ℝ) * iteratedDeriv k Real.sin 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop), Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h1
    exact False.elim (h1 (Finset.mem_range.mpr (by omega)))

/-- Every odd-order derivative of `x ↦ x * sin x` at `0` vanishes. -/
theorem iteratedDeriv_odd_mul_sin_zero (n : ℕ) :
    iteratedDeriv (2 * n + 1) (fun x : ℝ ↦ x * Real.sin x) 0 = 0 := by
  rw [iteratedDeriv_succ_mul_sin_zero (2 * n), Real.iteratedDeriv_even_sin]
  simp

/-- Every even-order derivative of `x ↦ x * sin x` at `0` satisfies
`iteratedDeriv (2 * n) (fun x ↦ x * sin x) 0 = (-1) ^ (n + 1) * (2 * n)`. -/
theorem iteratedDeriv_even_mul_sin_zero (n : ℕ) :
    iteratedDeriv (2 * n) (fun x : ℝ ↦ x * Real.sin x) 0 = (-1 : ℝ) ^ (n + 1) * (2 * (n : ℝ)) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      iteratedDeriv_succ_mul_sin_zero (2 * m + 1), Real.iteratedDeriv_odd_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.cos_zero, mul_one]
    have hpow : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by
      rw [pow_succ, pow_succ]; ring
    rw [hpow]
    push_cast
    ring

private lemma hasDerivAt_mul_sin (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.sin t) (Real.sin x + x * Real.cos x) x :=
  ((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).congr_deriv (by ring)

private lemma deriv_mul_sin_zero : deriv (fun x : ℝ ↦ x * Real.sin x) 0 = 0 := by
  rw [(hasDerivAt_mul_sin 0).deriv]; simp

private lemma hasDerivAt_deriv_mul_sin (x : ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ t * Real.sin t)) (2 * Real.cos x - x * Real.sin x) x := by
  have heq : deriv (fun t : ℝ ↦ t * Real.sin t) = fun t : ℝ ↦ Real.sin t + t * Real.cos t :=
    funext fun t ↦ (hasDerivAt_mul_sin t).deriv
  rw [heq]
  exact ((Real.hasDerivAt_sin x).add ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv
    (by ring)

/-- On `(-π / 4, π / 4)`, the second derivative `2 * cos x - x * sin x` of `x ↦ x * sin x` is
strictly positive. -/
theorem iteratedDeriv_two_mul_sin_pos_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    0 < iteratedDeriv 2 (fun t : ℝ ↦ t * Real.sin t) x := by
  rw [iteratedDeriv_two_eq_deriv_deriv, (hasDerivAt_deriv_mul_sin x).deriv]
  have habs_lt_pi4 : |x| < Real.pi / 4 := abs_lt.mpr hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_gt : √2 / 2 < Real.cos x := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos ⟨abs_nonneg x, by linarith⟩ ⟨by linarith, by linarith⟩ habs_lt_pi4
  have habs_lt_one : |x| < 1 := by linarith [Real.pi_le_four]
  have hxsin_lt_one : x * Real.sin x < 1 := by
    have hle1 : x * Real.sin x ≤ |x * Real.sin x| := le_abs_self _
    have hle2 : |x * Real.sin x| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one x)
    linarith
  have hsqrt2 : 1 < √2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Strict monotonicity of `deriv (fun x ↦ x * sin x)` on `(-π / 4, π / 4)`. -/
theorem strictMonoOn_deriv_mul_sin_Ioo :
    StrictMonoOn (deriv (fun x : ℝ ↦ x * Real.sin x))
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) := by
  set U := Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)
  have hdiff : Differentiable ℝ (deriv (fun x : ℝ ↦ x * Real.sin x)) :=
    fun x ↦ (hasDerivAt_deriv_mul_sin x).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hdiff.continuous.continuousOn fun x hx ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hx
  have hpos := iteratedDeriv_two_mul_sin_pos_of_mem_Ioo hx
  rwa [iteratedDeriv_two_eq_deriv_deriv] at hpos

/-- On `U = (-π / 4, π / 4)`, `x ↦ x * sin x` and `legendreTransformOn (fun x ↦ x * sin x) U`
form a classical differentiable Legendre pair with dual slope domain `deriv (x * sin x) '' U`. -/
theorem isLegendrePairOn_mul_sin_Ioo :
    IsLegendrePairOn (fun x : ℝ ↦ x * Real.sin x)
      (legendreTransformOn (fun x : ℝ ↦ x * Real.sin x)
        (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)))
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4))
      (deriv (fun x : ℝ ↦ x * Real.sin x) '' Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) :=
  isLegendrePairOn_legendreTransformOn (fun x _ ↦ (hasDerivAt_mul_sin x).differentiableAt)
    strictMonoOn_deriv_mul_sin_Ioo.injOn.bijOn_image

/-- Jet values up to order `4` at `m₀ = 0` for the Legendre transform `g` of `x ↦ x * sin x` on
`(-π / 4, π / 4)`: `g 0 = 0`, `deriv g 0 = 0`, `iteratedDeriv 2 g 0 = 1 / 2`,
`iteratedDeriv 3 g 0 = 0`, and `iteratedDeriv 4 g 0 = 1 / 4`. -/
theorem legendreTransformOn_mul_sin_jets_zero :
    let U := Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)
    let g := legendreTransformOn (fun x : ℝ ↦ x * Real.sin x) U
    g 0 = 0 ∧ deriv g 0 = 0 ∧ iteratedDeriv 2 g 0 = 1 / 2 ∧
      iteratedDeriv 3 g 0 = 0 ∧ iteratedDeriv 4 g 0 = 1 / 4 := by
  intro U g
  have h0U : (0 : ℝ) ∈ U := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpair := isLegendrePairOn_mul_sin_Ioo
  have hdf0 : deriv (fun x : ℝ ↦ x * Real.sin x) 0 = 0 := deriv_mul_sin_zero
  have hf2 : iteratedDeriv 2 (fun x : ℝ ↦ x * Real.sin x) 0 = 2 := by
    simpa using iteratedDeriv_even_mul_sin_zero 1
  have hf3 : iteratedDeriv 3 (fun x : ℝ ↦ x * Real.sin x) 0 = 0 := by
    simpa using iteratedDeriv_odd_mul_sin_zero 1
  have hf4 : iteratedDeriv 4 (fun x : ℝ ↦ x * Real.sin x) 0 = -4 := by
    have h4 := iteratedDeriv_even_mul_sin_zero 2
    norm_num at h4 ⊢
    exact h4
  have hne : iteratedDeriv 2 (fun x : ℝ ↦ x * Real.sin x) 0 ≠ 0 := by rw [hf2]; norm_num
  have hcont : ContinuousOn (deriv (fun x : ℝ ↦ x * Real.sin x)) U :=
    (fun x ↦ (hasDerivAt_deriv_mul_sin x).differentiableAt) |> Differentiable.continuous
      |>.continuousOn
  have hg0 : g 0 = 0 := by
    have hv := hpair.dual_deriv_eq h0U
    rw [hdf0] at hv
    change g 0 = 0 * 0 - 0 * Real.sin 0 at hv
    linarith
  have hdg0 : deriv g 0 = 0 := by
    have hd := hpair.deriv_dual_eq isOpen_Ioo hcont h0U
    rwa [hdf0] at hd
  have hg2 : iteratedDeriv 2 g 0 = 1 / 2 := by
    have h2 := hpair.iteratedDeriv_two_dual_eq_one_div isOpen_Ioo (by fun_prop) h0U hne
    rwa [hdf0, hf2] at h2
  have hg3 : iteratedDeriv 3 g 0 = 0 := by
    have h3 := hpair.iteratedDeriv_three_dual_eq isOpen_Ioo (by fun_prop) h0U hne
    rw [hdf0, hf2, hf3] at h3
    norm_num at h3 ⊢
    exact h3
  have hg4 : iteratedDeriv 4 g 0 = 1 / 4 := by
    have h4 := hpair.iteratedDeriv_four_dual_eq isOpen_Ioo (by fun_prop) h0U hne
    rw [hdf0, hf2, hf3, hf4] at h4
    norm_num at h4 ⊢
    exact h4
  exact ⟨hg0, hdg0, hg2, hg3, hg4⟩

/-- Degree-4 approximating Taylor polynomial about `m = 0` for the Legendre transform of
`x ↦ x * sin x` on `(-π / 4, π / 4)`:
`taylorWithinEval g 4 Set.univ 0 m = m ^ 2 / 4 + m ^ 4 / 96`. -/
theorem taylorWithinEval_four_legendreTransformOn_mul_sin (m : ℝ) :
    taylorWithinEval
      (legendreTransformOn (fun x : ℝ ↦ x * Real.sin x)
        (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4))) 4 Set.univ 0 m =
      m ^ 2 / 4 + m ^ 4 / 96 := by
  obtain ⟨hg0, hdg0, hg2, hg3, hg4⟩ := legendreTransformOn_mul_sin_jets_zero
  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul]
  rw [hg0, hdg0, hg2, hg3, hg4]
  norm_num
  ring

/-- Quartic Peano approximation `g(m) - (m ^ 2 / 4 + m ^ 4 / 96) = o(m ^ 4)` as `m → 0` for the
Legendre transform `g` of `x ↦ x * sin x` on `(-π / 4, π / 4)`. -/
theorem taylor_four_legendreTransformOn_mul_sin_isLittleO :
    (fun m ↦ legendreTransformOn (fun x : ℝ ↦ x * Real.sin x)
        (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) m - (m ^ 2 / 4 + m ^ 4 / 96)) =o[𝓝 0]
      fun m ↦ m ^ 4 := by
  have h0U : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hne : iteratedDeriv 2 (fun x : ℝ ↦ x * Real.sin x) 0 ≠ 0 :=
    (iteratedDeriv_two_mul_sin_pos_of_mem_Ioo h0U).ne'
  have hpeano := isLegendrePairOn_mul_sin_Ioo.taylor_dual_isLittleO isOpen_Ioo (n := 4)
    (by omega) (by fun_prop) h0U hne
  rw [deriv_mul_sin_zero] at hpeano
  simpa only [taylorWithinEval_four_legendreTransformOn_mul_sin, sub_zero] using hpeano

/-! ### Section 7: Clairaut's differential equation and integration by parts -/

/-- Pointwise solution on `U` to Clairaut's first-order differential equation
`y(x) = x * y'(x) + h(y'(x))`. -/
def IsClairautSolutionOn (h y : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ y x) ∧ ∀ x ∈ U, y x = x * deriv y x + h (deriv y x)

theorem isClairautSolutionOn_def (h y : ℝ → ℝ) (U : Set ℝ) :
    IsClairautSolutionOn h y U ↔
      (∀ x ∈ U, DifferentiableAt ℝ y x) ∧ ∀ x ∈ U, y x = x * deriv y x + h (deriv y x) := by
  rfl

@[simp, grind =]
theorem isClairautSolutionOn_iff {h y : ℝ → ℝ} {U : Set ℝ} :
    IsClairautSolutionOn h y U ↔
      (∀ x ∈ U, DifferentiableAt ℝ y x) ∧ ∀ x ∈ U, y x = x * deriv y x + h (deriv y x) := by
  rfl

/-- Pointwise differentiability of a solution to Clairaut's equation on `U`. -/
theorem IsClairautSolutionOn.differentiableAt {h y : ℝ → ℝ} {U : Set ℝ}
    (hsol : IsClairautSolutionOn h y U) {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ y x := hsol.1 x hx

/-- Pointwise Clairaut relation `y x = x * deriv y x + h (deriv y x)` for `x ∈ U`. -/
theorem IsClairautSolutionOn.eq_add {h y : ℝ → ℝ} {U : Set ℝ}
    (hsol : IsClairautSolutionOn h y U) {x : ℝ} (hx : x ∈ U) :
    y x = x * deriv y x + h (deriv y x) := hsol.2 x hx

/-- Restriction of `IsClairautSolutionOn` to a subset `W ⊆ U`. -/
theorem IsClairautSolutionOn.mono {h y : ℝ → ℝ} {U W : Set ℝ}
    (hsol : IsClairautSolutionOn h y U) (hW : W ⊆ U) :
    IsClairautSolutionOn h y W :=
  ⟨fun _ hx ↦ hsol.differentiableAt (hW hx), fun _ hx ↦ hsol.eq_add (hW hx)⟩

/-- General one-parameter linear family of solutions `x ↦ c * x + h c` to Clairaut's equation
`y = x * y' + h(y')` on `ℝ`. -/
theorem isClairautSolutionOn_linear (h : ℝ → ℝ) (c : ℝ) :
    IsClairautSolutionOn h (fun x : ℝ ↦ c * x + h c) Set.univ := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ c * t + h c) c x := fun x ↦
    (((hasDerivAt_id x).const_mul c).add_const (h c)).congr_deriv (by ring)
  refine ⟨fun x _ ↦ (hd x).differentiableAt, fun x _ ↦ ?_⟩
  rw [(hd x).deriv]; ring

/-- Singular solution of Clairaut's equation from a Legendre pair: if `(f, g)` is a Legendre pair
on `(U, V)`, then `f` solves Clairaut's equation `y = x * y' - g(y')` on `U`. -/
theorem IsLegendrePairOn.isClairautSolutionOn_neg {f g : ℝ → ℝ} {U V : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) :
    IsClairautSolutionOn (fun m ↦ -g m) f U :=
  ⟨fun _ hx ↦ hpair.differentiableAt hx, fun _ hx ↦ by linarith [hpair.dual_deriv_eq hx]⟩

/-- By Legendre reflexivity, if `(fun m ↦ -h m, f)` is a Legendre pair on `(V, U)` with `V` open
and `deriv h` continuous on `V`, then `f` solves Clairaut's equation `y = x * y' + h(y')` on `U`. -/
theorem IsLegendrePairOn.isClairautSolutionOn_of_neg_primal {h f : ℝ → ℝ} {U V : Set ℝ}
    (hpair : IsLegendrePairOn (fun m ↦ -h m) f V U) (hV : IsOpen V)
    (hcont : ContinuousOn (deriv h) V) :
    IsClairautSolutionOn h f U := by
  have hcont_neg : ContinuousOn (deriv (fun m ↦ -h m)) V := by
    have hneg : deriv (fun m ↦ -h m) = fun m ↦ -deriv h m := funext fun _ ↦ deriv.neg
    rw [hneg]
    exact hcont.neg
  have hsymm := (hpair.symm hV hcont_neg).isClairautSolutionOn_neg
  simpa only [neg_neg] using hsymm

/-- Converse passage from Clairaut's equation to Legendre duality: any solution `y = f` to
`y = x * y' + h(y')` on `U` whose derivative maps `U` bijectively onto `V` forms a Legendre pair
`IsLegendrePairOn f (fun m ↦ -h m) U V`. -/
theorem IsClairautSolutionOn.isLegendrePairOn_neg {h f : ℝ → ℝ} {U V : Set ℝ}
    (hsol : IsClairautSolutionOn h f U) (hbij : Set.BijOn (deriv f) U V) :
    IsLegendrePairOn f (fun m ↦ -h m) U V :=
  isLegendrePairOn_iff.mpr
    ⟨fun _ hx ↦ hsol.differentiableAt hx, hbij, fun _ hx ↦ by linarith [hsol.eq_add hx]⟩

/-- Every line `x ↦ c * x + h c` in the general Clairaut family at slope `c = deriv y x₀` is the
tangent line `x ↦ y x₀ + deriv y x₀ * (x - x₀)` to a solution `y` at `x₀ ∈ U`. -/
theorem IsClairautSolutionOn.linear_eq_tangentLine {h y : ℝ → ℝ} {U : Set ℝ}
    (hsol : IsClairautSolutionOn h y U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (x : ℝ) :
    deriv y x₀ * x + h (deriv y x₀) = y x₀ + deriv y x₀ * (x - x₀) := by
  linarith [hsol.eq_add hx₀]

/-- For a Legendre pair `(f, g)` on `(U, V)` and `x₀ ∈ U`, the general linear Clairaut solution
`x ↦ c * x + (-g c)` at parameter `c = deriv f x₀` equals the tangent line to the singular
solution `f` at `x₀`. -/
theorem IsLegendrePairOn.clairaut_linear_eq_tangentLine {f g : ℝ → ℝ} {U V : Set ℝ}
    (hpair : IsLegendrePairOn f g U V) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (x : ℝ) :
    deriv f x₀ * x + (-g (deriv f x₀)) = f x₀ + deriv f x₀ * (x - x₀) :=
  hpair.isClairautSolutionOn_neg.linear_eq_tangentLine hx₀ x

/-- Definite integration-by-parts duality formula for a Legendre pair `(f, g)` on an open convex
domain `U` with continuous `deriv f`: for any `x₀, x₁ ∈ U`,
`∫ x in x₀..x₁, deriv f x = (deriv f x₁ * x₁ - deriv f x₀ * x₀) -
∫ m in deriv f x₀..deriv f x₁, deriv g m`. -/
theorem IsLegendrePairOn.integral_deriv_eq_sub_integral_deriv_dual {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) (hconvU : Convex ℝ U)
    (hcont : ContinuousOn (deriv f) U) {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) :
    (∫ x in x₀..x₁, deriv f x) =
      (deriv f x₁ * x₁ - deriv f x₀ * x₀) - ∫ m in deriv f x₀..deriv f x₁, deriv g m := by
  have huIccU : Set.uIcc x₀ x₁ ⊆ U := hconvU.ordConnected.uIcc_subset hx₀ hx₁
  have hdf : ∀ x ∈ Set.uIcc x₀ x₁, HasDerivAt f (deriv f x) x :=
    fun _ hx ↦ h.hasDerivAt (huIccU hx)
  have hint_f : (∫ x in x₀..x₁, deriv f x) = f x₁ - f x₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdf (hcont.mono huIccU).intervalIntegrable
  have hm₀ : deriv f x₀ ∈ V := h.bijOn_deriv.mapsTo hx₀
  have hm₁ : deriv f x₁ ∈ V := h.bijOn_deriv.mapsTo hx₁
  have huIccV : Set.uIcc (deriv f x₀) (deriv f x₁) ⊆ V :=
    (h.convex_dual hconvU hcont).ordConnected.uIcc_subset hm₀ hm₁
  have hdual := h.symm hU hcont
  have hdg : ∀ m ∈ Set.uIcc (deriv f x₀) (deriv f x₁), HasDerivAt g (deriv g m) m :=
    fun _ hm ↦ hdual.hasDerivAt (huIccV hm)
  have hcont_dg : ContinuousOn (deriv g) (Set.uIcc (deriv f x₀) (deriv f x₁)) := by
    refine ContinuousOn.congr (f := Function.invFunOn (deriv f) U) ?_
      (fun m hm ↦ h.deriv_dual_eq_invFunOn hU hcont (huIccV hm))
    exact fun m hm ↦ (h.continuousAt_invFunOn_deriv hU hcont (huIccV hm)).continuousWithinAt
  have hint_g : (∫ m in deriv f x₀..deriv f x₁, deriv g m) = g (deriv f x₁) - g (deriv f x₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdg hcont_dg.intervalIntegrable
  rw [hint_f, hint_g, h.dual_deriv_eq hx₀, h.dual_deriv_eq hx₁]
  ring

/-! ### Section 7: Alternative `(m, b)`-space and `(u, v)`-space representations -/

/-- Slope-intercept dual transform `b(m) = -legendreTransformOn f U m` corresponding to writing
tangent lines in `(m, b)`-space as `y = m * x + b(m)`. -/
def legendreBIntercept (f : ℝ → ℝ) (U : Set ℝ) (m : ℝ) : ℝ :=
  -legendreTransformOn f U m

theorem legendreBIntercept_def (f : ℝ → ℝ) (U : Set ℝ) (m : ℝ) :
    legendreBIntercept f U m = -legendreTransformOn f U m := by rfl

@[simp, grind =]
theorem legendreBIntercept_apply (f : ℝ → ℝ) (U : Set ℝ) (m : ℝ) :
    legendreBIntercept f U m = -legendreTransformOn f U m := by rfl

/-- For any Legendre pair `(f, g)` on `(U, V)` and `m ∈ V`, the `(m, b)`-space intercept function
satisfies `legendreBIntercept f U m = -g m`. -/
theorem IsLegendrePairOn.legendreBIntercept_eq_neg {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) {m : ℝ} (hm : m ∈ V) :
    legendreBIntercept f U m = -g m := by
  rw [legendreBIntercept_def, h.eq_legendreTransformOn hm]

/-- Writing `y = m * x + b(m)` at `m = deriv f x₀` recovers the tangent line to `f` at `x₀ ∈ U`. -/
theorem IsLegendrePairOn.tangentLine_eq_add_legendreBIntercept {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (x : ℝ) :
    deriv f x₀ * x + legendreBIntercept f U (deriv f x₀) = f x₀ + deriv f x₀ * (x - x₀) := by
  rw [h.legendreBIntercept_eq_neg (h.bijOn_deriv.mapsTo hx₀), h.dual_deriv_eq hx₀]
  ring

/-- Applying `legendreBIntercept` twice reflects the argument: if `(f, g)` is a Legendre pair on
`(U, V)` with `U` open and `deriv f` continuous on `U`, then for every `a` with `-a ∈ U`,
`legendreBIntercept (legendreBIntercept f U) V a = f (-a)`. -/
theorem IsLegendrePairOn.legendreBIntercept_legendreBIntercept {f g : ℝ → ℝ} {U V : Set ℝ}
    (h : IsLegendrePairOn f g U V) (hU : IsOpen U) (hcont : ContinuousOn (deriv f) U)
    {a : ℝ} (ha : -a ∈ U) :
    legendreBIntercept (legendreBIntercept f U) V a = f (-a) := by
  have hV : IsOpen V := h.isOpen_dual hU hcont
  set b := legendreBIntercept f U
  have hb_eq : Set.EqOn b (fun m ↦ -g m) V := fun m hm ↦ h.legendreBIntercept_eq_neg hm
  have hderiv_b : Set.EqOn (deriv b) (fun m ↦ -deriv g m) V := fun m hm ↦ by
    have hev : b =ᶠ[𝓝 m] fun t ↦ -g t := Filter.eventuallyEq_of_mem (hV.mem_nhds hm) hb_eq
    rw [hev.deriv_eq]
    exact deriv.neg
  set m₀ := deriv f (-a)
  have hm₀V : m₀ ∈ V := h.bijOn_deriv.mapsTo ha
  have hdb_m₀ : deriv b m₀ = a := by
    rw [hderiv_b hm₀V]
    dsimp only [m₀]
    rw [h.deriv_dual_eq hU hcont ha, neg_neg]
  have hinj_db : Set.InjOn (deriv b) V := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [hderiv_b hm₁, hderiv_b hm₂, neg_inj] at heq
    exact (h.symm hU hcont).bijOn_deriv.injOn hm₁ hm₂ heq
  have hinv : Function.invFunOn (deriv b) V a = m₀ := by
    rw [← hdb_m₀]
    exact hinj_db.leftInvOn_invFunOn hm₀V
  rw [legendreBIntercept_def, legendreTransformOn_def, hinv, hb_eq hm₀V]
  dsimp only [m₀]
  rw [h.dual_deriv_eq ha]
  ring

/-- Strict convexity on `ℝ` of the smooth quadratic `x ↦ x ^ 2 / 2 + x`. -/
theorem strictConvexOn_quad_add_id :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 / 2 + x) := by
  have hd : ∀ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2 / 2 + t) x = x + 1 := fun x ↦
    ((((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_id' x)).congr_deriv (by ring)).deriv
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ (by fun_prop) fun x _ y _ hxy ↦ ?_
  rw [hd x, hd y]; linarith

/-- Applying `legendreBIntercept` twice on `ℝ` to `x ↦ x ^ 2 / 2 + x` yields `x ↦ x ^ 2 / 2 - x`. -/
theorem legendreBIntercept_twice_quad_add_id (x : ℝ) :
    legendreBIntercept (legendreBIntercept (fun t : ℝ ↦ t ^ 2 / 2 + t) Set.univ) Set.univ x =
      x ^ 2 / 2 - x := by
  set f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + t
  have hdf : ∀ t : ℝ, HasDerivAt f (t + 1) t := fun t ↦
    (((hasDerivAt_pow 2 t).div_const 2).add (hasDerivAt_id' t)).congr_deriv (by ring)
  have hpair : IsLegendrePairOn f (legendreTransformOn f Set.univ) Set.univ Set.univ := by
    have hinv : Set.InvOn (fun m : ℝ ↦ m - 1) (fun t : ℝ ↦ t + 1) Set.univ Set.univ :=
      ⟨fun t _ ↦ by ring, fun m _ ↦ by ring⟩
    refine isLegendrePairOn_legendreTransformOn (fun t _ ↦ (hdf t).differentiableAt) ?_
    exact (hinv.bijOn (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _)).congr
      fun t _ ↦ ((hdf t).deriv).symm
  have hcont : ContinuousOn (deriv f) Set.univ := by
    have heq : deriv f = fun t : ℝ ↦ t + 1 := funext fun t ↦ (hdf t).deriv
    rw [heq]; fun_prop
  have key := hpair.legendreBIntercept_legendreBIntercept isOpen_univ hcont (Set.mem_univ (-x))
  exact key.trans (by dsimp only [f]; ring)

/-- Non-involutivity (loss of reflexivity) of the `(m, b)`-space transform `legendreBIntercept` on
the smooth strictly convex function `x ↦ x ^ 2 / 2 + x`. -/
theorem legendreBIntercept_twice_quad_add_id_ne :
    legendreBIntercept (legendreBIntercept (fun t : ℝ ↦ t ^ 2 / 2 + t) Set.univ) Set.univ ≠
      fun t : ℝ ↦ t ^ 2 / 2 + t := by
  intro heq
  have h1 := congr_fun heq 1
  rw [legendreBIntercept_twice_quad_add_id 1] at h1
  norm_num at h1

/-- Equivalence between the `(u, v)` polar-reciprocal line `u * x + v * y = 1` and the `(m, b)`
slope-intercept equation `y = m * x + b` for `v ≠ 0`, with `m = -u / v` and `b = 1 / v`. -/
theorem uvLine_iff_slopeIntercept_b_of_ne_zero {u v : ℝ} (hv : v ≠ 0) (x y : ℝ) :
    u * x + v * y = 1 ↔ y = (-u / v) * x + 1 / v := by
  constructor <;> intro h
  · apply mul_left_cancel₀ hv
    calc v * y = 1 - u * x := by linarith
      _ = v * ((-u / v) * x + 1 / v) := by field_simp [hv]; ring
  · rw [h]; field_simp [hv]; ring

/-- Equivalence between the `(u, v)` polar-reciprocal line `u * x + v * y = 1` and the `(m, d)`
Legendre tangent-line equation `y = m * x - d` for `v ≠ 0`, with `m = -u / v` and `d = -1 / v`. -/
theorem uvLine_iff_slopeIntercept_d_of_ne_zero {u v : ℝ} (hv : v ≠ 0) (x y : ℝ) :
    u * x + v * y = 1 ↔ y = (-u / v) * x - (-1 / v) := by
  rw [uvLine_iff_slopeIntercept_b_of_ne_zero hv x y]
  constructor <;> intro h <;> (field_simp [hv] at h ⊢; linarith)

/-- Inverse conversion from `(m, d)`-space to `(u, v)`-space when `d ≠ 0`: setting `u = m / d` and
`v = -1 / d` gives `(m / d) * x + (-1 / d) * y = 1 ↔ y = m * x - d`. -/
theorem mdLine_iff_uvLine_of_ne_zero {m d : ℝ} (hd : d ≠ 0) (x y : ℝ) :
    y = m * x - d ↔ (m / d) * x + (-1 / d) * y = 1 := by
  have hv : -1 / d ≠ 0 := div_ne_zero (by norm_num) hd
  rw [uvLine_iff_slopeIntercept_d_of_ne_zero hv x y]
  have hm : -(m / d) / (-1 / d) = m := by field_simp [hd]
  have hd' : -1 / (-1 / d) = d := by field_simp [hd]
  rw [hm, hd']

/-- Counterexample to the sign slip `d = 1 / v`: for every `u : ℝ` and `v ≠ 0`, the polar line
`u * x + v * y = 1` does not coincide with `y = (-u / v) * x - 1 / v` (witnessed at `x = 0`). -/
theorem uvLine_not_iff_slopeIntercept_pos_inv (u : ℝ) {v : ℝ} (hv : v ≠ 0) :
    ¬ ∀ x y : ℝ, (u * x + v * y = 1 ↔ y = (-u / v) * x - 1 / v) := by
  intro hall
  have h0 := (hall 0 (1 / v)).mp (by field_simp [hv]; ring)
  have hmul := congr_arg (v * ·) h0
  have hv1 : v * (1 / v) = 1 := mul_one_div_cancel hv
  have hv2 : v * ((-u / v) * 0 - 1 / v) = -1 := by field_simp [hv]; ring
  linarith [hmul, hv1, hv2]

/-- Lines through the origin `y = m * x` have no `(u, v)`-representation `u * x + v * y = 1`. -/
theorem not_exists_uvLine_iff_origin_line (m : ℝ) :
    ¬ ∃ u v : ℝ, ∀ x y : ℝ, (u * x + v * y = 1 ↔ y = m * x) := by
  rintro ⟨u, v, huv⟩
  have h0 := (huv 0 0).mpr (by ring)
  norm_num at h0

/-- Vertical lines `x = x₀` have no `(m, d)`-representation `y = m * x - d`. -/
theorem not_exists_mdLine_iff_vertical_line (x₀ : ℝ) :
    ¬ ∃ m d : ℝ, ∀ x y : ℝ, (y = m * x - d ↔ x = x₀) := by
  rintro ⟨m, d, hmd⟩
  have h := (hmd x₀ (m * x₀ - d + 1)).mpr rfl
  linarith

/-- Vertical lines `x = x₀` have no `(m, b)`-representation `y = m * x + b`. -/
theorem not_exists_mbLine_iff_vertical_line (x₀ : ℝ) :
    ¬ ∃ m b : ℝ, ∀ x y : ℝ, (y = m * x + b ↔ x = x₀) := by
  rintro ⟨m, b, hmb⟩
  have h := (hmb x₀ (m * x₀ + b + 1)).mpr rfl
  linarith

end Papers.arxiv_2208_05043.LegendreTransform

end

end
