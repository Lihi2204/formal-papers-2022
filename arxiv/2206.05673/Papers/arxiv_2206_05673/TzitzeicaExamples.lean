module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Bîlă, "On a Side Condition for
   Wronskian-Involving Differential Equations", arXiv:2206.05673 (v2),
   https://arxiv.org/abs/2206.05673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2206_05673.SpecialSideConditions
public import Papers.arxiv_2206_05673.TzitzeicaSurfaces

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples of Tzitzeica Curves (Section 3.2, Examples 1–3)

Formalization of Section 3.2 Examples 1–3 of `arXiv:2206.05673v2`, verified under standard Lean
axioms.

## Main declarations

* `example1_isTzitzeicaCurve`, `example1_on_surface_S`, `example1AffineMap`,
  `example1AffineMap_surface_iff`, `example1_transformed_on_surface_Stilde`,
  `example1_transformed_isAsymptotic`, `example1_transformed_secondFundForm_zero`,
  `erratum_example1_affineMap_counterexample`: exponential–trigonometric Tzitzeica curve
  (`α = -2 √3 / 9`), its containment on `S : x (y^2 + z^2) = 1`, the corrected cyclic
  transformation `(x, y, z) ↦ (y, z, x)` mapping it onto an asymptotic curve of
  `S̃ : z (x^2 + y^2) = 1` (verified both on the level surface and via
  `ParametricSurface.secondFundFormMat`), and a counterexample witnessing the cyclic-permutation
  typo in the source.
* `example2a_isTzitzeicaCurve`, `example2b_isTzitzeicaCurve`, `example2c_isTzitzeicaCurve`,
  `example2a_witness`, `example2b_witness`, `example2c_witness`: constant-coefficient Tzitzeica
  curves across all three discriminant regimes (`D > 0`, `D = 0`, `D < 0`).
* `example3_airy_isTzitzeicaCurve`: Airy integral Tzitzeica curve with constant `α = π δ^(2/3)`.

## Source correspondence

* `NBila_v2.tex` (`arXiv:2206.05673v2`, Section 3.2):
  * Example 1 (lines 355–366): `example1_isTzitzeicaCurve`, `example1_on_surface_S`,
    `example1AffineMap`, `example1_transformed_on_surface_Stilde`,
    `example1_transformed_isAsymptotic`, `example1_transformed_secondFundForm_zero`,
    `erratum_example1_affineMap_counterexample`.
  * Example 2 (lines 367–375): `example2a_isTzitzeicaCurve`, `example2b_isTzitzeicaCurve`,
    `example2c_isTzitzeicaCurve`.
  * Example 3 (lines 376–380): `example3_airy_isTzitzeicaCurve`.

## Formalization Notes

* In `arXiv:2206.05673v2`, Section 3.2, Example 1 (line 363), the affine transformation carrying the
  surface `S : x (y^2 + z^2) = 1` onto `S̃ : z (x^2 + y^2) = 1` is printed as `(x, y, z) ↦
  (z, x, y)`, which maps `S` onto `y (z^2 + x^2) = 1` rather than `S̃`. The cyclic permutation
  `example1AffineMap (x, y, z) = (y, z, x)` carries `S` onto `S̃` (`example1AffineMap_surface_iff`),
  while the printed map is refuted at `δ = 1, t = π / √3` by
  `erratum_example1_affineMap_counterexample`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2206_05673

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Exponential–Trigonometric Tzitzeica Curve and Surface `S̃` -/

section Example1

private lemma hasDerivAt_exp_mul' (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp

private lemma hasDerivAt_exp_cos (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * s) * Real.cos (b * s))
      (a * (Real.exp (a * t) * Real.cos (b * t)) -
        b * (Real.exp (a * t) * Real.sin (b * t))) t := by
  have hc : HasDerivAt (fun s ↦ Real.cos (b * s)) (-b * Real.sin (b * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).cos
  refine ((hasDerivAt_exp_mul' a t).mul hc).congr_deriv ?_
  ring

private lemma hasDerivAt_exp_sin (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * s) * Real.sin (b * s))
      (b * (Real.exp (a * t) * Real.cos (b * t)) +
        a * (Real.exp (a * t) * Real.sin (b * t))) t := by
  have hs : HasDerivAt (fun s ↦ Real.sin (b * s)) (b * Real.cos (b * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).sin
  refine ((hasDerivAt_exp_mul' a t).mul hs).congr_deriv ?_
  ring

private lemma iteratedDeriv2_exp_cos' (a b t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (a * s) * Real.cos (b * s)) t =
      (a ^ 2 - b ^ 2) * (Real.exp (a * t) * Real.cos (b * t)) -
        2 * a * b * (Real.exp (a * t) * Real.sin (b * t)) := by
  have hd : deriv (fun s ↦ Real.exp (a * s) * Real.cos (b * s)) =
      fun s ↦ a * (Real.exp (a * s) * Real.cos (b * s)) -
        b * (Real.exp (a * s) * Real.sin (b * s)) :=
    funext fun s ↦ (hasDerivAt_exp_cos a b s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  refine (((hasDerivAt_exp_cos a b t).const_mul a).sub
    ((hasDerivAt_exp_sin a b t).const_mul b)).deriv.trans ?_
  ring

private lemma iteratedDeriv2_exp_sin' (a b t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (a * s) * Real.sin (b * s)) t =
      2 * a * b * (Real.exp (a * t) * Real.cos (b * t)) +
        (a ^ 2 - b ^ 2) * (Real.exp (a * t) * Real.sin (b * t)) := by
  have hd : deriv (fun s ↦ Real.exp (a * s) * Real.sin (b * s)) =
      fun s ↦ b * (Real.exp (a * s) * Real.cos (b * s)) +
        a * (Real.exp (a * s) * Real.sin (b * s)) :=
    funext fun s ↦ (hasDerivAt_exp_sin a b s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  refine (((hasDerivAt_exp_cos a b t).const_mul b).add
    ((hasDerivAt_exp_sin a b t).const_mul a)).deriv.trans ?_
  ring

private lemma iteratedDeriv2_exp_mul' (a t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (a * s)) t = a ^ 2 * Real.exp (a * t) := by
  have hd : deriv (fun s ↦ Real.exp (a * s)) = fun s ↦ a * Real.exp (a * s) :=
    funext fun s ↦ (hasDerivAt_exp_mul' a s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  refine ((hasDerivAt_exp_mul' a t).const_mul a).deriv.trans ?_
  ring

private lemma tzitzeicaCurve_of_global_ode {n : WithTop ℕ∞} (hn : 3 ≤ n)
    {x y z q : ℝ → ℝ} {δ α : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hcd : ContDiff ℝ n x ∧ ContDiff ℝ n y ∧ ContDiff ℝ n z)
    (hsol : SolvesTraceFreeThirdOrderODE q δ x Set.univ ∧
      SolvesTraceFreeThirdOrderODE q δ y Set.univ ∧
      SolvesTraceFreeThirdOrderODE q δ z Set.univ)
    (hnv : SatisfiesWronskianNonvanishing x y z I)
    (hα : ∀ t ∈ I, -δ / wronskian3 x y z t = α) :
    IsTzitzeicaCurveOn (spaceCurve x y z) I α := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  obtain ⟨α', _, hα_eq, _, htz⟩ := sideCondition_isTzitzeicaCurve hI_open hI_conn ⟨t₀, ht₀⟩
    (hcd.1.contDiffOn.of_le hn) (hcd.2.1.contDiffOn.of_le hn)
    (hcd.2.2.contDiffOn.of_le hn)
    (fun t _ ↦ hsol.1 t (mem_univ t)) (fun t _ ↦ hsol.2.1 t (mem_univ t))
    (fun t _ ↦ hsol.2.2 t (mem_univ t)) hnv
  have hval : α' = α := (hα_eq t₀ ht₀).trans (hα t₀ ht₀)
  rwa [hval] at htz

/-- For any `δ ≠ 0` and nonempty connected open `I ⊆ ℝ`, the exponential–trigonometric triple
`expTrigTriple δ` parametrizes a Tzitzeica curve on `I` with curve constant
`α = -2 √3 / 9`. -/
theorem example1_isTzitzeicaCurve {δ : ℝ} (hδ : δ ≠ 0) {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty) :
    let (x, y, z) := expTrigTriple δ
    IsTzitzeicaCurveOn (spaceCurve x y z) I (-2 * Real.sqrt 3 / 9) := by
  rw [expTrigTriple_def]
  dsimp only
  refine tzitzeicaCurve_of_global_ode le_top hI_open hI_conn hI_ne
    (expTrigTriple_contDiff δ) (expTrigTriple_solves_ode δ)
    (satisfiesWronskianNonvanishing_expTrigTriple hδ I) fun t _ ↦ ?_
  rw [wronskian3_expTrigTriple]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hδ, hsq3_ne]
  rw [hsq3]
  ring

/-- The exponential–trigonometric curve `expTrigTriple δ` lies on the surface
`S : x (y^2 + z^2) = 1` for all `t : ℝ`. -/
theorem example1_on_surface_S (δ : ℝ) :
    let (x, y, z) := expTrigTriple δ
    ∀ t : ℝ, x t * (y t ^ 2 + z t ^ 2) = 1 := by
  rw [expTrigTriple_def]
  dsimp only
  intro t
  set l := Real.signedCbrt δ
  have htrig : Real.cos (Real.sqrt 3 / 2 * l * t) ^ 2 +
      Real.sin (Real.sqrt 3 / 2 * l * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  calc Real.exp (-l * t) *
        ((Real.exp (1 / 2 * l * t) * Real.cos (Real.sqrt 3 / 2 * l * t)) ^ 2 +
          (Real.exp (1 / 2 * l * t) * Real.sin (Real.sqrt 3 / 2 * l * t)) ^ 2)
    _ = Real.exp (-l * t) * (Real.exp (1 / 2 * l * t) * Real.exp (1 / 2 * l * t)) *
          (Real.cos (Real.sqrt 3 / 2 * l * t) ^ 2 +
            Real.sin (Real.sqrt 3 / 2 * l * t) ^ 2) := by ring
    _ = Real.exp (-l * t + (1 / 2 * l * t + 1 / 2 * l * t)) * 1 := by
        rw [htrig, ← Real.exp_add, ← Real.exp_add]
    _ = 1 := by
        rw [mul_one, show -l * t + (1 / 2 * l * t + 1 / 2 * l * t) = 0 by ring, Real.exp_zero]

/-- Cyclic coordinate permutation `(x, y, z) ↦ (y, z, x)` mapping the surface
`S : x (y^2 + z^2) = 1` onto `S̃ : z (x^2 + y^2) = 1`. -/
def example1AffineMap (p : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![p 1, p 2, p 0]

theorem example1AffineMap_def (p : ℝ³) :
    example1AffineMap p = WithLp.toLp 2 ![p 1, p 2, p 0] := rfl

@[simp, grind =] theorem example1AffineMap_apply (p : ℝ³) :
    example1AffineMap p = WithLp.toLp 2 ![p 1, p 2, p 0] := rfl

/-- `example1AffineMap` maps `S : x (y^2 + z^2) = 1` bijectively onto
`S̃ : z (x^2 + y^2) = 1`. -/
theorem example1AffineMap_surface_iff (p : ℝ³) :
    (example1AffineMap p) 2 * ((example1AffineMap p) 0 ^ 2 + (example1AffineMap p) 1 ^ 2) = 1 ↔
      p 0 * (p 1 ^ 2 + p 2 ^ 2) = 1 := by
  simp

/-- The image of `expTrigTriple δ` under `example1AffineMap` lies on `S̃ : z (x^2 + y^2) = 1`
for all `t : ℝ`. -/
theorem example1_transformed_on_surface_Stilde (δ t : ℝ) :
    let (x, y, z) := expTrigTriple δ
    (example1AffineMap (spaceCurve x y z t)) 2 *
      ((example1AffineMap (spaceCurve x y z t)) 0 ^ 2 +
        (example1AffineMap (spaceCurve x y z t)) 1 ^ 2) = 1 := by
  rw [expTrigTriple_def]
  dsimp only
  rw [example1AffineMap_surface_iff]
  simpa [spaceCurve_apply] using example1_on_surface_S δ t

/-- For any `δ ≠ 0`, the transformed curve `example1AffineMap ∘ spaceCurve x y z` is a regular
`C^2` asymptotic curve on the level surface `S̃ : z (x^2 + y^2) = 1` on all of `ℝ`. -/
theorem example1_transformed_isAsymptotic {δ : ℝ} (hδ : δ ≠ 0) :
    let (x, y, z) := expTrigTriple δ
    IsAsymptoticCurveOnLevelSurface
      (fun p : ℝ³ ↦ p 2 * (p 0 ^ 2 + p 1 ^ 2) - 1)
      (example1AffineMap ∘ spaceCurve x y z) Set.univ := by
  rw [expTrigTriple_def]
  dsimp only
  set l := Real.signedCbrt δ
  set x : ℝ → ℝ := fun t ↦ Real.exp (-l * t)
  set y : ℝ → ℝ := fun t ↦ Real.exp (1 / 2 * l * t) * Real.cos (Real.sqrt 3 / 2 * l * t)
  set z : ℝ → ℝ := fun t ↦ Real.exp (1 / 2 * l * t) * Real.sin (Real.sqrt 3 / 2 * l * t)
  have hcomp : example1AffineMap ∘ spaceCurve x y z = spaceCurve y z x := by
    funext s
    simp [spaceCurve_apply]
  rw [hcomp]
  have hcd := expTrigTriple_contDiff δ
  have hcd2 : ContDiffOn ℝ 2 (spaceCurve y z x) Set.univ :=
    contDiffOn_spaceCurve_iff.mpr
      ⟨hcd.2.1.contDiffOn.of_le le_top, hcd.2.2.contDiffOn.of_le le_top,
        hcd.1.contDiffOn.of_le le_top⟩
  refine ⟨hcd2, fun t _ ↦ ?_⟩
  have hS : x t * (y t ^ 2 + z t ^ 2) = 1 := example1_on_surface_S δ t
  have hxt : ContDiffAt ℝ 2 x t := (hcd.1.of_le (by decide)).contDiffAt
  have hyt : ContDiffAt ℝ 2 y t := (hcd.2.1.of_le (by decide)).contDiffAt
  have hzt : ContDiffAt ℝ 2 z t := (hcd.2.2.of_le (by decide)).contDiffAt
  have hr1 : deriv (spaceCurve y z x) t =
      WithLp.toLp 2 ![deriv y t, deriv z t, deriv x t] :=
    deriv_spaceCurve (hyt.differentiableAt (by norm_num))
      (hzt.differentiableAt (by norm_num)) (hxt.differentiableAt (by norm_num))
  have hr2 : deriv (deriv (spaceCurve y z x)) t =
      WithLp.toLp 2 ![iteratedDeriv 2 y t, iteratedDeriv 2 z t, iteratedDeriv 2 x t] := by
    have h := iteratedDeriv_two_spaceCurve hyt hzt hxt
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  have hreg : deriv (spaceCurve y z x) t ≠ 0 := by
    intro h0
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) (hr1.symm.trans h0)
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.zero_apply] at h2
    have hdx : deriv x t = -l * Real.exp (-l * t) := (hasDerivAt_exp_mul' (-l) t).deriv
    rw [hdx] at h2
    have hl : l ≠ 0 := mt Real.signedCbrt_eq_zero_iff.mp hδ
    exact mul_ne_zero (neg_ne_zero.mpr hl) (Real.exp_pos _).ne' h2
  refine ⟨?_, hreg, WithLp.toLp 2 ![2 * y t * x t, 2 * z t * x t, y t ^ 2 + z t ^ 2], ?_, ?_, ?_⟩
  · simp only [spaceCurve_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linarith
  · simpa only [spaceCurve_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] using
      hasGradientAt_surfaceStildeLevel (spaceCurve y z x t)
  · intro h0
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) h0
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.zero_apply] at h2
    have hprod : x t * (y t ^ 2 + z t ^ 2) = 0 := by rw [h2, mul_zero]
    linarith
  · rw [hr2, inner_toLp3]
    have hy2 : iteratedDeriv 2 y t =
        ((1 / 2 * l) ^ 2 - (Real.sqrt 3 / 2 * l) ^ 2) * y t -
          2 * (1 / 2 * l) * (Real.sqrt 3 / 2 * l) * z t :=
      iteratedDeriv2_exp_cos' (1 / 2 * l) (Real.sqrt 3 / 2 * l) t
    have hz2 : iteratedDeriv 2 z t =
        2 * (1 / 2 * l) * (Real.sqrt 3 / 2 * l) * y t +
          ((1 / 2 * l) ^ 2 - (Real.sqrt 3 / 2 * l) ^ 2) * z t :=
      iteratedDeriv2_exp_sin' (1 / 2 * l) (Real.sqrt 3 / 2 * l) t
    have hx2 : iteratedDeriv 2 x t = (-l) ^ 2 * x t :=
      iteratedDeriv2_exp_mul' (-l) t
    rw [hy2, hz2, hx2]
    have hsq3 : (Real.sqrt 3 / 2 * l) ^ 2 = 3 / 4 * l ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hsq3]
    ring

/-- Extrinsic second fundamental form vanishing on `surfaceStildeParam`: for any `δ ≠ 0` and
`t : ℝ`, the velocity `vel = ![y'(t), z'(t)]` of the transformed curve
`example1AffineMap ∘ spaceCurve x y z` satisfies
`vel ⬝ᵥ (secondFundFormMat surfaceStildeParam p *ᵥ vel) = 0`. -/
theorem example1_transformed_secondFundForm_zero {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    let (_, y, z) := expTrigTriple δ
    let p : ℝ² := WithLp.toLp 2 ![y t, z t]
    let vel : Fin 2 → ℝ := ![deriv y t, deriv z t]
    vel ⬝ᵥ (ParametricSurface.secondFundFormMat surfaceStildeParam p *ᵥ vel) = 0 := by
  rw [expTrigTriple_def]
  dsimp only
  set l := Real.signedCbrt δ
  set x : ℝ → ℝ := fun s ↦ Real.exp (-l * s)
  set y : ℝ → ℝ := fun s ↦ Real.exp (1 / 2 * l * s) * Real.cos (Real.sqrt 3 / 2 * l * s)
  set z : ℝ → ℝ := fun s ↦ Real.exp (1 / 2 * l * s) * Real.sin (Real.sqrt 3 / 2 * l * s)
  let g : ℝ × ℝ → ℝ := fun q ↦ (q.1 ^ 2 + q.2 ^ 2)⁻¹
  have hS : ∀ s, x s * (y s ^ 2 + z s ^ 2) = 1 := example1_on_surface_S δ
  have hr2_ne : y t ^ 2 + z t ^ 2 ≠ 0 := by
    intro h0
    have h := hS t
    rw [h0, mul_zero] at h
    norm_num at h
  have hcd := expTrigTriple_contDiff δ
  have hyt : ContDiffAt ℝ 2 y t := (hcd.2.1.of_le (by decide)).contDiffAt
  have hzt : ContDiffAt ℝ 2 z t := (hcd.2.2.of_le (by decide)).contDiffAt
  have hg : ContDiffAt ℝ 2 g (y t, z t) :=
    ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).inv hr2_ne
  have hgx : fderiv ℝ g (y t, z t) (1, 0) = -2 * y t / (y t ^ 2 + z t ^ 2) ^ 2 := by
    have h1 : HasDerivAt (fun u ↦ g (u, z t)) (-2 * y t / (y t ^ 2 + z t ^ 2) ^ 2) (y t) := by
      have hden : HasDerivAt (fun u ↦ u ^ 2 + z t ^ 2) (2 * y t) (y t) := by
        simpa using (hasDerivAt_pow 2 (y t)).add_const (z t ^ 2)
      refine (hden.inv hr2_ne).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun u ↦ g (u, z t)) (fderiv ℝ g (y t, z t) (1, 0)) (y t) := by
      have hprod := (hasDerivAt_id (y t)).hasFDerivAt.prodMk
        (hasDerivAt_const (y t) (z t)).hasFDerivAt
      have hcomp := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp (y t) hprod).hasDerivAt
      simpa [Function.comp_def] using hcomp
    exact h2.unique h1
  have hgy : fderiv ℝ g (y t, z t) (0, 1) = -2 * z t / (y t ^ 2 + z t ^ 2) ^ 2 := by
    have h1 : HasDerivAt (fun v ↦ g (y t, v)) (-2 * z t / (y t ^ 2 + z t ^ 2) ^ 2) (z t) := by
      have hden : HasDerivAt (fun v ↦ y t ^ 2 + v ^ 2) (2 * z t) (z t) := by
        simpa using (hasDerivAt_pow 2 (z t)).const_add (y t ^ 2)
      refine (hden.inv hr2_ne).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun v ↦ g (y t, v)) (fderiv ℝ g (y t, z t) (0, 1)) (z t) := by
      have hprod := (hasDerivAt_const (z t) (y t)).hasFDerivAt.prodMk
        (hasDerivAt_id (z t)).hasFDerivAt
      have hcomp := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp (z t) hprod).hasDerivAt
      simpa [Function.comp_def] using hcomp
    exact h2.unique h1
  have hcurve_eq : (fun s ↦ WithLp.toLp 2 ![y s, z s, g (y s, z s)]) =
      example1AffineMap ∘ spaceCurve x y z := by
    funext s
    have hxs : g (y s, z s) = x s := by
      dsimp only [g]
      have hne : y s ^ 2 + z s ^ 2 ≠ 0 := by
        intro h0
        have h := hS s
        rw [h0, mul_zero] at h
        norm_num at h
      have h := hS s
      field_simp [hne]
      linarith
    simp [hxs, spaceCurve_apply]
  have hvec : (WithLp.toLp 2 ![-fderiv ℝ g (y t, z t) (1, 0),
      -fderiv ℝ g (y t, z t) (0, 1), 1] : ℝ³) =
      (y t ^ 2 + z t ^ 2)⁻¹ • WithLp.toLp 2 ![2 * y t * x t, 2 * z t * x t, y t ^ 2 + z t ^ 2] := by
    rw [hgx, hgy]
    have hxt_eq : x t = (y t ^ 2 + z t ^ 2)⁻¹ := by
      have h := hS t
      field_simp [hr2_ne]
      linarith
    ext i
    fin_cases i <;> dsimp
    · rw [hxt_eq]; field_simp [hr2_ne]
    · rw [hxt_eq]; field_simp [hr2_ne]
    · exact (inv_mul_cancel₀ hr2_ne).symm
  obtain ⟨g₀, hg₀_grad, _, hg₀_orth⟩ :=
    ((example1_transformed_isAsymptotic hδ).2 t (mem_univ t)).2.2
  have hg₀_eq : g₀ = WithLp.toLp 2 ![2 * y t * x t, 2 * z t * x t, y t ^ 2 + z t ^ 2] := by
    have htrue := hasGradientAt_surfaceStildeLevel ((example1AffineMap ∘ spaceCurve x y z) t)
    simpa only [spaceCurve_apply, example1AffineMap_apply, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, WithLp.ofLp_toLp] using hg₀_grad.unique htrue
  have hpair_zero : ⟪deriv (deriv (fun s ↦ WithLp.toLp 2 ![y s, z s, g (y s, z s)])) t,
      WithLp.toLp 2 ![-fderiv ℝ g (y t, z t) (1, 0),
        -fderiv ℝ g (y t, z t) (0, 1), 1]⟫ = 0 := by
    rw [hcurve_eq, hvec, real_inner_smul_right, ← hg₀_eq, hg₀_orth, mul_zero]
  change ![deriv y t, deriv z t] ⬝ᵥ (ParametricSurface.secondFundFormMat
    (fun q : ℝ² ↦ WithLp.toLp 2 ![q 0, q 1, g (q 0, q 1)])
    (WithLp.toLp 2 ![y t, z t]) *ᵥ ![deriv y t, deriv z t]) = 0
  have hiff := secondFundFormMat_mongeGraph_quadForm_eq_zero_iff hg hyt hzt
  dsimp only at hiff
  exact hiff.mp hpair_zero

/-- Counterexample for the cyclic coordinate permutation `T_printed(x, y, z) = (z, x, y)`:
at `δ = 1` and `t = π / √3`, `expTrigTriple 1` lies on `S : x (y^2 + z^2) = 1`, whereas its
image `(z(t), x(t), y(t))` has `y(t) = 0` and therefore fails `z̃ (x̃^2 + ỹ^2) = 1` and is not an
asymptotic curve on `S̃`. -/
theorem erratum_example1_affineMap_counterexample :
    let T_printed : ℝ³ → ℝ³ := fun p ↦ WithLp.toLp 2 ![p 2, p 0, p 1]
    let (x, y, z) := expTrigTriple 1
    let t : ℝ := Real.pi / Real.sqrt 3
    x t * (y t ^ 2 + z t ^ 2) = 1 ∧
    (T_printed (spaceCurve x y z t)) 2 *
      ((T_printed (spaceCurve x y z t)) 0 ^ 2 +
        (T_printed (spaceCurve x y z t)) 1 ^ 2) ≠ 1 ∧
    ¬ IsAsymptoticCurveOnLevelSurface
        (fun p : ℝ³ ↦ p 2 * (p 0 ^ 2 + p 1 ^ 2) - 1)
        (T_printed ∘ spaceCurve x y z) Set.univ := by
  rw [expTrigTriple_def]
  dsimp only
  set x : ℝ → ℝ := fun t ↦ Real.exp (-Real.signedCbrt 1 * t)
  set y : ℝ → ℝ := fun t ↦
    Real.exp (1 / 2 * Real.signedCbrt 1 * t) * Real.cos (Real.sqrt 3 / 2 * Real.signedCbrt 1 * t)
  set z : ℝ → ℝ := fun t ↦
    Real.exp (1 / 2 * Real.signedCbrt 1 * t) * Real.sin (Real.sqrt 3 / 2 * Real.signedCbrt 1 * t)
  let T_printed : ℝ³ → ℝ³ := fun p ↦ WithLp.toLp 2 ![p 2, p 0, p 1]
  let t : ℝ := Real.pi / Real.sqrt 3
  have hy0 : y t = 0 := by
    dsimp [y, t]
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    have harg : Real.sqrt 3 / 2 * Real.signedCbrt 1 * (Real.pi / Real.sqrt 3) = Real.pi / 2 := by
      rw [Real.signedCbrt_one]
      field_simp [hsq3]
    rw [harg, Real.cos_pi_div_two, mul_zero]
  refine ⟨example1_on_surface_S 1 t, ?_, ?_⟩
  · change y t * (z t ^ 2 + x t ^ 2) ≠ 1
    rw [hy0, zero_mul]
    norm_num
  · intro hasym
    have hF := (hasym.2 t (mem_univ t)).1
    change y t * (z t ^ 2 + x t ^ 2) - 1 = 0 at hF
    rw [hy0, zero_mul, zero_sub] at hF
    norm_num at hF

end Example1

/-! ### 2. Constant-Coefficient Tzitzeica Curves -/

section Example2

/-- Positive-discriminant (`D > 0`) constant-coefficient Tzitzeica curve: for pairwise distinct
nonzero roots `v₁, v₂, -(v₁ + v₂)` of the depressed cubic, `distinctRootsTriple v₁ v₂`
parametrizes a Tzitzeica curve on any nonempty connected open `I ⊆ ℝ` with curve constant
`α = -(v₁ v₂ (v₁ + v₂)) / ((v₂ - v₁)(2 v₁ + v₂)(v₁ + 2 v₂))`. -/
theorem example2a_isTzitzeicaCurve {v₁ v₂ : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₁₂_sum : v₁ + v₂ ≠ 0)
    (hv₁₂ : v₁ ≠ v₂) (h21 : v₂ ≠ -2 * v₁) (h12 : v₂ ≠ -v₁ / 2)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty) :
    let (x, y, z) := distinctRootsTriple v₁ v₂
    IsTzitzeicaCurveOn (spaceCurve x y z) I
      (-(v₁ * v₂ * (v₁ + v₂)) / ((v₂ - v₁) * (2 * v₁ + v₂) * (v₁ + 2 * v₂))) := by
  rw [distinctRootsTriple_def]
  dsimp only
  refine tzitzeicaCurve_of_global_ode le_top hI_open hI_conn hI_ne
    (distinctRootsTriple_contDiff v₁ v₂) (distinctRootsTriple_solves_ode v₁ v₂)
    (satisfiesWronskianNonvanishing_distinctRootsTriple hv₁ hv₂ hv₁₂_sum hv₁₂ h21 h12 I)
    fun t _ ↦ ?_
  rw [wronskian3_distinctRootsTriple]

/-- Zero-discriminant (`D = 0`) constant-coefficient Tzitzeica curve: for `v₁ ≠ 0`,
`doubleRootTriple v₁` parametrizes a Tzitzeica curve on any nonempty connected open `I ⊆ ℝ`
with curve constant `α = -2 / 9 * v₁`. -/
theorem example2b_isTzitzeicaCurve {v₁ : ℝ} (hv₁ : v₁ ≠ 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty) :
    let (x, y, z) := doubleRootTriple v₁
    IsTzitzeicaCurveOn (spaceCurve x y z) I (-2 / 9 * v₁) := by
  rw [doubleRootTriple_def]
  dsimp only
  refine tzitzeicaCurve_of_global_ode le_top hI_open hI_conn hI_ne
    (doubleRootTriple_contDiff v₁) (doubleRootTriple_solves_ode v₁)
    (satisfiesWronskianNonvanishing_doubleRootTriple hv₁ I) fun t _ ↦ ?_
  rw [wronskian3_doubleRootTriple]
  field_simp [hv₁]

/-- Negative-discriminant (`D < 0`) constant-coefficient Tzitzeica curve: for `m ≠ 0` and `n ≠ 0`,
`complexRootsTriple m n` parametrizes a Tzitzeica curve on any nonempty connected open `I ⊆ ℝ`
with curve constant `α = -(2 m (m^2 + n^2)) / (n (9 m^2 + n^2))`. -/
theorem example2c_isTzitzeicaCurve {m n : ℝ} (hm : m ≠ 0) (hn : n ≠ 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty) :
    let (x, y, z) := complexRootsTriple m n
    IsTzitzeicaCurveOn (spaceCurve x y z) I
      (-(2 * m * (m ^ 2 + n ^ 2)) / (n * (9 * m ^ 2 + n ^ 2))) := by
  rw [complexRootsTriple_def]
  dsimp only
  refine tzitzeicaCurve_of_global_ode le_top hI_open hI_conn hI_ne
    (complexRootsTriple_contDiff m n) (complexRootsTriple_solves_ode m n)
    (satisfiesWronskianNonvanishing_complexRootsTriple hm hn I) fun t _ ↦ ?_
  rw [wronskian3_complexRootsTriple]

/-- Concrete witness in the `D > 0` regime: `distinctRootsTriple 1 2` on `ℝ` with
`α = -3 / 10`. -/
theorem example2a_witness :
    let (x, y, z) := distinctRootsTriple 1 2
    IsTzitzeicaCurveOn (spaceCurve x y z) Set.univ (-3 / 10) := by
  have h := example2a_isTzitzeicaCurve (v₁ := 1) (v₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    isOpen_univ isPreconnected_univ ⟨0, mem_univ 0⟩
  have hnum : -(1 * 2 * ((1 : ℝ) + 2)) / ((2 - 1) * (2 * 1 + 2) * (1 + 2 * 2)) = -3 / 10 := by
    norm_num
  rwa [hnum] at h

/-- Concrete witness in the `D = 0` regime: `doubleRootTriple 1` on `ℝ` with `α = -2 / 9`. -/
theorem example2b_witness :
    let (x, y, z) := doubleRootTriple 1
    IsTzitzeicaCurveOn (spaceCurve x y z) Set.univ (-2 / 9) := by
  have h := example2b_isTzitzeicaCurve (v₁ := 1) (by norm_num)
    isOpen_univ isPreconnected_univ ⟨0, mem_univ 0⟩
  have hnum : (-2 / 9 : ℝ) * 1 = -2 / 9 := by norm_num
  rwa [hnum] at h

/-- Concrete witness in the `D < 0` regime: `complexRootsTriple 1 1` on `ℝ` with
`α = -2 / 5`. -/
theorem example2c_witness :
    let (x, y, z) := complexRootsTriple 1 1
    IsTzitzeicaCurveOn (spaceCurve x y z) Set.univ (-2 / 5) := by
  have h := example2c_isTzitzeicaCurve (m := 1) (n := 1) (by norm_num) (by norm_num)
    isOpen_univ isPreconnected_univ ⟨0, mem_univ 0⟩
  have hnum : -(2 * 1 * ((1 : ℝ) ^ 2 + 1 ^ 2)) / (1 * (9 * 1 ^ 2 + 1 ^ 2)) = -2 / 5 := by
    norm_num
  rwa [hnum] at h

end Example2

/-! ### 3. Airy Integral Tzitzeica Curve -/

section Example3

/-- Airy integral Tzitzeica curve: for any `δ ≠ 0` and nonempty connected open `I ⊆ ℝ`,
`airyIntegralTriple δ` parametrizes a Tzitzeica curve on `I` with curve constant
`α = π (Real.signedCbrt δ)^2`. -/
theorem example3_airy_isTzitzeicaCurve {δ : ℝ} (hδ : δ ≠ 0)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty) :
    let (x, y, z) := airyIntegralTriple δ
    IsTzitzeicaCurveOn (spaceCurve x y z) I (Real.pi * Real.signedCbrt δ ^ 2) := by
  rw [airyIntegralTriple_def]
  dsimp only
  refine tzitzeicaCurve_of_global_ode (by decide) hI_open hI_conn hI_ne
    (airyIntegralTriple_contDiff δ) (airyIntegralTriple_solves_ode δ)
    (satisfiesWronskianNonvanishing_airyIntegralTriple hδ I) fun t _ ↦ ?_
  rw [wronskian3_airyIntegralTriple]
  set l := Real.signedCbrt δ
  have hl : l ≠ 0 := mt Real.signedCbrt_eq_zero_iff.mp hδ
  have hcube : l ^ 3 = δ := Real.signedCbrt_pow_three δ
  rw [← hcube]
  field_simp [hl, Real.pi_ne_zero]

end Example3

end Papers.arxiv_2206_05673
