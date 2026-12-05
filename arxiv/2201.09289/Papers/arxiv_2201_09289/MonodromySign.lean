module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucio Guerra, "Note about holomorphic maps
   on a compact Riemann surface", arXiv:2201.09289, https://arxiv.org/abs/2201.09289. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Ramification
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Discs
import TauCeti.Analysis.Complex.RiemannSurface.Branch.FiberCount
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Analysis.Complex.RiemannSurface.Polynomial
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Data.Set.Restrict
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.Topology.Homotopy.Monodromy.BasepointChange
import TauCeti.Topology.Homotopy.Monodromy.PreimageComponents

/-!
# Monodromy-Sign Proof of Evenness of the Ramification Degree

Proves unconditionally under standard Lean axioms that any finite holomorphic map
`φ : FiniteHolomorphicMap X (OnePoint ℂ)` from a compact Hausdorff Riemann surface `X` to the
Riemann sphere has even ramification degree (`Even (ramificationDegree φ)`).

After rotating the target sphere so that all finite branch values have pairwise distinct real
parts, we enclose the finite branch values in a row of adjacent axis-aligned rectangles. Inside
each rectangle and in the inverted chart at `∞`, radial star-convexity and `Circle.degree` match
the rectangle boundary to a small loop around the puncture, whose monodromy permutation has
`orbitCount` equal to the fibre cardinality via `exists_disjoint_power_charts` and
`IsCoveringMap.sameCycleQuotientEquivZerothHomotopy`. Multiplicativity of `Equiv.Perm.sign` along
the strip decomposition yields `(-1) ^ ramificationDegree φ = 1` in `ℤˣ`.

## Main declarations

* `Papers.«arxiv-2201.09289».even_ramificationDegree_aux`: evenness of `ramificationDegree φ` for
  any finite holomorphic map `φ : FiniteHolomorphicMap X (OnePoint ℂ)`.

## Source correspondence

* Auxiliary topological parity proof supporting `Papers/arxiv-2201.09289/MainTheorem.lean` for
  `main.tex` (`arXiv:2201.09289`), Section 1.3.
-/

@[expose] public section

open Filter Function Metric OnePoint Set Topology
open scoped Manifold unitInterval

namespace Papers.arxiv_2201_09289

open TauCeti TauCeti.RiemannSurface

/-! ### Section 1: Angle lifts and winding number of a rectangle boundary -/

section RectangleDegree

/-- Complex normalization of `x + y * I` when `x > 0`, via `Circle.exp (arctan (y / x))`. -/
private theorem circleExp_arctan_div_of_re_pos {x y : ℝ} (hx : 0 < x) :
    (Circle.exp (Real.arctan (y / x)) : ℂ) =
      ((x : ℂ) + (y : ℂ) * Complex.I) / ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
  have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = √(x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hx0 : x ≠ 0 := hx.ne'
  have hsq : x * √(1 + (y / x) ^ 2) = √(x ^ 2 + y ^ 2) := by
    calc x * √(1 + (y / x) ^ 2) = √(x ^ 2) * √(1 + (y / x) ^ 2) := by rw [Real.sqrt_sq hx.le]
      _ = √(x ^ 2 * (1 + (y / x) ^ 2)) := (Real.sqrt_mul (sq_nonneg x) _).symm
      _ = √(x ^ 2 + y ^ 2) := by congr 1; field_simp
  have hrad : √(1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan, hnorm, ← hsq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, Complex.div_ofReal_re]
    field_simp; ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.ofReal_re,
      Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.div_ofReal_im]
    field_simp

private theorem circleExp_pi_add_of_neg {x y θ : ℝ}
    (h : (Circle.exp θ : ℂ) =
      (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) /
        ‖((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I‖) :
    (Circle.exp (Real.pi + θ) : ℂ) =
      ((x : ℂ) + (y : ℂ) * Complex.I) / ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
  have hneg : ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = -((x : ℂ) + (y : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hneg, norm_neg, neg_div] at h
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, h]; ring

private theorem circleExp_pi_add_arctan_div_of_re_neg {x y : ℝ} (hx : x < 0) :
    (Circle.exp (Real.pi + Real.arctan (y / x)) : ℂ) =
      ((x : ℂ) + (y : ℂ) * Complex.I) / ‖(x : ℂ) + (y : ℂ) * Complex.I‖ :=
  circleExp_pi_add_of_neg (by
    simpa [neg_div_neg_eq] using circleExp_arctan_div_of_re_pos (x := -x) (y := -y) (neg_pos.2 hx))

private theorem circleExp_pi_div_two_sub_arctan_div_of_im_pos {x y : ℝ} (hy : 0 < y) :
    (Circle.exp (Real.pi / 2 - Real.arctan (x / y)) : ℂ) =
      ((x : ℂ) + (y : ℂ) * Complex.I) / ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
  have hpos := circleExp_arctan_div_of_re_pos (x := y) (y := -x) hy
  have hrot : Complex.I * ((y : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) + (y : ℂ) * Complex.I := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hnorm : ‖(y : ℂ) + ((-x : ℝ) : ℂ) * Complex.I‖ = ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
    rw [← hrot, norm_mul, Complex.norm_I, one_mul]
  have hsplit : Real.pi / 2 - Real.arctan (x / y) = Real.pi / 2 + Real.arctan (-x / y) := by
    rw [neg_div, Real.arctan_neg]; ring
  rw [hsplit, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, hpos, hnorm, ← mul_div_assoc, hrot]

private theorem circleExp_three_pi_div_two_sub_arctan_div_of_im_neg {x y : ℝ} (hy : y < 0) :
    (Circle.exp (3 * Real.pi / 2 - Real.arctan (x / y)) : ℂ) =
      ((x : ℂ) + (y : ℂ) * Complex.I) / ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
  rw [show 3 * Real.pi / 2 - Real.arctan (x / y) =
      Real.pi + (Real.pi / 2 - Real.arctan (x / y)) by ring]
  exact circleExp_pi_add_of_neg (by
    simpa [neg_div_neg_eq] using
      circleExp_pi_div_two_sub_arctan_div_of_im_pos (x := -x) (y := -y) (neg_pos.2 hy))

/-- The closed axis-aligned rectangle `[x₁, x₂] × [y₁, y₂]` in `ℂ`. -/
private def closedRect (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂}

private theorem convex_closedRect (x₁ x₂ y₁ y₂ : ℝ) : Convex ℝ (closedRect x₁ x₂ y₁ y₂) := by
  rintro z ⟨hz1, hz2, hz3, hz4⟩ w ⟨hw1, hw2, hw3, hw4⟩ a b ha hb hab
  have hle {u v c : ℝ} (hu : c ≤ u) (hv : c ≤ v) : c ≤ a * u + b * v := by
    calc c = a * c + b * c := by linear_combination -c * hab
      _ ≤ a * u + b * v :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  have hge {u v c : ℝ} (hu : u ≤ c) (hv : v ≤ c) : a * u + b * v ≤ c := by
    calc a * u + b * v ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = c := by linear_combination c * hab
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  exacts [hle hz1 hw1, hge hz2 hw2, hle hz3 hw3, hge hz4 hw4]

private theorem ball_subset_closedRect {x₁ x₂ y₁ y₂ : ℝ} {a : ℂ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) :
    ∃ r > 0, ball a r ⊆ closedRect x₁ x₂ y₁ y₂ := by
  refine ⟨min (min (a.re - x₁) (x₂ - a.re)) (min (a.im - y₁) (y₂ - a.im)), by positivity, ?_⟩
  intro z hz; rw [mem_ball, Complex.dist_eq] at hz
  have h1 := lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - a)) hz
  have h2 := lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - a)) hz
  simp only [lt_min_iff, abs_lt] at h1 h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A straight-line segment in `ℂ` from `z` to `w`. -/
private noncomputable def segC (z w : ℂ) : Path z w where
  toFun t := (1 - (t : ℝ)) • z + (t : ℝ) • w
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem segC_apply (z w : ℂ) (t : I) :
    segC z w t = (1 - (t : ℝ)) • z + (t : ℝ) • w := rfl

private theorem segC_symm (z w : ℂ) : (segC z w).symm = segC w z := by
  ext t; simp [segC_apply, unitInterval.coe_symm_eq]; ring

/-- Counterclockwise four-segment boundary loop of `closedRect x₁ x₂ y₁ y₂` in `ℂ`, based at the
bottom-left corner `x₁ + y₁ * I`. -/
private noncomputable def rectLoopC (x₁ x₂ y₁ y₂ : ℝ) :
    Path ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) :=
  let c00 : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * Complex.I; let c10 : ℂ := (x₂ : ℂ) + (y₁ : ℂ) * Complex.I
  let c11 : ℂ := (x₂ : ℂ) + (y₂ : ℂ) * Complex.I; let c01 : ℂ := (x₁ : ℂ) + (y₂ : ℂ) * Complex.I
  (segC c00 c10).trans ((segC c10 c11).trans ((segC c11 c01).trans (segC c01 c00)))

private theorem segC_horiz_mem_closedRect {x₁ x₂ y₁ y₂ y : ℝ}
    (hx : x₁ ≤ x₂) (hy1 : y₁ ≤ y) (hy2 : y ≤ y₂) (t : I) :
    segC ((x₁ : ℂ) + (y : ℂ) * Complex.I) ((x₂ : ℂ) + (y : ℂ) * Complex.I) t ∈
      closedRect x₁ x₂ y₁ y₂ := by
  have ht0 := t.2.1; have ht1 := t.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [segC_apply, Complex.real_smul] <;> nlinarith

private theorem segC_vert_mem_closedRect {x₁ x₂ y₁ y₂ x : ℝ}
    (hx1 : x₁ ≤ x) (hx2 : x ≤ x₂) (hy : y₁ ≤ y₂) (t : I) :
    segC ((x : ℂ) + (y₁ : ℂ) * Complex.I) ((x : ℂ) + (y₂ : ℂ) * Complex.I) t ∈
      closedRect x₁ x₂ y₁ y₂ := by
  have ht0 := t.2.1; have ht1 := t.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [segC_apply, Complex.real_smul] <;> nlinarith

private theorem rectLoopC_mem_closedRect_diff {x₁ x₂ y₁ y₂ : ℝ} {a : ℂ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) (t : I) :
    rectLoopC x₁ x₂ y₁ y₂ t ∈ closedRect x₁ x₂ y₁ y₂ \ {a} := by
  have hx : x₁ ≤ x₂ := by linarith
  have hy : y₁ ≤ y₂ := by linarith
  dsimp only [rectLoopC]; simp only [Path.trans_apply]
  split_ifs
  · refine ⟨segC_horiz_mem_closedRect hx le_rfl hy _, fun ha ↦ ?_⟩
    have := congrArg Complex.im ha; simp [segC_apply, Complex.real_smul] at this; linarith
  · refine ⟨segC_vert_mem_closedRect hx le_rfl hy _, fun ha ↦ ?_⟩
    have := congrArg Complex.re ha; simp [segC_apply, Complex.real_smul] at this; linarith
  · rw [← segC_symm]
    refine ⟨segC_horiz_mem_closedRect hx hy le_rfl _, fun ha ↦ ?_⟩
    have := congrArg Complex.im ha; simp [segC_apply, Complex.real_smul] at this; linarith
  · rw [← segC_symm]
    refine ⟨segC_vert_mem_closedRect le_rfl hx hy _, fun ha ↦ ?_⟩
    have := congrArg Complex.re ha; simp [segC_apply, Complex.real_smul] at this; linarith

/-- The counterclockwise boundary loop of `closedRect x₁ x₂ y₁ y₂` around an interior point `a`
has `Circle.degree = 1` under the direction map `a.directionFrom (closedRect x₁ x₂ y₁ y₂)`. -/
private theorem degree_rectLoop_directionFrom {x₁ x₂ y₁ y₂ : ℝ} {a : ℂ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂)
    {p : ↥(closedRect x₁ x₂ y₁ y₂ \ {a})}
    (γ : Path p p) (hγ : ∀ t, (γ t : ℂ) = rectLoopC x₁ x₂ y₁ y₂ t) :
    Circle.degree (γ.map (a.directionFrom (closedRect x₁ x₂ y₁ y₂)).continuous) = 1 := by
  let R := closedRect x₁ x₂ y₁ y₂; let d := a.directionFrom R
  have hx : x₁ ≤ x₂ := by linarith
  have hy : y₁ ≤ y₂ := by linarith
  have hcor {u v : ℝ} (hu1 : x₁ ≤ u) (hu2 : u ≤ x₂) (hv1 : y₁ ≤ v) (hv2 : v ≤ y₂)
      (hne : u ≠ a.re) : (u : ℂ) + (v : ℂ) * Complex.I ∈ R \ {a} :=
    ⟨⟨by simpa, by simpa, by simpa, by simpa⟩, fun h ↦ hne (by simpa using congrArg Complex.re h)⟩
  let p00 : ↥(R \ {a}) := ⟨(x₁ : ℂ) + (y₁ : ℂ) * Complex.I, hcor le_rfl hx le_rfl hy hx₁.ne⟩
  let p10 : ↥(R \ {a}) := ⟨(x₂ : ℂ) + (y₁ : ℂ) * Complex.I, hcor hx le_rfl le_rfl hy hx₂.ne'⟩
  let p11 : ↥(R \ {a}) := ⟨(x₂ : ℂ) + (y₂ : ℂ) * Complex.I, hcor hx le_rfl hy le_rfl hx₂.ne'⟩
  let p01 : ↥(R \ {a}) := ⟨(x₁ : ℂ) + (y₂ : ℂ) * Complex.I, hcor le_rfl hx hy le_rfl hx₁.ne⟩
  let eBot : Path p00 p10 := (segC p00.1 p10.1).codRestrict fun t ↦
    ⟨segC_horiz_mem_closedRect hx le_rfl hy t, fun ha ↦ by
      have := congrArg Complex.im ha
      simp [segC_apply, Complex.real_smul, p00, p10] at this; linarith⟩
  let eRight : Path p10 p11 := (segC p10.1 p11.1).codRestrict fun t ↦
    ⟨segC_vert_mem_closedRect hx le_rfl hy t, fun ha ↦ by
      have := congrArg Complex.re ha
      simp [segC_apply, Complex.real_smul, p10, p11] at this; linarith⟩
  let eTop : Path p11 p01 := (segC p11.1 p01.1).codRestrict fun t ↦ by
    rw [← segC_symm]
    exact ⟨segC_horiz_mem_closedRect hx hy le_rfl _, fun ha ↦ by
      have := congrArg Complex.im ha
      simp [segC_apply, Complex.real_smul, p11, p01] at this; linarith⟩
  let eLeft : Path p01 p00 := (segC p01.1 p00.1).codRestrict fun t ↦ by
    rw [← segC_symm]
    exact ⟨segC_vert_mem_closedRect le_rfl hx hy _, fun ha ↦ by
      have := congrArg Complex.re ha
      simp [segC_apply, Complex.real_smul, p01, p00] at this; linarith⟩
  let loop : Path p00 p00 := eBot.trans (eRight.trans (eTop.trans eLeft))
  have hloop_coe : ∀ t, (loop t : ℂ) = rectLoopC x₁ x₂ y₁ y₂ t := fun t ↦ by
    dsimp only [loop, rectLoopC]; simp only [Path.trans_apply]
    split_ifs <;> exact Path.codRestrict_coe ..
  have hdeg_eq : Circle.angleChange (γ.map d.continuous) =
      Circle.angleChange (loop.map d.continuous) :=
    Circle.angleChange_congr _ _ fun t ↦ by
      simp only [Path.map_coe, Function.comp_apply]
      congr 1; exact Subtype.ext ((hγ t).trans (hloop_coe t).symm)
  set L : ℝ := x₁ - a.re; set R' : ℝ := x₂ - a.re
  set B : ℝ := y₁ - a.im; set T : ℝ := y₂ - a.im
  have hL : L < 0 := sub_neg.2 hx₁; have hR' : 0 < R' := sub_pos.2 hx₂
  have hB : B < 0 := sub_neg.2 hy₁; have hT : 0 < T := sub_pos.2 hy₂
  have hBot : Circle.angleChange (eBot.map d.continuous) =
      (3 * Real.pi / 2 - Real.arctan (R' / B)) - (3 * Real.pi / 2 - Real.arctan (L / B)) := by
    simpa using Circle.angleChange_eq_sub (eBot.map d.continuous)
      (θ := fun t ↦ 3 * Real.pi / 2 - Real.arctan (((1 - (t : ℝ)) * L + t * R') / B)) (by fun_prop)
      fun t ↦ Subtype.ext (by
        simp only [Path.map_coe, Function.comp_apply, d, Complex.coe_directionFrom_apply]
        have he : (eBot t : ℂ) = segC p00.1 p10.1 t := Path.codRestrict_coe ..
        rw [he, show segC p00.1 p10.1 t - a =
            (((1 - (t : ℝ)) * L + t * R' : ℝ) : ℂ) + (B : ℂ) * Complex.I by
          apply Complex.ext <;> simp [segC_apply, p00, p10, L, R', B, Complex.real_smul] <;> ring]
        exact circleExp_three_pi_div_two_sub_arctan_div_of_im_neg hB)
  have hRight : Circle.angleChange (eRight.map d.continuous) =
      Real.arctan (T / R') - Real.arctan (B / R') := by
    simpa using Circle.angleChange_eq_sub (eRight.map d.continuous)
      (θ := fun t ↦ Real.arctan (((1 - (t : ℝ)) * B + t * T) / R')) (by fun_prop)
      fun t ↦ Subtype.ext (by
        simp only [Path.map_coe, Function.comp_apply, d, Complex.coe_directionFrom_apply]
        have he : (eRight t : ℂ) = segC p10.1 p11.1 t := Path.codRestrict_coe ..
        rw [he, show segC p10.1 p11.1 t - a =
            (R' : ℂ) + (((1 - (t : ℝ)) * B + t * T : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [segC_apply, p10, p11, R', B, T, Complex.real_smul] <;> ring]
        exact circleExp_arctan_div_of_re_pos hR')
  have hTop : Circle.angleChange (eTop.map d.continuous) =
      (Real.pi / 2 - Real.arctan (L / T)) - (Real.pi / 2 - Real.arctan (R' / T)) := by
    simpa using Circle.angleChange_eq_sub (eTop.map d.continuous)
      (θ := fun t ↦ Real.pi / 2 - Real.arctan (((1 - (t : ℝ)) * R' + t * L) / T)) (by fun_prop)
      fun t ↦ Subtype.ext (by
        simp only [Path.map_coe, Function.comp_apply, d, Complex.coe_directionFrom_apply]
        have he : (eTop t : ℂ) = segC p11.1 p01.1 t := Path.codRestrict_coe ..
        rw [he, show segC p11.1 p01.1 t - a =
            (((1 - (t : ℝ)) * R' + t * L : ℝ) : ℂ) + (T : ℂ) * Complex.I by
          apply Complex.ext <;> simp [segC_apply, p11, p01, L, R', T, Complex.real_smul] <;> ring]
        exact circleExp_pi_div_two_sub_arctan_div_of_im_pos hT)
  have hLeft : Circle.angleChange (eLeft.map d.continuous) =
      (Real.pi + Real.arctan (B / L)) - (Real.pi + Real.arctan (T / L)) := by
    simpa using Circle.angleChange_eq_sub (eLeft.map d.continuous)
      (θ := fun t ↦ Real.pi + Real.arctan (((1 - (t : ℝ)) * T + t * B) / L)) (by fun_prop)
      fun t ↦ Subtype.ext (by
        simp only [Path.map_coe, Function.comp_apply, d, Complex.coe_directionFrom_apply]
        have he : (eLeft t : ℂ) = segC p01.1 p00.1 t := Path.codRestrict_coe ..
        rw [he, show segC p01.1 p00.1 t - a =
            (L : ℂ) + (((1 - (t : ℝ)) * T + t * B : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [segC_apply, p01, p00, L, B, T, Complex.real_smul] <;> ring]
        exact circleExp_pi_add_arctan_div_of_re_neg hL)
  have hsum : Circle.angleChange (loop.map d.continuous) = 2 * Real.pi := by
    simp only [loop, Path.map_trans, Circle.angleChange_trans, hBot, hRight, hTop, hLeft]
    have hc1 : Real.arctan (B / R') = -(Real.pi / 2) - Real.arctan (R' / B) := by
      simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hR' hB)
    have hc2 : Real.arctan (R' / T) = Real.pi / 2 - Real.arctan (T / R') := by
      simpa [inv_div] using Real.arctan_inv_of_pos (div_pos hT hR')
    have hc3 : Real.arctan (T / L) = -(Real.pi / 2) - Real.arctan (L / T) := by
      simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hL hT)
    have hc4 : Real.arctan (B / L) = Real.pi / 2 - Real.arctan (L / B) := by
      simpa [inv_div] using Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hL hB)
    linarith
  have hdeg := Circle.angleChange_eq_degree_mul (γ.map d.continuous)
  rw [hdeg_eq, hsum] at hdeg
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact Int.cast_injective (α := ℝ)
    (mul_right_cancel₀ h2pi (by rw [Int.cast_one, one_mul]; exact hdeg.symm))

end RectangleDegree

/-! ### Section 2: Path-homotopy strip decomposition in the punctured sphere -/

section StripDecomposition

private def horizPt {S : Set (OnePoint ℂ)} {y : ℝ}
    (hy : ∀ x : ℝ, ((x + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ) (x : ℝ) : ↥Sᶜ :=
  ⟨((x + y * Complex.I : ℂ) : OnePoint ℂ), hy x⟩

private noncomputable def horizSeg {S : Set (OnePoint ℂ)} {y : ℝ}
    (hy : ∀ x : ℝ, ((x + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ) (a b : ℝ) :
    Path (horizPt hy a) (horizPt hy b) where
  toFun t := horizPt hy ((1 - (t : ℝ)) * a + t * b)
  continuous_toFun := Continuous.subtype_mk (OnePoint.continuous_coe.comp (by fun_prop)) _
  source' := Subtype.ext (by simp [horizPt])
  target' := Subtype.ext (by simp [horizPt])

private theorem horizSeg_apply {S : Set (OnePoint ℂ)} {y : ℝ}
    (hy : ∀ x : ℝ, ((x + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ) (a b : ℝ) (t : I) :
    horizSeg hy a b t = horizPt hy ((1 - (t : ℝ)) * a + t * b) := rfl

private noncomputable def vertSeg {S : Set (OnePoint ℂ)} {y_bot y_top : ℝ}
    (hbot : ∀ x : ℝ, ((x + y_bot * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ)
    (htop : ∀ x : ℝ, ((x + y_top * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ)
    {x : ℝ} (hvert : ∀ y : ℝ, ((x + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ) :
    Path (horizPt hbot x) (horizPt htop x) where
  toFun t :=
    ⟨(((x : ℂ) + (((1 - (t : ℝ)) * y_bot + t * y_top : ℝ) : ℂ) * Complex.I : ℂ) :
      OnePoint ℂ), hvert _⟩
  continuous_toFun := Continuous.subtype_mk (OnePoint.continuous_coe.comp (by fun_prop)) _
  source' := Subtype.ext (by simp [horizPt])
  target' := Subtype.ext (by simp [horizPt])

private noncomputable def gridRect {S : Set (OnePoint ℂ)} {k : ℕ}
    {m : Fin (k + 1) → ℝ} {y_bot y_top : ℝ}
    (hbot : ∀ x : ℝ, ((x + y_bot * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ)
    (htop : ∀ x : ℝ, ((x + y_top * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ)
    (hvert : ∀ (i : Fin (k + 1)) (y : ℝ), ((m i + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ)
    (i j : Fin (k + 1)) :
    Path (horizPt hbot (m i)) (horizPt hbot (m i)) :=
  (horizSeg hbot (m i) (m j)).trans
    ((vertSeg hbot htop (hvert j)).trans
      ((horizSeg htop (m j) (m i)).trans (vertSeg hbot htop (hvert i)).symm))

/-- Two collinear horizontal segments on `{im = y}` concatenate up to path homotopy in `Sᶜ`. -/
private theorem horiz_trans_homotopic {S : Set (OnePoint ℂ)} {y : ℝ}
    (hy : ∀ x : ℝ, ((x + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ) (x₀ x₁ x₂ : ℝ) :
    ((horizSeg hy x₀ x₁).trans (horizSeg hy x₁ x₂)).Homotopic (horizSeg hy x₀ x₂) := by
  let γ₁ := (horizSeg hy x₀ x₁).trans (horizSeg hy x₁ x₂)
  let r₁ (t : I) : ℝ :=
    if (t : ℝ) ≤ 1 / 2 then (1 - 2 * (t : ℝ)) * x₀ + (2 * (t : ℝ)) * x₁
    else (1 - (2 * (t : ℝ) - 1)) * x₁ + (2 * (t : ℝ) - 1) * x₂
  have hr₁_cont : Continuous r₁ :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
      fun t ht ↦ by simp [ht]
  have hγ₁_eq (t : I) : γ₁ t = horizPt hy (r₁ t) := by
    dsimp only [γ₁, r₁]; rw [Path.trans_apply]; split_ifs <;> rfl
  refine ⟨{
    toFun p := horizPt hy ((1 - (p.1 : ℝ)) * r₁ p.2 + (p.1 : ℝ) * ((1 - (p.2 : ℝ)) * x₀ + p.2 * x₂))
    continuous_toFun := Continuous.subtype_mk (OnePoint.continuous_coe.comp (by fun_prop)) _
    map_zero_left t := by simpa using (hγ₁_eq t).symm
    map_one_left t := by simp [horizSeg_apply]
    prop' s t ht := by
      rcases ht with rfl | rfl
      · have hr0 : r₁ 0 = x₀ := by simp [r₁]
        rw [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.source]
        congr 1; simp [hr0]; ring
      · have hr1 : r₁ 1 = x₂ := by simp [r₁]; norm_num
        rw [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.target]
        congr 1; simp [hr1]; ring }⟩

/-- A degenerate horizontal segment from `x` to `x` is homotopic to `Path.refl`. -/
private theorem horiz_self_homotopic {S : Set (OnePoint ℂ)} {y : ℝ}
    (hy : ∀ x : ℝ, ((x + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ) (x : ℝ) :
    (horizSeg hy x x).Homotopic (Path.refl (horizPt hy x)) := by
  have heq : horizSeg hy x x = Path.refl (horizPt hy x) := by
    ext t
    change ((↑((1 - (t : ℝ)) * x + (t : ℝ) * x) + (y : ℂ) * Complex.I : ℂ) : OnePoint ℂ) =
      ((x + y * Complex.I : ℂ) : OnePoint ℂ)
    rw [show (1 - (t : ℝ)) * x + (t : ℝ) * x = x by ring]
  rw [heq]

/-- Given a strip grid `m : Fin (k + 1) → ℝ` and horizontal bounds `y_bot`, `y_top` whose grid lines
avoid `S`, the image in any commutative monoid `A` of the outer rectangle loop under a homomorphism
from `π₁(Sᶜ, p₀)` equals the product over `j : Fin k` of the conjugated strip rectangle loops. -/
private theorem map_outerRect_eq_prod_strips {S : Set (OnePoint ℂ)} {k : ℕ}
    {m : Fin (k + 1) → ℝ} {y_bot y_top : ℝ}
    (hbot : ∀ x : ℝ, ((x + y_bot * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ)
    (htop : ∀ x : ℝ, ((x + y_top * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ)
    (hvert : ∀ (i : Fin (k + 1)) (y : ℝ), ((m i + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ)
    {A : Type*} [CommMonoid A]
    (Φ : FundamentalGroup ↥Sᶜ (horizPt hbot (m 0)) →* A) :
    Φ (FundamentalGroup.fromPath (.mk (gridRect hbot htop hvert 0 (Fin.last k)))) =
      ∏ j : Fin k, Φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath
        (horizSeg hbot (m 0) (m j.castSucc))).symm
        (FundamentalGroup.fromPath (.mk (gridRect hbot htop hvert j.castSucc j.succ)))) := by
  let qBot (a b : ℝ) : Path.Homotopic.Quotient (horizPt hbot a) (horizPt hbot b) :=
    .mk (horizSeg hbot a b)
  let qTop (a b : ℝ) : Path.Homotopic.Quotient (horizPt htop a) (horizPt htop b) :=
    .mk (horizSeg htop a b)
  let qV (i : Fin (k + 1)) : Path.Homotopic.Quotient (horizPt hbot (m i)) (horizPt htop (m i)) :=
    .mk (vertSeg hbot htop (hvert i))
  let qRect (i j : Fin (k + 1)) : FundamentalGroup ↥Sᶜ (horizPt hbot (m i)) :=
    FundamentalGroup.fromPath (.mk (gridRect hbot htop hvert i j))
  let gStrip (j : Fin k) : FundamentalGroup ↥Sᶜ (horizPt hbot (m 0)) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (horizSeg hbot (m 0) (m j.castSucc))).symm
      (qRect j.castSucc j.succ)
  have hcancel {a b c : ↥Sᶜ} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
      p.symm.trans (p.trans q) = q := by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hstep (j : Fin k) : qRect 0 j.succ = qRect 0 j.castSucc * gStrip j := by
    apply CategoryTheory.End.ext
    change (qRect 0 j.succ).asHom = (gStrip j).asHom.trans (qRect 0 j.castSucc).asHom
    have hg : (gStrip j).asHom =
        (qBot (m 0) (m j.castSucc)).trans
          ((qRect j.castSucc j.succ).asHom.trans (qBot (m 0) (m j.castSucc)).symm) := by
      simp only [gStrip, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]; rfl
    have hr (a b : Fin (k + 1)) : (qRect a b).asHom =
        (qBot (m a) (m b)).trans ((qV b).trans ((qTop (m b) (m a)).trans (qV a).symm)) := rfl
    have hbt : (qBot (m 0) (m j.castSucc)).trans (qBot (m j.castSucc) (m j.succ)) =
        qBot (m 0) (m j.succ) :=
      Quotient.sound (horiz_trans_homotopic hbot (m 0) (m j.castSucc) (m j.succ))
    have htt : (qTop (m j.succ) (m j.castSucc)).trans (qTop (m j.castSucc) (m 0)) =
        qTop (m j.succ) (m 0) :=
      Quotient.sound (horiz_trans_homotopic htop (m j.succ) (m j.castSucc) (m 0))
    rw [hg, hr 0 j.succ, hr j.castSucc j.succ, hr 0 j.castSucc]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [hcancel, hcancel, ← Path.Homotopic.Quotient.trans_assoc (qTop (m j.succ) (m j.castSucc)),
      htt, ← Path.Homotopic.Quotient.trans_assoc (qBot (m 0) (m j.castSucc)), hbt]
  have hzero : qRect 0 0 = 1 := by
    apply CategoryTheory.End.ext
    have hb0 : qBot (m 0) (m 0) = Path.Homotopic.Quotient.refl (horizPt hbot (m 0)) :=
      Quotient.sound (horiz_self_homotopic hbot (m 0))
    have ht0 : qTop (m 0) (m 0) = Path.Homotopic.Quotient.refl (horizPt htop (m 0)) :=
      Quotient.sound (horiz_self_homotopic htop (m 0))
    change (qBot (m 0) (m 0)).trans ((qV 0).trans ((qTop (m 0) (m 0)).trans (qV 0).symm)) =
      Path.Homotopic.Quotient.refl (horizPt hbot (m 0))
    rw [hb0, ht0, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_symm]
  suffices ∀ (n : ℕ) (hn : n ≤ k),
      Φ (qRect 0 ⟨n, Nat.lt_succ_of_le hn⟩) =
        ∏ j : Fin n, Φ (gStrip ⟨j.1, lt_of_lt_of_le j.2 hn⟩) by
    exact this k le_rfl
  intro n
  induction n with
  | zero => intro _; simp [hzero]
  | succ n ih =>
    intro hn
    have hlt : n < k := Nat.lt_of_succ_le hn
    let jn : Fin k := ⟨n, hlt⟩
    have hs : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (k + 1)) = jn.succ := rfl
    have hc : (⟨n, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ : Fin (k + 1)) = jn.castSucc := rfl
    rw [hs, hstep jn, map_mul, ← hc, ih (Nat.le_of_lt hlt), Fin.prod_univ_castSucc]; rfl

end StripDecomposition

/-! ### Section 3: Local monodromy sign via disjoint power charts -/

section LocalMonodromy

/-- A homeomorphism induces an equivalence on `ZerothHomotopy`. -/
private noncomputable def homeomorphZerothHomotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ZerothHomotopy X ≃ ZerothHomotopy Y :=
  Quotient.congr e.toEquiv fun x y ↦
    ⟨fun ⟨γ⟩ ↦ ⟨γ.map e.continuous⟩, fun ⟨γ⟩ ↦ by
      have h : Joined (e.symm (e x)) (e.symm (e y)) := ⟨γ.map e.symm.continuous⟩
      exact (by simpa using h : Joined x y)⟩

/-- A pairwise disjoint union of open nonempty path-connected subsets has `ZerothHomotopy` in
bijection with its index type. -/
private noncomputable def zerothHomotopyIUnionEquiv {X ι : Type*} [TopologicalSpace X]
    {A : ι → Set X} (hopen : ∀ i, IsOpen (A i)) (hpc : ∀ i, IsPathConnected (A i))
    (hdisj : Pairwise (Disjoint on A)) :
    ZerothHomotopy ↥(⋃ i, A i) ≃ ι := by
  classical
  let pt (i : ι) : ↥(⋃ j, A j) :=
    ⟨(hpc i).nonempty.some, mem_iUnion.2 ⟨i, (hpc i).nonempty.some_mem⟩⟩
  refine (Equiv.ofBijective (fun i : ι ↦ ZerothHomotopy.mk (pt i)) ⟨?_, ?_⟩).symm
  · intro i j hij
    obtain ⟨γ⟩ : Joined (pt i) (pt j) := Quotient.exact hij
    let U : Set ↥(⋃ k, A k) := Subtype.val ⁻¹' A i
    have hU_closed : IsClosed U := by
      rw [← isOpen_compl_iff]
      have hcompl : Uᶜ = Subtype.val ⁻¹' (⋃ k ∈ ({i}ᶜ : Set ι), A k) := by
        ext ⟨z, hz⟩
        simp only [U, mem_compl_iff, mem_preimage, mem_iUnion, mem_singleton_iff]
        refine ⟨fun hzi ↦ ?_, fun ⟨k, hki, hzk⟩ hzi ↦ Set.disjoint_left.1 (hdisj hki) hzk hzi⟩
        obtain ⟨k, hzk⟩ := mem_iUnion.1 hz; exact ⟨k, fun hki ↦ hzi (hki ▸ hzk), hzk⟩
      rw [hcompl]; exact (isOpen_biUnion fun k _ ↦ hopen k).preimage continuous_subtype_val
    have hpre : IsClopen (γ ⁻¹' U) :=
      IsClopen.preimage ⟨hU_closed, (hopen i).preimage continuous_subtype_val⟩ γ.continuous
    have hj_mem : (pt j : X) ∈ A i := by
      have h1 : (1 : I) ∈ γ ⁻¹' U := by
        rw [hpre.eq_univ ⟨0, by simpa [U, pt] using (hpc i).nonempty.some_mem⟩]; trivial
      simpa only [mem_preimage, Path.target, U] using h1
    by_contra hne; exact Set.disjoint_left.1 (hdisj hne) hj_mem (hpc j).nonempty.some_mem
  · intro c; induction c with
    | mk z =>
      obtain ⟨i, hzi⟩ := mem_iUnion.1 z.2
      exact ⟨i, Quotient.sound ((joinedIn_iff_joined (pt i).2 z.2).1
        (((hpc i).joinedIn _ (hpc i).nonempty.some_mem _ hzi).mono (subset_iUnion A i)))⟩

/-- Continuous map sending `V \ {e' y}` into `Sᶜ` via `e'.symm`. -/
private noncomputable def chartSymmToCompl {S : Set (OnePoint ℂ)} {y : OnePoint ℂ}
    {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ} {V : Set ℂ}
    (hVt : V ⊆ e'.target) (hVS : e'.symm '' (V \ {e' y}) ⊆ Sᶜ) :
    C(↥(V \ {e' y}), ↥Sᶜ) where
  toFun z := ⟨e'.symm (z : ℂ), hVS ⟨z, z.2, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk
    ((e'.symm.continuousOn.comp_continuous continuous_subtype_val) fun z ↦ hVt z.2.1) _

/-- Monodromy signs agree for pointwise-equal loops based at equal points. -/
private theorem sign_monodromyPerm_eq_of_loop_eq {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p) {b₁ b₂ : B}
    (hb : b₁ = b₂) (γ₁ : Path b₁ b₁) (γ₂ : Path b₂ b₂) (hγ : ∀ t, γ₁ t = γ₂ t)
    [Fintype ↥(p ⁻¹' {b₁})] [DecidableEq ↥(p ⁻¹' {b₁})]
    [Fintype ↥(p ⁻¹' {b₂})] [DecidableEq ↥(p ⁻¹' {b₂})] :
    Equiv.Perm.sign (hp.monodromyPerm b₁ (FundamentalGroup.fromPath (.mk γ₁))) =
      Equiv.Perm.sign (hp.monodromyPerm b₂ (FundamentalGroup.fromPath (.mk γ₂))) := by
  subst hb; have hpath : γ₁ = γ₂ := Path.ext (funext hγ); subst hpath; convert rfl

/-- Finite fiber `Fintype` instance for the covering restriction of a finite holomorphic map. -/
@[instance_reducible]
private noncomputable def restrictFiberFintype {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (φ : FiniteHolomorphicMap X (OnePoint ℂ)) (S : Set (OnePoint ℂ)) (b : ↥Sᶜ) :
    Fintype ↥(Sᶜ.restrictPreimage φ ⁻¹' {b}) :=
  have : Finite ↥(Sᶜ.restrictPreimage φ ⁻¹' {b}) :=
    (Sᶜ.finite_preimage_restrictPreimage_iff.2 (by simpa using φ.finite_fiber b)).to_subtype
  Fintype.ofFinite _

/-- Unified local monodromy sign computation at any puncture `y ∈ S` in a target chart `e'`:
any loop in a punctured star-convex neighbourhood `V \ {e' y}` of winding number `±1` induces a
monodromy permutation on `φ⁻¹(v)` whose sign is `(-1) ^ ∑_{φ x = y} (localMultiplicity φ x - 1)`.
-/
private theorem sign_monodromyPerm_of_puncturedStarConvex
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [T2Space X]
    (φ : FiniteHolomorphicMap X (OnePoint ℂ))
    {S : Set (OnePoint ℂ)} (hS : φ.branchValues ⊆ S)
    {y : OnePoint ℂ} {e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ)) (hy : y ∈ e'.source)
    {V : Set ℂ} {r₀ : ℝ} (hV : StarConvex ℝ (e' y) V) (hr₀ : 0 < r₀)
    (hball : ball (e' y) r₀ ⊆ V) (hVt : V ⊆ e'.target)
    (hVS : e'.symm '' (V \ {e' y}) ⊆ Sᶜ)
    {v : ↥(V \ {e' y})} (γ : Path v v)
    (hdeg : Circle.degree (γ.map ((e' y).directionFrom V).continuous) = 1 ∨
      Circle.degree (γ.map ((e' y).directionFrom V).continuous) = -1)
    [Fintype ↥(Sᶜ.restrictPreimage φ ⁻¹' {chartSymmToCompl hVt hVS v})]
    [DecidableEq ↥(Sᶜ.restrictPreimage φ ⁻¹' {chartSymmToCompl hVt hVS v})] :
    Equiv.Perm.sign ((φ.isCoveringMap_restrictPreimage_compl hS).monodromyPerm
      (chartSymmToCompl hVt hVS v)
      (FundamentalGroup.fromPath (.mk (γ.map (chartSymmToCompl hVt hVS).continuous)))) =
      (-1 : ℤˣ) ^ (∑ x ∈ (φ.finite_fiber y).toFinset, (localMultiplicity φ x - 1)) := by
  classical
  let p := Sᶜ.restrictPreimage φ
  let hp : IsCoveringMap p := φ.isCoveringMap_restrictPreimage_compl hS
  let mapV : C(↥(V \ {e' y}), ↥Sᶜ) := chartSymmToCompl hVt hVS
  let vS : ↥Sᶜ := mapV v
  have hm_pos (x : X) : 0 < localMultiplicity φ x := localMultiplicity_pos φ x
  -- Step 1: Obtain disjoint power charts over a small disc around `y`, and shrink inside `ball r₀`.
  obtain ⟨δ, e, r, hδ, -, hchart, hedisj, hpre_open, -⟩ :=
    exists_disjoint_power_charts φ.holomorphic φ.not_eventuallyConst he' hy
      (fun _ ↦ univ) (fun _ ↦ univ_mem)
  let δ' : ℝ := min δ (r₀ / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (half_pos hr₀)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_lt_r₀ : δ' < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  let r' (x : φ ⁻¹' {y}) : ℝ := δ' ^ (localMultiplicity φ x : ℝ)⁻¹
  have hr'_pos (x : φ ⁻¹' {y}) : 0 < r' x := Real.rpow_pos_of_pos hδ'_pos _
  have hr'_pow (x : φ ⁻¹' {y}) : r' x ^ localMultiplicity φ x = δ' :=
    Real.rpow_inv_natCast_pow hδ'_pos.le (hm_pos x).ne'
  have hr'_le (x : φ ⁻¹' {y}) : r' x ≤ r x :=
    le_of_pow_le_pow_left₀ (hm_pos x).ne' (hchart x).2.2.2.2.1.le
      (by rw [hr'_pow x, (hchart x).2.2.2.2.2.1]; exact hδ'_le)
  have hr'_sub (x : φ ⁻¹' {y}) : ball (0 : ℂ) (r' x) ⊆ (e x).target :=
    (ball_subset_ball (hr'_le x)).trans (ball_subset_closedBall.trans (hchart x).2.2.2.2.2.2.1)
  have hpow_at (x : φ ⁻¹' {y}) {w : ℂ} (hw : w ∈ (e x).target) :
      φ ((e x).symm w) ∈ e'.source ∧ e' (φ ((e x).symm w)) - e' y = w ^ localMultiplicity φ x := by
    simpa only [(e x).right_inv hw] using (hchart x).2.2.2.2.2.2.2 _ ((e x).map_target hw)
  have hpre_open' : φ ⁻¹' (e'.source ∩ e' ⁻¹' ball (e' y) δ') =
      ⋃ x : φ ⁻¹' {y}, (e x).symm '' ball 0 (r' x) := by
    ext z; simp only [mem_preimage, mem_inter_iff, mem_ball, Complex.dist_eq, mem_iUnion, mem_image,
      sub_zero]
    refine ⟨fun ⟨hzs, hzb⟩ ↦ ?_, fun ⟨x, w, hw, hwz⟩ ↦ ?_⟩
    · have hmem : z ∈ φ ⁻¹' (e'.source ∩ e' ⁻¹' ball (e' y) δ) :=
        ⟨hzs, by simpa [mem_ball, Complex.dist_eq] using hzb.trans_le hδ'_le⟩
      rw [hpre_open] at hmem; obtain ⟨x, w, hw, rfl⟩ := mem_iUnion.1 hmem
      have hpow := (hpow_at x (ball_subset_closedBall.trans (hchart x).2.2.2.2.2.2.1 hw)).2
      refine ⟨x, w, lt_of_pow_lt_pow_left₀ (localMultiplicity φ x) (hr'_pos x).le ?_, rfl⟩
      rw [← norm_pow, ← hpow, hr'_pow]; exact hzb
    · subst hwz; have hpow := hpow_at x (hr'_sub x (mem_ball_zero_iff.2 hw))
      refine ⟨hpow.1, ?_⟩
      rw [hpow.2, norm_pow, ← hr'_pow x]; exact pow_lt_pow_left₀ hw (norm_nonneg w) (hm_pos x).ne'
  -- Step 2: Punctured disc `U_C = ball (e' y) δ' \ {e' y}` and its punctured preimage.
  let U_C : Set ℂ := ball (e' y) δ' \ {e' y}
  have hU_sub_V : U_C ⊆ V \ {e' y} := fun z hz ↦
    ⟨hball (ball_subset_ball hδ'_lt_r₀.le hz.1), hz.2⟩
  have hU_sub_t : U_C ⊆ e'.target := fun z hz ↦ hVt (hU_sub_V hz).1
  have hU_img : e'.symm '' U_C = e'.source ∩ e' ⁻¹' U_C := by
    ext w
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ ⟨e'.map_target (hU_sub_t hz),
      by simpa [e'.right_inv (hU_sub_t hz)] using hz⟩,
      fun ⟨hws, hwu⟩ ↦ ⟨e' w, hwu, e'.left_inv hws⟩⟩
  have hpre_punc : φ ⁻¹' (e'.symm '' U_C) =
      ⋃ x : φ ⁻¹' {y}, (e x).symm '' (ball 0 (r' x) \ {0}) := by
    ext z; rw [hU_img]
    refine ⟨fun ⟨hzs, hzb, hzne⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hmem : z ∈ φ ⁻¹' (e'.source ∩ e' ⁻¹' ball (e' y) δ') := ⟨hzs, hzb⟩
      rw [hpre_open'] at hmem; obtain ⟨x, w, hw, rfl⟩ := mem_iUnion.1 hmem
      refine mem_iUnion.2 ⟨x, w, ⟨hw, fun hw0 ↦ hzne ?_⟩, rfl⟩
      rw [mem_singleton_iff, ← sub_eq_zero, (hpow_at x (hr'_sub x hw)).2, hw0,
        zero_pow (hm_pos x).ne']
    · obtain ⟨x, w, ⟨hw, hw0⟩, rfl⟩ := mem_iUnion.1 hz
      have hmem : (e x).symm w ∈ φ ⁻¹' (e'.source ∩ e' ⁻¹' ball (e' y) δ') := by
        rw [hpre_open']; exact mem_iUnion.2 ⟨x, w, hw, rfl⟩
      refine ⟨hmem.1, hmem.2, fun heq ↦ hw0 ?_⟩
      have hpow := (hpow_at x (hr'_sub x hw)).2
      rw [mem_singleton_iff.1 heq, sub_self] at hpow; exact eq_zero_of_pow_eq_zero hpow.symm
  -- Step 3: Generator circle `c_U` of `U_C` at radius `δ' / 2` and comparison with `γ`.
  let ρ : ℝ := δ' / 2; have hρ : 0 < ρ := half_pos hδ'_pos
  have hsph_U : sphere (e' y) ρ ⊆ ball (e' y) δ' := sphere_subset_ball (half_lt_self hδ'_pos)
  have hsph_V : sphere (e' y) ρ ⊆ V := hsph_U.trans ((ball_subset_ball hδ'_lt_r₀.le).trans hball)
  let hU_sc : StarConvex ℝ (e' y) (ball (e' y) δ') :=
    (convex_ball (e' y) δ').starConvex (mem_ball_self hδ'_pos)
  let w_sph : sphere (e' y) ρ := (sphereCircleHomeomorph (e' y) hρ).symm 1
  let w_U : ↥U_C := ⟨w_sph, hsph_U w_sph.2, ne_of_mem_sphere w_sph.2 hρ.ne'⟩
  let w_V : ↥(V \ {e' y}) := ⟨w_sph, hU_sub_V w_U.2⟩
  let c_U : Path w_U w_U :=
    ((e' y).sphereLoop hρ).map (Continuous.subtype_mk continuous_subtype_val
      fun z ↦ ⟨hsph_U z.2, ne_of_mem_sphere z.2 hρ.ne'⟩)
  let c_V : Path w_V w_V := c_U.map (ContinuousMap.inclusion hU_sub_V).continuous
  have hdeg_cV : Circle.degree (c_V.map ((e' y).directionFrom V).continuous) = 1 := by
    refine (Circle.degree_congr _ Circle.expLoop fun t ↦ ?_).trans Circle.degree_expLoop
    apply Subtype.ext
    simp only [Path.map_coe, Function.comp_apply, Complex.coe_directionFrom_apply]
    have hval : (c_V t : ℂ) = circleMap (e' y) ρ (2 * Real.pi * t) := by
      have h1 : (c_V t : ℂ) = (c_U t : ℂ) := congrArg Subtype.val (congrFun (Path.map_coe _ _) t)
      have h2 : (c_U t : ℂ) = (((e' y).sphereLoop hρ) t : ℂ) :=
        congrArg Subtype.val (congrFun (Path.map_coe _ _) t)
      rw [h1, h2, Complex.coe_sphereLoop_apply]
    rw [hval, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [mul_div_cancel_left₀ _ hρc]; simp [Circle.expLoop_apply, Circle.coe_exp, mul_comm]
  have hdeg_cU :
      Circle.degree (c_U.map ((e' y).directionFrom (ball (e' y) δ')).continuous) = 1 :=
    (Circle.degree_congr _ (c_V.map ((e' y).directionFrom V).continuous) fun t ↦ Subtype.ext (by
      simp only [Path.map_coe, Function.comp_apply, Complex.coe_directionFrom_apply]; rfl)).trans
      hdeg_cV
  have hgen_U : Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c_U)) = ⊤ :=
    Circle.zpowers_fromPath_eq_top_of_degree_map_eq_one
      (hU_sc.fundamentalGroup_map_directionFrom_bijective hρ hsph_U w_U).injective hdeg_cU
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have : PathConnectedSpace ↥(V \ {e' y}) := hV.pathConnectedSpace_diff_singleton hrank hρ hsph_V
  let α : Path v w_V := PathConnectedSpace.somePath v w_V
  have hdir_inj := (hV.fundamentalGroup_map_directionFrom_bijective hρ hsph_V v).injective
  let wS : ↥Sᶜ := mapV w_V
  let _ := restrictFiberFintype φ S wS
  have hsign_eq :
      Equiv.Perm.sign (hp.monodromyPerm vS
        (FundamentalGroup.fromPath (.mk (γ.map mapV.continuous)))) =
      Equiv.Perm.sign (hp.monodromyPerm wS
        (FundamentalGroup.fromPath (.mk (c_V.map mapV.continuous)))) := by
    let αS : Path vS wS := α.map mapV.continuous
    have hconj_sign (δ : Path w_V w_V) (hδ : γ.Homotopic (α.trans (δ.trans α.symm))) :
        Equiv.Perm.sign (hp.monodromyPerm vS
          (FundamentalGroup.fromPath (.mk (γ.map mapV.continuous)))) =
        Equiv.Perm.sign (hp.monodromyPerm wS
          (FundamentalGroup.fromPath (.mk (δ.map mapV.continuous)))) := by
      have hhomS : (γ.map mapV.continuous).Homotopic
          (αS.trans ((δ.map mapV.continuous).trans αS.symm)) := by
        simpa [αS, Path.map_trans, Path.map_symm] using hδ.map mapV
      have hfg : FundamentalGroup.fromPath (.mk (γ.map mapV.continuous)) =
          (FundamentalGroup.fundamentalGroupMulEquivOfPath αS).symm
            (FundamentalGroup.fromPath (.mk (δ.map mapV.continuous))) := by
        apply CategoryTheory.End.ext
        rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
        exact Quotient.sound hhomS
      rw [hfg, hp.monodromyPerm_fundamentalGroupMulEquivOfPath_symm]
      exact Equiv.Perm.sign_permCongr _ _
    rcases hdeg with hdeg1 | hdegm1
    · exact hconj_sign c_V
        (Circle.homotopic_trans_of_degree_map_eq hdir_inj (hdeg1.trans hdeg_cV.symm) α)
    · have hdeg_symm : Circle.degree (c_V.symm.map ((e' y).directionFrom V).continuous) = -1 := by
        rw [← Path.map_symm, Circle.degree_symm, hdeg_cV]
      rw [hconj_sign c_V.symm
        (Circle.homotopic_trans_of_degree_map_eq hdir_inj (hdegm1.trans hdeg_symm.symm) α)]
      have hinv : FundamentalGroup.fromPath (.mk (c_V.symm.map mapV.continuous)) =
          (FundamentalGroup.fromPath (.mk (c_V.map mapV.continuous)))⁻¹ := by
        apply CategoryTheory.End.ext; rw [← Path.map_symm]; rfl
      rw [hinv, map_inv, map_inv]; exact Int.units_inv_eq_self _
  -- Step 4: Match `orbitCount` of `monodromyPerm wS [c_S]` to `(φ.finite_fiber y).toFinset.card`.
  let U_S : Set ↥Sᶜ := Subtype.val ⁻¹' (e'.symm '' U_C)
  have hwS_mem : wS ∈ U_S := ⟨w_U.1, w_U.2, rfl⟩
  have heU_inv (z : ↥U_S) : e' z.1.1 ∈ U_C := by
    obtain ⟨u, hu, huw⟩ := z.2; rw [← huw, e'.right_inv (hU_sub_t hu)]; exact hu
  let eU : ↥U_C ≃ₜ ↥U_S :=
    { toFun z := ⟨⟨e'.symm z.1, hVS ⟨z.1, hU_sub_V z.2, rfl⟩⟩, ⟨z.1, z.2, rfl⟩⟩
      invFun z := ⟨e' z.1.1, heU_inv z⟩
      left_inv z := Subtype.ext (e'.right_inv (hU_sub_t z.2))
      right_inv := fun ⟨⟨_, _⟩, ⟨u, hu, huw⟩⟩ ↦ Subtype.ext <| Subtype.ext <| by
        dsimp only at huw ⊢; rw [← huw, e'.right_inv (hU_sub_t hu)]
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        ((e'.symm.continuousOn.comp_continuous continuous_subtype_val) fun z ↦ hU_sub_t z.2)
        fun z ↦ hVS ⟨z.1, hU_sub_V z.2, rfl⟩) fun z ↦ ⟨z.1, z.2, rfl⟩
      continuous_invFun := Continuous.subtype_mk
        ((e'.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val))
          fun z ↦ by
            obtain ⟨u, hu, huw⟩ := z.2; change (z.1 : OnePoint ℂ) ∈ e'.source
            rw [← huw]; exact e'.map_target (hU_sub_t hu)) heU_inv }
  have hU_S_pc : IsPathConnected U_S := by
    have : PathConnectedSpace ↥U_C := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_ball_sdiff_singleton hrank (e' y) hδ'_pos)
    exact isPathConnected_iff_pathConnectedSpace.2 eU.pathConnectedSpace
  let c_US : Path (⟨wS, hwS_mem⟩ : ↥U_S) ⟨wS, hwS_mem⟩ :=
    (c_U.map eU.continuous).cast (by ext; rfl) (by ext; rfl)
  have hgen_US : Subgroup.zpowers (FundamentalGroup.fromPath (.mk c_US)) = ⊤ := by
    let eFG := FundamentalGroup.homeomorphMulEquivOfEq eU (show eU w_U = ⟨wS, hwS_mem⟩ by ext; rfl)
    have hmap : eFG (FundamentalGroup.fromPath (.mk c_U)) =
        FundamentalGroup.fromPath (.mk c_US) := by
      apply CategoryTheory.End.ext
      rw [FundamentalGroup.homeomorphMulEquivOfEq_apply, FundamentalGroup.mapOfEq_apply,
        ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    refine (Subgroup.eq_top_iff' _).2 fun g ↦ ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hgen_U ▸ Subgroup.mem_top (eFG.symm g))
    exact ⟨n, by dsimp only; rw [← hmap, ← map_zpow, hn, MulEquiv.apply_symm_apply]⟩
  have hcS_eq : FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨wS, hwS_mem⟩
      (FundamentalGroup.fromPath (.mk c_US)) =
      FundamentalGroup.fromPath (.mk (c_V.map mapV.continuous)) := by
    apply CategoryTheory.End.ext; rw [FundamentalGroup.map_fromPath]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ Subtype.ext rfl))
  let A (x : φ ⁻¹' {y}) : Set X := (e x).symm '' (ball 0 (r' x) \ {0})
  have hA_open (x : φ ⁻¹' {y}) : IsOpen (A x) := by
    have hsub : ball (0 : ℂ) (r' x) \ {0} ⊆ (e x).target := sdiff_subset.trans (hr'_sub x)
    have himg : A x = (e x).source ∩ (e x) ⁻¹' (ball 0 (r' x) \ {0}) := by
      ext z; exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨(e x).map_target (hsub hw),
        by simpa [(e x).right_inv (hsub hw)] using hw⟩,
        fun ⟨hzs, hzw⟩ ↦ ⟨e x z, hzw, (e x).left_inv hzs⟩⟩
    rw [himg]; exact (e x).continuousOn_toFun.isOpen_inter_preimage (e x).open_source
      (isOpen_ball.sdiff isClosed_singleton)
  have hA_pc (x : φ ⁻¹' {y}) : IsPathConnected (A x) :=
    (isPathConnected_ball_sdiff_singleton hrank 0 (hr'_pos x)).image'
      ((e x).symm.continuousOn.mono (sdiff_subset.trans (hr'_sub x)))
  have hA_disj : Pairwise (Disjoint on A) := fun x x' hxx' ↦
    (hedisj hxx').mono
      (by rintro _ ⟨w, hw, rfl⟩; exact (e x).map_target (hr'_sub x hw.1))
      (by rintro _ ⟨w, hw, rfl⟩; exact (e x').map_target (hr'_sub x' hw.1))
  have hinv_mem (z : ↥(⋃ x : φ ⁻¹' {y}, A x)) : φ z.1 ∈ e'.symm '' U_C := by
    change z.1 ∈ φ ⁻¹' (e'.symm '' U_C); rw [hpre_punc]; exact z.2
  have hinv_compl (z : ↥(⋃ x : φ ⁻¹' {y}, A x)) : φ z.1 ∈ Sᶜ :=
    hVS (let ⟨u, hu, huw⟩ := hinv_mem z; ⟨u, hU_sub_V hu, huw⟩)
  let ePre : ↥(p ⁻¹' U_S) ≃ₜ ↥(⋃ x : φ ⁻¹' {y}, A x) :=
    { toFun z := ⟨z.1.1, by rw [← hpre_punc]; exact z.2⟩
      invFun z := ⟨⟨z.1, hinv_compl z⟩, hinv_mem z⟩
      left_inv _ := by ext; rfl
      right_inv _ := by ext; rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun z ↦ by rw [← hpre_punc]; exact z.2
      continuous_invFun := (continuous_subtype_val.subtype_mk hinv_compl).subtype_mk hinv_mem }
  let eOrb : Quotient (Equiv.Perm.SameCycle.setoid (hp.monodromyPerm wS
        (FundamentalGroup.fromPath (.mk (c_V.map mapV.continuous))))) ≃ ↥(φ ⁻¹' {y}) :=
    ((hcS_eq ▸ hp.sameCycleQuotientEquivZerothHomotopy hU_S_pc hwS_mem hgen_US).trans
      (homeomorphZerothHomotopyEquiv ePre)).trans
      (zerothHomotopyIUnionEquiv hA_open hA_pc hA_disj)
  have horbit : orbitCount (hp.monodromyPerm wS
      (FundamentalGroup.fromPath (.mk (c_V.map mapV.continuous)))) =
      (φ.finite_fiber y).toFinset.card := by
    rw [orbitCount_def, Nat.card_congr eOrb, Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ (φ.finite_fiber y)]
  -- Step 5: Apply `Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount`.
  rw [hsign_eq, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, horbit]
  have hcard : Fintype.card ↥(p ⁻¹' {wS}) = degree φ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact φ.ncard_fiber_restrictPreimage_compl hS wS
  have hsub := card_fiber_add_sum_localMultiplicity_sub_one φ y
  rw [show Fintype.card ↥(p ⁻¹' {wS}) - (φ.finite_fiber y).toFinset.card =
      ∑ x ∈ (φ.finite_fiber y).toFinset, (localMultiplicity φ x - 1) by omega]

end LocalMonodromy

/-! ### Section 4: Exterior star-convexity, rotation, and evenness of `ramificationDegree` -/

section EvenRamificationDegree

/-- Evenness of `ramificationDegree φ` under the generic-position hypothesis that all finite points
of `insert ∞ (insert 0 φ.branchValues)` have pairwise distinct real parts. -/
private theorem even_ramificationDegree_of_injOn_re
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [T2Space X]
    (φ : FiniteHolomorphicMap X (OnePoint ℂ))
    (hinj : Set.InjOn Complex.re
      {z : ℂ | (z : OnePoint ℂ) ∈ insert (∞ : OnePoint ℂ)
        (insert ((0 : ℂ) : OnePoint ℂ) φ.branchValues)}) :
    Even (ramificationDegree φ) := by
  classical
  let S : Set (OnePoint ℂ) :=
    insert (∞ : OnePoint ℂ) (insert ((0 : ℂ) : OnePoint ℂ) φ.branchValues)
  have hSfin : S.Finite := (φ.finite_branchValues.insert _).insert _
  have hS : φ.branchValues ⊆ S := Subset.trans (subset_insert _ _) (subset_insert _ _)
  let Fset : Set ℂ := {z : ℂ | (z : OnePoint ℂ) ∈ S}
  have hFfin : Fset.Finite := hSfin.preimage OnePoint.coe_injective.injOn
  let F : Finset ℂ := hFfin.toFinset
  have h0F : (0 : ℂ) ∈ F := hFfin.mem_toFinset.2 (mem_insert_of_mem _ (mem_insert _ _))
  have hFne : F.Nonempty := ⟨0, h0F⟩
  let k : ℕ := F.card; have hk_pos : 0 < k := F.card_pos.2 hFne
  have hre_inj : Set.InjOn Complex.re (F : Set ℂ) := by
    simpa only [F, Set.Finite.coe_toFinset] using hinj
  have hcard_img : (F.image Complex.re).card = k := Finset.card_image_of_injOn hre_inj
  let rEmb : Fin k ↪o ℝ := (F.image Complex.re).orderEmbOfFin hcard_img
  have ha_ex (j : Fin k) : ∃ z ∈ F, z.re = rEmb j :=
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard_img j)
  let a : Fin k → ℂ := fun j ↦ (ha_ex j).choose
  have ha_mem (j : Fin k) : a j ∈ F := (ha_ex j).choose_spec.1
  have ha_re (j : Fin k) : (a j).re = rEmb j := (ha_ex j).choose_spec.2
  have ha_strict : StrictMono (fun j ↦ (a j).re) := fun _ _ hij ↦ by
    dsimp only; rw [ha_re, ha_re]; exact rEmb.strictMono hij
  have ha_inj : Injective a := fun _ _ hij ↦ ha_strict.injective (congrArg Complex.re hij)
  have ha_surj : ∀ z ∈ F, ∃ j : Fin k, a j = z := fun z hz ↦ by
    obtain ⟨j, hj⟩ : z.re ∈ Set.range rEmb := by
      rw [Finset.range_orderEmbOfFin _ hcard_img]; exact Finset.mem_image_of_mem _ hz
    exact ⟨j, hre_inj (ha_mem j) hz ((ha_re j).trans hj)⟩
  -- Define dividing vertical lines `m : Fin (k + 1) → ℝ` and horizontal bounds `y_bot < y_top`.
  let m : Fin (k + 1) → ℝ := fun i ↦
    if h0 : i.1 = 0 then (a ⟨0, hk_pos⟩).re - 1
    else if hk : i.1 = k then (a ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩).re + 1
    else ((a ⟨i.1 - 1, by omega⟩).re + (a ⟨i.1, by omega⟩).re) / 2
  have hm_lt_a (j : Fin k) : m j.castSucc < (a j).re := by
    have hj := j.2; dsimp only [m, Fin.val_castSucc]
    split_ifs with h0 hk
    · rw [show j = ⟨0, hk_pos⟩ from Fin.ext h0]; linarith
    · omega
    · linarith [ha_strict (show (⟨j.1 - 1, by omega⟩ : Fin k) < j by change j.1 - 1 < j.1; omega)]
  have ha_lt_m (j : Fin k) : (a j).re < m j.succ := by
    have hj := j.2; dsimp only [m, Fin.val_succ]; simp only [Nat.succ_ne_zero, ↓reduceDIte]
    split_ifs with hk
    · rw [show j = ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ from Fin.ext (by dsimp only; omega)]
      linarith
    · rw [show (⟨j.1 + 1 - 1, by omega⟩ : Fin k) = j from Fin.ext (by dsimp only; omega)]
      linarith [ha_strict (show j < ⟨j.1 + 1, by omega⟩ by change j.1 < j.1 + 1; omega)]
  have hm_strict : StrictMono m :=
    Fin.strictMono_iff_lt_succ.2 fun j ↦ (hm_lt_a j).trans (ha_lt_m j)
  let y_bot : ℝ := (F.image Complex.im).min' (hFne.image _) - 1
  let y_top : ℝ := (F.image Complex.im).max' (hFne.image _) + 1
  have hy_bot_lt (z : ℂ) (hz : z ∈ F) : y_bot < z.im := by
    linarith [Finset.min'_le (F.image Complex.im) z.im (Finset.mem_image_of_mem _ hz)]
  have hy_lt_top (z : ℂ) (hz : z ∈ F) : z.im < y_top := by
    linarith [Finset.le_max' (F.image Complex.im) z.im (Finset.mem_image_of_mem _ hz)]
  have hbot_S (x : ℝ) : ((x + y_bot * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ := fun hmem ↦ by
    have := hy_bot_lt _ (hFfin.mem_toFinset.2 hmem); simp at this
  have htop_S (x : ℝ) : ((x + y_top * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ := fun hmem ↦ by
    have := hy_lt_top _ (hFfin.mem_toFinset.2 hmem); simp at this
  have hvert_S (i : Fin (k + 1)) (y : ℝ) : ((m i + y * Complex.I : ℂ) : OnePoint ℂ) ∈ Sᶜ := by
    intro hmem; obtain ⟨j, hj⟩ := ha_surj _ (hFfin.mem_toFinset.2 hmem)
    have hre : (a j).re = m i := by simpa using congrArg Complex.re hj
    rcases le_or_gt i j.castSucc with hle | hgt
    · linarith [hm_strict.monotone hle, hm_lt_a j]
    · exact absurd hre (by linarith [hm_strict.monotone (show j.succ ≤ i from hgt), ha_lt_m j])
  obtain ⟨j0, hj0⟩ := ha_surj 0 h0F
  have hm0_neg : m 0 < 0 := by
    have hlt := hm_lt_a j0; rw [hj0, Complex.zero_re] at hlt
    linarith [hm_strict.monotone (Fin.zero_le j0.castSucc)]
  have hmk_pos : 0 < m (Fin.last k) := by
    have hlt := ha_lt_m j0; rw [hj0, Complex.zero_re] at hlt
    linarith [hm_strict.monotone (Fin.le_last j0.succ)]
  have hy_bot_neg : y_bot < 0 := by simpa using hy_bot_lt 0 h0F
  have hy_top_pos : 0 < y_top := by simpa using hy_lt_top 0 h0F
  let p := Sᶜ.restrictPreimage φ
  let hp : IsCoveringMap p := φ.isCoveringMap_restrictPreimage_compl hS
  let _ := restrictFiberFintype φ S (horizPt hbot_S (m 0))
  let Φ : FundamentalGroup ↥Sᶜ (horizPt hbot_S (m 0)) →* ℤˣ :=
    Equiv.Perm.sign.comp (hp.monodromyPerm (horizPt hbot_S (m 0)))
  have hdecomp := map_outerRect_eq_prod_strips hbot_S htop_S hvert_S Φ
  have hrect_coe (i j : Fin (k + 1)) (t : I) :
      ((gridRect hbot_S htop_S hvert_S i j t : ↥Sᶜ) : OnePoint ℂ) =
        (rectLoopC (m i) (m j) y_bot y_top t : OnePoint ℂ) := by
    dsimp only [gridRect, rectLoopC]; simp only [Path.trans_apply]
    split_ifs <;> apply congrArg ((↑) : ℂ → OnePoint ℂ) <;> apply Complex.ext <;>
      simp [segC_apply, Complex.real_smul, unitInterval.coe_symm_eq] <;> ring
  -- Step A: Evaluate each strip factor using `sign_monodromyPerm_of_puncturedStarConvex`.
  have hstrip_sign (j : Fin k) :
      Φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath
          (horizSeg hbot_S (m 0) (m j.castSucc))).symm
          (FundamentalGroup.fromPath
            (.mk (gridRect hbot_S htop_S hvert_S j.castSucc j.succ)))) =
        (-1 : ℤˣ) ^ (∑ x ∈ (φ.finite_fiber (a j : OnePoint ℂ)).toFinset,
          (localMultiplicity φ x - 1)) := by
    let _ := restrictFiberFintype φ S (horizPt hbot_S (m j.castSucc))
    have hconj : Φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath
          (horizSeg hbot_S (m 0) (m j.castSucc))).symm
          (FundamentalGroup.fromPath
            (.mk (gridRect hbot_S htop_S hvert_S j.castSucc j.succ)))) =
        Equiv.Perm.sign (hp.monodromyPerm (horizPt hbot_S (m j.castSucc))
          (FundamentalGroup.fromPath
            (.mk (gridRect hbot_S htop_S hvert_S j.castSucc j.succ)))) := by
      simp only [Φ, MonoidHom.comp_apply,
        hp.monodromyPerm_fundamentalGroupMulEquivOfPath_symm, Equiv.Perm.sign_permCongr]
    rw [hconj]
    let Rj := closedRect (m j.castSucc) (m j.succ) y_bot y_top
    have hx₁ : m j.castSucc < (a j).re := hm_lt_a j
    have hx₂ : (a j).re < m j.succ := ha_lt_m j
    have hy₁ : y_bot < (a j).im := hy_bot_lt (a j) (ha_mem j)
    have hy₂ : (a j).im < y_top := hy_lt_top (a j) (ha_mem j)
    obtain ⟨rj, hrj, hballj⟩ := ball_subset_closedRect hx₁ hx₂ hy₁ hy₂
    have hRj_t : Rj ⊆ affineChart.target := by rw [OnePoint.affineChart_target]; exact subset_univ _
    have hRj_sc : StarConvex ℝ (affineChart (a j : OnePoint ℂ)) Rj := by
      rw [OnePoint.affineChart_coe]
      exact (convex_closedRect _ _ _ _).starConvex ⟨hx₁.le, hx₂.le, hy₁.le, hy₂.le⟩
    have hRj_S : affineChart.symm '' (Rj \ {affineChart (a j : OnePoint ℂ)}) ⊆ Sᶜ := by
      rw [OnePoint.affineChart_coe]; rintro _ ⟨z, ⟨hzR, hzne⟩, rfl⟩ hmem
      rw [OnePoint.affineChart_symm_apply] at hmem
      obtain ⟨j', rfl⟩ := ha_surj z (hFfin.mem_toFinset.2 hmem)
      have hjj : j' = j := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [ha_lt_m j', hm_strict.monotone (Fin.succ_le_castSucc_iff.2 hlt), hzR.1]
        · linarith [hm_lt_a j', hm_strict.monotone (Fin.succ_le_castSucc_iff.2 hgt), hzR.2.1]
      exact hzne (by simp [hjj])
    have hmemj (t : I) : rectLoopC (m j.castSucc) (m j.succ) y_bot y_top t ∈
        Rj \ {affineChart (a j : OnePoint ℂ)} := by
      rw [OnePoint.affineChart_coe]; exact rectLoopC_mem_closedRect_diff hx₁ hx₂ hy₁ hy₂ t
    let vj : ↥(Rj \ {affineChart (a j : OnePoint ℂ)}) :=
      ⟨(m j.castSucc : ℂ) + (y_bot : ℂ) * Complex.I, by simpa [rectLoopC, segC_apply] using hmemj 0⟩
    let γj : Path vj vj := (rectLoopC (m j.castSucc) (m j.succ) y_bot y_top).codRestrict hmemj
    have hdegj : Circle.degree
        (γj.map ((affineChart (a j : OnePoint ℂ)).directionFrom Rj).continuous) = 1 := by
      let vj' : ↥(Rj \ {a j}) := ⟨(m j.castSucc : ℂ) + (y_bot : ℂ) * Complex.I, by
        simpa [Rj, rectLoopC, segC_apply] using rectLoopC_mem_closedRect_diff hx₁ hx₂ hy₁ hy₂ 0⟩
      let γj' : Path vj' vj' := (rectLoopC (m j.castSucc) (m j.succ) y_bot y_top).codRestrict
        (rectLoopC_mem_closedRect_diff hx₁ hx₂ hy₁ hy₂)
      refine (Circle.degree_congr _ (γj'.map ((a j).directionFrom Rj).continuous) fun t ↦ ?_).trans
        (degree_rectLoop_directionFrom hx₁ hx₂ hy₁ hy₂ γj' fun _ ↦ Path.codRestrict_coe ..)
      exact Subtype.ext (by
        simp only [Path.map_coe, Function.comp_apply, Complex.coe_directionFrom_apply,
          OnePoint.affineChart_coe, γj, γj', Path.codRestrict_coe])
    have he_aff : (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈
        IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) :=
      IsManifold.subset_maximalAtlas (OnePoint.mem_atlas_iff.2 (Or.inl rfl))
    have hptj : horizPt hbot_S (m j.castSucc) = chartSymmToCompl hRj_t hRj_S vj :=
      Subtype.ext (by simp [chartSymmToCompl, vj, horizPt])
    let _ := restrictFiberFintype φ S (chartSymmToCompl hRj_t hRj_S vj)
    refine (sign_monodromyPerm_eq_of_loop_eq hp hptj _ _ fun t ↦ Subtype.ext ?_).trans
      (sign_monodromyPerm_of_puncturedStarConvex φ hS he_aff
        (by simp : (a j : OnePoint ℂ) ∈ affineChart.source)
        hRj_sc hrj (by simpa only [OnePoint.affineChart_coe] using hballj)
        hRj_t hRj_S γj (Or.inl hdegj))
    rw [hrect_coe j.castSucc j.succ t]
    change ((rectLoopC (m j.castSucc) (m j.succ) y_bot y_top t : ℂ) : OnePoint ℂ) =
      OnePoint.affineChart.symm (γj t : ℂ)
    rw [OnePoint.affineChart_symm_apply, Path.codRestrict_coe]
  -- Step B: Evaluate `Φ (outerRect)` at `∞` using `invChart` and exterior star-convexity.
  have houter_sign :
      Φ (FundamentalGroup.fromPath (.mk (gridRect hbot_S htop_S hvert_S 0 (Fin.last k)))) =
        (-1 : ℤˣ) ^ (∑ x ∈ (φ.finite_fiber (∞ : OnePoint ℂ)).toFinset,
          (localMultiplicity φ x - 1)) := by
    let Q : Set ℂ := {z : ℂ | m 0 < z.re ∧ z.re < m (Fin.last k) ∧ y_bot < z.im ∧ z.im < y_top}
    let V_inf : Set ℂ := {w : ℂ | w = 0 ∨ w⁻¹ ∉ Q}
    have hVinf_t : V_inf ⊆ invChart.target := by rw [OnePoint.invChart_target]; exact subset_univ _
    have hVinf_sc : StarConvex ℝ (invChart (∞ : OnePoint ℂ)) V_inf := by
      rw [invChart_infty]; intro w hw s t hs ht hst; simp only [smul_zero, zero_add]
      rcases eq_or_lt_of_le ht with rfl | ht_pos; · exact Or.inl (by simp)
      rcases hw with rfl | hwQ; · exact Or.inl (by simp)
      right; intro hmem; apply hwQ
      have hscale : (t • w)⁻¹ = (t⁻¹ : ℝ) • w⁻¹ := by
        rw [Complex.real_smul, mul_inv, ← Complex.ofReal_inv, Complex.real_smul]
      rw [hscale] at hmem; have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).2 (by linarith)
      simp only [Q, mem_ofPred_eq, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hmem
      exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2.1],
        by nlinarith [hmem.2.2.1], by nlinarith [hmem.2.2.2]⟩
    let R_big : ℝ := |m 0| + |m (Fin.last k)| + |y_bot| + |y_top| + 1
    have hR_pos : 0 < R_big := by positivity
    have hball_inf : ball (invChart (∞ : OnePoint ℂ)) R_big⁻¹ ⊆ V_inf := by
      rw [invChart_infty]; intro w hw
      by_cases hw0 : w = 0; · exact Or.inl hw0
      right; intro hQ; rw [mem_ball_zero_iff] at hw
      have hnorm : R_big < ‖w⁻¹‖ := by
        rw [norm_inv]; exact (lt_inv_comm₀ hR_pos (norm_pos_iff.2 hw0)).2 hw
      have hre_le : |(w⁻¹).re| ≤ |m 0| + |m (Fin.last k)| := abs_le.2
        ⟨by linarith [neg_abs_le (m 0), abs_nonneg (m (Fin.last k)), hQ.1],
          by linarith [le_abs_self (m (Fin.last k)), abs_nonneg (m 0), hQ.2.1]⟩
      have him_le : |(w⁻¹).im| ≤ |y_bot| + |y_top| := abs_le.2
        ⟨by linarith [neg_abs_le y_bot, abs_nonneg y_top, hQ.2.2.1],
          by linarith [le_abs_self y_top, abs_nonneg y_bot, hQ.2.2.2]⟩
      linarith [Complex.norm_le_abs_re_add_abs_im (w⁻¹)]
    have hVinf_S : invChart.symm '' (V_inf \ {invChart (∞ : OnePoint ℂ)}) ⊆ Sᶜ := by
      rw [invChart_infty]; rintro _ ⟨w, ⟨hwV, hw0⟩, rfl⟩ hmem
      have hw0' : w ≠ 0 := hw0
      rw [OnePoint.invChart_symm_of_ne_zero hw0'] at hmem
      obtain ⟨j, hj⟩ := ha_surj w⁻¹ (hFfin.mem_toFinset.2 hmem)
      exact (hwV.resolve_left hw0') (by
        rw [← hj]
        exact ⟨lt_of_le_of_lt (hm_strict.monotone (Fin.zero_le _)) (hm_lt_a j),
          lt_of_lt_of_le (ha_lt_m j) (hm_strict.monotone (Fin.le_last _)),
          hy_bot_lt _ (ha_mem j), hy_lt_top _ (ha_mem j)⟩)
    let R_out := closedRect (m 0) (m (Fin.last k)) y_bot y_top
    have houter_R (t : I) : rectLoopC (m 0) (m (Fin.last k)) y_bot y_top t ∈ R_out \ {0} :=
      rectLoopC_mem_closedRect_diff (a := 0) (by simpa using hm0_neg) (by simpa using hmk_pos)
        (by simpa using hy_bot_neg) (by simpa using hy_top_pos) t
    have houter_mem (t : I) : (rectLoopC (m 0) (m (Fin.last k)) y_bot y_top t)⁻¹ ∈
        V_inf \ {invChart (∞ : OnePoint ℂ)} := by
      rw [invChart_infty]; refine ⟨Or.inr ?_, inv_ne_zero (houter_R t).2⟩
      rw [inv_inv]; intro hQ
      change m 0 < _ ∧ _ < m (Fin.last k) ∧ y_bot < _ ∧ _ < y_top at hQ
      dsimp only [rectLoopC] at hQ; simp only [Path.trans_apply] at hQ
      split_ifs at hQ <;> simp [segC_apply, Complex.real_smul] at hQ <;> linarith
    let v_inf : ↥(V_inf \ {invChart (∞ : OnePoint ℂ)}) :=
      ⟨((m 0 : ℂ) + (y_bot : ℂ) * Complex.I)⁻¹, by simpa [rectLoopC, segC_apply] using houter_mem 0⟩
    let γ_inf : Path v_inf v_inf :=
      { toFun t := ⟨(rectLoopC (m 0) (m (Fin.last k)) y_bot y_top t)⁻¹, houter_mem t⟩
        continuous_toFun := Continuous.subtype_mk
          (Continuous.inv₀ (rectLoopC _ _ _ _).continuous fun t ↦ (houter_R t).2) _
        source' := Subtype.ext (by simp [v_inf, rectLoopC])
        target' := Subtype.ext (by simp [v_inf, rectLoopC]) }
    let v_out : ↥(R_out \ {0}) :=
      ⟨(m 0 : ℂ) + (y_bot : ℂ) * Complex.I, by simpa [rectLoopC, segC_apply] using houter_R 0⟩
    let γ_out : Path v_out v_out :=
      (rectLoopC (m 0) (m (Fin.last k)) y_bot y_top).codRestrict houter_R
    have hdeg_out : Circle.degree (γ_out.map ((0 : ℂ).directionFrom R_out).continuous) = 1 :=
      degree_rectLoop_directionFrom (a := 0) (by simpa using hm0_neg) (by simpa using hmk_pos)
        (by simpa using hy_bot_neg) (by simpa using hy_top_pos) γ_out
        fun _ ↦ Path.codRestrict_coe ..
    have hdeg_inf :
        Circle.degree (γ_inf.map ((invChart (∞ : OnePoint ℂ)).directionFrom V_inf).continuous) =
          -1 := by
      let δ_inv := (γ_out.map ((0 : ℂ).directionFrom R_out).continuous).inv
      have hd : Circle.degree
          (γ_inf.map ((invChart (∞ : OnePoint ℂ)).directionFrom V_inf).continuous) =
          Circle.degree δ_inv := Circle.degree_congr _ δ_inv fun t ↦ Subtype.ext (by
        set z : ℂ := rectLoopC (m 0) (m (Fin.last k)) y_bot y_top t
        have hγinf : (γ_inf t : ℂ) = z⁻¹ := rfl
        have hγout : (γ_out t : ℂ) = z := Path.codRestrict_coe ..
        have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (houter_R t).2).ne'
        simp only [Path.map_coe, Function.comp_apply, Complex.coe_directionFrom_apply,
          invChart_infty, sub_zero, δ_inv, Path.inv_apply, Circle.coe_inv_eq_conj, hγinf, hγout]
        rw [norm_inv, Complex.ofReal_inv, div_inv_eq_mul, map_div₀, Complex.conj_ofReal,
          Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.ofReal_inv, Complex.ofReal_pow, sq]
        field_simp)
      rw [hd, Circle.degree_inv, hdeg_out]
    have he_inv : (invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∈
        IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) :=
      IsManifold.subset_maximalAtlas (OnePoint.mem_atlas_iff.2 (Or.inr rfl))
    have hpt_inf : horizPt hbot_S (m 0) = chartSymmToCompl hVinf_t hVinf_S v_inf := by
      apply Subtype.ext
      have hv0 : ((m 0 : ℂ) + (y_bot : ℂ) * Complex.I)⁻¹ ≠ 0 := inv_ne_zero fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      simp [chartSymmToCompl, v_inf, horizPt, OnePoint.invChart_symm_of_ne_zero hv0]
    let _ := restrictFiberFintype φ S (chartSymmToCompl hVinf_t hVinf_S v_inf)
    refine (sign_monodromyPerm_eq_of_loop_eq hp hpt_inf _ _ fun t ↦ Subtype.ext ?_).trans
      (sign_monodromyPerm_of_puncturedStarConvex φ hS he_inv
        (by simp : (∞ : OnePoint ℂ) ∈ invChart.source)
        hVinf_sc (inv_pos.2 hR_pos) hball_inf hVinf_t hVinf_S γ_inf (Or.inr hdeg_inf))
    rw [hrect_coe 0 (Fin.last k) t]
    have hne0 : (rectLoopC (m 0) (m (Fin.last k)) y_bot y_top t)⁻¹ ≠ 0 := inv_ne_zero (houter_R t).2
    change ((rectLoopC (m 0) (m (Fin.last k)) y_bot y_top t : ℂ) : OnePoint ℂ) =
      OnePoint.invChart.symm (rectLoopC (m 0) (m (Fin.last k)) y_bot y_top t)⁻¹
    rw [OnePoint.invChart_symm_of_ne_zero hne0, inv_inv]
  -- Step C: Combine signs in `ℤˣ` and sum local ramification indices over `S`.
  rw [houter_sign, Finset.prod_congr rfl fun j _ ↦ hstrip_sign j,
    Finset.prod_pow_eq_pow_sum] at hdecomp
  have hpow_one : (-1 : ℤˣ) ^ ((∑ x ∈ (φ.finite_fiber (∞ : OnePoint ℂ)).toFinset,
        (localMultiplicity φ x - 1)) +
      ∑ j : Fin k, ∑ x ∈ (φ.finite_fiber (a j : OnePoint ℂ)).toFinset,
        (localMultiplicity φ x - 1)) = 1 := by
    rw [pow_add, ← hdecomp, ← mul_pow]; simp
  have hS_decomp : hSfin.toFinset =
      insert (∞ : OnePoint ℂ) (Finset.univ.image fun j : Fin k ↦ (a j : OnePoint ℂ)) := by
    ext y; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and]
    induction y using OnePoint.rec with
    | infty => simp [S]
    | coe z =>
      simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe]
      exact ⟨fun hz ↦ ha_surj z (hFfin.mem_toFinset.2 hz),
        fun ⟨j, hj⟩ ↦ hj ▸ hFfin.mem_toFinset.1 (ha_mem j)⟩
  have htot : ∑ y ∈ hSfin.toFinset,
      ∑ x ∈ (φ.finite_fiber y).toFinset, (localMultiplicity φ x - 1) = ramificationDegree φ := by
    have hcount := φ.ncard_preimage_add_ramificationDegree hSfin hS
    have hT : (φ ⁻¹' S).Finite := hSfin.preimage' fun y _ ↦ φ.finite_fiber y
    have hLHS : (φ ⁻¹' S).ncard + ∑ y ∈ hSfin.toFinset,
        ∑ x ∈ (φ.finite_fiber y).toFinset, (localMultiplicity φ x - 1) = degree φ * S.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hT, Finset.card_eq_sum_card_fiberwise
        (fun x hx ↦ hSfin.mem_toFinset.2 (hT.mem_toFinset.1 hx)), ← Finset.sum_add_distrib]
      calc ∑ y ∈ hSfin.toFinset, ((hT.toFinset.filter (fun x ↦ φ x = y)).card +
            ∑ x ∈ (φ.finite_fiber y).toFinset, (localMultiplicity φ x - 1))
          = ∑ _y ∈ hSfin.toFinset, degree φ := Finset.sum_congr rfl fun y hy ↦ by
              have hfib : hT.toFinset.filter (fun x ↦ φ x = y) = (φ.finite_fiber y).toFinset := by
                ext x; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_preimage,
                  mem_singleton_iff]
                exact ⟨And.right, fun h ↦ ⟨h.symm ▸ hSfin.mem_toFinset.1 hy, h⟩⟩
              rw [hfib]; exact card_fiber_add_sum_localMultiplicity_sub_one φ y
        _ = degree φ * S.ncard := by simp [Set.ncard_eq_toFinset_card _ hSfin, mul_comm]
    omega
  rw [hS_decomp, Finset.sum_insert (by simp),
    Finset.sum_image (fun i _ j _ hij ↦ ha_inj (OnePoint.coe_injective hij))] at htot
  rw [htot] at hpow_one
  exact (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).1 hpow_one

/-- For any finite set `F ⊆ ℂ`, there exists a nonzero scalar `c : ℂ` such that `z ↦ c * z`
gives pairwise distinct real parts on `F`. -/
private theorem exists_mul_injOn_re (F : Finset ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ Set.InjOn (fun z : ℂ ↦ (c * z).re) (F : Set ℂ) := by
  obtain ⟨t, ht⟩ := ((Set.infinite_univ (α := ℝ)).sdiff
    ((F ×ˢ F).finite_toSet.image fun p : ℂ × ℂ ↦ (p.1 - p.2).re / (p.1 - p.2).im)).nonempty
  refine ⟨1 + (t : ℂ) * Complex.I, fun h ↦ by have := congrArg Complex.re h; simp at this, ?_⟩
  intro a ha b hb hab; dsimp only at hab
  have hre : ((1 + (t : ℂ) * Complex.I) * (a - b)).re = 0 := by
    rw [mul_sub, Complex.sub_re, hab, sub_self]
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_im,
    Complex.I_im, mul_one, zero_add] at hre
  by_contra hne
  have him : (a - b).im ≠ 0 := fun him0 ↦ by
    rw [him0] at hre
    have hre0 : (a - b).re = 0 := by linarith
    exact hne (sub_eq_zero.1 (Complex.ext (by simpa using hre0) (by simpa using him0)))
  exact ht.2 ⟨(a, b), Finset.mem_coe.2 (Finset.mem_product.2 ⟨ha, hb⟩),
    (div_eq_iff him).2 (by linarith)⟩

/-- **Evenness of the ramification degree.** Any finite holomorphic map from a compact Hausdorff
Riemann surface to the Riemann sphere has even ramification degree. -/
theorem even_ramificationDegree_aux {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
    (φ : FiniteHolomorphicMap X (OnePoint ℂ)) : Even (ramificationDegree φ) := by
  classical
  let S₀ : Set (OnePoint ℂ) :=
    insert (∞ : OnePoint ℂ) (insert ((0 : ℂ) : OnePoint ℂ) φ.branchValues)
  have hF₀fin : {z : ℂ | (z : OnePoint ℂ) ∈ S₀}.Finite :=
    ((φ.finite_branchValues.insert _).insert _).preimage OnePoint.coe_injective.injOn
  obtain ⟨c, hc, hcinj⟩ := exists_mul_injOn_re hF₀fin.toFinset
  let p : Polynomial ℂ := Polynomial.C c * Polynomial.X
  have hp_deg : p.natDegree = 1 := by simp [p, Polynomial.natDegree_C_mul hc]
  have hp_pos : 0 < p.natDegree := by omega
  let μ := FiniteHolomorphicMap.spherePolynomial hp_pos
  have hμ_coe (z : ℂ) : μ (z : OnePoint ℂ) = ((c * z : ℂ) : OnePoint ℂ) := by simp [μ, p]
  have hloc (y : OnePoint ℂ) : localMultiplicity μ y = 1 := by
    induction y using OnePoint.rec with
    | infty =>
      rw [FiniteHolomorphicMap.coe_spherePolynomial,
        localMultiplicity_onePointMap_eval_infty, hp_deg]
    | coe z =>
      rw [FiniteHolomorphicMap.coe_spherePolynomial]
      exact localMultiplicity_onePointMap_eval_coe_of_not_isRoot
        (by simp [p, Polynomial.IsRoot, hc])
  have hμ_ram : ramificationDegree μ = 0 := by simp [ramificationDegree_def, hloc]
  have hμ_br : μ.branchValues = ∅ := by
    ext y; simp only [FiniteHolomorphicMap.mem_branchValues_iff, mem_empty_iff_false, iff_false,
      not_exists, not_and, not_lt]; intro x _; rw [hloc]
  rw [show ramificationDegree φ = ramificationDegree (μ.comp φ) by
    rw [ramificationDegree_comp, hμ_ram, mul_zero, add_zero]]
  refine even_ramificationDegree_of_injOn_re (μ.comp φ) ?_
  intro z₁ hz₁ z₂ hz₂ hre
  have hmem (z : ℂ) (hz : (z : OnePoint ℂ) ∈ insert (∞ : OnePoint ℂ)
      (insert ((0 : ℂ) : OnePoint ℂ) (μ.comp φ).branchValues)) :
      c⁻¹ * z ∈ hF₀fin.toFinset := by
    rw [Set.Finite.mem_toFinset]; change ((c⁻¹ * z : ℂ) : OnePoint ℂ) ∈ S₀
    rcases hz with hinf | h0 | hbr
    · exact absurd hinf (OnePoint.coe_ne_infty z)
    · rw [OnePoint.coe_injective h0, mul_zero]; exact mem_insert_of_mem _ (mem_insert _ _)
    · rw [FiniteHolomorphicMap.branchValues_comp, hμ_br, union_empty] at hbr
      obtain ⟨y, hy, hyz⟩ := hbr
      induction y using OnePoint.rec with
      | infty => simp [μ] at hyz
      | coe w =>
        rw [hμ_coe] at hyz
        rw [show c⁻¹ * z = w by rw [← OnePoint.coe_injective hyz, inv_mul_cancel_left₀ hc]]
        exact mem_insert_of_mem _ (mem_insert_of_mem _ hy)
  exact mul_left_cancel₀ (inv_ne_zero hc)
    (hcinj (hmem z₁ hz₁) (hmem z₂ hz₂) (by simpa [mul_inv_cancel_left₀ hc] using hre))

end EvenRamificationDegree

end Papers.arxiv_2201_09289

end
