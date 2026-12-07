/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Lu, Manuel Pinto, Y-H Xia, "Higher
   regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its
   sharpness", arXiv:2201.12945, https://arxiv.org/abs/2201.12945. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12945.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Illustrative Examples and Sharpness Conjecture Bridge

Formalization of Section 2.4 of Weijie Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of
homeomorphisms in the Hartman-Grobman theorem and a conjecture on its sharpness"*
(`arXiv:2201.12945`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Example 2.1**: planar hyperbolic system `x₁' = -x₁ + f₁(x₁)`,
  `x₂' = x₂ + f₂(x₂)` on `[-1, 1]²` with `0 < ε < 1 / 3`, explicit linearization `(H₁, H₂)` and
  inverse `(G₁, G₂)`, explicit trajectory conjugacy, `1`-Lipschitz forward regularity without `C¹`
  differentiability at `0`, and `(1 - ε)`-Hölder inverse regularity without Lipschitz continuity.
* **Example 2.2**: nonautonomous scalar system `x' = -x + f(t, x)` with
  explicit bounded solution `2 / (e^t + e^{-t})`, uniformly Lipschitz forward conjugacy `H(t, x)`
  on `|x| ≥ δ`, and non-uniformly-Lipschitz inverse `G(t, y)` as `t → -∞`.
* **Example 2.3**: continuous, unbounded, non-uniformly-Lipschitz
  perturbation `f(t, x) = μ(t) sin(x)` on `ℝ × ℝ²` built from narrowing tent spikes of height
  `c * m / 2` and width `1 / m` satisfying `∫_t^{t+1} μ(s) ds ≤ c`.
* **Section 2.4.2 Sharpness Predicates and Origin Fixed Point**: paper-local formalization of the
  global and local sharpness conjecture predicates `GlobalSharpnessConjecture` and
  `LocalSharpnessConjecture`, origin fixed-point theorems `isTopConjugate_eq_zero_at_zero` and
  `isLocalTopConjugate_eq_zero_at_zero`, and the conjecture bridges
  `globalSharpnessConjecture_implies_isTopConjugate` and
  `localSharpnessConjecture_implies_isLocalTopConjugate`.

## Source correspondence

* Source: `main.tex` (`arXiv:2201.12945v1`), Section 2.4.
* Example 2.1: `example22F1`, `example22F2`, `example22H1`, `example22G1`, `example22H2`,
  `example22G2`, `example22_pos_traj_hasDerivAt`, `example22_pos_traj_conj`,
  `example22_neg_traj_hasDerivAt`, `example22_neg_traj_conj`, `example22_unstable_traj_conj`,
  `example22H1_lipschitzOnWith`, `example22H1_continuousOn`,
  `example22H1_not_differentiableAt_zero`, `example22G1_left_inv`, `example22G1_right_inv`,
  `example22G1_holderOnWith`, `example22G1_not_lipschitzOnWith`.
* Example 2.2: `example23Sol`, `example23H`, `example23G`, `example23Sol_hasDerivAt`,
  `example23H_along_sol`, `example23H_along_sol_hasDerivAt`, `example23H_lipschitz`,
  `example23G_left_inv`, `example23G_not_uniform_lipschitz`, `example23G_pointwise_holder_fails`.
* Example 2.3: `tentSpike`, `example21Mu`, `example21F`, `example21Mu_nonneg`,
  `example21Mu_continuous`, `example21F_lipschitz`, `example21F_norm_le`,
  `example21Mu_unit_integral_le`, `example21Mu_peak`, `example21Mu_not_bddAbove`.
* Section 2.4.2 (Open conjecture): `GlobalSharpnessConjectureFor`, `GlobalSharpnessConjecture`,
  `LocalSharpnessConjectureFor`, `LocalSharpnessConjecture`, `isTopConjugate_eq_zero_at_zero`,
  `isLocalTopConjugate_eq_zero_at_zero`, `globalSharpnessConjecture_implies_isTopConjugate`,
  `localSharpnessConjecture_implies_isLocalTopConjugate`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2201_12945

private lemma ite_of_true {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)

private lemma ite_of_false {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)

/-! ### 1. Example 2.1: Planar Hyperbolic Saddle -/

section Example22

/-- First nonlinear coordinate perturbation `f₁(x₁)` in Example 2.1. -/
@[expose] def example22F1 (ε x : ℝ) : ℝ :=
  if 0 ≤ x then ε * x else ε * x ^ 3

/-- Definitional unfolding of `example22F1`. -/
theorem example22F1_def (ε x : ℝ) :
    example22F1 ε x = if 0 ≤ x then ε * x else ε * x ^ 3 := rfl

/-- Second nonlinear coordinate perturbation `f₂(x₂) = -f₁(x₂)` in Example 2.1. -/
@[expose] def example22F2 (ε x : ℝ) : ℝ :=
  -example22F1 ε x

/-- Definitional unfolding of `example22F2`. -/
theorem example22F2_def (ε x : ℝ) :
    example22F2 ε x = -example22F1 ε x := rfl

/-- Planar nonlinear perturbation `f(x₁, x₂) = (f₁(x₁), f₂(x₂))` in Example 2.1. -/
@[expose] def example22F (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then example22F1 ε (x.ofLp 0) else example22F2 ε (x.ofLp 1)

/-- First coordinate `H₁(x₁)` of the forward linearization homeomorphism in Example 2.1. -/
@[expose] def example22H1 (ε x : ℝ) : ℝ :=
  if 0 < x then (1 - ε) * x ^ (1 / (1 - ε))
  else if x = 0 then 0
  else -(1 - ε) ^ ((3 : ℝ) / 2) * ((-x) ^ (-2 : ℝ) - ε) ^ (-(1 : ℝ) / 2)

/-- Definitional unfolding of `example22H1`. -/
theorem example22H1_def (ε x : ℝ) : example22H1 ε x =
    if 0 < x then (1 - ε) * x ^ (1 / (1 - ε))
    else if x = 0 then 0
    else -(1 - ε) ^ ((3 : ℝ) / 2) * ((-x) ^ (-2 : ℝ) - ε) ^ (-(1 : ℝ) / 2) := rfl

/-- Second coordinate `H₂(x₂) = H₁(x₂)` of the forward linearization homeomorphism. -/
@[expose] def example22H2 (ε x : ℝ) : ℝ := example22H1 ε x

/-- Planar forward linearization homeomorphism `H = (H₁, H₂)` in Example 2.1. -/
@[expose] def example22H (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then example22H1 ε (x.ofLp 0) else example22H2 ε (x.ofLp 1)

/-- First coordinate `G₁(y₁)` of the inverse linearization homeomorphism in Example 2.1. -/
@[expose] def example22G1 (ε y : ℝ) : ℝ :=
  if 0 < y then (y / (1 - ε)) ^ (1 - ε)
  else if y = 0 then 0
  else -((1 - ε) ^ (3 : ℝ) * (-y) ^ (-2 : ℝ) + ε) ^ (-(1 : ℝ) / 2)

/-- Definitional unfolding of `example22G1`. -/
theorem example22G1_def (ε y : ℝ) : example22G1 ε y =
    if 0 < y then (y / (1 - ε)) ^ (1 - ε)
    else if y = 0 then 0
    else -((1 - ε) ^ (3 : ℝ) * (-y) ^ (-2 : ℝ) + ε) ^ (-(1 : ℝ) / 2) := rfl

/-- Second coordinate `G₂(y₂) = G₁(y₂)` of the inverse linearization homeomorphism. -/
@[expose] def example22G2 (ε y : ℝ) : ℝ :=
  example22G1 ε y

/-- Planar inverse linearization homeomorphism `G = (G₁, G₂)` in Example 2.1. -/
@[expose] def example22G (ε : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then example22G1 ε (y.ofLp 0) else example22G2 ε (y.ofLp 1)

@[simp]
theorem example22H1_zero (ε : ℝ) : example22H1 ε 0 = 0 := by
  simp [example22H1]

@[simp]
theorem example22G1_zero (ε : ℝ) : example22G1 ε 0 = 0 := by
  simp [example22G1]

private lemma sq_le_one_of_Icc {x : ℝ} (hx : x ∈ Icc (-1) 1) : x ^ 2 ≤ 1 := by
  nlinarith [hx.1, hx.2]

private lemma example22H1_neg_eq {ε x : ℝ} (hε1 : ε < 1 / 3) (hx1 : -3 / 2 ≤ x) (hx0 : x < 0) :
    example22H1 ε x = (1 - ε) ^ ((3 : ℝ) / 2) * x * (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hu : 0 < -x := neg_pos.mpr hx0
  have hxsq : x ^ 2 ≤ 9 / 4 := by nlinarith
  have hden : 0 < 1 - ε * x ^ 2 := by nlinarith [sq_nonneg x]
  have hsq : (-x) ^ (2 : ℝ) = x ^ 2 := by norm_cast; ring
  have hinv : (-x) ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hu.le, hsq]
  have hdiff : (-x) ^ (-2 : ℝ) - ε = (1 - ε * x ^ 2) * (x ^ 2)⁻¹ := by
    rw [hinv]; field_simp [hx0.ne]
  have hrpow_inv : ((x ^ 2)⁻¹) ^ (-(1 : ℝ) / 2) = -x := by
    rw [← hsq, ← Real.rpow_neg (by positivity), ← Real.rpow_mul hu.le]
    ring_nf
    exact Real.rpow_one (-x)
  rw [example22H1, ite_of_false hx0.not_gt, ite_of_false hx0.ne, hdiff,
    Real.mul_rpow hden.le (by positivity), hrpow_inv]
  ring

private lemma example22G1_neg_eq {ε y : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hy0 : y < 0) :
    example22G1 ε y = y * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hv : 0 < -y := neg_pos.mpr hy0
  have h1e : 0 < 1 - ε := by linarith
  have hden : 0 < (1 - ε) ^ (3 : ℝ) + ε * y ^ 2 := by positivity
  have hsq : (-y) ^ (2 : ℝ) = y ^ 2 := by norm_cast; ring
  have hinv : (-y) ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hv.le, hsq]
  have hsum : (1 - ε) ^ (3 : ℝ) * (-y) ^ (-2 : ℝ) + ε =
      ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) * (y ^ 2)⁻¹ := by
    rw [hinv]; field_simp [hy0.ne]
  have hrpow_inv : ((y ^ 2)⁻¹) ^ (-(1 : ℝ) / 2) = -y := by
    rw [← hsq, ← Real.rpow_neg (by positivity), ← Real.rpow_mul hv.le]
    ring_nf
    exact Real.rpow_one (-y)
  rw [example22G1, ite_of_false hy0.not_gt, ite_of_false hy0.ne, hsum,
    Real.mul_rpow hden.le (by positivity), hrpow_inv]
  ring

/-- Positive trajectory `x₁⁺(t) = exp((-1 + ε) t)` solves `x₁' = -x₁ + f₁(x₁)`. -/
theorem example22_pos_traj_hasDerivAt (ε t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp ((-1 + ε) * s))
      (-Real.exp ((-1 + ε) * t) + example22F1 ε (Real.exp ((-1 + ε) * t))) t := by
  have hpos : 0 < Real.exp ((-1 + ε) * t) := Real.exp_pos _
  rw [example22F1, ite_of_true hpos.le]
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp ((-1 + ε) * s))
      (Real.exp ((-1 + ε) * t) * ((-1 + ε) * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-1 + ε)).exp
  refine hd.congr_deriv ?_
  ring

/-- Forward conjugacy along the positive trajectory `x₁⁺(t) = exp((-1 + ε) t)`:
`H₁(x₁⁺(t)) = (1 - ε) exp(-t)` solves `y₁' = -y₁`. -/
theorem example22_pos_traj_conj {ε : ℝ} (hε1 : ε < 1 / 3) (t : ℝ) :
    example22H1 ε (Real.exp ((-1 + ε) * t)) = (1 - ε) * Real.exp (-t) ∧
      HasDerivAt (fun s : ℝ ↦ example22H1 ε (Real.exp ((-1 + ε) * s)))
        (-(example22H1 ε (Real.exp ((-1 + ε) * t)))) t := by
  have h1e : 0 < 1 - ε := by linarith
  have hfun : ∀ s : ℝ, example22H1 ε (Real.exp ((-1 + ε) * s)) = (1 - ε) * Real.exp (-s) := by
    intro s
    rw [example22H1, ite_of_true (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    field_simp [h1e.ne']
    ring
  refine ⟨hfun t, ?_⟩
  have hfn : (fun s : ℝ ↦ example22H1 ε (Real.exp ((-1 + ε) * s))) =
      fun s : ℝ ↦ (1 - ε) * Real.exp (-s) := funext hfun
  rw [hfn, hfun t]
  have hd : HasDerivAt (fun s : ℝ ↦ (1 - ε) * Real.exp (-s))
      ((1 - ε) * (Real.exp (-t) * -1)) t :=
    (hasDerivAt_neg t).exp.const_mul (1 - ε)
  refine hd.congr_deriv ?_
  ring

/-- Negative trajectory `x₁⁻(t) = -((1 - ε) exp(2 t) + ε)^{-1/2}` solves `x₁' = -x₁ + f₁(x₁)`. -/
theorem example22_neg_traj_hasDerivAt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -((1 - ε) * Real.exp (2 * s) + ε) ^ (-(1 : ℝ) / 2))
      (-(-((1 - ε) * Real.exp (2 * t) + ε) ^ (-(1 : ℝ) / 2)) +
        example22F1 ε (-((1 - ε) * Real.exp (2 * t) + ε) ^ (-(1 : ℝ) / 2))) t := by
  have h1e : 0 < 1 - ε := by linarith
  let z : ℝ → ℝ := fun s ↦ (1 - ε) * Real.exp (2 * s) + ε
  have hz_pos (s : ℝ) : 0 < z s := by dsimp [z]; positivity
  have hx_neg : -((z t) ^ (-(1 : ℝ) / 2)) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (hz_pos t) _)
  rw [example22F1, ite_of_false hx_neg.not_ge]
  have hz_deriv : HasDerivAt z ((1 - ε) * (Real.exp (2 * t) * (2 * 1))) t := by
    dsimp [z]
    exact (((hasDerivAt_id' t).const_mul 2).exp.const_mul (1 - ε)).add_const ε
  have hr_deriv : HasDerivAt (fun s ↦ -(z s) ^ (-(1 : ℝ) / 2))
      (-(((1 - ε) * (Real.exp (2 * t) * (2 * 1))) * (-(1 : ℝ) / 2) *
        (z t) ^ (-(1 : ℝ) / 2 - 1))) t :=
    (hz_deriv.rpow_const (p := -(1 : ℝ) / 2) (Or.inl (hz_pos t).ne')).neg
  refine hr_deriv.congr_deriv ?_
  have hpow3 :
      (-(z t ^ (-(1 : ℝ) / 2))) ^ 3 = -((z t) ^ (-(1 : ℝ) / 2) * (z t) ^ (-1 : ℝ)) := by
    have hsq : ((z t) ^ (-(1 : ℝ) / 2)) ^ 2 = (z t) ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast ((z t) ^ (-(1 : ℝ) / 2)) 2, ← Real.rpow_mul (hz_pos t).le]
      norm_num
    calc (-(z t ^ (-(1 : ℝ) / 2))) ^ 3
        = -(z t ^ (-(1 : ℝ) / 2) * (z t ^ (-(1 : ℝ) / 2)) ^ 2) := by ring
      _ = -(z t ^ (-(1 : ℝ) / 2) * z t ^ (-1 : ℝ)) := by rw [hsq]
  have hsplit : (z t) ^ (-(1 : ℝ) / 2 - 1) = (z t) ^ (-(1 : ℝ) / 2) * (z t) ^ (-1 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add (hz_pos t)]
  have hexp_eq : (1 - ε) * Real.exp (2 * t) = z t - ε := by dsimp [z]; ring
  have hzz : z t * (z t) ^ (-1 : ℝ) = 1 := by
    rw [Real.rpow_neg_one, mul_inv_cancel₀ (hz_pos t).ne']
  rw [hpow3, hsplit]
  calc -(((1 - ε) * (Real.exp (2 * t) * (2 * 1))) * (-(1 : ℝ) / 2) *
          ((z t) ^ (-(1 : ℝ) / 2) * (z t) ^ (-1 : ℝ)))
      = (z t) ^ (-(1 : ℝ) / 2) * (z t) ^ (-1 : ℝ) * ((1 - ε) * Real.exp (2 * t)) := by ring
    _ = (z t) ^ (-(1 : ℝ) / 2) * (z t) ^ (-1 : ℝ) * (z t - ε) := by rw [hexp_eq]
    _ = (z t) ^ (-(1 : ℝ) / 2) * (z t * (z t) ^ (-1 : ℝ)) -
          ε * ((z t) ^ (-(1 : ℝ) / 2) * (z t) ^ (-1 : ℝ)) := by ring
    _ = -(-(z t) ^ (-(1 : ℝ) / 2)) + ε * -((z t) ^ (-(1 : ℝ) / 2) * (z t) ^ (-1 : ℝ)) := by
          rw [hzz]; ring

/-- Forward conjugacy along the negative trajectory `x₁⁻(t) = -((1 - ε) exp(2 t) + ε)^{-1/2}`:
`H₁(x₁⁻(t)) = (ε - 1) exp(-t)` solves `y₁' = -y₁`. -/
theorem example22_neg_traj_conj {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (t : ℝ) :
    example22H1 ε (-((1 - ε) * Real.exp (2 * t) + ε) ^ (-(1 : ℝ) / 2)) =
        (ε - 1) * Real.exp (-t) ∧
      HasDerivAt (fun s : ℝ ↦ example22H1 ε (-((1 - ε) * Real.exp (2 * s) + ε) ^ (-(1 : ℝ) / 2)))
        (-(example22H1 ε (-((1 - ε) * Real.exp (2 * t) + ε) ^ (-(1 : ℝ) / 2)))) t := by
  have h1e : 0 < 1 - ε := by linarith
  have hfun : ∀ s : ℝ,
      example22H1 ε (-((1 - ε) * Real.exp (2 * s) + ε) ^ (-(1 : ℝ) / 2)) =
        (ε - 1) * Real.exp (-s) := by
    intro s
    let z : ℝ := (1 - ε) * Real.exp (2 * s) + ε
    have hz : 0 < z := by dsimp [z]; positivity
    have hx : -(z ^ (-(1 : ℝ) / 2)) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos hz _)
    have hneg_x : -(-(z ^ (-(1 : ℝ) / 2))) = z ^ (-(1 : ℝ) / 2) := neg_neg _
    have hpow : (z ^ (-(1 : ℝ) / 2)) ^ (-2 : ℝ) = z := by
      rw [← Real.rpow_mul hz.le]
      norm_num
    have hdiff : z - ε = (1 - ε) * Real.exp (2 * s) := by dsimp [z]; ring
    have hrhs : ((1 - ε) * Real.exp (2 * s)) ^ (-(1 : ℝ) / 2) =
        (1 - ε) ^ (-(1 : ℝ) / 2) * Real.exp (-s) := by
      rw [Real.mul_rpow h1e.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have h1e_comb : (1 - ε) ^ ((3 : ℝ) / 2) * (1 - ε) ^ (-(1 : ℝ) / 2) = 1 - ε := by
      rw [← Real.rpow_add h1e]
      norm_num
    rw [example22H1, ite_of_false hx.not_gt, ite_of_false hx.ne, hneg_x, hpow, hdiff, hrhs]
    calc -(1 - ε) ^ ((3 : ℝ) / 2) * ((1 - ε) ^ (-(1 : ℝ) / 2) * Real.exp (-s))
        = -((1 - ε) ^ ((3 : ℝ) / 2) * (1 - ε) ^ (-(1 : ℝ) / 2)) * Real.exp (-s) := by ring
      _ = -(1 - ε) * Real.exp (-s) := by rw [h1e_comb]
      _ = (ε - 1) * Real.exp (-s) := by ring
  refine ⟨hfun t, ?_⟩
  have hfn : (fun s : ℝ ↦ example22H1 ε (-((1 - ε) * Real.exp (2 * s) + ε) ^ (-(1 : ℝ) / 2))) =
      fun s : ℝ ↦ (ε - 1) * Real.exp (-s) := funext hfun
  rw [hfn, hfun t]
  have hd : HasDerivAt (fun s : ℝ ↦ (ε - 1) * Real.exp (-s))
      ((ε - 1) * (Real.exp (-t) * -1)) t :=
    (hasDerivAt_neg t).exp.const_mul (ε - 1)
  refine hd.congr_deriv ?_
  ring

/-- Symmetric trajectory conjugacy for the unstable subsystem `x₂' = x₂ + f₂(x₂)` on `t < 0`
via `x₂(t) = x₁(-t)` and `H₂ = H₁`. -/
theorem example22_unstable_traj_conj {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp ((1 - ε) * s))
      (Real.exp ((1 - ε) * t) + example22F2 ε (Real.exp ((1 - ε) * t))) t ∧
    example22H2 ε (Real.exp ((1 - ε) * t)) = (1 - ε) * Real.exp t ∧
    HasDerivAt (fun s : ℝ ↦ -((1 - ε) * Real.exp (-2 * s) + ε) ^ (-(1 : ℝ) / 2))
      (-((1 - ε) * Real.exp (-2 * t) + ε) ^ (-(1 : ℝ) / 2) +
        example22F2 ε (-((1 - ε) * Real.exp (-2 * t) + ε) ^ (-(1 : ℝ) / 2))) t ∧
    example22H2 ε (-((1 - ε) * Real.exp (-2 * t) + ε) ^ (-(1 : ℝ) / 2)) = (ε - 1) * Real.exp t := by
  have hpos1 : HasDerivAt (fun s : ℝ ↦ Real.exp ((-1 + ε) * -s))
      ((-Real.exp ((-1 + ε) * -t) + example22F1 ε (Real.exp ((-1 + ε) * -t))) * -1) t :=
    (example22_pos_traj_hasDerivAt ε (-t)).comp t (hasDerivAt_neg t)
  have hpos_eq : (fun s : ℝ ↦ Real.exp ((-1 + ε) * -s)) = fun s : ℝ ↦ Real.exp ((1 - ε) * s) := by
    ext s; congr 1; ring
  rw [hpos_eq] at hpos1
  have hneg1 : HasDerivAt (fun s : ℝ ↦ -((1 - ε) * Real.exp (2 * -s) + ε) ^ (-(1 : ℝ) / 2))
      ((-(-((1 - ε) * Real.exp (2 * -t) + ε) ^ (-(1 : ℝ) / 2)) +
        example22F1 ε (-((1 - ε) * Real.exp (2 * -t) + ε) ^ (-(1 : ℝ) / 2))) * -1) t :=
    (example22_neg_traj_hasDerivAt hε0 hε1 (-t)).comp t (hasDerivAt_neg t)
  have hneg_eq : (fun s : ℝ ↦ -((1 - ε) * Real.exp (2 * -s) + ε) ^ (-(1 : ℝ) / 2)) =
      fun s : ℝ ↦ -((1 - ε) * Real.exp (-2 * s) + ε) ^ (-(1 : ℝ) / 2) := by
    ext s; simp only [show (2 : ℝ) * -s = -2 * s by ring]
  rw [hneg_eq] at hneg1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hpos1.congr_deriv ?_
    have hexp : (-1 + ε) * -t = (1 - ε) * t := by ring
    rw [hexp, example22F2]
    ring
  · simpa [example22H2, show (-1 + ε) * -t = (1 - ε) * t by ring] using
      (example22_pos_traj_conj hε1 (-t)).1
  · refine hneg1.congr_deriv ?_
    have hexp : 2 * -t = -2 * t := by ring
    rw [hexp, example22F2]
    ring
  · simpa [example22H2, show 2 * -t = -2 * t by ring] using
      (example22_neg_traj_conj hε0 hε1 (-t)).1

private lemma example22H1_hasDerivWithinAt_Icc_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {x : ℝ} (hx0 : 0 ≤ x) :
    HasDerivWithinAt (example22H1 ε) (if x = 0 then 0 else x ^ (ε / (1 - ε))) (Icc 0 1) x := by
  have h1e : 0 < 1 - ε := by linarith
  have hexp_pos : 0 < ε / (1 - ε) := div_pos hε0 h1e
  rcases eq_or_lt_of_le hx0 with rfl | hx
  · rw [ite_of_true rfl, hasDerivWithinAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun z : ℝ ↦ (1 - ε) * z ^ (ε / (1 - ε))) 0 :=
      (continuousAt_id.rpow_const (Or.inr hexp_pos.le)).const_mul (1 - ε)
    have hlim :
        Tendsto (fun z : ℝ ↦ (1 - ε) * z ^ (ε / (1 - ε))) (𝓝[Icc 0 1 \ {0}] 0) (𝓝 0) := by
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Icc 0 1 \ {0}))
      simpa [Real.zero_rpow hexp_pos.ne'] using h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_pos : 0 < z := lt_of_le_of_ne hz.1.1 (Ne.symm hz.2)
    simp only [slope_def_field, example22H1_zero, sub_zero]
    rw [example22H1, ite_of_true hz_pos]
    have hpow : z ^ (1 / (1 - ε)) = z ^ (ε / (1 - ε)) * z := by
      conv_lhs => rw [show 1 / (1 - ε) = ε / (1 - ε) + 1 by field_simp [h1e.ne']; ring]
      rw [Real.rpow_add hz_pos, Real.rpow_one]
    rw [hpow]
    field_simp [hz_pos.ne']
  · rw [ite_of_false hx.ne']
    have hev : example22H1 ε =ᶠ[𝓝 x] fun z ↦ (1 - ε) * z ^ (1 / (1 - ε)) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      rw [example22H1, ite_of_true (mem_Ioi.mp hz)]
    have hd : HasDerivAt (fun z ↦ (1 - ε) * z ^ (1 / (1 - ε)))
        ((1 - ε) * (1 * (1 / (1 - ε)) * x ^ (1 / (1 - ε) - 1))) x :=
      ((hasDerivAt_id' x).rpow_const (p := 1 / (1 - ε)) (Or.inl hx.ne')).const_mul (1 - ε)
    refine (hd.congr_of_eventuallyEq hev).hasDerivWithinAt.congr_deriv ?_
    have hexp : 1 / (1 - ε) - 1 = ε / (1 - ε) := by field_simp [h1e.ne']; ring
    rw [hexp]
    field_simp [h1e.ne']

private lemma example22H1_hasDerivWithinAt_Icc_nonpos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {x : ℝ} (hx1 : -1 ≤ x) (hx0 : x ≤ 0) :
    HasDerivWithinAt (example22H1 ε)
      (((1 - ε) / (1 - ε * x ^ 2)) ^ ((3 : ℝ) / 2)) (Icc (-1) 0) x := by
  have h1e : 0 < 1 - ε := by linarith
  rcases eq_or_lt_of_le hx0 with rfl | hx
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    let g : ℝ → ℝ := fun z ↦ (1 - ε) ^ ((3 : ℝ) / 2) * (1 - ε * z ^ 2) ^ (-(1 : ℝ) / 2)
    have hg0 : g 0 = ((1 - ε) / (1 - ε * 0 ^ 2)) ^ ((3 : ℝ) / 2) := by
      dsimp [g]
      simp
    have hcont : ContinuousAt g 0 := by
      refine ContinuousAt.const_mul ?_ _
      refine (continuousAt_const.sub
        (continuousAt_const.mul (continuousAt_id.pow 2))).rpow_const ?_
      left; norm_num
    have hlim : Tendsto g (𝓝[Icc (-1) 0 \ {0}] 0)
        (𝓝 (((1 - ε) / (1 - ε * 0 ^ 2)) ^ ((3 : ℝ) / 2))) := by
      rw [← hg0]
      exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Icc (-1) 0 \ {0}))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_neg : z < 0 := lt_of_le_of_ne hz.1.2 hz.2
    simp only [slope_def_field, example22H1_zero, sub_zero,
      example22H1_neg_eq hε1 (by linarith [hz.1.1]) hz_neg, g]
    field_simp [hz_neg.ne]
  · have hxsq : x ^ 2 ≤ 1 := sq_le_one_of_Icc ⟨hx1, by linarith⟩
    have hden : 0 < 1 - ε * x ^ 2 := by nlinarith [sq_nonneg x]
    let g : ℝ → ℝ := fun z ↦ (1 - ε) ^ ((3 : ℝ) / 2) * z * (1 - ε * z ^ 2) ^ (-(1 : ℝ) / 2)
    have hev : example22H1 ε =ᶠ[𝓝 x] g := by
      filter_upwards [Ioo_mem_nhds (show (-3 / 2 : ℝ) < x by linarith) hx] with z hz
      exact example22H1_neg_eq hε1 hz.1.le hz.2
    have hinner : HasDerivAt (fun z : ℝ ↦ 1 - ε * z ^ 2) (0 - ε * (2 * x ^ 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_pow 2 x)).const_mul ε)
    have hpow_d : HasDerivAt (fun z : ℝ ↦ (1 - ε * z ^ 2) ^ (-(1 : ℝ) / 2))
        ((0 - ε * (2 * x ^ 1)) * (-(1 : ℝ) / 2) * (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2 - 1)) x :=
      hinner.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hden.ne')
    have hg_d : HasDerivAt g
        (((1 - ε) ^ ((3 : ℝ) / 2) * 1) * (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2) +
          ((1 - ε) ^ ((3 : ℝ) / 2) * x) *
            ((0 - ε * (2 * x ^ 1)) * (-(1 : ℝ) / 2) *
              (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2 - 1))) x :=
      (((hasDerivAt_id' x).const_mul ((1 - ε) ^ ((3 : ℝ) / 2))).mul hpow_d)
    refine (hg_d.congr_of_eventuallyEq hev).hasDerivWithinAt.congr_deriv ?_
    have hsplit : (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2) =
        (1 - ε * x ^ 2) * (1 - ε * x ^ 2) ^ (-(3 : ℝ) / 2) := by
      conv_lhs => rw [show -(1 : ℝ) / 2 = 1 + (-(3 : ℝ) / 2) by norm_num]
      rw [Real.rpow_add hden, Real.rpow_one]
    have hneg_pow : (1 - ε * x ^ 2) ^ (-(3 : ℝ) / 2) = ((1 - ε * x ^ 2) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hden.le]
    have hexp_eq : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
    rw [hexp_eq, hsplit, hneg_pow, Real.div_rpow h1e.le hden.le, div_eq_mul_inv]
    ring

/-- `H₁` is `1`-Lipschitz on `[-1, 1]` for `0 < ε < 1 / 3` (Example 2.1). -/
theorem example22H1_lipschitzOnWith {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    LipschitzOnWith 1 (example22H1 ε) (Icc (-1) 1) := by
  have h1e : 0 < 1 - ε := by linarith
  have hexp_pos : 0 < ε / (1 - ε) := div_pos hε0 h1e
  have hpos_lip : LipschitzOnWith 1 (example22H1 ε) (Icc 0 1) := by
    refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx ↦ example22H1_hasDerivWithinAt_Icc_nonneg hε0 hε1 hx.1) (fun x hx ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
    split_ifs with hx0
    · norm_num
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      rw [abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      exact Real.rpow_le_one hx_pos.le hx.2 hexp_pos.le
  have hneg_lip : LipschitzOnWith 1 (example22H1 ε) (Icc (-1) 0) := by
    refine (convex_Icc (-1) 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx ↦ example22H1_hasDerivWithinAt_Icc_nonpos hε0 hε1 hx.1 hx.2) (fun x hx ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
    have hxsq : x ^ 2 ≤ 1 := sq_le_one_of_Icc ⟨hx.1, by linarith [hx.2]⟩
    have hden : 0 < 1 - ε * x ^ 2 := by nlinarith [sq_nonneg x]
    have hle1 : (1 - ε) / (1 - ε * x ^ 2) ≤ 1 := by
      rw [div_le_one hden]
      nlinarith [sq_nonneg x]
    rw [abs_of_nonneg (Real.rpow_nonneg (div_nonneg h1e.le hden.le) _)]
    exact Real.rpow_le_one (div_nonneg h1e.le hden.le) hle1 (by norm_num)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total y 0 with hy0 | hy0
  · simpa [Real.dist_eq] using hneg_lip.dist_le_mul x ⟨hx.1, hx0⟩ y ⟨hy.1, hy0⟩
  · have h1 := hneg_lip.dist_le_mul x ⟨hx.1, hx0⟩ 0 ⟨by norm_num, le_rfl⟩
    have h2 := hpos_lip.dist_le_mul 0 ⟨le_rfl, zero_le_one⟩ y ⟨hy0, hy.2⟩
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, example22H1_zero,
      sub_zero, zero_sub, abs_neg] at h1 h2
    have htri := abs_sub (example22H1 ε x) (example22H1 ε y)
    rw [abs_of_nonpos hx0] at h1
    rw [abs_of_nonneg hy0] at h2
    rw [abs_of_nonpos (sub_nonpos.mpr (hx0.trans hy0))]
    linarith
  · have h1 := hpos_lip.dist_le_mul x ⟨hx0, hx.2⟩ 0 ⟨le_rfl, zero_le_one⟩
    have h2 := hneg_lip.dist_le_mul 0 ⟨by norm_num, le_rfl⟩ y ⟨hy.1, hy0⟩
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, example22H1_zero,
      sub_zero, zero_sub, abs_neg] at h1 h2
    have htri := abs_sub (example22H1 ε x) (example22H1 ε y)
    rw [abs_of_nonneg hx0] at h1
    rw [abs_of_nonpos hy0] at h2
    rw [abs_of_nonneg (sub_nonneg.mpr (hy0.trans hx0))]
    linarith
  · simpa [Real.dist_eq] using hpos_lip.dist_le_mul x ⟨hx0, hx.2⟩ y ⟨hy0, hy.2⟩

/-- `H₁` is continuous on `[-1, 1]` for `0 < ε < 1 / 3` (Example 2.1). -/
theorem example22H1_continuousOn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ContinuousOn (example22H1 ε) (Icc (-1) 1) :=
  (example22H1_lipschitzOnWith hε0 hε1).continuousOn

/-- `H₁` is not differentiable at `0`: its right-hand derivative is `0` while its left-hand
derivative is `(1 - ε)^{3/2} ≠ 0` (Example 2.1). -/
theorem example22H1_not_differentiableAt_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ¬ DifferentiableAt ℝ (example22H1 ε) 0 := by
  rintro ⟨f', hf'⟩
  have hd : HasDerivAt (example22H1 ε) (f' 1) 0 := hf'.hasDerivAt
  have h1e : 0 < 1 - ε := by linarith
  have hd_pos : HasDerivWithinAt (example22H1 ε) 0 (Icc 0 1) 0 := by
    simpa using example22H1_hasDerivWithinAt_Icc_nonneg hε0 hε1 le_rfl
  have hd_neg : HasDerivWithinAt (example22H1 ε) ((1 - ε) ^ ((3 : ℝ) / 2)) (Icc (-1) 0) 0 := by
    have h := example22H1_hasDerivWithinAt_Icc_nonpos hε0 hε1 (by norm_num) le_rfl
    simpa using h
  have hd0 : f' 1 = 0 := by
    have heq := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 ⟨le_rfl, zero_le_one⟩).eq
      hd.hasDerivWithinAt hd_pos
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
  have hd1 : f' 1 = (1 - ε) ^ ((3 : ℝ) / 2) := by
    have heq := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩).eq
      hd.hasDerivWithinAt hd_neg
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
  have hne : ((1 - ε) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos h1e _).ne'
  exact hne (hd1.symm.trans hd0)

/-- Left-inverse identity `G₁(H₁(x)) = x` for `x ∈ [-1, 1]` (Example 2.1). -/
theorem example22G1_left_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    example22G1 ε (example22H1 ε x) = x := by
  have h1e : 0 < 1 - ε := by linarith
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [example22H1_neg_eq hε1 (by linarith [hx.1]) hx_neg]
    have hxsq : x ^ 2 ≤ 1 := sq_le_one_of_Icc hx
    have hden : 0 < 1 - ε * x ^ 2 := by nlinarith [sq_nonneg x]
    have hy_neg : (1 - ε) ^ ((3 : ℝ) / 2) * x * (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos h1e _) hx_neg)
        (Real.rpow_pos_of_pos hden _)
    rw [example22G1_neg_eq hε0 hε1 hy_neg]
    have ha : ((1 - ε) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - ε) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1e.le]; norm_num
    have hb : ((1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 = (1 - ε * x ^ 2) ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden.le]; norm_num
    have hsq : ((1 - ε) ^ ((3 : ℝ) / 2) * x * (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 =
        (1 - ε) ^ (3 : ℝ) * x ^ 2 * (1 - ε * x ^ 2) ^ (-1 : ℝ) := by
      rw [mul_pow, mul_pow, ha, hb]
    have hcomb : (1 - ε) ^ (3 : ℝ) +
        ε * ((1 - ε) ^ ((3 : ℝ) / 2) * x * (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 =
        (1 - ε) ^ (3 : ℝ) * (1 - ε * x ^ 2) ^ (-1 : ℝ) := by
      rw [hsq, Real.rpow_neg_one]; field_simp [hden.ne']; ring
    have h1e_cancel : (1 - ε) ^ ((3 : ℝ) / 2) * (1 - ε) ^ (-((3 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add h1e]; norm_num
    have hden_cancel : (1 - ε * x ^ 2) ^ (-(1 : ℝ) / 2) * (1 - ε * x ^ 2) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hden]; norm_num
    rw [hcomb, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul h1e.le, ← Real.rpow_mul hden.le]
    norm_num
    calc (1 - ε) ^ ((3 : ℝ) / 2) * x * (1 - ε * x ^ 2) ^ (-((1 : ℝ) / 2)) *
          ((1 - ε) ^ (-((3 : ℝ) / 2)) * (1 - ε * x ^ 2) ^ ((1 : ℝ) / 2))
        = x * ((1 - ε) ^ ((3 : ℝ) / 2) * (1 - ε) ^ (-((3 : ℝ) / 2))) *
            ((1 - ε * x ^ 2) ^ (-((1 : ℝ) / 2)) * (1 - ε * x ^ 2) ^ ((1 : ℝ) / 2)) := by ring
      _ = x := by rw [h1e_cancel, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring, hden_cancel]; ring
  · simp
  · rw [example22H1, ite_of_true hx_pos]
    have hy_pos : 0 < (1 - ε) * x ^ (1 / (1 - ε)) :=
      mul_pos h1e (Real.rpow_pos_of_pos hx_pos _)
    rw [example22G1, ite_of_true hy_pos, mul_div_cancel_left₀ _ h1e.ne',
      ← Real.rpow_mul hx_pos.le, one_div_mul_cancel h1e.ne', Real.rpow_one]

/-- Right-inverse identity `H₁(G₁(y)) = y` for `y ∈ [-(1 - ε), 1 - ε]` (Example 2.1). -/
theorem example22G1_right_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {y : ℝ} (hy : y ∈ Icc (-(1 - ε)) (1 - ε)) :
    example22H1 ε (example22G1 ε y) = y := by
  have h1e : 0 < 1 - ε := by linarith
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rw [example22G1_neg_eq hε0 hε1 hy_neg]
    have hden : 0 < (1 - ε) ^ (3 : ℝ) + ε * y ^ 2 := by positivity
    have hx_neg : y * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2) < 0 :=
      mul_neg_of_neg_of_pos hy_neg (Real.rpow_pos_of_pos hden _)
    have hx_ge : -3 / 2 ≤ y * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2) := by
      have hden_ge : (1 - ε) ^ (3 : ℝ) ≤ (1 - ε) ^ (3 : ℝ) + ε * y ^ 2 := by nlinarith [sq_nonneg y]
      have hpow_le : ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2) ≤
          (1 - ε) ^ (-(3 : ℝ) / 2) := by
        calc _ ≤ ((1 - ε) ^ (3 : ℝ)) ^ (-(1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hden_ge (by norm_num)
          _ = (1 - ε) ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul h1e.le]; norm_num
      have hprod1 : -(1 - ε) * (1 - ε) ^ (-(3 : ℝ) / 2) ≤
          y * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2) := by
        have h1 := mul_le_mul_of_nonpos_left hpow_le hy_neg.le
        have h2 := mul_le_mul_of_nonneg_right hy.1 (Real.rpow_nonneg h1e.le (-(3 : ℝ) / 2))
        linarith
      have hprod_eq : -(1 - ε) * (1 - ε) ^ (-(3 : ℝ) / 2) = -(1 - ε) ^ (-(1 : ℝ) / 2) := by
        have hadd : (1 - ε) ^ (1 : ℝ) * (1 - ε) ^ (-(3 : ℝ) / 2) = (1 - ε) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_add h1e]; norm_num
        rw [Real.rpow_one] at hadd; linarith
      have hle23 : (1 - ε) ^ (-(1 : ℝ) / 2) ≤ (2 / 3 : ℝ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
      have h23_sq : ((2 / 3 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      have h23_le : (2 / 3 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 3 / 2 := by
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (-(1 : ℝ) / 2)]
      linarith
    rw [example22H1_neg_eq hε1 hx_ge hx_neg]
    have hb : (((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 =
        ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden.le]; norm_num
    have hsq : (y * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 =
        y ^ 2 * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-1 : ℝ) := by rw [mul_pow, hb]
    have hcomb : 1 - ε * (y * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 =
        (1 - ε) ^ (3 : ℝ) * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-1 : ℝ) := by
      rw [hsq, Real.rpow_neg_one]; field_simp [hden.ne']; ring
    have h1e_cancel : (1 - ε) ^ ((3 : ℝ) / 2) * (1 - ε) ^ (-((3 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add h1e]; norm_num
    have hden_cancel : ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2) *
        ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hden]; norm_num
    rw [hcomb, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul h1e.le, ← Real.rpow_mul hden.le]
    norm_num
    rw [show (1 - ε) ^ (3 : ℕ) = (1 - ε) ^ (3 : ℝ) by norm_cast]
    calc (1 - ε) ^ ((3 : ℝ) / 2) * (y * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-((1 : ℝ) / 2))) *
          ((1 - ε) ^ (-((3 : ℝ) / 2)) * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ ((1 : ℝ) / 2))
        = y * ((1 - ε) ^ ((3 : ℝ) / 2) * (1 - ε) ^ (-((3 : ℝ) / 2))) *
            (((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-((1 : ℝ) / 2)) *
              ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ ((1 : ℝ) / 2)) := by ring
      _ = y := by rw [h1e_cancel, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring, hden_cancel]; ring
  · simp
  · rw [example22G1, ite_of_true hy_pos]
    have hx_pos : 0 < (y / (1 - ε)) ^ (1 - ε) := Real.rpow_pos_of_pos (div_pos hy_pos h1e) _
    rw [example22H1, ite_of_true hx_pos, ← Real.rpow_mul (div_nonneg hy_pos.le h1e.le),
      mul_one_div_cancel h1e.ne', Real.rpow_one, mul_div_cancel₀ _ h1e.ne']

private lemma rpow_sub_le_rpow_sub {α x y : ℝ} (hα1 : α ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ α - x ^ α ≤ (y - x) ^ α := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.rpow_nonneg le_rfl α]
  · rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · simp [Real.rpow_nonneg le_rfl α]
    · have hy_pos : 0 < y := hx_pos.trans hxy_lt
      have ht0 : 0 < x / y := div_pos hx_pos hy_pos
      have ht1 : x / y < 1 := (div_lt_one hy_pos).mpr hxy_lt
      have h1t0 : 0 < 1 - x / y := sub_pos.mpr ht1
      have h1t1 : 1 - x / y ≤ 1 := by linarith
      have ha : x / y ≤ (x / y) ^ α := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hα1
      have hb : 1 - x / y ≤ (1 - x / y) ^ α := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h1t0 h1t1 hα1
      have hsum : 1 ≤ (x / y) ^ α + (1 - x / y) ^ α := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_pos_of_pos hy_pos α).le
      rw [mul_one, mul_add, ← Real.mul_rpow hy_pos.le ht0.le,
        ← Real.mul_rpow hy_pos.le h1t0.le, mul_div_cancel₀ _ hy_pos.ne',
        mul_sub, mul_one, mul_div_cancel₀ _ hy_pos.ne'] at hmul
      linarith

/-- `G₁` is `(1 - ε)`-Hölder continuous on `[-(1 - ε), 1 - ε]` for `0 < ε < 1 / 3`
(Example 2.1). -/
theorem example22G1_holderOnWith {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    HolderOnWith (Real.toNNReal ((1 - ε) ^ (-(1 - ε)) + 2))
      (Real.toNNReal (1 - ε)) (example22G1 ε) (Icc (-(1 - ε)) (1 - ε)) := by
  have h1e : 0 < 1 - ε := by linarith
  have h1e_lt : 1 - ε < 1 := by linarith
  have hC_pos : 0 ≤ (1 - ε) ^ (-(1 - ε)) + 2 := by positivity
  have hpos_branch : ∀ y : ℝ, 0 ≤ y → example22G1 ε y = (1 - ε) ^ (-(1 - ε)) * y ^ (1 - ε) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [Real.zero_rpow h1e.ne']
    · rw [example22G1, ite_of_true hy_pos, div_eq_mul_inv,
        Real.mul_rpow hy_pos.le (inv_nonneg.mpr h1e.le), mul_comm,
        ← Real.rpow_neg_one, ← Real.rpow_mul h1e.le]
      ring_nf
  have hpos_holder : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |example22G1 ε x - example22G1 ε y| ≤ (1 - ε) ^ (-(1 - ε)) * |x - y| ^ (1 - ε) := by
    intro x y hx hy
    rw [hpos_branch x hx, hpos_branch y hy, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg h1e.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1e.le _)
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy h1e.le)), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact rpow_sub_le_rpow_sub h1e_lt.le hx hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx h1e.le)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact rpow_sub_le_rpow_sub h1e_lt.le hy hyx
  have hneg_lip : LipschitzOnWith 2 (example22G1 ε) (Icc (-(1 - ε)) 0) := by
    refine (convex_Icc (-(1 - ε)) 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun y ↦ (1 - ε) ^ (3 : ℝ) * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(3 : ℝ) / 2))
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rcases eq_or_lt_of_le hy.2 with rfl | hy_neg
      · rw [hasDerivWithinAt_iff_tendsto_slope]
        let g : ℝ → ℝ := fun z ↦ ((1 - ε) ^ (3 : ℝ) + ε * z ^ 2) ^ (-(1 : ℝ) / 2)
        have hzero_term : (1 - ε) ^ (3 : ℝ) + ε * (0 : ℝ) ^ 2 = (1 - ε) ^ (3 : ℝ) := by ring
        have hg0 : g 0 = (1 - ε) ^ (3 : ℝ) * ((1 - ε) ^ (3 : ℝ) + ε * 0 ^ 2) ^ (-(3 : ℝ) / 2) := by
          dsimp [g]
          rw [hzero_term, ← Real.rpow_mul h1e.le, ← Real.rpow_mul h1e.le, ← Real.rpow_add h1e]
          norm_num
        have hcont : ContinuousAt g 0 := by
          refine (continuousAt_const.add
            (continuousAt_const.mul (continuousAt_id.pow 2))).rpow_const ?_
          dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
          rw [hzero_term]
          left; positivity
        have hlim : Tendsto g (𝓝[Icc (-(1 - ε)) 0 \ {0}] 0)
            (𝓝 ((1 - ε) ^ (3 : ℝ) * ((1 - ε) ^ (3 : ℝ) + ε * 0 ^ 2) ^ (-(3 : ℝ) / 2))) := by
          rw [← hg0]
          exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Icc (-(1 - ε)) 0 \ {0}))
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz_neg : z < 0 := lt_of_le_of_ne hz.1.2 hz.2
        simp only [slope_def_field, example22G1_zero, sub_zero,
          example22G1_neg_eq hε0 hε1 hz_neg, g]
        field_simp [hz_neg.ne]
      · have hden : 0 < (1 - ε) ^ (3 : ℝ) + ε * y ^ 2 := by positivity
        let g : ℝ → ℝ := fun z ↦ z * ((1 - ε) ^ (3 : ℝ) + ε * z ^ 2) ^ (-(1 : ℝ) / 2)
        have hev : example22G1 ε =ᶠ[𝓝 y] g := by
          filter_upwards [Iio_mem_nhds hy_neg] with z hz
          exact example22G1_neg_eq hε0 hε1 hz
        have hinner : HasDerivAt (fun z : ℝ ↦ (1 - ε) ^ (3 : ℝ) + ε * z ^ 2)
            (0 + ε * (2 * y ^ 1)) y :=
          (hasDerivAt_const y _).add (((hasDerivAt_pow 2 y)).const_mul ε)
        have hpow_d : HasDerivAt (fun z : ℝ ↦ ((1 - ε) ^ (3 : ℝ) + ε * z ^ 2) ^ (-(1 : ℝ) / 2))
            ((0 + ε * (2 * y ^ 1)) * (-(1 : ℝ) / 2) *
              ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2 - 1)) y :=
          hinner.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hden.ne')
        have hg_d : HasDerivAt g
            (1 * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2) +
              y * ((0 + ε * (2 * y ^ 1)) * (-(1 : ℝ) / 2) *
                ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2 - 1))) y :=
          (hasDerivAt_id' y).mul hpow_d
        refine (hg_d.congr_of_eventuallyEq hev).hasDerivWithinAt.congr_deriv ?_
        have hsplit : ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(1 : ℝ) / 2) =
            ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) *
              ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(3 : ℝ) / 2) := by
          conv_lhs => rw [show -(1 : ℝ) / 2 = 1 + (-(3 : ℝ) / 2) by norm_num]
          rw [Real.rpow_add hden, Real.rpow_one]
        have hexp_eq : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
        rw [hexp_eq, hsplit]
        ring
    · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs]
      have hden : 0 < (1 - ε) ^ (3 : ℝ) + ε * y ^ 2 := by positivity
      have hden_ge : (1 - ε) ^ (3 : ℝ) ≤ (1 - ε) ^ (3 : ℝ) + ε * y ^ 2 := by
        nlinarith [sq_nonneg y]
      have hpow_le : ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(3 : ℝ) / 2) ≤
          ((1 - ε) ^ (3 : ℝ)) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hden_ge (by norm_num)
      have hbound : (1 - ε) ^ (3 : ℝ) * ((1 - ε) ^ (3 : ℝ)) ^ (-(3 : ℝ) / 2) ≤ 2 := by
        rw [← Real.rpow_mul h1e.le, ← Real.rpow_add h1e]
        norm_num
        have h23 : (2 / 3 : ℝ) ≤ 1 - ε := by linarith
        have hle := Real.rpow_le_rpow_of_nonpos (by norm_num) h23
          (show -(3 : ℝ) / 2 ≤ 0 by norm_num)
        have h23_sq : ((2 / 3 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        have h23_le : (2 / 3 : ℝ) ^ (-(3 : ℝ) / 2) ≤ 2 := by
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (-(3 : ℝ) / 2)]
        have hneg32 : -(3 / 2 : ℝ) = -3 / 2 := by norm_num
        rw [hneg32]
        linarith
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hden.le _))]
      calc (1 - ε) ^ (3 : ℝ) * ((1 - ε) ^ (3 : ℝ) + ε * y ^ 2) ^ (-(3 : ℝ) / 2)
          ≤ (1 - ε) ^ (3 : ℝ) * ((1 - ε) ^ (3 : ℝ)) ^ (-(3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ 2 := hbound
  have hneg_holder : ∀ x y : ℝ, x ∈ Icc (-(1 - ε)) 0 → y ∈ Icc (-(1 - ε)) 0 →
      |example22G1 ε x - example22G1 ε y| ≤ 2 * |x - y| ^ (1 - ε) := by
    intro x y hx hy
    have hlip := hneg_lip.dist_le_mul x hx y hy
    simp only [NNReal.coe_ofNat, Real.dist_eq] at hlip
    have hd_le1 : |x - y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rcases eq_or_lt_of_le (abs_nonneg (x - y)) with hd0 | hd_pos
    · rw [← hd0] at hlip ⊢
      simpa [Real.zero_rpow h1e.ne'] using hlip
    · have hrpow := Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 h1e_lt.le
      rw [Real.rpow_one] at hrpow
      nlinarith
  rw [HolderOnWith]
  intro x hx y hy
  simp only [edist_dist]
  rw [ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y))
      (p := ((Real.toNNReal (1 - ε) : ℝ≥0) : ℝ)) (NNReal.coe_nonneg _),
    ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.coe_toNNReal _ hC_pos, Real.coe_toNNReal _ h1e.le, Real.dist_eq, Real.dist_eq]
  have hC1 : (1 - ε) ^ (-(1 - ε)) ≤ (1 - ε) ^ (-(1 - ε)) + 2 := by linarith
  have hC2 : (2 : ℝ) ≤ (1 - ε) ^ (-(1 - ε)) + 2 := by
    linarith [Real.rpow_nonneg h1e.le (-(1 - ε))]
  have hcross : ∀ {u v : ℝ}, u ∈ Icc (-(1 - ε)) 0 → 0 ≤ v →
      |example22G1 ε u - example22G1 ε v| ≤ ((1 - ε) ^ (-(1 - ε)) + 2) * |u - v| ^ (1 - ε) := by
    intro u v hu hv
    have h1 := hneg_holder u 0 hu ⟨by linarith, le_rfl⟩
    have h2 := hpos_holder 0 v le_rfl hv
    simp only [example22G1_zero, sub_zero, zero_sub, abs_neg] at h1 h2
    have hau : |u| ≤ |u - v| := by
      rw [abs_of_nonpos hu.2, abs_of_nonpos (by linarith [hu.2, hv])]; linarith [hu.2, hv]
    have hav : |v| ≤ |u - v| := by
      rw [abs_of_nonneg hv, abs_of_nonpos (by linarith [hu.2, hv])]; linarith [hu.2, hv]
    calc |example22G1 ε u - example22G1 ε v|
        ≤ |example22G1 ε u| + |example22G1 ε v| := by simpa using abs_sub _ _
      _ ≤ 2 * |u| ^ (1 - ε) + (1 - ε) ^ (-(1 - ε)) * |v| ^ (1 - ε) := add_le_add h1 h2
      _ ≤ 2 * |u - v| ^ (1 - ε) + (1 - ε) ^ (-(1 - ε)) * |u - v| ^ (1 - ε) := by gcongr
      _ = ((1 - ε) ^ (-(1 - ε)) + 2) * |u - v| ^ (1 - ε) := by ring
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total y 0 with hy0 | hy0
  · exact (hneg_holder x y ⟨hx.1, hx0⟩ ⟨hy.1, hy0⟩).trans
      (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg (abs_nonneg _) _))
  · exact hcross ⟨hx.1, hx0⟩ hy0
  · rw [abs_sub_comm (example22G1 ε x), abs_sub_comm x]
    exact hcross ⟨hy.1, hy0⟩ hx0
  · exact (hpos_holder x y hx0 hy0).trans
      (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg (abs_nonneg _) _))

/-- `G₁` is not Lipschitz on `[-(1 - ε), 1 - ε]` for any `L : ℝ≥0` (Example 2.1). -/
theorem example22G1_not_lipschitzOnWith {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (L : ℝ≥0) :
    ¬ LipschitzOnWith L (example22G1 ε) (Icc (-(1 - ε)) (1 - ε)) := by
  intro hLip
  have h1e : 0 < 1 - ε := by linarith
  let M : ℝ := (L : ℝ) * (1 - ε) + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [mul_nonneg (NNReal.coe_nonneg L) h1e.le]
  have hM_pos : 0 < M := by linarith
  let t : ℝ := M ^ (-(1 / ε)) / 2
  have ht0 : 0 < t := mul_pos (Real.rpow_pos_of_pos hM_pos _) (by norm_num)
  have ht1 : t < 1 := by
    have hpow_le : M ^ (-(1 / ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hM (neg_nonpos.mpr (by positivity))
    dsimp [t]; linarith
  let y : ℝ := (1 - ε) * t
  have hy_pos : 0 < y := mul_pos h1e ht0
  have hy_mem : y ∈ Icc (-(1 - ε)) (1 - ε) := ⟨by linarith, by nlinarith⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-(1 - ε)) (1 - ε) := ⟨by linarith, h1e.le⟩
  have hdist := hLip.dist_le_mul y hy_mem 0 h0_mem
  simp only [Real.dist_eq, example22G1_zero, sub_zero] at hdist
  have hGy : example22G1 ε y = t ^ (1 - ε) := by
    rw [example22G1, ite_of_true hy_pos]
    dsimp [y]
    rw [mul_div_cancel_left₀ _ h1e.ne']
  rw [hGy, abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos hy_pos] at hdist
  have hsplit : t ^ (1 - ε) * t ^ ε = t := by
    rw [← Real.rpow_add ht0]
    norm_num
  have hmul : 1 ≤ (L : ℝ) * (1 - ε) * t ^ ε := by
    have h1 : t ^ (1 - ε) ≤ (L : ℝ) * (1 - ε) * (t ^ (1 - ε) * t ^ ε) := by
      calc t ^ (1 - ε) ≤ (L : ℝ) * ((1 - ε) * t) := hdist
        _ = (L : ℝ) * (1 - ε) * t := by ring
        _ = (L : ℝ) * (1 - ε) * (t ^ (1 - ε) * t ^ ε) := by rw [hsplit]
    have h2 : t ^ (1 - ε) * 1 ≤ t ^ (1 - ε) * ((L : ℝ) * (1 - ε) * t ^ ε) := by
      linarith [show (L : ℝ) * (1 - ε) * (t ^ (1 - ε) * t ^ ε) =
        t ^ (1 - ε) * ((L : ℝ) * (1 - ε) * t ^ ε) by ring]
    exact le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos ht0 (1 - ε))
  have hte_lt : t ^ ε < M⁻¹ := by
    calc t ^ ε < (M ^ (-(1 / ε))) ^ ε :=
          Real.rpow_lt_rpow ht0.le
            (by dsimp [t]; linarith [Real.rpow_pos_of_pos hM_pos (-(1 / ε))]) hε0
      _ = M ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul hM_pos.le]
          congr 1; field_simp [hε0.ne']
      _ = M⁻¹ := Real.rpow_neg_one M
  have hlt1 : (L : ℝ) * (1 - ε) * t ^ ε < 1 := by
    have h2 : (L : ℝ) * (1 - ε) * t ^ ε ≤ (L : ℝ) * (1 - ε) * M⁻¹ :=
      mul_le_mul_of_nonneg_left hte_lt.le (by positivity)
    have h3 : (L : ℝ) * (1 - ε) < M := by dsimp [M]; linarith
    have h4 : (L : ℝ) * (1 - ε) * M⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hM_pos]
      exact h3
    linarith
  linarith

end Example22

/-! ### 2. Example 2.2: Nonautonomous Local Linearization -/

section Example23

/-- Explicit bounded solution `x(t) = 2 / (e^t + e^{-t})` in Example 2.2. -/
@[expose] def example23Sol (t : ℝ) : ℝ :=
  2 / (Real.exp t + Real.exp (-t))

/-- Forward conjugacy `H(t, x) = 1 / x - e^t / 2` in Example 2.2. -/
@[expose] def example23H (t x : ℝ) : ℝ :=
  1 / x - Real.exp t / 2

/-- Inverse conjugacy `G(t, y) = 2 / (e^t + 2 y)` in Example 2.2. -/
@[expose] def example23G (t y : ℝ) : ℝ :=
  2 / (Real.exp t + 2 * y)

/-- `example23Sol` solves `x' = -x + (2 e^{-t} / (e^t + e^{-t})) x` (Example 2.2). -/
theorem example23Sol_hasDerivAt (t : ℝ) :
    HasDerivAt example23Sol
      (-example23Sol t +
        (2 * Real.exp (-t) / (Real.exp t + Real.exp (-t))) * example23Sol t) t := by
  have hden : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
  have hden_d : HasDerivAt (fun s : ℝ ↦ Real.exp s + Real.exp (-s))
      (Real.exp t + Real.exp (-t) * -1) t :=
    (Real.hasDerivAt_exp t).add (hasDerivAt_neg t).exp
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * (Real.exp s + Real.exp (-s))⁻¹)
      (2 * (-(Real.exp t + Real.exp (-t) * -1) / (Real.exp t + Real.exp (-t)) ^ 2)) t :=
    (hden_d.inv hden).const_mul 2
  have hfn : (fun s : ℝ ↦ 2 * (Real.exp s + Real.exp (-s))⁻¹) = example23Sol := by
    ext s; simp [example23Sol, div_eq_mul_inv]
  rw [hfn] at hd
  refine hd.congr_deriv ?_
  dsimp [example23Sol]
  field_simp [hden]
  ring

/-- `H(t, x(t)) = e^{-t} / 2` solves `y' = -y` along `x(t) = example23Sol t` (Example 2.2). -/
theorem example23H_along_sol (t : ℝ) :
    example23H t (example23Sol t) = Real.exp (-t) / 2 := by
  dsimp [example23H, example23Sol]
  field_simp
  ring

/-- Derivative check `(d/dt) H(t, x(t)) = -H(t, x(t))` (Example 2.2). -/
theorem example23H_along_sol_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ example23H s (example23Sol s))
      (-(example23H t (example23Sol t))) t := by
  rw [funext example23H_along_sol, example23H_along_sol]
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) / 2) ((Real.exp (-t) * -1) / 2) t :=
    (hasDerivAt_neg t).exp.div_const 2
  refine hd.congr_deriv ?_
  ring

/-- `H(t, ·)` is uniformly `(1 / δ^2)`-Lipschitz on `|x| ≥ δ` for `0 < δ` (Example 2.2). -/
theorem example23H_lipschitz {δ : ℝ} (hδ : 0 < δ) (t x₁ x₂ : ℝ)
    (hx₁ : δ ≤ |x₁|) (hx₂ : δ ≤ |x₂|) :
    |example23H t x₁ - example23H t x₂| ≤ (1 / δ ^ 2) * |x₁ - x₂| := by
  have hx₁_ne : x₁ ≠ 0 := abs_pos.mp (hδ.trans_le hx₁)
  have hx₂_ne : x₂ ≠ 0 := abs_pos.mp (hδ.trans_le hx₂)
  have hdiff : example23H t x₁ - example23H t x₂ = (x₂ - x₁) / (x₁ * x₂) := by
    dsimp [example23H]
    field_simp [hx₁_ne, hx₂_ne]
    ring
  have hprod : δ ^ 2 ≤ |x₁ * x₂| := by
    rw [abs_mul, sq]
    exact mul_le_mul hx₁ hx₂ hδ.le (abs_nonneg _)
  rw [hdiff, abs_div, abs_sub_comm]
  calc |x₁ - x₂| / |x₁ * x₂|
      ≤ |x₁ - x₂| / δ ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ) hprod
    _ = (1 / δ ^ 2) * |x₁ - x₂| := by ring

/-- Left-inverse identity `G(t, H(t, x)) = x` for `x ≠ 0` (Example 2.2). -/
theorem example23G_left_inv (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    example23G t (example23H t x) = x := by
  dsimp [example23G, example23H]
  field_simp [hx]
  ring

/-- `G(t, ·)` is not uniformly Lipschitz on `(0, 1 / δ]` as `t → -∞` (Example 2.2). -/
theorem example23G_not_uniform_lipschitz {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    ∃ (t y₁ y₂ : ℝ), 0 < y₁ ∧ y₁ < y₂ ∧ y₂ ≤ 1 / δ ∧
      L * |y₁ - y₂| < |example23G t y₁ - example23G t y₂| := by
  let M : ℝ := max L 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right L 0]
  have hLM : L < M := by dsimp [M]; linarith [le_max_left L 0]
  let y₂ : ℝ := min (1 / δ) (1 / Real.sqrt M)
  let y₁ : ℝ := y₂ / 2
  have hy₂_pos : 0 < y₂ := lt_min (one_div_pos.mpr hδ) (one_div_pos.mpr (Real.sqrt_pos.mpr hM))
  have hy₁_pos : 0 < y₁ := half_pos hy₂_pos
  have hy₁_lt : y₁ < y₂ := half_lt_self hy₂_pos
  have hy₂_le : y₂ ≤ 1 / δ := min_le_left _ _
  have hy₂_sq : M * y₂ ^ 2 ≤ 1 := by
    have hle : y₂ ≤ 1 / Real.sqrt M := min_le_right _ _
    have hsq : y₂ ^ 2 ≤ M⁻¹ := by
      have hsq' : y₂ ^ 2 ≤ (1 / Real.sqrt M) ^ 2 := by nlinarith
      rwa [one_div_pow, Real.sq_sqrt hM.le, one_div] at hsq'
    calc M * y₂ ^ 2 ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left hsq hM.le
      _ = 1 := mul_inv_cancel₀ hM.ne'
  refine ⟨Real.log y₁, y₁, y₂, hy₁_pos, hy₁_lt, hy₂_le, ?_⟩
  have hexp : Real.exp (Real.log y₁) = y₁ := Real.exp_log hy₁_pos
  have hd₁ : 0 < Real.exp (Real.log y₁) + 2 * y₁ := by linarith
  have hd₂ : 0 < Real.exp (Real.log y₁) + 2 * y₂ := by linarith
  have hdiff : example23G (Real.log y₁) y₁ - example23G (Real.log y₁) y₂ =
      4 * (y₂ - y₁) /
        ((Real.exp (Real.log y₁) + 2 * y₁) * (Real.exp (Real.log y₁) + 2 * y₂)) := by
    dsimp [example23G]
    field_simp [hd₁.ne', hd₂.ne']
    ring
  have habs_diff : |example23G (Real.log y₁) y₁ - example23G (Real.log y₁) y₂| =
      4 * |y₁ - y₂| /
        ((Real.exp (Real.log y₁) + 2 * y₁) * (Real.exp (Real.log y₁) + 2 * y₂)) := by
    rw [hdiff, abs_div, abs_of_pos (mul_pos (by norm_num) (sub_pos.mpr hy₁_lt)),
      abs_of_pos (mul_pos hd₁ hd₂), abs_sub_comm, abs_of_pos (sub_pos.mpr hy₁_lt)]
  have hden_lt : (Real.exp (Real.log y₁) + 2 * y₁) * (Real.exp (Real.log y₁) + 2 * y₂) <
      4 * y₂ ^ 2 := by rw [hexp]; dsimp [y₁]; nlinarith [sq_pos_of_pos hy₂_pos]
  rw [habs_diff, lt_div_iff₀ (mul_pos hd₁ hd₂)]
  have habs_pos : 0 < |y₁ - y₂| := abs_pos.mpr (sub_ne_zero.mpr hy₁_lt.ne)
  have hstep1 : L * |y₁ - y₂| * ((Real.exp (Real.log y₁) + 2 * y₁) *
      (Real.exp (Real.log y₁) + 2 * y₂)) < M * |y₁ - y₂| * (4 * y₂ ^ 2) := by
    have ha : L * |y₁ - y₂| * ((Real.exp (Real.log y₁) + 2 * y₁) *
        (Real.exp (Real.log y₁) + 2 * y₂)) ≤
        M * |y₁ - y₂| * ((Real.exp (Real.log y₁) + 2 * y₁) *
          (Real.exp (Real.log y₁) + 2 * y₂)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLM.le habs_pos.le)
        (mul_pos hd₁ hd₂).le
    have hb : M * |y₁ - y₂| * ((Real.exp (Real.log y₁) + 2 * y₁) *
        (Real.exp (Real.log y₁) + 2 * y₂)) < M * |y₁ - y₂| * (4 * y₂ ^ 2) :=
      mul_lt_mul_of_pos_left hden_lt (mul_pos hM habs_pos)
    linarith
  have hstep2 : M * |y₁ - y₂| * (4 * y₂ ^ 2) ≤ 4 * |y₁ - y₂| := by
    have hrew : M * |y₁ - y₂| * (4 * y₂ ^ 2) = (M * y₂ ^ 2) * (4 * |y₁ - y₂|) := by ring
    rw [hrew]
    nlinarith [abs_nonneg (y₁ - y₂)]
  linarith

/-- Pointwise Hölder bound `|G(t, y₁) - G(t, y₂)| ≤ |y₁ - y₂|^q` claimed in Example 2.2
(`main.tex:713–714`) fails even on `0 < y₂ < y₁` with `|y₁ - y₂| < 1` at `t = -2`. -/
theorem example23G_pointwise_holder_fails :
    ∃ (t y₁ y₂ : ℝ), 0 < y₂ ∧ y₂ < y₁ ∧ |y₁ - y₂| < 1 ∧
      ∀ q : ℝ, 0 < q → q < 1 → |y₁ - y₂| ^ q < |example23G t y₁ - example23G t y₂| := by
  refine ⟨-2, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, fun q hq0 _ ↦ ?_⟩
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hexp_lt : Real.exp (-2) < 1 / 4 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he2
  have hdiff : example23G (-2) (1 / 2) - example23G (-2) (1 / 4) =
      -(1 / ((Real.exp (-2) + 1) * (Real.exp (-2) + 1 / 2))) := by
    rw [example23G, example23G]; field_simp; ring
  have hden_pos : 0 < (Real.exp (-2) + 1) * (Real.exp (-2) + 1 / 2) := by positivity
  have hden_lt : (Real.exp (-2) + 1) * (Real.exp (-2) + 1 / 2) < 1 := by nlinarith
  have hgt1 : 1 < |example23G (-2) (1 / 2) - example23G (-2) (1 / 4)| := by
    rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hden_pos)]
    exact (one_lt_div hden_pos).mpr hden_lt
  have hpow_lt1 : |(1 / 2 : ℝ) - 1 / 4| ^ q < 1 := by
    rw [show |(1 / 2 : ℝ) - 1 / 4| = 1 / 4 by norm_num]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hq0
  linarith

end Example23

/-! ### 3. Example 2.3: Unbounded Non-Uniformly-Lipschitz Perturbation -/

section Example21

/-- Tent-spike weight `ḡ(t)` on `[0, ∞)` supported on `⋃_{m ≥ 1} [m, m + 1 / m]` with peak
`c * m / 2` at `m + 1 / (2 * m)` (Example 2.3). -/
@[expose] def tentSpike (c t : ℝ) : ℝ :=
  let m : ℕ := Nat.floor t
  if 1 ≤ m ∧ t < (m : ℝ) + 1 / (m : ℝ) then
    c * (m : ℝ) ^ 2 * min (t - (m : ℝ)) ((m : ℝ) + 1 / (m : ℝ) - t)
  else 0

/-- Evenly extended tent-spike weight `μ(t) = ḡ(|t|)` on `ℝ` (Example 2.3). -/
@[expose] def example21Mu (c t : ℝ) : ℝ :=
  tentSpike c |t|

/-- Nonautonomous perturbation `f(t, x) = μ(t) sin(x)` on `ℝ × ℝ²` (Example 2.3). -/
@[expose] def example21F (c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ example21Mu c t * Real.sin (x.ofLp i)

private lemma tentSpike_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : 0 ≤ tentSpike c t := by
  dsimp [tentSpike]
  split_ifs with h
  · have ht0 : 0 ≤ t := by
      by_contra hlt
      rw [Nat.floor_of_nonpos (not_le.mp hlt).le] at h
      omega
    refine mul_nonneg (by positivity)
      (le_min (sub_nonneg.mpr (Nat.floor_le ht0)) (sub_nonneg.mpr h.2.le))
  · exact le_rfl

/-- Nonnegativity of `example21Mu c` for `0 ≤ c` (Example 2.3). -/
theorem example21Mu_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ example21Mu c t :=
  tentSpike_nonneg hc |t|

private lemma tentSpike_eq_zero_of_lt_one {c t : ℝ} (ht : t < 1) :
    tentSpike c t = 0 := by
  dsimp [tentSpike]
  rw [ite_eq_right_iff]
  rintro ⟨hm, _⟩
  have h1 : (1 : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast hm
  have ht0 : 0 ≤ t := by
    by_contra hlt
    rw [Nat.floor_of_nonpos (not_le.mp hlt).le] at hm
    omega
  linarith [Nat.floor_le ht0]

private lemma tentSpike_eq_on_Icc {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : t ∈ Icc (m : ℝ) ((m : ℝ) + 1)) :
    tentSpike c t = max 0 (c * (m : ℝ) ^ 2 * min (t - (m : ℝ)) ((m : ℝ) + 1 / (m : ℝ) - t)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have hfl : Nat.floor ((m : ℝ) + 1) = m + 1 := by
      rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    have hlhs : tentSpike c ((m : ℝ) + 1) = 0 := by
      simp only [tentSpike, hfl]; push_cast
      rw [sub_self, min_eq_left (by simp only [add_sub_cancel_left]; positivity),
        mul_zero, ite_self]
    have hinv : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hm)
    rw [hlhs, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (min_le_of_right_le (by linarith)))]
  · have hfl : Nat.floor t = m := (Nat.floor_eq_iff (le_trans hm_pos.le ht.1)).mpr ⟨ht.1, ht_lt⟩
    dsimp [tentSpike]; rw [hfl]
    by_cases hlt : t < (m : ℝ) + 1 / (m : ℝ)
    · rw [ite_of_true ⟨hm, hlt⟩, max_eq_right]
      exact mul_nonneg (by positivity) (le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlt.le))
    · rw [ite_of_false (fun h ↦ hlt h.2), max_eq_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (min_le_of_right_le (sub_nonpos.mpr (not_lt.mp hlt)))

private lemma tentSpike_continuous {c : ℝ} (hc : 0 ≤ c) : Continuous (tentSpike c) := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_or_ge t 1 with ht1 | ht1
  · exact continuousAt_const.congr (by
      filter_upwards [Iio_mem_nhds ht1] with s hs
      exact (tentSpike_eq_zero_of_lt_one hs).symm)
  · have hm : 1 ≤ Nat.floor t := Nat.le_floor (by exact_mod_cast ht1)
    have htm : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
    have htm1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hcont_m : ContinuousOn (tentSpike c) (Icc (Nat.floor t : ℝ) ((Nat.floor t : ℝ) + 1)) :=
      ContinuousOn.congr (by fun_prop) (fun s hs ↦ tentSpike_eq_on_Icc hc hm hs)
    rcases eq_or_lt_of_le htm with htm_eq | htm_gt
    · rw [← htm_eq]
      rcases eq_or_lt_of_le hm with hm1 | hm_gt
      · rw [← hm1, Nat.cast_one]
        have hcont_le : ContinuousOn (tentSpike c) (Iic (1 : ℝ)) :=
          (continuousOn_const (c := 0)).congr fun s hs ↦ by
            rcases lt_or_eq_of_le hs with hs_lt | rfl
            · exact tentSpike_eq_zero_of_lt_one hs_lt
            · rw [tentSpike_eq_on_Icc hc le_rfl (by norm_num : (1 : ℝ) ∈ Icc ((1 : ℕ) : ℝ) _)]
              norm_num
        have hcont_ge : ContinuousOn (tentSpike c) (Icc (1 : ℝ) 2) := by
          rwa [show Icc (Nat.floor t : ℝ) ((Nat.floor t : ℝ) + 1) = Icc 1 2 by rw [← hm1]; norm_num]
            at hcont_m
        refine (hcont_le.union_of_isClosed hcont_ge isClosed_Iic isClosed_Icc).continuousAt
          (Filter.mem_of_superset (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)) fun s hs ↦ ?_)
        rcases le_or_gt s 1 with hs1 | hs1
        · exact Or.inl hs1
        · exact Or.inr ⟨hs1.le, hs.le⟩
      · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.floor t ≠ 0)
        have hcont_k : ContinuousOn (tentSpike c) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
          ContinuousOn.congr (by fun_prop) (fun s hs ↦ tentSpike_eq_on_Icc hc (by omega) hs)
        have hcont_k1 : ContinuousOn (tentSpike c)
            (Icc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) := by
          simpa [hk_eq] using hcont_m
        rw [hk_eq]
        refine (hcont_k.union_of_isClosed hcont_k1 isClosed_Icc isClosed_Icc).continuousAt
          (Filter.mem_of_superset (Ioo_mem_nhds (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ) + 1)
            (by push_cast; linarith) (by linarith)) fun s hs ↦ ?_)
        rcases le_or_gt s ((k : ℝ) + 1) with hs1 | hs1
        · exact Or.inl ⟨hs.1.le, hs1⟩
        · exact Or.inr ⟨by push_cast; linarith, hs.2.le⟩
    · exact hcont_m.continuousAt (Icc_mem_nhds htm_gt htm1)

/-- Continuity of `example21Mu c` on `ℝ` for `0 ≤ c` (Example 2.3). -/
theorem example21Mu_continuous {c : ℝ} (hc : 0 ≤ c) :
    Continuous (example21Mu c) :=
  (tentSpike_continuous hc).comp continuous_abs

/-- Pointwise Lipschitz bound `‖f(t, x) - f(t, x̄)‖ ≤ μ(t) ‖x - x̄‖` on `ℝ²` (Example 2.3). -/
theorem example21F_lipschitz {c : ℝ} (hc : 0 ≤ c) (t : ℝ) (x x_bar : EuclideanSpace ℝ (Fin 2)) :
    ‖example21F c t x - example21F c t x_bar‖ ≤ example21Mu c t * ‖x - x_bar‖ := by
  have hμ : 0 ≤ example21Mu c t := example21Mu_nonneg hc t
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have hcomp (i : Fin 2) :
      ‖(example21F c t x - example21F c t x_bar) i‖ ^ 2 ≤
        (example21Mu c t) ^ 2 * ‖x i - x_bar i‖ ^ 2 := by
    have hci : ‖(example21F c t x - example21F c t x_bar) i‖ ≤
        example21Mu c t * ‖x i - x_bar i‖ := by
      simp only [example21F, PiLp.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg hμ]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hμ
    nlinarith [norm_nonneg ((example21F c t x - example21F c t x_bar) i),
      show (example21Mu c t * ‖x i - x_bar i‖) ^ 2 =
        (example21Mu c t) ^ 2 * ‖x i - x_bar i‖ ^ 2 by ring]
  have hsum : ‖x 0 - x_bar 0‖ ^ 2 + ‖x 1 - x_bar 1‖ ^ 2 =
      (Real.sqrt (‖x 0 - x_bar 0‖ ^ 2 + ‖x 1 - x_bar 1‖ ^ 2)) ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have hsq : ‖(example21F c t x - example21F c t x_bar) 0‖ ^ 2 +
      ‖(example21F c t x - example21F c t x_bar) 1‖ ^ 2 ≤
      (example21Mu c t * Real.sqrt (‖x 0 - x_bar 0‖ ^ 2 + ‖x 1 - x_bar 1‖ ^ 2)) ^ 2 := by
    calc _ ≤ (example21Mu c t) ^ 2 * (‖x 0 - x_bar 0‖ ^ 2 + ‖x 1 - x_bar 1‖ ^ 2) := by
          linarith [hcomp 0, hcomp 1]
      _ = _ := by rw [mul_pow, ← hsum]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hμ (Real.sqrt_nonneg _)))

/-- Pointwise norm bound `‖f(t, x)‖ ≤ 2 μ(t)` on `ℝ²` (Example 2.3). -/
theorem example21F_norm_le {c : ℝ} (hc : 0 ≤ c) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖example21F c t x‖ ≤ 2 * example21Mu c t := by
  have hμ : 0 ≤ example21Mu c t := example21Mu_nonneg hc t
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hcomp (i : Fin 2) : ‖example21F c t x i‖ ≤ example21Mu c t := by
    simp only [example21F, Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ]
    exact mul_le_of_le_one_right hμ (Real.abs_sin_le_one _)
  have hsq : ‖example21F c t x 0‖ ^ 2 + ‖example21F c t x 1‖ ^ 2 ≤ (2 * example21Mu c t) ^ 2 := by
    nlinarith [hcomp 0, hcomp 1, norm_nonneg (example21F c t x 0), norm_nonneg (example21F c t x 1)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma tentSpike_integral_nat_step {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    (∫ s in (n : ℝ)..((n : ℝ) + 1), tentSpike c s) ≤ c / 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : EqOn (tentSpike c) (fun _ ↦ 0) (uIcc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1)) := by
      intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      rcases lt_or_eq_of_le hs.2 with hs_lt | hs_eq
      · exact tentSpike_eq_zero_of_lt_one (by simpa using hs_lt)
      · rw [show s = 1 by simpa using hs_eq,
          tentSpike_eq_on_Icc hc le_rfl (by norm_num : (1 : ℝ) ∈ Icc ((1 : ℕ) : ℝ) _)]
        norm_num
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    positivity
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hinv_le : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
    have hcont : Continuous (tentSpike c) := tentSpike_continuous hc
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (n : ℝ) ((n : ℝ) + 1 / (n : ℝ)))
      (hcont.intervalIntegrable (μ := volume) ((n : ℝ) + 1 / (n : ℝ)) ((n : ℝ) + 1))
    have hright_zero :
        EqOn (tentSpike c) (fun _ ↦ 0) (uIcc ((n : ℝ) + 1 / (n : ℝ)) ((n : ℝ) + 1)) := by
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      rw [tentSpike_eq_on_Icc hc hn ⟨by linarith [hs.1, one_div_pos.mpr hn_pos], hs.2⟩,
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (min_le_of_right_le (sub_nonpos.mpr hs.1)))]
    have hright : (∫ s in ((n : ℝ) + 1 / (n : ℝ))..((n : ℝ) + 1), tentSpike c s) = 0 := by
      rw [intervalIntegral.integral_congr hright_zero, intervalIntegral.integral_zero]
    have hbound : ∀ s ∈ Icc (n : ℝ) ((n : ℝ) + 1 / (n : ℝ)), tentSpike c s ≤ c * (n : ℝ) / 2 := by
      intro s hs
      rw [tentSpike_eq_on_Icc hc hn ⟨hs.1, by linarith [hs.2]⟩]
      refine max_le (by positivity) ?_
      have hmin : min (s - (n : ℝ)) ((n : ℝ) + 1 / (n : ℝ) - s) ≤ 1 / (2 * (n : ℝ)) := by
        rcases le_total s ((n : ℝ) + 1 / (2 * (n : ℝ))) with hhalf | hhalf
        · exact min_le_of_left_le (by linarith)
        · refine min_le_of_right_le ?_
          have h2 : 1 / (n : ℝ) - 1 / (2 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
            field_simp [hn_pos.ne']; ring
          linarith
      calc c * (n : ℝ) ^ 2 * min (s - (n : ℝ)) ((n : ℝ) + 1 / (n : ℝ) - s)
          ≤ c * (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = c * (n : ℝ) / 2 := by field_simp [hn_pos.ne']
    have hint_le := intervalIntegral.integral_mono_on (by linarith [one_div_pos.mpr hn_pos])
      (hcont.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const hbound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hprod : (((n : ℝ) + 1 / (n : ℝ)) - (n : ℝ)) * (c * (n : ℝ) / 2) = c / 2 := by
      field_simp [hn_pos.ne']; ring
    linarith

private lemma example21Mu_unit_integral_nonneg {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in t..(t + 1), example21Mu c s) ≤ c := by
  have heq : EqOn (example21Mu c) (tentSpike c) (uIcc t (t + 1)) := fun s hs ↦ by
    rw [uIcc_of_le (by linarith)] at hs
    rw [example21Mu, abs_of_nonneg (by linarith [hs.1])]
  rw [intervalIntegral.integral_congr heq]
  let k : ℕ := Nat.floor t
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht
  have hk_gt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hcont : Continuous (tentSpike c) := tentSpike_continuous hc
  have hsub1 : (∫ s in t..(t + 1), tentSpike c s) ≤
      (∫ s in (k : ℝ)..((k : ℝ) + 2), tentSpike c s) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (k : ℝ) t)
      (hcont.intervalIntegrable (μ := volume) t ((k : ℝ) + 2))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) t (t + 1))
      (hcont.intervalIntegrable (μ := volume) (t + 1) ((k : ℝ) + 2))
    have h1 : 0 ≤ ∫ s in (k : ℝ)..t, tentSpike c s :=
      intervalIntegral.integral_nonneg hk_le (fun s _ ↦ tentSpike_nonneg hc s)
    have h2 : 0 ≤ ∫ s in (t + 1)..((k : ℝ) + 2), tentSpike c s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ ↦ tentSpike_nonneg hc s)
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (k : ℝ) ((k : ℝ) + 1))
    (hcont.intervalIntegrable (μ := volume) ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1))
  have hk2 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
  have hs1 := tentSpike_integral_nat_step hc k
  have hs2 := tentSpike_integral_nat_step hc (k + 1)
  rw [hk2] at hsplit hs2; push_cast at hs2
  exact hsub1.trans (by linarith)

/-- Uniform unit-interval integral bound `∫_t^{t+1} μ(s) ds ≤ c` for `0 < c` (Example 2.3). -/
theorem example21Mu_unit_integral_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (∫ s in t..(t + 1), example21Mu c s) ≤ c := by
  rcases le_or_gt 0 t with ht | ht
  · exact example21Mu_unit_integral_nonneg hc.le ht
  · rcases le_or_gt t (-1) with ht1 | ht1
    · have hrefl : (∫ s in t..(t + 1), example21Mu c s) =
          ∫ u in (-t - 1)..(-t), example21Mu c u := by
        have h := intervalIntegral.integral_comp_neg (a := t) (b := t + 1) (example21Mu c)
        have heven : (fun u : ℝ ↦ example21Mu c (-u)) = example21Mu c := by
          ext u; simp [example21Mu]
        rwa [heven, show -(t + 1) = -t - 1 by ring] at h
      rw [hrefl]
      simpa [show -t - 1 + 1 = -t by ring] using
        example21Mu_unit_integral_nonneg hc.le (show 0 ≤ -t - 1 by linarith)
    · have hzero : EqOn (example21Mu c) (fun _ ↦ 0) (uIcc t (t + 1)) := fun s hs ↦ by
        rw [uIcc_of_le (by linarith)] at hs
        exact tentSpike_eq_zero_of_lt_one (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
      exact hc.le

/-- Peak value `μ(m + 1 / (2 m)) = c * m / 2` for every `m ≥ 1` (Example 2.3). -/
theorem example21Mu_peak (c : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    example21Mu c ((m : ℝ) + 1 / (2 * (m : ℝ))) = c * (m : ℝ) / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnonneg : 0 ≤ (m : ℝ) + 1 / (2 * (m : ℝ)) := by positivity
  have hlt1 : (m : ℝ) + 1 / (2 * (m : ℝ)) < (m : ℝ) + 1 := by
    have : 1 / (2 * (m : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hfl : Nat.floor ((m : ℝ) + 1 / (2 * (m : ℝ))) = m :=
    (Nat.floor_eq_iff hnonneg).mpr ⟨le_add_of_nonneg_right (by positivity), hlt1⟩
  have hlt_inv : (m : ℝ) + 1 / (2 * (m : ℝ)) < (m : ℝ) + 1 / (m : ℝ) := by
    have : 1 / (2 * (m : ℝ)) < 1 / (m : ℝ) := div_lt_div_of_pos_left one_pos hm_pos (by linarith)
    linarith
  rw [example21Mu, abs_of_nonneg hnonneg]; dsimp [tentSpike]; rw [hfl, ite_of_true ⟨hm, hlt_inv⟩]
  have h1 : ((m : ℝ) + 1 / (2 * (m : ℝ))) - (m : ℝ) = 1 / (2 * (m : ℝ)) := by ring
  have h2 : (m : ℝ) + 1 / (m : ℝ) - ((m : ℝ) + 1 / (2 * (m : ℝ))) = 1 / (2 * (m : ℝ)) := by
    field_simp [hm_pos.ne']; ring
  rw [h1, h2, min_self]; field_simp [hm_pos.ne']

/-- `μ` is unbounded above on `ℝ` for every `0 < c` (Example 2.3). -/
theorem example21Mu_not_bddAbove {c : ℝ} (hc : 0 < c) :
    ¬ BddAbove (Set.range (example21Mu c)) := by
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max B 0 / c)
  let m : ℕ := max N 1
  have hle : c * (m : ℝ) / 2 ≤ B :=
    hB ⟨(m : ℝ) + 1 / (2 * (m : ℝ)), example21Mu_peak c (le_max_right N 1)⟩
  have hm_ge : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left N 1
  have h1 : 2 * max B 0 < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  nlinarith [le_max_left B 0]

end Example21

/-! ### 4. Open Conjecture Bridge (Section 2.4.2) -/

section OpenConjectureLink

open PaperLib

/-- Bridge between autonomous topological conjugacy and `isTopConjugate`. -/
theorem isAutonomousTopConjugate_iff_isTopConjugate {n : ℕ}
    (F L H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ODE.IsAutonomousTopologicalConjugacy F L H G ↔
      isTopConjugate (fun _ ↦ F) (fun _ ↦ L) (fun _ ↦ H) (fun _ ↦ G) :=
  ODE.isAutonomousTopologicalConjugacy_iff

/-- Bridge between local autonomous topological conjugacy on `Metric.closedBall 0 ε` and
`isLocalTopConjugate`. -/
theorem isLocalAutonomousTopConjugate_closedBall_iff_isLocalTopConjugate {n : ℕ} (ε : ℝ)
    (F L H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ODE.IsLocalAutonomousTopologicalConjugacy (Metric.closedBall 0 ε) F L H G ↔
      isLocalTopConjugate ε (fun _ ↦ F) (fun _ ↦ L) (fun _ ↦ H) (fun _ ↦ G) :=
  ODE.isLocalAutonomousTopologicalConjugacy_iff

/-- Global Hartman–Grobman regularity sharpness conjecture in dimension `n` (Section 2.4.2):
a continuous bounded-Lipschitz perturbation `f` with `2 * r * K < α` admits a Lipschitz-forward /
unit-ball-Hölder-inverse global conjugacy `(H₀, G₀)` while no global autonomous conjugacy `(H, G)`
is `C¹` in `H` or globally Lipschitz in `G`. -/
@[expose] def GlobalSharpnessConjectureFor (n : ℕ) : Prop :=
  ∃ (A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (K α r μ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
    0 < r ∧ 0 < μ ∧ 2 * r * K < α ∧ Continuous f ∧ f 0 = 0 ∧
    (∀ x, ‖f x‖ ≤ μ) ∧ (∀ x y, ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
    (∃ (H₀ G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (L₀ C₀ β₀ : ℝ≥0), 0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
      isTopConjugate (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H₀) (fun _ ↦ G₀) ∧
      LipschitzWith L₀ H₀ ∧
      (∀ y y_bar, ‖y - y_bar‖ ≤ 1 → ‖G₀ y - G₀ y_bar‖ ≤ (C₀ : ℝ) * ‖y - y_bar‖ ^ (β₀ : ℝ)) ∧
      (∀ y y_bar, ‖G₀ y - G₀ y_bar‖ ≤ ‖y - y_bar‖ + (C₀ : ℝ) * ‖y - y_bar‖ ^ (β₀ : ℝ))) ∧
    ∀ H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      isTopConjugate (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H) (fun _ ↦ G) →
        ¬ ContDiff ℝ 1 H ∧ ∀ L : ℝ≥0, ¬ LipschitzWith L G

/-- Global Hartman–Grobman regularity sharpness conjecture across dimensions `n ≥ 2`. -/
@[expose] def GlobalSharpnessConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → GlobalSharpnessConjectureFor n

/-- Local Hartman–Grobman regularity sharpness conjecture in dimension `n` (Section 2.4.2):
a continuous local perturbation `f` on `Metric.closedBall 0 ε` with `f 0 = 0` and `2 * r * K < α`
admits a Lipschitz-forward / Hölder-inverse local conjugacy `(H₀, G₀)` on `Metric.closedBall 0 ε`
while no local autonomous conjugacy `(H, G)` is `C¹` on `Metric.ball 0 ε` in `H` or Lipschitz
on `G ⁻¹' Metric.closedBall 0 ε` in `G`. -/
@[expose] def LocalSharpnessConjectureFor (n : ℕ) : Prop :=
  ∃ (A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (K α r ε : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
    0 < r ∧ 0 < ε ∧ 2 * r * K < α ∧ ContinuousOn f (Metric.closedBall 0 ε) ∧ f 0 = 0 ∧
    (∀ x ∈ Metric.closedBall 0 ε, ∀ y ∈ Metric.closedBall 0 ε, ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
    (∃ (H₀ G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (L₀ C₀ β₀ : ℝ≥0), 0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
      isLocalTopConjugate ε (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H₀) (fun _ ↦ G₀) ∧
      LipschitzOnWith L₀ H₀ (Metric.closedBall 0 ε) ∧
      HolderOnWith C₀ β₀ G₀ (G₀ ⁻¹' Metric.closedBall 0 ε)) ∧
    ∀ H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      isLocalTopConjugate ε (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H) (fun _ ↦ G) →
        ¬ ContDiffOn ℝ 1 H (Metric.ball 0 ε) ∧
          ∀ L : ℝ≥0, ¬ LipschitzOnWith L G (G ⁻¹' Metric.closedBall 0 ε)

/-- Local Hartman–Grobman regularity sharpness conjecture across dimensions `n ≥ 2`. -/
@[expose] def LocalSharpnessConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → LocalSharpnessConjectureFor n

/-- Every global autonomous topological conjugacy `(H, G)` between `x' = A x + f(x)` and
`y' = A y` fixes the origin when `A` has a uniform exponential dichotomy and `f(0) = 0`. -/
theorem isTopConjugate_eq_zero_at_zero {n : ℕ}
    {A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    {f H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hD : ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α)
    (hf0 : f 0 = 0)
    (hHG : isTopConjugate (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H) (fun _ ↦ G)) :
    H 0 = 0 ∧ G 0 = 0 :=
  ((isAutonomousTopConjugate_iff_isTopConjugate _ _ _ _).mpr hHG).eq_zero_at_zero hD hf0

/-- Every local autonomous topological conjugacy `(H, G)` on `Metric.closedBall 0 ε` (`0 ≤ ε`)
between `x' = A x + f(x)` and `y' = A y` fixes the origin when `A` has a uniform exponential
dichotomy and `f(0) = 0`. -/
theorem isLocalTopConjugate_eq_zero_at_zero {n : ℕ} {ε : ℝ}
    {A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {K α : ℝ}
    {f H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε)
    (hD : ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α)
    (hf0 : f 0 = 0)
    (hHG : isLocalTopConjugate ε
      (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H) (fun _ ↦ G)) :
    H 0 = 0 ∧ G 0 = 0 := by
  have hHG' := (isLocalTopConjugate_iff.mp hHG)
  have hsol0 : ∀ t ∈ (Set.univ : Set ℝ),
      (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε ∧
        HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) (A 0 + f 0) t := by
    intro t _
    refine ⟨Metric.mem_closedBall_self hε, ?_⟩
    simpa only [map_zero, hf0, add_zero] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))
  have hHsol : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ H 0) (A (H 0)) t :=
    fun t ↦ hHG'.2.2.1 Set.univ isOpen_univ (fun _ ↦ 0) hsol0 t trivial
  have hHbdd : ∃ M : ℝ, ∀ _ : ℝ, ‖H 0‖ ≤ M := ⟨‖H 0‖, fun _ ↦ le_rfl⟩
  have hH0 : H 0 = 0 :=
    ODE.eq_zero_of_hasNonuniformExpDichotomy_of_bdd continuous_const hD.toNonuniform hHsol hHbdd 0
  refine ⟨hH0, ?_⟩
  have hGH : G (H 0) = 0 := (hHG'.1 0).2.2.1 0
  rwa [hH0] at hGH

/-- Direct link from `GlobalSharpnessConjecture` (Section 2.4.2) to `isTopConjugate` and origin
fixed-point preservation in `Papers.arxiv_2201_12945`. -/
theorem globalSharpnessConjecture_implies_isTopConjugate
    (hConj : GlobalSharpnessConjecture) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (K α r μ : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
      0 < r ∧ 0 < μ ∧ 2 * r * K < α ∧ Continuous f ∧ f 0 = 0 ∧
      (∀ x, ‖f x‖ ≤ μ) ∧ (∀ x y, ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
      (∃ (H₀ G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (L₀ C₀ β₀ : ℝ≥0),
        0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
        isTopConjugate (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H₀) (fun _ ↦ G₀) ∧
        LipschitzWith L₀ H₀ ∧
        (∀ y y_bar, ‖y - y_bar‖ ≤ 1 → ‖G₀ y - G₀ y_bar‖ ≤ (C₀ : ℝ) * ‖y - y_bar‖ ^ (β₀ : ℝ)) ∧
        (∀ y y_bar, ‖G₀ y - G₀ y_bar‖ ≤ ‖y - y_bar‖ + (C₀ : ℝ) * ‖y - y_bar‖ ^ (β₀ : ℝ))) ∧
      ∀ H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        isTopConjugate (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H) (fun _ ↦ G) →
          H 0 = 0 ∧ G 0 = 0 ∧ ¬ ContDiff ℝ 1 H ∧ ∀ L : ℝ≥0, ¬ LipschitzWith L G := by
  obtain ⟨A, P, K, α, r, μ, f, hD, hr, hμ, hgap, hfC, hf0, hfbdd, hflip, hwitness, hno⟩ :=
    hConj n hn
  refine ⟨A, P, K, α, r, μ, f, hD, hr, hμ, hgap, hfC, hf0, hfbdd, hflip, hwitness,
    fun H G hHG ↦ ?_⟩
  obtain ⟨hH0, hG0⟩ := isTopConjugate_eq_zero_at_zero hD hf0 hHG
  obtain ⟨hnC1, hnLip⟩ := hno H G hHG
  exact ⟨hH0, hG0, hnC1, hnLip⟩

/-- Direct link from `LocalSharpnessConjecture` (Section 2.4.2) to `isLocalTopConjugate` and
origin fixed-point preservation in `Papers.arxiv_2201_12945`. -/
theorem localSharpnessConjecture_implies_isLocalTopConjugate
    (hConj : LocalSharpnessConjecture) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (K α r ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ODE.HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α ∧
      0 < r ∧ 0 < ε ∧ 2 * r * K < α ∧
      ContinuousOn f (Metric.closedBall 0 ε) ∧ f 0 = 0 ∧
      (∀ x ∈ Metric.closedBall 0 ε, ∀ y ∈ Metric.closedBall 0 ε, ‖f x - f y‖ ≤ r * ‖x - y‖) ∧
      (∃ (H₀ G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (L₀ C₀ β₀ : ℝ≥0),
        0 < β₀ ∧ (β₀ : ℝ) < 1 ∧
        isLocalTopConjugate ε (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H₀) (fun _ ↦ G₀) ∧
        LipschitzOnWith L₀ H₀ (Metric.closedBall 0 ε) ∧
        HolderOnWith C₀ β₀ G₀ (G₀ ⁻¹' Metric.closedBall 0 ε)) ∧
      ∀ H G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        isLocalTopConjugate ε (fun _ x ↦ A x + f x) (fun _ y ↦ A y) (fun _ ↦ H) (fun _ ↦ G) →
          H 0 = 0 ∧ G 0 = 0 ∧ ¬ ContDiffOn ℝ 1 H (Metric.ball 0 ε) ∧
            ∀ L : ℝ≥0, ¬ LipschitzOnWith L G (G ⁻¹' Metric.closedBall 0 ε) := by
  obtain ⟨A, P, K, α, r, ε, f, hD, hr, hε, hgap, hfC, hf0, hflip, hwitness, hno⟩ :=
    hConj n hn
  refine ⟨A, P, K, α, r, ε, f, hD, hr, hε, hgap, hfC, hf0, hflip, hwitness,
    fun H G hHG ↦ ?_⟩
  obtain ⟨hH0, hG0⟩ := isLocalTopConjugate_eq_zero_at_zero hε.le hD hf0 hHG
  obtain ⟨hnC1, hnLip⟩ := hno H G hHG
  exact ⟨hH0, hG0, hnC1, hnLip⟩

end OpenConjectureLink

end Papers.arxiv_2201_12945
