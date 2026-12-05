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

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Analysis.SpecialFunctions.Airy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_05673.SideConditionODE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Side Conditions for Trace-Free Third-Order ODEs

Formalization of Section 2.2 (`arXiv:2206.05673v2`) on explicit and integral-form fundamental
solution triples for special cases of the trace-free third-order linear side condition
`u''' + γ(t) u' + δ u = 0`, verified under standard Lean axioms, built on canonical
`Real.signedCbrt`, `Real.depressedCubicDiscriminant`, `Real.cardanoRoot`, `Real.airyAi`, and
`Real.airyBi`.

## Main declarations

* `expTrigTripleOfRoot`, `expTrigTriple`, `expTrigTriple_contDiff`, `expTrigTriple_solves_ode`,
  `wronskian3_expTrigTriple`, `satisfiesWronskianNonvanishing_expTrigTriple`,
  `erratum_remark21_wronskian_counterexample`: exponential–trigonometric fundamental triple for
  `γ(t) = 0` (`u''' + δ u = 0`), its constant Wronskian `3 δ √3 / 2`, and a counterexample
  witnessing the opposite sign printed in the source remark.
* `depressedCubic_distinct_roots_vieta`, `depressedCubicDisc_pos_iff`,
  `distinctRootsTriple`, `distinctRootsTriple_contDiff`, `distinctRootsTriple_solves_ode`,
  `wronskian3_distinctRootsTriple`, `satisfiesWronskianNonvanishing_distinctRootsTriple`,
  `depressedCubicDisc_eq_zero_iff`, `doubleRootTriple`, `doubleRootTriple_contDiff`,
  `doubleRootTriple_solves_ode`, `wronskian3_doubleRootTriple`,
  `satisfiesWronskianNonvanishing_doubleRootTriple`, `depressedCubicDisc_of_complex_params`,
  `depressedCubicDisc_neg_iff`, `complexRootsTriple`, `complexRootsTriple_contDiff`,
  `complexRootsTriple_solves_ode`, `wronskian3_complexRootsTriple`,
  `satisfiesWronskianNonvanishing_complexRootsTriple`: discriminant classification (`D > 0`,
  `D = 0`, `D < 0`) via `Real.depressedCubicDiscriminant` and `Real.cardanoRoot` and fundamental
  triples for constant `γ(t) = γ₀ ≠ 0`.
* `airyFirstIntegral_iff`, `wronskian3_eq_zero_of_airy_homog`, `airyIntegralTripleOfAntideriv`,
  `airyIntegralTriple`, `airyIntegralTriple_contDiff`, `airyIntegralTriple_second_order`,
  `airyIntegralTriple_solves_ode`, `wronskian3_airyIntegralTriple`,
  `satisfiesWronskianNonvanishing_airyIntegralTriple`: first-integral reduction
  `u'' + δ t u = C`, vanishing Wronskian of homogeneous solutions (`C = 0`), and Airy integral
  fundamental triple for `γ(t) = δ t`.

## Source correspondence

* `NBila_v2.tex` (`arXiv:2206.05673v2`, Section 2.2, ):
  * , : `expTrigTriple`, `expTrigTriple_solves_ode`,
    `wronskian3_expTrigTriple`, `satisfiesWronskianNonvanishing_expTrigTriple`.
  * , , –:
    `depressedCubic_distinct_roots_vieta`, `depressedCubicDisc_pos_iff`,
    `distinctRootsTriple`, `depressedCubicDisc_eq_zero_iff`, `doubleRootTriple`,
    `depressedCubicDisc_neg_iff`, `complexRootsTriple`.
  * , : `airyFirstIntegral_iff`, `wronskian3_eq_zero_of_airy_homog`,
    `airyIntegralTriple`, `airyIntegralTriple_second_order`, `airyIntegralTriple_solves_ode`,
    `wronskian3_airyIntegralTriple`.

## Formalization Notes

* In `arXiv:2206.05673v2`, Section 2.2, Remark 2.1 (, line 155), the Wronskian of
  the fundamental solution triple `(\ref{sol1})` for `u''' + δ u = 0` is printed as
  `W(x, y, z)(t) = -3 δ √3 / 2`. Direct evaluation gives `+3 δ √3 / 2` (consistent with
  `α = -δ / W = -2√3 / 9` in Example 1, line 363); witnessed at `δ = 1, t = 0` by
  `erratum_remark21_wronskian_counterexample`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_05673

/-! ### 1. Shared Exponential–Trigonometric Calculus Helpers -/

section ExpTrigHelpers

private lemma contDiff_exp_mul (a : ℝ) : ContDiff ℝ ⊤ (fun t ↦ Real.exp (a * t)) :=
  (contDiff_const.mul contDiff_id).exp

private lemma contDiff_exp_mul_cos (a b : ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ Real.exp (a * t) * Real.cos (b * t)) :=
  (contDiff_exp_mul a).mul (contDiff_const.mul contDiff_id).cos

private lemma contDiff_exp_mul_sin (a b : ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ Real.exp (a * t) * Real.sin (b * t)) :=
  (contDiff_exp_mul a).mul (contDiff_const.mul contDiff_id).sin

private lemma contDiff_id_mul_exp_mul (a : ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ t * Real.exp (a * t)) :=
  contDiff_id.mul (contDiff_exp_mul a)

private lemma deriv_exp_mul (a : ℝ) :
    deriv (fun t ↦ Real.exp (a * t)) = fun t ↦ a * Real.exp (a * t) := by
  ext t
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp.deriv

private lemma iteratedDeriv2_exp_mul (a t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (a * s)) t = a ^ 2 * Real.exp (a * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_exp_mul, deriv_const_mul_field, deriv_exp_mul]
  ring

private lemma iteratedDeriv3_exp_mul (a t : ℝ) :
    iteratedDeriv 3 (fun s ↦ Real.exp (a * s)) t = a ^ 3 * Real.exp (a * t) := by
  have h2 : iteratedDeriv 2 (fun s ↦ Real.exp (a * s)) = fun s ↦ a ^ 2 * Real.exp (a * s) :=
    funext (iteratedDeriv2_exp_mul a)
  rw [iteratedDeriv_succ, h2, deriv_const_mul_field, deriv_exp_mul]
  ring

private lemma deriv_exp_cos_add_exp_sin (a b p q : ℝ) :
    deriv (fun t ↦ p * (Real.exp (a * t) * Real.cos (b * t)) +
        q * (Real.exp (a * t) * Real.sin (b * t))) =
      fun t ↦ (a * p + b * q) * (Real.exp (a * t) * Real.cos (b * t)) +
        (a * q - b * p) * (Real.exp (a * t) * Real.sin (b * t)) := by
  ext t
  have hexp : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).exp
  have hcos : HasDerivAt (fun s ↦ Real.cos (b * s)) (-Real.sin (b * t) * b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (b * s)) (Real.cos (b * t) * b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).sin
  have h1 := (hexp.mul hcos).const_mul p
  have h2 := (hexp.mul hsin).const_mul q
  refine (h1.add h2).deriv.trans ?_
  ring

private lemma deriv_exp_cos (a b t : ℝ) :
    deriv (fun s ↦ Real.exp (a * s) * Real.cos (b * s)) t =
      a * (Real.exp (a * t) * Real.cos (b * t)) +
        (-b) * (Real.exp (a * t) * Real.sin (b * t)) := by
  have h := congrFun (deriv_exp_cos_add_exp_sin a b 1 0) t
  simpa using h

private lemma deriv_exp_sin (a b t : ℝ) :
    deriv (fun s ↦ Real.exp (a * s) * Real.sin (b * s)) t =
      b * (Real.exp (a * t) * Real.cos (b * t)) +
        a * (Real.exp (a * t) * Real.sin (b * t)) := by
  have h := congrFun (deriv_exp_cos_add_exp_sin a b 0 1) t
  simpa using h

private lemma iteratedDeriv2_exp_cos (a b t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (a * s) * Real.cos (b * s)) t =
      (a ^ 2 - b ^ 2) * (Real.exp (a * t) * Real.cos (b * t)) +
        (-2 * a * b) * (Real.exp (a * t) * Real.sin (b * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_exp_cos a b),
    deriv_exp_cos_add_exp_sin]
  ring

private lemma iteratedDeriv3_exp_cos (a b t : ℝ) :
    iteratedDeriv 3 (fun s ↦ Real.exp (a * s) * Real.cos (b * s)) t =
      (a ^ 3 - 3 * a * b ^ 2) * (Real.exp (a * t) * Real.cos (b * t)) +
        (b ^ 3 - 3 * a ^ 2 * b) * (Real.exp (a * t) * Real.sin (b * t)) := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv2_exp_cos a b), deriv_exp_cos_add_exp_sin]
  ring

private lemma iteratedDeriv2_exp_sin (a b t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (a * s) * Real.sin (b * s)) t =
      (2 * a * b) * (Real.exp (a * t) * Real.cos (b * t)) +
        (a ^ 2 - b ^ 2) * (Real.exp (a * t) * Real.sin (b * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_exp_sin a b),
    deriv_exp_cos_add_exp_sin]
  ring

private lemma iteratedDeriv3_exp_sin (a b t : ℝ) :
    iteratedDeriv 3 (fun s ↦ Real.exp (a * s) * Real.sin (b * s)) t =
      (3 * a ^ 2 * b - b ^ 3) * (Real.exp (a * t) * Real.cos (b * t)) +
        (a ^ 3 - 3 * a * b ^ 2) * (Real.exp (a * t) * Real.sin (b * t)) := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv2_exp_sin a b), deriv_exp_cos_add_exp_sin]
  ring

private lemma solvesThirdOrderLinearODE_zero_of_traceFree {γ : ℝ → ℝ} {δ : ℝ}
    {u : ℝ → ℝ} {I : Set ℝ} (hsol : SolvesTraceFreeThirdOrderODE γ δ u I) :
    SolvesThirdOrderLinearODE (fun _ ↦ 0) γ δ u I := fun t ht ↦ by
  simpa using hsol t ht

private lemma satisfiesWronskianNonvanishing_of_traceFreeODE {γ : ℝ → ℝ} {δ : ℝ}
    {x y z : ℝ → ℝ} {I : Set ℝ} (hδ : δ ≠ 0)
    (hsolx : SolvesTraceFreeThirdOrderODE γ δ x Set.univ)
    (hsoly : SolvesTraceFreeThirdOrderODE γ δ y Set.univ)
    (hsolz : SolvesTraceFreeThirdOrderODE γ δ z Set.univ)
    (hW : ∀ t ∈ I, wronskian3 x y z t ≠ 0) :
    SatisfiesWronskianNonvanishing x y z I := by
  intro t ht
  refine ⟨hW t ht, ?_⟩
  rw [wronskian3Deriv_eq_neg_mul_wronskian3
    (solvesThirdOrderLinearODE_zero_of_traceFree hsolx)
    (solvesThirdOrderLinearODE_zero_of_traceFree hsoly)
    (solvesThirdOrderLinearODE_zero_of_traceFree hsolz) t (mem_univ t)]
  exact mul_ne_zero (neg_ne_zero.mpr hδ) (hW t ht)

private lemma wronskian3_eq_zero_of_univ {γ : ℝ → ℝ} {δ : ℝ} {x y z : ℝ → ℝ}
    (hx : ContDiff ℝ ⊤ x) (hy : ContDiff ℝ ⊤ y) (hz : ContDiff ℝ ⊤ z)
    (hsolx : SolvesTraceFreeThirdOrderODE γ δ x Set.univ)
    (hsoly : SolvesTraceFreeThirdOrderODE γ δ y Set.univ)
    (hsolz : SolvesTraceFreeThirdOrderODE γ δ z Set.univ) (t : ℝ) :
    wronskian3 x y z t = wronskian3 x y z 0 :=
  wronskian3_const_of_traceFreeODE isOpen_univ isPreconnected_univ
    (hx.contDiffOn.of_le le_top) (hy.contDiffOn.of_le le_top)
    (hz.contDiffOn.of_le le_top) hsolx hsoly hsolz t (mem_univ t) 0 (mem_univ 0)

end ExpTrigHelpers

/-! ### 2. Remark 2.1: Case `γ(t) = 0` (`u''' + δ u = 0`) -/

section Remark21

/-- Exponential–trigonometric fundamental solution triple for `u''' + l^3 u = 0`. -/
noncomputable def expTrigTripleOfRoot (l : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ Real.exp (-l * t),
   fun t ↦ Real.exp ((1 / 2) * l * t) * Real.cos ((Real.sqrt 3 / 2) * l * t),
   fun t ↦ Real.exp ((1 / 2) * l * t) * Real.sin ((Real.sqrt 3 / 2) * l * t))

theorem expTrigTripleOfRoot_def (l : ℝ) :
    expTrigTripleOfRoot l =
      (fun t ↦ Real.exp (-l * t),
       fun t ↦ Real.exp ((1 / 2) * l * t) * Real.cos ((Real.sqrt 3 / 2) * l * t),
       fun t ↦ Real.exp ((1 / 2) * l * t) * Real.sin ((Real.sqrt 3 / 2) * l * t)) :=
  rfl

/-- Fundamental solution triple for `u''' + δ u = 0` using `l = Real.signedCbrt δ`:
`x(t) = exp(-l t)`, `y(t) = exp(l t / 2) cos(√3 l t / 2)`, `z(t) = exp(l t / 2) sin(√3 l t / 2)`. -/
noncomputable def expTrigTriple (δ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  let l := Real.signedCbrt δ
  (fun t ↦ Real.exp (-l * t),
   fun t ↦ Real.exp ((1 / 2) * l * t) * Real.cos ((Real.sqrt 3 / 2) * l * t),
   fun t ↦ Real.exp ((1 / 2) * l * t) * Real.sin ((Real.sqrt 3 / 2) * l * t))

theorem expTrigTriple_def (δ : ℝ) :
    expTrigTriple δ =
      let l := Real.signedCbrt δ
      (fun t ↦ Real.exp (-l * t),
       fun t ↦ Real.exp ((1 / 2) * l * t) * Real.cos ((Real.sqrt 3 / 2) * l * t),
       fun t ↦ Real.exp ((1 / 2) * l * t) * Real.sin ((Real.sqrt 3 / 2) * l * t)) :=
  rfl

theorem expTrigTriple_eq_ofRoot (δ : ℝ) :
    expTrigTriple δ = expTrigTripleOfRoot (Real.signedCbrt δ) :=
  rfl

/-- Smoothness (`C^∞`) of the three components of `expTrigTripleOfRoot l`. -/
theorem expTrigTripleOfRoot_contDiff (l : ℝ) :
    let (x, y, z) := expTrigTripleOfRoot l
    ContDiff ℝ ⊤ x ∧ ContDiff ℝ ⊤ y ∧ ContDiff ℝ ⊤ z :=
  ⟨contDiff_exp_mul (-l),
   contDiff_exp_mul_cos ((1 / 2) * l) ((Real.sqrt 3 / 2) * l),
   contDiff_exp_mul_sin ((1 / 2) * l) ((Real.sqrt 3 / 2) * l)⟩

/-- Smoothness (`C^∞`) of the three components of `expTrigTriple δ`. -/
theorem expTrigTriple_contDiff (δ : ℝ) :
    let (x, y, z) := expTrigTriple δ
    ContDiff ℝ ⊤ x ∧ ContDiff ℝ ⊤ y ∧ ContDiff ℝ ⊤ z :=
  expTrigTripleOfRoot_contDiff (Real.signedCbrt δ)

private lemma sqrt3_div_two_mul_sq (l : ℝ) :
    (Real.sqrt 3 / 2 * l) ^ 2 = 3 / 4 * l ^ 2 := by
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- For any `l : ℝ` with `l ^ 3 = δ`, `expTrigTripleOfRoot l` solves `u''' + δ u = 0` on `ℝ`. -/
theorem expTrigTripleOfRoot_solves_ode {l δ : ℝ} (hl : l ^ 3 = δ) :
    let (x, y, z) := expTrigTripleOfRoot l
    SolvesTraceFreeThirdOrderODE (fun _ ↦ 0) δ x Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun _ ↦ 0) δ y Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun _ ↦ 0) δ z Set.univ := by
  have hpow2 := sqrt3_div_two_mul_sq l
  have hpow3 : (Real.sqrt 3 / 2 * l) ^ 3 = 3 * Real.sqrt 3 / 8 * l ^ 3 := by
    calc (Real.sqrt 3 / 2 * l) ^ 3
      _ = (Real.sqrt 3 / 2 * l) ^ 2 * (Real.sqrt 3 / 2 * l) := by ring
      _ = 3 * Real.sqrt 3 / 8 * l ^ 3 := by rw [hpow2]; ring
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [iteratedDeriv3_exp_mul, deriv_exp_mul]
    linear_combination -Real.exp (-l * t) * hl
  · rw [iteratedDeriv3_exp_cos, deriv_exp_cos, hpow3, hpow2, ← hl]
    ring
  · rw [iteratedDeriv3_exp_sin, deriv_exp_sin, hpow3, hpow2, ← hl]
    ring

/-- The triple `expTrigTriple δ` solves `u''' + δ u = 0` on `ℝ`. -/
theorem expTrigTriple_solves_ode (δ : ℝ) :
    let (x, y, z) := expTrigTriple δ
    SolvesTraceFreeThirdOrderODE (fun _ ↦ 0) δ x Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun _ ↦ 0) δ y Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun _ ↦ 0) δ z Set.univ :=
  expTrigTripleOfRoot_solves_ode (Real.signedCbrt_pow_three δ)

/-- Constant Wronskian `W(x, y, z)(t) = 3 * l^3 * √3 / 2` for `expTrigTripleOfRoot l`. -/
theorem wronskian3_expTrigTripleOfRoot (l t : ℝ) :
    let (x, y, z) := expTrigTripleOfRoot l
    wronskian3 x y z t = 3 * l ^ 3 * Real.sqrt 3 / 2 := by
  have hcd := expTrigTripleOfRoot_contDiff l
  have hsol := expTrigTripleOfRoot_solves_ode (l := l) (δ := l ^ 3) rfl
  have hconst := wronskian3_eq_zero_of_univ hcd.1 hcd.2.1 hcd.2.2 hsol.1 hsol.2.1 hsol.2.2 t
  dsimp only [expTrigTripleOfRoot]
  rw [hconst, wronskian3_eq, deriv_exp_mul, deriv_exp_cos, deriv_exp_sin,
    iteratedDeriv2_exp_mul, iteratedDeriv2_exp_cos, iteratedDeriv2_exp_sin]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]
  rw [sqrt3_div_two_mul_sq l]
  ring

/-- Constant Wronskian `W(x, y, z)(t) = 3 * δ * √3 / 2` for `expTrigTriple δ`. -/
theorem wronskian3_expTrigTriple (δ t : ℝ) :
    let (x, y, z) := expTrigTriple δ
    wronskian3 x y z t = 3 * δ * Real.sqrt 3 / 2 := by
  rw [expTrigTriple_eq_ofRoot]
  exact (wronskian3_expTrigTripleOfRoot (Real.signedCbrt δ) t).trans
    (by rw [Real.signedCbrt_pow_three])

/-- Nonvanishing of `W(x, y, z)` and `W(x', y', z')` for `expTrigTriple δ` whenever `δ ≠ 0`. -/
theorem satisfiesWronskianNonvanishing_expTrigTriple {δ : ℝ} (hδ : δ ≠ 0) (I : Set ℝ) :
    let (x, y, z) := expTrigTriple δ
    SatisfiesWronskianNonvanishing x y z I := by
  have hsol := expTrigTriple_solves_ode δ
  refine satisfiesWronskianNonvanishing_of_traceFreeODE hδ hsol.1 hsol.2.1 hsol.2.2 fun t _ ↦ ?_
  rw [wronskian3_expTrigTriple]
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  positivity

/-- Sign counterexample for the Wronskian of `expTrigTriple 1` at `t = 0`: the Wronskian equals
`3 * √3 / 2 > 0` rather than `-3 * √3 / 2`. -/
theorem erratum_remark21_wronskian_counterexample :
    let (x, y, z) := expTrigTriple 1
    wronskian3 x y z 0 ≠ -3 * 1 * Real.sqrt 3 / 2 ∧ 0 < wronskian3 x y z 0 := by
  have hW := wronskian3_expTrigTriple 1 0
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> linarith

end Remark21

/-! ### 3. Remark 2.2: Constant Coefficient Case `γ(t) = γ₀ ≠ 0` -/

section Remark22

/-- Vieta and discriminant relations for three pairwise distinct real roots `v₁, v₂, v₃` of the
depressed cubic `v^3 + γ v + δ = 0`. -/
theorem depressedCubic_distinct_roots_vieta {γ δ v₁ v₂ v₃ : ℝ}
    (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) (h31 : v₃ ≠ v₁)
    (hv1 : v₁ ^ 3 + γ * v₁ + δ = 0)
    (hv2 : v₂ ^ 3 + γ * v₂ + δ = 0)
    (hv3 : v₃ ^ 3 + γ * v₃ + δ = 0) :
    v₁ + v₂ + v₃ = 0 ∧
    γ = -(v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) ∧
    δ = v₁ * v₂ * (v₁ + v₂) ∧
    0 < Real.depressedCubicDiscriminant γ δ ∧
    (δ ≠ 0 → v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₃ ≠ 0 ∧ v₂ ≠ -2 * v₁ ∧ v₂ ≠ -v₁ / 2) := by
  have hdiff12 : (v₁ - v₂) * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 + γ) = 0 := by
    linear_combination hv1 - hv2
  have hγ : γ = -(v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) := by
    have h := (mul_eq_zero.mp hdiff12).resolve_left (sub_ne_zero.mpr h12)
    linarith
  have hδ : δ = v₁ * v₂ * (v₁ + v₂) := by
    linear_combination hv1 - v₁ * hγ
  have hfac3 : (v₃ - v₁) * (v₃ - v₂) * (v₃ + v₁ + v₂) = 0 := by
    linear_combination hv3 - v₃ * hγ - hδ
  have hsum : v₁ + v₂ + v₃ = 0 := by
    have h1 := (mul_eq_zero.mp hfac3).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr h31) (sub_ne_zero.mpr h23.symm))
    linarith
  have h21_ne : 2 * v₁ + v₂ ≠ 0 := by
    intro h
    apply h31
    linarith
  have h12_ne : v₁ + 2 * v₂ ≠ 0 := by
    intro h
    apply h23
    linarith
  have hdisc_eq :
      Real.depressedCubicDiscriminant γ δ = ((v₁ - v₂) * (2 * v₁ + v₂) * (v₁ + 2 * v₂)) ^ 2 := by
    rw [Real.depressedCubicDiscriminant_def, hγ, hδ]
    ring
  have hdisc_pos : 0 < Real.depressedCubicDiscriminant γ δ := by
    rw [hdisc_eq]
    exact sq_pos_of_ne_zero
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) h21_ne) h12_ne)
  refine ⟨hsum, hγ, hδ, hdisc_pos, fun hδ_ne ↦ ?_⟩
  rw [hδ] at hδ_ne
  have hv₁_ne : v₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hδ_ne)
  have hv₂_ne : v₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hδ_ne)
  have hv₃_ne : v₃ ≠ 0 := by
    intro h
    apply right_ne_zero_of_mul hδ_ne
    linarith
  refine ⟨hv₁_ne, hv₂_ne, hv₃_ne, ?_, ?_⟩
  · intro h
    apply h21_ne
    linarith
  · intro h
    apply h12_ne
    linarith

/-- Positive-discriminant characterization in Case (a) (`D > 0`): for `γ, δ : ℝ`,
`Real.depressedCubicDiscriminant γ δ > 0` if and only if `v^3 + γ v + δ = 0` has three pairwise
distinct real roots `v₁, v₂, v₃` (automatically summing to zero). -/
theorem depressedCubicDisc_pos_iff {γ δ : ℝ} :
    0 < Real.depressedCubicDiscriminant γ δ ↔
      ∃ v₁ v₂ v₃ : ℝ, v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₃ ≠ v₁ ∧ v₁ + v₂ + v₃ = 0 ∧
        v₁ ^ 3 + γ * v₁ + δ = 0 ∧ v₂ ^ 3 + γ * v₂ + δ = 0 ∧ v₃ ^ 3 + γ * v₃ + δ = 0 := by
  constructor
  · intro hD
    rw [Real.depressedCubicDiscriminant_def] at hD
    have hγ_neg : γ < 0 := by
      by_contra h
      push Not at h
      have h1 : 0 ≤ γ ^ 3 := pow_nonneg h 3
      nlinarith [sq_nonneg δ]
    have hp_pos : 0 < -γ / 3 := by linarith
    let r : ℝ := Real.sqrt (-γ / 3)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hp_pos
    have hr2 : r ^ 2 = -γ / 3 := Real.sq_sqrt hp_pos.le
    have hγ_eq : γ = -3 * r ^ 2 := by linarith
    have hr6 : 4 * r ^ 6 = -4 * γ ^ 3 / 27 := by rw [hγ_eq]; ring
    have hδ_sq : δ ^ 2 < (2 * r ^ 3) ^ 2 := by
      have h4 : (2 * r ^ 3) ^ 2 = 4 * r ^ 6 := by ring
      linarith
    have h2r3_pos : 0 < 2 * r ^ 3 := by positivity
    have hq_lt : |(-δ / (2 * r ^ 3))| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos h2r3_pos, div_lt_one h2r3_pos]
      have hsq : |δ| ^ 2 < (2 * r ^ 3) ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg δ]
    let q : ℝ := -δ / (2 * r ^ 3)
    have hq_le : -1 ≤ q ∧ q ≤ 1 := by
      have h1 := abs_lt.mp hq_lt
      exact ⟨h1.1.le, h1.2.le⟩
    let θ : ℝ := Real.arccos q
    have hθ_pos : 0 < θ := by
      have h1 := (abs_lt.mp hq_lt).2
      exact Real.arccos_pos.mpr h1
    have hθ_lt : θ < Real.pi := by
      have h1 := (abs_lt.mp hq_lt).1
      exact Real.arccos_lt_pi.mpr h1
    have hcosθ : Real.cos θ = q := Real.cos_arccos hq_le.1 hq_le.2
    let φ₁ : ℝ := θ / 3
    let φ₂ : ℝ := θ / 3 + 2 * Real.pi / 3
    let φ₃ : ℝ := θ / 3 + 4 * Real.pi / 3
    let v₁ : ℝ := 2 * r * Real.cos φ₁
    let v₂ : ℝ := 2 * r * Real.cos φ₂
    let v₃ : ℝ := 2 * r * Real.cos φ₃
    have hroot : ∀ φ : ℝ, Real.cos (3 * φ) = q →
        (2 * r * Real.cos φ) ^ 3 + γ * (2 * r * Real.cos φ) + δ = 0 := by
      intro φ hφ
      have h3 : Real.cos (3 * φ) = 4 * Real.cos φ ^ 3 - 3 * Real.cos φ := Real.cos_three_mul φ
      have hq_mul : 2 * r ^ 3 * q = -δ := by
        dsimp [q]
        field_simp [h2r3_pos.ne']
      rw [hγ_eq]
      calc (2 * r * Real.cos φ) ^ 3 + -3 * r ^ 2 * (2 * r * Real.cos φ) + δ
        _ = 2 * r ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) + δ := by ring
        _ = 2 * r ^ 3 * Real.cos (3 * φ) + δ := by rw [← h3]
        _ = 2 * r ^ 3 * q + δ := by rw [hφ]
        _ = 0 := by linarith
    have hv1 : v₁ ^ 3 + γ * v₁ + δ = 0 := hroot φ₁ (by
      rw [show 3 * φ₁ = θ by dsimp [φ₁]; ring, hcosθ])
    have hv2 : v₂ ^ 3 + γ * v₂ + δ = 0 := hroot φ₂ (by
      rw [show 3 * φ₂ = θ + 2 * Real.pi by dsimp [φ₂]; ring, Real.cos_add_two_pi, hcosθ])
    have hv3 : v₃ ^ 3 + γ * v₃ + δ = 0 := hroot φ₃ (by
      rw [show 3 * φ₃ = θ + 2 * Real.pi + 2 * Real.pi by dsimp [φ₃]; ring,
        Real.cos_add_two_pi, Real.cos_add_two_pi, hcosθ])
    have hπ : 0 < Real.pi := Real.pi_pos
    have hφ1_mem : φ₁ ∈ Set.Icc 0 Real.pi := ⟨by dsimp [φ₁]; linarith, by dsimp [φ₁]; linarith⟩
    have hφ2_mem : φ₂ ∈ Set.Icc 0 Real.pi := ⟨by dsimp [φ₂]; linarith, by dsimp [φ₂]; linarith⟩
    have hφ3_neg_mem : 2 * Real.pi - φ₃ ∈ Set.Icc 0 Real.pi :=
      ⟨by dsimp [φ₃]; linarith, by dsimp [φ₃]; linarith⟩
    have hc3_eq : Real.cos φ₃ = Real.cos (2 * Real.pi - φ₃) := by
      rw [Real.cos_two_pi_sub]
    have h12_cos : Real.cos φ₂ < Real.cos φ₁ :=
      Real.strictAntiOn_cos hφ1_mem hφ2_mem (by dsimp [φ₁, φ₂]; linarith)
    have h23_cos : Real.cos φ₂ < Real.cos φ₃ := by
      rw [hc3_eq]
      exact Real.strictAntiOn_cos hφ3_neg_mem hφ2_mem (by dsimp [φ₂, φ₃]; linarith)
    have h31_cos : Real.cos φ₃ < Real.cos φ₁ := by
      rw [hc3_eq]
      exact Real.strictAntiOn_cos hφ1_mem hφ3_neg_mem (by dsimp [φ₁, φ₃]; linarith)
    have h12 : v₁ ≠ v₂ := ne_of_gt (mul_lt_mul_of_pos_left h12_cos (by positivity))
    have h23 : v₂ ≠ v₃ := ne_of_lt (mul_lt_mul_of_pos_left h23_cos (by positivity))
    have h31 : v₃ ≠ v₁ := ne_of_lt (mul_lt_mul_of_pos_left h31_cos (by positivity))
    have hsum := (depressedCubic_distinct_roots_vieta h12 h23 h31 hv1 hv2 hv3).1
    exact ⟨v₁, v₂, v₃, h12, h23, h31, hsum, hv1, hv2, hv3⟩
  · rintro ⟨v₁, v₂, v₃, h12, h23, h31, _, hv1, hv2, hv3⟩
    exact (depressedCubic_distinct_roots_vieta h12 h23 h31 hv1 hv2 hv3).2.2.2.1

/-- Fundamental solution triple in Case (a) (`D > 0`):
`x(t) = exp(v₁ t)`, `y(t) = exp(v₂ t)`, `z(t) = exp(-(v₁ + v₂) t)`. -/
noncomputable def distinctRootsTriple (v₁ v₂ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ Real.exp (v₁ * t),
   fun t ↦ Real.exp (v₂ * t),
   fun t ↦ Real.exp (-(v₁ + v₂) * t))

theorem distinctRootsTriple_def (v₁ v₂ : ℝ) :
    distinctRootsTriple v₁ v₂ =
      (fun t ↦ Real.exp (v₁ * t),
       fun t ↦ Real.exp (v₂ * t),
       fun t ↦ Real.exp (-(v₁ + v₂) * t)) :=
  rfl

/-- Smoothness (`C^∞`) of the three components of `distinctRootsTriple v₁ v₂`. -/
theorem distinctRootsTriple_contDiff (v₁ v₂ : ℝ) :
    let (x, y, z) := distinctRootsTriple v₁ v₂
    ContDiff ℝ ⊤ x ∧ ContDiff ℝ ⊤ y ∧ ContDiff ℝ ⊤ z :=
  ⟨contDiff_exp_mul v₁, contDiff_exp_mul v₂, contDiff_exp_mul (-(v₁ + v₂))⟩

/-- In Case (a), `distinctRootsTriple v₁ v₂` solves `u''' + γ u' + δ u = 0` on `ℝ` with
`γ = -(v₁^2 + v₁ v₂ + v₂^2)` and `δ = v₁ v₂ (v₁ + v₂)`. -/
theorem distinctRootsTriple_solves_ode (v₁ v₂ : ℝ) :
    let (x, y, z) := distinctRootsTriple v₁ v₂
    SolvesTraceFreeThirdOrderODE
      (fun _ ↦ -(v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2)) (v₁ * v₂ * (v₁ + v₂)) x Set.univ ∧
    SolvesTraceFreeThirdOrderODE
      (fun _ ↦ -(v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2)) (v₁ * v₂ * (v₁ + v₂)) y Set.univ ∧
    SolvesTraceFreeThirdOrderODE
      (fun _ ↦ -(v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2)) (v₁ * v₂ * (v₁ + v₂)) z Set.univ := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩ <;>
  · rw [iteratedDeriv3_exp_mul, deriv_exp_mul]
    ring

/-- Constant Wronskian `W(x, y, z)(t) = (v₂ - v₁)(2 v₁ + v₂)(v₁ + 2 v₂)` in Case (a). -/
theorem wronskian3_distinctRootsTriple (v₁ v₂ t : ℝ) :
    let (x, y, z) := distinctRootsTriple v₁ v₂
    wronskian3 x y z t = (v₂ - v₁) * (2 * v₁ + v₂) * (v₁ + 2 * v₂) := by
  have hcd := distinctRootsTriple_contDiff v₁ v₂
  have hsol := distinctRootsTriple_solves_ode v₁ v₂
  have hconst := wronskian3_eq_zero_of_univ hcd.1 hcd.2.1 hcd.2.2 hsol.1 hsol.2.1 hsol.2.2 t
  dsimp only [distinctRootsTriple]
  rw [hconst, wronskian3_eq, deriv_exp_mul, deriv_exp_mul, deriv_exp_mul,
    iteratedDeriv2_exp_mul, iteratedDeriv2_exp_mul, iteratedDeriv2_exp_mul]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Nonvanishing of `W(x, y, z)` and `W(x', y', z')` for `distinctRootsTriple v₁ v₂`. -/
theorem satisfiesWronskianNonvanishing_distinctRootsTriple {v₁ v₂ : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₁₂_sum : v₁ + v₂ ≠ 0)
    (hv₁₂ : v₁ ≠ v₂) (h21 : v₂ ≠ -2 * v₁) (h12 : v₂ ≠ -v₁ / 2) (I : Set ℝ) :
    let (x, y, z) := distinctRootsTriple v₁ v₂
    SatisfiesWronskianNonvanishing x y z I := by
  have hδ : v₁ * v₂ * (v₁ + v₂) ≠ 0 := mul_ne_zero (mul_ne_zero hv₁ hv₂) hv₁₂_sum
  have hsol := distinctRootsTriple_solves_ode v₁ v₂
  refine satisfiesWronskianNonvanishing_of_traceFreeODE hδ hsol.1 hsol.2.1 hsol.2.2 fun t _ ↦ ?_
  rw [wronskian3_distinctRootsTriple]
  have h1 : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hv₁₂.symm
  have h2 : 2 * v₁ + v₂ ≠ 0 := fun h ↦ h21 (by linarith)
  have h3 : v₁ + 2 * v₂ ≠ 0 := fun h ↦ h12 (by linarith)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Discriminant-zero characterization in Case (b) (`D = 0`): for `γ ≠ 0` and `δ ≠ 0`,
`Real.depressedCubicDiscriminant γ δ = 0 ↔ ∃ v₁ ≠ 0, γ = -3 v₁^2 ∧ δ = 2 v₁^3`. -/
theorem depressedCubicDisc_eq_zero_iff {γ δ : ℝ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    Real.depressedCubicDiscriminant γ δ = 0 ↔
      ∃ v₁ : ℝ, v₁ ≠ 0 ∧ γ = -3 * v₁ ^ 2 ∧ δ = 2 * v₁ ^ 3 := by
  constructor
  · intro hD
    rw [Real.depressedCubicDiscriminant_def] at hD
    refine ⟨-(3 * δ) / (2 * γ), ?_, ?_, ?_⟩
    · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hδ))
        (mul_ne_zero (by norm_num) hγ)
    · calc γ
        _ = (4 * γ ^ 3) / (4 * γ ^ 2) := by field_simp [hγ]
        _ = -(27 * δ ^ 2) / (4 * γ ^ 2) := by rw [show 4 * γ ^ 3 = -(27 * δ ^ 2) by linarith]
        _ = -3 * (-(3 * δ) / (2 * γ)) ^ 2 := by ring
    · calc δ
        _ = (4 * γ ^ 3) * δ / (4 * γ ^ 3) := by field_simp [hγ]
        _ = -(27 * δ ^ 2) * δ / (4 * γ ^ 3) := by rw [show 4 * γ ^ 3 = -(27 * δ ^ 2) by linarith]
        _ = 2 * (-(3 * δ) / (2 * γ)) ^ 3 := by ring
  · rintro ⟨v₁, _, rfl, rfl⟩
    rw [Real.depressedCubicDiscriminant_def]
    ring

/-- Fundamental solution triple in Case (b) (`D = 0`):
`x(t) = exp(v₁ t)`, `y(t) = t exp(v₁ t)`, `z(t) = exp(-2 v₁ t)`. -/
noncomputable def doubleRootTriple (v₁ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ Real.exp (v₁ * t),
   fun t ↦ t * Real.exp (v₁ * t),
   fun t ↦ Real.exp (-2 * v₁ * t))

theorem doubleRootTriple_def (v₁ : ℝ) :
    doubleRootTriple v₁ =
      (fun t ↦ Real.exp (v₁ * t),
       fun t ↦ t * Real.exp (v₁ * t),
       fun t ↦ Real.exp (-2 * v₁ * t)) :=
  rfl

private lemma hasDerivAt_id_mul_exp_mul (v₁ t : ℝ) :
    HasDerivAt (fun s ↦ s * Real.exp (v₁ * s))
      (Real.exp (v₁ * t) + v₁ * (t * Real.exp (v₁ * t))) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (v₁ * s)) (Real.exp (v₁ * t) * v₁) t := by
    simpa using ((hasDerivAt_id t).const_mul v₁).exp
  refine ((hasDerivAt_id t).mul hexp).congr_deriv ?_
  dsimp only [id_eq]
  ring

private lemma deriv_id_mul_exp_mul (v₁ : ℝ) :
    deriv (fun t ↦ t * Real.exp (v₁ * t)) =
      fun t ↦ Real.exp (v₁ * t) + v₁ * (t * Real.exp (v₁ * t)) :=
  funext fun t ↦ (hasDerivAt_id_mul_exp_mul v₁ t).deriv

private lemma iteratedDeriv2_id_mul_exp_mul (v₁ t : ℝ) :
    iteratedDeriv 2 (fun s ↦ s * Real.exp (v₁ * s)) t =
      2 * v₁ * Real.exp (v₁ * t) + v₁ ^ 2 * (t * Real.exp (v₁ * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id_mul_exp_mul]
  have h1 : HasDerivAt (fun s ↦ Real.exp (v₁ * s)) (Real.exp (v₁ * t) * v₁) t := by
    simpa using ((hasDerivAt_id t).const_mul v₁).exp
  have h2 := (hasDerivAt_id_mul_exp_mul v₁ t).const_mul v₁
  refine (h1.add h2).deriv.trans ?_
  ring

private lemma iteratedDeriv3_id_mul_exp_mul (v₁ t : ℝ) :
    iteratedDeriv 3 (fun s ↦ s * Real.exp (v₁ * s)) t =
      3 * v₁ ^ 2 * Real.exp (v₁ * t) + v₁ ^ 3 * (t * Real.exp (v₁ * t)) := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv2_id_mul_exp_mul v₁)]
  have h1 : HasDerivAt (fun s ↦ 2 * v₁ * Real.exp (v₁ * s))
      (2 * v₁ * (Real.exp (v₁ * t) * v₁)) t := by
    simpa using (((hasDerivAt_id t).const_mul v₁).exp).const_mul (2 * v₁)
  have h2 := (hasDerivAt_id_mul_exp_mul v₁ t).const_mul (v₁ ^ 2)
  refine (h1.add h2).deriv.trans ?_
  ring

/-- Smoothness (`C^∞`) of the three components of `doubleRootTriple v₁`. -/
theorem doubleRootTriple_contDiff (v₁ : ℝ) :
    let (x, y, z) := doubleRootTriple v₁
    ContDiff ℝ ⊤ x ∧ ContDiff ℝ ⊤ y ∧ ContDiff ℝ ⊤ z :=
  ⟨contDiff_exp_mul v₁, contDiff_id_mul_exp_mul v₁, contDiff_exp_mul (-2 * v₁)⟩

/-- In Case (b), `doubleRootTriple v₁` solves `u''' - 3 v₁^2 u' + 2 v₁^3 u = 0` on `ℝ`. -/
theorem doubleRootTriple_solves_ode (v₁ : ℝ) :
    let (x, y, z) := doubleRootTriple v₁
    SolvesTraceFreeThirdOrderODE (fun _ ↦ -3 * v₁ ^ 2) (2 * v₁ ^ 3) x Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun _ ↦ -3 * v₁ ^ 2) (2 * v₁ ^ 3) y Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun _ ↦ -3 * v₁ ^ 2) (2 * v₁ ^ 3) z Set.univ := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [iteratedDeriv3_exp_mul, deriv_exp_mul]
    ring
  · rw [iteratedDeriv3_id_mul_exp_mul, deriv_id_mul_exp_mul]
    ring
  · rw [iteratedDeriv3_exp_mul, deriv_exp_mul]
    ring

/-- Constant Wronskian `W(x, y, z)(t) = 9 v₁^2` in Case (b). -/
theorem wronskian3_doubleRootTriple (v₁ t : ℝ) :
    let (x, y, z) := doubleRootTriple v₁
    wronskian3 x y z t = 9 * v₁ ^ 2 := by
  have hcd := doubleRootTriple_contDiff v₁
  have hsol := doubleRootTriple_solves_ode v₁
  have hconst := wronskian3_eq_zero_of_univ hcd.1 hcd.2.1 hcd.2.2 hsol.1 hsol.2.1 hsol.2.2 t
  dsimp only [doubleRootTriple]
  rw [hconst, wronskian3_eq, deriv_exp_mul, deriv_id_mul_exp_mul, deriv_exp_mul,
    iteratedDeriv2_exp_mul, iteratedDeriv2_id_mul_exp_mul, iteratedDeriv2_exp_mul]
  simp only [mul_zero, zero_mul, Real.exp_zero]
  ring

/-- Nonvanishing of `W(x, y, z)` and `W(x', y', z')` for `doubleRootTriple v₁` when `v₁ ≠ 0`. -/
theorem satisfiesWronskianNonvanishing_doubleRootTriple {v₁ : ℝ} (hv₁ : v₁ ≠ 0) (I : Set ℝ) :
    let (x, y, z) := doubleRootTriple v₁
    SatisfiesWronskianNonvanishing x y z I := by
  have hδ : 2 * v₁ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hv₁)
  have hsol := doubleRootTriple_solves_ode v₁
  refine satisfiesWronskianNonvanishing_of_traceFreeODE hδ hsol.1 hsol.2.1 hsol.2.2 fun t _ ↦ ?_
  rw [wronskian3_doubleRootTriple]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hv₁)

/-- Discriminant identity in Case (c):
`Real.depressedCubicDiscriminant (n^2 - 3 m^2) (2 m (m^2 + n^2)) = -4 n^2 (n^2 + 9 m^2)^2`. -/
theorem depressedCubicDisc_of_complex_params (m n : ℝ) :
    Real.depressedCubicDiscriminant (n ^ 2 - 3 * m ^ 2) (2 * m * (m ^ 2 + n ^ 2)) =
      -4 * n ^ 2 * (n ^ 2 + 9 * m ^ 2) ^ 2 := by
  rw [Real.depressedCubicDiscriminant_def]
  ring

/-- Negative-discriminant characterization in Case (c) (`D < 0`): for `δ ≠ 0`,
`Real.depressedCubicDiscriminant γ δ < 0 ↔
∃ m ≠ 0, n ≠ 0, γ = n^2 - 3 m^2 ∧ δ = 2 m (m^2 + n^2)`. -/
theorem depressedCubicDisc_neg_iff {γ δ : ℝ} (hδ : δ ≠ 0) :
    Real.depressedCubicDiscriminant γ δ < 0 ↔
      ∃ m n : ℝ, m ≠ 0 ∧ n ≠ 0 ∧ γ = n ^ 2 - 3 * m ^ 2 ∧ δ = 2 * m * (m ^ 2 + n ^ 2) := by
  constructor
  · intro hD
    have hroot : Real.depressedCubic γ δ (Real.cardanoRoot γ δ) = 0 :=
      Real.depressedCubic_cardanoRoot hD.le
    rw [Real.depressedCubic_def] at hroot
    rw [Real.depressedCubicDiscriminant_def] at hD
    have h427 : 0 < 4 * γ ^ 3 + 27 * δ ^ 2 := by linarith
    let m : ℝ := -Real.cardanoRoot γ δ / 2
    have hδ_eq : δ = 2 * m * (4 * m ^ 2 + γ) := by
      dsimp [m]
      linear_combination hroot
    have hm_ne : m ≠ 0 := by
      intro hm
      apply hδ
      rw [hδ_eq, hm]
      ring
    have hfac : 4 * (γ + 3 * m ^ 2) * (γ + 12 * m ^ 2) ^ 2 = 4 * γ ^ 3 + 27 * δ ^ 2 := by
      rw [hδ_eq]
      ring
    have hn2_pos : 0 < γ + 3 * m ^ 2 := by
      nlinarith [sq_nonneg (γ + 12 * m ^ 2)]
    let n : ℝ := Real.sqrt (γ + 3 * m ^ 2)
    have hn_ne : n ≠ 0 := (Real.sqrt_pos.mpr hn2_pos).ne'
    have hn_sq : n ^ 2 = γ + 3 * m ^ 2 := Real.sq_sqrt hn2_pos.le
    refine ⟨m, n, hm_ne, hn_ne, ?_, ?_⟩
    · linarith
    · linear_combination hδ_eq - 2 * m * hn_sq
  · rintro ⟨m, n, _, hn, rfl, rfl⟩
    rw [depressedCubicDisc_of_complex_params]
    have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn
    have hpos : 0 < (n ^ 2 + 9 * m ^ 2) ^ 2 := sq_pos_of_ne_zero (by positivity)
    nlinarith

/-- Fundamental solution triple in Case (c) (`D < 0`):
`x(t) = exp(m t) cos(n t)`, `y(t) = exp(m t) sin(n t)`, `z(t) = exp(-2 m t)`. -/
noncomputable def complexRootsTriple (m n : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ Real.exp (m * t) * Real.cos (n * t),
   fun t ↦ Real.exp (m * t) * Real.sin (n * t),
   fun t ↦ Real.exp (-2 * m * t))

theorem complexRootsTriple_def (m n : ℝ) :
    complexRootsTriple m n =
      (fun t ↦ Real.exp (m * t) * Real.cos (n * t),
       fun t ↦ Real.exp (m * t) * Real.sin (n * t),
       fun t ↦ Real.exp (-2 * m * t)) :=
  rfl

/-- Smoothness (`C^∞`) of the three components of `complexRootsTriple m n`. -/
theorem complexRootsTriple_contDiff (m n : ℝ) :
    let (x, y, z) := complexRootsTriple m n
    ContDiff ℝ ⊤ x ∧ ContDiff ℝ ⊤ y ∧ ContDiff ℝ ⊤ z :=
  ⟨contDiff_exp_mul_cos m n, contDiff_exp_mul_sin m n, contDiff_exp_mul (-2 * m)⟩

/-- In Case (c), `complexRootsTriple m n` solves `u''' + (n^2 - 3 m^2) u' + 2 m (m^2 + n^2) u = 0`
on `ℝ`. -/
theorem complexRootsTriple_solves_ode (m n : ℝ) :
    let (x, y, z) := complexRootsTriple m n
    SolvesTraceFreeThirdOrderODE
      (fun _ ↦ n ^ 2 - 3 * m ^ 2) (2 * m * (m ^ 2 + n ^ 2)) x Set.univ ∧
    SolvesTraceFreeThirdOrderODE
      (fun _ ↦ n ^ 2 - 3 * m ^ 2) (2 * m * (m ^ 2 + n ^ 2)) y Set.univ ∧
    SolvesTraceFreeThirdOrderODE
      (fun _ ↦ n ^ 2 - 3 * m ^ 2) (2 * m * (m ^ 2 + n ^ 2)) z Set.univ := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [iteratedDeriv3_exp_cos, deriv_exp_cos]
    ring
  · rw [iteratedDeriv3_exp_sin, deriv_exp_sin]
    ring
  · rw [iteratedDeriv3_exp_mul, deriv_exp_mul]
    ring

/-- Constant Wronskian `W(x, y, z)(t) = n (9 m^2 + n^2)` in Case (c). -/
theorem wronskian3_complexRootsTriple (m n t : ℝ) :
    let (x, y, z) := complexRootsTriple m n
    wronskian3 x y z t = n * (9 * m ^ 2 + n ^ 2) := by
  have hcd := complexRootsTriple_contDiff m n
  have hsol := complexRootsTriple_solves_ode m n
  have hconst := wronskian3_eq_zero_of_univ hcd.1 hcd.2.1 hcd.2.2 hsol.1 hsol.2.1 hsol.2.2 t
  dsimp only [complexRootsTriple]
  rw [hconst, wronskian3_eq, deriv_exp_cos, deriv_exp_sin, deriv_exp_mul,
    iteratedDeriv2_exp_cos, iteratedDeriv2_exp_sin, iteratedDeriv2_exp_mul]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]
  ring

/-- Nonvanishing of `W(x, y, z)` and `W(x', y', z')` for `complexRootsTriple m n` when `m, n ≠ 0`.
-/
theorem satisfiesWronskianNonvanishing_complexRootsTriple {m n : ℝ}
    (hm : m ≠ 0) (hn : n ≠ 0) (I : Set ℝ) :
    let (x, y, z) := complexRootsTriple m n
    SatisfiesWronskianNonvanishing x y z I := by
  have hδ : 2 * m * (m ^ 2 + n ^ 2) ≠ 0 := by positivity
  have hsol := complexRootsTriple_solves_ode m n
  refine satisfiesWronskianNonvanishing_of_traceFreeODE hδ hsol.1 hsol.2.1 hsol.2.2 fun t _ ↦ ?_
  rw [wronskian3_complexRootsTriple]
  positivity

end Remark22

/-! ### 5. Remark 2.3: Linear Case `γ(t) = δ t` via Airy Functions -/

section Remark23

private lemma iteratedDeriv_two_eq' (u : ℝ → ℝ) (t : ℝ) :
    deriv (deriv u) t = iteratedDeriv 2 u t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_zero_of_contDiffAt1 {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 1 u t) :
    HasDerivAt u (deriv u t) t :=
  (hu.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt2 {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 2 u t) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
  have hcd2 : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u t := hu
  have hcd1 : ContDiffAt ℝ (1 : ℕ) (deriv u) t := by
    simpa using hcd2.derivWithin (m := (1 : ℕ)) (by norm_cast)
  rw [← iteratedDeriv_two_eq']
  exact (hcd1.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_iteratedDeriv2_of_contDiffAt3' {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) :
    HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t := by
  have hdiff2 : DifferentiableAt ℝ (iteratedDeriv 2 u) t := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.differentiableAt.comp _
      (hu.differentiableAt_iteratedFDeriv (by norm_num))
  have hd := hdiff2.hasDerivAt
  rwa [← iteratedDeriv_succ] at hd

private lemma hasDerivAt_airyFirstIntegral {u : ℝ → ℝ} (δ t : ℝ) (hu : ContDiffAt ℝ 3 u t) :
    HasDerivAt (fun s ↦ iteratedDeriv 2 u s + δ * s * u s)
      (iteratedDeriv 3 u t + δ * t * deriv u t + δ * u t) t := by
  have h1 := hasDerivAt_iteratedDeriv2_of_contDiffAt3' hu
  have h2 : HasDerivAt (fun s ↦ δ * s) δ t := by
    simpa using (hasDerivAt_id t).const_mul δ
  have h3 := hasDerivAt_zero_of_contDiffAt1 (hu.of_le (by norm_num))
  refine (h1.add (h2.mul h3)).congr_deriv ?_
  ring

/-- First-integral equivalence on a nonempty connected open set `I`: a `C^3` function `u` solves
`u''' + δ t u' + δ u = 0` on `I` if and only if `u''(t) + δ t u(t)` is constant on `I`. -/
theorem airyFirstIntegral_iff {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {δ : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 3 u I) :
    SolvesTraceFreeThirdOrderODE (fun t ↦ δ * t) δ u I ↔
      ∃ C : ℝ, ∀ t ∈ I, iteratedDeriv 2 u t + δ * t * u t = C := by
  let F : ℝ → ℝ := fun s ↦ iteratedDeriv 2 u s + δ * s * u s
  constructor
  · intro hsol
    have hderiv : ∀ t ∈ I, HasDerivAt F 0 t := fun t ht ↦ by
      have h := hasDerivAt_airyFirstIntegral δ t (hu.contDiffAt (hI_open.mem_nhds ht))
      rw [hsol t ht] at h
      exact h
    have hconv : Convex ℝ I := hI_conn.ordConnected.convex
    have hcont : ContinuousOn F I :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ F (interior I) :=
      fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hle : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → F t₁ = F t₂ := by
      intro t₁ ht₁ t₂ ht₂ h12
      have h1 := hconv.mul_sub_le_image_sub_of_le_deriv hcont hdiff
        (fun t ht ↦ le_of_eq ((hderiv t (interior_subset ht)).deriv).symm) t₁ ht₁ t₂ ht₂ h12
      have h2 := hconv.image_sub_le_mul_sub_of_deriv_le hcont hdiff
        (fun t ht ↦ le_of_eq (hderiv t (interior_subset ht)).deriv) t₁ ht₁ t₂ ht₂ h12
      linarith
    obtain ⟨t₀, ht₀⟩ := hI_ne
    refine ⟨F t₀, fun t ht ↦ ?_⟩
    rcases le_total t t₀ with h12 | h21
    · exact hle t ht t₀ ht₀ h12
    · exact (hle t₀ ht₀ t ht h21).symm
  · rintro ⟨C, hC⟩ t ht
    have hF := hasDerivAt_airyFirstIntegral δ t (hu.contDiffAt (hI_open.mem_nhds ht))
    have hev : F =ᶠ[𝓝 t] fun _ ↦ C :=
      eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds ht, hC⟩
    have h0 : HasDerivAt F 0 t := (hasDerivAt_const t C).congr_of_eventuallyEq hev
    exact hF.unique h0

/-- Any three solutions of the homogeneous Airy equation `u'' + δ t u = 0` at `t` have vanishing
`3 × 3` Wronskian `W(x, y, z)(t) = 0`, so obtaining three linearly independent solutions of
`u''' + δ t u' + δ u = 0` requires a nonzero first-integral constant `C`. -/
theorem wronskian3_eq_zero_of_airy_homog {δ t : ℝ} {x y z : ℝ → ℝ}
    (hx : iteratedDeriv 2 x t + δ * t * x t = 0)
    (hy : iteratedDeriv 2 y t + δ * t * y t = 0)
    (hz : iteratedDeriv 2 z t + δ * t * z t = 0) :
    wronskian3 x y z t = 0 := by
  have hx2 : iteratedDeriv 2 x t = -δ * t * x t := by linarith
  have hy2 : iteratedDeriv 2 y t = -δ * t * y t := by linarith
  have hz2 : iteratedDeriv 2 z t = -δ * t * z t := by linarith
  rw [wronskian3_eq, hx2, hy2, hz2]
  ring

/-- General antiderivative form of the Airy fundamental solution triple: given antiderivatives
`X, Y` of `t ↦ Ai(-l t)` and `t ↦ Bi(-l t)` with `l = Real.signedCbrt δ`, returns
`(x, y, π l⁻¹ (x Y - y X))`. -/
noncomputable def airyIntegralTripleOfAntideriv (δ : ℝ) (X Y : ℝ → ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  let l := Real.signedCbrt δ
  let x : ℝ → ℝ := fun t ↦ Real.airyAi (-l * t)
  let y : ℝ → ℝ := fun t ↦ Real.airyBi (-l * t)
  (x, y, fun t ↦ Real.pi * l⁻¹ * (x t * Y t - y t * X t))

theorem airyIntegralTripleOfAntideriv_def (δ : ℝ) (X Y : ℝ → ℝ) :
    airyIntegralTripleOfAntideriv δ X Y =
      let l := Real.signedCbrt δ
      let x : ℝ → ℝ := fun t ↦ Real.airyAi (-l * t)
      let y : ℝ → ℝ := fun t ↦ Real.airyBi (-l * t)
      (x, y, fun t ↦ Real.pi * l⁻¹ * (x t * Y t - y t * X t)) :=
  rfl

/-- Airy integral fundamental solution triple for `u''' + δ t u' + δ u = 0`, using `0`-anchored
interval integrals as antiderivatives. -/
noncomputable def airyIntegralTriple (δ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  let l := Real.signedCbrt δ
  let x : ℝ → ℝ := fun t ↦ Real.airyAi (-l * t)
  let y : ℝ → ℝ := fun t ↦ Real.airyBi (-l * t)
  (x, y, fun t ↦ Real.pi * l⁻¹ *
    (x t * (∫ s in (0 : ℝ)..t, y s) - y t * (∫ s in (0 : ℝ)..t, x s)))

theorem airyIntegralTriple_def (δ : ℝ) :
    airyIntegralTriple δ =
      let l := Real.signedCbrt δ
      let x : ℝ → ℝ := fun t ↦ Real.airyAi (-l * t)
      let y : ℝ → ℝ := fun t ↦ Real.airyBi (-l * t)
      (x, y, fun t ↦ Real.pi * l⁻¹ *
        (x t * (∫ s in (0 : ℝ)..t, y s) - y t * (∫ s in (0 : ℝ)..t, x s))) :=
  rfl

theorem airyIntegralTriple_eq_ofAntideriv (δ : ℝ) :
    let l := Real.signedCbrt δ
    airyIntegralTriple δ = airyIntegralTripleOfAntideriv δ
      (fun t ↦ ∫ s in (0 : ℝ)..t, Real.airyAi (-l * s))
      (fun t ↦ ∫ s in (0 : ℝ)..t, Real.airyBi (-l * s)) :=
  rfl

private lemma contDiff_infty_of_forall_hasDerivAt {F f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hF : ∀ t : ℝ, HasDerivAt F (f t) t) :
    ContDiff ℝ ∞ F := by
  have hdiff : Differentiable ℝ F := fun t ↦ (hF t).differentiableAt
  have hderiv : deriv F = f := funext fun t ↦ (hF t).deriv
  rw [contDiff_infty_iff_deriv]
  exact ⟨hdiff, hderiv ▸ hf⟩

private lemma contDiff_airyAi_scaled (l : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ Real.airyAi (-l * t)) :=
  Real.contDiff_airyAi.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_airyBi_scaled (l : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ Real.airyBi (-l * t)) :=
  Real.contDiff_airyBi.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Smoothness (`C^∞`) of the general antiderivative Airy triple `airyIntegralTripleOfAntideriv`.
-/
theorem airyIntegralTripleOfAntideriv_contDiff (δ : ℝ) {X Y : ℝ → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (Real.airyAi (-Real.signedCbrt δ * t)) t)
    (hY : ∀ t : ℝ, HasDerivAt Y (Real.airyBi (-Real.signedCbrt δ * t)) t) :
    let (x, y, z) := airyIntegralTripleOfAntideriv δ X Y
    ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z := by
  set l := Real.signedCbrt δ
  have hx : ContDiff ℝ ∞ (fun t ↦ Real.airyAi (-l * t)) := contDiff_airyAi_scaled l
  have hy : ContDiff ℝ ∞ (fun t ↦ Real.airyBi (-l * t)) := contDiff_airyBi_scaled l
  have hXc : ContDiff ℝ ∞ X := contDiff_infty_of_forall_hasDerivAt hx hX
  have hYc : ContDiff ℝ ∞ Y := contDiff_infty_of_forall_hasDerivAt hy hY
  exact ⟨hx, hy, contDiff_const.mul ((hx.mul hYc).sub (hy.mul hXc))⟩

/-- Smoothness (`C^∞`) of the three components of `airyIntegralTriple δ`. -/
theorem airyIntegralTriple_contDiff (δ : ℝ) :
    let (x, y, z) := airyIntegralTriple δ
    ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z := by
  set l := Real.signedCbrt δ
  exact airyIntegralTripleOfAntideriv_contDiff δ
    (hasDerivAt_integral_of_continuous (contDiff_airyAi_scaled l).continuous)
    (hasDerivAt_integral_of_continuous (contDiff_airyBi_scaled l).continuous)

private lemma deriv_comp_neg_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (l t : ℝ) :
    deriv (fun s ↦ f (-l * s)) t = -l * deriv f (-l * t) := by
  have h1 : HasDerivAt (fun s ↦ -l * s) (-l) t := by
    simpa using (hasDerivAt_id t).const_mul (-l)
  have h2 : HasDerivAt f (deriv f (-l * t)) (-l * t) := (hf (-l * t)).hasDerivAt
  refine (h2.comp t h1).deriv.trans ?_
  ring

private lemma iteratedDeriv2_airyAi_scaled (δ t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.airyAi (-Real.signedCbrt δ * s)) t =
      -δ * t * Real.airyAi (-Real.signedCbrt δ * t) := by
  set l := Real.signedCbrt δ
  have hdiff1 : Differentiable ℝ (deriv Real.airyAi) :=
    (Real.contDiff_airyAi.iterate_deriv 1).differentiable (by simp)
  have hd : deriv (fun s ↦ Real.airyAi (-l * s)) = fun s ↦ -l * deriv Real.airyAi (-l * s) :=
    funext (deriv_comp_neg_mul Real.differentiable_airyAi l)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const_mul_field,
    deriv_comp_neg_mul hdiff1, Real.deriv_deriv_airyAi]
  calc -l * (-l * (-l * t * Real.airyAi (-l * t)))
    _ = -(l ^ 3) * t * Real.airyAi (-l * t) := by ring
    _ = -δ * t * Real.airyAi (-l * t) := by rw [Real.signedCbrt_pow_three]

private lemma iteratedDeriv2_airyBi_scaled (δ t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.airyBi (-Real.signedCbrt δ * s)) t =
      -δ * t * Real.airyBi (-Real.signedCbrt δ * t) := by
  set l := Real.signedCbrt δ
  have hdiff1 : Differentiable ℝ (deriv Real.airyBi) :=
    (Real.contDiff_airyBi.iterate_deriv 1).differentiable (by simp)
  have hd : deriv (fun s ↦ Real.airyBi (-l * s)) = fun s ↦ -l * deriv Real.airyBi (-l * s) :=
    funext (deriv_comp_neg_mul Real.differentiable_airyBi l)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const_mul_field,
    deriv_comp_neg_mul hdiff1, Real.deriv_deriv_airyBi]
  calc -l * (-l * (-l * t * Real.airyBi (-l * t)))
    _ = -(l ^ 3) * t * Real.airyBi (-l * t) := by ring
    _ = -δ * t * Real.airyBi (-l * t) := by rw [Real.signedCbrt_pow_three]

private lemma airy_scaled_wronskian (l t : ℝ) :
    Real.airyAi (-l * t) * deriv (fun s ↦ Real.airyBi (-l * s)) t -
      Real.airyBi (-l * t) * deriv (fun s ↦ Real.airyAi (-l * s)) t = -l / Real.pi := by
  rw [deriv_comp_neg_mul Real.differentiable_airyAi l t,
    deriv_comp_neg_mul Real.differentiable_airyBi l t]
  have hw := Real.wronskian_airyAi_airyBi (-l * t)
  linear_combination -l * hw

private lemma airyIntegralTripleOfAntideriv_second_order_aux (δ : ℝ) {X Y : ℝ → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (Real.airyAi (-Real.signedCbrt δ * t)) t)
    (hY : ∀ t : ℝ, HasDerivAt Y (Real.airyBi (-Real.signedCbrt δ * t)) t) (t : ℝ) :
    let (x, y, z) := airyIntegralTripleOfAntideriv δ X Y
    iteratedDeriv 2 x t + δ * t * x t = 0 ∧
    iteratedDeriv 2 y t + δ * t * y t = 0 ∧
    iteratedDeriv 2 z t + δ * t * z t = Real.signedCbrt δ * (Real.signedCbrt δ)⁻¹ := by
  set l := Real.signedCbrt δ
  set x : ℝ → ℝ := fun s ↦ Real.airyAi (-l * s)
  set y : ℝ → ℝ := fun s ↦ Real.airyBi (-l * s)
  have hcd := airyIntegralTripleOfAntideriv_contDiff δ hX hY
  have hx1 : ∀ s, HasDerivAt x (deriv x s) s :=
    fun s ↦ (hcd.1.differentiable (by simp) s).hasDerivAt
  have hy1 : ∀ s, HasDerivAt y (deriv y s) s :=
    fun s ↦ (hcd.2.1.differentiable (by simp) s).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (iteratedDeriv 2 x t) t :=
    hasDerivAt_deriv_of_contDiffAt2 (hcd.1.contDiffAt.of_le (by decide))
  have hy2 : HasDerivAt (deriv y) (iteratedDeriv 2 y t) t :=
    hasDerivAt_deriv_of_contDiffAt2 (hcd.2.1.contDiffAt.of_le (by decide))
  have hz1 : deriv (fun r ↦ Real.pi * l⁻¹ * (x r * Y r - y r * X r)) =
      fun s ↦ Real.pi * l⁻¹ * (deriv x s * Y s - deriv y s * X s) := funext fun s ↦
    ((((hx1 s).mul (hY s)).sub ((hy1 s).mul (hX s))).congr_deriv (by ring)).const_mul
      (Real.pi * l⁻¹) |>.deriv
  have hz2 : iteratedDeriv 2 (fun r ↦ Real.pi * l⁻¹ * (x r * Y r - y r * X r)) t =
      Real.pi * l⁻¹ * ((iteratedDeriv 2 x t * Y t + deriv x t * y t) -
        (iteratedDeriv 2 y t * X t + deriv y t * x t)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hz1]
    exact ((hx2.mul (hY t)).sub (hy2.mul (hX t))).const_mul (Real.pi * l⁻¹) |>.deriv
  have hxx : iteratedDeriv 2 x t = -δ * t * x t := iteratedDeriv2_airyAi_scaled δ t
  have hyy : iteratedDeriv 2 y t = -δ * t * y t := iteratedDeriv2_airyBi_scaled δ t
  have hwr : deriv x t * y t - deriv y t * x t = l * (Real.pi)⁻¹ := by
    linear_combination -airy_scaled_wronskian l t
  refine ⟨by linarith, by linarith, ?_⟩
  change iteratedDeriv 2 (fun r ↦ Real.pi * l⁻¹ * (x r * Y r - y r * X r)) t +
    δ * t * (Real.pi * l⁻¹ * (x t * Y t - y t * X t)) = l * l⁻¹
  rw [hz2, hxx, hyy]
  have hpi : Real.pi * (Real.pi)⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  calc Real.pi * l⁻¹ * ((-δ * t * x t * Y t + deriv x t * y t) -
        (-δ * t * y t * X t + deriv y t * x t)) +
      δ * t * (Real.pi * l⁻¹ * (x t * Y t - y t * X t))
    _ = Real.pi * l⁻¹ * (deriv x t * y t - deriv y t * x t) := by ring
    _ = Real.pi * l⁻¹ * (l * (Real.pi)⁻¹) := by rw [hwr]
    _ = (Real.pi * (Real.pi)⁻¹) * (l * l⁻¹) := by ring
    _ = l * l⁻¹ := by rw [hpi, one_mul]

/-- Second-order Airy differential equations for the general antiderivative triple
`airyIntegralTripleOfAntideriv δ X Y` when `δ ≠ 0`: `x'' + δ t x = 0`, `y'' + δ t y = 0`, and
`z'' + δ t z = 1`. -/
theorem airyIntegralTripleOfAntideriv_second_order {δ : ℝ} (hδ : δ ≠ 0) {X Y : ℝ → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (Real.airyAi (-Real.signedCbrt δ * t)) t)
    (hY : ∀ t : ℝ, HasDerivAt Y (Real.airyBi (-Real.signedCbrt δ * t)) t) :
    let (x, y, z) := airyIntegralTripleOfAntideriv δ X Y
    ∀ t : ℝ, iteratedDeriv 2 x t + δ * t * x t = 0 ∧
      iteratedDeriv 2 y t + δ * t * y t = 0 ∧
      iteratedDeriv 2 z t + δ * t * z t = 1 := by
  intro t
  obtain ⟨hx, hy, hz⟩ := airyIntegralTripleOfAntideriv_second_order_aux δ hX hY t
  have hl : Real.signedCbrt δ ≠ 0 := mt Real.signedCbrt_eq_zero_iff.mp hδ
  rw [mul_inv_cancel₀ hl] at hz
  exact ⟨hx, hy, hz⟩

/-- Second-order Airy differential equations for `airyIntegralTriple δ` (`δ ≠ 0`):
`x'' + δ t x = 0`, `y'' + δ t y = 0`, and `z'' + δ t z = 1`. -/
theorem airyIntegralTriple_second_order {δ : ℝ} (hδ : δ ≠ 0) :
    let (x, y, z) := airyIntegralTriple δ
    ∀ t : ℝ, iteratedDeriv 2 x t + δ * t * x t = 0 ∧
      iteratedDeriv 2 y t + δ * t * y t = 0 ∧
      iteratedDeriv 2 z t + δ * t * z t = 1 := by
  set l := Real.signedCbrt δ
  exact airyIntegralTripleOfAntideriv_second_order hδ
    (hasDerivAt_integral_of_continuous (contDiff_airyAi_scaled l).continuous)
    (hasDerivAt_integral_of_continuous (contDiff_airyBi_scaled l).continuous)

/-- General antiderivative triple `airyIntegralTripleOfAntideriv δ X Y` solves the trace-free
third-order ODE `u''' + δ t u' + δ u = 0` on `ℝ`. -/
theorem airyIntegralTripleOfAntideriv_solves_ode (δ : ℝ) {X Y : ℝ → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (Real.airyAi (-Real.signedCbrt δ * t)) t)
    (hY : ∀ t : ℝ, HasDerivAt Y (Real.airyBi (-Real.signedCbrt δ * t)) t) :
    let (x, y, z) := airyIntegralTripleOfAntideriv δ X Y
    SolvesTraceFreeThirdOrderODE (fun t ↦ δ * t) δ x Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun t ↦ δ * t) δ y Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun t ↦ δ * t) δ z Set.univ := by
  have hcd := airyIntegralTripleOfAntideriv_contDiff δ hX hY
  have h2 := airyIntegralTripleOfAntideriv_second_order_aux δ hX hY
  have h3le : (3 : WithTop ℕ∞) ≤ ∞ := by decide
  refine ⟨?_, ?_, ?_⟩
  · exact (airyFirstIntegral_iff isOpen_univ isPreconnected_univ ⟨0, mem_univ 0⟩
      (hcd.1.contDiffOn.of_le h3le)).mpr ⟨0, fun t _ ↦ (h2 t).1⟩
  · exact (airyFirstIntegral_iff isOpen_univ isPreconnected_univ ⟨0, mem_univ 0⟩
      (hcd.2.1.contDiffOn.of_le h3le)).mpr ⟨0, fun t _ ↦ (h2 t).2.1⟩
  · exact (airyFirstIntegral_iff isOpen_univ isPreconnected_univ ⟨0, mem_univ 0⟩
      (hcd.2.2.contDiffOn.of_le h3le)).mpr
      ⟨Real.signedCbrt δ * (Real.signedCbrt δ)⁻¹, fun t _ ↦ (h2 t).2.2⟩

/-- The Airy integral triple `airyIntegralTriple δ` solves `u''' + δ t u' + δ u = 0` on `ℝ`. -/
theorem airyIntegralTriple_solves_ode (δ : ℝ) :
    let (x, y, z) := airyIntegralTriple δ
    SolvesTraceFreeThirdOrderODE (fun t ↦ δ * t) δ x Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun t ↦ δ * t) δ y Set.univ ∧
    SolvesTraceFreeThirdOrderODE (fun t ↦ δ * t) δ z Set.univ := by
  set l := Real.signedCbrt δ
  exact airyIntegralTripleOfAntideriv_solves_ode δ
    (hasDerivAt_integral_of_continuous (contDiff_airyAi_scaled l).continuous)
    (hasDerivAt_integral_of_continuous (contDiff_airyBi_scaled l).continuous)

/-- Constant Wronskian `W(x, y, z)(t) = -Real.signedCbrt δ / π` for
`airyIntegralTripleOfAntideriv`. -/
theorem wronskian3_airyIntegralTripleOfAntideriv (δ : ℝ) {X Y : ℝ → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (Real.airyAi (-Real.signedCbrt δ * t)) t)
    (hY : ∀ t : ℝ, HasDerivAt Y (Real.airyBi (-Real.signedCbrt δ * t)) t) (t : ℝ) :
    let (x, y, z) := airyIntegralTripleOfAntideriv δ X Y
    wronskian3 x y z t = -Real.signedCbrt δ / Real.pi := by
  set l := Real.signedCbrt δ
  set x : ℝ → ℝ := fun s ↦ Real.airyAi (-l * s)
  set y : ℝ → ℝ := fun s ↦ Real.airyBi (-l * s)
  set z : ℝ → ℝ := fun s ↦ Real.pi * l⁻¹ * (x s * Y s - y s * X s)
  have h2 := airyIntegralTripleOfAntideriv_second_order_aux δ hX hY t
  have hx2 : iteratedDeriv 2 x t = -δ * t * x t := by linarith [h2.1]
  have hy2 : iteratedDeriv 2 y t = -δ * t * y t := by linarith [h2.2.1]
  have hz2 : iteratedDeriv 2 z t = -δ * t * z t + l * l⁻¹ := by linarith [h2.2.2]
  have hdet : wronskian3 x y z t = (x t * deriv y t - y t * deriv x t) * (l * l⁻¹) := by
    rw [wronskian3_eq, hx2, hy2, hz2]
    ring
  have hl_self : l * l⁻¹ * l = l := by
    by_cases hl0 : l = 0
    · simp [hl0]
    · rw [mul_inv_cancel₀ hl0, one_mul]
  dsimp only [airyIntegralTripleOfAntideriv]
  rw [hdet, airy_scaled_wronskian l t,
    show (-l / Real.pi) * (l * l⁻¹) = -(l * l⁻¹ * l) / Real.pi by ring, hl_self]

/-- Constant Wronskian `W(x, y, z)(t) = -Real.signedCbrt δ / π` for `airyIntegralTriple δ`. -/
theorem wronskian3_airyIntegralTriple (δ t : ℝ) :
    let (x, y, z) := airyIntegralTriple δ
    wronskian3 x y z t = -Real.signedCbrt δ / Real.pi := by
  set l := Real.signedCbrt δ
  exact wronskian3_airyIntegralTripleOfAntideriv δ
    (hasDerivAt_integral_of_continuous (contDiff_airyAi_scaled l).continuous)
    (hasDerivAt_integral_of_continuous (contDiff_airyBi_scaled l).continuous) t

/-- Nonvanishing of `W(x, y, z)` and `W(x', y', z')` for `airyIntegralTripleOfAntideriv` (`δ ≠ 0`).
-/
theorem satisfiesWronskianNonvanishing_airyIntegralTripleOfAntideriv {δ : ℝ} (hδ : δ ≠ 0)
    {X Y : ℝ → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (Real.airyAi (-Real.signedCbrt δ * t)) t)
    (hY : ∀ t : ℝ, HasDerivAt Y (Real.airyBi (-Real.signedCbrt δ * t)) t) (I : Set ℝ) :
    let (x, y, z) := airyIntegralTripleOfAntideriv δ X Y
    SatisfiesWronskianNonvanishing x y z I := by
  have hsol := airyIntegralTripleOfAntideriv_solves_ode δ hX hY
  refine satisfiesWronskianNonvanishing_of_traceFreeODE hδ hsol.1 hsol.2.1 hsol.2.2 fun t _ ↦ ?_
  rw [wronskian3_airyIntegralTripleOfAntideriv δ hX hY]
  exact div_ne_zero (neg_ne_zero.mpr (mt Real.signedCbrt_eq_zero_iff.mp hδ)) Real.pi_ne_zero

/-- Nonvanishing of `W(x, y, z)` and `W(x', y', z')` for `airyIntegralTriple δ` when `δ ≠ 0`. -/
theorem satisfiesWronskianNonvanishing_airyIntegralTriple {δ : ℝ} (hδ : δ ≠ 0) (I : Set ℝ) :
    let (x, y, z) := airyIntegralTriple δ
    SatisfiesWronskianNonvanishing x y z I := by
  set l := Real.signedCbrt δ
  exact satisfiesWronskianNonvanishing_airyIntegralTripleOfAntideriv hδ
    (hasDerivAt_integral_of_continuous (contDiff_airyAi_scaled l).continuous)
    (hasDerivAt_integral_of_continuous (contDiff_airyBi_scaled l).continuous) I

end Remark23

end Papers.arxiv_2206_05673
