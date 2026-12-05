module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Some extensions of
   Krasnoselskii's fixed point result for real functions", arXiv:2209.03247,
   https://arxiv.org/abs/2209.03247. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.RealKrasnoselskii

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Global Convergence of the Newton--Raphson Method

This module formalizes Section 3 of Hassan Khandani's *Some extensions of Krasnoselskii's fixed
point result for real functions* (`arXiv:2209.03247`), establishing global convergence of the
Newton--Raphson iteration on closed intervals $[a, c]$ and $[c, b]$ with a unique root at $c$.

## Main declarations

- `IsNewtonSeqOnIcc`, `isNewtonSeqOnIcc_def`, `isNewtonSeqOnIcc_iff`: Newton--Raphson recurrence
  predicate on a closed interval using `derivWithin h (Set.Icc a b)`.
- `thm_3_1_newton_left`: global convergence to a right-endpoint root $c$ on $[a, c]$ via
  `newton_tendsto_Icc_left`.
- `thm_3_2_newton_right`: global convergence to a left-endpoint root $c$ on $[c, b]$ via
  `newton_tendsto_Icc_right`.
- `witness_thm_3_1_newton_left`, `witness_thm_3_2_newton_right`: concrete intended-domain
  non-vacuity witnesses for both global convergence theorems.

## Source correspondence

Anchored to Section 3 of `manuscript.tex`
(lines 217--247):
- Equation `\label{newtonseq}`: `IsNewtonSeqOnIcc`, `isNewtonSeqOnIcc_def`, `isNewtonSeqOnIcc_iff`
- Theorem 3.1: `thm_3_1_newton_left`
- Theorem 3.2: `thm_3_2_newton_right`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_03247

open Filter Set
open scoped Topology

section NewtonRaphson

/-- A sequence $x : \mathbb{N} \to \mathbb{R}$ is a Newton--Raphson sequence for
$h : \mathbb{R} \to \mathbb{R}$ on $[a, b]$ if $x_{n+1} = x_n - h(x_n) / h'_{[a,b]}(x_n)$ for all
$n \in \mathbb{N}$, using the within-interval derivative `derivWithin h (Set.Icc a b)` so that
one-sided derivatives at the endpoints match the interval topology. -/
def IsNewtonSeqOnIcc (h : ℝ → ℝ) (a b : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n + 1) = x n - h (x n) / derivWithin h (Set.Icc a b) (x n)

/-- Definitional equality for `IsNewtonSeqOnIcc`. -/
theorem isNewtonSeqOnIcc_def (h : ℝ → ℝ) (a b : ℝ) (x : ℕ → ℝ) :
    IsNewtonSeqOnIcc h a b x =
      (∀ n, x (n + 1) = x n - h (x n) / derivWithin h (Set.Icc a b) (x n)) := rfl

/-- Characterization of `IsNewtonSeqOnIcc` in terms of the pointwise Newton--Raphson recurrence. -/
@[simp, grind =]
theorem isNewtonSeqOnIcc_iff {h : ℝ → ℝ} {a b : ℝ} {x : ℕ → ℝ} :
    IsNewtonSeqOnIcc h a b x ↔
      ∀ n, x (n + 1) = x n - h (x n) / derivWithin h (Set.Icc a b) (x n) := Iff.rfl

/-- Global convergence of the Newton--Raphson sequence on $[a, c]$ to a root $c$: if $a < c$,
$h$ is differentiable on $[a, c]$ and twice differentiable on $(a, c)$, $c$ is the unique root of
$h$ in $[a, c]$, $h(x) h''(x) \ge 0$ on $(a, c)$, $h(x) h'(x) < 0$ on $[a, c)$, $h'(x) \neq 0$ on
$(a, c)$, and the one-sided derivatives at $a$ and $c$ are nonzero, then any Newton--Raphson
sequence starting at $x_0 \in [a, c]$ converges to $c$. -/
theorem thm_3_1_newton_left {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hd : DifferentiableOn ℝ h (Icc a c)) (hd2 : DifferentiableOn ℝ (deriv h) (Ioo a c))
    (hc0 : h c = 0) (hne : ∀ x ∈ Ico a c, h x ≠ 0)
    (h2 : ∀ x ∈ Ioo a c, 0 ≤ h x * deriv (deriv h) x)
    (h1 : ∀ x ∈ Ico a c, h x * derivWithin h (Icc a c) x < 0)
    (hd_ne : ∀ x ∈ Ioo a c, deriv h x ≠ 0) (hda : derivWithin h (Ici a) a ≠ 0)
    (hdc : derivWithin h (Iic c) c ≠ 0) (x : ℕ → ℝ) (hx0 : x 0 ∈ Icc a c)
    (hx : IsNewtonSeqOnIcc h a c x) :
    Tendsto x atTop (𝓝 c) :=
  newton_tendsto_Icc_left hac hd hd2 hc0 hne h2 h1 hd_ne hda hdc x hx0
    (isNewtonSeqOnIcc_iff.mp hx)

/-- Global convergence of the Newton--Raphson sequence on $[c, b]$ to a root $c$: if $c < b$,
$h$ is differentiable on $[c, b]$ and twice differentiable on $(c, b)$, $c$ is the unique root of
$h$ in $[c, b]$, $h(x) h''(x) \ge 0$ on $(c, b)$, $h(x) h'(x) > 0$ on $(c, b]$, $h'(x) \neq 0$ on
$(c, b)$, and the one-sided derivatives at $c$ and $b$ are nonzero, then any Newton--Raphson
sequence starting at $x_0 \in [c, b]$ converges to $c$. -/
theorem thm_3_2_newton_right {c b : ℝ} {h : ℝ → ℝ} (hcb : c < b)
    (hd : DifferentiableOn ℝ h (Icc c b)) (hd2 : DifferentiableOn ℝ (deriv h) (Ioo c b))
    (hc0 : h c = 0) (hne : ∀ x ∈ Ioc c b, h x ≠ 0)
    (h2 : ∀ x ∈ Ioo c b, 0 ≤ h x * deriv (deriv h) x)
    (h1 : ∀ x ∈ Ioc c b, 0 < h x * derivWithin h (Icc c b) x)
    (hd_ne : ∀ x ∈ Ioo c b, deriv h x ≠ 0) (hdc : derivWithin h (Ici c) c ≠ 0)
    (hdb : derivWithin h (Iic b) b ≠ 0) (x : ℕ → ℝ) (hx0 : x 0 ∈ Icc c b)
    (hx : IsNewtonSeqOnIcc h c b x) :
    Tendsto x atTop (𝓝 c) :=
  newton_tendsto_Icc_right hcb hd hd2 hc0 hne h2 h1 hd_ne hdc hdb x hx0
    (isNewtonSeqOnIcc_iff.mp hx)

end NewtonRaphson

section Witnesses

/-- Intended-domain witness for left-interval Newton--Raphson convergence: for
$h(x) = (2 - x)^2 + (2 - x)$ on $[3/2, 2]$, starting at $x_0 = 3/2$ gives convergence to $2$. -/
theorem witness_thm_3_1_newton_left :
    let h : ℝ → ℝ := fun x ↦ (2 - x) ^ 2 + (2 - x)
    let x : ℕ → ℝ := Nat.rec (3 / 2) fun _ u ↦ u - h u / derivWithin h (Icc (3 / 2) 2) u
    Tendsto x atTop (𝓝 2) := by
  intro h x
  have hhas : ∀ u : ℝ, HasDerivAt h (2 * u - 5) u := by
    intro u
    have hsub : HasDerivAt (fun z : ℝ ↦ 2 - z) (-1) u := by
      simpa using (hasDerivAt_const u (2 : ℝ)).fun_sub (hasDerivAt_id' u)
    have hsq : HasDerivAt (fun z : ℝ ↦ (2 - z) ^ 2) (2 * (2 - u) * (-1)) u := by
      simpa using (hsub.fun_pow 2)
    have hsum : HasDerivAt h (2 * (2 - u) * (-1) + (-1)) u := hsq.fun_add hsub
    exact hsum.congr_deriv (by ring)
  have hd : DifferentiableOn ℝ h (Icc (3 / 2) 2) :=
    fun u _ ↦ (hhas u).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ u : ℝ, deriv h u = 2 * u - 5 := fun u ↦ (hhas u).deriv
  have hd2 : DifferentiableOn ℝ (deriv h) (Ioo (3 / 2) 2) := by
    have heq : deriv h = fun u ↦ 2 * u - 5 := funext hderiv_eq
    rw [heq]
    exact (((differentiable_const 2).mul differentiable_id).sub
      (differentiable_const 5)).differentiableOn
  have hderiv2_eq : ∀ u : ℝ, deriv (deriv h) u = 2 := by
    intro u
    have heq : deriv h = fun z ↦ 2 * z - 5 := funext hderiv_eq
    rw [heq]
    have hdu : HasDerivAt (fun z : ℝ ↦ 2 * z - 5) 2 u := by
      simpa using ((hasDerivAt_id' u).const_mul 2).fun_sub (hasDerivAt_const u (5 : ℝ))
    exact hdu.deriv
  have hdw_eq : ∀ u ∈ Icc (3 / 2 : ℝ) 2, derivWithin h (Icc (3 / 2) 2) u = 2 * u - 5 :=
    fun u hu ↦ (hhas u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) u hu)
  have hx0_mem : x 0 ∈ Icc (3 / 2 : ℝ) 2 := by dsimp [x]; norm_num
  refine thm_3_1_newton_left (a := 3 / 2) (c := 2) (by norm_num) hd hd2 (by norm_num [h])
    ?_ ?_ ?_ ?_ ?_ ?_ x hx0_mem (fun _ ↦ rfl)
  · intro u hu
    have hpos : 0 < h u := by dsimp [h]; nlinarith [hu.1, hu.2]
    exact hpos.ne'
  · intro u hu
    rw [hderiv2_eq u]
    dsimp [h]
    nlinarith [hu.1, hu.2]
  · intro u hu
    rw [hdw_eq u (Ico_subset_Icc_self hu)]
    dsimp [h]
    nlinarith [hu.1, hu.2]
  · intro u hu
    rw [hderiv_eq u]
    linarith [hu.2]
  · rw [(hhas (3 / 2)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (3 / 2))]
    norm_num
  · rw [(hhas 2).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 2)]
    norm_num

/-- Intended-domain witness for right-interval Newton--Raphson convergence: for
$h(x) = x^2 - 1$ on $[1, 2]$, starting at $x_0 = 2$ gives convergence to $1$. -/
theorem witness_thm_3_2_newton_right :
    let h : ℝ → ℝ := fun x ↦ x ^ 2 - 1
    let x : ℕ → ℝ := Nat.rec 2 fun _ u ↦ u - h u / derivWithin h (Icc 1 2) u
    Tendsto x atTop (𝓝 1) := by
  intro h x
  have hhas : ∀ u : ℝ, HasDerivAt h (2 * u) u := by
    intro u
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    exact (hsq.fun_sub (hasDerivAt_const u (1 : ℝ))).congr_deriv (by ring)
  have hd : DifferentiableOn ℝ h (Icc 1 2) :=
    fun u _ ↦ (hhas u).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ u : ℝ, deriv h u = 2 * u := fun u ↦ (hhas u).deriv
  have hd2 : DifferentiableOn ℝ (deriv h) (Ioo 1 2) := by
    have heq : deriv h = fun u ↦ 2 * u := funext hderiv_eq
    rw [heq]
    exact ((differentiable_const 2).mul differentiable_id).differentiableOn
  have hderiv2_eq : ∀ u : ℝ, deriv (deriv h) u = 2 := by
    intro u
    have heq : deriv h = fun z ↦ 2 * z := funext hderiv_eq
    rw [heq]
    have hdu : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul 2
    exact hdu.deriv
  have hdw_eq : ∀ u ∈ Icc (1 : ℝ) 2, derivWithin h (Icc 1 2) u = 2 * u :=
    fun u hu ↦ (hhas u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) u hu)
  have hx0_mem : x 0 ∈ Icc (1 : ℝ) 2 := by dsimp [x]; norm_num
  refine thm_3_2_newton_right (c := 1) (b := 2) (by norm_num) hd hd2 (by norm_num [h])
    ?_ ?_ ?_ ?_ ?_ ?_ x hx0_mem (fun _ ↦ rfl)
  · intro u hu
    have hpos : 0 < h u := by dsimp [h]; nlinarith [hu.1, hu.2]
    exact hpos.ne'
  · intro u hu
    rw [hderiv2_eq u]
    dsimp [h]
    nlinarith [hu.1, hu.2]
  · intro u hu
    rw [hdw_eq u (Ioc_subset_Icc_self hu)]
    dsimp [h]
    nlinarith [hu.1, hu.2]
  · intro u hu
    rw [hderiv_eq u]
    linarith [hu.1]
  · rw [(hhas 1).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)]
    norm_num
  · rw [(hhas 2).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 2)]
    norm_num

end Witnesses

end Papers.arxiv_2209_03247
