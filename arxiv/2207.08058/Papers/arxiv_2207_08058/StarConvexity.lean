/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geanina Maria Lachescu, Ionel Roventa, "The
   Hardy-Littlewood-Polya inequality of majorization in the context of w-m-star-convex
   functions", arXiv:2207.08058, https://arxiv.org/abs/2207.08058. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Order.OrderClosed

/-!
# $\omega$-$m$-Star-Convex Functions and Gradient Inequalities

This module formalizes Section 2 (through Remark `\ref{rem1}`) of Lăchescu–Rovența
(`arXiv:2207.08058v1`), defining $\omega$-$m$-star-convex, $m$-star-convex, uniformly
$m$-star-convex, and star-concave maps on real normed spaces, establishing bridges to convexity and
uniform convexity, proving closure properties, verifying Mocanu's non-convex $(16/17)$-star-convex
polynomial `\eqref{ExMocanu}`, characterizing `m`-star-convexity of perspectives with an explicit
disproof of Lemma `\ref{lempersp}`, and proving the Gâteaux gradient inequality Lemma `\ref{lem1}`
(`\eqref{grad_ineq}`) and critical-point bound Remark `\ref{rem1}`.

## Main declarations

* `Papers.arxiv_2207_08058.MStarClosed`,
  `Papers.arxiv_2207_08058.OmegaMStarConvexOn`,
  `Papers.arxiv_2207_08058.OmegaMStarConcaveOn`,
  `Papers.arxiv_2207_08058.MStarConvexOn`,
  `Papers.arxiv_2207_08058.UniformMStarConvexOn`: $\omega$-$m$-star-convexity and variants.
* `Papers.arxiv_2207_08058.omegaMStarConvexOn_one_iff_uniformConvexOn`,
  `Papers.arxiv_2207_08058.mStarConvexOn_one_iff_convexOn`,
  `Papers.arxiv_2207_08058.mStarConvexOn_of_convexOn_zero_nonpos`: $m = 1$ and $0 \in C$ bridges.
* `Papers.arxiv_2207_08058.mocanuPoly`,
  `Papers.arxiv_2207_08058.mStarConvexOn_mocanuPoly`,
  `Papers.arxiv_2207_08058.not_convexOn_Ici_mocanuPoly`: Mocanu's polynomial example.
* `Papers.arxiv_2207_08058.mStarConvexOn_realPerspective_iff`,
  `Papers.arxiv_2207_08058.not_mStarConvexOn_realPerspective_mocanuPoly`: perspective
  characterization and counterexample.
* `Papers.arxiv_2207_08058.OmegaMStarConvexOn.gateauxDeriv_le_sub`,
  `Papers.arxiv_2207_08058.OmegaMStarConvexOn.gateauxDeriv_le_sub_real`,
  `Papers.arxiv_2207_08058.OmegaMStarConvexOn.critical_le_mul`: Gâteaux gradient inequality and
  critical-point estimate.

## Source correspondence

Read against `main.tex` (`arXiv:2207.08058v1`):

*  (lines 148–193): `MStarClosed`, `OmegaMStarConvexOn`, `OmegaMStarConcaveOn`,
  `MStarConvexOn`, `MStarConcaveOn`, `UniformMStarConvexOn`, `UniformMStarConcaveOn`,
  `UniformMStarConvexOn.lt_of_ne`, `omegaMStarConvexOn_one_iff_uniformConvexOn`,
  `mStarConvexOn_one_iff_convexOn`, `mStarConvexOn_of_convexOn_zero_nonpos`,
  `OmegaMStarConvexOn.mStarConvexOn_of_nonneg`.
*  and closure claims (lines 200–219): `mocanuPoly`,
  `mStarConvexOn_mocanuPoly`, `not_convexOn_Ici_mocanuPoly`, `OmegaMStarConvexOn.const_smul`,
  `OmegaMStarConvexOn.add`, `OmegaMStarConvexOn.add_const_smul`,
  `OmegaMStarConvexOn.add_const_smul_of_one_le`, `not_omegaMStarConvexOn_half_sq`,
  `OmegaMStarConvexOn.sup`, `MStarConvexOn.prod_add`, `OmegaMStarConvexOn.prod_add`,
  `not_omegaMStarConvexOn_prod_add_neg_sq`, `omegaMStarConvexOn_of_tendsto`.
*  and perspective example (lines 220–264):
  `mStarConvexOn_realPerspective_iff`, `mStarConcaveOn_realPerspective_iff`,
  `not_mStarConvexOn_realPerspective_mocanuPoly`.
*  and  (lines 270–301):
  `OmegaMStarConvexOn.gateauxDeriv_le_sub`, `OmegaMStarConvexOn.gateauxDeriv_le_sub_real`,
  `OmegaMStarConvexOn.critical_le_mul`.

## Formalization Notes

* For $\alpha, \beta \ge 0$, scaling $\alpha\Phi + \beta\Psi$ scales the modulus to
  $(\alpha + \beta)\omega$ (`OmegaMStarConvexOn.add_const_smul`); retaining the same modulus
  $\omega \ge 0$ holds when $\alpha + \beta \ge 1$ (`add_const_smul_of_one_le`) and fails for
  $\alpha + \beta < 1$ (`not_omegaMStarConvexOn_half_sq`). Similarly, preserving the modulus under
  $\Phi \times \Psi$ on $C_1 \times C_2$ requires $\omega \ge 0$ (`OmegaMStarConvexOn.prod_add`)
  and fails for signed $\omega$ (`not_omegaMStarConvexOn_prod_add_neg_sq`).
*  states that the perspective $\widetilde{f}(x, t) = t f(x / t)$ of every
  $m$-star-convex/concave function is $m$-star-convex/concave; in fact, on $C \times (0, \infty)$
  for any $m > 0$, $\widetilde{f}$ is $m$-star-convex if and only if $f$ is convex on $C$
  (`mStarConvexOn_realPerspective_iff`), and the Mocanu perspective example in Section 2 fails
  $m$-star-convexity for all $m > 0$ (`not_mStarConvexOn_realPerspective_mocanuPoly`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08058

open Filter Set Topology

/-! ### $\omega$-$m$-Star-Convexity and Bridges to Convexity -/

section Definitions

variable {E F : Type*}

/-- Domain closure condition for `m`-star-convexity on `C : Set E`: every `m`-star combination
`(1 - t) • x + (t * m) • y` with `x, y ∈ C` and `0 < t < 1` lies in `C`. -/
def MStarClosed [AddCommMonoid E] [SMul ℝ E] (m : ℝ) (C : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → (1 - t) • x + (t * m) • y ∈ C

theorem mStarClosed_def [AddCommMonoid E] [SMul ℝ E] (m : ℝ) (C : Set E) :
    MStarClosed m C =
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        (1 - t) • x + (t * m) • y ∈ C := by
  rfl

@[simp]
theorem mStarClosed_iff [AddCommMonoid E] [SMul ℝ E] (m : ℝ) (C : Set E) :
    MStarClosed m C ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        (1 - t) • x + (t * m) • y ∈ C :=
  Iff.rfl

/-- Convex sets containing `0` are `m`-star-closed for all `m ∈ [0, 1]`. -/
theorem MStarClosed.of_convex_zero_mem [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) (h0 : (0 : E) ∈ C) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    MStarClosed m C := by
  intro x hx y hy t ht0 ht1
  have hmy : m • y ∈ C := by
    have hsm := hC h0 hy (sub_nonneg.mpr hm1) hm0 (sub_add_cancel 1 m)
    simpa using hsm
  have hcomb := hC hx hmy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  simpa [smul_smul] using hcomb

/-- Convex sets invariant under `m`-scaling are `m`-star-closed. -/
theorem MStarClosed.of_smul_mem [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {m : ℝ} (hsmul : ∀ ⦃y⦄, y ∈ C → m • y ∈ C) :
    MStarClosed m C := by
  intro x hx y hy t ht0 ht1
  have hcomb := hC hx (hsmul hy) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  simpa [smul_smul] using hcomb

/-- A `1`-star-closed set is convex. -/
theorem MStarClosed.convex_one [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hC : MStarClosed 1 C) : Convex ℝ C := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  have ha1 : a < 1 := by linarith
  obtain rfl : a = 1 - b := by linarith
  simpa [mul_one] using hC hx hy hb (by linarith)

/-- `MStarClosed 1 C` is equivalent to convexity of `C`. -/
theorem mStarClosed_one_iff_convex [AddCommMonoid E] [Module ℝ E] {C : Set E} :
    MStarClosed 1 C ↔ Convex ℝ C :=
  ⟨MStarClosed.convex_one, fun hC ↦ MStarClosed.of_smul_mem hC fun y hy ↦ by simpa using hy⟩

/-- Perturbed $m$-star-convexity ($\omega$-$m$-star-convexity): `C` is closed under `m`-star
combinations and `Φ ((1 - t) • x + (t * m) • y) ≤ (1 - t) • Φ x + (t * m) • Φ y -
(t * (1 - t) * m) • ω ‖x - y‖` for all `x, y ∈ C` and `t ∈ (0, 1)`. -/
def OmegaMStarConvexOn [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) : Prop :=
  MStarClosed m C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      Φ ((1 - t) • x + (t * m) • y) ≤
        (1 - t) • Φ x + (t * m) • Φ y - (t * (1 - t) * m) • ω ‖x - y‖

theorem omegaMStarConvexOn_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) :
    OmegaMStarConvexOn C m ω Φ =
      (MStarClosed m C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          Φ ((1 - t) • x + (t * m) • y) ≤
            (1 - t) • Φ x + (t * m) • Φ y - (t * (1 - t) * m) • ω ‖x - y‖) := by
  rfl

@[simp]
theorem omegaMStarConvexOn_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) :
    OmegaMStarConvexOn C m ω Φ ↔
      (MStarClosed m C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          Φ ((1 - t) • x + (t * m) • y) ≤
            (1 - t) • Φ x + (t * m) • Φ y - (t * (1 - t) * m) • ω ‖x - y‖) :=
  Iff.rfl

/-- Domain closure extracted from `OmegaMStarConvexOn`. -/
theorem OmegaMStarConvexOn.mStarClosed [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F} (hΦ : OmegaMStarConvexOn C m ω Φ) :
    MStarClosed m C :=
  hΦ.1

/-- Defining pointwise inequality extracted from `OmegaMStarConvexOn`. -/
theorem OmegaMStarConvexOn.ineq [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F} (hΦ : OmegaMStarConvexOn C m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Φ ((1 - t) • x + (t * m) • y) ≤
      (1 - t) • Φ x + (t * m) • Φ y - (t * (1 - t) * m) • ω ‖x - y‖ :=
  hΦ.2 hx hy ht0 ht1

/-- $\omega$-$m$-star-concavity on `C`: the reversed inequality of `OmegaMStarConvexOn`. -/
def OmegaMStarConcaveOn [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) : Prop :=
  MStarClosed m C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      (1 - t) • Φ x + (t * m) • Φ y + (t * (1 - t) * m) • ω ‖x - y‖ ≤
        Φ ((1 - t) • x + (t * m) • y)

@[simp]
theorem omegaMStarConcaveOn_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) :
    OmegaMStarConcaveOn C m ω Φ ↔
      (MStarClosed m C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          (1 - t) • Φ x + (t * m) • Φ y + (t * (1 - t) * m) • ω ‖x - y‖ ≤
            Φ ((1 - t) • x + (t * m) • y)) :=
  Iff.rfl

/-- Negation swaps $\omega$-$m$-star-convexity and $\omega$-$m$-star-concavity. -/
theorem omegaMStarConvexOn_neg_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) :
    OmegaMStarConvexOn C m ω (-Φ) ↔ OmegaMStarConcaveOn C m ω Φ := by
  simp only [omegaMStarConvexOn_iff, omegaMStarConcaveOn_iff, Pi.neg_apply, smul_neg]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx y hy t ht0 ht1
    have hxy := neg_le_neg (h hx hy ht0 ht1)
    have hL : -(-Φ ((1 - t) • x + (t * m) • y)) = Φ ((1 - t) • x + (t * m) • y) := neg_neg _
    have hR : -(-((1 - t) • Φ x) + -((t * m) • Φ y) - (t * (1 - t) * m) • ω ‖x - y‖) =
        (1 - t) • Φ x + (t * m) • Φ y + (t * (1 - t) * m) • ω ‖x - y‖ := by
      abel
    exact hR.symm.le.trans (hxy.trans_eq hL)
  · intro h x hx y hy t ht0 ht1
    have hxy := h hx hy ht0 ht1
    rw [← neg_le_neg_iff, neg_add, neg_add] at hxy
    simpa [sub_eq_add_neg, add_assoc] using hxy

/-- Negation swaps $\omega$-$m$-star-concavity and $\omega$-$m$-star-convexity. -/
theorem omegaMStarConcaveOn_neg_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) :
    OmegaMStarConcaveOn C m ω (-Φ) ↔ OmegaMStarConvexOn C m ω Φ := by
  simpa using (omegaMStarConvexOn_neg_iff C m ω (-Φ)).symm

/-- $m$-star-convexity (`\omega = 0`). -/
def MStarConvexOn [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (Φ : E → F) : Prop :=
  OmegaMStarConvexOn C m 0 Φ

theorem mStarConvexOn_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (Φ : E → F) :
    MStarConvexOn C m Φ = OmegaMStarConvexOn C m 0 Φ := by
  rfl

@[simp]
theorem mStarConvexOn_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (Φ : E → F) :
    MStarConvexOn C m Φ ↔
      (MStarClosed m C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          Φ ((1 - t) • x + (t * m) • y) ≤ (1 - t) • Φ x + (t * m) • Φ y) := by
  simp [MStarConvexOn]

/-- $m$-star-concavity (`\omega = 0`). -/
def MStarConcaveOn [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (Φ : E → F) : Prop :=
  OmegaMStarConcaveOn C m 0 Φ

@[simp]
theorem mStarConcaveOn_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (Φ : E → F) :
    MStarConcaveOn C m Φ ↔
      (MStarClosed m C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          (1 - t) • Φ x + (t * m) • Φ y ≤ Φ ((1 - t) • x + (t * m) • y)) := by
  simp [MStarConcaveOn]

/-- Uniform $m$-star-convexity: $\omega$-$m$-star-convexity with modulus satisfying
$\omega(0) = 0$ and $\omega(r) > 0$ for all $r > 0$. -/
def UniformMStarConvexOn [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) : Prop :=
  OmegaMStarConvexOn C m ω Φ ∧ ω 0 = 0 ∧ ∀ ⦃r : ℝ⦄, 0 < r → 0 < ω r

@[simp]
theorem uniformMStarConvexOn_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) :
    UniformMStarConvexOn C m ω Φ ↔
      OmegaMStarConvexOn C m ω Φ ∧ ω 0 = 0 ∧ ∀ ⦃r : ℝ⦄, 0 < r → 0 < ω r :=
  Iff.rfl

/-- A uniformly $m$-star-convex map satisfies the strict $m$-star-convexity inequality whenever
`x ≠ y`, `m > 0`, and `t ∈ (0, 1)`. -/
theorem UniformMStarConvexOn.lt_of_ne [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F]
    [PosSMulStrictMono ℝ F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F}
    (hΦ : UniformMStarConvexOn C m ω Φ) (hm : 0 < m)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Φ ((1 - t) • x + (t * m) • y) < (1 - t) • Φ x + (t * m) • Φ y := by
  have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
  have hc : 0 < t * (1 - t) * m := mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hm
  have hpos : 0 < (t * (1 - t) * m) • ω ‖x - y‖ := smul_pos hc (hΦ.2.2 hnorm)
  exact (hΦ.1.2 hx hy ht0 ht1).trans_lt (sub_lt_self _ hpos)

/-- Uniform $m$-star-concavity. -/
def UniformMStarConcaveOn [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (C : Set E) (m : ℝ) (ω : ℝ → F) (Φ : E → F) : Prop :=
  OmegaMStarConcaveOn C m ω Φ ∧ ω 0 = 0 ∧ ∀ ⦃r : ℝ⦄, 0 < r → 0 < ω r

/-- A uniformly $m$-star-concave map satisfies the strict $m$-star-concavity inequality whenever
`x ≠ y`, `m > 0`, and `t ∈ (0, 1)`. -/
theorem UniformMStarConcaveOn.lt_of_ne [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F]
    [PosSMulStrictMono ℝ F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F}
    (hΦ : UniformMStarConcaveOn C m ω Φ) (hm : 0 < m)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • Φ x + (t * m) • Φ y < Φ ((1 - t) • x + (t * m) • y) := by
  have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
  have hc : 0 < t * (1 - t) * m := mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hm
  have hpos : 0 < (t * (1 - t) * m) • ω ‖x - y‖ := smul_pos hc (hΦ.2.2 hnorm)
  exact (hΦ.1.2 hx hy ht0 ht1).trans_lt' (lt_add_of_pos_right _ hpos)

end Definitions

/-! ### Bridges to Convexity and Closure Properties -/

section BridgesAndClosure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `m = 1`, $\omega$-$m$-star-convexity coincides with Mathlib's `UniformConvexOn`. -/
theorem omegaMStarConvexOn_one_iff_uniformConvexOn {C : Set E} {ω : ℝ → ℝ} {Φ : E → ℝ} :
    OmegaMStarConvexOn C 1 ω Φ ↔ UniformConvexOn C ω Φ := by
  constructor
  · rintro ⟨hC, hineq⟩
    refine ⟨hC.convex_one, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · obtain rfl : a = 1 := by linarith
        simp
      · have hb1 : b < 1 := by linarith
        obtain rfl : a = 1 - b := by linarith
        simpa [smul_eq_mul, mul_one, mul_comm b (1 - b)] using hineq hx hy hb0 hb1
  · rintro ⟨hC, hineq⟩
    refine ⟨mStarClosed_one_iff_convex.mpr hC, fun x hx y hy t ht0 ht1 ↦ ?_⟩
    have h := hineq hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simpa [smul_eq_mul, mul_one, mul_comm (1 - t) t] using h

/-- For `m = 1`, scalar $m$-star-convexity coincides with `ConvexOn ℝ`. -/
theorem mStarConvexOn_one_iff_convexOn {C : Set E} {Φ : E → ℝ} :
    MStarConvexOn C 1 Φ ↔ ConvexOn ℝ C Φ := by
  rw [mStarConvexOn_def, omegaMStarConvexOn_one_iff_uniformConvexOn, uniformConvexOn_zero]

/-- For `m = 1`, $\omega$-$m$-star-concavity coincides with Mathlib's `UniformConcaveOn`. -/
theorem omegaMStarConcaveOn_one_iff_uniformConcaveOn {C : Set E} {ω : ℝ → ℝ} {Φ : E → ℝ} :
    OmegaMStarConcaveOn C 1 ω Φ ↔ UniformConcaveOn C ω Φ := by
  rw [← omegaMStarConvexOn_neg_iff, omegaMStarConvexOn_one_iff_uniformConvexOn]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- For `m = 1`, scalar $m$-star-concavity coincides with `ConcaveOn ℝ`. -/
theorem mStarConcaveOn_one_iff_concaveOn {C : Set E} {Φ : E → ℝ} :
    MStarConcaveOn C 1 Φ ↔ ConcaveOn ℝ C Φ := by
  rw [MStarConcaveOn, ← omegaMStarConvexOn_neg_iff]
  change OmegaMStarConvexOn C 1 0 (-Φ) ↔ _
  rw [omegaMStarConvexOn_one_iff_uniformConvexOn, uniformConvexOn_zero]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- For `m = 1`, vector-valued $m$-star-convexity coincides with `ConvexOn ℝ`. -/
theorem mStarConvexOn_one_iff_convexOn_vec [AddCommGroup F] [PartialOrder F]
    [Module ℝ F] {C : Set E} {Φ : E → F} :
    MStarConvexOn C 1 Φ ↔ ConvexOn ℝ C Φ := by
  constructor
  · rintro ⟨hC, hineq⟩
    refine ⟨hC.convex_one, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · obtain rfl : a = 1 := by linarith
        simp
      · have hb1 : b < 1 := by linarith
        obtain rfl : a = 1 - b := by linarith
        simpa [mul_one] using hineq hx hy hb0 hb1
  · rintro ⟨hC, hineq⟩
    refine ⟨mStarClosed_one_iff_convex.mpr hC, fun x hx y hy t ht0 ht1 ↦ ?_⟩
    simpa [mul_one] using hineq hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)

/-- If `Φ : E → F` is convex on `C`, `0 ∈ C`, and `Φ 0 ≤ 0`, then `Φ` is `m`-star-convex on `C`
for every `m ∈ [0, 1]`. -/
theorem mStarConvexOn_of_convexOn_zero_nonpos [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {C : Set E} {Φ : E → F} (hΦ : ConvexOn ℝ C Φ) (h0C : (0 : E) ∈ C) (h0Φ : Φ 0 ≤ 0)
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    MStarConvexOn C m Φ := by
  rw [mStarConvexOn_iff]
  refine ⟨MStarClosed.of_convex_zero_mem hΦ.1 h0C hm0 hm1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have hcomb : (1 - t) • x + (t * m) • y = (1 - t) • x + t • (m • y + (1 - m) • (0 : E)) := by
    simp [smul_smul]
  have hm_mem : m • y + (1 - m) • (0 : E) ∈ C :=
    hΦ.1 hy h0C hm0 (sub_nonneg.mpr hm1) (add_sub_cancel m 1)
  have h1 := hΦ.2 hx hm_mem (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  have h2 := hΦ.2 hy h0C hm0 (sub_nonneg.mpr hm1) (add_sub_cancel m 1)
  have h3 : (1 - t) • Φ x + t • Φ (m • y + (1 - m) • (0 : E)) ≤
      (1 - t) • Φ x + t • (m • Φ y + (1 - m) • Φ 0) :=
    add_le_add (le_refl _) (smul_le_smul_of_nonneg_left h2 ht0.le)
  have h4 : t • ((1 - m) • Φ 0) ≤ 0 :=
    smul_nonpos_of_nonneg_of_nonpos ht0.le
      (smul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm1) h0Φ)
  have h5 : (1 - t) • Φ x + t • (m • Φ y + (1 - m) • Φ 0) =
      (1 - t) • Φ x + (t * m) • Φ y + t • ((1 - m) • Φ 0) := by
    simp only [smul_add, smul_smul]; abel
  rw [← hcomb] at h1
  exact h1.trans (h3.trans (h5.le.trans (add_le_of_nonpos_right h4)))

/-- Every $\omega$-$m$-star-convex function with `m ≥ 0` and nonnegative `ω` is `m`-star-convex. -/
theorem OmegaMStarConvexOn.mStarConvexOn_of_nonneg [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F}
    (hΦ : OmegaMStarConvexOn C m ω Φ) (hm : 0 ≤ m) (hω : ∀ ⦃r : ℝ⦄, 0 ≤ r → 0 ≤ ω r) :
    MStarConvexOn C m Φ := by
  rw [mStarConvexOn_iff]
  refine ⟨hΦ.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have hc : 0 ≤ t * (1 - t) * m := mul_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr ht1.le)) hm
  have hnn : 0 ≤ (t * (1 - t) * m) • ω ‖x - y‖ :=
    smul_nonneg hc (hω (norm_nonneg (x - y)))
  exact (hΦ.2 hx hy ht0 ht1).trans (sub_le_self _ hnn)

/-- Nonnegative scalar multiplication scales the modulus of $\omega$-$m$-star-convexity. -/
theorem OmegaMStarConvexOn.const_smul [AddCommGroup F] [PartialOrder F]
    [Module ℝ F] [PosSMulMono ℝ F]
    {C : Set E} {m α : ℝ} {ω : ℝ → F} {Φ : E → F}
    (hα : 0 ≤ α) (hΦ : OmegaMStarConvexOn C m ω Φ) :
    OmegaMStarConvexOn C m (fun r ↦ α • ω r) (fun x ↦ α • Φ x) := by
  refine ⟨hΦ.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have h := smul_le_smul_of_nonneg_left (hΦ.2 hx hy ht0 ht1) hα
  simpa [smul_sub, smul_add, smul_smul, mul_comm α] using h

/-- Addition of $\omega_1$- and $\omega_2$-$m$-star-convex maps is
$(\omega_1 + \omega_2)$-$m$-star-convex. -/
theorem OmegaMStarConvexOn.add [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F]
    {C : Set E} {m : ℝ} {ω₁ ω₂ : ℝ → F} {Φ Ψ : E → F}
    (hΦ : OmegaMStarConvexOn C m ω₁ Φ) (hΨ : OmegaMStarConvexOn C m ω₂ Ψ) :
    OmegaMStarConvexOn C m (ω₁ + ω₂) (Φ + Ψ) := by
  refine ⟨hΦ.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have h := add_le_add (hΦ.2 hx hy ht0 ht1) (hΨ.2 hx hy ht0 ht1)
  have hrew :
      ((1 - t) • Φ x + (t * m) • Φ y - (t * (1 - t) * m) • ω₁ ‖x - y‖) +
        ((1 - t) • Ψ x + (t * m) • Ψ y - (t * (1 - t) * m) • ω₂ ‖x - y‖) =
      (1 - t) • (Φ x + Ψ x) + (t * m) • (Φ y + Ψ y) -
        (t * (1 - t) * m) • (ω₁ ‖x - y‖ + ω₂ ‖x - y‖) := by
    simp only [smul_add]; abel
  exact h.trans_eq hrew

/-- Nonnegative linear combination `α • Φ + β • Ψ` is `((α + β) • ω)`-$m$-star-convex. -/
theorem OmegaMStarConvexOn.add_const_smul [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {C : Set E} {m α β : ℝ} {ω : ℝ → F} {Φ Ψ : E → F}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hΦ : OmegaMStarConvexOn C m ω Φ) (hΨ : OmegaMStarConvexOn C m ω Ψ) :
    OmegaMStarConvexOn C m (fun r ↦ (α + β) • ω r) (fun x ↦ α • Φ x + β • Ψ x) := by
  have h := (hΦ.const_smul hα).add (hΨ.const_smul hβ)
  have hω : (fun r ↦ α • ω r) + (fun r ↦ β • ω r) = fun r ↦ (α + β) • ω r :=
    funext fun r ↦ (add_smul α β (ω r)).symm
  rwa [hω] at h

/-- When `m ≥ 0`, `ω ≥ 0` on `[0, ∞)`, and `α + β ≥ 1` with `α, β ≥ 0`, `α • Φ + β • Ψ` retains
the same modulus `ω`. -/
theorem OmegaMStarConvexOn.add_const_smul_of_one_le [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {C : Set E} {m α β : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 1 ≤ α + β)
    {ω : ℝ → F} (hω : ∀ ⦃r : ℝ⦄, 0 ≤ r → 0 ≤ ω r) {Φ Ψ : E → F}
    (hΦ : OmegaMStarConvexOn C m ω Φ) (hΨ : OmegaMStarConvexOn C m ω Ψ) :
    OmegaMStarConvexOn C m ω (fun x ↦ α • Φ x + β • Ψ x) := by
  have h := hΦ.add_const_smul hα hβ hΨ
  refine ⟨h.1, fun x hx y hy t ht0 ht1 ↦ (h.2 hx hy ht0 ht1).trans (sub_le_sub_left ?_ _)⟩
  have hc : 0 ≤ t * (1 - t) * m := mul_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr ht1.le)) hm
  have hdiff : 0 ≤ (α + β - 1) • ω ‖x - y‖ :=
    smul_nonneg (sub_nonneg.mpr hsum) (hω (norm_nonneg _))
  have hle : ω ‖x - y‖ ≤ (α + β) • ω ‖x - y‖ := by
    have hrew : (α + β) • ω ‖x - y‖ = ω ‖x - y‖ + (α + β - 1) • ω ‖x - y‖ := by
      rw [sub_smul, one_smul]; abel
    rw [hrew]
    exact le_add_of_nonneg_right hdiff
  exact smul_le_smul_of_nonneg_left hle hc

/-- When `α + β < 1`, scaling can shrink the modulus strictly: `x ↦ x^2` is `r^2`-`1`-star-convex
on `ℝ`, whereas `x ↦ (1 / 2) * x^2` fails `r^2`-`1`-star-convexity. -/
theorem not_omegaMStarConvexOn_half_sq :
    OmegaMStarConvexOn (univ : Set ℝ) 1 (fun r ↦ r ^ 2) (fun x ↦ x ^ 2) ∧
      ¬ OmegaMStarConvexOn (univ : Set ℝ) 1 (fun r ↦ r ^ 2) (fun x ↦ (1 / 2 : ℝ) * x ^ 2) := by
  refine ⟨⟨mStarClosed_one_iff_convex.mpr convex_univ, fun x _ y _ t ht0 ht1 ↦ ?_⟩, fun h ↦ ?_⟩
  · have hid : ((1 - t) * x + t * 1 * y) ^ 2 =
        (1 - t) * x ^ 2 + (t * 1) * y ^ 2 - (t * (1 - t) * 1) * ‖x - y‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]; ring
    simpa [smul_eq_mul] using hid.le
  · have h01 := h.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num [smul_eq_mul] at h01

/-- Pointwise supremum preserves $\omega$-$m$-star-convexity when `m ≥ 0`. -/
theorem OmegaMStarConvexOn.sup [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {C : Set E} {m : ℝ} (hm : 0 ≤ m) {ω : ℝ → F} {Φ Ψ : E → F}
    (hΦ : OmegaMStarConvexOn C m ω Φ) (hΨ : OmegaMStarConvexOn C m ω Ψ) :
    OmegaMStarConvexOn C m ω (Φ ⊔ Ψ) := by
  refine ⟨hΦ.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have htm : 0 ≤ t * m := mul_nonneg ht0.le hm
  refine sup_le ?_ ?_
  · refine (hΦ.2 hx hy ht0 ht1).trans (sub_le_sub_right ?_ _)
    exact add_le_add (smul_le_smul_of_nonneg_left le_sup_left h1t)
      (smul_le_smul_of_nonneg_left le_sup_left htm)
  · refine (hΨ.2 hx hy ht0 ht1).trans (sub_le_sub_right ?_ _)
    exact add_le_add (smul_le_smul_of_nonneg_left le_sup_right h1t)
      (smul_le_smul_of_nonneg_left le_sup_right htm)

/-- Product sum `(x, y) ↦ Φ x + Ψ y` preserves `m`-star-convexity on `C₁ ×ˢ C₂`. -/
theorem MStarConvexOn.prod_add {C₁ C₂ : Set E} {m : ℝ} {Φ Ψ : E → ℝ}
    (hΦ : MStarConvexOn C₁ m Φ) (hΨ : MStarConvexOn C₂ m Ψ) :
    MStarConvexOn (C₁ ×ˢ C₂) m (fun p ↦ Φ p.1 + Ψ p.2) := by
  rw [mStarConvexOn_iff] at hΦ hΨ ⊢
  refine ⟨fun x hx y hy t ht0 ht1 ↦
      ⟨hΦ.1 hx.1 hy.1 ht0 ht1, hΨ.1 hx.2 hy.2 ht0 ht1⟩, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have h1 := hΦ.2 hx.1 hy.1 ht0 ht1
  have h2 := hΨ.2 hx.2 hy.2 ht0 ht1
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Product sum `(x, y) ↦ Φ x + Ψ y` preserves $\omega$-$m$-star-convexity on `C₁ ×ˢ C₂` under the
product `max` norm when `m ≥ 0` and `ω ≥ 0` on `[0, ∞)`. -/
theorem OmegaMStarConvexOn.prod_add {C₁ C₂ : Set E} {m : ℝ} (hm : 0 ≤ m) {ω : ℝ → ℝ}
    (hω_nn : ∀ ⦃r : ℝ⦄, 0 ≤ r → 0 ≤ ω r)
    {Φ Ψ : E → ℝ} (hΦ : OmegaMStarConvexOn C₁ m ω Φ) (hΨ : OmegaMStarConvexOn C₂ m ω Ψ) :
    OmegaMStarConvexOn (C₁ ×ˢ C₂) m ω (fun p ↦ Φ p.1 + Ψ p.2) := by
  refine ⟨fun x hx y hy t ht0 ht1 ↦
      ⟨hΦ.1 hx.1 hy.1 ht0 ht1, hΨ.1 hx.2 hy.2 ht0 ht1⟩, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have h1 := hΦ.2 hx.1 hy.1 ht0 ht1
  have h2 := hΨ.2 hx.2 hy.2 ht0 ht1
  have hnorm : ‖x - y‖ = max ‖x.1 - y.1‖ ‖x.2 - y.2‖ := Prod.norm_def (x - y)
  have hω_le : ω ‖x - y‖ ≤ ω ‖x.1 - y.1‖ + ω ‖x.2 - y.2‖ := by
    rw [hnorm]
    rcases le_total ‖x.1 - y.1‖ ‖x.2 - y.2‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (hω_nn (norm_nonneg _))
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (hω_nn (norm_nonneg _))
  have hc : 0 ≤ t * (1 - t) * m := mul_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr ht1.le)) hm
  have hmul : (t * (1 - t) * m) * ω ‖x - y‖ ≤
      (t * (1 - t) * m) * (ω ‖x.1 - y.1‖ + ω ‖x.2 - y.2‖) :=
    mul_le_mul_of_nonneg_left hω_le hc
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Counterexample showing nonnegativity of `ω` is required in `OmegaMStarConvexOn.prod_add`: on
`ℝ` with `m = 1` and signed modulus `ω(r) = -r ^ 2`, `Φ(x) = -x ^ 2` satisfies
`OmegaMStarConvexOn univ 1 ω Φ`, yet `(x, y) ↦ Φ x + Φ y` fails `OmegaMStarConvexOn` on
`univ ×ˢ univ` under the product `max` norm (witnessed at `(0, 0)`, `(1, 1)`, `t = 1/2`). -/
theorem not_omegaMStarConvexOn_prod_add_neg_sq :
    let ω : ℝ → ℝ := fun r ↦ -(r ^ 2)
    let Φ : ℝ → ℝ := fun x ↦ -(x ^ 2)
    OmegaMStarConvexOn (univ : Set ℝ) 1 ω Φ ∧
      ¬ OmegaMStarConvexOn ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) 1 ω (fun p ↦ Φ p.1 + Φ p.2) := by
  dsimp only
  refine ⟨⟨mStarClosed_one_iff_convex.mpr convex_univ, fun x _ y _ t _ _ ↦ ?_⟩, fun h ↦ ?_⟩
  · have hid : -(((1 - t) * x + t * 1 * y) ^ 2) =
        (1 - t) * (-(x ^ 2)) + (t * 1) * (-(y ^ 2)) - (t * (1 - t) * 1) * (-(‖x - y‖ ^ 2)) := by
      rw [Real.norm_eq_abs, sq_abs]; ring
    simpa [smul_eq_mul] using hid.le
  · have hineq := h.2 (x := ((0 : ℝ), (0 : ℝ))) ⟨mem_univ 0, mem_univ 0⟩
      (y := ((1 : ℝ), (1 : ℝ))) ⟨mem_univ 1, mem_univ 1⟩
      (t := 1 / 2) (by norm_num) (by norm_num)
    have hnorm : ‖(((0 : ℝ), (0 : ℝ)) - ((1 : ℝ), (1 : ℝ)))‖ = 1 := by
      rw [Prod.norm_def]
      norm_num
    rw [hnorm] at hineq
    norm_num [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hineq

/-- Pointwise limit preserves $\omega$-$m$-star-convexity when the target order is closed. -/
theorem omegaMStarConvexOn_of_tendsto [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
    [OrderClosedTopology F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φseq : ℕ → E → F} {Φ : E → F}
    (hΦn : ∀ n : ℕ, OmegaMStarConvexOn C m ω (Φseq n))
    (htend : ∀ x ∈ C, Tendsto (fun n ↦ Φseq n x) atTop (𝓝 (Φ x))) :
    OmegaMStarConvexOn C m ω Φ := by
  have hC : MStarClosed m C := (hΦn 0).1
  refine ⟨hC, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have hL : Tendsto (fun n ↦ Φseq n ((1 - t) • x + (t * m) • y)) atTop
      (𝓝 (Φ ((1 - t) • x + (t * m) • y))) :=
    htend _ (hC hx hy ht0 ht1)
  have hR : Tendsto
      (fun n ↦ (1 - t) • Φseq n x + (t * m) • Φseq n y - (t * (1 - t) * m) • ω ‖x - y‖)
      atTop (𝓝 ((1 - t) • Φ x + (t * m) • Φ y - (t * (1 - t) * m) • ω ‖x - y‖)) :=
    ((tendsto_const_nhds.smul (htend x hx)).add
      (tendsto_const_nhds.smul (htend y hy))).sub tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ (hΦn n).2 hx hy ht0 ht1)

end BridgesAndClosure

/-! ### Mocanu's $(16/17)$-Star-Convex Polynomial Example -/

section MocanuExample

/-- Mocanu's non-convex `(16/17)`-star-convex polynomial `f(x) = x^4 - 5x^3 + 9x^2 - 5x`. -/
def mocanuPoly (x : ℝ) : ℝ := x ^ 4 - 5 * x ^ 3 + 9 * x ^ 2 - 5 * x

@[simp]
theorem mocanuPoly_apply (x : ℝ) : mocanuPoly x = x ^ 4 - 5 * x ^ 3 + 9 * x ^ 2 - 5 * x := by
  rfl

private noncomputable def mocanuSos0 (a0 a1 a2 a3 a4 a5 : ℝ) : ℝ :=
  (3263 * a0 / 16 - 110 * a1 - 7 * a2 / 16 - 125 * a3 / 8 + 67 * a4 / 16 + 21 * a5 / 4)^2 +
  (247 * a1 / 8 + 47 * a2 / 8 + 7 * a3 / 8 + 29 * a4 / 16 - 55 * a5 / 8)^2 +
  (105 * a2 / 4 - 77 * a3 / 16 - 27 * a4 / 2 - 79 * a5 / 16)^2 +
  (401 * a3 / 16 - 111 * a4 / 16 - 7 * a5 / 8)^2 +
  (109 * a4 / 8 - 201 * a5 / 8)^2 +
  (155 * a5 / 16)^2 +
  (437 / 256) * (a0)^2 +
  (55 / 8) * (a0 - a1)^2 +
  (921 / 256) * (a0 + a2)^2 +
  (381 / 128) * (a0 - a3)^2 +
  (1155 / 256) * (a0 + a4)^2 +
  (373 / 64) * (a0 + a5)^2 +
  (389 / 128) * (a1)^2 +
  (65 / 64) * (a1 - a2)^2 +
  (95 / 64) * (a1 + a3)^2 +
  (267 / 128) * (a1 - a4)^2 +
  (271 / 64) * (a1 - a5)^2 +
  (1973 / 256) * (a2)^2 +
  (99 / 128) * (a2 - a3)^2 +
  (47 / 256) * (a2 + a4)^2 +
  (29 / 64) * (a2 - a5)^2 +
  (277 / 32) * (a3)^2 +
  (1 / 256) * (a3 - a4)^2 +
  (41 / 256) * (a3 - a5)^2 +
  (323 / 64) * (a4)^2 +
  (69 / 64) * (a4 + a5)^2 +
  (361 / 256) * (a5)^2

private noncomputable def mocanuSos1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ) : ℝ :=
  (443903 * b0 / 512 - 208871 * b1 / 256 - 123307 * b2 / 512 - 98689 * b3 / 512 +
      203445 * b4 / 512 + 443687 * b5 / 512 - 417787 * b6 / 512 - 492929 * b7 / 1024 +
      129505 * b8 / 512)^2 +
  (371167 * b1 / 1024 - 85431 * b2 / 1024 + 146349 * b3 / 1024 - 8115 * b4 / 32 - 229 * b5 / 256
      + 175313 * b6 / 1024 - 29003 * b7 / 256 + 102183 * b8 / 512)^2 +
  (139493 * b2 / 1024 - 32415 * b3 / 128 + 94647 * b4 / 1024 - 79 * b5 / 128 + 14987 * b6 / 512
      - 307 * b7 / 128 - 9007 * b8 / 1024)^2 +
  (56053 * b3 / 1024 - 20851 * b4 / 512 - 351 * b5 / 64 - 3917 * b6 / 512 + 34089 * b7 / 1024 -
      74763 * b8 / 1024)^2 +
  (6855 * b4 / 128 - 41 * b5 / 16 - 39467 * b6 / 1024 - 16111 * b7 / 512 + 6989 * b8 / 64)^2 +
  (26971 * b5 / 1024 - 12571 * b6 / 1024 - 8887 * b7 / 512 + 4039 * b8 / 512)^2 +
  (101195 * b6 / 1024 - 1389 * b7 / 32 + 59211 * b8 / 1024)^2 +
  (10595 * b7 / 256 - 6733 * b8 / 64)^2 +
  (5623 * b8 / 1024)^2 +
  (1687649 / 1572864) * (b0)^2 +
  (83431 / 131072) * (b0 - b1)^2 +
  (24661 / 262144) * (b0 + b2)^2 +
  (50303 / 262144) * (b0 + b3)^2 +
  (7349 / 262144) * (b0 + b4)^2 +
  (105255 / 262144) * (b0 + b5)^2 +
  (138747 / 262144) * (b0 - b6)^2 +
  (79999 / 524288) * (b0 + b7)^2 +
  (220067 / 786432) * (b0 + b8)^2 +
  (767821 / 786432) * (b1)^2 +
  (85761 / 1048576) * (b1 + b2)^2 +
  (33771 / 1048576) * (b1 - b3)^2 +
  (3065 / 131072) * (b1 - b4)^2 +
  (167203 / 262144) * (b1 - b5)^2 +
  (588041 / 1048576) * (b1 + b6)^2 +
  (9847 / 131072) * (b1 + b7)^2 +
  (715159 / 1572864) * (b1 - b8)^2 +
  (2008587 / 1048576) * (b2)^2 +
  (111913 / 1048576) * (b2 - b3)^2 +
  (6217 / 1048576) * (b2 + b4)^2 +
  (3147 / 16384) * (b2 + b5)^2 +
  (2837 / 1048576) * (b2 + b6)^2 +
  (121577 / 524288) * (b2 - b7)^2 +
  (139769 / 1048576) * (b2 + b8)^2 +
  (2054067 / 1048576) * (b3)^2 +
  (53133 / 524288) * (b3 + b4)^2 +
  (17923 / 196608) * (b3 + b5)^2 +
  (428645 / 3145728) * (b3 - b6)^2 +
  (241859 / 1048576) * (b3 - b7)^2 +
  (19507 / 1048576) * (b3 - b8)^2 +
  (6861181 / 3145728) * (b4)^2 +
  (49093 / 786432) * (b4 + b5)^2 +
  (29227 / 1572864) * (b4 - b6)^2 +
  (55133 / 393216) * (b4 + b7)^2 +
  (527209 / 3145728) * (b4 + b8)^2 +
  (1462205 / 1572864) * (b5)^2 +
  (491631 / 1048576) * (b5 - b6)^2 +
  (31829 / 131072) * (b5 + b7)^2 +
  (78741 / 524288) * (b5 + b8)^2 +
  (4536167 / 3145728) * (b6)^2 +
  (10197 / 262144) * (b6 - b7)^2 +
  (335333 / 1048576) * (b6 - b8)^2 +
  (2028157 / 1572864) * (b7)^2 +
  (93449 / 1048576) * (b7 + b8)^2 +
  (3942721 / 3145728) * (b8)^2

private lemma mocanuSos0_nonneg (a0 a1 a2 a3 a4 a5 : ℝ) :
    0 ≤ mocanuSos0 a0 a1 a2 a3 a4 a5 := by
  unfold mocanuSos0
  positivity

private lemma mocanuSos1_nonneg (b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ) :
    0 ≤ mocanuSos1 b0 b1 b2 b3 b4 b5 b6 b7 b8 := by
  unfold mocanuSos1
  positivity

/-- Polynomial `(16/17)`-star-convexity identity for `mocanuPoly` over all `x y t : ℝ`. -/
theorem mocanuPoly_starConvex_ineq (x y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mocanuPoly ((1 - t) * x + t * (16 / 17) * y) ≤
      (1 - t) * mocanuPoly x + t * (16 / 17) * mocanuPoly y := by
  have hdiff :
      83521 * ((1 - t) * mocanuPoly x + t * (16 / 17) * mocanuPoly y -
        mocanuPoly ((1 - t) * x + t * (16 / 17) * y)) =
      t ^ 2 * mocanuSos0 (t * y) (t * y ^ 2)
        ((1 - t) * (x - 8 / 3 * y ^ 2)) ((1 - t) * (y - 4 / 3 * y ^ 2))
        ((1 - t) * (x ^ 2 - 4 * y ^ 2)) ((1 - t) * (x * y - 2 * y ^ 2)) +
      t * (1 - t) * mocanuSos1 (t * x) (t * y) (t * x ^ 2) (t * (x * y)) (t * y ^ 2)
        ((1 - t) * (x - 8 / 3 * y ^ 2)) ((1 - t) * (y - 4 / 3 * y ^ 2))
        ((1 - t) * (x ^ 2 - 4 * y ^ 2)) ((1 - t) * (x * y - 2 * y ^ 2)) := by
    simp only [mocanuPoly, mocanuSos0, mocanuSos1]
    ring
  have hnonneg :
      0 ≤ t ^ 2 * mocanuSos0 (t * y) (t * y ^ 2)
        ((1 - t) * (x - 8 / 3 * y ^ 2)) ((1 - t) * (y - 4 / 3 * y ^ 2))
        ((1 - t) * (x ^ 2 - 4 * y ^ 2)) ((1 - t) * (x * y - 2 * y ^ 2)) +
      t * (1 - t) * mocanuSos1 (t * x) (t * y) (t * x ^ 2) (t * (x * y)) (t * y ^ 2)
        ((1 - t) * (x - 8 / 3 * y ^ 2)) ((1 - t) * (y - 4 / 3 * y ^ 2))
        ((1 - t) * (x ^ 2 - 4 * y ^ 2)) ((1 - t) * (x * y - 2 * y ^ 2)) :=
    add_nonneg (mul_nonneg (sq_nonneg t) (mocanuSos0_nonneg _ _ _ _ _ _))
      (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1))
        (mocanuSos1_nonneg _ _ _ _ _ _ _ _ _))
  linarith

/-- `mocanuPoly` is `(16/17)`-star-convex on `[0, ∞)`. -/
theorem mStarConvexOn_mocanuPoly :
    MStarConvexOn (Ici (0 : ℝ)) (16 / 17 : ℝ) mocanuPoly := by
  rw [mStarConvexOn_iff]
  refine ⟨MStarClosed.of_convex_zero_mem (convex_Ici 0) (by simp) (by norm_num) (by norm_num),
    fun x _ y _ t ht0 ht1 ↦ ?_⟩
  simpa [smul_eq_mul, mul_assoc] using mocanuPoly_starConvex_ineq x y t ht0.le ht1.le

/-- `mocanuPoly` is not convex on `[0, ∞)` (`f(5/4) = 125/256 > 15/32 = (f(1) + f(3/2))/2`). -/
theorem not_convexOn_Ici_mocanuPoly : ¬ ConvexOn ℝ (Ici (0 : ℝ)) mocanuPoly := by
  intro hconv
  have h := hconv.2 (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show (3 / 2 : ℝ) ∈ Ici 0 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mocanuPoly] at h
  norm_num at h

end MocanuExample

/-! ### Perspective Characterization and Counterexample -/

section PerspectiveErratum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a convex cone `C × (0, ∞)`, for every `m > 0`, the perspective `TauCeti.realPerspective f`
is `m`-star-convex if and only if `f` is convex on `C`. -/
theorem mStarConvexOn_realPerspective_iff {C : Set E} (hC_conv : Convex ℝ C)
    (hC_cone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ C)
    {m : ℝ} (hm0 : 0 < m) (f : E → ℝ) :
    MStarConvexOn (C ×ˢ Ioi (0 : ℝ)) m (TauCeti.realPerspective f) ↔ ConvexOn ℝ C f := by
  have hm_closed : MStarClosed m (C ×ˢ Ioi (0 : ℝ)) := by
    intro ⟨x, s⟩ hx ⟨y, r⟩ hy t ht0 ht1
    refine ⟨?_, ?_⟩
    · have hmy : m • y ∈ C := hC_cone hy.1 hm0
      have hcomb := hC_conv hx.1 hmy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      simpa [Prod.smul_fst, Prod.fst_add, smul_smul] using hcomb
    · have hs : 0 < s := hx.2
      have hr : 0 < r := hy.2
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      simpa [Prod.smul_snd, Prod.snd_add, smul_eq_mul] using
        add_pos (mul_pos h1t hs) (mul_pos (mul_pos ht0 hm0) hr)
  constructor
  · intro hstar
    rw [mStarConvexOn_iff] at hstar
    refine ⟨hC_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha0
    · obtain rfl : b = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · obtain rfl : a = 1 := by linarith
        simp
      · have hb1 : b < 1 := by linarith
        obtain rfl : a = 1 - b := by linarith
        have h1 : (x, (1 : ℝ)) ∈ C ×ˢ Ioi (0 : ℝ) := ⟨hx, by norm_num⟩
        have hm_inv : 0 < m⁻¹ := inv_pos.mpr hm0
        have h2 : (m⁻¹ • y, m⁻¹) ∈ C ×ˢ Ioi (0 : ℝ) := ⟨hC_cone hy hm_inv, hm_inv⟩
        have hineq := hstar.2 h1 h2 hb0 hb1
        have hL : (1 - b) • (x, (1 : ℝ)) + (b * m) • (m⁻¹ • y, m⁻¹) =
            ((1 - b) • x + b • y, (1 : ℝ)) := by
          ext
          · simp [smul_smul, mul_assoc, mul_inv_cancel₀ hm0.ne']
          · simp [smul_eq_mul, mul_assoc, mul_inv_cancel₀ hm0.ne']
        rw [hL, TauCeti.realPerspective_one, TauCeti.realPerspective_one,
          TauCeti.realPerspective_of_pos f hm_inv] at hineq
        simp only [inv_inv, smul_eq_mul, smul_smul, mul_inv_cancel₀ hm0.ne', one_smul] at hineq
        have hR : b * m * (m⁻¹ * f y) = b * f y := by
          rw [mul_assoc b m (m⁻¹ * f y), ← mul_assoc m m⁻¹ (f y), mul_inv_cancel₀ hm0.ne', one_mul]
        simpa [hR] using hineq
  · intro hf
    rw [mStarConvexOn_iff]
    refine ⟨hm_closed, fun p hp q hq t ht0 ht1 ↦ ?_⟩
    have hconv_persp := TauCeti.convexOn_realPerspective hf
    have hp_cone : p ∈ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ C} :=
      ⟨hp.2, hC_cone hp.1 (inv_pos.mpr hp.2)⟩
    have hmq_cone : m • q ∈ {p : E × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ C} := by
      refine ⟨mul_pos hm0 hq.2, ?_⟩
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul, mul_inv_rev,
        inv_mul_cancel_right₀ hm0.ne']
      exact hC_cone hq.1 (inv_pos.mpr hq.2)
    have hconv := hconv_persp.2 hp_cone hmq_cone (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
    have hcomb : (1 - t) • p + t • (m • q) = (1 - t) • p + (t * m) • q := by
      simp [smul_smul]
    rw [hcomb, TauCeti.realPerspective_smul_of_pos f hm0 hq.2] at hconv
    simpa [smul_eq_mul, mul_assoc] using hconv

/-- Dual perspective characterization: on `C × (0, ∞)`, `TauCeti.realPerspective f` is
`m`-star-concave for `m > 0` if and only if `f` is concave on `C`. -/
theorem mStarConcaveOn_realPerspective_iff {C : Set E} (hC_conv : Convex ℝ C)
    (hC_cone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ C)
    {m : ℝ} (hm0 : 0 < m) (f : E → ℝ) :
    MStarConcaveOn (C ×ˢ Ioi (0 : ℝ)) m (TauCeti.realPerspective f) ↔ ConcaveOn ℝ C f := by
  have hneg : TauCeti.realPerspective (-f) = -TauCeti.realPerspective f := by
    ext p
    by_cases hp : 0 < p.2
    · simp [TauCeti.realPerspective_of_pos, hp]
    · simp [TauCeti.realPerspective_of_nonpos, le_of_not_gt hp]
  rw [MStarConcaveOn, ← omegaMStarConvexOn_neg_iff]
  change OmegaMStarConvexOn (C ×ˢ Ioi (0 : ℝ)) m 0 (-TauCeti.realPerspective f) ↔ _
  rw [← hneg]
  change MStarConvexOn (C ×ˢ Ioi (0 : ℝ)) m (TauCeti.realPerspective (-f)) ↔ _
  rw [mStarConvexOn_realPerspective_iff hC_conv hC_cone hm0 (-f)]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Explicit counterexample to perspective preservation of $m$-star-convexity:
`(x, t) ↦ (x^4 - 5x^3 t + 9x^2 t^2 - 5x t^3)/t^3` equals `TauCeti.realPerspective mocanuPoly` on
`[0, ∞) × (0, ∞)` and fails `(16/17)`-star-convexity (indeed fails `m`-star-convexity for every
`m > 0`), witnessed explicitly at `(1, 1)`, `(3/2, 1)`, `λ = 1/10`. -/
theorem not_mStarConvexOn_realPerspective_mocanuPoly :
    (∀ x : ℝ, ∀ t : ℝ, 0 < t →
      TauCeti.realPerspective mocanuPoly (x, t) =
        (x ^ 4 - 5 * x ^ 3 * t + 9 * x ^ 2 * t ^ 2 - 5 * x * t ^ 3) / t ^ 3) ∧
    (TauCeti.realPerspective mocanuPoly ((1 - 1 / 10 : ℝ) • ((1 : ℝ), (1 : ℝ)) +
        ((1 / 10 : ℝ) * (16 / 17)) • ((3 / 2 : ℝ), (1 : ℝ))) >
      (1 - 1 / 10 : ℝ) * TauCeti.realPerspective mocanuPoly ((1 : ℝ), (1 : ℝ)) +
        ((1 / 10 : ℝ) * (16 / 17)) * TauCeti.realPerspective mocanuPoly ((3 / 2 : ℝ), (1 : ℝ))) ∧
    ∀ ⦃m : ℝ⦄, 0 < m →
      ¬ MStarConvexOn (Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ)) m (TauCeti.realPerspective mocanuPoly) := by
  refine ⟨fun x t ht ↦ ?_, ?_, fun m hm0 hstar ↦ ?_⟩
  · rw [TauCeti.realPerspective_of_pos _ ht]
    simp only [mocanuPoly, smul_eq_mul]
    field_simp [ht.ne']
  · have htpos : (0 : ℝ) < ((1 - 1 / 10 : ℝ) • ((1 : ℝ), (1 : ℝ)) +
        ((1 / 10 : ℝ) * (16 / 17)) • ((3 / 2 : ℝ), (1 : ℝ))).2 := by norm_num
    rw [TauCeti.realPerspective_of_pos _ htpos, TauCeti.realPerspective_one,
      TauCeti.realPerspective_one]
    simp only [mocanuPoly, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    norm_num
  · rw [mStarConvexOn_realPerspective_iff (convex_Ici 0)
      (fun x hx t ht ↦ mul_nonneg ht.le hx) hm0] at hstar
    exact not_convexOn_Ici_mocanuPoly hstar

end PerspectiveErratum

/-! ### Gâteaux Gradient Inequality and Critical-Point Bound -/

section GradientInequality

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order Gâteaux gradient inequality for ordered normed spaces: if `Φ : E → F` is
`ω`-`m`-star-convex on `C` and has Gâteaux derivative `f'` at `x ∈ C`, then
`Φ x + f' (m • y - x) + m • ω ‖x - y‖ ≤ m • Φ y` for all `y ∈ C`. -/
theorem OmegaMStarConvexOn.gateauxDeriv_le_sub [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [OrderClosedTopology F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F} {f' : E →L[ℝ] F}
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hf' : HasGateauxDerivAt Φ f' x) :
    Φ x + f' (m • y - x) + m • ω ‖x - y‖ ≤ m • Φ y := by
  have hline : HasLineDerivAt ℝ Φ (f' (m • y - x)) x (m • y - x) := hf' (m • y - x)
  have htend_L : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ ((1 - t) • x + (t * m) • y) - Φ x)) (𝓝[>] 0)
      (𝓝 (f' (m • y - x))) := by
    have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hline).2
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hcomb : x + t • (m • y - x) = (1 - t) • x + (t * m) • y := by module
    simp [slope_def_module, sub_zero, hcomb]
  have htend_R :
      Tendsto (fun t : ℝ ↦ m • Φ y - Φ x - ((1 - t) * m) • ω ‖x - y‖) (𝓝[>] 0)
        (𝓝 (m • Φ y - Φ x - m • ω ‖x - y‖)) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuousWithinAt_id.tendsto
    have h1 : Tendsto (fun t : ℝ ↦ ((1 - t) * m) • ω ‖x - y‖) (𝓝[>] 0)
        (𝓝 (((1 - (0 : ℝ)) * m) • ω ‖x - y‖)) :=
      (((tendsto_const_nhds.sub hid).mul tendsto_const_nhds).smul tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h1
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (Φ ((1 - t) • x + (t * m) • y) - Φ x) ≤
        m • Φ y - Φ x - ((1 - t) * m) • ω ‖x - y‖ := by
    have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1] with t ht0 ht1
    have hineq := hΦ.2 hx hy ht0 ht1
    have hdiff : Φ ((1 - t) • x + (t * m) • y) - Φ x ≤
        t • (m • Φ y - Φ x - ((1 - t) * m) • ω ‖x - y‖) := by
      have hrew : (1 - t) • Φ x + (t * m) • Φ y - (t * (1 - t) * m) • ω ‖x - y‖ - Φ x =
          t • (m • Φ y - Φ x - ((1 - t) * m) • ω ‖x - y‖) := by
        simp only [smul_sub, smul_smul]; module
      exact (sub_le_sub_right hineq (Φ x)).trans_eq hrew
    have hmul := smul_le_smul_of_nonneg_left hdiff (inv_nonneg.mpr ht0.le)
    simpa [smul_smul, inv_mul_cancel₀ ht0.ne'] using hmul
  have hlim := le_of_tendsto_of_tendsto htend_L htend_R hev
  rw [le_sub_iff_add_le, le_sub_iff_add_le] at hlim
  exact (by abel : Φ x + f' (m • y - x) + m • ω ‖x - y‖ =
    f' (m • y - x) + m • ω ‖x - y‖ + Φ x).trans_le hlim

/-- Scalar (`ℝ`-valued) specialization of the first-order Gâteaux gradient inequality:
`m * Φ y ≥ Φ x + gateauxDeriv ℝ Φ x (m • y - x) + m * ω ‖x - y‖`. -/
theorem OmegaMStarConvexOn.gateauxDeriv_le_sub_real
    {C : Set E} {m : ℝ} {ω : ℝ → ℝ} {Φ : E → ℝ}
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hdiff : GateauxDifferentiableAt ℝ Φ x) :
    Φ x + gateauxDeriv ℝ Φ x (m • y - x) + m * ω ‖x - y‖ ≤ m * Φ y := by
  simpa [smul_eq_mul] using hΦ.gateauxDeriv_le_sub hx hy hdiff.hasGateauxDerivAt

/-- If `Φ : E → ℝ` is `ω`-`m`-star-convex on `C` with `ω ≥ 0` on `[0, ∞)`, `0 < m`, and `x ∈ C` is
a critical point (`HasGateauxDerivAt Φ 0 x`), then `Φ x ≤ m * Φ y` for all `y ∈ C`, and hence
`Φ x ≤ m * sInf (Φ '' C)` whenever `C.Nonempty`. -/
theorem OmegaMStarConvexOn.critical_le_mul {C : Set E} {m : ℝ} {ω : ℝ → ℝ} {Φ : E → ℝ}
    (hΦ : OmegaMStarConvexOn C m ω Φ) (hm : 0 < m) (hω : ∀ ⦃r : ℝ⦄, 0 ≤ r → 0 ≤ ω r)
    {x : E} (hx : x ∈ C) (hcrit : HasGateauxDerivAt Φ (0 : E →L[ℝ] ℝ) x) :
    (∀ y ∈ C, Φ x ≤ m * Φ y) ∧ (C.Nonempty → Φ x ≤ m * sInf (Φ '' C)) := by
  have hpoint : ∀ y ∈ C, Φ x ≤ m * Φ y := fun y hy ↦ by
    have hineq := hΦ.gateauxDeriv_le_sub hx hy hcrit
    have hnn : 0 ≤ m * ω ‖x - y‖ := mul_nonneg hm.le (hω (norm_nonneg (x - y)))
    simp only [zero_apply, add_zero, smul_eq_mul] at hineq
    linarith
  refine ⟨hpoint, fun hne ↦ ?_⟩
  have hdiv : ∀ y ∈ C, Φ x / m ≤ Φ y := fun y hy ↦ (div_le_iff₀ hm).mpr (by
    rw [mul_comm]; exact hpoint y hy)
  have hsInf : Φ x / m ≤ sInf (Φ '' C) :=
    le_csInf (hne.image Φ) (by rintro _ ⟨y, hy, rfl⟩; exact hdiv y hy)
  rw [mul_comm]
  exact (div_le_iff₀ hm).mp hsInf

end GradientInequality

end Papers.arxiv_2207_08058
