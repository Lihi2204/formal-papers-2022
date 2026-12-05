module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HigherPartialDeriv
public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Building Blocks for Higher Partial Derivatives of Implicit Functions

This module formalizes the analytic building blocks and low-order derivative identities from
Section 1 and the start of Section 2 of Shaul Zemel, "On Higher Partial Derivatives of Implicit
Functions and their Combinatorics" (`arXiv:2212.10172v1`).

All results are stated for a general smooth local implicit solution `y : (Fin N → ℝ) → ℝ`
satisfying `y p.1 = p.2` and `∀ᶠ x in 𝓝 p.1, f (x, y x) = f p`, together with specialized
corollaries for Mathlib's `ContDiffAt.implicitFunction`.

## Main declarations

* `implicit_first_partialDeriv`, `eventually_implicit_first_partialDeriv`,
  `contDiffAt_comp_section`: local implicit-function differentiation and section regularity.
* `partialDeriv_comp_implicit`, `partialCoordY_mul_partialDeriv_comp_implicit`,
  `eq_ddj1stder_fx`, `eq_ddj1stder_fy`: Section 1 chain rule and Equation (1).
* `eq_yder2`, `eq_yder2_deltaOp`: Equation (2) for second partial derivatives of `y`.
* `lemma_denfree`, `eventually_lemma_denfree`, `lemma_denfree_implicitFunction`:
  Lemma 1 denominator-free recursion for `f_y^(2n+1) * y_{I+j}`.
* `deltaOp`, `deltaOp_zero`, `deltaOp_single_one`, `deltaOp_f_single_one`,
  `deltaOp_congr_of_eventuallyEq`, `contDiffAt_deltaOp`, `deltaOp_eq_of_partialCoordX_zero`,
  `deltaOp_mixedPartialDeriv_eq_of_partialCoordX_zero`, `deltaOp_add_single`:
  Definition 2 building-block operator $\Delta_J g$ and its regularity/algebraic API.
* `lemma_derDelta`, `lemma_derDelta_implicitFunction`:
  Lemma 3 differentiation formula for $f_y^2 \partial_k (\Delta_J g)$.
* `eq_yder3fin`, `eq_yder4`: Equations (6) and (7) for third and fourth partial derivatives of `y`.

## Axiom profile

All theorems in this module use only standard Lean axioms.
-/

open Filter Finset MultiIndex
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2212_10172

public section

/-! ### 1. Implicit Function Convenience Setup -/

/-- Composing a `C^m` map `g` on `(Fin N → ℝ) × ℝ` with a `C^m` section `x ↦ (x, y x)`
preserves `ContDiffAt ℝ m`. -/
theorem contDiffAt_comp_section {N : ℕ} {m : ℕ∞ω} {g : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hg : ContDiffAt ℝ m g p) (hy : ContDiffAt ℝ m y p.1) (hy_at : y p.1 = p.2) :
    ContDiffAt ℝ m (fun x ↦ g (x, y x)) p.1 := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  exact (hp.symm ▸ hg).comp p.1 (contDiffAt_id.prodMk hy)

private lemma differentiableAt_comp_section {N : ℕ} {g : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hg : DifferentiableAt ℝ g p) (hy : DifferentiableAt ℝ y p.1) (hy_at : y p.1 = p.2) :
    DifferentiableAt ℝ (fun x ↦ g (x, y x)) p.1 := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  exact DifferentiableAt.comp (g := g) (f := fun x ↦ (x, y x)) p.1 (hp.symm ▸ hg)
    (differentiableAt_id.prodMk hy)

/-- Denominator-free first partial derivative identity `f_y * y_i = -f_i` for a differentiable
local implicit solution `y`. -/
theorem implicit_partialCoordY_mul_partialDeriv {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (i : Fin N) :
    partialCoordY f p * partialDeriv i y p.1 = -partialCoordX i f p := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hzero : partialDeriv i (fun u ↦ f (u, y u)) p.1 = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hf_eq, partialDeriv_const]
  rw [partialDeriv_comp_section_scalar (hp.symm ▸ hf) hy, hp] at hzero
  linarith

/-- First partial derivative formula `y_i = -(f_i / f_y)` for a differentiable local implicit
solution `y`. -/
theorem implicit_first_partialDeriv {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : partialCoordY f p ≠ 0) (i : Fin N) :
    partialDeriv i y p.1 = -(partialCoordX i f p / partialCoordY f p) := by
  have hmul := implicit_partialCoordY_mul_partialDeriv hf hy hy_at hf_eq i
  rw [eq_neg_iff_add_eq_zero]
  field_simp [hfy]
  linarith

private lemma eventually_implicit_smooth {N : ℕ} {k : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (k : ℕ∞ω) f p) (hy : ContDiffAt ℝ (k : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) :
    ∀ᶠ x in 𝓝 p.1,
      ContDiffAt ℝ (k : ℕ∞ω) f (x, y x) ∧
      ContDiffAt ℝ (k : ℕ∞ω) y x ∧
      (∀ᶠ u in 𝓝 x, f (u, y u) = f (x, y x)) := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hne : ((k : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := fun h ↦
    ENat.natCast_ne_top k (WithTop.coe_inj.mp h)
  have hpair : ContinuousAt (fun x ↦ (x, y x)) p.1 := continuousAt_id.prodMk hy.continuousAt
  have hf_ev := hpair.tendsto (hp.symm ▸ hf.eventually hne)
  have hy_ev := hy.eventually hne
  have hconst := eventually_eventuallyEq_nhds.mpr hf_eq
  filter_upwards [hf_ev, hy_ev, hf_eq, hconst] with x hfx hyx hfxp hcx
  exact ⟨hfx, hyx, hcx.mono fun u hu ↦ hu.trans hfxp.symm⟩

/-- Neighborhood version of `implicit_first_partialDeriv`: in a neighborhood of `p.1`,
`f_y (x, y x) ≠ 0` and `y_i x = -(f_i (x, y x) / f_y (x, y x))`. -/
theorem eventually_implicit_first_partialDeriv {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (1 : ℕ∞ω) f p) (hy : ContDiffAt ℝ (1 : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : partialCoordY f p ≠ 0) (i : Fin N) :
    ∀ᶠ x in 𝓝 p.1,
      partialCoordY f (x, y x) ≠ 0 ∧
        partialDeriv i y x = -(partialCoordX i f (x, y x) / partialCoordY f (x, y x)) := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hpair : ContinuousAt (fun x ↦ (x, y x)) p.1 := continuousAt_id.prodMk hy.continuousAt
  have hcont_fy : ContinuousAt (partialCoordY f) (p.1, y p.1) :=
    hp.symm ▸ (contDiffAt_partialCoordY hf (m := 0) (by simp)).continuousAt
  have hfy_ev : ∀ᶠ x in 𝓝 p.1, partialCoordY f (x, y x) ≠ 0 :=
    (ContinuousAt.comp (g := partialCoordY f) (f := fun x ↦ (x, y x))
      hcont_fy hpair).eventually_ne (hp.symm ▸ hfy)
  filter_upwards [eventually_implicit_smooth (k := 1) hf hy hy_at hf_eq, hfy_ev] with x hx hne
  exact ⟨hne, implicit_first_partialDeriv (hx.1.differentiableAt one_ne_zero)
    (hx.2.1.differentiableAt one_ne_zero) rfl hx.2.2 hne i⟩

/-- First partial derivative formula specialized to `ContDiffAt.implicitFunction`. -/
theorem implicitFunction_first_partialDeriv {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} {n : ℕ∞ω} (cdf : ContDiffAt ℝ n f p) (pn : n ≠ 0)
    (hfy : partialCoordY f p ≠ 0) (i : Fin N) :
    partialDeriv i
      (cdf.implicitFunction pn (ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy))
      p.1 = -(partialCoordX i f p / partialCoordY f p) :=
  cdf.implicitFunction_partialDeriv pn
    (ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy) i

/-! ### 2. Section Chain Rule and First Derivatives of Partial Derivatives -/

/-- Denominator-free section chain rule along an implicit solution:
`f_y * ∂_j (g (u, y u)) = g_j * f_y - g_y * f_j`. -/
theorem partialCoordY_mul_partialDeriv_comp_implicit {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (j : Fin N) :
    partialCoordY f p * partialDeriv j (fun u ↦ g (u, y u)) p.1 =
      partialCoordX j g p * partialCoordY f p - partialCoordY g p * partialCoordX j f p := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  rw [partialDeriv_comp_section_scalar (hp.symm ▸ hg) hy, hp]
  have hmul := implicit_partialCoordY_mul_partialDeriv hf hy hy_at hf_eq j
  linear_combination partialCoordY g p * hmul

/-- Section chain rule along an implicit solution:
`∂_j (g (u, y u)) = g_j - g_y * f_j / f_y`. -/
theorem partialDeriv_comp_implicit {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : partialCoordY f p ≠ 0) (j : Fin N) :
    partialDeriv j (fun u ↦ g (u, y u)) p.1 =
      partialCoordX j g p - partialCoordY g p * partialCoordX j f p / partialCoordY f p := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  rw [partialDeriv_comp_section_scalar (hp.symm ▸ hg) hy, hp,
    implicit_first_partialDeriv hf hy hy_at hf_eq hfy j]
  ring

private lemma partialCoordX_partialCoordX {N : ℕ} {g : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hg : ContDiffAt ℝ (2 : ℕ∞ω) g p) (i j : Fin N) :
    partialCoordX j (partialCoordX i g) p =
      mixedPartialDeriv (Pi.single i 1 + Pi.single j 1) 0 g p := by
  rw [← mixedPartialDeriv_single_one_zero (𝕜 := ℝ) i]
  exact partialCoordX_mixedPartialDeriv hg (by simp [degree_single]; norm_num)

private lemma partialCoordY_partialCoordX {N : ℕ} (g : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (i : Fin N) :
    partialCoordY (partialCoordX i g) p = mixedPartialDeriv (Pi.single i 1) 1 g p := by
  rw [← mixedPartialDeriv_single_one_zero (𝕜 := ℝ) i, partialCoordY_mixedPartialDeriv]

private lemma partialCoordX_partialCoordY {N : ℕ} {g : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hg : ContDiffAt ℝ (2 : ℕ∞ω) g p) (j : Fin N) :
    partialCoordX j (partialCoordY g) p = mixedPartialDeriv (Pi.single j 1) 1 g p := by
  rw [← mixedPartialDeriv_zero_one (𝕜 := ℝ)]
  simpa using partialCoordX_mixedPartialDeriv (i := j) (I := 0) (r := 1) hg (by simp; norm_num)

private lemma partialCoordY_partialCoordY {N : ℕ} (g : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) :
    partialCoordY (partialCoordY g) p = mixedPartialDeriv 0 2 g p := by
  rw [show partialCoordY g = mixedPartialDeriv 0 1 g from
    (mixedPartialDeriv_zero_one (𝕜 := ℝ) g).symm, partialCoordY_mixedPartialDeriv]

/-- Denominator-free derivative of `f_i (u, y u)` with respect to `x_j`. -/
theorem partialCoordY_mul_partialDeriv_partialCoordX {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (i j : Fin N) :
    partialCoordY f p * partialDeriv j (fun u ↦ partialCoordX i f (u, y u)) p.1 =
      mixedPartialDeriv (Pi.single i 1 + Pi.single j 1) 0 f p * partialCoordY f p -
        mixedPartialDeriv (Pi.single i 1) 1 f p * partialCoordX j f p := by
  have hfi :=
    (contDiffAt_partialCoordX (i := i) hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [partialCoordY_mul_partialDeriv_comp_implicit (hf.differentiableAt (by norm_num)) hfi hy
    hy_at hf_eq j, partialCoordX_partialCoordX hf i j, partialCoordY_partialCoordX]

/-- Denominator-free derivative of `f_y (u, y u)` with respect to `x_j`. -/
theorem partialCoordY_mul_partialDeriv_partialCoordY {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (j : Fin N) :
    partialCoordY f p * partialDeriv j (fun u ↦ partialCoordY f (u, y u)) p.1 =
      mixedPartialDeriv (Pi.single j 1) 1 f p * partialCoordY f p -
        mixedPartialDeriv 0 2 f p * partialCoordX j f p := by
  have hfy_d := (contDiffAt_partialCoordY hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [partialCoordY_mul_partialDeriv_comp_implicit (hf.differentiableAt (by norm_num)) hfy_d hy
    hy_at hf_eq j, partialCoordX_partialCoordY hf j, partialCoordY_partialCoordY]

/-- Derivative of `f_i (u, y u)` with respect to `x_j` along an implicit solution. -/
theorem eq_ddj1stder_fx {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : partialCoordY f p ≠ 0) (i j : Fin N) :
    partialDeriv j (fun u ↦ partialCoordX i f (u, y u)) p.1 =
      (mixedPartialDeriv (Pi.single i 1 + Pi.single j 1) 0 f p * partialCoordY f p -
        mixedPartialDeriv (Pi.single i 1) 1 f p * partialCoordX j f p) / partialCoordY f p := by
  rw [eq_div_iff hfy, mul_comm]
  exact partialCoordY_mul_partialDeriv_partialCoordX hf hy hy_at hf_eq i j

/-- Derivative of `f_y (u, y u)` with respect to `x_j` along an implicit solution. -/
theorem eq_ddj1stder_fy {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : partialCoordY f p ≠ 0) (j : Fin N) :
    partialDeriv j (fun u ↦ partialCoordY f (u, y u)) p.1 =
      (mixedPartialDeriv (Pi.single j 1) 1 f p * partialCoordY f p -
        mixedPartialDeriv 0 2 f p * partialCoordX j f p) / partialCoordY f p := by
  rw [eq_div_iff hfy, mul_comm]
  exact partialCoordY_mul_partialDeriv_partialCoordY hf hy hy_at hf_eq j

/-- First derivative of `f_i` along `ContDiffAt.implicitFunction`. -/
theorem eq_ddj1stder_fx_implicitFunction {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p)
    (hfy : partialCoordY f p ≠ 0) (i j : Fin N) :
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction (by norm_num) if₂
    partialDeriv j (fun u ↦ partialCoordX i f (u, y u)) p.1 =
      (mixedPartialDeriv (Pi.single i 1 + Pi.single j 1) 0 f p * partialCoordY f p -
        mixedPartialDeriv (Pi.single i 1) 1 f p * partialCoordX j f p) / partialCoordY f p := by
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact eq_ddj1stder_fx hf
    ((hf.contDiffAt_implicitFunction (by norm_num) if₂).differentiableAt (by norm_num))
    (hf.implicitFunction_apply_self (by norm_num) if₂)
    (hf.eventually_apply_implicitFunction (by norm_num) if₂) hfy i j

/-- First derivative of `f_y` along `ContDiffAt.implicitFunction`. -/
theorem eq_ddj1stder_fy_implicitFunction {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p)
    (hfy : partialCoordY f p ≠ 0) (j : Fin N) :
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction (by norm_num) if₂
    partialDeriv j (fun u ↦ partialCoordY f (u, y u)) p.1 =
      (mixedPartialDeriv (Pi.single j 1) 1 f p * partialCoordY f p -
        mixedPartialDeriv 0 2 f p * partialCoordX j f p) / partialCoordY f p := by
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact eq_ddj1stder_fy hf
    ((hf.contDiffAt_implicitFunction (by norm_num) if₂).differentiableAt (by norm_num))
    (hf.implicitFunction_apply_self (by norm_num) if₂)
    (hf.eventually_apply_implicitFunction (by norm_num) if₂) hfy j

/-! ### 3. Second Partial Derivative Formula -/

/-- Denominator-free formula for the second partial derivative `f_y^3 * y_{ij}` of a `C^2`
local implicit solution `y`. -/
theorem eq_yder2_denfree {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : ContDiffAt ℝ (2 : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (i j : Fin N) :
    partialCoordY f p ^ 3 * iterPartialDeriv (Pi.single i 1 + Pi.single j 1) y p.1 =
      -mixedPartialDeriv (Pi.single i 1 + Pi.single j 1) 0 f p * partialCoordY f p ^ 2 +
        mixedPartialDeriv (Pi.single i 1) 1 f p * partialCoordX j f p * partialCoordY f p +
        mixedPartialDeriv (Pi.single j 1) 1 f p * partialCoordX i f p * partialCoordY f p -
        mixedPartialDeriv 0 2 f p * partialCoordX i f p * partialCoordX j f p := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hev : (fun u ↦ partialCoordX i f (u, y u) + partialCoordY f (u, y u) * partialDeriv i y u)
      =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_implicit_smooth (k := 1) (hf.of_le (by norm_num))
      (hy.of_le (by norm_num)) hy_at hf_eq] with u hu
    have hmul := implicit_partialCoordY_mul_partialDeriv (hu.1.differentiableAt one_ne_zero)
      (hu.2.1.differentiableAt one_ne_zero) rfl hu.2.2 i
    linarith
  have hd_zero : partialDeriv j
      (fun u ↦ partialCoordX i f (u, y u) + partialCoordY f (u, y u) * partialDeriv i y u)
      p.1 = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hev, partialDeriv_const]
  have hyd : DifferentiableAt ℝ y p.1 := hy.differentiableAt (by norm_num)
  have hfi_d := differentiableAt_comp_section
    ((contDiffAt_partialCoordX (i := i) hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    hyd hy_at
  have hfy_d := differentiableAt_comp_section
    ((contDiffAt_partialCoordY hf (m := 1) (by norm_num)).differentiableAt one_ne_zero) hyd hy_at
  have hyi_d :=
    (contDiffAt_partialDeriv (i := i) hy (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [partialDeriv_add hfi_d (hfy_d.fun_mul hyi_d), partialDeriv_mul hfy_d hyi_d, hp] at hd_zero
  have h2y : partialDeriv j (partialDeriv i y) p.1 =
      iterPartialDeriv (Pi.single i 1 + Pi.single j 1) y p.1 := by
    rw [← iterPartialDeriv_single_one (𝕜 := ℝ) i]
    exact partialDeriv_iterPartialDeriv hy (by simp [degree_single]; norm_num)
  rw [h2y] at hd_zero
  have h1 := partialCoordY_mul_partialDeriv_partialCoordX hf hyd hy_at hf_eq i j
  have h2 := partialCoordY_mul_partialDeriv_partialCoordY hf hyd hy_at hf_eq j
  have h3 := implicit_partialCoordY_mul_partialDeriv (hf.differentiableAt (by norm_num))
    hyd hy_at hf_eq i
  linear_combination partialCoordY f p ^ 2 * hd_zero - partialCoordY f p * h1 -
    partialDeriv j (fun u ↦ partialCoordY f (u, y u)) p.1 * partialCoordY f p * h3 +
    partialCoordX i f p * h2

/-- Second partial derivative formula for a `C^2` local implicit solution `y`. -/
theorem eq_yder2 {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : ContDiffAt ℝ (2 : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : partialCoordY f p ≠ 0) (i j : Fin N) :
    iterPartialDeriv (Pi.single i 1 + Pi.single j 1) y p.1 =
      (-mixedPartialDeriv (Pi.single i 1 + Pi.single j 1) 0 f p * partialCoordY f p ^ 2 +
        mixedPartialDeriv (Pi.single i 1) 1 f p * partialCoordX j f p * partialCoordY f p +
        mixedPartialDeriv (Pi.single j 1) 1 f p * partialCoordX i f p * partialCoordY f p -
        mixedPartialDeriv 0 2 f p * partialCoordX i f p * partialCoordX j f p) /
        partialCoordY f p ^ 3 := by
  rw [eq_div_iff (pow_ne_zero 3 hfy), mul_comm]
  exact eq_yder2_denfree hf hy hy_at hf_eq i j

/-- Second partial derivative formula specialized to `ContDiffAt.implicitFunction`. -/
theorem eq_yder2_implicitFunction {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p)
    (hfy : partialCoordY f p ≠ 0) (i j : Fin N) :
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction (by norm_num) if₂
    iterPartialDeriv (Pi.single i 1 + Pi.single j 1) y p.1 =
      (-mixedPartialDeriv (Pi.single i 1 + Pi.single j 1) 0 f p * partialCoordY f p ^ 2 +
        mixedPartialDeriv (Pi.single i 1) 1 f p * partialCoordX j f p * partialCoordY f p +
        mixedPartialDeriv (Pi.single j 1) 1 f p * partialCoordX i f p * partialCoordY f p -
        mixedPartialDeriv 0 2 f p * partialCoordX i f p * partialCoordX j f p) /
        partialCoordY f p ^ 3 := by
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact eq_yder2 hf (hf.contDiffAt_implicitFunction (by norm_num) if₂)
    (hf.implicitFunction_apply_self (by norm_num) if₂)
    (hf.eventually_apply_implicitFunction (by norm_num) if₂) hfy i j

/-! ### 4. Denominator-Free Recursion -/

/-- Denominator-free recursion for `f_y^(2n+1) * y_{I+j}` for any multi-index `I` of positive
degree `n = I.degree`. -/
theorem lemma_denfree {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ} {I : MultiIndex N} (hI : 1 ≤ I.degree)
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p)
    (hy : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (j : Fin N) :
    partialCoordY f p ^ (2 * I.degree + 1) * iterPartialDeriv (I + Pi.single j 1) y p.1 =
      partialCoordY f p ^ 2 *
        partialDeriv j (fun u ↦ partialCoordY f (u, y u) ^ (2 * I.degree - 1) *
          iterPartialDeriv I y u) p.1 -
      ((2 * I.degree - 1 : ℕ) : ℝ) *
        (mixedPartialDeriv (Pi.single j 1) 1 f p * partialCoordY f p -
          mixedPartialDeriv 0 2 f p * partialCoordX j f p) *
        (partialCoordY f p ^ (2 * I.degree - 1) * iterPartialDeriv I y p.1) := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hy1 : ContDiffAt ℝ (1 : ℕ∞ω) y p.1 := hy.of_le (by norm_cast; omega)
  have hfy_cd := contDiffAt_comp_section (contDiffAt_partialCoordY hf (m := 1) (by norm_num))
    hy1 hy_at
  have hfy_d := hfy_cd.differentiableAt one_ne_zero
  have hpow_d := (hfy_cd.pow (2 * I.degree - 1)).differentiableAt one_ne_zero
  have hyI_d := (contDiffAt_iterPartialDeriv hy (m := 1)
    (by push_cast; rw [add_comm])).differentiableAt one_ne_zero
  rw [partialDeriv_mul hpow_d hyI_d, partialDeriv_pow hfy_d (2 * I.degree - 1), hp,
    partialDeriv_iterPartialDeriv hy (by simp)]
  have hfy_j := partialCoordY_mul_partialDeriv_partialCoordY hf
    (hy1.differentiableAt one_ne_zero) hy_at hf_eq j
  have hpow1 : partialCoordY f p ^ 2 * partialCoordY f p ^ (2 * I.degree - 1) =
      partialCoordY f p ^ (2 * I.degree + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : partialCoordY f p * partialCoordY f p ^ (2 * I.degree - 1 - 1) =
      partialCoordY f p ^ (2 * I.degree - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [← hpow1, ← hpow2]
  linear_combination -((2 * I.degree - 1 : ℕ) : ℝ) *
    (partialCoordY f p * partialCoordY f p ^ (2 * I.degree - 1 - 1) *
      iterPartialDeriv I y p.1) * hfy_j

/-- Neighborhood version of `lemma_denfree` for inductive differentiation. -/
theorem eventually_lemma_denfree {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ} {I : MultiIndex N} (hI : 1 ≤ I.degree)
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hy : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (j : Fin N) :
    ∀ᶠ x in 𝓝 p.1,
      partialCoordY f (x, y x) ^ (2 * I.degree + 1) * iterPartialDeriv (I + Pi.single j 1) y x =
        partialCoordY f (x, y x) ^ 2 *
          partialDeriv j (fun u ↦ partialCoordY f (u, y u) ^ (2 * I.degree - 1) *
            iterPartialDeriv I y u) x -
        ((2 * I.degree - 1 : ℕ) : ℝ) *
          (mixedPartialDeriv (Pi.single j 1) 1 f (x, y x) * partialCoordY f (x, y x) -
            mixedPartialDeriv 0 2 f (x, y x) * partialCoordX j f (x, y x)) *
          (partialCoordY f (x, y x) ^ (2 * I.degree - 1) * iterPartialDeriv I y x) := by
  filter_upwards [eventually_implicit_smooth (k := I.degree + 1) hf hy hy_at hf_eq] with x hx
  exact lemma_denfree hI (hx.1.of_le (by norm_cast; omega)) hx.2.1 rfl hx.2.2 j

/-- Denominator-free recursion specialized to `ContDiffAt.implicitFunction`. -/
theorem lemma_denfree_implicitFunction {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} {I : MultiIndex N} (hI : 1 ≤ I.degree)
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hfy : partialCoordY f p ≠ 0) (j : Fin N) :
    let pn : ((I.degree + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction pn if₂
    partialCoordY f p ^ (2 * I.degree + 1) * iterPartialDeriv (I + Pi.single j 1) y p.1 =
      partialCoordY f p ^ 2 *
        partialDeriv j (fun u ↦ partialCoordY f (u, y u) ^ (2 * I.degree - 1) *
          iterPartialDeriv I y u) p.1 -
      ((2 * I.degree - 1 : ℕ) : ℝ) *
        (mixedPartialDeriv (Pi.single j 1) 1 f p * partialCoordY f p -
          mixedPartialDeriv 0 2 f p * partialCoordX j f p) *
        (partialCoordY f p ^ (2 * I.degree - 1) * iterPartialDeriv I y p.1) := by
  let pn : ((I.degree + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact lemma_denfree hI (hf.of_le (by norm_cast; omega))
    (hf.contDiffAt_implicitFunction pn if₂)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂) j

/-! ### 5. Building-Block Operator `deltaOp` -/

/-- The combinatorial differential building-block operator $\Delta_J g$ associated with an implicit
defining function `f`, a function `g`, and a multi-index `J : MultiIndex N`. -/
noncomputable def deltaOp {N : ℕ} (f g : (Fin N → ℝ) × ℝ → ℝ)
    (J : MultiIndex N) (p : (Fin N → ℝ) × ℝ) : ℝ :=
  ∑ K ∈ MultiIndex.iicFinset J,
    (-1 : ℝ) ^ K.degree * (J.choose K : ℝ) *
      MultiIndex.mixedPartialDeriv (J - K) K.degree g p *
      MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) K *
      MultiIndex.partialCoordY f p ^ (J.degree - K.degree)

/-- Unfolding formula for `deltaOp`. -/
theorem deltaOp_def {N : ℕ} (f g : (Fin N → ℝ) × ℝ → ℝ)
    (J : MultiIndex N) (p : (Fin N → ℝ) × ℝ) :
    deltaOp f g J p =
      ∑ K ∈ MultiIndex.iicFinset J,
        (-1 : ℝ) ^ K.degree * (J.choose K : ℝ) *
          MultiIndex.mixedPartialDeriv (J - K) K.degree g p *
          MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) K *
          MultiIndex.partialCoordY f p ^ (J.degree - K.degree) := by
  rfl

private lemma multiIndex_sub_zero {N : ℕ} (J : MultiIndex N) : J - 0 = J := by ext i; simp
private lemma multiIndex_sub_self {N : ℕ} (J : MultiIndex N) : J - J = 0 := by ext i; simp
private lemma multiIndex_add_sub_cancel {N : ℕ} (J K : MultiIndex N) : J + K - K = J := by
  ext i; simp

/-- Applying `deltaOp` with the zero multi-index returns `g p`. -/
@[simp]
theorem deltaOp_zero {N : ℕ} (f g : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    deltaOp f g 0 p = g p := by
  simp [deltaOp_def, MultiIndex.iicFinset_zero, multiIndex_sub_zero]

private lemma iicFinset_single_one {N : ℕ} (j : Fin N) :
    MultiIndex.iicFinset (Pi.single j 1 : MultiIndex N) = {0, Pi.single j 1} := by
  ext K
  simp only [MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hK
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hK j) with h0 | h1
    · left; ext i; by_cases hij : i = j
      · subst hij; exact h0
      · simpa [Pi.single_eq_of_ne hij] using hK i
    · right; ext i; by_cases hij : i = j
      · subst hij; simp [h1]
      · simp [Pi.single_eq_of_ne hij, show K i = 0 by simpa [Pi.single_eq_of_ne hij] using hK i]
  · rintro (rfl | rfl) i <;> simp

/-- Explicit expansion of `deltaOp` on a singleton multi-index `Pi.single j 1`. -/
theorem deltaOp_single_one {N : ℕ} (f g : (Fin N → ℝ) × ℝ → ℝ)
    (j : Fin N) (p : (Fin N → ℝ) × ℝ) :
    deltaOp f g (Pi.single j 1) p =
      partialCoordX j g p * partialCoordY f p - partialCoordY g p * partialCoordX j f p := by
  have hne : (0 : MultiIndex N) ≠ Pi.single j 1 := fun h ↦ by simpa using congr_fun h j
  rw [deltaOp_def, iicFinset_single_one, Finset.sum_pair hne]
  simp only [multiIndex_sub_zero, multiIndex_sub_self, degree_zero, pow_zero, one_mul,
    choose_zero_right, Nat.cast_one, tsub_zero, mixedPartialDeriv_single_one_zero,
    monomial_zero_right, mul_one, degree_single, pow_one, choose_self, tsub_self,
    mixedPartialDeriv_zero_one, monomial_single]
  ring

/-- `deltaOp f f (Pi.single j 1) p = 0`. -/
@[simp]
theorem deltaOp_f_single_one {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (j : Fin N) (p : (Fin N → ℝ) × ℝ) :
    deltaOp f f (Pi.single j 1) p = 0 := by
  rw [deltaOp_single_one]; ring

/-- `deltaOp f g J p` depends only on the germs of `f` and `g` at `p`. -/
theorem deltaOp_congr_of_eventuallyEq {N : ℕ} {f₁ f₂ g₁ g₂ : (Fin N → ℝ) × ℝ → ℝ}
    {J : MultiIndex N} {p : (Fin N → ℝ) × ℝ}
    (hf : f₁ =ᶠ[𝓝 p] f₂) (hg : g₁ =ᶠ[𝓝 p] g₂) :
    deltaOp f₁ g₁ J p = deltaOp f₂ g₂ J p := by
  rw [deltaOp_def, deltaOp_def]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hfx : (fun i ↦ partialCoordX i f₁ p) = fun i ↦ partialCoordX i f₂ p :=
    funext fun _ ↦ partialCoordX_congr_of_eventuallyEq hf
  rw [mixedPartialDeriv_congr_of_eventuallyEq hg, hfx, partialCoordY_congr_of_eventuallyEq hf]

private lemma contDiffAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {m : ℕ∞ω} {g : ι → E → ℝ} {x : E}
    (hg : ∀ a ∈ s, ContDiffAt ℝ m (g a) x) :
    ContDiffAt ℝ m (fun u ↦ ∏ a ∈ s, g a u) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiffAt_const
  | @insert a s has ih =>
    have hfn : (fun u ↦ ∏ b ∈ insert a s, g b u) = fun u ↦ g a u * ∏ b ∈ s, g b u :=
      funext fun u ↦ Finset.prod_insert has
    rw [hfn]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- Regularity preservation for `deltaOp` with separate smoothness bounds on `f` and `g`. -/
theorem contDiffAt_deltaOp_of_le {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ}
    {J : MultiIndex N} {p : (Fin N → ℝ) × ℝ} {m nf ng : ℕ∞ω}
    (hf : ContDiffAt ℝ nf f p) (hg : ContDiffAt ℝ ng g p)
    (hmf : J = 0 ∨ m + 1 ≤ nf) (hmg : m + (J.degree : ℕ) ≤ ng) :
    ContDiffAt ℝ m (deltaOp f g J) p := by
  rcases eq_or_ne J 0 with rfl | hJ
  · rw [show deltaOp f g 0 = g from funext fun q ↦ deltaOp_zero f g q]
    exact hg.of_le (by simpa using hmg)
  · have hmf' : m + 1 ≤ nf := hmf.resolve_left hJ
    rw [show deltaOp f g J = fun q ↦ ∑ K ∈ MultiIndex.iicFinset J,
        ((-1 : ℝ) ^ K.degree * (J.choose K : ℝ)) *
          mixedPartialDeriv (J - K) K.degree g q *
          monomial (fun i ↦ partialCoordX i f q) K *
          partialCoordY f q ^ (J.degree - K.degree) from funext fun q ↦ by simp [deltaOp_def]]
    refine ContDiffAt.sum fun K hK ↦ ?_
    have hKJ : K ≤ J := MultiIndex.mem_iicFinset_iff.mp hK
    have hdeg : (J - K).degree + K.degree = J.degree := by
      rw [MultiIndex.degree_sub hKJ]
      have hle : K.degree ≤ J.degree := by
        simpa [MultiIndex.degree_def] using
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (MultiIndex.le_iff K J).mp hKJ i
      omega
    have hg_term := contDiffAt_mixedPartialDeriv hg (I := J - K) (r := K.degree) (by rwa [hdeg])
    have hfx_term : ContDiffAt ℝ m (fun q ↦ monomial (fun i ↦ partialCoordX i f q) K) p := by
      rw [show (fun q ↦ monomial (fun i ↦ partialCoordX i f q) K) =
          fun q ↦ ∏ i : Fin N, partialCoordX i f q ^ K i from funext fun _ ↦ monomial_def _ _]
      exact contDiffAt_finset_prod Finset.univ fun i _ ↦ (contDiffAt_partialCoordX hf hmf').pow _
    exact ((contDiffAt_const.mul hg_term).mul hfx_term).mul
      ((contDiffAt_partialCoordY hf hmf').pow _)

/-- Regularity preservation for `deltaOp`: if `f` and `g` are `C^n` at `p` and
`m + J.degree ≤ n`, then `deltaOp f g J` is `C^m` at `p`. -/
theorem contDiffAt_deltaOp {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ}
    {J : MultiIndex N} {p : (Fin N → ℝ) × ℝ} {m n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p)
    (hmn : m + (J.degree : ℕ) ≤ n) :
    ContDiffAt ℝ m (deltaOp f g J) p := by
  refine contDiffAt_deltaOp_of_le hf hg ?_ hmn
  rcases eq_or_ne J 0 with rfl | hJ
  · exact Or.inl rfl
  · right
    have hle : (1 : ℕ∞ω) ≤ (J.degree : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt MultiIndex.degree_eq_zero_iff.mp hJ)
    exact (add_le_add_right hle m).trans hmn

/-- Specialization of `deltaOp` when all `x`-partial derivatives of `f` vanish at `p`. -/
theorem deltaOp_eq_of_partialCoordX_zero {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ}
    {J : MultiIndex N} {p : (Fin N → ℝ) × ℝ}
    (hf0 : ∀ i : Fin N, partialCoordX i f p = 0) :
    deltaOp f g J p = mixedPartialDeriv J 0 g p * partialCoordY f p ^ J.degree := by
  rw [deltaOp_def, show (fun i : Fin N ↦ partialCoordX i f p) = (0 : Fin N → ℝ) from funext hf0,
    Finset.sum_eq_single (0 : MultiIndex N)]
  · simp [multiIndex_sub_zero]
  · intro K _ hK; simp [MultiIndex.monomial_zero_left, hK]
  · intro h0; exact (h0 (MultiIndex.zero_mem_iicFinset J)).elim

/-- Specialization of `deltaOp f (mixedPartialDeriv 0 r f) J p` when all `x`-partial
derivatives of `f` vanish at `p`. -/
theorem deltaOp_mixedPartialDeriv_eq_of_partialCoordX_zero {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {J : MultiIndex N} {r : ℕ} {p : (Fin N → ℝ) × ℝ} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f p) (hn : ((J.degree + r : ℕ) : ℕ∞ω) ≤ n)
    (hf0 : ∀ i : Fin N, partialCoordX i f p = 0) :
    deltaOp f (mixedPartialDeriv 0 r f) J p =
      mixedPartialDeriv J r f p * partialCoordY f p ^ J.degree := by
  rw [deltaOp_eq_of_partialCoordX_zero hf0]
  simpa using congrArg (· * partialCoordY f p ^ J.degree)
    (mixedPartialDeriv_add (I := J) (J := 0) (r := 0) (s := r) hf (by simpa using hn))

private lemma choose_add_single {N : ℕ} (J L : MultiIndex N) (j : Fin N) :
    (J + Pi.single j 1).choose L =
      J.choose L + if 1 ≤ L j then J.choose (L - Pi.single j 1) else 0 := by
  rw [MultiIndex.choose_eq_mul_prod_erase (J + Pi.single j 1) L j,
    MultiIndex.choose_eq_mul_prod_erase J L j]
  have hprod1 :
      (∏ i ∈ Finset.univ.erase j, ((J + Pi.single j 1 : MultiIndex N) i).choose (L i)) =
        ∏ i ∈ Finset.univ.erase j, (J i).choose (L i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
  rw [hprod1, show (J + Pi.single j 1 : MultiIndex N) j = J j + 1 by simp]
  cases hL : L j with
  | zero => simp
  | succ m =>
    have h1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
      MultiIndex.choose_eq_mul_prod_erase J (L - Pi.single j 1) j]
    have hprod2 :
        (∏ i ∈ Finset.univ.erase j, (J i).choose ((L - Pi.single j 1 : MultiIndex N) i)) =
          ∏ i ∈ Finset.univ.erase j, (J i).choose (L i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    rw [hprod2, show (L - Pi.single j 1 : MultiIndex N) j = m by simp [hL],
      Nat.choose_succ_succ, add_mul, add_comm]

/-- Recursive expansion of `deltaOp` upon incrementing a multi-index by `Pi.single j 1`:
`Δ_{J + e_j} g = f_y * Δ_J (∂_{x_j} g) - f_j * Δ_J (∂_y g)`. -/
theorem deltaOp_add_single {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ}
    {J : MultiIndex N} {p : (Fin N → ℝ) × ℝ}
    (hg : ContDiffAt ℝ ((J.degree + 1 : ℕ) : ℕ∞ω) g p) (j : Fin N) :
    deltaOp f g (J + Pi.single j 1) p =
      partialCoordY f p * deltaOp f (partialCoordX j g) J p -
        partialCoordX j f p * deltaOp f (partialCoordY g) J p := by
  let term : MultiIndex N → ℝ := fun L ↦
    (-1 : ℝ) ^ L.degree *
      mixedPartialDeriv (J + Pi.single j 1 - L) L.degree g p *
      monomial (fun i ↦ partialCoordX i f p) L *
      partialCoordY f p ^ ((J + Pi.single j 1).degree - L.degree)
  have h1 : partialCoordY f p * deltaOp f (partialCoordX j g) J p =
      ∑ L ∈ MultiIndex.iicFinset (J + Pi.single j 1), (J.choose L : ℝ) * term L := by
    rw [deltaOp_def, Finset.mul_sum]
    have hsub : MultiIndex.iicFinset J ⊆ MultiIndex.iicFinset (J + Pi.single j 1) := fun K hK ↦
      MultiIndex.mem_iicFinset_iff.mpr ((MultiIndex.mem_iicFinset_iff.mp hK).trans
        (le_add_of_nonneg_right fun _ ↦ Nat.zero_le _))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun K hK ↦ ?_
      have hKJ : K ≤ J := MultiIndex.mem_iicFinset_iff.mp hK
      have hKdeg : K.degree ≤ J.degree := by
        simpa [MultiIndex.degree_def] using
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (MultiIndex.le_iff K J).mp hKJ i
      have hdeg_eq : (J - K).degree + K.degree = J.degree := by
        rw [MultiIndex.degree_sub hKJ]; omega
      have hmix : mixedPartialDeriv (J - K) K.degree (partialCoordX j g) p =
          mixedPartialDeriv (J + Pi.single j 1 - K) K.degree g p := by
        rw [mixedPartialDeriv_partialCoordX hg (by simp; norm_cast; omega)]
        congr 1; ext i; have hi := (MultiIndex.le_iff K J).mp hKJ i
        simp only [Pi.add_apply, Pi.sub_apply]; omega
      have hexp : (J + Pi.single j 1).degree - K.degree = (J.degree - K.degree) + 1 := by
        rw [degree_add, degree_single]; omega
      dsimp only [term]
      rw [← hmix, hexp, pow_succ]
      ring
    · intro L _ hL
      simp [MultiIndex.choose_eq_zero_of_not_le (mt MultiIndex.mem_iicFinset_iff.mpr hL)]
  have h2 : -(partialCoordX j f p * deltaOp f (partialCoordY g) J p) =
      ∑ L ∈ MultiIndex.iicFinset (J + Pi.single j 1),
        (if 1 ≤ L j then (J.choose (L - Pi.single j 1) : ℝ) else 0) * term L := by
    have hfilt :
        (∑ L ∈ MultiIndex.iicFinset (J + Pi.single j 1),
          (if 1 ≤ L j then (J.choose (L - Pi.single j 1) : ℝ) else 0) * term L) =
        ∑ L ∈ (MultiIndex.iicFinset (J + Pi.single j 1)).filter (fun L ↦ 1 ≤ L j),
          (J.choose (L - Pi.single j 1) : ℝ) * term L := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun L _ ↦ by split_ifs <;> simp
    rw [hfilt, deltaOp_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun K ↦ K + Pi.single j 1) (fun L ↦ L - Pi.single j 1)
      ?_ ?_ ?_ ?_ ?_
    · intro K hK
      rw [Finset.mem_filter, MultiIndex.mem_iicFinset_iff]
      have hKJ : K ≤ J := MultiIndex.mem_iicFinset_iff.mp hK
      exact ⟨(MultiIndex.le_iff _ _).mpr fun i ↦
        Nat.add_le_add_right ((MultiIndex.le_iff K J).mp hKJ i) _, by simp⟩
    · intro L hL
      rw [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hL
      rw [MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff]
      intro i
      have hi := (MultiIndex.le_iff L (J + Pi.single j 1)).mp hL.1 i
      by_cases hij : i = j
      · subst hij; simp at hi ⊢; omega
      · simpa [Pi.single_eq_of_ne hij] using hi
    · intro K _; exact multiIndex_add_sub_cancel K (Pi.single j 1)
    · intro L hL
      have hLj : 1 ≤ L j := (Finset.mem_filter.mp hL).2
      ext i; by_cases hij : i = j
      · subst hij; simp; omega
      · simp [Pi.single_eq_of_ne hij]
    · intro K hK
      have hKJ : K ≤ J := MultiIndex.mem_iicFinset_iff.mp hK
      have hKdeg : K.degree ≤ J.degree := by
        simpa [MultiIndex.degree_def] using
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (MultiIndex.le_iff K J).mp hKJ i
      have hdeg_eq : (J - K).degree + K.degree = J.degree := by
        rw [MultiIndex.degree_sub hKJ]; omega
      have hmix : mixedPartialDeriv (J - K) K.degree (partialCoordY g) p =
          mixedPartialDeriv (J + Pi.single j 1 - (K + Pi.single j 1))
            (K + Pi.single j 1).degree g p := by
        rw [mixedPartialDeriv_partialCoordY hg (by simp; norm_cast; omega),
          degree_add, degree_single]
        congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega
      have hmon : partialCoordX j f p * monomial (fun i ↦ partialCoordX i f p) K =
          monomial (fun i ↦ partialCoordX i f p) (K + Pi.single j 1) := by
        rw [monomial_add_right, monomial_single, pow_one, mul_comm]
      have hdegK : (K + Pi.single j 1).degree = K.degree + 1 := by
        rw [degree_add, degree_single]
      have hexp : (J + Pi.single j 1).degree - (K + Pi.single j 1).degree =
          J.degree - K.degree := by
        rw [degree_add, degree_add, degree_single]; omega
      dsimp only [term]
      rw [multiIndex_add_sub_cancel, ← hmix, ← hmon, hexp, hdegK, pow_succ]
      ring
  have hsum : deltaOp f g (J + Pi.single j 1) p =
      ∑ L ∈ MultiIndex.iicFinset (J + Pi.single j 1),
        ((J + Pi.single j 1).choose L : ℝ) * term L := by
    rw [deltaOp_def]
    exact Finset.sum_congr rfl fun L _ ↦ by dsimp only [term]; ring
  rw [hsum, sub_eq_add_neg, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [choose_add_single J L j, Nat.cast_add, add_mul]
  split_ifs <;> simp

/-- Explicit expansion of `deltaOp` on a degree-2 multi-index `Pi.single i 1 + Pi.single j 1`. -/
theorem deltaOp_two {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hg : ContDiffAt ℝ (2 : ℕ∞ω) g p) (i j : Fin N) :
    deltaOp f g (Pi.single i 1 + Pi.single j 1) p =
      mixedPartialDeriv (Pi.single i 1 + Pi.single j 1) 0 g p * partialCoordY f p ^ 2 -
        mixedPartialDeriv (Pi.single i 1) 1 g p * partialCoordX j f p * partialCoordY f p -
        mixedPartialDeriv (Pi.single j 1) 1 g p * partialCoordX i f p * partialCoordY f p +
        mixedPartialDeriv 0 2 g p * partialCoordX i f p * partialCoordX j f p := by
  rw [deltaOp_add_single (J := Pi.single i 1) (by simpa [degree_single] using hg) j,
    deltaOp_single_one, deltaOp_single_one, partialCoordX_partialCoordX hg j i,
    add_comm (Pi.single j 1), partialCoordY_partialCoordX, partialCoordX_partialCoordY hg i,
    partialCoordY_partialCoordY]
  ring

/-- Second partial derivative identity in building-block form: `f_y^3 * y_{ij} = -Δ_{ij} f`. -/
theorem eq_yder2_deltaOp {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : ContDiffAt ℝ (2 : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (i j : Fin N) :
    partialCoordY f p ^ 3 * iterPartialDeriv (Pi.single i 1 + Pi.single j 1) y p.1 =
      -deltaOp f f (Pi.single i 1 + Pi.single j 1) p := by
  rw [eq_yder2_denfree hf hy hy_at hf_eq i j, deltaOp_two hf i j]; ring

/-- Neighborhood version of `eq_yder2_deltaOp` for differentiating into order 3. -/
theorem eventually_eq_yder2_deltaOp {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : ContDiffAt ℝ (2 : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (i j : Fin N) :
    ∀ᶠ x in 𝓝 p.1,
      partialCoordY f (x, y x) ^ 3 * iterPartialDeriv (Pi.single i 1 + Pi.single j 1) y x =
        -deltaOp f f (Pi.single i 1 + Pi.single j 1) (x, y x) := by
  filter_upwards [eventually_implicit_smooth (k := 2) hf hy hy_at hf_eq] with x hx
  exact eq_yder2_deltaOp hx.1 hx.2.1 rfl hx.2.2 i j

/-- Building-block second derivative formula specialized to `ContDiffAt.implicitFunction`. -/
theorem eq_yder2_deltaOp_implicitFunction {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p)
    (hfy : partialCoordY f p ≠ 0) (i j : Fin N) :
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction (by norm_num) if₂
    partialCoordY f p ^ 3 * iterPartialDeriv (Pi.single i 1 + Pi.single j 1) y p.1 =
      -deltaOp f f (Pi.single i 1 + Pi.single j 1) p := by
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact eq_yder2_deltaOp hf (hf.contDiffAt_implicitFunction (by norm_num) if₂)
    (hf.implicitFunction_apply_self (by norm_num) if₂)
    (hf.eventually_apply_implicitFunction (by norm_num) if₂) i j

/-- Denominator-free recursion expressed via `deltaOp f (partialCoordY f) (Pi.single j 1)`. -/
theorem lemma_denfree_deltaOp {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ} {I : MultiIndex N} (hI : 1 ≤ I.degree)
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p)
    (hy : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (j : Fin N) :
    partialCoordY f p ^ (2 * I.degree + 1) * iterPartialDeriv (I + Pi.single j 1) y p.1 =
      partialCoordY f p ^ 2 *
        partialDeriv j (fun u ↦ partialCoordY f (u, y u) ^ (2 * I.degree - 1) *
          iterPartialDeriv I y u) p.1 -
      ((2 * I.degree - 1 : ℕ) : ℝ) *
        deltaOp f (partialCoordY f) (Pi.single j 1) p *
        (partialCoordY f p ^ (2 * I.degree - 1) * iterPartialDeriv I y p.1) := by
  rw [lemma_denfree hI hf hy hy_at hf_eq j, deltaOp_single_one,
    partialCoordX_partialCoordY hf j, partialCoordY_partialCoordY]

/-! ### 6. Differentiation of Building Blocks and Third/Fourth-Order Formulae -/

private lemma eventuallyEq_partialCoordY_partialCoordX {N : ℕ} {g : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hg : ContDiffAt ℝ (2 : ℕ∞ω) g p) (m : Fin N) :
    partialCoordY (partialCoordX m g) =ᶠ[𝓝 p] partialCoordX m (partialCoordY g) := by
  filter_upwards [hg.eventually (by norm_num)] with q hq
  rw [partialCoordY_partialCoordX, partialCoordX_partialCoordY hq m]

private lemma derDelta_aux {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (k : Fin N) :
    ∀ (d : ℕ) (J : MultiIndex N), J.degree = d →
      ∀ (g : (Fin N → ℝ) × ℝ → ℝ), ContDiffAt ℝ ((d + 1 : ℕ) : ℕ∞ω) g p →
        partialCoordY f p ^ 2 * partialDeriv k (fun u ↦ deltaOp f g J (u, y u)) p.1 =
          partialCoordY f p * deltaOp f g (J + Pi.single k 1) p +
          (J.degree : ℝ) * deltaOp f (partialCoordY f) (Pi.single k 1) p * deltaOp f g J p -
          ∑ j : Fin N, (J j : ℝ) *
            deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
            deltaOp f (partialCoordY g) (J - Pi.single j 1) p := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hpair_cont : ContinuousAt (fun u ↦ (u, y u)) p.1 := continuousAt_id.prodMk hy.continuousAt
  have hfy_diff := (contDiffAt_partialCoordY hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfy_comp_diff := differentiableAt_comp_section hfy_diff hy hy_at
  have hfy_dk : partialCoordY f p * partialDeriv k (fun u ↦ partialCoordY f (u, y u)) p.1 =
      deltaOp f (partialCoordY f) (Pi.single k 1) p := by
    rw [partialCoordY_mul_partialDeriv_comp_implicit (hf.differentiableAt (by norm_num))
      hfy_diff hy hy_at hf_eq k, deltaOp_single_one]
  intro d
  induction d with
  | zero =>
    intro J hJ g hg
    obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hJ
    rw [show (fun u ↦ deltaOp f g 0 (u, y u)) = fun u ↦ g (u, y u) from
      funext fun u ↦ deltaOp_zero f g (u, y u)]
    have hstep := partialCoordY_mul_partialDeriv_comp_implicit
      (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)) hy hy_at hf_eq k
    rw [← deltaOp_single_one] at hstep
    simp only [zero_add, degree_zero, Nat.cast_zero, zero_mul, add_zero, Pi.zero_apply,
      Finset.sum_const_zero, sub_zero]
    linear_combination partialCoordY f p * hstep
  | succ d ih =>
    intro J' hJ' g hg
    have hex : ∃ m : Fin N, 1 ≤ J' m := by
      by_contra hall
      push Not at hall
      have h0 : J'.degree = 0 := by
        rw [MultiIndex.degree_def]
        exact Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hall i)
      omega
    obtain ⟨m, hm⟩ := hex
    let J : MultiIndex N := J' - Pi.single m 1
    have hJ'_eq : J' = J + Pi.single m 1 := by
      ext i; by_cases him : i = m
      · subst him; simp [J]; omega
      · simp [J, Pi.single_eq_of_ne him]
    have hJ_deg : J.degree = d := by
      have : J'.degree = J.degree + 1 := by rw [hJ'_eq, degree_add, degree_single]
      omega
    have hgm_cd : ContDiffAt ℝ ((d + 1 : ℕ) : ℕ∞ω) (partialCoordX m g) p :=
      contDiffAt_partialCoordX hg (by push_cast; ring_nf; exact le_rfl)
    have hgy_cd : ContDiffAt ℝ ((d + 1 : ℕ) : ℕ∞ω) (partialCoordY g) p :=
      contDiffAt_partialCoordY hg (by push_cast; ring_nf; exact le_rfl)
    have hne : ((d + 1 + 1 : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := fun h ↦
      ENat.natCast_ne_top (d + 1 + 1) (WithTop.coe_inj.mp h)
    have hev_add : (fun u ↦ deltaOp f g J' (u, y u)) =ᶠ[𝓝 p.1]
        fun u ↦ partialCoordY f (u, y u) * deltaOp f (partialCoordX m g) J (u, y u) -
          partialCoordX m f (u, y u) * deltaOp f (partialCoordY g) J (u, y u) := by
      have hg_ev : ∀ᶠ u in 𝓝 p.1, ContDiffAt ℝ ((d + 1 + 1 : ℕ) : ℕ∞ω) g (u, y u) :=
        hpair_cont.tendsto (hp.symm ▸ hg.eventually hne)
      filter_upwards [hg_ev] with u hu
      rw [hJ'_eq]
      exact deltaOp_add_single (J := J) (hu.of_le (by norm_cast; omega)) m
    rw [partialDeriv_congr_of_eventuallyEq hev_add]
    have hfm_diff :=
      (contDiffAt_partialCoordX (i := m) hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfm_comp_diff := differentiableAt_comp_section hfm_diff hy hy_at
    have hDgm_comp_diff := differentiableAt_comp_section
      ((contDiffAt_deltaOp_of_le (J := J) (m := 1) hf hgm_cd (Or.inr (by norm_num))
        (by rw [hJ_deg]; push_cast; ring_nf; exact le_rfl)).differentiableAt one_ne_zero) hy hy_at
    have hDgy_comp_diff := differentiableAt_comp_section
      ((contDiffAt_deltaOp_of_le (J := J) (m := 1) hf hgy_cd (Or.inr (by norm_num))
        (by rw [hJ_deg]; push_cast; ring_nf; exact le_rfl)).differentiableAt one_ne_zero) hy hy_at
    rw [partialDeriv_sub (hfy_comp_diff.fun_mul hDgm_comp_diff)
        (hfm_comp_diff.fun_mul hDgy_comp_diff),
      partialDeriv_mul hfy_comp_diff hDgm_comp_diff,
      partialDeriv_mul hfm_comp_diff hDgy_comp_diff, hp]
    have hfm_dk : partialCoordY f p * partialDeriv k (fun u ↦ partialCoordX m f (u, y u)) p.1 =
        deltaOp f (partialCoordX m f) (Pi.single k 1) p := by
      rw [partialCoordY_mul_partialDeriv_comp_implicit (hf.differentiableAt (by norm_num))
        hfm_diff hy hy_at hf_eq k, deltaOp_single_one]
    have hih_m := ih J hJ_deg (partialCoordX m g) hgm_cd
    have hih_y := ih J hJ_deg (partialCoordY g) hgy_cd
    have hrec_J' : deltaOp f g J' p =
        partialCoordY f p * deltaOp f (partialCoordX m g) J p -
          partialCoordX m f p * deltaOp f (partialCoordY g) J p := by
      rw [hJ'_eq]; exact deltaOp_add_single (J := J) (hg.of_le (by norm_cast; omega)) m
    have hrec_J'k : deltaOp f g (J' + Pi.single k 1) p =
        partialCoordY f p * deltaOp f (partialCoordX m g) (J + Pi.single k 1) p -
          partialCoordX m f p * deltaOp f (partialCoordY g) (J + Pi.single k 1) p := by
      rw [show J' + Pi.single k 1 = (J + Pi.single k 1) + Pi.single m 1 by rw [hJ'_eq]; abel]
      exact deltaOp_add_single (J := J + Pi.single k 1)
        (hg.of_le (by rw [degree_add, degree_single, hJ_deg])) m
    have hrec_fmk : deltaOp f f (Pi.single m 1 + Pi.single k 1) p =
        partialCoordY f p * deltaOp f (partialCoordX m f) (Pi.single k 1) p -
          partialCoordX m f p * deltaOp f (partialCoordY f) (Pi.single k 1) p := by
      rw [add_comm (Pi.single m 1)]
      exact deltaOp_add_single (J := Pi.single k 1) (by simpa [degree_single] using hf) m
    have hsum_combine :
        partialCoordY f p *
            (∑ j : Fin N, (J j : ℝ) * deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
              deltaOp f (partialCoordY (partialCoordX m g)) (J - Pi.single j 1) p) -
          partialCoordX m f p *
            (∑ j : Fin N, (J j : ℝ) * deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
              deltaOp f (partialCoordY (partialCoordY g)) (J - Pi.single j 1) p) +
          deltaOp f f (Pi.single m 1 + Pi.single k 1) p * deltaOp f (partialCoordY g) J p =
        ∑ j : Fin N, (J' j : ℝ) * deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
          deltaOp f (partialCoordY g) (J' - Pi.single j 1) p := by
      have hev_comm := eventuallyEq_partialCoordY_partialCoordX
        (hg.of_le (by norm_cast; omega)) m
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm_eq : ∀ j : Fin N,
          partialCoordY f p *
              ((J j : ℝ) * deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
                deltaOp f (partialCoordY (partialCoordX m g)) (J - Pi.single j 1) p) -
            partialCoordX m f p *
              ((J j : ℝ) * deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
                deltaOp f (partialCoordY (partialCoordY g)) (J - Pi.single j 1) p) =
            (J j : ℝ) * deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
              deltaOp f (partialCoordY g) (J' - Pi.single j 1) p := by
        intro j
        by_cases hJj : J j = 0
        · simp [hJj]
        · have hJj_pos : 1 ≤ J j := Nat.pos_of_ne_zero hJj
          have hidx : J' - Pi.single j 1 = (J - Pi.single j 1) + Pi.single m 1 := by
            rw [hJ'_eq]; ext i; by_cases hij : i = j
            · subst hij; by_cases him : i = m
              · subst him; simp; omega
              · simp [Pi.single_eq_of_ne him]
            · simp [Pi.single_eq_of_ne hij]
          have hsub_deg : (J - Pi.single j 1).degree + 1 ≤ d + 1 := by
            have hle : (Pi.single j 1 : MultiIndex N) ≤ J :=
              (MultiIndex.le_iff _ _).mpr fun i ↦ by
                by_cases hij : i = j
                · subst hij; simpa using hJj_pos
                · simp [Pi.single_eq_of_ne hij]
            rw [MultiIndex.degree_sub hle, degree_single, hJ_deg]; omega
          have hstep_j := deltaOp_add_single (f := f) (g := partialCoordY g)
            (J := J - Pi.single j 1) (hgy_cd.of_le (by norm_cast)) m
          rw [← hidx] at hstep_j
          rw [deltaOp_congr_of_eventuallyEq EventuallyEq.rfl hev_comm]
          linear_combination -(J j : ℝ) * deltaOp f f (Pi.single j 1 + Pi.single k 1) p * hstep_j
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_eq j]
      have hsingle_sum :
          deltaOp f f (Pi.single m 1 + Pi.single k 1) p * deltaOp f (partialCoordY g) J p =
            ∑ j : Fin N, ((Pi.single m 1 : MultiIndex N) j : ℝ) *
              deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
              deltaOp f (partialCoordY g) (J' - Pi.single j 1) p := by
        rw [Finset.sum_eq_single m]
        · simp [J]
        · intro j _ hjm; simp [Pi.single_eq_of_ne hjm]
        · intro hm_mem; exact (hm_mem (Finset.mem_univ m)).elim
      rw [hsingle_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hJ'_eq]; simp only [Pi.add_apply, Nat.cast_add]; ring
    have hdeg_cast : (J'.degree : ℝ) = (J.degree : ℝ) + 1 := by
      rw [hJ'_eq, degree_add, degree_single, Nat.cast_add, Nat.cast_one]
    linear_combination
      partialCoordY f p * hih_m - partialCoordX m f p * hih_y +
      partialCoordY f p * deltaOp f (partialCoordX m g) J p * hfy_dk -
      partialCoordY f p * deltaOp f (partialCoordY g) J p * hfm_dk -
      partialCoordY f p * hrec_J'k -
      ((J.degree : ℝ) + 1) * deltaOp f (partialCoordY f) (Pi.single k 1) p * hrec_J' -
      deltaOp f (partialCoordY f) (Pi.single k 1) p * deltaOp f g J' p * hdeg_cast +
      deltaOp f (partialCoordY g) J p * hrec_fmk - hsum_combine

/-- Differentiation formula for `deltaOp` along an implicit solution:
`f_y^2 * ∂_k (Δ_J g) = f_y * Δ_{J+k} g + |J| * Δ_k f_y * Δ_J g`
`- ∑_j J_j * Δ_{jk} f * Δ_{J-j} g_y`. -/
theorem lemma_derDelta {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ} (J : MultiIndex N) (k : Fin N)
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p)
    (hg : ContDiffAt ℝ ((J.degree + 1 : ℕ) : ℕ∞ω) g p)
    (hy : DifferentiableAt ℝ y p.1) (hy_at : y p.1 = p.2)
    (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) :
    partialCoordY f p ^ 2 * partialDeriv k (fun u ↦ deltaOp f g J (u, y u)) p.1 =
      partialCoordY f p * deltaOp f g (J + Pi.single k 1) p +
      (J.degree : ℝ) * deltaOp f (partialCoordY f) (Pi.single k 1) p * deltaOp f g J p -
      ∑ j : Fin N, (J j : ℝ) *
        deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
        deltaOp f (partialCoordY g) (J - Pi.single j 1) p :=
  derDelta_aux hf hy hy_at hf_eq k J.degree J rfl g hg

/-- Differentiation formula for `deltaOp` specialized to `ContDiffAt.implicitFunction`. -/
theorem lemma_derDelta_implicitFunction {N : ℕ} {f g : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (J : MultiIndex N) (k : Fin N)
    (hf : ContDiffAt ℝ (2 : ℕ∞ω) f p)
    (hg : ContDiffAt ℝ ((J.degree + 1 : ℕ) : ℕ∞ω) g p)
    (hfy : partialCoordY f p ≠ 0) :
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction (by norm_num) if₂
    partialCoordY f p ^ 2 * partialDeriv k (fun u ↦ deltaOp f g J (u, y u)) p.1 =
      partialCoordY f p * deltaOp f g (J + Pi.single k 1) p +
      (J.degree : ℝ) * deltaOp f (partialCoordY f) (Pi.single k 1) p * deltaOp f g J p -
      ∑ j : Fin N, (J j : ℝ) *
        deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
        deltaOp f (partialCoordY g) (J - Pi.single j 1) p := by
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact lemma_derDelta J k hf hg
    ((hf.contDiffAt_implicitFunction (by norm_num) if₂).differentiableAt (by norm_num))
    (hf.implicitFunction_apply_self (by norm_num) if₂)
    (hf.eventually_apply_implicitFunction (by norm_num) if₂)

private lemma sum_single_mul {N : ℕ} (a : Fin N) (F : Fin N → ℝ) :
    ∑ m : Fin N, ((Pi.single a 1 : MultiIndex N) m : ℝ) * F m = F a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro m _ hma; simp [Pi.single_eq_of_ne hma]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma sum_two_single_mul {N : ℕ} (a b : Fin N) (F : Fin N → ℝ) :
    ∑ m : Fin N, ((Pi.single a 1 + Pi.single b 1 : MultiIndex N) m : ℝ) * F m = F a + F b := by
  have hfn : ∀ m : Fin N, ((Pi.single a 1 + Pi.single b 1 : MultiIndex N) m : ℝ) * F m =
      ((Pi.single a 1 : MultiIndex N) m : ℝ) * F m +
      ((Pi.single b 1 : MultiIndex N) m : ℝ) * F m := fun m ↦ by
    simp only [Pi.add_apply, Nat.cast_add, add_mul]
  rw [Finset.sum_congr rfl fun m _ ↦ hfn m, Finset.sum_add_distrib,
    sum_single_mul, sum_single_mul]

private lemma sum_three_single_mul {N : ℕ} (a b c : Fin N) (F : Fin N → ℝ) :
    ∑ m : Fin N, ((Pi.single a 1 + Pi.single b 1 + Pi.single c 1 : MultiIndex N) m : ℝ) * F m =
      F a + F b + F c := by
  have hfn : ∀ m : Fin N,
      ((Pi.single a 1 + Pi.single b 1 + Pi.single c 1 : MultiIndex N) m : ℝ) * F m =
        ((Pi.single a 1 + Pi.single b 1 : MultiIndex N) m : ℝ) * F m +
        ((Pi.single c 1 : MultiIndex N) m : ℝ) * F m := fun m ↦ by
    simp only [Pi.add_apply, Nat.cast_add, add_mul]
  rw [Finset.sum_congr rfl fun m _ ↦ hfn m, Finset.sum_add_distrib,
    sum_two_single_mul, sum_single_mul]

/-- Third partial derivative formula in symmetric building-block form for a `C^3` local
implicit solution `y`. -/
theorem eq_yder3fin {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (3 : ℕ∞ω) f p) (hy : ContDiffAt ℝ (3 : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (i j k : Fin N) :
    partialCoordY f p ^ 5 *
        iterPartialDeriv (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) y p.1 =
      -partialCoordY f p * deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) p +
      deltaOp f (partialCoordY f) (Pi.single k 1) p *
        deltaOp f f (Pi.single i 1 + Pi.single j 1) p +
      deltaOp f (partialCoordY f) (Pi.single j 1) p *
        deltaOp f f (Pi.single i 1 + Pi.single k 1) p +
      deltaOp f (partialCoordY f) (Pi.single i 1) p *
        deltaOp f f (Pi.single j 1 + Pi.single k 1) p := by
  let I : MultiIndex N := Pi.single i 1 + Pi.single j 1
  have hIdeg : I.degree = 2 := by simp [I, degree_add, degree_single]
  have hden := lemma_denfree_deltaOp (I := I) (by omega) (hf.of_le (by norm_num))
    (hy.of_le (by rw [hIdeg]; norm_num)) hy_at hf_eq k
  simp only [hIdeg] at hden
  norm_num at hden
  rw [partialDeriv_congr_of_eventuallyEq (eventually_eq_yder2_deltaOp (hf.of_le (by norm_num))
    (hy.of_le (by norm_num)) hy_at hf_eq i j), partialDeriv_neg,
    eq_yder2_deltaOp (hf.of_le (by norm_num)) (hy.of_le (by norm_num)) hy_at hf_eq i j] at hden
  have hder := lemma_derDelta (f := f) (g := f) (y := y) (p := p) I k
    (hf.of_le (by norm_num)) (hf.of_le (by rw [hIdeg]; norm_num))
    (hy.differentiableAt (by norm_num)) hy_at hf_eq
  have hsum : (∑ m : Fin N, (I m : ℝ) * deltaOp f f (Pi.single m 1 + Pi.single k 1) p *
      deltaOp f (partialCoordY f) (I - Pi.single m 1) p) =
      deltaOp f f (Pi.single i 1 + Pi.single k 1) p *
        deltaOp f (partialCoordY f) (Pi.single j 1) p +
      deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
        deltaOp f (partialCoordY f) (Pi.single i 1) p := by
    rw [Finset.sum_congr rfl fun m _ ↦ mul_assoc (I m : ℝ) _ _]
    dsimp only [I]
    rw [sum_two_single_mul, show (Pi.single i 1 + Pi.single j 1 : MultiIndex N) - Pi.single i 1 =
      Pi.single j 1 by rw [add_comm, multiIndex_add_sub_cancel], multiIndex_add_sub_cancel]
  rw [hIdeg, hsum] at hder
  dsimp only [I] at hden hder
  linear_combination hden - hder

/-- Neighborhood version of `eq_yder3fin` for differentiating into order 4. -/
theorem eventually_eq_yder3fin {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (3 : ℕ∞ω) f p) (hy : ContDiffAt ℝ (3 : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (i j k : Fin N) :
    ∀ᶠ x in 𝓝 p.1,
      partialCoordY f (x, y x) ^ 5 *
          iterPartialDeriv (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) y x =
        -partialCoordY f (x, y x) *
            deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) (x, y x) +
        deltaOp f (partialCoordY f) (Pi.single k 1) (x, y x) *
          deltaOp f f (Pi.single i 1 + Pi.single j 1) (x, y x) +
        deltaOp f (partialCoordY f) (Pi.single j 1) (x, y x) *
          deltaOp f f (Pi.single i 1 + Pi.single k 1) (x, y x) +
        deltaOp f (partialCoordY f) (Pi.single i 1) (x, y x) *
          deltaOp f f (Pi.single j 1 + Pi.single k 1) (x, y x) := by
  filter_upwards [eventually_implicit_smooth (k := 3) hf hy hy_at hf_eq] with x hx
  exact eq_yder3fin hx.1 hx.2.1 rfl hx.2.2 i j k

/-- Third partial derivative formula specialized to `ContDiffAt.implicitFunction`. -/
theorem eq_yder3fin_implicitFunction {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : ContDiffAt ℝ (3 : ℕ∞ω) f p)
    (hfy : partialCoordY f p ≠ 0) (i j k : Fin N) :
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction (by norm_num) if₂
    partialCoordY f p ^ 5 *
        iterPartialDeriv (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) y p.1 =
      -partialCoordY f p * deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) p +
      deltaOp f (partialCoordY f) (Pi.single k 1) p *
        deltaOp f f (Pi.single i 1 + Pi.single j 1) p +
      deltaOp f (partialCoordY f) (Pi.single j 1) p *
        deltaOp f f (Pi.single i 1 + Pi.single k 1) p +
      deltaOp f (partialCoordY f) (Pi.single i 1) p *
        deltaOp f f (Pi.single j 1 + Pi.single k 1) p := by
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact eq_yder3fin hf (hf.contDiffAt_implicitFunction (by norm_num) if₂)
    (hf.implicitFunction_apply_self (by norm_num) if₂)
    (hf.eventually_apply_implicitFunction (by norm_num) if₂) i j k

private lemma yder4_term_contrib {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (3 : ℕ∞ω) f p) (hy : DifferentiableAt ℝ y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (a b c l : Fin N) :
    partialCoordY f p ^ 2 *
        partialDeriv l (fun u ↦ deltaOp f (partialCoordY f) (Pi.single c 1) (u, y u) *
          deltaOp f f (Pi.single a 1 + Pi.single b 1) (u, y u)) p.1 -
      5 * deltaOp f (partialCoordY f) (Pi.single l 1) p *
        (deltaOp f (partialCoordY f) (Pi.single c 1) p *
          deltaOp f f (Pi.single a 1 + Pi.single b 1) p) =
      partialCoordY f p * deltaOp f (partialCoordY f) (Pi.single c 1 + Pi.single l 1) p *
        deltaOp f f (Pi.single a 1 + Pi.single b 1) p -
      mixedPartialDeriv 0 2 f p * deltaOp f f (Pi.single c 1 + Pi.single l 1) p *
        deltaOp f f (Pi.single a 1 + Pi.single b 1) p +
      partialCoordY f p * deltaOp f (partialCoordY f) (Pi.single c 1) p *
        deltaOp f f (Pi.single a 1 + Pi.single b 1 + Pi.single l 1) p -
      2 * deltaOp f (partialCoordY f) (Pi.single c 1) p *
        deltaOp f (partialCoordY f) (Pi.single l 1) p *
        deltaOp f f (Pi.single a 1 + Pi.single b 1) p -
      deltaOp f (partialCoordY f) (Pi.single c 1) p *
        deltaOp f (partialCoordY f) (Pi.single b 1) p *
        deltaOp f f (Pi.single a 1 + Pi.single l 1) p -
      deltaOp f (partialCoordY f) (Pi.single c 1) p *
        deltaOp f (partialCoordY f) (Pi.single a 1) p *
        deltaOp f f (Pi.single b 1 + Pi.single l 1) p := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hfy2 : ContDiffAt ℝ (2 : ℕ∞ω) (partialCoordY f) p :=
    contDiffAt_partialCoordY hf (m := 2) (by norm_num)
  have h1_diff := differentiableAt_comp_section
    ((contDiffAt_deltaOp_of_le (J := Pi.single c 1) (m := 1) hf hfy2
      (Or.inr (by norm_cast))
      (by simp [degree_single]; norm_num)).differentiableAt one_ne_zero) hy hy_at
  have h2_diff := differentiableAt_comp_section
    ((contDiffAt_deltaOp (J := Pi.single a 1 + Pi.single b 1) (m := 1) hf hf
      (by simp [degree_add, degree_single]; norm_cast)).differentiableAt one_ne_zero) hy hy_at
  rw [partialDeriv_mul h1_diff h2_diff, hp]
  have hder1 := lemma_derDelta (f := f) (g := partialCoordY f) (y := y) (p := p)
    (Pi.single c 1) l (hf.of_le (by norm_num)) (by simpa [degree_single] using hfy2)
    hy hy_at hf_eq
  have hsum1 :
      (∑ j : Fin N, ((Pi.single c 1 : MultiIndex N) j : ℝ) *
        deltaOp f f (Pi.single j 1 + Pi.single l 1) p *
        deltaOp f (partialCoordY (partialCoordY f)) (Pi.single c 1 - Pi.single j 1) p) =
      deltaOp f f (Pi.single c 1 + Pi.single l 1) p * mixedPartialDeriv 0 2 f p := by
    rw [Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _, sum_single_mul, multiIndex_sub_self,
      deltaOp_zero, partialCoordY_partialCoordY]
  rw [hsum1, degree_single, Nat.cast_one, one_mul] at hder1
  have hder2 := lemma_derDelta (f := f) (g := f) (y := y) (p := p)
    (Pi.single a 1 + Pi.single b 1) l (hf.of_le (by norm_num))
    (hf.of_le (by simp [degree_add, degree_single])) hy hy_at hf_eq
  have hdeg2 : (Pi.single a 1 + Pi.single b 1 : MultiIndex N).degree = 2 := by
    simp [degree_add, degree_single]
  have hsum2 :
      (∑ j : Fin N, ((Pi.single a 1 + Pi.single b 1 : MultiIndex N) j : ℝ) *
        deltaOp f f (Pi.single j 1 + Pi.single l 1) p *
        deltaOp f (partialCoordY f) (Pi.single a 1 + Pi.single b 1 - Pi.single j 1) p) =
      deltaOp f f (Pi.single a 1 + Pi.single l 1) p *
        deltaOp f (partialCoordY f) (Pi.single b 1) p +
      deltaOp f f (Pi.single b 1 + Pi.single l 1) p *
        deltaOp f (partialCoordY f) (Pi.single a 1) p := by
    rw [Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _, sum_two_single_mul,
      show (Pi.single a 1 + Pi.single b 1 : MultiIndex N) - Pi.single a 1 = Pi.single b 1 by
        rw [add_comm, multiIndex_add_sub_cancel], multiIndex_add_sub_cancel]
  rw [hdeg2, hsum2] at hder2
  linear_combination
    deltaOp f f (Pi.single a 1 + Pi.single b 1) p * hder1 +
    deltaOp f (partialCoordY f) (Pi.single c 1) p * hder2

/-- Fourth partial derivative formula in symmetric building-block form for a `C^4` local
implicit solution `y`. -/
theorem eq_yder4 {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ}
    {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ (4 : ℕ∞ω) f p) (hy : ContDiffAt ℝ (4 : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) (i j k l : Fin N) :
    partialCoordY f p ^ 7 *
        iterPartialDeriv (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 + Pi.single l 1) y p.1 =
      -partialCoordY f p ^ 2 *
          deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 + Pi.single l 1) p +
      partialCoordY f p * (
        deltaOp f (partialCoordY f) (Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single k 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single k 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single k 1 + Pi.single l 1) p) +
      partialCoordY f p * (
        deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single j 1) p *
          deltaOp f f (Pi.single k 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single k 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single l 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1 + Pi.single k 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1 + Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single k 1 + Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single j 1) p) -
      mixedPartialDeriv 0 2 f p * (
        deltaOp f f (Pi.single i 1 + Pi.single j 1) p *
          deltaOp f f (Pi.single k 1 + Pi.single l 1) p +
        deltaOp f f (Pi.single i 1 + Pi.single k 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single l 1) p +
        deltaOp f f (Pi.single i 1 + Pi.single l 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single k 1) p) -
      2 * (
        deltaOp f (partialCoordY f) (Pi.single k 1) p *
          deltaOp f (partialCoordY f) (Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single j 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1) p *
          deltaOp f (partialCoordY f) (Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1) p *
          deltaOp f (partialCoordY f) (Pi.single k 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1) p *
          deltaOp f (partialCoordY f) (Pi.single l 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1) p *
          deltaOp f (partialCoordY f) (Pi.single k 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1) p *
          deltaOp f (partialCoordY f) (Pi.single j 1) p *
          deltaOp f f (Pi.single k 1 + Pi.single l 1) p) := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hf3 : ContDiffAt ℝ (3 : ℕ∞ω) f p := hf.of_le (by norm_num)
  have hf2 : ContDiffAt ℝ (2 : ℕ∞ω) f p := hf.of_le (by norm_num)
  have hy3 : ContDiffAt ℝ (3 : ℕ∞ω) y p.1 := hy.of_le (by norm_num)
  have hyd : DifferentiableAt ℝ y p.1 := hy.differentiableAt (by norm_num)
  let I : MultiIndex N := Pi.single i 1 + Pi.single j 1 + Pi.single k 1
  have hIdeg : I.degree = 3 := by simp [I, degree_add, degree_single]
  have hden := lemma_denfree_deltaOp (I := I) (by omega) hf2
    (hy.of_le (by rw [hIdeg]; norm_num)) hy_at hf_eq l
  simp only [hIdeg] at hden
  norm_num at hden
  rw [partialDeriv_congr_of_eventuallyEq (eventually_eq_yder3fin hf3 hy3 hy_at hf_eq i j k),
    eq_yder3fin hf3 hy3 hy_at hf_eq i j k] at hden
  have hfy_d := differentiableAt_comp_section
    ((contDiffAt_partialCoordY hf2 (m := 1) (by norm_num)).differentiableAt one_ne_zero) hyd hy_at
  have hD3_d := differentiableAt_comp_section
    ((contDiffAt_deltaOp hf hf (by rw [hIdeg]; norm_num)).differentiableAt one_ne_zero) hyd hy_at
  have hterm_d : ∀ a b c : Fin N, DifferentiableAt ℝ
      (fun u ↦ deltaOp f (partialCoordY f) (Pi.single c 1) (u, y u) *
        deltaOp f f (Pi.single a 1 + Pi.single b 1) (u, y u)) p.1 := fun a b c ↦
    (differentiableAt_comp_section
      ((contDiffAt_deltaOp_of_le hf3 (contDiffAt_partialCoordY hf3 (m := 2) (by norm_num))
        (Or.inr (by norm_num)) (by simp [degree_single]; norm_num)).differentiableAt
        one_ne_zero) hyd hy_at).fun_mul
      (differentiableAt_comp_section
        ((contDiffAt_deltaOp hf3 hf3
          (by simp [degree_add, degree_single]; norm_num)).differentiableAt one_ne_zero) hyd hy_at)
  have hneg_d := hfy_d.fun_neg.fun_mul hD3_d
  rw [partialDeriv_add ((hneg_d.fun_add (hterm_d i j k)).fun_add (hterm_d i k j)) (hterm_d j k i),
    partialDeriv_add (hneg_d.fun_add (hterm_d i j k)) (hterm_d i k j),
    partialDeriv_add hneg_d (hterm_d i j k)] at hden
  have hlead :
      partialCoordY f p ^ 2 *
          partialDeriv l (fun u ↦ -partialCoordY f (u, y u) * deltaOp f f I (u, y u)) p.1 -
        5 * deltaOp f (partialCoordY f) (Pi.single l 1) p *
          (-partialCoordY f p * deltaOp f f I p) =
        -partialCoordY f p ^ 2 * deltaOp f f (I + Pi.single l 1) p +
        partialCoordY f p * deltaOp f (partialCoordY f) (Pi.single l 1) p * deltaOp f f I p +
        partialCoordY f p * deltaOp f f (Pi.single i 1 + Pi.single l 1) p *
          deltaOp f (partialCoordY f) (Pi.single j 1 + Pi.single k 1) p +
        partialCoordY f p * deltaOp f f (Pi.single j 1 + Pi.single l 1) p *
          deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single k 1) p +
        partialCoordY f p * deltaOp f f (Pi.single k 1 + Pi.single l 1) p *
          deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single j 1) p := by
    rw [show (fun u ↦ -partialCoordY f (u, y u) * deltaOp f f I (u, y u)) =
        fun u ↦ -(partialCoordY f (u, y u) * deltaOp f f I (u, y u)) from funext fun _ ↦ by ring,
      partialDeriv_neg, partialDeriv_mul hfy_d hD3_d, hp]
    have hfy_l : partialCoordY f p * partialDeriv l (fun u ↦ partialCoordY f (u, y u)) p.1 =
        deltaOp f (partialCoordY f) (Pi.single l 1) p := by
      rw [partialCoordY_mul_partialDeriv_comp_implicit (hf2.differentiableAt (by norm_num))
        ((contDiffAt_partialCoordY hf2 (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        hyd hy_at hf_eq l, deltaOp_single_one]
    have hder3 := lemma_derDelta (f := f) (g := f) (y := y) (p := p) I l hf2
      (hf.of_le (by rw [hIdeg]; norm_num)) hyd hy_at hf_eq
    have hsum3 :
        (∑ m : Fin N, (I m : ℝ) * deltaOp f f (Pi.single m 1 + Pi.single l 1) p *
          deltaOp f (partialCoordY f) (I - Pi.single m 1) p) =
        deltaOp f f (Pi.single i 1 + Pi.single l 1) p *
          deltaOp f (partialCoordY f) (Pi.single j 1 + Pi.single k 1) p +
        deltaOp f f (Pi.single j 1 + Pi.single l 1) p *
          deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single k 1) p +
        deltaOp f f (Pi.single k 1 + Pi.single l 1) p *
          deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single j 1) p := by
      rw [Finset.sum_congr rfl fun m _ ↦ mul_assoc (I m : ℝ) _ _]
      dsimp only [I]
      rw [sum_three_single_mul,
        show (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 : MultiIndex N) - Pi.single i 1 =
          Pi.single j 1 + Pi.single k 1 by
            rw [show (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 : MultiIndex N) =
              (Pi.single j 1 + Pi.single k 1) + Pi.single i 1 by abel, multiIndex_add_sub_cancel],
        show (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 : MultiIndex N) - Pi.single j 1 =
          Pi.single i 1 + Pi.single k 1 by
            rw [show (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 : MultiIndex N) =
              (Pi.single i 1 + Pi.single k 1) + Pi.single j 1 by abel, multiIndex_add_sub_cancel],
        multiIndex_add_sub_cancel]
    rw [hIdeg, hsum3] at hder3
    linear_combination -partialCoordY f p * hder3 - deltaOp f f I p * partialCoordY f p * hfy_l
  have hc1 := yder4_term_contrib hf3 hyd hy_at hf_eq i j k l
  have hc2 := yder4_term_contrib hf3 hyd hy_at hf_eq i k j l
  have hc3 := yder4_term_contrib hf3 hyd hy_at hf_eq j k i l
  dsimp only [I] at hden hlead
  linear_combination hden + hlead + hc1 + hc2 + hc3

/-- Fourth partial derivative formula specialized to `ContDiffAt.implicitFunction`. -/
theorem eq_yder4_implicitFunction {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : ContDiffAt ℝ (4 : ℕ∞ω) f p)
    (hfy : partialCoordY f p ≠ 0) (i j k l : Fin N) :
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction (by norm_num) if₂
    partialCoordY f p ^ 7 *
        iterPartialDeriv (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 + Pi.single l 1) y p.1 =
      -partialCoordY f p ^ 2 *
          deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single k 1 + Pi.single l 1) p +
      partialCoordY f p * (
        deltaOp f (partialCoordY f) (Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single k 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single j 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single k 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single k 1 + Pi.single l 1) p) +
      partialCoordY f p * (
        deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single j 1) p *
          deltaOp f f (Pi.single k 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single k 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1 + Pi.single l 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1 + Pi.single k 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1 + Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single k 1 + Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single j 1) p) -
      mixedPartialDeriv 0 2 f p * (
        deltaOp f f (Pi.single i 1 + Pi.single j 1) p *
          deltaOp f f (Pi.single k 1 + Pi.single l 1) p +
        deltaOp f f (Pi.single i 1 + Pi.single k 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single l 1) p +
        deltaOp f f (Pi.single i 1 + Pi.single l 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single k 1) p) -
      2 * (
        deltaOp f (partialCoordY f) (Pi.single k 1) p *
          deltaOp f (partialCoordY f) (Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single j 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1) p *
          deltaOp f (partialCoordY f) (Pi.single l 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single j 1) p *
          deltaOp f (partialCoordY f) (Pi.single k 1) p *
          deltaOp f f (Pi.single i 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1) p *
          deltaOp f (partialCoordY f) (Pi.single l 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single k 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1) p *
          deltaOp f (partialCoordY f) (Pi.single k 1) p *
          deltaOp f f (Pi.single j 1 + Pi.single l 1) p +
        deltaOp f (partialCoordY f) (Pi.single i 1) p *
          deltaOp f (partialCoordY f) (Pi.single j 1) p *
          deltaOp f f (Pi.single k 1 + Pi.single l 1) p) := by
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact eq_yder4 hf (hf.contDiffAt_implicitFunction (by norm_num) if₂)
    (hf.implicitFunction_apply_self (by norm_num) if₂)
    (hf.eventually_apply_implicitFunction (by norm_num) if₂) i j k l

end

end Papers.arxiv_2212_10172
