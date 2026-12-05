module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Sirendaoreji, "A method for constructing
   Weierstrass elliptic function solutions and their degenerated solutions of the mKdV
   equation", arXiv:2210.03302 (v1), https://arxiv.org/abs/2210.03302. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03302.ProjectiveRiccatiExtended

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Degenerate Hyperbolic and Trigonometric Conversion Formulas

This module formalizes the four degenerate conversion formulas (–)
from Section 2 of `arXiv:2210.03302v1` for the Weierstrass invariants
`(g₂, g₃) = (θ² / 12, -θ³ / 216)`, together with the compiling counterexample to the printed
denominator in  (`SD40.tex:165`).

## Main declarations

- `degWeierstrassSech`, `degWeierstrassCsch`, `degWeierstrassSec`, `degWeierstrassCsc`:
  degenerate hyperbolic and trigonometric Weierstrass functions (–).
- `degWeierstrassSech_isWeierstrassODE`, `degWeierstrassCsch_isWeierstrassODE`,
  `degWeierstrassSec_isWeierstrassODE`, `degWeierstrassCsc_isWeierstrassODE`: proofs that each
  conversion formula solves `IsWeierstrassODE (θ² / 12) (-θ³ / 216)`.
- `riccatiSol4_quad_printed_counterexample`: counterexample refuting the printed `q (p + 2)²`
  denominator in  (`SD40.tex:165`).

## Source correspondence

- : `degWeierstrassSech`, `degWeierstrassSech_isWeierstrassODE`.
- : `degWeierstrassCsch`, `degWeierstrassCsch_isWeierstrassODE`.
- : `degWeierstrassSec`, `degWeierstrassSec_isWeierstrassODE`.
- : `degWeierstrassCsc`, `degWeierstrassCsc_isWeierstrassODE`.
-  (printed formula): `riccatiSol4_quad_printed_counterexample`.

## Formalization notes

- In  (`SD40.tex:165`), the quadratic term in `F(ξ)` has denominator `q(p+2)^2`
  in place of `q(p^2+2)^2`. `riccatiSol4_quad_printed_counterexample` exhibits `p = 2`, `q = 1`,
  `r = 1` with `w = degWeierstrassSec (-2)` at `ξ = 0`, where `IsWeierstrassODE` holds and all
  denominators are nonzero, yet the printed formula gives `0 = -5/16`.
-/

public section

namespace Papers.arxiv_2210_03302

/-- Degenerate `sech²` Weierstrass function for `θ > 0`:
`w(ξ) = θ / 12 - (θ / 4) / cosh²(√θ / 2 * ξ)`. -/
noncomputable def degWeierstrassSech (θ ξ : ℝ) : ℝ :=
  θ / 12 - θ / 4 / Real.cosh (Real.sqrt θ / 2 * ξ) ^ 2

/-- Degenerate `csch²` Weierstrass function for `θ > 0`:
`w(ξ) = θ / 12 + (θ / 4) / sinh²(√θ / 2 * ξ)`. -/
noncomputable def degWeierstrassCsch (θ ξ : ℝ) : ℝ :=
  θ / 12 + θ / 4 / Real.sinh (Real.sqrt θ / 2 * ξ) ^ 2

/-- Degenerate `sec²` Weierstrass function for `θ < 0`:
`w(ξ) = θ / 12 - (θ / 4) / cos²(√(-θ) / 2 * ξ)`. -/
noncomputable def degWeierstrassSec (θ ξ : ℝ) : ℝ :=
  θ / 12 - θ / 4 / Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 2

/-- Degenerate `csc²` Weierstrass function for `θ < 0`:
`w(ξ) = θ / 12 - (θ / 4) / sin²(√(-θ) / 2 * ξ)`. -/
noncomputable def degWeierstrassCsc (θ ξ : ℝ) : ℝ :=
  θ / 12 - θ / 4 / Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 2

@[simp]
lemma degWeierstrassSech_apply (θ ξ : ℝ) :
    degWeierstrassSech θ ξ = θ / 12 - θ / 4 / Real.cosh (Real.sqrt θ / 2 * ξ) ^ 2 := by
  unfold degWeierstrassSech; rfl

@[simp]
lemma degWeierstrassCsch_apply (θ ξ : ℝ) :
    degWeierstrassCsch θ ξ = θ / 12 + θ / 4 / Real.sinh (Real.sqrt θ / 2 * ξ) ^ 2 := by
  unfold degWeierstrassCsch; rfl

@[simp]
lemma degWeierstrassSec_apply (θ ξ : ℝ) :
    degWeierstrassSec θ ξ = θ / 12 - θ / 4 / Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 2 := by
  unfold degWeierstrassSec; rfl

@[simp]
lemma degWeierstrassCsc_apply (θ ξ : ℝ) :
    degWeierstrassCsc θ ξ = θ / 12 - θ / 4 / Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 2 := by
  unfold degWeierstrassCsc; rfl

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun x ↦ f x ^ 2) (2 * f ξ * f') ξ := by
  convert hf.mul hf using 1
  · ext x; simp only [Pi.mul_apply]; ring
  · ring

private lemma hasDerivAt_fun_cube {f : ℝ → ℝ} {f' ξ : ℝ} (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun x ↦ f x ^ 3) (3 * f ξ ^ 2 * f') ξ := by
  convert (hf.mul hf).mul hf using 1
  · ext x; simp only [Pi.mul_apply]; ring
  · simp only [Pi.mul_apply]; ring

/-- Explicit first derivative of `degWeierstrassSech θ`. -/
lemma degWeierstrassSech_hasDerivAt {θ : ℝ} (ξ : ℝ) :
    HasDerivAt (degWeierstrassSech θ)
      (θ / 2 * (Real.sqrt θ / 2) * Real.sinh (Real.sqrt θ / 2 * ξ) /
        Real.cosh (Real.sqrt θ / 2 * ξ) ^ 3) ξ := by
  set k : ℝ := Real.sqrt θ / 2
  have hlin : HasDerivAt (fun x ↦ k * x) k ξ := by
    simpa using (hasDerivAt_id ξ).const_mul k
  have hc : HasDerivAt (fun x ↦ Real.cosh (k * x)) (Real.sinh (k * ξ) * k) ξ :=
    (Real.hasDerivAt_cosh (k * ξ)).comp ξ hlin
  have hc2 : HasDerivAt (fun x ↦ Real.cosh (k * x) ^ 2)
      (2 * Real.cosh (k * ξ) * (Real.sinh (k * ξ) * k)) ξ :=
    hasDerivAt_fun_sq hc
  have hch0 : Real.cosh (k * ξ) ≠ 0 := (Real.cosh_pos _).ne'
  have hdiv : HasDerivAt (fun x ↦ θ / 4 / Real.cosh (k * x) ^ 2)
      ((0 * Real.cosh (k * ξ) ^ 2 - θ / 4 * (2 * Real.cosh (k * ξ) * (Real.sinh (k * ξ) * k))) /
        (Real.cosh (k * ξ) ^ 2) ^ 2) ξ :=
    (hasDerivAt_const ξ (θ / 4)).div hc2 (pow_ne_zero 2 hch0)
  have hsub := (hasDerivAt_const ξ (θ / 12)).sub hdiv
  convert hsub using 1
  · ext x; simp [degWeierstrassSech, k]
  · have hc4 : (Real.cosh (k * ξ) ^ 2) ^ 2 = Real.cosh (k * ξ) ^ 4 := by ring
    rw [hc4]
    field_simp [hch0]
    ring

/-- Conversion formula: for `θ > 0`, `degWeierstrassSech θ` solves the
Weierstrass ODE with invariants `g₂ = θ² / 12` and `g₃ = -θ³ / 216` on all of `ℝ`. -/
theorem degWeierstrassSech_isWeierstrassODE {θ : ℝ} (hθ : 0 < θ) :
    IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216) (degWeierstrassSech θ) Set.univ := by
  set k : ℝ := Real.sqrt θ / 2
  have hk2 : k ^ 2 = θ / 4 := by
    dsimp [k]
    rw [div_pow, Real.sq_sqrt hθ.le]
    ring
  have hderiv1 : ∀ ξ : ℝ, HasDerivAt (degWeierstrassSech θ)
      (θ / 2 * k * Real.sinh (k * ξ) / Real.cosh (k * ξ) ^ 3) ξ :=
    degWeierstrassSech_hasDerivAt
  have hderiv2 : ∀ ξ : ℝ, HasDerivAt (deriv (degWeierstrassSech θ))
      (θ / 2 * k ^ 2 * (Real.cosh (k * ξ) ^ 2 - 3 * Real.sinh (k * ξ) ^ 2) /
        Real.cosh (k * ξ) ^ 4) ξ := by
    intro ξ
    have heq : deriv (degWeierstrassSech θ) =
        fun x ↦ θ / 2 * k * Real.sinh (k * x) / Real.cosh (k * x) ^ 3 :=
      funext fun x ↦ (hderiv1 x).deriv
    rw [heq]
    have hlin : HasDerivAt (fun x ↦ k * x) k ξ := by
      simpa using (hasDerivAt_id ξ).const_mul k
    have hs : HasDerivAt (fun x ↦ Real.sinh (k * x)) (Real.cosh (k * ξ) * k) ξ :=
      (Real.hasDerivAt_sinh (k * ξ)).comp ξ hlin
    have hc : HasDerivAt (fun x ↦ Real.cosh (k * x)) (Real.sinh (k * ξ) * k) ξ :=
      (Real.hasDerivAt_cosh (k * ξ)).comp ξ hlin
    have hc3 : HasDerivAt (fun x ↦ Real.cosh (k * x) ^ 3)
        (3 * Real.cosh (k * ξ) ^ 2 * (Real.sinh (k * ξ) * k)) ξ :=
      hasDerivAt_fun_cube hc
    have hch0 : Real.cosh (k * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    convert (hs.const_mul (θ / 2 * k)).div hc3 (pow_ne_zero 3 hch0) using 1
    have hc6 : (Real.cosh (k * ξ) ^ 3) ^ 2 = Real.cosh (k * ξ) ^ 6 := by ring
    rw [hc6]
    field_simp [hch0]
  refine
    { differentiableOn := fun ξ _ ↦ (hderiv1 ξ).differentiableAt.differentiableWithinAt
      differentiableOn_deriv := fun ξ _ ↦ (hderiv2 ξ).differentiableAt.differentiableWithinAt
      ode_sq := ?_
      ode_second := ?_ }
  · intro ξ _
    rw [(hderiv1 ξ).deriv]
    have hch0 : Real.cosh (k * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have hid : Real.cosh (k * ξ) ^ 2 - Real.sinh (k * ξ) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hsinh2 : Real.sinh (k * ξ) ^ 2 = Real.cosh (k * ξ) ^ 2 - 1 := by linarith
    simp only [degWeierstrassSech_apply]
    change (θ / 2 * k * Real.sinh (k * ξ) / Real.cosh (k * ξ) ^ 3) ^ 2 =
      4 * (θ / 12 - θ / 4 / Real.cosh (k * ξ) ^ 2) ^ 3 -
        θ ^ 2 / 12 * (θ / 12 - θ / 4 / Real.cosh (k * ξ) ^ 2) - -θ ^ 3 / 216
    have hpow : (Real.cosh (k * ξ) ^ 3) ^ 2 = Real.cosh (k * ξ) ^ 6 := by ring
    rw [div_pow, mul_pow, mul_pow, hpow, hk2, hsinh2]
    field_simp [hch0]
    ring
  · intro ξ _
    rw [(hderiv2 ξ).deriv]
    have hch0 : Real.cosh (k * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have hid : Real.cosh (k * ξ) ^ 2 - Real.sinh (k * ξ) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hsinh2 : Real.sinh (k * ξ) ^ 2 = Real.cosh (k * ξ) ^ 2 - 1 := by linarith
    simp only [degWeierstrassSech_apply]
    change θ / 2 * k ^ 2 * (Real.cosh (k * ξ) ^ 2 - 3 * Real.sinh (k * ξ) ^ 2) /
        Real.cosh (k * ξ) ^ 4 =
      6 * (θ / 12 - θ / 4 / Real.cosh (k * ξ) ^ 2) ^ 2 - θ ^ 2 / 12 / 2
    rw [hk2, hsinh2]
    field_simp [hch0]
    ring

/-- Explicit first derivative of `degWeierstrassCsch θ` away from `ξ = 0`. -/
lemma degWeierstrassCsch_hasDerivAt {θ : ℝ} (hθ : 0 < θ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (degWeierstrassCsch θ)
      (-θ / 2 * (Real.sqrt θ / 2) * Real.cosh (Real.sqrt θ / 2 * ξ) /
        Real.sinh (Real.sqrt θ / 2 * ξ) ^ 3) ξ := by
  set k : ℝ := Real.sqrt θ / 2
  have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr hθ) (by norm_num)
  have h0 : Real.sinh (k * ξ) ≠ 0 := fun h ↦
    (mul_ne_zero hk_pos.ne' hξ) (Real.sinh_eq_zero.mp h)
  have hlin : HasDerivAt (fun x ↦ k * x) k ξ := by
    simpa using (hasDerivAt_id ξ).const_mul k
  have hs : HasDerivAt (fun x ↦ Real.sinh (k * x)) (Real.cosh (k * ξ) * k) ξ :=
    (Real.hasDerivAt_sinh (k * ξ)).comp ξ hlin
  have hs2 : HasDerivAt (fun x ↦ Real.sinh (k * x) ^ 2)
      (2 * Real.sinh (k * ξ) * (Real.cosh (k * ξ) * k)) ξ :=
    hasDerivAt_fun_sq hs
  have hdiv : HasDerivAt (fun x ↦ θ / 4 / Real.sinh (k * x) ^ 2)
      ((0 * Real.sinh (k * ξ) ^ 2 - θ / 4 * (2 * Real.sinh (k * ξ) * (Real.cosh (k * ξ) * k))) /
        (Real.sinh (k * ξ) ^ 2) ^ 2) ξ :=
    (hasDerivAt_const ξ (θ / 4)).div hs2 (pow_ne_zero 2 h0)
  have hadd := (hasDerivAt_const ξ (θ / 12)).add hdiv
  convert hadd using 1
  · ext x; simp [degWeierstrassCsch, k]
  · have hs4 : (Real.sinh (k * ξ) ^ 2) ^ 2 = Real.sinh (k * ξ) ^ 4 := by ring
    rw [hs4]
    field_simp [h0]
    ring

/-- Conversion formula: for `θ > 0`, `degWeierstrassCsch θ` solves the
Weierstrass ODE with invariants `g₂ = θ² / 12` and `g₃ = -θ³ / 216` away from `ξ = 0`. -/
theorem degWeierstrassCsch_isWeierstrassODE {θ : ℝ} (hθ : 0 < θ) :
    IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216) (degWeierstrassCsch θ) {ξ : ℝ | ξ ≠ 0} := by
  set k : ℝ := Real.sqrt θ / 2
  have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr hθ) (by norm_num)
  have hk2 : k ^ 2 = θ / 4 := by
    dsimp [k]
    rw [div_pow, Real.sq_sqrt hθ.le]
    ring
  have hsh0 : ∀ ξ : ℝ, ξ ≠ 0 → Real.sinh (k * ξ) ≠ 0 := by
    intro ξ hξ h0
    exact (mul_ne_zero hk_pos.ne' hξ) (Real.sinh_eq_zero.mp h0)
  have hderiv1 : ∀ ξ : ℝ, ξ ≠ 0 → HasDerivAt (degWeierstrassCsch θ)
      (-θ / 2 * k * Real.cosh (k * ξ) / Real.sinh (k * ξ) ^ 3) ξ :=
    fun ξ hξ ↦ degWeierstrassCsch_hasDerivAt hθ hξ
  have hderiv2 : ∀ ξ : ℝ, ξ ≠ 0 → HasDerivAt (deriv (degWeierstrassCsch θ))
      (θ / 2 * k ^ 2 * (3 * Real.cosh (k * ξ) ^ 2 - Real.sinh (k * ξ) ^ 2) /
        Real.sinh (k * ξ) ^ 4) ξ := by
    intro ξ hξ
    have hev : deriv (degWeierstrassCsch θ) =ᶠ[nhds ξ]
        fun x ↦ -θ / 2 * k * Real.cosh (k * x) / Real.sinh (k * x) ^ 3 := by
      filter_upwards [isOpen_ne.mem_nhds hξ] with x hx using (hderiv1 x hx).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hlin : HasDerivAt (fun x ↦ k * x) k ξ := by
      simpa using (hasDerivAt_id ξ).const_mul k
    have hs : HasDerivAt (fun x ↦ Real.sinh (k * x)) (Real.cosh (k * ξ) * k) ξ :=
      (Real.hasDerivAt_sinh (k * ξ)).comp ξ hlin
    have hc : HasDerivAt (fun x ↦ Real.cosh (k * x)) (Real.sinh (k * ξ) * k) ξ :=
      (Real.hasDerivAt_cosh (k * ξ)).comp ξ hlin
    have hs3 : HasDerivAt (fun x ↦ Real.sinh (k * x) ^ 3)
        (3 * Real.sinh (k * ξ) ^ 2 * (Real.cosh (k * ξ) * k)) ξ :=
      hasDerivAt_fun_cube hs
    have h0 := hsh0 ξ hξ
    convert (hc.const_mul (-θ / 2 * k)).div hs3 (pow_ne_zero 3 h0) using 1
    have hs6 : (Real.sinh (k * ξ) ^ 3) ^ 2 = Real.sinh (k * ξ) ^ 6 := by ring
    rw [hs6]
    field_simp [h0]
    ring
  refine
    { differentiableOn := fun ξ hξ ↦ (hderiv1 ξ hξ).differentiableAt.differentiableWithinAt
      differentiableOn_deriv := fun ξ hξ ↦ (hderiv2 ξ hξ).differentiableAt.differentiableWithinAt
      ode_sq := ?_
      ode_second := ?_ }
  · intro ξ hξ
    rw [(hderiv1 ξ hξ).deriv]
    have h0 := hsh0 ξ hξ
    have hid : Real.cosh (k * ξ) ^ 2 - Real.sinh (k * ξ) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hcosh2 : Real.cosh (k * ξ) ^ 2 = Real.sinh (k * ξ) ^ 2 + 1 := by linarith
    simp only [degWeierstrassCsch_apply]
    change (-θ / 2 * k * Real.cosh (k * ξ) / Real.sinh (k * ξ) ^ 3) ^ 2 =
      4 * (θ / 12 + θ / 4 / Real.sinh (k * ξ) ^ 2) ^ 3 -
        θ ^ 2 / 12 * (θ / 12 + θ / 4 / Real.sinh (k * ξ) ^ 2) - -θ ^ 3 / 216
    have hpow : (Real.sinh (k * ξ) ^ 3) ^ 2 = Real.sinh (k * ξ) ^ 6 := by ring
    rw [div_pow, mul_pow, mul_pow, hpow, hk2, hcosh2]
    field_simp [h0]
    ring
  · intro ξ hξ
    rw [(hderiv2 ξ hξ).deriv]
    have h0 := hsh0 ξ hξ
    have hid : Real.cosh (k * ξ) ^ 2 - Real.sinh (k * ξ) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hcosh2 : Real.cosh (k * ξ) ^ 2 = Real.sinh (k * ξ) ^ 2 + 1 := by linarith
    simp only [degWeierstrassCsch_apply]
    change θ / 2 * k ^ 2 * (3 * Real.cosh (k * ξ) ^ 2 - Real.sinh (k * ξ) ^ 2) /
        Real.sinh (k * ξ) ^ 4 =
      6 * (θ / 12 + θ / 4 / Real.sinh (k * ξ) ^ 2) ^ 2 - θ ^ 2 / 12 / 2
    rw [hk2, hcosh2]
    field_simp [h0]
    ring

/-- Explicit first derivative of `degWeierstrassSec θ` wherever `cos (√(-θ) / 2 * ξ) ≠ 0`. -/
lemma degWeierstrassSec_hasDerivAt {θ ξ : ℝ}
    (hcos0 : Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0) :
    HasDerivAt (degWeierstrassSec θ)
      (-θ / 2 * (Real.sqrt (-θ) / 2) * Real.sin (Real.sqrt (-θ) / 2 * ξ) /
        Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 3) ξ := by
  set k : ℝ := Real.sqrt (-θ) / 2
  have hlin : HasDerivAt (fun x ↦ k * x) k ξ := by
    simpa using (hasDerivAt_id ξ).const_mul k
  have hc : HasDerivAt (fun x ↦ Real.cos (k * x)) (-Real.sin (k * ξ) * k) ξ :=
    (Real.hasDerivAt_cos (k * ξ)).comp ξ hlin
  have hc2 : HasDerivAt (fun x ↦ Real.cos (k * x) ^ 2)
      (2 * Real.cos (k * ξ) * (-Real.sin (k * ξ) * k)) ξ :=
    hasDerivAt_fun_sq hc
  have hdiv : HasDerivAt (fun x ↦ θ / 4 / Real.cos (k * x) ^ 2)
      ((0 * Real.cos (k * ξ) ^ 2 - θ / 4 * (2 * Real.cos (k * ξ) * (-Real.sin (k * ξ) * k))) /
        (Real.cos (k * ξ) ^ 2) ^ 2) ξ :=
    (hasDerivAt_const ξ (θ / 4)).div hc2 (pow_ne_zero 2 hcos0)
  have hsub := (hasDerivAt_const ξ (θ / 12)).sub hdiv
  convert hsub using 1
  · ext x; simp [degWeierstrassSec, k]
  · have hc4 : (Real.cos (k * ξ) ^ 2) ^ 2 = Real.cos (k * ξ) ^ 4 := by ring
    rw [hc4]
    field_simp [hcos0]
    ring

/-- Conversion formula: for `θ < 0`, `degWeierstrassSec θ` solves the
Weierstrass ODE with invariants `g₂ = θ² / 12` and `g₃ = -θ³ / 216` wherever
`cos (√(-θ) / 2 * ξ) ≠ 0`. -/
theorem degWeierstrassSec_isWeierstrassODE {θ : ℝ} (hθ : θ < 0) :
    IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216) (degWeierstrassSec θ)
      {ξ : ℝ | Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0} := by
  set k : ℝ := Real.sqrt (-θ) / 2
  have hk2 : k ^ 2 = -θ / 4 := by
    dsimp [k]
    rw [div_pow, Real.sq_sqrt (neg_pos.mpr hθ).le]
    ring
  have hopen : IsOpen {ξ : ℝ | Real.cos (k * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hderiv1 : ∀ ξ : ℝ, Real.cos (k * ξ) ≠ 0 → HasDerivAt (degWeierstrassSec θ)
      (-θ / 2 * k * Real.sin (k * ξ) / Real.cos (k * ξ) ^ 3) ξ :=
    fun _ h ↦ degWeierstrassSec_hasDerivAt h
  have hderiv2 : ∀ ξ : ℝ, Real.cos (k * ξ) ≠ 0 → HasDerivAt (deriv (degWeierstrassSec θ))
      (-θ / 2 * k ^ 2 * (Real.cos (k * ξ) ^ 2 + 3 * Real.sin (k * ξ) ^ 2) /
        Real.cos (k * ξ) ^ 4) ξ := by
    intro ξ hcos0
    have hev : deriv (degWeierstrassSec θ) =ᶠ[nhds ξ]
        fun x ↦ -θ / 2 * k * Real.sin (k * x) / Real.cos (k * x) ^ 3 := by
      filter_upwards [hopen.mem_nhds hcos0] with x hx using (hderiv1 x hx).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hlin : HasDerivAt (fun x ↦ k * x) k ξ := by
      simpa using (hasDerivAt_id ξ).const_mul k
    have hs : HasDerivAt (fun x ↦ Real.sin (k * x)) (Real.cos (k * ξ) * k) ξ :=
      (Real.hasDerivAt_sin (k * ξ)).comp ξ hlin
    have hc : HasDerivAt (fun x ↦ Real.cos (k * x)) (-Real.sin (k * ξ) * k) ξ :=
      (Real.hasDerivAt_cos (k * ξ)).comp ξ hlin
    have hc3 : HasDerivAt (fun x ↦ Real.cos (k * x) ^ 3)
        (3 * Real.cos (k * ξ) ^ 2 * (-Real.sin (k * ξ) * k)) ξ :=
      hasDerivAt_fun_cube hc
    convert (hs.const_mul (-θ / 2 * k)).div hc3 (pow_ne_zero 3 hcos0) using 1
    have hc6 : (Real.cos (k * ξ) ^ 3) ^ 2 = Real.cos (k * ξ) ^ 6 := by ring
    rw [hc6]
    field_simp [hcos0]
    ring
  refine
    { differentiableOn := fun ξ hξ ↦ (hderiv1 ξ hξ).differentiableAt.differentiableWithinAt
      differentiableOn_deriv := fun ξ hξ ↦ (hderiv2 ξ hξ).differentiableAt.differentiableWithinAt
      ode_sq := ?_
      ode_second := ?_ }
  · intro ξ hcos0
    rw [(hderiv1 ξ hcos0).deriv]
    have hid : Real.sin (k * ξ) ^ 2 + Real.cos (k * ξ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hsin2 : Real.sin (k * ξ) ^ 2 = 1 - Real.cos (k * ξ) ^ 2 := by linarith
    simp only [degWeierstrassSec_apply]
    change (-θ / 2 * k * Real.sin (k * ξ) / Real.cos (k * ξ) ^ 3) ^ 2 =
      4 * (θ / 12 - θ / 4 / Real.cos (k * ξ) ^ 2) ^ 3 -
        θ ^ 2 / 12 * (θ / 12 - θ / 4 / Real.cos (k * ξ) ^ 2) - -θ ^ 3 / 216
    have hsq1 : (-θ / 2 * k * Real.sin (k * ξ) / Real.cos (k * ξ) ^ 3) ^ 2 =
        (-θ / 2) ^ 2 * k ^ 2 * Real.sin (k * ξ) ^ 2 / Real.cos (k * ξ) ^ 6 := by
      rw [div_pow]; ring
    have hc6 : Real.cos (k * ξ) ^ 6 ≠ 0 := pow_ne_zero 6 hcos0
    have hc2 : Real.cos (k * ξ) ^ 2 ≠ 0 := pow_ne_zero 2 hcos0
    rw [hsq1, hk2, hsin2]
    field_simp [hcos0, hc2, hc6]
    have hinv : (Real.cos (k * ξ))⁻¹ * Real.cos (k * ξ) = 1 := inv_mul_cancel₀ hcos0
    have hinv6 : (Real.cos (k * ξ))⁻¹ ^ 6 * Real.cos (k * ξ) ^ 2 = (Real.cos (k * ξ))⁻¹ ^ 4 := by
      calc
        (Real.cos (k * ξ))⁻¹ ^ 6 * Real.cos (k * ξ) ^ 2
            = ((Real.cos (k * ξ))⁻¹ * Real.cos (k * ξ)) ^ 2 * (Real.cos (k * ξ))⁻¹ ^ 4 := by ring
        _ = (Real.cos (k * ξ))⁻¹ ^ 4 := by rw [hinv]; ring
    linear_combination 1492992 * θ ^ 3 * hinv6
  · intro ξ hcos0
    rw [(hderiv2 ξ hcos0).deriv]
    have hid : Real.sin (k * ξ) ^ 2 + Real.cos (k * ξ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hsin2 : Real.sin (k * ξ) ^ 2 = 1 - Real.cos (k * ξ) ^ 2 := by linarith
    simp only [degWeierstrassSec_apply]
    change -θ / 2 * k ^ 2 * (Real.cos (k * ξ) ^ 2 + 3 * Real.sin (k * ξ) ^ 2) /
        Real.cos (k * ξ) ^ 4 =
      6 * (θ / 12 - θ / 4 / Real.cos (k * ξ) ^ 2) ^ 2 - θ ^ 2 / 12 / 2
    rw [hk2, hsin2]
    field_simp [hcos0]
    have hinv : (Real.cos (k * ξ))⁻¹ * Real.cos (k * ξ) = 1 := inv_mul_cancel₀ hcos0
    have hinv4 : (Real.cos (k * ξ))⁻¹ ^ 4 * Real.cos (k * ξ) ^ 2 = (Real.cos (k * ξ))⁻¹ ^ 2 := by
      calc
        (Real.cos (k * ξ))⁻¹ ^ 4 * Real.cos (k * ξ) ^ 2
            = ((Real.cos (k * ξ))⁻¹ * Real.cos (k * ξ)) ^ 2 * (Real.cos (k * ξ))⁻¹ ^ 2 := by ring
        _ = (Real.cos (k * ξ))⁻¹ ^ 2 := by rw [hinv]; ring
    linear_combination -1152 * θ ^ 2 * hinv4

/-- Explicit first derivative of `degWeierstrassCsc θ` wherever `sin (√(-θ) / 2 * ξ) ≠ 0`. -/
lemma degWeierstrassCsc_hasDerivAt {θ ξ : ℝ}
    (hsin0 : Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0) :
    HasDerivAt (degWeierstrassCsc θ)
      (θ / 2 * (Real.sqrt (-θ) / 2) * Real.cos (Real.sqrt (-θ) / 2 * ξ) /
        Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 3) ξ := by
  set k : ℝ := Real.sqrt (-θ) / 2
  have hlin : HasDerivAt (fun x ↦ k * x) k ξ := by
    simpa using (hasDerivAt_id ξ).const_mul k
  have hs : HasDerivAt (fun x ↦ Real.sin (k * x)) (Real.cos (k * ξ) * k) ξ :=
    (Real.hasDerivAt_sin (k * ξ)).comp ξ hlin
  have hs2 : HasDerivAt (fun x ↦ Real.sin (k * x) ^ 2)
      (2 * Real.sin (k * ξ) * (Real.cos (k * ξ) * k)) ξ :=
    hasDerivAt_fun_sq hs
  have hdiv : HasDerivAt (fun x ↦ θ / 4 / Real.sin (k * x) ^ 2)
      ((0 * Real.sin (k * ξ) ^ 2 - θ / 4 * (2 * Real.sin (k * ξ) * (Real.cos (k * ξ) * k))) /
        (Real.sin (k * ξ) ^ 2) ^ 2) ξ :=
    (hasDerivAt_const ξ (θ / 4)).div hs2 (pow_ne_zero 2 hsin0)
  have hsub := (hasDerivAt_const ξ (θ / 12)).sub hdiv
  convert hsub using 1
  · ext x; simp [degWeierstrassCsc, k]
  · have hs4 : (Real.sin (k * ξ) ^ 2) ^ 2 = Real.sin (k * ξ) ^ 4 := by ring
    rw [hs4]
    field_simp [hsin0]
    ring

/-- Conversion formula: for `θ < 0`, `degWeierstrassCsc θ` solves the
Weierstrass ODE with invariants `g₂ = θ² / 12` and `g₃ = -θ³ / 216` wherever
`sin (√(-θ) / 2 * ξ) ≠ 0`. -/
theorem degWeierstrassCsc_isWeierstrassODE {θ : ℝ} (hθ : θ < 0) :
    IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216) (degWeierstrassCsc θ)
      {ξ : ℝ | Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0} := by
  set k : ℝ := Real.sqrt (-θ) / 2
  have hk2 : k ^ 2 = -θ / 4 := by
    dsimp [k]
    rw [div_pow, Real.sq_sqrt (neg_pos.mpr hθ).le]
    ring
  have hopen : IsOpen {ξ : ℝ | Real.sin (k * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hderiv1 : ∀ ξ : ℝ, Real.sin (k * ξ) ≠ 0 → HasDerivAt (degWeierstrassCsc θ)
      (θ / 2 * k * Real.cos (k * ξ) / Real.sin (k * ξ) ^ 3) ξ :=
    fun _ h ↦ degWeierstrassCsc_hasDerivAt h
  have hderiv2 : ∀ ξ : ℝ, Real.sin (k * ξ) ≠ 0 → HasDerivAt (deriv (degWeierstrassCsc θ))
      (-θ / 2 * k ^ 2 * (Real.sin (k * ξ) ^ 2 + 3 * Real.cos (k * ξ) ^ 2) /
        Real.sin (k * ξ) ^ 4) ξ := by
    intro ξ hsin0
    have hev : deriv (degWeierstrassCsc θ) =ᶠ[nhds ξ]
        fun x ↦ θ / 2 * k * Real.cos (k * x) / Real.sin (k * x) ^ 3 := by
      filter_upwards [hopen.mem_nhds hsin0] with x hx using (hderiv1 x hx).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hlin : HasDerivAt (fun x ↦ k * x) k ξ := by
      simpa using (hasDerivAt_id ξ).const_mul k
    have hs : HasDerivAt (fun x ↦ Real.sin (k * x)) (Real.cos (k * ξ) * k) ξ :=
      (Real.hasDerivAt_sin (k * ξ)).comp ξ hlin
    have hc : HasDerivAt (fun x ↦ Real.cos (k * x)) (-Real.sin (k * ξ) * k) ξ :=
      (Real.hasDerivAt_cos (k * ξ)).comp ξ hlin
    have hs3 : HasDerivAt (fun x ↦ Real.sin (k * x) ^ 3)
        (3 * Real.sin (k * ξ) ^ 2 * (Real.cos (k * ξ) * k)) ξ :=
      hasDerivAt_fun_cube hs
    convert (hc.const_mul (θ / 2 * k)).div hs3 (pow_ne_zero 3 hsin0) using 1
    have hs6 : (Real.sin (k * ξ) ^ 3) ^ 2 = Real.sin (k * ξ) ^ 6 := by ring
    rw [hs6]
    field_simp [hsin0]
    ring
  refine
    { differentiableOn := fun ξ hξ ↦ (hderiv1 ξ hξ).differentiableAt.differentiableWithinAt
      differentiableOn_deriv := fun ξ hξ ↦ (hderiv2 ξ hξ).differentiableAt.differentiableWithinAt
      ode_sq := ?_
      ode_second := ?_ }
  · intro ξ hsin0
    rw [(hderiv1 ξ hsin0).deriv]
    have hid : Real.sin (k * ξ) ^ 2 + Real.cos (k * ξ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hcos2 : Real.cos (k * ξ) ^ 2 = 1 - Real.sin (k * ξ) ^ 2 := by linarith
    simp only [degWeierstrassCsc_apply]
    change (θ / 2 * k * Real.cos (k * ξ) / Real.sin (k * ξ) ^ 3) ^ 2 =
      4 * (θ / 12 - θ / 4 / Real.sin (k * ξ) ^ 2) ^ 3 -
        θ ^ 2 / 12 * (θ / 12 - θ / 4 / Real.sin (k * ξ) ^ 2) - -θ ^ 3 / 216
    have hsq1 : (θ / 2 * k * Real.cos (k * ξ) / Real.sin (k * ξ) ^ 3) ^ 2 =
        (θ / 2) ^ 2 * k ^ 2 * Real.cos (k * ξ) ^ 2 / Real.sin (k * ξ) ^ 6 := by
      rw [div_pow]; ring
    rw [hsq1, hk2, hcos2]
    field_simp [hsin0]
    have hinv : (Real.sin (k * ξ))⁻¹ * Real.sin (k * ξ) = 1 := inv_mul_cancel₀ hsin0
    have hinv6 : (Real.sin (k * ξ))⁻¹ ^ 6 * Real.sin (k * ξ) ^ 2 = (Real.sin (k * ξ))⁻¹ ^ 4 := by
      calc
        (Real.sin (k * ξ))⁻¹ ^ 6 * Real.sin (k * ξ) ^ 2
            = ((Real.sin (k * ξ))⁻¹ * Real.sin (k * ξ)) ^ 2 * (Real.sin (k * ξ))⁻¹ ^ 4 := by ring
        _ = (Real.sin (k * ξ))⁻¹ ^ 4 := by rw [hinv]; ring
    linear_combination 1492992 * θ ^ 3 * hinv6
  · intro ξ hsin0
    rw [(hderiv2 ξ hsin0).deriv]
    have hid : Real.sin (k * ξ) ^ 2 + Real.cos (k * ξ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hcos2 : Real.cos (k * ξ) ^ 2 = 1 - Real.sin (k * ξ) ^ 2 := by linarith
    simp only [degWeierstrassCsc_apply]
    change -θ / 2 * k ^ 2 * (Real.sin (k * ξ) ^ 2 + 3 * Real.cos (k * ξ) ^ 2) /
        Real.sin (k * ξ) ^ 4 =
      6 * (θ / 12 - θ / 4 / Real.sin (k * ξ) ^ 2) ^ 2 - θ ^ 2 / 12 / 2
    rw [hk2, hcos2]
    field_simp [hsin0]
    have hinv : (Real.sin (k * ξ))⁻¹ * Real.sin (k * ξ) = 1 := inv_mul_cancel₀ hsin0
    have hinv4 : (Real.sin (k * ξ))⁻¹ ^ 4 * Real.sin (k * ξ) ^ 2 = (Real.sin (k * ξ))⁻¹ ^ 2 := by
      calc
        (Real.sin (k * ξ))⁻¹ ^ 4 * Real.sin (k * ξ) ^ 2
            = ((Real.sin (k * ξ))⁻¹ * Real.sin (k * ξ)) ^ 2 * (Real.sin (k * ξ))⁻¹ ^ 2 := by ring
        _ = (Real.sin (k * ξ))⁻¹ ^ 2 := by rw [hinv]; ring
    linear_combination -1152 * θ ^ 2 * hinv4

/-- Counterexample refuting the printed quadratic identity  (`SD40.tex:165`),
which prints `q (p + 2)²` in the denominator instead of `q (p² + 2)²`.
Taking `p = 2`, `q = 1`, `r = 1`, and `w = degWeierstrassSec (-2)` at `ξ = 0`, we verify that
`IsWeierstrassODE (weierstrassG₂ 2 1) (weierstrassG₃ 2 1) w s` holds with all denominators
nonzero, yet the printed formula fails (`0 ≠ -5 / 16`). -/
theorem riccatiSol4_quad_printed_counterexample :
    let p : ℝ := 2
    let q : ℝ := 1
    let r : ℝ := 1
    let w : ℝ → ℝ := degWeierstrassSec (-2)
    let s : Set ℝ := {ξ : ℝ | Real.cos (Real.sqrt (-(-2 : ℝ)) / 2 * ξ) ≠ 0}
    IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s ∧
      (0 : ℝ) ∈ s ∧
      (p * q + 12 * w 0) * (12 * q + p ^ 2 * q + 12 * p * w 0) ≠ 0 ∧
      riccatiSol4_G p q w 0 ^ 2 ≠
        -q / p + 2 * r / p * riccatiSol4_F p q r w 0 -
          p * r ^ 2 * (p ^ 2 + 4) / (q * (p + 2) ^ 2) * riccatiSol4_F p q r w 0 ^ 2 := by
  intro p q r w s
  have hw_ode : IsWeierstrassODE (weierstrassG₂ p q) (weierstrassG₃ p q) w s := by
    have h := degWeierstrassSec_isWeierstrassODE (θ := -2) (by norm_num)
    have hg2 : ((-2 : ℝ) ^ 2 / 12) = weierstrassG₂ p q := by
      simp [weierstrassG₂_def, p, q]
    have hg3 : (-(-2 : ℝ) ^ 3 / 216) = weierstrassG₃ p q := by
      simp [weierstrassG₃_def, p, q]; norm_num
    rwa [hg2, hg3] at h
  have h0_mem : (0 : ℝ) ∈ s := by simp [s]
  have hw0 : w 0 = 1 / 3 := by
    simp only [w, degWeierstrassSec_apply, mul_zero, Real.cos_zero]
    norm_num
  have hden0 : (p * q + 12 * w 0) * (12 * q + p ^ 2 * q + 12 * p * w 0) ≠ 0 := by
    rw [hw0]
    norm_num [p, q]
  have hwp0_sq : deriv w 0 ^ 2 = 0 := by
    have h := hw_ode.ode_sq 0 h0_mem
    rw [hw0] at h
    norm_num [weierstrassG₂_def, weierstrassG₃_def, p, q] at h
    exact sq_eq_zero_iff.mpr h
  have hG0 : riccatiSol4_G p q w 0 ^ 2 = 0 := by
    simp only [riccatiSol4_G_apply]
    rw [div_pow, mul_pow, hwp0_sq]
    simp
  have hF0 : riccatiSol4_F p q r w 0 = 3 / 4 := by
    simp only [riccatiSol4_F_apply, hw0, p, q, r]
    norm_num
  refine ⟨hw_ode, h0_mem, hden0, ?_⟩
  rw [hG0, hF0]
  dsimp [p, q, r]
  norm_num

end Papers.arxiv_2210_03302
