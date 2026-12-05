/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v1),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04470.Composition

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Newton's Law of Inertia and Constant-Coefficient Dissipative Systems

This module formalizes the applications of null Lagrangians to Newton's law of inertia and
constant-coefficient dissipative systems:

1. **Newton's law of inertia**:
   the global nullity characterization `isNullLagrangian_genNullLagrangian_bc_iff`, the inertia
   null Lagrangian `inertiaNullLagrangian`, its total time derivative along `C²` trajectories
   (`deriv_inertiaNullLagrangian_along_curve`), the induced Euler–Lagrange equivalence
   `eulerLagrangeOp_compLagrangian_inertia_eq_zero_iff`, and the constant-coefficient
   characterization `isNullLagrangianOn_const_bcf_iff` together with the printed discrepancy
   witness `printedInertiaGenNull_not_null_witness`.
2. **Constant-coefficient dissipative systems**:
   the differential operator `constCoeffDissipativeOp`, exponential generating functions
   `expDissipativeGen` and `expDissipativeC`, explicit `nullEOM_expDissipative`, the null
   condition `partialSnd_expDissipativeGen_eq_partialFst_iff`, the algebraic dichotomy
   `constCoeff_nullCondition_dichotomy`, non-existence of null-derived Lagrangians for the
   undamped harmonic oscillator (`constCoeff_nullCondition_harmonicOscillator_false`,
   `not_exists_null_affineVelEOM_harmonicOscillator`), the repaired damped-oscillator null
   Lagrangian `dampedOscNullLagrangian` alongside the discrepancy witness
   `printedDampedOscNullLagrangian_not_null_witness`, and the quadratic-damping null Lagrangian
   `quadDampingNullLagrangian`.
3. **Non-vacuity witnesses**:
   explicit trajectory witnesses `dampedOscNull_witness` and `quadDampingNull_log_witness`.

## Main declarations

* `isNullLagrangian_genNullLagrangian_bc_iff`, `inertiaNullLagrangian`, `inertiaNullLagrangian_eq`,
  `isNullLagrangian_inertiaNullLagrangian`, `deriv_inertiaNullLagrangian_along_curve`,
  `deriv_inertiaNullLagrangian_along_curve_eq_zero_iff`,
  `eulerLagrangeOp_compLagrangian_inertia_eq_zero_iff`, `eulerLagrangeOp_const_bcf`,
  `isNullLagrangianOn_const_bcf_iff`, `isNullLagrangian_const_bcf_iff`,
  `printedInertiaGenNull_not_null_witness`: inertia results and constant-generating discrepancy
  witness.
* `constCoeffDissipativeOp`, `expDissipativeGen`, `expDissipativeC`, `nullEOM_expDissipative`,
  `partialSnd_expDissipativeGen_eq_partialFst_iff`, `constCoeff_nullCondition_dichotomy`,
  `constCoeff_nullCondition_harmonicOscillator_false`,
  `not_exists_null_affineVelEOM_harmonicOscillator`: general constant-coefficient analysis and
  undamped harmonic oscillator non-existence.
* `dampedOscNullLagrangian`, `dampedOscNullLagrangian_eq_genNullLagrangian`,
  `isNullLagrangian_dampedOscNullLagrangian`, `hasDerivAt_dampedOscNullLagrangian`,
  `eulerLagrangeOp_compLagrangian_dampedOscNull_eq_zero_iff`, `printedDampedOscNullLagrangian`,
  `printedDampedOscNullLagrangian_not_null_witness`, `quadDampingNullLagrangian`,
  `quadDampingNullLagrangian_eq_genNullLagrangian`, `isNullLagrangian_quadDampingNullLagrangian`,
  `hasDerivAt_quadDampingNullLagrangian`,
  `eulerLagrangeOp_compLagrangian_quadDampingNull_eq_zero_iff`: damped harmonic oscillator and
  quadratic damping cases.
* `dampedOscNull_witness`, `quadDampingNull_log_witness`: non-vacuity trajectory witnesses.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v1`,
Sections 5.1–5.2, lines 676–789):

* Section 5.1 (, lines 676–704): `isNullLagrangian_genNullLagrangian_bc_iff`,
  `inertiaNullLagrangian`, `isNullLagrangian_inertiaNullLagrangian`,
  `deriv_inertiaNullLagrangian_along_curve`, `eulerLagrangeOp_compLagrangian_inertia_eq_zero_iff`,
  `isNullLagrangianOn_const_bcf_iff`, `printedInertiaGenNull_not_null_witness`.
* Section 5.2 (–, lines 706–789): `constCoeffDissipativeOp`, `expDissipativeGen`, `expDissipativeC`,
  `nullEOM_expDissipative`, `partialSnd_expDissipativeGen_eq_partialFst_iff`,
  `constCoeff_nullCondition_dichotomy`, `constCoeff_nullCondition_harmonicOscillator_false`,
  `not_exists_null_affineVelEOM_harmonicOscillator`, `dampedOscNullLagrangian` (–
  ), `printedDampedOscNullLagrangian_not_null_witness`,
  `quadDampingNullLagrangian` (–).

## Formalization Notes

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v1`, lines
697 and 759):

* Section 5.1 (line 697): the text takes constant `B(x, t) = c₁`, `C(x, t) = c₂`, and `f(t) = c₃`
  and writes `L_null(x') = c₁ x'`. For constant `B, C, f`, the null condition  gives
  `0 = ∂_x(c₂ x) = c₂`, so `L_null` is a null Lagrangian if and only if `c₂ = 0`
  (`isNullLagrangianOn_const_bcf_iff`, witnessed by `printedInertiaGenNull_not_null_witness`),
  and `L_null(x') = c₁ x'` holds only when both `c₂ = 0` and `c₃ = 0`.
* Section 5.2 (, line 759): the printed formula omits the factor `β₀` in the
  position coefficient, writing `(x' + (1 / 2) x) B₀ exp(β₀ t / 2)` instead of
  `B₀ (x' + (β₀ / 2) x) exp(β₀ t / 2)`. For `B₀ = 1` and `β₀ = 2`, the printed Lagrangian fails
  to be null (`eulerLagrangeOp = 1 / 2` along `q t = t * exp(-t)`), whereas the repaired
  `dampedOscNullLagrangian` is globally null and yields .
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2203_04470

/-! ### 1. Newton's Law of Inertia -/

section LawOfInertia

/-- Global characterization of `genNullLagrangian B C f` as a null Lagrangian: for globally `C¹`
functions `B, C : ℝ × ℝ → ℝ` and arbitrary `f : ℝ → ℝ`, `genNullLagrangian B C f` is globally null
if and only if `partialSnd B p = partialFst (fun r ↦ r.1 * C r) p` everywhere. -/
theorem isNullLagrangian_genNullLagrangian_bc_iff {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ)
    (hB : ContDiff ℝ 1 B) (hC : ContDiff ℝ 1 C) :
    IsNullLagrangian (genNullLagrangian B C f) ↔
      ∀ p : ℝ × ℝ, partialSnd B p = partialFst (fun r ↦ r.1 * C r) p := by
  rw [isNullLagrangian_def]
  have hiff := isNullLagrangianOn_genNullLagrangian_bc_iff (U := Set.univ) isOpen_univ f
    hB.contDiffOn hC.contDiffOn
  simpa using hiff

/-- Null Lagrangian `c₁ * v` for Newton's law of inertia, obtained from `genNullLagrangian` with
`B = fun _ ↦ c₁`, `C = 0`, and `f = 0`. -/
def inertiaNullLagrangian (c₁ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  genNullLagrangian (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 0)

/-- Definitional unfolding of `inertiaNullLagrangian`. -/
theorem inertiaNullLagrangian_def (c₁ : ℝ) :
    inertiaNullLagrangian c₁ = genNullLagrangian (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 0) := (rfl)

@[simp, grind =]
theorem inertiaNullLagrangian_apply (c₁ t x v : ℝ) :
    inertiaNullLagrangian c₁ (t, x, v) = c₁ * v := by
  rw [inertiaNullLagrangian_def, genNullLagrangian_apply]
  ring

/-- Pointfree formula `inertiaNullLagrangian c₁ = fun z ↦ c₁ * z.2.2`. -/
theorem inertiaNullLagrangian_eq (c₁ : ℝ) :
    inertiaNullLagrangian c₁ = fun z ↦ c₁ * z.2.2 := by
  ext ⟨t, x, v⟩
  exact inertiaNullLagrangian_apply c₁ t x v

/-- `inertiaNullLagrangian c₁` is globally a null Lagrangian for every `c₁ : ℝ`. -/
theorem isNullLagrangian_inertiaNullLagrangian (c₁ : ℝ) :
    IsNullLagrangian (inertiaNullLagrangian c₁) := by
  rw [inertiaNullLagrangian_def, isNullLagrangian_genNullLagrangian_bc_iff _ contDiff_const
    contDiff_const]
  intro p
  simp [partialSnd_const, partialFst_const]

private lemma hasDerivAt_second_of_contDiffAt {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (deriv q) (iteratedDeriv 2 q t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hq.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt

private lemma iteratedDeriv_two_exp_ne_zero (y : ℝ) : iteratedDeriv 2 Real.exp y ≠ 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  exact (Real.exp_pos _).ne'

/-- Total time derivative of `inertiaNullLagrangian c₁` along a `C²` curve `q` at `t` equals
`c₁ * iteratedDeriv 2 q t`. -/
theorem deriv_inertiaNullLagrangian_along_curve (c₁ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ inertiaNullLagrangian c₁ (s, q s, deriv q s))
      (c₁ * iteratedDeriv 2 q t) t := by
  have heq : (fun s ↦ inertiaNullLagrangian c₁ (s, q s, deriv q s)) = fun s ↦ c₁ * deriv q s :=
    funext fun s ↦ inertiaNullLagrangian_apply c₁ s (q s) (deriv q s)
  exact heq ▸ (hasDerivAt_second_of_contDiffAt hq).const_mul c₁

/-- For `c₁ ≠ 0` and `C²` curve `q`, vanishing of the total time derivative of
`inertiaNullLagrangian c₁` along `q` at `t` is equivalent to `iteratedDeriv 2 q t = 0`. -/
theorem deriv_inertiaNullLagrangian_along_curve_eq_zero_iff {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    deriv (fun s ↦ inertiaNullLagrangian c₁ (s, q s, deriv q s)) t = 0 ↔
      iteratedDeriv 2 q t = 0 := by
  rw [(deriv_inertiaNullLagrangian_along_curve c₁ hq).deriv, mul_eq_zero, or_iff_right hc₁]

/-- Newton's law of inertia from `inertiaNullLagrangian`: for `c₁ ≠ 0`, a `C²` curve `q`, and
a `C²` outer map `F` with `iteratedDeriv 2 F (c₁ * deriv q t) ≠ 0`, the Euler–Lagrange equation for
`compLagrangian F (inertiaNullLagrangian c₁)` at `t` is equivalent to `iteratedDeriv 2 q t = 0`. -/
theorem eulerLagrangeOp_compLagrangian_inertia_eq_zero_iff {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {F : ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hF : ContDiffAt ℝ 2 F (inertiaNullLagrangian c₁ (t, q t, deriv q t)))
    (hF'' : iteratedDeriv 2 F (inertiaNullLagrangian c₁ (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (inertiaNullLagrangian c₁)) q t = 0 ↔
      iteratedDeriv 2 q t = 0 := by
  have hL_cd : ContDiff ℝ 2 (inertiaNullLagrangian c₁) :=
    inertiaNullLagrangian_eq c₁ ▸ contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  have hmom : lagMom (inertiaNullLagrangian c₁) t (q t) (deriv q t) = c₁ := by
    rw [inertiaNullLagrangian_def, lagMom_genNullLagrangian]
  have hne : lagMom (inertiaNullLagrangian c₁) t (q t) (deriv q t) *
      iteratedDeriv 2 F (inertiaNullLagrangian c₁ (t, q t, deriv q t)) ≠ 0 := by
    rw [hmom]
    exact mul_ne_zero hc₁ hF''
  rw [eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq hL_cd.contDiffAt hF
    (isNullLagrangian_inertiaNullLagrangian c₁) (mem_univ _) hne,
    deriv_inertiaNullLagrangian_along_curve_eq_zero_iff hc₁ hq]

/-- Euler–Lagrange operator on `genNullLagrangian (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃)` equals
`-c₂` along any differentiable curve `q` at `t`. -/
theorem eulerLagrangeOp_const_bcf (c₁ c₂ c₃ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) :
    eulerLagrangeOp (genNullLagrangian (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃)) q t = -c₂ := by
  rw [eulerLagrangeOp_genNullLagrangian isOpen_univ (fun _ ↦ c₃) contDiffOn_const contDiffOn_const
    hq (mem_univ _), partialSnd_const, partialFst_const]
  ring

/-- For constant `B = c₁`, `C = c₂`, and `f = c₃`, `genNullLagrangian` is null on a nonempty
open planar cylinder `{z | (z.2.1, z.1) ∈ U}` if and only if `c₂ = 0`. -/
theorem isNullLagrangianOn_const_bcf_iff {U : Set (ℝ × ℝ)} (hU : U.Nonempty)
    (c₁ c₂ c₃ : ℝ) :
    IsNullLagrangianOn (genNullLagrangian (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃))
        {z | (z.2.1, z.1) ∈ U} ↔ c₂ = 0 := by
  constructor
  · intro hnull
    obtain ⟨⟨x, t⟩, hp⟩ := hU
    have hel := hnull (fun _ ↦ x) t contDiffAt_const (by simpa using hp)
    rw [eulerLagrangeOp_const_bcf c₁ c₂ c₃ (differentiableAt_const x)] at hel
    linarith
  · intro hc₂ q t hq _
    rw [eulerLagrangeOp_const_bcf c₁ c₂ c₃ (hq.differentiableAt two_ne_zero), hc₂, neg_zero]

/-- Global characterization: `genNullLagrangian (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃)` is
globally null if and only if `c₂ = 0`. -/
theorem isNullLagrangian_const_bcf_iff (c₁ c₂ c₃ : ℝ) :
    IsNullLagrangian (genNullLagrangian (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃)) ↔ c₂ = 0 := by
  simpa [isNullLagrangian_def] using
    isNullLagrangianOn_const_bcf_iff (U := Set.univ) ⟨(0, 0), mem_univ _⟩ c₁ c₂ c₃

/-- Counterexample for constant `B = 1`, `C = 1`, `f = 0`: `genNullLagrangian` has
`eulerLagrangeOp = -1 ≠ 0` everywhere (so it is not a null Lagrangian), and along any `C²` curve
`q`, its total time derivative is `q'' + q'` rather than `q''`. -/
theorem printedInertiaGenNull_not_null_witness :
    let L : ℝ × ℝ × ℝ → ℝ := genNullLagrangian (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
    ¬ IsNullLagrangian L ∧
      (∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t →
        eulerLagrangeOp L q t = -1 ∧
          deriv (fun s ↦ L (s, q s, deriv q s)) t = iteratedDeriv 2 q t + deriv q t) := by
  dsimp only
  let L : ℝ × ℝ × ℝ → ℝ := genNullLagrangian (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
  have hnot : ¬ IsNullLagrangian L := by
    rw [isNullLagrangian_const_bcf_iff]
    exact one_ne_zero
  refine ⟨hnot, fun q t hq ↦
    ⟨eulerLagrangeOp_const_bcf 1 1 0 (hq.differentiableAt two_ne_zero), ?_⟩⟩
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
  have heq : (fun s ↦ L (s, q s, deriv q s)) = fun s ↦ deriv q s + q s := by
    ext s; simp [L, genNullLagrangian_apply]
  exact heq ▸ ((hasDerivAt_second_of_contDiffAt hq).add hq1).deriv

end LawOfInertia

/-! ### 2. Constant-Coefficient Dissipative Systems -/

section ConstantCoeffDissipative

/-- Second-order constant-coefficient dissipative differential operator:
`q''(t) + α₀ (q'(t))² + β₀ q'(t) + γ₀ q(t)`. -/
noncomputable def constCoeffDissipativeOp (α₀ β₀ γ₀ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 q t + α₀ * (deriv q t) ^ 2 + β₀ * deriv q t + γ₀ * q t

/-- Definitional unfolding of `constCoeffDissipativeOp`. -/
theorem constCoeffDissipativeOp_def (α₀ β₀ γ₀ : ℝ) (q : ℝ → ℝ) :
    constCoeffDissipativeOp α₀ β₀ γ₀ q = fun t ↦
      iteratedDeriv 2 q t + α₀ * (deriv q t) ^ 2 + β₀ * deriv q t + γ₀ * q t := (rfl)

@[simp, grind =]
theorem constCoeffDissipativeOp_apply (α₀ β₀ γ₀ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    constCoeffDissipativeOp α₀ β₀ γ₀ q t =
      iteratedDeriv 2 q t + α₀ * (deriv q t) ^ 2 + β₀ * deriv q t + γ₀ * q t := (rfl)

/-- Exponential generating function `B (x, t) = B₀ * exp(α₀ * x + (β₀ / 2) * t)`. -/
noncomputable def expDissipativeGen (B₀ α₀ β₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  B₀ * Real.exp (α₀ * p.1 + (β₀ / 2) * p.2)

/-- Definitional unfolding of `expDissipativeGen`. -/
theorem expDissipativeGen_def (B₀ α₀ β₀ : ℝ) (p : ℝ × ℝ) :
    expDissipativeGen B₀ α₀ β₀ p = B₀ * Real.exp (α₀ * p.1 + (β₀ / 2) * p.2) := (rfl)

@[simp, grind =]
theorem expDissipativeGen_apply (B₀ α₀ β₀ x t : ℝ) :
    expDissipativeGen B₀ α₀ β₀ (x, t) = B₀ * Real.exp (α₀ * x + (β₀ / 2) * t) := (rfl)

/-- Compatible exponential coefficient `C (x, t) = 2 * B₀ * (γ₀ / β₀) * exp(α₀ * x + (β₀ / 2) * t)`.
Requires `β₀ ≠ 0` to avoid division-by-zero totalization. -/
noncomputable def expDissipativeC (B₀ α₀ β₀ γ₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * B₀ * (γ₀ / β₀) * Real.exp (α₀ * p.1 + (β₀ / 2) * p.2)

/-- Definitional unfolding of `expDissipativeC`. -/
theorem expDissipativeC_def (B₀ α₀ β₀ γ₀ : ℝ) (p : ℝ × ℝ) :
    expDissipativeC B₀ α₀ β₀ γ₀ p =
      2 * B₀ * (γ₀ / β₀) * Real.exp (α₀ * p.1 + (β₀ / 2) * p.2) := (rfl)

@[simp, grind =]
theorem expDissipativeC_apply (B₀ α₀ β₀ γ₀ x t : ℝ) :
    expDissipativeC B₀ α₀ β₀ γ₀ (x, t) =
      2 * B₀ * (γ₀ / β₀) * Real.exp (α₀ * x + (β₀ / 2) * t) := (rfl)

/-- Smoothness (`C^n`) of `expDissipativeGen B₀ α₀ β₀` on `ℝ × ℝ`. -/
theorem contDiff_expDissipativeGen (n : WithTop ℕ∞) (B₀ α₀ β₀ : ℝ) :
    ContDiff ℝ n (expDissipativeGen B₀ α₀ β₀) :=
  contDiff_const.mul
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)))

/-- Smoothness (`C^n`) of `expDissipativeC B₀ α₀ β₀ γ₀` on `ℝ × ℝ`. -/
theorem contDiff_expDissipativeC (n : WithTop ℕ∞) (B₀ α₀ β₀ γ₀ : ℝ) :
    ContDiff ℝ n (expDissipativeC B₀ α₀ β₀ γ₀) :=
  contDiff_const.mul
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)))

private lemma hasDerivAt_exp_lin_fst (c a b x : ℝ) :
    HasDerivAt (fun y ↦ c * Real.exp (a * y + b)) (a * (c * Real.exp (a * x + b))) x := by
  have harg : HasDerivAt (fun y ↦ a * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  convert (harg.exp).const_mul c using 1
  ring

private lemma hasDerivAt_exp_lin_snd (c a b t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.exp (a + b * s)) (b * (c * Real.exp (a + b * t))) t := by
  have harg : HasDerivAt (fun s ↦ a + b * s) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  convert (harg.exp).const_mul c using 1
  ring

/-- Spatial partial derivative of `expDissipativeGen`. -/
@[simp, grind =]
theorem partialFst_expDissipativeGen (B₀ α₀ β₀ : ℝ) (p : ℝ × ℝ) :
    partialFst (expDissipativeGen B₀ α₀ β₀) p = α₀ * expDissipativeGen B₀ α₀ β₀ p := by
  rw [partialFst_def]
  exact (hasDerivAt_exp_lin_fst B₀ α₀ ((β₀ / 2) * p.2) p.1).deriv

/-- Time partial derivative of `expDissipativeGen`. -/
@[simp, grind =]
theorem partialSnd_expDissipativeGen (B₀ α₀ β₀ : ℝ) (p : ℝ × ℝ) :
    partialSnd (expDissipativeGen B₀ α₀ β₀) p = (β₀ / 2) * expDissipativeGen B₀ α₀ β₀ p := by
  rw [partialSnd_def]
  exact (hasDerivAt_exp_lin_snd B₀ (α₀ * p.1) (β₀ / 2) p.2).deriv

/-- Time partial derivative of `expDissipativeC`. -/
@[simp, grind =]
theorem partialSnd_expDissipativeC (B₀ α₀ β₀ γ₀ : ℝ) (p : ℝ × ℝ) :
    partialSnd (expDissipativeC B₀ α₀ β₀ γ₀) p =
      (β₀ / 2) * expDissipativeC B₀ α₀ β₀ γ₀ p := by
  rw [partialSnd_def]
  exact (hasDerivAt_exp_lin_snd (2 * B₀ * (γ₀ / β₀)) (α₀ * p.1) (β₀ / 2) p.2).deriv

/-- Spatial partial derivative of `p ↦ p.1 * expDissipativeC B₀ α₀ β₀ γ₀ p`. -/
theorem partialFst_mul_expDissipativeC (B₀ α₀ β₀ γ₀ : ℝ) (p : ℝ × ℝ) :
    partialFst (fun r ↦ r.1 * expDissipativeC B₀ α₀ β₀ γ₀ r) p =
      (1 + α₀ * p.1) * expDissipativeC B₀ α₀ β₀ γ₀ p := by
  have hC : DifferentiableAt ℝ (fun x ↦ expDissipativeC B₀ α₀ β₀ γ₀ (x, p.2)) p.1 :=
    (hasDerivAt_exp_lin_fst (2 * B₀ * (γ₀ / β₀)) α₀ ((β₀ / 2) * p.2) p.1).differentiableAt
  have hC_fst : partialFst (expDissipativeC B₀ α₀ β₀ γ₀) p =
      α₀ * expDissipativeC B₀ α₀ β₀ γ₀ p := by
    rw [partialFst_def]
    exact (hasDerivAt_exp_lin_fst (2 * B₀ * (γ₀ / β₀)) α₀ ((β₀ / 2) * p.2) p.1).deriv
  rw [partialFst_mul_fst hC, hC_fst]
  ring

/-- Explicit `nullEOM` formula for `expDissipativeGen` and `expDissipativeC` when `β₀ ≠ 0`:
`nullEOM` factors as `expDissipativeGen B₀ α₀ β₀ (q t, t) * constCoeffDissipativeOp α₀ β₀ γ₀ q t`.
-/
theorem nullEOM_expDissipative (B₀ α₀ : ℝ) {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ : ℝ) (q : ℝ → ℝ)
    (t : ℝ) :
    nullEOM (expDissipativeGen B₀ α₀ β₀) (expDissipativeC B₀ α₀ β₀ γ₀) (fun _ ↦ 0) q t =
      expDissipativeGen B₀ α₀ β₀ (q t, t) * constCoeffDissipativeOp α₀ β₀ γ₀ q t := by
  rw [nullEOM_apply, partialFst_expDissipativeGen, partialSnd_expDissipativeGen,
    partialSnd_expDissipativeC, deriv_const, expDissipativeC_apply, expDissipativeGen_apply,
    constCoeffDissipativeOp_apply]
  field_simp [hβ₀]
  ring

/-- Null condition for the exponential generating pair `(expDissipativeGen, expDissipativeC)`
when `B₀ ≠ 0` and `β₀ ≠ 0`: equivalent to `(1 + α₀ * x) * γ₀ = β₀ ^ 2 / 4`. -/
theorem partialSnd_expDissipativeGen_eq_partialFst_iff {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (α₀ : ℝ)
    {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ x t : ℝ) :
    partialSnd (expDissipativeGen B₀ α₀ β₀) (x, t) =
        partialFst (fun p ↦ p.1 * expDissipativeC B₀ α₀ β₀ γ₀ p) (x, t) ↔
      (1 + α₀ * x) * γ₀ = β₀ ^ 2 / 4 := by
  rw [partialSnd_expDissipativeGen, partialFst_mul_expDissipativeC, expDissipativeGen_apply,
    expDissipativeC_apply]
  have hexp : Real.exp (α₀ * x + β₀ / 2 * t) ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · intro h
    have hmul := mul_right_cancel₀ hexp
      (show ((β₀ / 2) * B₀) * Real.exp (α₀ * x + β₀ / 2 * t) =
        ((1 + α₀ * x) * (2 * B₀ * (γ₀ / β₀))) * Real.exp (α₀ * x + β₀ / 2 * t) by linarith)
    field_simp [hB₀, hβ₀] at hmul
    linarith
  · intro h
    have hmul : (β₀ / 2) * B₀ = (1 + α₀ * x) * (2 * B₀ * (γ₀ / β₀)) := by
      field_simp [hB₀, hβ₀]; linarith
    have hmul' := congrArg (· * Real.exp (α₀ * x + β₀ / 2 * t)) hmul
    linarith

/-- Algebraic dichotomy for the constant-coefficient null condition: if
`(1 + α₀ * x) * γ₀ = β₀ ^ 2 / 4` holds at two distinct positions `x₁ ≠ x₂`, then either
`α₀ = 0 ∧ γ₀ = β₀ ^ 2 / 4` or `α₀ ≠ 0 ∧ β₀ = 0 ∧ γ₀ = 0`. -/
theorem constCoeff_nullCondition_dichotomy {α₀ β₀ γ₀ : ℝ}
    (h : ∃ x₁ x₂, x₁ ≠ x₂ ∧ (1 + α₀ * x₁) * γ₀ = β₀ ^ 2 / 4 ∧ (1 + α₀ * x₂) * γ₀ = β₀ ^ 2 / 4) :
    (α₀ = 0 ∧ γ₀ = β₀ ^ 2 / 4) ∨ (α₀ ≠ 0 ∧ β₀ = 0 ∧ γ₀ = 0) := by
  obtain ⟨x₁, x₂, hne, h₁, h₂⟩ := h
  have hsub : α₀ * γ₀ * (x₁ - x₂) = 0 := by linarith
  have hprod : α₀ * γ₀ = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne)
  by_cases hα : α₀ = 0
  · refine Or.inl ⟨hα, ?_⟩
    subst hα
    simpa using h₁
  · have hγ : γ₀ = 0 := (mul_eq_zero.mp hprod).resolve_left hα
    have hβ : β₀ = 0 := by
      rw [hγ, mul_zero] at h₁
      have hsq : β₀ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    exact Or.inr ⟨hα, hβ, hγ⟩

/-- Specializing the constant-coefficient null condition to the undamped harmonic oscillator
(`α₀ = 0`, `β₀ = 0`) forces `γ₀ = 0`. -/
theorem constCoeff_nullCondition_harmonicOscillator_false {α₀ β₀ γ₀ x : ℝ}
    (hα : α₀ = 0) (hβ : β₀ = 0) (hcond : (1 + α₀ * x) * γ₀ = β₀ ^ 2 / 4) :
    γ₀ = 0 := by
  subst hα hβ
  linarith

/-- Undamped harmonic oscillator non-existence for general velocity-affine null Lagrangians:
on any nonempty open sets `I, J : Set ℝ`, if `B, Q : ℝ × ℝ → ℝ` are `C¹` on `I ×ˢ J` with
`partialSnd B = partialFst Q`, `B` is nonzero at some `p₀ ∈ I ×ˢ J`, and `affineVelEOM B Q q t`
reproduces `B (q t, t) * (q''(t) + γ₀ q(t))` for every `C²` curve `q` at every `t` with
`(q t, t) ∈ I ×ˢ J`, then `γ₀ = 0`. -/
theorem not_exists_null_affineVelEOM_harmonicOscillator {I J : Set ℝ} (hI : IsOpen I)
    (hJ : IsOpen J) {B Q : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B (I ×ˢ J))
    (hQ : ContDiffOn ℝ 1 Q (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd B p = partialFst Q p)
    (hBne : ∃ p₀ ∈ I ×ˢ J, B p₀ ≠ 0) {γ₀ : ℝ}
    (heom : ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → (q t, t) ∈ I ×ˢ J →
      affineVelEOM B Q q t = B (q t, t) * (iteratedDeriv 2 q t + γ₀ * q t)) :
    γ₀ = 0 := by
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hB₀⟩ := hBne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI x₀ hx₀
  have hprobe : ∀ x ∈ I, ∀ t ∈ J, ∀ v : ℝ,
      (partialFst B (x, t) * v + 2 * partialSnd B (x, t)) * v + partialSnd Q (x, t) =
        B (x, t) * γ₀ * x := by
    intro x hx t ht v
    let q : ℝ → ℝ := fun s ↦ x + v * (s - t)
    have hq_cd : ContDiff ℝ 2 q :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hq1 : ∀ s : ℝ, HasDerivAt q v s := fun s ↦ by
      convert (((hasDerivAt_id' s).sub_const t).const_mul v).const_add x using 1
      ring
    have hq_at : q t = x := by simp [q]
    have hq'_fn : deriv q = fun _ ↦ v := funext fun s ↦ (hq1 s).deriv
    have hq''_at : iteratedDeriv 2 q t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hq'_fn]
      simp
    have hmem : (q t, t) ∈ I ×ˢ J := by simpa [hq_at] using ⟨hx, ht⟩
    have he := heom q t hq_cd.contDiffAt hmem
    rw [affineVelEOM_apply, hq_at, hq'_fn, hq''_at] at he
    linarith
  have hQ_snd : ∀ x ∈ I, ∀ t ∈ J, partialSnd Q (x, t) = B (x, t) * γ₀ * x := fun x hx t ht ↦ by
    simpa using hprobe x hx t ht 0
  have hB_fst_zero : ∀ p ∈ I ×ˢ J, partialFst B p = 0 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have h0 := hprobe x hx t ht 0
    have h1 := hprobe x hx t ht 1
    have hm1 := hprobe x hx t ht (-1)
    linarith
  have hB_snd_zero : ∀ p ∈ I ×ˢ J, partialSnd B p = 0 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have h0 := hprobe x hx t ht 0
    have h1 := hprobe x hx t ht 1
    have hm1 := hprobe x hx t ht (-1)
    linarith
  have hball_sub : Metric.ball x₀ δ ×ˢ J ⊆ I ×ˢ J := prod_mono hball Subset.rfl
  have hB_const : ∀ x ∈ Metric.ball x₀ δ, B (x, t₀) = B (x₀, t₀) := fun x hx ↦
    eq_of_partialFst_eq_zero Metric.isOpen_ball (convex_ball x₀ δ) hJ (hB.mono hball_sub)
      (fun p hp ↦ hB_fst_zero p (hball_sub hp)) hx (Metric.mem_ball_self hδ) ht₀
  have hQ_fst_zero : ∀ p ∈ Metric.ball x₀ δ ×ˢ J, partialFst Q p = 0 := fun p hp ↦ by
    rw [← hclosed p (hball_sub hp)]
    exact hB_snd_zero p (hball_sub hp)
  have hQ_const : ∀ x ∈ Metric.ball x₀ δ, ∀ t ∈ J, Q (x, t) = Q (x₀, t) := fun x hx t ht ↦
    eq_of_partialFst_eq_zero Metric.isOpen_ball (convex_ball x₀ δ) hJ (hQ.mono hball_sub)
      hQ_fst_zero hx (Metric.mem_ball_self hδ) ht
  have hx₁_mem : x₀ + δ / 2 ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    simp [abs_of_pos (half_pos hδ)]
    linarith
  have hx₁_I : x₀ + δ / 2 ∈ I := hball hx₁_mem
  have hQ_snd_eq : partialSnd Q (x₀ + δ / 2, t₀) = partialSnd Q (x₀, t₀) := by
    rw [partialSnd_def, partialSnd_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hJ.mem_nhds ht₀] with t ht
    exact hQ_const (x₀ + δ / 2) hx₁_mem t ht
  rw [hQ_snd (x₀ + δ / 2) hx₁_I t₀ ht₀, hQ_snd x₀ hx₀ t₀ ht₀,
    hB_const (x₀ + δ / 2) hx₁_mem] at hQ_snd_eq
  have hmul : B (x₀, t₀) * γ₀ * (δ / 2) = 0 := by linarith
  have hδ2 : δ / 2 ≠ 0 := (half_pos hδ).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hδ2)).resolve_left hB₀

/-- Repaired null Lagrangian for the constant-coefficient damped harmonic oscillator:
`B₀ * (v + (β₀ / 2) * x) * exp((β₀ / 2) * t)`. -/
noncomputable def dampedOscNullLagrangian (B₀ β₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ B₀ * (z.2.2 + (β₀ / 2) * z.2.1) * Real.exp ((β₀ / 2) * z.1)

/-- Definitional unfolding of `dampedOscNullLagrangian`. -/
theorem dampedOscNullLagrangian_def (B₀ β₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    dampedOscNullLagrangian B₀ β₀ z =
      B₀ * (z.2.2 + (β₀ / 2) * z.2.1) * Real.exp ((β₀ / 2) * z.1) := (rfl)

@[simp, grind =]
theorem dampedOscNullLagrangian_apply (B₀ β₀ t x v : ℝ) :
    dampedOscNullLagrangian B₀ β₀ (t, x, v) =
      B₀ * (v + (β₀ / 2) * x) * Real.exp ((β₀ / 2) * t) := (rfl)

/-- Smoothness (`C^n`) of `dampedOscNullLagrangian B₀ β₀` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_dampedOscNullLagrangian (n : WithTop ℕ∞) (B₀ β₀ : ℝ) :
    ContDiff ℝ n (dampedOscNullLagrangian B₀ β₀) := by
  have heq : dampedOscNullLagrangian B₀ β₀ =
      fun z : ℝ × ℝ × ℝ ↦
        B₀ * (z.2.2 + (β₀ / 2) * z.2.1) * Real.exp ((β₀ / 2) * z.1) := rfl
  rw [heq]
  exact (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).add
    (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))

/-- Identification of `dampedOscNullLagrangian B₀ β₀` with `genNullLagrangian`. -/
theorem dampedOscNullLagrangian_eq_genNullLagrangian (B₀ β₀ : ℝ) :
    dampedOscNullLagrangian B₀ β₀ =
      genNullLagrangian (expDissipativeGen B₀ 0 β₀)
        (fun p ↦ (β₀ / 2) * B₀ * Real.exp ((β₀ / 2) * p.2)) (fun _ ↦ 0) := by
  ext ⟨t, x, v⟩
  rw [dampedOscNullLagrangian_apply, genNullLagrangian_apply, expDissipativeGen_apply,
    zero_mul, zero_add]
  ring

/-- `dampedOscNullLagrangian B₀ β₀` is globally a null Lagrangian for all `B₀, β₀ : ℝ`. -/
theorem isNullLagrangian_dampedOscNullLagrangian (B₀ β₀ : ℝ) :
    IsNullLagrangian (dampedOscNullLagrangian B₀ β₀) := by
  rw [dampedOscNullLagrangian_eq_genNullLagrangian]
  have hC : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (β₀ / 2) * B₀ * Real.exp ((β₀ / 2) * p.2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))
  rw [isNullLagrangian_genNullLagrangian_bc_iff _ (contDiff_expDissipativeGen 1 B₀ 0 β₀) hC]
  intro ⟨x, t⟩
  rw [partialSnd_expDissipativeGen, expDissipativeGen_apply, zero_mul, zero_add]
  have hC_fst : DifferentiableAt ℝ
      (fun y ↦ (β₀ / 2) * B₀ * Real.exp ((β₀ / 2) * t)) x := differentiableAt_const _
  rw [partialFst_mul_fst hC_fst]
  have hfst0 : partialFst (fun p : ℝ × ℝ ↦ (β₀ / 2) * B₀ * Real.exp ((β₀ / 2) * p.2)) (x, t) =
      0 := by
    simp [partialFst_def]
  rw [hfst0]
  ring

/-- Total time derivative of `dampedOscNullLagrangian B₀ β₀` along a `C²` curve `q` at `t`
equals `B₀ * Real.exp ((β₀ / 2) * t) * constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t`. -/
theorem hasDerivAt_dampedOscNullLagrangian (B₀ β₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ dampedOscNullLagrangian B₀ β₀ (s, q s, deriv q s))
      (B₀ * Real.exp ((β₀ / 2) * t) * constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t) t := by
  have heq : (fun s ↦ dampedOscNullLagrangian B₀ β₀ (s, q s, deriv q s)) =
      fun s ↦ (B₀ * (deriv q s + (β₀ / 2) * q s)) * Real.exp ((β₀ / 2) * s) :=
    funext fun s ↦ dampedOscNullLagrangian_apply B₀ β₀ s (q s) (deriv q s)
  rw [heq]
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
  have hlin := ((hasDerivAt_second_of_contDiffAt hq).fun_add (hq1.const_mul (β₀ / 2))).const_mul B₀
  have hexp : HasDerivAt (fun s ↦ Real.exp ((β₀ / 2) * s))
      ((β₀ / 2) * Real.exp ((β₀ / 2) * t)) t := by simpa using hasDerivAt_exp_lin_snd 1 0 (β₀ / 2) t
  convert hlin.mul hexp using 1
  rw [constCoeffDissipativeOp_apply]
  ring

/-- Damped harmonic oscillator equation from `dampedOscNullLagrangian`:
for `B₀ ≠ 0`, `C²` curve `q`, and `C²` outer map `F` with `iteratedDeriv 2 F (...) ≠ 0`, the
Euler–Lagrange equation of `compLagrangian F (dampedOscNullLagrangian B₀ β₀)` at `t` is
equivalent to `constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0`. -/
theorem eulerLagrangeOp_compLagrangian_dampedOscNull_eq_zero_iff {B₀ : ℝ} (hB₀ : B₀ ≠ 0)
    (β₀ : ℝ) {F : ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hF : ContDiffAt ℝ 2 F (dampedOscNullLagrangian B₀ β₀ (t, q t, deriv q t)))
    (hF'' : iteratedDeriv 2 F (dampedOscNullLagrangian B₀ β₀ (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (dampedOscNullLagrangian B₀ β₀)) q t = 0 ↔
      constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0 := by
  have hmom : lagMom (dampedOscNullLagrangian B₀ β₀) t (q t) (deriv q t) =
      B₀ * Real.exp ((β₀ / 2) * t) := by
    rw [dampedOscNullLagrangian_eq_genNullLagrangian, lagMom_genNullLagrangian,
      expDissipativeGen_apply, zero_mul, zero_add]
  have hfac_ne : B₀ * Real.exp ((β₀ / 2) * t) ≠ 0 := mul_ne_zero hB₀ (Real.exp_pos _).ne'
  have hne : lagMom (dampedOscNullLagrangian B₀ β₀) t (q t) (deriv q t) *
      iteratedDeriv 2 F (dampedOscNullLagrangian B₀ β₀ (t, q t, deriv q t)) ≠ 0 :=
    hmom ▸ mul_ne_zero hfac_ne hF''
  rw [eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq
    (contDiff_dampedOscNullLagrangian 2 B₀ β₀).contDiffAt hF
    (isNullLagrangian_dampedOscNullLagrangian B₀ β₀) (mem_univ _) hne,
    (hasDerivAt_dampedOscNullLagrangian B₀ β₀ hq).deriv, mul_eq_zero, or_iff_right hfac_ne]

/-- As-printed damped-oscillator expression `(v + (1 / 2) * x) * B₀ * Real.exp ((β₀ / 2) * t)`,
omitting the factor `β₀` in `(1 / 2) * x`. -/
noncomputable def printedDampedOscNullLagrangian (B₀ β₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ (z.2.2 + (1 / 2) * z.2.1) * B₀ * Real.exp ((β₀ / 2) * z.1)

/-- Definitional unfolding of `printedDampedOscNullLagrangian`. -/
theorem printedDampedOscNullLagrangian_def (B₀ β₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    printedDampedOscNullLagrangian B₀ β₀ z =
      (z.2.2 + (1 / 2) * z.2.1) * B₀ * Real.exp ((β₀ / 2) * z.1) := (rfl)

@[simp, grind =]
theorem printedDampedOscNullLagrangian_apply (B₀ β₀ t x v : ℝ) :
    printedDampedOscNullLagrangian B₀ β₀ (t, x, v) =
      (v + (1 / 2) * x) * B₀ * Real.exp ((β₀ / 2) * t) := (rfl)

private lemma dampedOsc_test_curve_deriv :
    let q : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
    (∀ s : ℝ, HasDerivAt q ((1 - s) * Real.exp (-s)) s) ∧
      (∀ s : ℝ, HasDerivAt (deriv q) ((s - 2) * Real.exp (-s)) s) ∧
      (∀ t : ℝ, constCoeffDissipativeOp 0 2 1 q t = 0) := by
  dsimp only
  let q : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
  have hq1 : ∀ s : ℝ, HasDerivAt q ((1 - s) * Real.exp (-s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id' s).neg.exp
    convert (hasDerivAt_id' s).fun_mul hexp using 1
    ring
  have hq'_fn : deriv q = fun s ↦ (1 - s) * Real.exp (-s) := funext fun s ↦ (hq1 s).deriv
  have hq2 : ∀ s : ℝ, HasDerivAt (deriv q) ((s - 2) * Real.exp (-s)) s := fun s ↦ by
    rw [hq'_fn]
    have hlin : HasDerivAt (fun r ↦ (1 : ℝ) - r) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub 1
    have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id' s).neg.exp
    convert hlin.fun_mul hexp using 1
    ring
  refine ⟨hq1, hq2, fun t ↦ ?_⟩
  rw [constCoeffDissipativeOp_apply, iteratedDeriv_succ, iteratedDeriv_one, (hq2 t).deriv, hq'_fn]
  dsimp only [q]
  ring

/-- Disproof of nullity for `printedDampedOscNullLagrangian`: for `B₀ = 1` and `β₀ = 2`, the
trajectory `q t = t * Real.exp (-t)` satisfies `constCoeffDissipativeOp 0 2 1 q t = 0`
identically, yet `eulerLagrangeOp (printedDampedOscNullLagrangian 1 2) q 0 = 1 / 2 ≠ 0` (so the
printed Lagrangian is not null) and its total time derivative at `0` equals `-1 / 2 ≠ 0`. -/
theorem printedDampedOscNullLagrangian_not_null_witness :
    let q : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
    (∀ t : ℝ, constCoeffDissipativeOp 0 2 1 q t = 0) ∧
      eulerLagrangeOp (printedDampedOscNullLagrangian 1 2) q 0 = 1 / 2 ∧
      ¬ IsNullLagrangian (printedDampedOscNullLagrangian 1 2) ∧
      deriv (fun s ↦ printedDampedOscNullLagrangian 1 2 (s, q s, deriv q s)) 0 ≠ 0 := by
  dsimp only
  let q : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
  obtain ⟨hq1, _, heom⟩ := dampedOsc_test_curve_deriv
  have hq'_fn : deriv q = fun s ↦ (1 - s) * Real.exp (-s) := funext fun s ↦ (hq1 s).deriv
  have heq_gen : printedDampedOscNullLagrangian 1 2 =
      genNullLagrangian (expDissipativeGen 1 0 2) (fun p ↦ (1 / 2) * Real.exp p.2) (fun _ ↦ 0) := by
    ext ⟨t, x, v⟩
    rw [printedDampedOscNullLagrangian_apply, genNullLagrangian_apply, expDissipativeGen_apply,
      zero_mul, zero_add, show (2 : ℝ) / 2 * t = t by ring]
    ring
  have hel : eulerLagrangeOp (printedDampedOscNullLagrangian 1 2) q 0 = 1 / 2 := by
    have hC : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.exp p.2) Set.univ :=
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd)).contDiffOn
    rw [heq_gen, eulerLagrangeOp_genNullLagrangian isOpen_univ (fun _ ↦ 0)
      (contDiff_expDissipativeGen 1 1 0 2).contDiffOn hC (hq1 0).differentiableAt (mem_univ _),
      partialSnd_expDissipativeGen, expDissipativeGen_apply]
    have hfst : partialFst (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.exp p.2) (q 0, 0) = 0 := by
      simp [partialFst_def]
    rw [hfst]
    norm_num
  have hnot : ¬ IsNullLagrangian (printedDampedOscNullLagrangian 1 2) := by
    intro hnull
    have hcd : ContDiff ℝ 2 q := contDiff_id.mul (Real.contDiff_exp.comp contDiff_neg)
    have h0 := hnull q 0 hcd.contDiffAt (mem_univ _)
    linarith
  have hderiv : deriv (fun s ↦ printedDampedOscNullLagrangian 1 2 (s, q s, deriv q s)) 0 ≠ 0 := by
    have hval : (fun s ↦ printedDampedOscNullLagrangian 1 2 (s, q s, deriv q s)) =
        fun s ↦ 1 - (1 / 2) * s := by
      ext s
      rw [printedDampedOscNullLagrangian_apply, hq'_fn]
      dsimp only [q]
      have hexp_mul : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [show (2 : ℝ) / 2 * s = s by ring]
      calc
        ((1 - s) * Real.exp (-s) + 1 / 2 * (s * Real.exp (-s))) * 1 * Real.exp s
            = (1 - 1 / 2 * s) * (Real.exp (-s) * Real.exp s) := by ring
        _ = 1 - 1 / 2 * s := by rw [hexp_mul, mul_one]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - (1 / 2) * s) (-(1 / 2)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_id' (0 : ℝ)).const_mul (1 / 2))).congr_deriv (by ring)
    rw [hval, hd.deriv]
    norm_num
  exact ⟨heom, hel, hnot, hderiv⟩

/-- Null Lagrangian for the constant-coefficient quadratic-damping system:
`B₀ * v * exp(α₀ * x)`. -/
noncomputable def quadDampingNullLagrangian (B₀ α₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ B₀ * z.2.2 * Real.exp (α₀ * z.2.1)

/-- Definitional unfolding of `quadDampingNullLagrangian`. -/
theorem quadDampingNullLagrangian_def (B₀ α₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    quadDampingNullLagrangian B₀ α₀ z = B₀ * z.2.2 * Real.exp (α₀ * z.2.1) := (rfl)

@[simp, grind =]
theorem quadDampingNullLagrangian_apply (B₀ α₀ t x v : ℝ) :
    quadDampingNullLagrangian B₀ α₀ (t, x, v) = B₀ * v * Real.exp (α₀ * x) := (rfl)

/-- Smoothness (`C^n`) of `quadDampingNullLagrangian B₀ α₀` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_quadDampingNullLagrangian (n : WithTop ℕ∞) (B₀ α₀ : ℝ) :
    ContDiff ℝ n (quadDampingNullLagrangian B₀ α₀) := by
  have heq : quadDampingNullLagrangian B₀ α₀ =
      fun z : ℝ × ℝ × ℝ ↦ B₀ * z.2.2 * Real.exp (α₀ * z.2.1) := rfl
  rw [heq]
  exact (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))

/-- Identification of `quadDampingNullLagrangian B₀ α₀` with `genNullLagrangian`. -/
theorem quadDampingNullLagrangian_eq_genNullLagrangian (B₀ α₀ : ℝ) :
    quadDampingNullLagrangian B₀ α₀ =
      genNullLagrangian (expDissipativeGen B₀ α₀ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  ext ⟨t, x, v⟩
  rw [quadDampingNullLagrangian_apply, genNullLagrangian_apply, expDissipativeGen_apply]
  simp only [zero_div, zero_mul, add_zero]
  ring

/-- `quadDampingNullLagrangian B₀ α₀` is globally a null Lagrangian for all `B₀, α₀ : ℝ`. -/
theorem isNullLagrangian_quadDampingNullLagrangian (B₀ α₀ : ℝ) :
    IsNullLagrangian (quadDampingNullLagrangian B₀ α₀) := by
  rw [quadDampingNullLagrangian_eq_genNullLagrangian,
    isNullLagrangian_genNullLagrangian_bc_iff _ (contDiff_expDissipativeGen 1 B₀ α₀ 0)
      contDiff_const]
  intro p
  rw [partialSnd_expDissipativeGen]
  simp [partialFst_const]

/-- Total time derivative of `quadDampingNullLagrangian B₀ α₀` along a `C²` curve `q` at `t`
equals `B₀ * Real.exp (α₀ * q t) * constCoeffDissipativeOp α₀ 0 0 q t`. -/
theorem hasDerivAt_quadDampingNullLagrangian (B₀ α₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ quadDampingNullLagrangian B₀ α₀ (s, q s, deriv q s))
      (B₀ * Real.exp (α₀ * q t) * constCoeffDissipativeOp α₀ 0 0 q t) t := by
  have heq : (fun s ↦ quadDampingNullLagrangian B₀ α₀ (s, q s, deriv q s)) =
      fun s ↦ (B₀ * deriv q s) * Real.exp (α₀ * q s) :=
    funext fun s ↦ quadDampingNullLagrangian_apply B₀ α₀ s (q s) (deriv q s)
  rw [heq]
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
  have hexp : HasDerivAt (fun s ↦ Real.exp (α₀ * q s))
      (α₀ * deriv q t * Real.exp (α₀ * q t)) t := by
    convert (hq1.const_mul α₀).exp using 1; ring
  convert ((hasDerivAt_second_of_contDiffAt hq).const_mul B₀).mul hexp using 1
  rw [constCoeffDissipativeOp_apply]; ring

/-- Quadratic damping equation from `quadDampingNullLagrangian`:
for `B₀ ≠ 0`, `C²` curve `q`, and `C²` outer map `F` with `iteratedDeriv 2 F (...) ≠ 0`, the
Euler–Lagrange equation of `compLagrangian F (quadDampingNullLagrangian B₀ α₀)` at `t` is
equivalent to `constCoeffDissipativeOp α₀ 0 0 q t = 0`. -/
theorem eulerLagrangeOp_compLagrangian_quadDampingNull_eq_zero_iff {B₀ : ℝ} (hB₀ : B₀ ≠ 0)
    (α₀ : ℝ) {F : ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hF : ContDiffAt ℝ 2 F (quadDampingNullLagrangian B₀ α₀ (t, q t, deriv q t)))
    (hF'' : iteratedDeriv 2 F (quadDampingNullLagrangian B₀ α₀ (t, q t, deriv q t)) ≠ 0) :
    eulerLagrangeOp (compLagrangian F (quadDampingNullLagrangian B₀ α₀)) q t = 0 ↔
      constCoeffDissipativeOp α₀ 0 0 q t = 0 := by
  have hmom : lagMom (quadDampingNullLagrangian B₀ α₀) t (q t) (deriv q t) =
      B₀ * Real.exp (α₀ * q t) := by
    rw [quadDampingNullLagrangian_eq_genNullLagrangian, lagMom_genNullLagrangian,
      expDissipativeGen_apply, zero_div, zero_mul, add_zero]
  have hfac_ne : B₀ * Real.exp (α₀ * q t) ≠ 0 := mul_ne_zero hB₀ (Real.exp_pos _).ne'
  have hne : lagMom (quadDampingNullLagrangian B₀ α₀) t (q t) (deriv q t) *
      iteratedDeriv 2 F (quadDampingNullLagrangian B₀ α₀ (t, q t, deriv q t)) ≠ 0 :=
    hmom ▸ mul_ne_zero hfac_ne hF''
  rw [eulerLagrangeOp_compLagrangian_eq_zero_iff_deriv_eq_zero hq
    (contDiff_quadDampingNullLagrangian 2 B₀ α₀).contDiffAt hF
    (isNullLagrangian_quadDampingNullLagrangian B₀ α₀) (mem_univ _) hne,
    (hasDerivAt_quadDampingNullLagrangian B₀ α₀ hq).deriv, mul_eq_zero, or_iff_right hfac_ne]

end ConstantCoeffDissipative

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `dampedOscNullLagrangian`: for `B₀ = 1`, `β₀ = 2`, along
`q t = t * Real.exp (-t)`, `dampedOscNullLagrangian 1 2` is globally null, evaluates to `1 ≠ 0`
along `q`, `constCoeffDissipativeOp 0 2 1 q t = 0` identically, and
`eulerLagrangeOp (compLagrangian Real.exp (dampedOscNullLagrangian 1 2)) q t = 0` identically. -/
theorem dampedOscNull_witness :
    let L : ℝ × ℝ × ℝ → ℝ := dampedOscNullLagrangian 1 2
    let q : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
    IsNullLagrangian L ∧
      (∀ t : ℝ, L (t, q t, deriv q t) = 1) ∧
      (∀ t : ℝ, constCoeffDissipativeOp 0 2 1 q t = 0) ∧
      (∀ t : ℝ, eulerLagrangeOp (compLagrangian Real.exp L) q t = 0) := by
  dsimp only
  let L : ℝ × ℝ × ℝ → ℝ := dampedOscNullLagrangian 1 2
  let q : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
  obtain ⟨hq1, _, heom⟩ := dampedOsc_test_curve_deriv
  have hq'_fn : deriv q = fun s ↦ (1 - s) * Real.exp (-s) := funext fun s ↦ (hq1 s).deriv
  have hval : ∀ t : ℝ, L (t, q t, deriv q t) = 1 := fun t ↦ by
    dsimp only [L]
    rw [dampedOscNullLagrangian_apply, hq'_fn]
    dsimp only [q]
    have hexp : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show (2 : ℝ) / 2 = 1 by norm_num]
    calc
      1 * ((1 - t) * Real.exp (-t) + 1 * (t * Real.exp (-t))) * Real.exp (1 * t)
          = Real.exp (-t) * Real.exp t := by ring_nf
      _ = 1 := hexp
  have hcd : ContDiff ℝ 2 q := contDiff_id.mul (Real.contDiff_exp.comp contDiff_neg)
  refine ⟨isNullLagrangian_dampedOscNullLagrangian 1 2, hval, heom, fun t ↦ ?_⟩
  rw [eulerLagrangeOp_compLagrangian_dampedOscNull_eq_zero_iff one_ne_zero 2 hcd.contDiffAt
    Real.contDiff_exp.contDiffAt (iteratedDeriv_two_exp_ne_zero _)]
  simpa [show (2 : ℝ) ^ 2 / 4 = 1 by norm_num] using heom t

/-- Non-vacuity witness for `quadDampingNullLagrangian`: for `B₀ = 1`, `α₀ = 1`, along
`q t = Real.log (t + 1)` on `{t | -1 < t}`, `quadDampingNullLagrangian 1 1` is globally null,
evaluates to `1 ≠ 0` along `q` at `t = 0`, `constCoeffDissipativeOp 1 0 0 q t = 0`, and
`eulerLagrangeOp (compLagrangian Real.exp L) q t = 0` for `-1 < t`. -/
theorem quadDampingNull_log_witness :
    let L : ℝ × ℝ × ℝ → ℝ := quadDampingNullLagrangian 1 1
    let q : ℝ → ℝ := fun s ↦ Real.log (s + 1)
    IsNullLagrangian L ∧
      L (0, q 0, deriv q 0) = 1 ∧
      (∀ t : ℝ, -1 < t → constCoeffDissipativeOp 1 0 0 q t = 0) ∧
      (∀ t : ℝ, -1 < t → eulerLagrangeOp (compLagrangian Real.exp L) q t = 0) := by
  dsimp only
  let L : ℝ × ℝ × ℝ → ℝ := quadDampingNullLagrangian 1 1
  let q : ℝ → ℝ := fun s ↦ Real.log (s + 1)
  have hq_ev : ∀ t : ℝ, -1 < t → deriv q =ᶠ[𝓝 t] fun s ↦ (s + 1)⁻¹ := fun t ht ↦ by
    filter_upwards [(isOpen_Ioi (a := (-1 : ℝ))).mem_nhds ht] with s (hs : -1 < s)
    have hd : HasDerivAt q (s + 1)⁻¹ s := by
      simpa [q, Function.comp_def] using
        (Real.hasDerivAt_log (by linarith : s + 1 ≠ 0)).comp s ((hasDerivAt_id' s).add_const 1)
    exact hd.deriv
  have heom : ∀ t : ℝ, -1 < t → constCoeffDissipativeOp 1 0 0 q t = 0 := fun t ht ↦ by
    have hpos : 0 < t + 1 := by linarith
    have hev := hq_ev t ht
    have hq'_t : deriv q t = (t + 1)⁻¹ := hev.eq_of_nhds
    have hq''_t : iteratedDeriv 2 q t = -((t + 1) ^ 2)⁻¹ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
      exact (((hasDerivAt_id' t).add_const 1).fun_inv hpos.ne').congr_deriv (by ring) |>.deriv
    rw [constCoeffDissipativeOp_apply, hq''_t, hq'_t]; field_simp [hpos.ne']; ring
  have hL0 : L (0, q 0, deriv q 0) = 1 := by
    have h0 : deriv q 0 = 1 := by simpa using (hq_ev 0 (by norm_num)).eq_of_nhds
    dsimp only [L]; rw [quadDampingNullLagrangian_apply, h0]; simp [q]
  refine ⟨isNullLagrangian_quadDampingNullLagrangian 1 1, hL0, heom, fun t ht ↦ ?_⟩
  have hpos : 0 < t + 1 := by linarith
  have hcd : ContDiffAt ℝ 2 q t :=
    (Real.contDiffAt_log.2 hpos.ne').comp t (contDiffAt_id.add contDiffAt_const)
  rw [eulerLagrangeOp_compLagrangian_quadDampingNull_eq_zero_iff one_ne_zero 1 hcd
    Real.contDiff_exp.contDiffAt (iteratedDeriv_two_exp_ne_zero _)]
  exact heom t ht

end Witnesses

end Papers.arxiv_2203_04470

end
