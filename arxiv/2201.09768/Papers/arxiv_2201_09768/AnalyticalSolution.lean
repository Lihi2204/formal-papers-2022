module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Kovtunenko, L. Karpenko-Jereb, "Study
   of voltage cycling conditions on Pt oxidation and dissolution in polymer electrolyte fuel
   cells", arXiv:2201.09768v1, https://arxiv.org/abs/2201.09768v1, DOI:
   https://doi.org/10.1016/j.jpowsour.2021.229693. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09768.ReactionKinetics
public import Papers.arxiv_2201_09768.VoltageCycles

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Solution of the Constant-Geometry Pt Dissolution ODE

Formalization under standard Lean axioms of the analytical integrating-factor solution for the
non-diffusive constant-geometry platinum ion dissolution Cauchy problem from Appendix B (and its
application to the Table 1 catalyst and Section 4 operating voltage protocols) of V. A. Kovtunenko
and L. Karpenko-Jereb, *Study of voltage cycling conditions on Pt oxidation and dissolution in
polymer electrolyte fuel cells* (`arXiv:2201.09768v1`).

## Main declarations

All public declarations reside in `namespace Papers.arxiv_2201_09768.PtDegradation`:

- **Constant-geometry linear inhomogeneous ODE**: `constGeomRHS`,
  `PtCatalyst.constGeomRHS_eq_B3_mul_sq_mul_rDissol`, `IsConstGeomODESolution`,
  `IsConstGeomCauchySolution`.
- **Integrating-factor auxiliary system and equivalence**: `IsAuxFactorSolution`,
  `IsProductODESolution`, `IsConstGeomODESolution.isProductODESolution`,
  `IsProductODESolution.isConstGeomODESolution`, `isConstGeomODESolution_iff_isProductODESolution`,
  `deriv_mul_eq_of_isAuxFactorSolution`, `IsConstGeomODESolution.mul_deriv_add_mul_deriv_eq`,
  `mul_deriv_add_mul_deriv_eq_iff`.
- **Integrated equations and variation-of-constants formula**: `cumulBackwardRate`, `auxFactor`,
  `auxFactor_zero`, `auxFactor_ne_zero`, `auxFactor_pos`,
  `hasStrictDerivAt_auxFactor_of_continuousAt`, `hasDerivAt_auxFactor`,
  `eq_auxFactor_of_isAuxFactorSolution`,
  `eqOn_auxFactor_of_isAuxFactorSolution`, `product_eq_initial_add_integral`, `explicitConc`,
  `explicitConcZero`, `auxFactor_mul_explicitConc`, `hasDerivAt_explicitConc`,
  `isConstGeomCauchySolution_explicitConcZero`, `isConstGeomODESolution_iff_eqOn_explicitConc`,
  `isConstGeomCauchySolution_iff_eqOn_explicitConcZero`,
  `continuous_explicitConc_of_measurable_of_bdd`, `hasDerivAt_explicitConc_of_measurable_of_bdd`,
  `explicitConc_nonneg`, `explicitConc_pos_of_continuous`, `explicitConc_pos_of_measurable_of_bdd`.
- **Constant-voltage closed form, `PtCatalyst` specialization, and AST protocols**:
  `cumulBackwardRate_constVoltage`, `explicitConc_constVoltage_of_ne_zero`,
  `explicitConc_constVoltage_of_eq_zero`, `tendsto_explicitConc_constVoltage_atTop`,
  `PtCatalyst.analyticalConc`, `PtCatalyst.analyticalConcZero`,
  `PtCatalyst.hasDerivAt_analyticalConc`,
  `PtCatalyst.isConstGeomCauchySolution_iff_eqOn_analyticalConcZero`,
  `PtCatalyst.isPhysicalState_analyticalConc`,
  `PtCatalyst.tendsto_analyticalConc_constVoltage_atTop`,
  `tableOneCatalyst_isConstGeomCauchySolution_doeHatVoltage`,
  `tableOneCatalyst_isConstGeomCauchySolution_doeHatVoltage_iff`,
  `tableOneCatalyst_analyticalConcZero_doeHatVoltage_pos`,
  `continuous_tableOneCatalyst_analyticalConcZero_ttuImpulseVoltage`,
  `tableOneCatalyst_isConstGeomCauchySolution_ttuImpulseVoltage_left`,
  `tableOneCatalyst_hasDerivAt_analyticalConcZero_ttuImpulseVoltage_right`,
  `continuous_tableOneCatalyst_analyticalConcZero_nissanAngleVoltage`,
  `tableOneCatalyst_isConstGeomCauchySolution_nissanAngleVoltage`,
  `tendsto_tableOneCatalyst_analyticalConcZero_idleVoltage_atTop`.

## Source correspondence

- `kjkR1.tex` (`arXiv:2201.09768v1`):
  - Appendix B (`\label{B}`, `\eqref{B1}`, `\eqref{B1a}`, `\eqref{B1b}`, lines 1321–1337):
    `constGeomRHS`, `IsConstGeomODESolution`, `IsConstGeomCauchySolution`,
    `PtCatalyst.constGeomRHS_eq_B3_mul_sq_mul_rDissol`.
  - Appendix B (`\eqref{B2}`, `\eqref{B2a}`, `\eqref{B2b}`, lines 1339–1352):
    `IsAuxFactorSolution`, `IsProductODESolution`,
    `isConstGeomODESolution_iff_isProductODESolution`,
    `deriv_mul_eq_of_isAuxFactorSolution`, `IsConstGeomODESolution.mul_deriv_add_mul_deriv_eq`.
  - Appendix B (`\eqref{B3}`, `\eqref{B3a}`, `\eqref{B3b}`, `\eqref{B4}`, lines 1353–1373):
    `cumulBackwardRate`, `auxFactor`, `eq_auxFactor_of_isAuxFactorSolution`,
    `product_eq_initial_add_integral`, `explicitConc`, `explicitConcZero`,
    `auxFactor_mul_explicitConc`, `isConstGeomODESolution_iff_eqOn_explicitConc`,
    `isConstGeomCauchySolution_iff_eqOn_explicitConcZero`.
  - Section 2 (`\eqref{2}`, `\eqref{3a}`), Section 4 (lines 904, 956–1003), and Appendix A
    (lines 1315–1319): `explicitConc_nonneg`, `PtCatalyst.analyticalConc`,
    `PtCatalyst.analyticalConc_theta_one`, `PtCatalyst.isPhysicalState_analyticalConc`,
    `tableOneCatalyst_isConstGeomCauchySolution_doeHatVoltage`,
    `continuous_tableOneCatalyst_analyticalConcZero_ttuImpulseVoltage`,
    `tableOneCatalyst_isConstGeomCauchySolution_nissanAngleVoltage`,
    `tendsto_tableOneCatalyst_analyticalConcZero_idleVoltage_atTop`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_09768.PtDegradation

/-! ### 1. Constant-Geometry Linear Inhomogeneous ODE -/

/-- Right-hand side $B_1 B_3 d^2 e^{(1 - \beta_1) B_4 V(t)} - c B_2 B_3 d^2 e^{-\beta_1 B_4 V(t)}$
of the constant-geometry platinum dissolution ODE under time-dependent voltage `V`. -/
def constGeomRHS (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t c : ℝ) : ℝ :=
  B₁ * B₃ * d ^ 2 * Real.exp ((1 - β₁) * B₄ * V t) -
    c * B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V t)

theorem constGeomRHS_def (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t c : ℝ) :
    constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t c =
      B₁ * B₃ * d ^ 2 * Real.exp ((1 - β₁) * B₄ * V t) -
        c * B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V t) := rfl

/-- Identification of `constGeomRHS` with $B_3 d^2 r_{\mathrm{dissol}}(T, c, d, \theta, V(t))$. -/
theorem PtCatalyst.constGeomRHS_eq_B3_mul_sq_mul_rDissol (P : PtCatalyst) (T d θ : ℝ)
    (V : ℝ → ℝ) (t c : ℝ) :
    constGeomRHS (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d V t c =
      P.B3 * d ^ 2 * P.rDissol T c d θ (V t) := by
  rw [constGeomRHS_def, P.rDissol_eq_sub]; ring

/-- Classical solution predicate on `(0, tMax)` for the constant-geometry Pt dissolution ODE. -/
def IsConstGeomODESolution (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax, HasDerivAt c (constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (c t)) t

theorem isConstGeomODESolution_def (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c : ℝ → ℝ) :
    IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c =
      ∀ t ∈ Ioo 0 tMax, HasDerivAt c (constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (c t)) t := rfl

@[simp, grind =] theorem isConstGeomODESolution_iff {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c : ℝ → ℝ} :
    IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c ↔
      ∀ t ∈ Ioo 0 tMax, HasDerivAt c (constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (c t)) t := Iff.rfl

/-- Pointwise `deriv` value along a classical solution of the constant-geometry ODE. -/
theorem IsConstGeomODESolution.deriv_eq {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {c : ℝ → ℝ} (hc : IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c) {t : ℝ}
    (ht : t ∈ Ioo 0 tMax) :
    deriv c t = constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (c t) := (hc t ht).deriv

/-- Homogeneous-initial Cauchy solution predicate $c(0) = 0$ and `IsConstGeomODESolution` on
`(0, tMax)`. -/
def IsConstGeomCauchySolution (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c : ℝ → ℝ) : Prop :=
  c 0 = 0 ∧ IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c

theorem isConstGeomCauchySolution_def (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (c : ℝ → ℝ) :
    IsConstGeomCauchySolution B₁ B₂ B₃ B₄ β₁ d V tMax c =
      (c 0 = 0 ∧ IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c) := rfl

@[simp, grind =] theorem isConstGeomCauchySolution_iff {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V : ℝ → ℝ}
    {tMax : ℝ} {c : ℝ → ℝ} :
    IsConstGeomCauchySolution B₁ B₂ B₃ B₄ β₁ d V tMax c ↔
      c 0 = 0 ∧ IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c := Iff.rfl

/-! ### 2. Integrating-Factor Auxiliary System and Equivalence -/

/-- Auxiliary integrating-factor ODE predicate
$\frac{\mathrm{d}K}{\mathrm{d}t}(t) = B_2 B_3 d^2 K(t) e^{-\beta_1 B_4 V(t)}$ on `(0, tMax)`. -/
def IsAuxFactorSolution (B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (K : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax, HasDerivAt K (B₂ * B₃ * d ^ 2 * K t * Real.exp (-β₁ * B₄ * V t)) t

theorem isAuxFactorSolution_def (B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (tMax : ℝ) (K : ℝ → ℝ) :
    IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K =
      ∀ t ∈ Ioo 0 tMax, HasDerivAt K (B₂ * B₃ * d ^ 2 * K t * Real.exp (-β₁ * B₄ * V t)) t := rfl

@[simp, grind =] theorem isAuxFactorSolution_iff {B₂ B₃ B₄ β₁ d : ℝ} {V : ℝ → ℝ} {tMax : ℝ}
    {K : ℝ → ℝ} :
    IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K ↔
      ∀ t ∈ Ioo 0 tMax, HasDerivAt K (B₂ * B₃ * d ^ 2 * K t * Real.exp (-β₁ * B₄ * V t)) t :=
  Iff.rfl

/-- Pointwise `deriv` value of an integrating-factor solution on `(0, tMax)`. -/
theorem IsAuxFactorSolution.deriv_eq {B₂ B₃ B₄ β₁ d : ℝ} {V : ℝ → ℝ} {tMax : ℝ} {K : ℝ → ℝ}
    (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K) {t : ℝ} (ht : t ∈ Ioo 0 tMax) :
    deriv K t = B₂ * B₃ * d ^ 2 * K t * Real.exp (-β₁ * B₄ * V t) := (hK t ht).deriv

/-- Auxiliary product ODE predicate
$\frac{\mathrm{d}(K c)}{\mathrm{d}t}(t) = B_1 B_3 d^2 K(t) e^{(1 - \beta_1) B_4 V(t)}$ on
`(0, tMax)`. -/
def IsProductODESolution (B₁ B₃ B₄ β₁ d : ℝ) (V K : ℝ → ℝ) (tMax : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 tMax,
    HasDerivAt (fun s ↦ K s * c s) (B₁ * B₃ * d ^ 2 * K t * Real.exp ((1 - β₁) * B₄ * V t)) t

theorem isProductODESolution_def (B₁ B₃ B₄ β₁ d : ℝ) (V K : ℝ → ℝ) (tMax : ℝ) (c : ℝ → ℝ) :
    IsProductODESolution B₁ B₃ B₄ β₁ d V K tMax c = ∀ t ∈ Ioo 0 tMax,
      HasDerivAt (fun s ↦ K s * c s) (B₁ * B₃ * d ^ 2 * K t * Real.exp ((1 - β₁) * B₄ * V t)) t :=
  rfl

@[simp, grind =] theorem isProductODESolution_iff {B₁ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ} {tMax : ℝ}
    {c : ℝ → ℝ} :
    IsProductODESolution B₁ B₃ B₄ β₁ d V K tMax c ↔ ∀ t ∈ Ioo 0 tMax,
      HasDerivAt (fun s ↦ K s * c s) (B₁ * B₃ * d ^ 2 * K t * Real.exp ((1 - β₁) * B₄ * V t)) t :=
  Iff.rfl

/-- Multiplying any solution `c` of `IsConstGeomODESolution` by any solution `K` of
`IsAuxFactorSolution` yields a solution of `IsProductODESolution` on `(0, tMax)`. -/
theorem IsConstGeomODESolution.isProductODESolution {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ}
    {tMax : ℝ} {c : ℝ → ℝ} (hc : IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c)
    (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K) :
    IsProductODESolution B₁ B₃ B₄ β₁ d V K tMax c := fun t ht ↦
  ((hK t ht).mul (hc t ht)).congr_deriv (by rw [constGeomRHS_def]; ring)

/-- Conversely, if `K` solves `IsAuxFactorSolution` and never vanishes on `(0, tMax)`, then any `c`
solving `IsProductODESolution` solves `IsConstGeomODESolution` on `(0, tMax)`. -/
theorem IsProductODESolution.isConstGeomODESolution {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ}
    {tMax : ℝ} {c : ℝ → ℝ} (hp : IsProductODESolution B₁ B₃ B₄ β₁ d V K tMax c)
    (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K) (hKne : ∀ t ∈ Ioo 0 tMax, K t ≠ 0) :
    IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c := fun t ht ↦ by
  have hKt : K t ≠ 0 := hKne t ht
  have hquot : HasDerivAt (fun s ↦ (K s * c s) / K s)
      (constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (c t)) t :=
    ((hp t ht).div (hK t ht) hKt).congr_deriv (by rw [constGeomRHS_def]; field_simp [hKt])
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [(hK t ht).continuousAt.eventually_ne hKt] with s hs
  exact (mul_div_cancel_left₀ (c s) hs).symm

/-- Equivalence between `IsConstGeomODESolution` and `IsProductODESolution` whenever `K` solves
`IsAuxFactorSolution` and is nonvanishing on `(0, tMax)`. -/
theorem isConstGeomODESolution_iff_isProductODESolution {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ}
    {tMax : ℝ} {c : ℝ → ℝ} (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K)
    (hKne : ∀ t ∈ Ioo 0 tMax, K t ≠ 0) :
    IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c ↔
      IsProductODESolution B₁ B₃ B₄ β₁ d V K tMax c :=
  ⟨fun hc ↦ hc.isProductODESolution hK, fun hp ↦ hp.isConstGeomODESolution hK hKne⟩

/-- Product-rule expansion $\frac{\mathrm{d}(K c)}{\mathrm{d}t}(t) = K(t) c'(t) + c(t) K'(t)$ on
`(0, tMax)` whenever `K` solves `IsAuxFactorSolution` and `c` is differentiable at `t`. -/
theorem deriv_mul_eq_of_isAuxFactorSolution {B₂ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ} {tMax : ℝ}
    {c : ℝ → ℝ} {t : ℝ} (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K)
    (ht : t ∈ Ioo 0 tMax) (hc : DifferentiableAt ℝ c t) :
    deriv (fun s ↦ K s * c s) t = K t * deriv c t + c t * deriv K t := by
  have hmul : HasDerivAt (fun s ↦ K s * c s) (deriv K t * c t + K t * deriv c t) t := by
    rw [hK.deriv_eq ht]; exact (hK t ht).mul hc.hasDerivAt
  rw [hmul.deriv]; ring

/-- Along solutions `c` of `IsConstGeomODESolution` and `K` of `IsAuxFactorSolution`,
$K(t) c'(t) + c(t) K'(t) = B_1 B_3 d^2 K(t) e^{(1 - \beta_1) B_4 V(t)}$. -/
theorem IsConstGeomODESolution.mul_deriv_add_mul_deriv_eq {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ}
    {tMax : ℝ} {c : ℝ → ℝ} {t : ℝ} (hc : IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c)
    (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K) (ht : t ∈ Ioo 0 tMax) :
    K t * deriv c t + c t * deriv K t = B₁ * B₃ * d ^ 2 * K t * Real.exp ((1 - β₁) * B₄ * V t) := by
  rw [hc.deriv_eq ht, hK.deriv_eq ht, constGeomRHS_def]; ring

/-- Pointwise equivalence between $K(t) c'(t) + c(t) K'(t) = B_1 B_3 d^2 K(t)
e^{(1 - \beta_1) B_4 V(t)}$ and the constant-geometry ODE when $K(t) \ne 0$. -/
theorem mul_deriv_add_mul_deriv_eq_iff {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ} {tMax : ℝ}
    {c : ℝ → ℝ} {t : ℝ} (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K)
    (ht : t ∈ Ioo 0 tMax) (hKt : K t ≠ 0) :
    K t * deriv c t + c t * deriv K t =
        B₁ * B₃ * d ^ 2 * K t * Real.exp ((1 - β₁) * B₄ * V t) ↔
      deriv c t = constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (c t) := by
  rw [hK.deriv_eq ht, constGeomRHS_def]
  exact ⟨fun h ↦ mul_left_cancel₀ hKt (by linarith), fun h ↦ by rw [h]; ring⟩

/-! ### 3. Integrated Equations and Variation-of-Constants Formula -/

/-- Cumulative backward redeposition rate $B_2 B_3 d^2 \int_0^t e^{-\beta_1 B_4 V(s)}\,\mathrm{d}s$.
-/
def cumulBackwardRate (B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  B₂ * B₃ * d ^ 2 * ∫ s in 0..t, Real.exp (-β₁ * B₄ * V s)

theorem cumulBackwardRate_def (B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    cumulBackwardRate B₂ B₃ B₄ β₁ d V t =
      B₂ * B₃ * d ^ 2 * ∫ s in 0..t, Real.exp (-β₁ * B₄ * V s) := rfl

@[simp, grind =] theorem cumulBackwardRate_zero (B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) :
    cumulBackwardRate B₂ B₃ B₄ β₁ d V 0 = 0 := by simp [cumulBackwardRate_def]

private lemma intervalIntegrable_exp_mul_of_measurable_of_bdd {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) (α a b : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (α * V s)) volume a b := by
  rcases hV_bdd with ⟨M, hM⟩
  have hexp_meas : Measurable (fun s ↦ Real.exp (α * V s)) :=
    Real.measurable_exp.comp (measurable_const.mul hV_meas)
  refine intervalIntegrable_const (c := Real.exp (|α| * M)) |>.mono_fun'
    hexp_meas.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, ← Real.norm_eq_abs (V s)]
  exact mul_le_mul_of_nonneg_left (hM s) (abs_nonneg α)

/-- Global continuity of `cumulBackwardRate` for any continuous voltage `V`. -/
theorem continuous_cumulBackwardRate (B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (cumulBackwardRate B₂ B₃ B₄ β₁ d V) :=
  continuous_const.mul <| intervalIntegral.continuous_primitive
    (fun a b ↦ (Real.continuous_exp.comp (continuous_const.mul hV)).intervalIntegrable a b) 0

/-- Global continuity of `cumulBackwardRate` for any bounded Borel-measurable voltage `V`. -/
theorem continuous_cumulBackwardRate_of_measurable_of_bdd (B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) :
    Continuous (cumulBackwardRate B₂ B₃ B₄ β₁ d V) :=
  continuous_const.mul <| intervalIntegral.continuous_primitive (fun a b ↦ by
    simpa only [mul_assoc] using
      intervalIntegrable_exp_mul_of_measurable_of_bdd hV_meas hV_bdd (-β₁ * B₄) a b) 0

/-- Strict differentiability of `cumulBackwardRate` at a continuity point `t` of `V`. -/
theorem hasStrictDerivAt_cumulBackwardRate_of_continuousAt (B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ}
    {t : ℝ} (hint : IntervalIntegrable (fun s ↦ Real.exp (-β₁ * B₄ * V s)) volume 0 t)
    (hmeas : StronglyMeasurableAtFilter (fun s ↦ Real.exp (-β₁ * B₄ * V s)) (𝓝 t) volume)
    (hVt : ContinuousAt V t) :
    HasStrictDerivAt (cumulBackwardRate B₂ B₃ B₄ β₁ d V)
      (B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V t)) t :=
  (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas
    (Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul continuousAt_const).mul hVt))).const_mul (B₂ * B₃ * d ^ 2)

/-- Derivative of `cumulBackwardRate` for any continuous voltage `V`. -/
theorem hasDerivAt_cumulBackwardRate (B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} (hV : Continuous V) (t : ℝ) :
    HasDerivAt (cumulBackwardRate B₂ B₃ B₄ β₁ d V)
      (B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V t)) t := by
  have hexp : Continuous (fun s ↦ Real.exp (-β₁ * B₄ * V s)) := by fun_prop
  exact (hasStrictDerivAt_cumulBackwardRate_of_continuousAt B₂ B₃ B₄ β₁ d
    (hexp.intervalIntegrable 0 t) (hexp.stronglyMeasurableAtFilter volume (𝓝 t))
    hV.continuousAt).hasDerivAt

/-- Derivative of `cumulBackwardRate` at a continuity point `t` of a bounded measurable `V`. -/
theorem hasDerivAt_cumulBackwardRate_of_measurable_of_bdd (B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} {t : ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) (hVt : ContinuousAt V t) :
    HasDerivAt (cumulBackwardRate B₂ B₃ B₄ β₁ d V)
      (B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V t)) t := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-β₁ * B₄ * V s)) volume 0 t := by
    simpa only [mul_assoc] using
      intervalIntegrable_exp_mul_of_measurable_of_bdd hV_meas hV_bdd (-β₁ * B₄) 0 t
  have hmeas : Measurable (fun s ↦ Real.exp (-β₁ * B₄ * V s)) :=
    Real.measurable_exp.comp ((measurable_const.mul measurable_const).mul hV_meas)
  exact (hasStrictDerivAt_cumulBackwardRate_of_continuousAt B₂ B₃ B₄ β₁ d
    hint hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hVt).hasDerivAt

/-- Explicit integrating factor
$K(t) = K_0 \exp\bigl(B_2 B_3 d^2 \int_0^t e^{-\beta_1 B_4 V(s)}\,\mathrm{d}s\bigr)$. -/
def auxFactor (K₀ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  K₀ * Real.exp (cumulBackwardRate B₂ B₃ B₄ β₁ d V t)

theorem auxFactor_def (K₀ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    auxFactor K₀ B₂ B₃ B₄ β₁ d V t = K₀ * Real.exp (cumulBackwardRate B₂ B₃ B₄ β₁ d V t) := rfl

@[simp, grind =] theorem auxFactor_zero (K₀ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) :
    auxFactor K₀ B₂ B₃ B₄ β₁ d V 0 = K₀ := by simp [auxFactor_def]

/-- Nonvanishing of `auxFactor` at all times whenever `K₀ ≠ 0`. -/
theorem auxFactor_ne_zero {K₀ : ℝ} (hK₀ : K₀ ≠ 0) (B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    auxFactor K₀ B₂ B₃ B₄ β₁ d V t ≠ 0 := mul_ne_zero hK₀ (Real.exp_ne_zero _)

/-- Strict positivity of `auxFactor` at all times whenever `0 < K₀`. -/
theorem auxFactor_pos {K₀ : ℝ} (hK₀ : 0 < K₀) (B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    0 < auxFactor K₀ B₂ B₃ B₄ β₁ d V t := mul_pos hK₀ (Real.exp_pos _)

/-- Global continuity of `auxFactor` for any continuous voltage `V`. -/
theorem continuous_auxFactor (K₀ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (auxFactor K₀ B₂ B₃ B₄ β₁ d V) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_cumulBackwardRate B₂ B₃ B₄ β₁ d hV))

/-- Global continuity of `auxFactor` for any bounded Borel-measurable voltage `V`. -/
theorem continuous_auxFactor_of_measurable_of_bdd (K₀ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) :
    Continuous (auxFactor K₀ B₂ B₃ B₄ β₁ d V) :=
  continuous_const.mul (Real.continuous_exp.comp
    (continuous_cumulBackwardRate_of_measurable_of_bdd B₂ B₃ B₄ β₁ d hV_meas hV_bdd))

/-- Strict differentiability of `auxFactor` at any continuity point `t` of `V` where
`s ↦ exp (-β₁ * B₄ * V s)` is interval-integrable on `0..t` and strongly measurable near `t`. -/
theorem hasStrictDerivAt_auxFactor_of_continuousAt (K₀ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fun s ↦ Real.exp (-β₁ * B₄ * V s)) volume 0 t)
    (hmeas : StronglyMeasurableAtFilter (fun s ↦ Real.exp (-β₁ * B₄ * V s)) (𝓝 t) volume)
    (hVt : ContinuousAt V t) :
    HasStrictDerivAt (auxFactor K₀ B₂ B₃ B₄ β₁ d V)
      (B₂ * B₃ * d ^ 2 * auxFactor K₀ B₂ B₃ B₄ β₁ d V t * Real.exp (-β₁ * B₄ * V t)) t := by
  have hcum := hasStrictDerivAt_cumulBackwardRate_of_continuousAt B₂ B₃ B₄ β₁ d hint hmeas hVt
  exact (hcum.exp.const_mul K₀).congr_deriv (by rw [auxFactor_def]; ring)

/-- Global classical derivative of `auxFactor` for any continuous voltage `V`. -/
theorem hasDerivAt_auxFactor (K₀ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} (hV : Continuous V) (t : ℝ) :
    HasDerivAt (auxFactor K₀ B₂ B₃ B₄ β₁ d V)
      (B₂ * B₃ * d ^ 2 * auxFactor K₀ B₂ B₃ B₄ β₁ d V t * Real.exp (-β₁ * B₄ * V t)) t := by
  have hexp : Continuous (fun s ↦ Real.exp (-β₁ * B₄ * V s)) := by fun_prop
  exact (hasStrictDerivAt_auxFactor_of_continuousAt K₀ B₂ B₃ B₄ β₁ d
    (hexp.intervalIntegrable 0 t) (hexp.stronglyMeasurableAtFilter volume (𝓝 t))
    hV.continuousAt).hasDerivAt

/-- For continuous `V`, `auxFactor` solves `IsAuxFactorSolution` on `(0, tMax)` for every `tMax`. -/
theorem isAuxFactorSolution_auxFactor (K₀ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (tMax : ℝ) :
    IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax (auxFactor K₀ B₂ B₃ B₄ β₁ d V) :=
  fun t _ ↦ hasDerivAt_auxFactor K₀ B₂ B₃ B₄ β₁ d hV t

/-- Uniqueness of the integrating factor: for continuous `V` and `0 ≤ t`, any `K` continuous on
`[0, t]` solving `IsAuxFactorSolution` on `(0, t)` satisfies `K t = auxFactor (K 0) ... t`. -/
theorem eq_auxFactor_of_isAuxFactorSolution {B₂ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ} {t : ℝ}
    (hV : Continuous V) (ht : 0 ≤ t) (hK_cont : ContinuousOn K (Icc 0 t))
    (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V t K) :
    K t = auxFactor (K 0) B₂ B₃ B₄ β₁ d V t := by
  let g : ℝ → ℝ := fun s ↦ K s * Real.exp (-cumulBackwardRate B₂ B₃ B₄ β₁ d V s)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hK_cont.mul (Real.continuous_exp.comp
      (continuous_cumulBackwardRate B₂ B₃ B₄ β₁ d hV).neg).continuousOn
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦
    ((hK s hs).mul (hasDerivAt_cumulBackwardRate B₂ B₃ B₄ β₁ d hV s).neg.exp).congr_deriv (by ring)
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at hzero
  have hgt_eq : g t = K 0 := by
    have hg0 : g 0 = K 0 := by simp [g]
    linarith
  calc K t = g t * Real.exp (cumulBackwardRate B₂ B₃ B₄ β₁ d V t) := by
        dsimp only [g]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = auxFactor (K 0) B₂ B₃ B₄ β₁ d V t := by rw [hgt_eq, auxFactor_def]

/-- Interval uniqueness of the integrating factor on `[0, tMax]`. -/
theorem eqOn_auxFactor_of_isAuxFactorSolution {B₂ B₃ B₄ β₁ d : ℝ} {V K : ℝ → ℝ} {tMax : ℝ}
    (hV : Continuous V) (hK_cont : ContinuousOn K (Icc 0 tMax))
    (hK : IsAuxFactorSolution B₂ B₃ B₄ β₁ d V tMax K) :
    ∀ t ∈ Icc 0 tMax, K t = auxFactor (K 0) B₂ B₃ B₄ β₁ d V t :=
  fun _ ht ↦ eq_auxFactor_of_isAuxFactorSolution hV ht.1
    (hK_cont.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦ hK s ⟨hs.1, hs.2.trans_le ht.2⟩)

/-- Integrated product equation: for continuous `V`, `0 ≤ t`, and continuous `K, c` on `[0, t]`
solving `IsProductODESolution` on `(0, t)`,
$K(t) c(t) = K(0) c(0) + B_1 B_3 d^2 \int_0^t e^{(1 - \beta_1) B_4 V(\tau)}
K(\tau)\,\mathrm{d}\tau$. -/
theorem product_eq_initial_add_integral {B₁ B₃ B₄ β₁ d : ℝ} {V K c : ℝ → ℝ} {t : ℝ}
    (hV : Continuous V) (ht : 0 ≤ t)
    (hK_cont : ContinuousOn K (Icc 0 t)) (hc_cont : ContinuousOn c (Icc 0 t))
    (hp : IsProductODESolution B₁ B₃ B₄ β₁ d V K t c) :
    K t * c t =
      K 0 * c 0 + B₁ * B₃ * d ^ 2 * ∫ τ in 0..t, Real.exp ((1 - β₁) * B₄ * V τ) * K τ := by
  have hexp_cont : Continuous (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ)) := by fun_prop
  have hint : IntervalIntegrable
      (fun τ ↦ B₁ * B₃ * d ^ 2 * (Real.exp ((1 - β₁) * B₄ * V τ) * K τ)) volume 0 t :=
    ((hexp_cont.continuousOn.mul hK_cont).intervalIntegrable_of_Icc ht).const_mul (B₁ * B₃ * d ^ 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hK_cont.mul hc_cont)
    (fun τ hτ ↦ (hp τ hτ).congr_deriv (by ring)) hint
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at hftc; linarith

/-- Explicit variation-of-constants solution formula for the constant-geometry platinum dissolution
ODE with arbitrary initial value `c₀`. -/
def explicitConc (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-cumulBackwardRate B₂ B₃ B₄ β₁ d V t) *
    (c₀ + B₁ * B₃ * d ^ 2 *
      ∫ τ in 0..t, Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ))

theorem explicitConc_def (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t =
      Real.exp (-cumulBackwardRate B₂ B₃ B₄ β₁ d V t) *
        (c₀ + B₁ * B₃ * d ^ 2 *
          ∫ τ in 0..t, Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ)) := rfl

/-- Homogeneous-initial specialization `explicitConc 0 B₁ B₂ B₃ B₄ β₁ d V t` ($c(0) = 0$). -/
def explicitConcZero (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  explicitConc 0 B₁ B₂ B₃ B₄ β₁ d V t

theorem explicitConcZero_def (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    explicitConcZero B₁ B₂ B₃ B₄ β₁ d V t = explicitConc 0 B₁ B₂ B₃ B₄ β₁ d V t := rfl

/-- Shortened integral representation of `explicitConcZero` under $c(0) = 0$. -/
theorem explicitConcZero_eq (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    explicitConcZero B₁ B₂ B₃ B₄ β₁ d V t =
      Real.exp (-cumulBackwardRate B₂ B₃ B₄ β₁ d V t) *
        (B₁ * B₃ * d ^ 2 *
          ∫ τ in 0..t, Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ)) := by
  rw [explicitConcZero_def, explicitConc_def, zero_add]

@[simp, grind =] theorem explicitConc_zero (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) :
    explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V 0 = c₀ := by simp [explicitConc_def]

@[simp, grind =] theorem explicitConcZero_zero (B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) :
    explicitConcZero B₁ B₂ B₃ B₄ β₁ d V 0 = 0 := by simp [explicitConcZero_def]

@[simp, grind =] theorem explicitConc_B1_B2_zero (c₀ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    explicitConc c₀ 0 0 B₃ B₄ β₁ d V t = c₀ := by simp [explicitConc_def, cumulBackwardRate_def]

/-- Substitution identity relating `auxFactor` and `explicitConc` for every `K₀`. -/
theorem auxFactor_mul_explicitConc (K₀ c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    auxFactor K₀ B₂ B₃ B₄ β₁ d V t * explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t =
      K₀ * c₀ + B₁ * B₃ * d ^ 2 *
        ∫ τ in 0..t, Real.exp ((1 - β₁) * B₄ * V τ) * auxFactor K₀ B₂ B₃ B₄ β₁ d V τ := by
  set Φ := cumulBackwardRate B₂ B₃ B₄ β₁ d V
  have hint_eq : (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ) * auxFactor K₀ B₂ B₃ B₄ β₁ d V τ) =
      fun τ ↦ K₀ * Real.exp ((1 - β₁) * B₄ * V τ + Φ τ) := by
    ext τ; rw [auxFactor_def, Real.exp_add]; ring
  rw [hint_eq, intervalIntegral.integral_const_mul, auxFactor_def, explicitConc_def]
  set I := ∫ τ in 0..t, Real.exp ((1 - β₁) * B₄ * V τ + Φ τ)
  have hexp : Real.exp (Φ t) * Real.exp (-Φ t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc K₀ * Real.exp (Φ t) * (Real.exp (-Φ t) * (c₀ + B₁ * B₃ * d ^ 2 * I))
      = K₀ * (Real.exp (Φ t) * Real.exp (-Φ t)) * (c₀ + B₁ * B₃ * d ^ 2 * I) := by ring
    _ = K₀ * c₀ + B₁ * B₃ * d ^ 2 * (K₀ * I) := by rw [hexp]; ring

private lemma hasDerivAt_explicitConc_aux (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} {t : ℝ}
    (hcum_deriv : HasDerivAt (cumulBackwardRate B₂ B₃ B₄ β₁ d V)
      (B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V t)) t)
    (hint_fwd : IntervalIntegrable
      (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ)) volume 0 t)
    (hmeas_fwd : StronglyMeasurableAtFilter
      (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ)) (𝓝 t) volume)
    (hVt : ContinuousAt V t) :
    HasDerivAt (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V)
      (constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t)) t := by
  set Φ := cumulBackwardRate B₂ B₃ B₄ β₁ d V
  let g := fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ + Φ τ)
  have hg_cont : ContinuousAt g t := Real.continuous_exp.continuousAt.comp
    (((continuousAt_const.mul continuousAt_const).mul hVt).add hcum_deriv.continuousAt)
  have hint_deriv : HasDerivAt (fun s ↦ ∫ τ in 0..s, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hint_fwd hmeas_fwd hg_cont
  have hinner := (hint_deriv.const_mul (B₁ * B₃ * d ^ 2)).const_add c₀
  refine (hcum_deriv.neg.exp.mul hinner).congr_deriv ?_
  have hexp : Real.exp (-Φ t) * g t = Real.exp ((1 - β₁) * B₄ * V t) := by
    dsimp only [g]; rw [← Real.exp_add]; congr 1; ring
  rw [constGeomRHS_def, explicitConc_def]
  set I := ∫ τ in 0..t, g τ
  calc Real.exp (-Φ t) * -(B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V t)) *
          (c₀ + B₁ * B₃ * d ^ 2 * I) + Real.exp (-Φ t) * (B₁ * B₃ * d ^ 2 * g t)
      = B₁ * B₃ * d ^ 2 * (Real.exp (-Φ t) * g t) -
          Real.exp (-Φ t) * (c₀ + B₁ * B₃ * d ^ 2 * I) * B₂ * B₃ * d ^ 2 *
            Real.exp (-β₁ * B₄ * V t) := by ring
    _ = B₁ * B₃ * d ^ 2 * Real.exp ((1 - β₁) * B₄ * V t) -
          Real.exp (-Φ t) * (c₀ + B₁ * B₃ * d ^ 2 * I) * B₂ * B₃ * d ^ 2 *
            Real.exp (-β₁ * B₄ * V t) := by rw [hexp]

/-- For any continuous voltage `V`, `explicitConc` is differentiable at every `t : ℝ` and satisfies
the constant-geometry ODE everywhere on `ℝ`. -/
theorem hasDerivAt_explicitConc (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} (hV : Continuous V) (t : ℝ) :
    HasDerivAt (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V)
      (constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t)) t := by
  have hcum_cont := continuous_cumulBackwardRate B₂ B₃ B₄ β₁ d hV
  have hg_cont : Continuous
      (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ)) := by fun_prop
  exact hasDerivAt_explicitConc_aux c₀ B₁ B₂ B₃ B₄ β₁ d
    (hasDerivAt_cumulBackwardRate B₂ B₃ B₄ β₁ d hV t)
    (hg_cont.intervalIntegrable 0 t) (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
    hV.continuousAt

/-- Derivative evaluation of `explicitConc` for continuous voltage `V`. -/
theorem deriv_explicitConc (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} (hV : Continuous V) (t : ℝ) :
    deriv (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V) t =
      constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t) :=
  (hasDerivAt_explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d hV t).deriv

/-- Global continuity of `explicitConc` for continuous voltage `V`. -/
theorem continuous_explicitConc (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d hV t).continuousAt

/-- For continuous `V`, `explicitConc` solves `IsConstGeomODESolution` on `(0, tMax)`. -/
theorem isConstGeomODESolution_explicitConc (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ}
    (hV : Continuous V) (tMax : ℝ) :
    IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V) :=
  fun t _ ↦ hasDerivAt_explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d hV t

/-- For continuous `V`, `explicitConcZero` solves `IsConstGeomCauchySolution` on `(0, tMax)`. -/
theorem isConstGeomCauchySolution_explicitConcZero (B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ}
    (hV : Continuous V) (tMax : ℝ) :
    IsConstGeomCauchySolution B₁ B₂ B₃ B₄ β₁ d V tMax (explicitConcZero B₁ B₂ B₃ B₄ β₁ d V) :=
  ⟨explicitConcZero_zero B₁ B₂ B₃ B₄ β₁ d V,
    isConstGeomODESolution_explicitConc 0 B₁ B₂ B₃ B₄ β₁ d hV tMax⟩

/-- Existence and uniqueness characterization on `[0, tMax]` (`0 ≤ tMax`) for continuous `V`. -/
theorem isConstGeomODESolution_iff_eqOn_explicitConc {c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ} {V c : ℝ → ℝ}
    {tMax : ℝ} (hV : Continuous V) (htMax : 0 ≤ tMax) (hc_cont : ContinuousOn c (Icc 0 tMax)) :
    (c 0 = c₀ ∧ IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V tMax c) ↔
      ∀ t ∈ Icc 0 tMax, c t = explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t := by
  constructor
  · rintro ⟨hc0, hode⟩ t ht
    have hode_t : IsConstGeomODESolution B₁ B₂ B₃ B₄ β₁ d V t c :=
      fun s hs ↦ hode s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hint_eq := product_eq_initial_add_integral hV ht.1
      (continuous_auxFactor 1 B₂ B₃ B₄ β₁ d hV).continuousOn
      (hc_cont.mono (Icc_subset_Icc_right ht.2))
      (hode_t.isProductODESolution (isAuxFactorSolution_auxFactor 1 B₂ B₃ B₄ β₁ d hV t))
    rw [auxFactor_zero, hc0] at hint_eq
    exact mul_left_cancel₀ (auxFactor_ne_zero one_ne_zero B₂ B₃ B₄ β₁ d V t)
      (hint_eq.trans (auxFactor_mul_explicitConc 1 c₀ B₁ B₂ B₃ B₄ β₁ d V t).symm)
  · intro heq
    refine ⟨(heq 0 ⟨le_rfl, htMax⟩).trans (explicitConc_zero c₀ B₁ B₂ B₃ B₄ β₁ d V), fun t ht ↦ ?_⟩
    have hexp_deriv := hasDerivAt_explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d hV t
    rw [← heq t ⟨ht.1.le, ht.2.le⟩] at hexp_deriv
    refine hexp_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact heq s ⟨hs.1.le, hs.2.le⟩

/-- Existence and uniqueness characterization of `IsConstGeomCauchySolution` on `[0, tMax]` for
continuous `V`. -/
theorem isConstGeomCauchySolution_iff_eqOn_explicitConcZero {B₁ B₂ B₃ B₄ β₁ d : ℝ} {V c : ℝ → ℝ}
    {tMax : ℝ} (hV : Continuous V) (htMax : 0 ≤ tMax) (hc_cont : ContinuousOn c (Icc 0 tMax)) :
    IsConstGeomCauchySolution B₁ B₂ B₃ B₄ β₁ d V tMax c ↔
      ∀ t ∈ Icc 0 tMax, c t = explicitConcZero B₁ B₂ B₃ B₄ β₁ d V t :=
  isConstGeomODESolution_iff_eqOn_explicitConc hV htMax hc_cont

private lemma intervalIntegrable_explicitConc_inner_of_measurable_of_bdd {B₂ B₃ B₄ β₁ d : ℝ}
    {V : ℝ → ℝ} (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable
      (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ))
      volume a b := by
  have h1 : IntervalIntegrable (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ)) volume a b := by
    simpa only [mul_assoc] using
      intervalIntegrable_exp_mul_of_measurable_of_bdd hV_meas hV_bdd ((1 - β₁) * B₄) a b
  have h2 : ContinuousOn (fun τ ↦ Real.exp (cumulBackwardRate B₂ B₃ B₄ β₁ d V τ)) (uIcc a b) :=
    (Real.continuous_exp.comp
      (continuous_cumulBackwardRate_of_measurable_of_bdd B₂ B₃ B₄ β₁ d hV_meas hV_bdd)).continuousOn
  simpa only [← Real.exp_add] using h1.mul_continuousOn h2

/-- Global continuity of `explicitConc` for any bounded Borel-measurable voltage `V`. -/
theorem continuous_explicitConc_of_measurable_of_bdd (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) :
    Continuous (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V) := by
  have hcum := continuous_cumulBackwardRate_of_measurable_of_bdd B₂ B₃ B₄ β₁ d hV_meas hV_bdd
  have hprim := intervalIntegral.continuous_primitive
    (intervalIntegrable_explicitConc_inner_of_measurable_of_bdd (B₂ := B₂) (B₃ := B₃)
      (B₄ := B₄) (β₁ := β₁) (d := d) hV_meas hV_bdd) 0
  exact (Real.continuous_exp.comp hcum.neg).mul
    (continuous_const.add (continuous_const.mul hprim))

/-- Global continuity of `explicitConcZero` for any bounded Borel-measurable voltage `V`. -/
theorem continuous_explicitConcZero_of_measurable_of_bdd (B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) :
    Continuous (explicitConcZero B₁ B₂ B₃ B₄ β₁ d V) :=
  continuous_explicitConc_of_measurable_of_bdd 0 B₁ B₂ B₃ B₄ β₁ d hV_meas hV_bdd

/-- Classical differentiability of `explicitConc` at every continuity point `t` of a bounded
Borel-measurable voltage `V`. -/
theorem hasDerivAt_explicitConc_of_measurable_of_bdd (c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} {t : ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) (hVt : ContinuousAt V t) :
    HasDerivAt (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V)
      (constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t)) t := by
  have hcum_cont := continuous_cumulBackwardRate_of_measurable_of_bdd B₂ B₃ B₄ β₁ d hV_meas hV_bdd
  have hg_meas : Measurable
      (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ)) :=
    Real.measurable_exp.comp
      (((measurable_const.mul measurable_const).mul hV_meas).add hcum_cont.measurable)
  exact hasDerivAt_explicitConc_aux c₀ B₁ B₂ B₃ B₄ β₁ d
    (hasDerivAt_cumulBackwardRate_of_measurable_of_bdd B₂ B₃ B₄ β₁ d hV_meas hV_bdd hVt)
    (intervalIntegrable_explicitConc_inner_of_measurable_of_bdd hV_meas hV_bdd 0 t)
    hg_meas.stronglyMeasurable.stronglyMeasurableAtFilter hVt

/-- Classical differentiability of `explicitConcZero` at every continuity point `t` of a bounded
Borel-measurable voltage `V`. -/
theorem hasDerivAt_explicitConcZero_of_measurable_of_bdd (B₁ B₂ B₃ B₄ β₁ d : ℝ) {V : ℝ → ℝ} {t : ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M) (hVt : ContinuousAt V t) :
    HasDerivAt (explicitConcZero B₁ B₂ B₃ B₄ β₁ d V)
      (constGeomRHS B₁ B₂ B₃ B₄ β₁ d V t (explicitConcZero B₁ B₂ B₃ B₄ β₁ d V t)) t :=
  hasDerivAt_explicitConc_of_measurable_of_bdd 0 B₁ B₂ B₃ B₄ β₁ d hV_meas hV_bdd hVt

/-- Nonnegativity preservation $c(t) \ge 0$ whenever $t \ge 0$, $c_0 \ge 0$, and $B_1 B_3 \ge 0$. -/
theorem explicitConc_nonneg {c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ} (hc₀ : 0 ≤ c₀) (hB : 0 ≤ B₁ * B₃)
    (V : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t := by
  rw [explicitConc_def]
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg hc₀
    (mul_nonneg (mul_nonneg hB (sq_nonneg d))
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le)))

private lemma explicitConc_pos_of_bddBelow_on_Icc {c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ} {V : ℝ → ℝ} {t L : ℝ}
    (hc₀ : 0 ≤ c₀) (hB : 0 < B₁ * B₃) (hd : d ≠ 0) (ht : 0 < t)
    (hint : IntervalIntegrable
      (fun τ ↦ Real.exp ((1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ)) volume 0 t)
    (hlow : ∀ τ ∈ Icc 0 t, L ≤ (1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ) :
    0 < explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t := by
  rw [explicitConc_def]
  have hint_ge := intervalIntegral.integral_mono_on ht.le
    (intervalIntegrable_const (c := Real.exp L)) hint fun τ hτ ↦ Real.exp_le_exp.mpr (hlow τ hτ)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_ge
  exact mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos hc₀
    (mul_pos (mul_pos hB (sq_pos_of_ne_zero hd)) ((mul_pos ht (Real.exp_pos L)).trans_le hint_ge)))

/-- Strict positivity $c(t) > 0$ for $t > 0$ under continuous `V` when $c_0 \ge 0$, $B_1 B_3 > 0$,
and $d \ne 0$. -/
theorem explicitConc_pos_of_continuous {c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ} {V : ℝ → ℝ} {t : ℝ}
    (hV : Continuous V) (hc₀ : 0 ≤ c₀) (hB : 0 < B₁ * B₃) (hd : d ≠ 0) (ht : 0 < t) :
    0 < explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t := by
  let φ := fun τ ↦ (1 - β₁) * B₄ * V τ + cumulBackwardRate B₂ B₃ B₄ β₁ d V τ
  have hφ_cont : Continuous φ :=
    ((continuous_const.mul continuous_const).mul hV).add
      (continuous_cumulBackwardRate B₂ B₃ B₄ β₁ d hV)
  obtain ⟨τ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hφ_cont.continuousOn
  exact explicitConc_pos_of_bddBelow_on_Icc hc₀ hB hd ht
    ((Real.continuous_exp.comp hφ_cont).intervalIntegrable 0 t) fun τ hτ ↦ hmin hτ

/-- Strict positivity $c(t) > 0$ for $t > 0$ under bounded measurable `V` when $c_0 \ge 0$,
$B_1 B_3 > 0$, and $d \ne 0$. -/
theorem explicitConc_pos_of_measurable_of_bdd {c₀ B₁ B₂ B₃ B₄ β₁ d : ℝ} {V : ℝ → ℝ} {t : ℝ}
    (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M)
    (hc₀ : 0 ≤ c₀) (hB : 0 < B₁ * B₃) (hd : d ≠ 0) (ht : 0 < t) :
    0 < explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d V t := by
  obtain ⟨M, hM⟩ := hV_bdd
  have hcum_cont := continuous_cumulBackwardRate_of_measurable_of_bdd B₂ B₃ B₄ β₁ d hV_meas ⟨M, hM⟩
  obtain ⟨τ₀, _, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hcum_cont.continuousOn
  refine explicitConc_pos_of_bddBelow_on_Icc (L := -|(1 - β₁) * B₄| * M +
      cumulBackwardRate B₂ B₃ B₄ β₁ d V τ₀) hc₀ hB hd ht
    (intervalIntegrable_explicitConc_inner_of_measurable_of_bdd hV_meas ⟨M, hM⟩ 0 t) fun τ hτ ↦ ?_
  have habs : |(1 - β₁) * B₄ * V τ| ≤ |(1 - β₁) * B₄| * M := by
    rw [abs_mul, ← Real.norm_eq_abs (V τ)]
    exact mul_le_mul_of_nonneg_left (hM τ) (abs_nonneg _)
  exact add_le_add (by linarith [neg_abs_le ((1 - β₁) * B₄ * V τ)]) (hmin hτ)

/-! ### 4. Constant-Voltage Closed Form, `PtCatalyst` Specialization, and AST Protocols -/

/-- Closed-form evaluation of `cumulBackwardRate` for `constVoltage V₀`. -/
@[simp, grind =] theorem cumulBackwardRate_constVoltage (B₂ B₃ B₄ β₁ d V₀ t : ℝ) :
    cumulBackwardRate B₂ B₃ B₄ β₁ d (constVoltage V₀) t =
      B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V₀) * t := by
  rw [cumulBackwardRate_def]
  simp only [constVoltage_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- Closed-form evaluation of `auxFactor` for `constVoltage V₀`. -/
@[simp, grind =] theorem auxFactor_constVoltage (K₀ B₂ B₃ B₄ β₁ d V₀ t : ℝ) :
    auxFactor K₀ B₂ B₃ B₄ β₁ d (constVoltage V₀) t =
      K₀ * Real.exp (B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V₀) * t) := by
  rw [auxFactor_def, cumulBackwardRate_constVoltage]

/-- Exact closed-form constant-voltage evaluation of `explicitConc` when $B_2 B_3 d^2 \ne 0$. -/
theorem explicitConc_constVoltage_of_ne_zero {B₂ B₃ d : ℝ} (hne : B₂ * B₃ * d ^ 2 ≠ 0)
    (c₀ B₁ B₄ β₁ V₀ t : ℝ) :
    explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d (constVoltage V₀) t =
      c₀ * Real.exp (-(B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V₀)) * t) +
        (B₁ / B₂) * Real.exp (B₄ * V₀) *
          (1 - Real.exp (-(B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V₀)) * t)) := by
  have hB₂ : B₂ ≠ 0 := fun h ↦ hne (by simp [h])
  have hB₃ : B₃ ≠ 0 := fun h ↦ hne (by simp [h])
  have hd : d ≠ 0 := fun h ↦ hne (by simp [h])
  let k := B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V₀)
  have hk : k ≠ 0 := mul_ne_zero hne (Real.exp_ne_zero _)
  have hint_exp : ∫ τ in 0..t, Real.exp (k * τ) = (Real.exp (k * t) - 1) / k := by
    have hderiv : ∀ τ ∈ uIcc 0 t,
        HasDerivAt (fun s ↦ Real.exp (k * s) / k) (Real.exp (k * τ)) τ := fun τ _ ↦
      ((((hasDerivAt_id' τ).const_mul k).exp).div_const k).congr_deriv (by field_simp [hk])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
    simp [sub_div]
  have hint_inner : (∫ τ in 0..t, Real.exp ((1 - β₁) * B₄ * constVoltage V₀ τ +
        cumulBackwardRate B₂ B₃ B₄ β₁ d (constVoltage V₀) τ)) =
      Real.exp ((1 - β₁) * B₄ * V₀) * ((Real.exp (k * t) - 1) / k) := by
    have hrew : (fun τ ↦ Real.exp ((1 - β₁) * B₄ * constVoltage V₀ τ +
        cumulBackwardRate B₂ B₃ B₄ β₁ d (constVoltage V₀) τ)) =
        fun τ ↦ Real.exp ((1 - β₁) * B₄ * V₀) * Real.exp (k * τ) := by
      ext τ; rw [constVoltage_apply, cumulBackwardRate_constVoltage, Real.exp_add]
    rw [hrew, intervalIntegral.integral_const_mul, hint_exp]
  rw [explicitConc_def, hint_inner, cumulBackwardRate_constVoltage]
  change Real.exp (-(k * t)) *
      (c₀ + B₁ * B₃ * d ^ 2 * (Real.exp ((1 - β₁) * B₄ * V₀) * ((Real.exp (k * t) - 1) / k))) =
    c₀ * Real.exp (-k * t) + (B₁ / B₂) * Real.exp (B₄ * V₀) * (1 - Real.exp (-k * t))
  have hratio : B₁ * B₃ * d ^ 2 * Real.exp ((1 - β₁) * B₄ * V₀) / k =
      (B₁ / B₂) * Real.exp (B₄ * V₀) := by
    dsimp only [k]
    have hexp_eq : Real.exp ((1 - β₁) * B₄ * V₀) =
        Real.exp (B₄ * V₀) * Real.exp (-β₁ * B₄ * V₀) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_ne : Real.exp (-β₁ * B₄ * V₀) ≠ 0 := Real.exp_ne_zero _
    rw [hexp_eq]; field_simp [hB₂, hB₃, hd, hexp_ne]
  have hexp_prod : Real.exp (-k * t) * (Real.exp (k * t) - 1) = 1 - Real.exp (-k * t) := by
    rw [mul_sub, ← Real.exp_add, mul_one, show -k * t + k * t = 0 by ring, Real.exp_zero]
  rw [show -(k * t) = -k * t by ring, ← hratio, ← hexp_prod]; ring

/-- Closed-form constant-voltage evaluation of `explicitConc` when $B_2 B_3 d^2 = 0$. -/
theorem explicitConc_constVoltage_of_eq_zero {B₂ B₃ d : ℝ} (h0 : B₂ * B₃ * d ^ 2 = 0)
    (c₀ B₁ B₄ β₁ V₀ t : ℝ) :
    explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d (constVoltage V₀) t =
      c₀ + B₁ * B₃ * d ^ 2 * Real.exp ((1 - β₁) * B₄ * V₀) * t := by
  rw [explicitConc_def]
  simp only [cumulBackwardRate_constVoltage, h0, zero_mul, neg_zero, Real.exp_zero, one_mul,
    constVoltage_apply, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- Long-time convergence under constant voltage to $(B_1 / B_2) e^{B_4 V_0}$ when
$B_2 B_3 d^2 > 0$. -/
theorem tendsto_explicitConc_constVoltage_atTop {B₂ B₃ d : ℝ} (hpos : 0 < B₂ * B₃ * d ^ 2)
    (c₀ B₁ B₄ β₁ V₀ : ℝ) :
    Tendsto (explicitConc c₀ B₁ B₂ B₃ B₄ β₁ d (constVoltage V₀)) atTop
      (𝓝 ((B₁ / B₂) * Real.exp (B₄ * V₀))) := by
  let k := B₂ * B₃ * d ^ 2 * Real.exp (-β₁ * B₄ * V₀)
  have hk : 0 < k := mul_pos hpos (Real.exp_pos _)
  have hexp_zero : Tendsto (fun t ↦ Real.exp (-k * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  have hlim : Tendsto
      (fun t ↦ c₀ * Real.exp (-k * t) + (B₁ / B₂) * Real.exp (B₄ * V₀) * (1 - Real.exp (-k * t)))
      atTop (𝓝 (c₀ * 0 + (B₁ / B₂) * Real.exp (B₄ * V₀) * (1 - 0))) :=
    (hexp_zero.const_mul c₀).add
      ((tendsto_const_nhds.sub hexp_zero).const_mul ((B₁ / B₂) * Real.exp (B₄ * V₀)))
  simp only [mul_zero, sub_zero, mul_one, zero_add] at hlim
  exact hlim.congr fun t ↦ (explicitConc_constVoltage_of_ne_zero hpos.ne' c₀ B₁ B₄ β₁ V₀ t).symm

namespace PtCatalyst

/-- Analytical constant-geometry $\mathrm{Pt}^{2+}$ concentration $c(t)$ for a `PtCatalyst`. -/
def analyticalConc (P : PtCatalyst) (T c₀ d θ : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  explicitConc c₀ (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d V t

theorem analyticalConc_def (P : PtCatalyst) (T c₀ d θ : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    P.analyticalConc T c₀ d θ V t =
      explicitConc c₀ (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d V t := rfl

/-- Analytical constant-geometry $\mathrm{Pt}^{2+}$ concentration with $c(0) = 0$. -/
def analyticalConcZero (P : PtCatalyst) (T d θ : ℝ) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  explicitConcZero (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d V t

theorem analyticalConcZero_def (P : PtCatalyst) (T d θ : ℝ) (V : ℝ → ℝ) (t : ℝ) :
    P.analyticalConcZero T d θ V t =
      explicitConcZero (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d V t := rfl

@[simp, grind =] theorem analyticalConc_zero (P : PtCatalyst) (T c₀ d θ : ℝ) (V : ℝ → ℝ) :
    P.analyticalConc T c₀ d θ V 0 = c₀ :=
  explicitConc_zero c₀ (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d V

@[simp, grind =] theorem analyticalConcZero_zero (P : PtCatalyst) (T d θ : ℝ) (V : ℝ → ℝ) :
    P.analyticalConcZero T d θ V 0 = 0 :=
  explicitConcZero_zero (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d V

/-- Full PtO monolayer passivation ($\theta = 1$) freezes `analyticalConc` at `c₀`. -/
@[simp, grind =] theorem analyticalConc_theta_one (P : PtCatalyst) (T c₀ d : ℝ) (V : ℝ → ℝ)
    (t : ℝ) : P.analyticalConc T c₀ d 1 V t = c₀ := by
  rw [analyticalConc_def, P.B1_theta_one, P.B2_theta_one, explicitConc_B1_B2_zero]

/-- Full PtO monolayer passivation ($\theta = 1$) keeps `analyticalConcZero` identically zero. -/
@[simp, grind =] theorem analyticalConcZero_theta_one (P : PtCatalyst) (T d : ℝ) (V : ℝ → ℝ)
    (t : ℝ) : P.analyticalConcZero T d 1 V t = 0 := by
  rw [analyticalConcZero_def, explicitConcZero_def, P.B1_theta_one, P.B2_theta_one,
    explicitConc_B1_B2_zero]

/-- Classical reaction-kinetics ODE $\frac{\mathrm{d}c}{\mathrm{d}t} = B_3 d^2 r_{\mathrm{dissol}}$
satisfied by `P.analyticalConc` for continuous voltage `V`. -/
theorem hasDerivAt_analyticalConc (P : PtCatalyst) (T c₀ d θ : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (t : ℝ) :
    HasDerivAt (P.analyticalConc T c₀ d θ V)
      (P.B3 * d ^ 2 * P.rDissol T (P.analyticalConc T c₀ d θ V t) d θ (V t)) t := by
  rw [← P.constGeomRHS_eq_B3_mul_sq_mul_rDissol]
  exact hasDerivAt_explicitConc c₀ (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d hV t

/-- Classical reaction-kinetics ODE satisfied by `P.analyticalConc` at any continuity point `t` of
a bounded Borel-measurable voltage `V`. -/
theorem hasDerivAt_analyticalConc_of_measurable_of_bdd (P : PtCatalyst) (T c₀ d θ : ℝ)
    {V : ℝ → ℝ} {t : ℝ} (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M)
    (hVt : ContinuousAt V t) :
    HasDerivAt (P.analyticalConc T c₀ d θ V)
      (P.B3 * d ^ 2 * P.rDissol T (P.analyticalConc T c₀ d θ V t) d θ (V t)) t := by
  rw [← P.constGeomRHS_eq_B3_mul_sq_mul_rDissol]
  exact hasDerivAt_explicitConc_of_measurable_of_bdd c₀ (P.B1 T d θ) (P.B2 T d θ) P.B3
    (P.B4 T d θ) P.beta1 d hV_meas hV_bdd hVt

/-- Uniqueness of the constant-geometry Cauchy problem for `P : PtCatalyst` under continuous `V`. -/
theorem isConstGeomCauchySolution_iff_eqOn_analyticalConcZero (P : PtCatalyst) (T d θ : ℝ)
    {V c : ℝ → ℝ} {tMax : ℝ} (hV : Continuous V) (htMax : 0 ≤ tMax)
    (hc_cont : ContinuousOn c (Icc 0 tMax)) :
    IsConstGeomCauchySolution (P.B1 T d θ) (P.B2 T d θ) P.B3 (P.B4 T d θ) P.beta1 d V tMax c ↔
      ∀ t ∈ Icc 0 tMax, c t = P.analyticalConcZero T d θ V t :=
  isConstGeomCauchySolution_iff_eqOn_explicitConcZero hV htMax hc_cont

/-- Nonnegativity of `P.analyticalConc` for $c_0 \ge 0$, $\theta \le 1$, and $t \ge 0$. -/
theorem analyticalConc_nonneg {P : PtCatalyst} (hP : P.IsPhysical) {c₀ θ t : ℝ} (hc₀ : 0 ≤ c₀)
    (hθ : θ ≤ 1) (T d : ℝ) (V : ℝ → ℝ) (ht : 0 ≤ t) :
    0 ≤ P.analyticalConc T c₀ d θ V t :=
  explicitConc_nonneg hc₀
    (mul_nonneg (P.B1_nonneg hP.nu1_pos.le hP.Gamma_pos.le hθ T d) hP.B3_pos.le) V ht

/-- Preservation of `IsPhysicalState` along `P.analyticalConc` for all $t \ge 0$. -/
theorem isPhysicalState_analyticalConc {P : PtCatalyst} (hP : P.IsPhysical) {c₀ d θ t : ℝ}
    (hstate₀ : IsPhysicalState c₀ d θ) (T : ℝ) (V : ℝ → ℝ) (ht : 0 ≤ t) :
    IsPhysicalState (P.analyticalConc T c₀ d θ V t) d θ :=
  isPhysicalState_iff _ _ _ |>.mpr
    ⟨P.analyticalConc_nonneg hP hstate₀.conc_nonneg hstate₀.theta_le_one T d V ht,
      hstate₀.diam_nonneg, hstate₀.theta_nonneg, hstate₀.theta_le_one⟩

/-- Strict positivity of `P.analyticalConc` for $t > 0$ under continuous `V` when $\theta < 1$,
$d \ne 0$, and $c_0 \ge 0$. -/
theorem analyticalConc_pos_of_continuous {P : PtCatalyst} (hP : P.IsPhysical) {c₀ d θ t : ℝ}
    {V : ℝ → ℝ} (hV : Continuous V) (hc₀ : 0 ≤ c₀) (hd : d ≠ 0) (hθ : θ < 1) (T : ℝ)
    (ht : 0 < t) : 0 < P.analyticalConc T c₀ d θ V t :=
  explicitConc_pos_of_continuous hV hc₀
    (mul_pos (P.B1_pos hP.nu1_pos hP.Gamma_pos hθ T d) hP.B3_pos) hd ht

/-- Strict positivity of `P.analyticalConc` for $t > 0$ under bounded measurable `V` when
$\theta < 1$, $d \ne 0$, and $c_0 \ge 0$. -/
theorem analyticalConc_pos_of_measurable_of_bdd {P : PtCatalyst} (hP : P.IsPhysical)
    {c₀ d θ t : ℝ} {V : ℝ → ℝ} (hV_meas : Measurable V) (hV_bdd : ∃ M, ∀ s, ‖V s‖ ≤ M)
    (hc₀ : 0 ≤ c₀) (hd : d ≠ 0) (hθ : θ < 1) (T : ℝ) (ht : 0 < t) :
    0 < P.analyticalConc T c₀ d θ V t :=
  explicitConc_pos_of_measurable_of_bdd hV_meas hV_bdd hc₀
    (mul_pos (P.B1_pos hP.nu1_pos hP.Gamma_pos hθ T d) hP.B3_pos) hd ht

/-- Closed-form relaxation of `P.analyticalConc` toward `P.dissolEquilConc` under `constVoltage V₀`
when $\theta < 1$ and $d \ne 0$. -/
theorem analyticalConc_constVoltage {P : PtCatalyst} (hP : P.IsPhysical) {d θ : ℝ} (hd : d ≠ 0)
    (hθ : θ < 1) (T c₀ V₀ t : ℝ) :
    P.analyticalConc T c₀ d θ (constVoltage V₀) t =
      c₀ * Real.exp (-(P.B2 T d θ * P.B3 * d ^ 2 * Real.exp (-P.beta1 * P.B4 T d θ * V₀)) * t) +
        P.dissolEquilConc T d θ V₀ *
          (1 - Real.exp
            (-(P.B2 T d θ * P.B3 * d ^ 2 * Real.exp (-P.beta1 * P.B4 T d θ * V₀)) * t)) := by
  have hB2_pos : 0 < P.B2 T d θ := P.B2_pos hP.nu2_pos hP.Gamma_pos hP.cref_pos hθ T d
  have hne := (mul_pos (mul_pos hB2_pos hP.B3_pos) (sq_pos_of_ne_zero hd)).ne'
  rw [analyticalConc_def, P.dissolEquilConc_def,
    explicitConc_constVoltage_of_ne_zero hne c₀ (P.B1 T d θ) (P.B4 T d θ) P.beta1 V₀ t]

/-- Long-time Nernst/Gibbs–Thomson equilibrium limit under `constVoltage V₀` ($\theta < 1$,
$d \ne 0$). -/
theorem tendsto_analyticalConc_constVoltage_atTop {P : PtCatalyst} (hP : P.IsPhysical) {d θ : ℝ}
    (hd : d ≠ 0) (hθ : θ < 1) (T c₀ V₀ : ℝ) :
    Tendsto (P.analyticalConc T c₀ d θ (constVoltage V₀)) atTop
      (𝓝 (P.dissolEquilConc T d θ V₀)) := by
  have hB2_pos : 0 < P.B2 T d θ := P.B2_pos hP.nu2_pos hP.Gamma_pos hP.cref_pos hθ T d
  have hpos := mul_pos (mul_pos hB2_pos hP.B3_pos) (sq_pos_of_ne_zero hd)
  rw [P.dissolEquilConc_def]
  exact tendsto_explicitConc_constVoltage_atTop hpos c₀ (P.B1 T d θ) (P.B4 T d θ) P.beta1 V₀

end PtCatalyst

/-! ### 5. Concrete Catalyst Instantiation on AST Voltage Protocols -/

/-- Under `doeHatVoltage`, `tableOneCatalyst.analyticalConcZero` is a global classical solution of
the constant-geometry Cauchy problem on `(0, tMax)` for every `tMax : ℝ`. -/
theorem tableOneCatalyst_isConstGeomCauchySolution_doeHatVoltage (tMax : ℝ) :
    IsConstGeomCauchySolution (tableOneCatalyst.B1 stdTemp tableOneCatalyst.dPt 0)
      (tableOneCatalyst.B2 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.B3
      (tableOneCatalyst.B4 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.beta1
      tableOneCatalyst.dPt doeHatVoltage tMax
      (tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 doeHatVoltage) :=
  isConstGeomCauchySolution_explicitConcZero _ _ _ _ _ _ continuous_doeHatVoltage tMax

/-- Global uniqueness of the DOE $\Lambda$-shaped analytical concentration on `[0, tMax]`. -/
theorem tableOneCatalyst_isConstGeomCauchySolution_doeHatVoltage_iff {c : ℝ → ℝ} {tMax : ℝ}
    (htMax : 0 ≤ tMax) (hc_cont : ContinuousOn c (Icc 0 tMax)) :
    IsConstGeomCauchySolution (tableOneCatalyst.B1 stdTemp tableOneCatalyst.dPt 0)
        (tableOneCatalyst.B2 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.B3
        (tableOneCatalyst.B4 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.beta1
        tableOneCatalyst.dPt doeHatVoltage tMax c ↔
      ∀ t ∈ Icc 0 tMax,
        c t = tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 doeHatVoltage t :=
  tableOneCatalyst.isConstGeomCauchySolution_iff_eqOn_analyticalConcZero
    stdTemp tableOneCatalyst.dPt 0 continuous_doeHatVoltage htMax hc_cont

/-- Nonnegativity $c(t) \ge 0$ ($t \ge 0$) of `tableOneCatalyst.analyticalConcZero` under
`doeHatVoltage`. -/
theorem tableOneCatalyst_analyticalConcZero_doeHatVoltage_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 doeHatVoltage t :=
  tableOneCatalyst.analyticalConc_nonneg tableOneCatalyst_isPhysical le_rfl zero_le_one
    stdTemp tableOneCatalyst.dPt doeHatVoltage ht

/-- Strict positivity $c(t) > 0$ ($t > 0$) of `tableOneCatalyst.analyticalConcZero` under
`doeHatVoltage`. -/
theorem tableOneCatalyst_analyticalConcZero_doeHatVoltage_pos {t : ℝ} (ht : 0 < t) :
    0 < tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 doeHatVoltage t :=
  tableOneCatalyst.analyticalConc_pos_of_continuous tableOneCatalyst_isPhysical
    continuous_doeHatVoltage le_rfl tableOneCatalyst_isPhysical.dPt_pos.ne' zero_lt_one stdTemp ht

private lemma bdd_ttuImpulseVoltage : ∃ M, ∀ s, ‖ttuImpulseVoltage s‖ ≤ M :=
  ⟨max |(0.6 : ℝ)| |(0.9 : ℝ)|, fun s ↦ by
    rw [ttuImpulseVoltage_def]; exact norm_impulseVoltage_le 10 0.6 0.9 s⟩

private lemma bdd_nissanAngleVoltage : ∃ M, ∀ s, ‖nissanAngleVoltage s‖ ≤ M :=
  ⟨max |(0.6 : ℝ)| |(0.95 : ℝ)|, fun s ↦ by
    rw [nissanAngleVoltage_def]; exact norm_angleVoltage_le (by norm_num) 0.6 0.95 s⟩

/-- Global continuity on `ℝ` of `tableOneCatalyst.analyticalConcZero` under `ttuImpulseVoltage`. -/
theorem continuous_tableOneCatalyst_analyticalConcZero_ttuImpulseVoltage :
    Continuous
      (tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 ttuImpulseVoltage) :=
  continuous_explicitConcZero_of_measurable_of_bdd _ _ _ _ _ _
    measurable_ttuImpulseVoltage bdd_ttuImpulseVoltage

/-- Nonnegativity $c(t) \ge 0$ ($t \ge 0$) of `tableOneCatalyst.analyticalConcZero` under
`ttuImpulseVoltage`. -/
theorem tableOneCatalyst_analyticalConcZero_ttuImpulseVoltage_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 ttuImpulseVoltage t :=
  tableOneCatalyst.analyticalConc_nonneg tableOneCatalyst_isPhysical le_rfl zero_le_one
    stdTemp tableOneCatalyst.dPt ttuImpulseVoltage ht

/-- Strict positivity $c(t) > 0$ ($t > 0$) of `tableOneCatalyst.analyticalConcZero` under
`ttuImpulseVoltage`. -/
theorem tableOneCatalyst_analyticalConcZero_ttuImpulseVoltage_pos {t : ℝ} (ht : 0 < t) :
    0 < tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 ttuImpulseVoltage t :=
  tableOneCatalyst.analyticalConc_pos_of_measurable_of_bdd tableOneCatalyst_isPhysical
    measurable_ttuImpulseVoltage bdd_ttuImpulseVoltage le_rfl
    tableOneCatalyst_isPhysical.dPt_pos.ne' zero_lt_one stdTemp ht

/-- On `(0, 5)`, `tableOneCatalyst.analyticalConcZero` under `ttuImpulseVoltage` satisfies
`IsConstGeomCauchySolution`. -/
theorem tableOneCatalyst_isConstGeomCauchySolution_ttuImpulseVoltage_left :
    IsConstGeomCauchySolution (tableOneCatalyst.B1 stdTemp tableOneCatalyst.dPt 0)
      (tableOneCatalyst.B2 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.B3
      (tableOneCatalyst.B4 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.beta1
      tableOneCatalyst.dPt ttuImpulseVoltage 5
      (tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 ttuImpulseVoltage) := by
  refine ⟨tableOneCatalyst.analyticalConcZero_zero _ _ _ _, fun t ht ↦ ?_⟩
  have hcont : ContinuousAt ttuImpulseVoltage t := by
    refine continuousAt_const (y := (0.9 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [ttuImpulseVoltage_def]
    exact impulseVoltage_of_mem_Ico_left (p := 10) (Vmin := 0.6) (Vmax := 0.9)
      ⟨hs.1.le, by linarith [hs.2]⟩
  exact hasDerivAt_explicitConcZero_of_measurable_of_bdd _ _ _ _ _ _
    measurable_ttuImpulseVoltage bdd_ttuImpulseVoltage hcont

/-- On `(5, 10)`, `tableOneCatalyst.analyticalConcZero` under `ttuImpulseVoltage` satisfies the
classical constant-geometry ODE at every `t ∈ (5, 10)`. -/
theorem tableOneCatalyst_hasDerivAt_analyticalConcZero_ttuImpulseVoltage_right {t : ℝ}
    (ht : t ∈ Ioo 5 10) :
    HasDerivAt
      (tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 ttuImpulseVoltage)
      (constGeomRHS (tableOneCatalyst.B1 stdTemp tableOneCatalyst.dPt 0)
        (tableOneCatalyst.B2 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.B3
        (tableOneCatalyst.B4 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.beta1
        tableOneCatalyst.dPt ttuImpulseVoltage t
        (tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 ttuImpulseVoltage t))
      t := by
  have hcont : ContinuousAt ttuImpulseVoltage t := by
    refine continuousAt_const (y := (0.6 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [ttuImpulseVoltage_def]
    exact impulseVoltage_of_mem_Ico_right (p := 10) (Vmin := 0.6) (Vmax := 0.9)
      ⟨by linarith [hs.1], hs.2⟩
  exact hasDerivAt_explicitConcZero_of_measurable_of_bdd _ _ _ _ _ _
    measurable_ttuImpulseVoltage bdd_ttuImpulseVoltage hcont

/-- Global continuity on `ℝ` of `tableOneCatalyst.analyticalConcZero` under `nissanAngleVoltage`. -/
theorem continuous_tableOneCatalyst_analyticalConcZero_nissanAngleVoltage :
    Continuous
      (tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 nissanAngleVoltage) :=
  continuous_explicitConcZero_of_measurable_of_bdd _ _ _ _ _ _
    measurable_nissanAngleVoltage bdd_nissanAngleVoltage

/-- Nonnegativity $c(t) \ge 0$ ($t \ge 0$) of `tableOneCatalyst.analyticalConcZero` under
`nissanAngleVoltage`. -/
theorem tableOneCatalyst_analyticalConcZero_nissanAngleVoltage_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 nissanAngleVoltage t :=
  tableOneCatalyst.analyticalConc_nonneg tableOneCatalyst_isPhysical le_rfl zero_le_one
    stdTemp tableOneCatalyst.dPt nissanAngleVoltage ht

/-- Strict positivity $c(t) > 0$ ($t > 0$) of `tableOneCatalyst.analyticalConcZero` under
`nissanAngleVoltage`. -/
theorem tableOneCatalyst_analyticalConcZero_nissanAngleVoltage_pos {t : ℝ} (ht : 0 < t) :
    0 < tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 nissanAngleVoltage t :=
  tableOneCatalyst.analyticalConc_pos_of_measurable_of_bdd tableOneCatalyst_isPhysical
    measurable_nissanAngleVoltage bdd_nissanAngleVoltage le_rfl
    tableOneCatalyst_isPhysical.dPt_pos.ne' zero_lt_one stdTemp ht

/-- Across `(0, 10)`, `tableOneCatalyst.analyticalConcZero` under `nissanAngleVoltage` satisfies
`IsConstGeomCauchySolution`. -/
theorem tableOneCatalyst_isConstGeomCauchySolution_nissanAngleVoltage :
    IsConstGeomCauchySolution (tableOneCatalyst.B1 stdTemp tableOneCatalyst.dPt 0)
      (tableOneCatalyst.B2 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.B3
      (tableOneCatalyst.B4 stdTemp tableOneCatalyst.dPt 0) tableOneCatalyst.beta1
      tableOneCatalyst.dPt nissanAngleVoltage 10
      (tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0 nissanAngleVoltage) :=
  ⟨tableOneCatalyst.analyticalConcZero_zero _ _ _ _, fun _ ht ↦
    hasDerivAt_explicitConcZero_of_measurable_of_bdd _ _ _ _ _ _
      measurable_nissanAngleVoltage bdd_nissanAngleVoltage
      (hasDerivAt_nissanAngleVoltage ht).continuousAt⟩

/-- Under constant idle potential `constVoltage idleVoltage` (`0.65` V) at `stdTemp` (`353.15` K),
`tableOneCatalyst.analyticalConcZero` converges as $t \to \infty$ to `dissolEquilConc`. -/
theorem tendsto_tableOneCatalyst_analyticalConcZero_idleVoltage_atTop :
    Tendsto
      (tableOneCatalyst.analyticalConcZero stdTemp tableOneCatalyst.dPt 0
        (constVoltage idleVoltage))
      atTop (𝓝 (tableOneCatalyst.dissolEquilConc stdTemp tableOneCatalyst.dPt 0 idleVoltage)) :=
  tableOneCatalyst.tendsto_analyticalConc_constVoltage_atTop tableOneCatalyst_isPhysical
    tableOneCatalyst_isPhysical.dPt_pos.ne' zero_lt_one stdTemp 0 idleVoltage

end Papers.arxiv_2201_09768.PtDegradation
