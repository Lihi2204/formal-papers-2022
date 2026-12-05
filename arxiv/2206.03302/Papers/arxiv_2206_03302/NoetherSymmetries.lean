module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Analytic
   solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame",
   arXiv:2206.03302 (v1), https://arxiv.org/abs/2206.03302, DOI:
   https://doi.org/10.3390/universe8060325. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03302.Defs
public import Papers.arxiv_2206_03302.FieldEquations
public import Papers.arxiv_2206_03302.NoetherFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposition 1 Noether Symmetries for Jordan-Frame Hyperbolic Inflation (Section 3)

Formalizes Proposition 1 of `arXiv:2206.03302v1` (Section 3): the canonical
Model B parameters (`modelBSq`, `modelBGamma`, `modelBKappa`, `modelBLam`, `beta1`, `beta2`),
all symmetry generators (`X_1`, `X_2`, `X_3`, `X_4`, `\bar{X}_3`, `\bar{X}_4`, `X_5`, both
literal and repaired), their Fréchet derivative API on `positiveConfigDomain`, and proofs that
the repaired generators satisfy `isNoetherSymmetry` across
`positiveConfigDomain ×ˢ Set.univ`.

## Formalization Notes

See `Papers/arxiv_2206_03302/NoetherErrata.lean` for Case-1 counterexamples refuting the literal
typographical errors in `X_4`, `\bar{X}_3`, `\bar{X}_4`, and `X_5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open ContinuousLinearMap Filter Set Topology

/-! ### 1. Proposition 1 and Model B Parameters -/

/-- Auxiliary radical `√(3 (3 + 2 ω_BD))` governing the Model B normal coordinates. -/
def modelBSq (ωBD : ℝ) : ℝ :=
  Real.sqrt (3 * (3 + 2 * ωBD))

lemma modelBSq_def (ωBD : ℝ) : modelBSq ωBD = Real.sqrt (3 * (3 + 2 * ωBD)) := by
  rfl

lemma modelBSq_nonneg (ωBD : ℝ) : 0 ≤ modelBSq ωBD :=
  Real.sqrt_nonneg _

lemma modelBSq_sq {ωBD : ℝ} (hω : 0 ≤ 3 + 2 * ωBD) :
    modelBSq ωBD ^ 2 = 3 * (3 + 2 * ωBD) := by
  rw [modelBSq_def]
  exact Real.sq_sqrt (by linarith)

lemma modelBSq_pos {ωBD : ℝ} (hω : 0 < 3 + 2 * ωBD) : 0 < modelBSq ωBD := by
  rw [modelBSq_def]
  exact Real.sqrt_pos.mpr (by linarith)

lemma modelBSq_ne_zero {ωBD : ℝ} (hω : 0 < 3 + 2 * ωBD) : modelBSq ωBD ≠ 0 :=
  (modelBSq_pos hω).ne'

lemma three_add_modelBSq_pos (ωBD : ℝ) : 0 < 3 + modelBSq ωBD := by
  linarith [modelBSq_nonneg ωBD]

lemma three_add_modelBSq_ne_zero (ωBD : ℝ) : 3 + modelBSq ωBD ≠ 0 :=
  (three_add_modelBSq_pos ωBD).ne'

/-- Exponent `γ = 6 / (3 + √(3 (3 + 2 ω_BD)))` relating `φ` and `Ξ = φ a^γ`. -/
def modelBGamma (ωBD : ℝ) : ℝ :=
  6 / (3 + modelBSq ωBD)

lemma modelBGamma_def (ωBD : ℝ) : modelBGamma ωBD = 6 / (3 + modelBSq ωBD) := by
  rfl

/-- Model B coupling exponent `κ = √(3(3 + 2 ω_BD)) / 4 + 3 / 4`. -/
def modelBKappa (ωBD : ℝ) : ℝ :=
  modelBSq ωBD / 4 + 3 / 4

lemma modelBKappa_def (ωBD : ℝ) : modelBKappa ωBD = modelBSq ωBD / 4 + 3 / 4 := by
  rfl

@[simp]
lemma modelBKappa_apply (ωBD : ℝ) :
    modelBKappa ωBD = Real.sqrt (3 * (3 + 2 * ωBD)) / 4 + 3 / 4 := by
  rfl

/-- Literal coupling exponent `κ_lit = √(3(3 + 2 ω_BD)) / 2 + 3 / 4` from Section 4.2. -/
def modelBKappaLiteral (ωBD : ℝ) : ℝ :=
  modelBSq ωBD / 2 + 3 / 4

lemma modelBKappaLiteral_def (ωBD : ℝ) :
    modelBKappaLiteral ωBD = modelBSq ωBD / 2 + 3 / 4 := by
  rfl

/-- Model B potential exponent `λ = 2 κ`. -/
def modelBLam (ωBD : ℝ) : ℝ :=
  2 * modelBKappa ωBD

lemma modelBLam_apply (ωBD : ℝ) : modelBLam ωBD = 2 * modelBKappa ωBD := by
  rfl

/-- Exponent `β₁ = √3 (ω_BD + 1) / (2 √(3 + 2 ω_BD)) - 1 / 2` in `\bar{X}_3, \bar{X}_4`. -/
def beta1 (ωBD : ℝ) : ℝ :=
  Real.sqrt 3 * (ωBD + 1) / (2 * Real.sqrt (3 + 2 * ωBD)) - 1 / 2

@[simp]
lemma beta1_apply (ωBD : ℝ) :
    beta1 ωBD = Real.sqrt 3 * (ωBD + 1) / (2 * Real.sqrt (3 + 2 * ωBD)) - 1 / 2 := by
  rfl

/-- Exponent `β₂ = -1 / 2 - 3 / (2 √(3(3 + 2 ω_BD)))` in `\bar{X}_3, \bar{X}_4`. -/
def beta2 (ωBD : ℝ) : ℝ :=
  -1 / 2 - 3 / (2 * Real.sqrt (3 * (3 + 2 * ωBD)))

@[simp]
lemma beta2_apply (ωBD : ℝ) :
    beta2 ωBD = -1 / 2 - 3 / (2 * Real.sqrt (3 * (3 + 2 * ωBD))) := by
  rfl

/-! ### 2. Symmetry Generators (Literal and Repaired) -/

/-- Time component `ξ = 1` of `X_1 = ∂_t`. -/
def symX1_t : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun _ ↦ 1

@[simp]
lemma symX1_t_apply (p : ℝ × EuclideanSpace ℝ (Fin 3)) : symX1_t p = 1 := by
  rfl

/-- Spatial component `η = 0` of `X_1 = ∂_t`. -/
def symX1_q : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ 0

@[simp]
lemma symX1_q_apply (p : ℝ × EuclideanSpace ℝ (Fin 3)) : symX1_q p = 0 := by
  rfl

/-- Spatial generator `X_2 = ∂_ψ`. -/
def symX2_q : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ mkConfig 0 0 1

@[simp]
lemma symX2_q_apply (p : ℝ × EuclideanSpace ℝ (Fin 3)) : symX2_q p = mkConfig 0 0 1 := by
  rfl

/-- Spatial generator `X_3 = a ∂_a - 3 φ ∂_φ` for `(κ, λ) = (1/2, 1)`. -/
def symX3_q (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkConfig (p.2 0) (-3 * p.2 1) 0

@[simp]
lemma symX3_q_apply (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX3_q p = mkConfig (p.2 0) (-3 * p.2 1) 0 := by
  rfl

/-- Literal `X_4` from Proposition 1 with erroneous `2 / F₀²` factor in the `∂_ψ` component. -/
def symX4Literal_q (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkConfig (-(p.2 0) / 3 * p.2 2) (p.2 1 * p.2 2)
    (2 / F₀ ^ 2 * Real.log (p.2 0 / p.2 1 ^ (1 + ωBD)))

lemma symX4Literal_q_apply (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX4Literal_q ωBD F₀ p =
      mkConfig (-(p.2 0) / 3 * p.2 2) (p.2 1 * p.2 2)
        (2 / F₀ ^ 2 * Real.log (p.2 0 / p.2 1 ^ (1 + ωBD))) := by
  rfl

/-- Repaired `X_4` for `(κ, λ) = (1/2, 1)` with `1 / F₀²` in the `∂_ψ` component. -/
def symX4Repaired_q (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkConfig (-(p.2 0) / 3 * p.2 2) (p.2 1 * p.2 2)
    (1 / F₀ ^ 2 * Real.log (p.2 0 / p.2 1 ^ (1 + ωBD)))

lemma symX4Repaired_q_apply (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX4Repaired_q ωBD F₀ p =
      mkConfig (-(p.2 0) / 3 * p.2 2) (p.2 1 * p.2 2)
        (1 / F₀ ^ 2 * Real.log (p.2 0 / p.2 1 ^ (1 + ωBD))) := by
  rfl

/-- Literal `\bar{X}_3` from Proposition 1 with erroneous factor `6 / √(3(3 + 2 ω_BD))`. -/
def symX3BarLiteral_q (ωBD : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (p.2 1 ^ beta1 ωBD * p.2 0 ^ beta2 ωBD) •
    mkConfig 1 (-(6 / Real.sqrt (3 * (3 + 2 * ωBD))) * (p.2 1 / p.2 0)) 0

lemma symX3BarLiteral_q_apply (ωBD : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX3BarLiteral_q ωBD p =
      (p.2 1 ^ beta1 ωBD * p.2 0 ^ beta2 ωBD) •
        mkConfig 1 (-(6 / Real.sqrt (3 * (3 + 2 * ωBD))) * (p.2 1 / p.2 0)) 0 := by
  rfl

/-- Repaired `\bar{X}_3` for `(κ, λ) = (modelBKappa ω_BD, modelBLam ω_BD)` with
factor `6 / (3 + √(3(3 + 2 ω_BD)))`. -/
def symX3BarRepaired_q (ωBD : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (p.2 1 ^ beta1 ωBD * p.2 0 ^ beta2 ωBD) •
    mkConfig 1 (-(6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD)))) * (p.2 1 / p.2 0)) 0

lemma symX3BarRepaired_q_apply (ωBD : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX3BarRepaired_q ωBD p =
      (p.2 1 ^ beta1 ωBD * p.2 0 ^ beta2 ωBD) •
        mkConfig 1 (-(6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD)))) * (p.2 1 / p.2 0)) 0 := by
  rfl

/-- Literal `\bar{X}_4` from Proposition 1 with missing `6 / (3 + s)` factor and `8` instead
of `24 / (3 + s)` in the `∂_ψ` component. -/
def symX4BarLiteral_q (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let sq := Real.sqrt (3 * (3 + 2 * ωBD))
  (p.2 1 ^ beta1 ωBD * p.2 0 ^ beta2 ωBD) •
    mkConfig (-p.2 2) (p.2 2 * (p.2 1 / p.2 0))
      (8 * (ωBD + 3 / 2) / (F₀ ^ 2 * (sq + 1) * p.2 0) * p.2 1 ^ (-(1 + sq) / 2))

lemma symX4BarLiteral_q_apply (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX4BarLiteral_q ωBD F₀ p =
      (p.2 1 ^ beta1 ωBD * p.2 0 ^ beta2 ωBD) •
        mkConfig (-p.2 2) (p.2 2 * (p.2 1 / p.2 0))
          (8 * (ωBD + 3 / 2) /
            (F₀ ^ 2 * (Real.sqrt (3 * (3 + 2 * ωBD)) + 1) * p.2 0) *
            p.2 1 ^ (-(1 + Real.sqrt (3 * (3 + 2 * ωBD))) / 2)) := by
  rfl

/-- Repaired `\bar{X}_4` for `(κ, λ) = (modelBKappa ω_BD, modelBLam ω_BD)`. -/
def symX4BarRepaired_q (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let sq := Real.sqrt (3 * (3 + 2 * ωBD))
  (p.2 1 ^ beta1 ωBD * p.2 0 ^ beta2 ωBD) •
    mkConfig (-p.2 2) (6 / (3 + sq) * p.2 2 * (p.2 1 / p.2 0))
      (24 * (ωBD + 3 / 2) / (F₀ ^ 2 * (sq + 1) * (3 + sq) * p.2 0) *
        p.2 1 ^ (-(1 + sq) / 2))

lemma symX4BarRepaired_q_apply (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX4BarRepaired_q ωBD F₀ p =
      (p.2 1 ^ beta1 ωBD * p.2 0 ^ beta2 ωBD) •
        mkConfig (-p.2 2)
          (6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD))) * p.2 2 * (p.2 1 / p.2 0))
          (24 * (ωBD + 3 / 2) /
            (F₀ ^ 2 * (Real.sqrt (3 * (3 + 2 * ωBD)) + 1) *
              (3 + Real.sqrt (3 * (3 + 2 * ωBD))) * p.2 0) *
            p.2 1 ^ (-(1 + Real.sqrt (3 * (3 + 2 * ωBD))) / 2)) := by
  rfl

/-- Literal `X_5` from Proposition 1 with erroneous `-(√(3(3 + 2 ω_BD)) + 1) / (4 F₀²) ψ`
coefficient in the `∂_ψ` component. -/
def symX5Literal_q (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkConfig (-(p.2 0) / 3) (p.2 1)
    (-(Real.sqrt (3 * (3 + 2 * ωBD)) + 1) / (4 * F₀ ^ 2) * p.2 2)

@[simp]
lemma symX5Literal_q_apply (ωBD F₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX5Literal_q ωBD F₀ p =
      mkConfig (-(p.2 0) / 3) (p.2 1)
        (-(Real.sqrt (3 * (3 + 2 * ωBD)) + 1) / (4 * F₀ ^ 2) * p.2 2) := by
  rfl

/-- Repaired `X_5` for arbitrary `κ` and `λ = 1`: `(-a / 3, φ, (1/2 - κ) ψ)`. -/
def symX5Repaired_q (κ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkConfig (-(p.2 0) / 3) (p.2 1) ((1 / 2 - κ) * p.2 2)

@[simp]
lemma symX5Repaired_q_apply (κ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    symX5Repaired_q κ p = mkConfig (-(p.2 0) / 3) (p.2 1) ((1 / 2 - κ) * p.2 2) := by
  rfl

/-! ### 3. Fréchet Derivative API for Proposition 1 Generators -/

/-- Continuous linear map extracting the `i`-th spatial coordinate on `ℝ × ℝ³`. -/
def phaseCoordProj (i : Fin 3) : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (coordProj i).comp (snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))

@[simp]
lemma phaseCoordProj_apply (i : Fin 3) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    phaseCoordProj i w = w.2 i := by
  simp [phaseCoordProj]

/-- Coordinate projection `hasFDerivAt` on `ℝ × EuclideanSpace ℝ (Fin 3)`. -/
lemma hasFDerivAt_phaseCoord (i : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦ x.2 i) (phaseCoordProj i) p :=
  (phaseCoordProj i).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (phaseCoordProj_apply i x).symm)

/-- Fréchet derivative of a vector-valued map `x ↦ mkConfig (c0 x) (c1 x) (c2 x)`. -/
lemma hasFDerivAt_mkConfig {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c0 c1 c2 : G → ℝ} {L0 L1 L2 : G →L[ℝ] ℝ} {p : G}
    (h0 : HasFDerivAt c0 L0 p) (h1 : HasFDerivAt c1 L1 p) (h2 : HasFDerivAt c2 L2 p) :
    HasFDerivAt (fun x ↦ mkConfig (c0 x) (c1 x) (c2 x))
      (L0.smulRight (mkConfig 1 0 0) + L1.smulRight (mkConfig 0 1 0) +
        L2.smulRight (mkConfig 0 0 1)) p := by
  have hfun : (fun x ↦ mkConfig (c0 x) (c1 x) (c2 x)) =
      fun x ↦ c0 x • mkConfig 1 0 0 + c1 x • mkConfig 0 1 0 + c2 x • mkConfig 0 0 1 := by
    ext x i
    fin_cases i <;> simp [mkConfig_apply]
  rw [hfun]
  exact ((h0.smul_const (mkConfig 1 0 0)).add (h1.smul_const (mkConfig 0 1 0))).add
    (h2.smul_const (mkConfig 0 0 1))

/-- Evaluation of the `smulRight`-basis sum produced by `hasFDerivAt_mkConfig`. -/
lemma smulRight_mkConfig_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L0 L1 L2 : G →L[ℝ] ℝ) (w : G) :
    (L0.smulRight (mkConfig 1 0 0) + L1.smulRight (mkConfig 0 1 0) +
      L2.smulRight (mkConfig 0 0 1)) w = mkConfig (L0 w) (L1 w) (L2 w) := by
  ext i
  fin_cases i <;> simp [mkConfig_apply]

/-- Neighborhood of `(t, q)` inside `ℝ × positiveConfigDomain`. -/
lemma mem_nhds_positiveConfigDomain {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    {p : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < p.2 0 ∧ 0 < p.2 1} ∈ 𝓝 (t, q) := by
  have heq : {p : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < p.2 0 ∧ 0 < p.2 1} =
      {p | 0 < phaseCoordProj 0 p} ∩ {p | 0 < phaseCoordProj 1 p} := by
    ext p
    simp
  rw [heq]
  refine ((isOpen_lt continuous_const (phaseCoordProj 0).continuous).inter
    (isOpen_lt continuous_const (phaseCoordProj 1).continuous)).mem_nhds ?_
  simpa using (mem_positiveConfigDomain_iff q).mp hq

private lemma hasFDerivAt_rpow_prod (r1 r2 : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 1 ^ r1 * p.2 0 ^ r2)
      ((q 1 ^ r1 * q 0 ^ r2) •
        ((r1 / q 1) • phaseCoordProj 1 + (r2 / q 0) • phaseCoordProj 0)) (t, q) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  have hr1 : HasDerivAt (fun x : ℝ ↦ x ^ r1) (r1 * q 1 ^ (r1 - 1)) (q 1) :=
    Real.hasDerivAt_rpow_const (p := r1) (Or.inl hq1.ne')
  have hr2 : HasDerivAt (fun x : ℝ ↦ x ^ r2) (r2 * q 0 ^ (r2 - 1)) (q 0) :=
    Real.hasDerivAt_rpow_const (p := r2) (Or.inl hq0.ne')
  refine ((hr1.comp_hasFDerivAt (t, q) (hasFDerivAt_phaseCoord 1 (t, q))).mul
    (hr2.comp_hasFDerivAt (t, q) (hasFDerivAt_phaseCoord 0 (t, q)))).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
  have hp1 : q 1 ^ r1 = q 1 ^ (r1 - 1) * q 1 := by
    rw [← Real.rpow_add_one hq1.ne' (r1 - 1), sub_add_cancel]
  have hp0 : q 0 ^ r2 = q 0 ^ (r2 - 1) * q 0 := by
    rw [← Real.rpow_add_one hq0.ne' (r2 - 1), sub_add_cancel]
  simp only [add_apply, smul_apply, Function.comp_apply, phaseCoordProj_apply, smul_eq_mul]
  rw [hp1, hp0]
  field_simp [hq0.ne', hq1.ne']
  ring

private lemma smul_mkConfig_eq (s a φ ψ : ℝ) :
    s • mkConfig a φ ψ = mkConfig (s * a) (s * φ) (s * ψ) := by
  ext i
  fin_cases i <;> simp [mkConfig_apply]

/-- `symX1_t` has zero Fréchet derivative everywhere. -/
theorem hasFDerivAt_symX1_t (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt symX1_t (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
  hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p

/-- `symX1_t` is differentiable everywhere. -/
theorem differentiableAt_symX1_t (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ symX1_t p :=
  (hasFDerivAt_symX1_t p).differentiableAt

/-- `symX1_q` has zero Fréchet derivative everywhere. -/
theorem hasFDerivAt_symX1_q (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt symX1_q
      (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p :=
  hasFDerivAt_const (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 3)) p

/-- `symX1_q` is differentiable everywhere. -/
theorem differentiableAt_symX1_q (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ symX1_q p :=
  (hasFDerivAt_symX1_q p).differentiableAt

/-- `symX2_q` has zero Fréchet derivative everywhere. -/
theorem hasFDerivAt_symX2_q (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt symX2_q
      (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p :=
  hasFDerivAt_const (𝕜 := ℝ) (mkConfig 0 0 1) p

/-- `symX2_q` is differentiable everywhere. -/
theorem differentiableAt_symX2_q (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ symX2_q p :=
  (hasFDerivAt_symX2_q p).differentiableAt

/-- Fréchet derivative of `symX3_q` at any point `p`. -/
theorem hasFDerivAt_symX3_q (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt symX3_q
      ((phaseCoordProj 0).smulRight (mkConfig 1 0 0) +
        ((-3 : ℝ) • phaseCoordProj 1).smulRight (mkConfig 0 1 0) +
        (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (mkConfig 0 0 1)) p :=
  hasFDerivAt_mkConfig (hasFDerivAt_phaseCoord 0 p)
    ((hasFDerivAt_phaseCoord 1 p).const_smul (-3 : ℝ)) (hasFDerivAt_const (0 : ℝ) p)

/-- `symX3_q` is differentiable everywhere. -/
theorem differentiableAt_symX3_q (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ symX3_q p :=
  (hasFDerivAt_symX3_q p).differentiableAt

/-- Directional derivative of `symX3_q`:
`fderiv ℝ symX3_q p w = mkConfig (w.2 0) (-3 * w.2 1) 0`. -/
@[simp]
theorem fderiv_symX3_q_apply (p w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ symX3_q p w = mkConfig (w.2 0) (-3 * w.2 1) 0 := by
  rw [(hasFDerivAt_symX3_q p).fderiv, smulRight_mkConfig_apply]
  simp

/-- General Fréchet derivative template for generators of the `X_4` shape on
`positiveConfigDomain`. -/
lemma hasFDerivAt_symX4_aux (c ωBD : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        mkConfig (-(p.2 0) / 3 * p.2 2) (p.2 1 * p.2 2)
          (c * Real.log (p.2 0 / p.2 1 ^ (1 + ωBD))))
      ((((-(q 2 / 3) • phaseCoordProj 0 - (q 0 / 3) • phaseCoordProj 2).smulRight
          (mkConfig 1 0 0)) +
        ((q 2 • phaseCoordProj 1 + q 1 • phaseCoordProj 2).smulRight (mkConfig 0 1 0))) +
        ((c • ((q 0)⁻¹ • phaseCoordProj 0 - ((1 + ωBD) / q 1) • phaseCoordProj 1)).smulRight
          (mkConfig 0 0 1))) (t, q) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  have hc0 := hasFDerivAt_phaseCoord 0 (t, q)
  have hc1 := hasFDerivAt_phaseCoord 1 (t, q)
  have hc2 := hasFDerivAt_phaseCoord 2 (t, q)
  have h0 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ -(p.2 0) / 3 * p.2 2)
      (-(q 2 / 3) • phaseCoordProj 0 - (q 0 / 3) • phaseCoordProj 2) (t, q) := by
    refine (((hc0.neg.const_mul (1 / 3 : ℝ)).mul hc2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul]; ring
  have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 1 * p.2 2)
      (q 2 • phaseCoordProj 1 + q 1 • phaseCoordProj 2) (t, q) := by
    refine (hc1.mul hc2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp; ring
  have hlog0 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.log (p.2 0))
      ((q 0)⁻¹ • phaseCoordProj 0) (t, q) := by
    refine ((Real.hasDerivAt_log hq0.ne').comp_hasFDerivAt (t, q) hc0).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp
  have hlog1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.log (p.2 1))
      ((q 1)⁻¹ • phaseCoordProj 1) (t, q) := by
    refine ((Real.hasDerivAt_log hq1.ne').comp_hasFDerivAt (t, q) hc1).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp
  have h2_raw : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        c * (Real.log (p.2 0) - (1 + ωBD) * Real.log (p.2 1)))
      (c • ((q 0)⁻¹ • phaseCoordProj 0 - ((1 + ωBD) / q 1) • phaseCoordProj 1)) (t, q) := by
    refine ((hlog0.sub (hlog1.const_mul (1 + ωBD))).const_mul c).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [sub_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have h2 : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ c * Real.log (p.2 0 / p.2 1 ^ (1 + ωBD)))
      (c • ((q 0)⁻¹ • phaseCoordProj 0 - ((1 + ωBD) / q 1) • phaseCoordProj 1)) (t, q) := by
    refine h2_raw.congr_of_eventuallyEq ?_
    filter_upwards [mem_nhds_positiveConfigDomain hq] with p hp
    rw [Real.log_div hp.1.ne' (Real.rpow_pos_of_pos hp.2 _).ne', Real.log_rpow hp.2]
  exact hasFDerivAt_mkConfig h0 h1 h2

/-- Fréchet derivative of `symX4Repaired_q` at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem hasFDerivAt_symX4Repaired_q (ωBD F₀ : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt (symX4Repaired_q ωBD F₀)
      ((((-(q 2 / 3) • phaseCoordProj 0 - (q 0 / 3) • phaseCoordProj 2).smulRight
          (mkConfig 1 0 0)) +
        ((q 2 • phaseCoordProj 1 + q 1 • phaseCoordProj 2).smulRight (mkConfig 0 1 0))) +
        (((1 / F₀ ^ 2) •
          ((q 0)⁻¹ • phaseCoordProj 0 - ((1 + ωBD) / q 1) • phaseCoordProj 1)).smulRight
          (mkConfig 0 0 1))) (t, q) :=
  hasFDerivAt_symX4_aux (1 / F₀ ^ 2) ωBD hq

/-- `symX4Repaired_q` is differentiable at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem differentiableAt_symX4Repaired_q (ωBD F₀ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    DifferentiableAt ℝ (symX4Repaired_q ωBD F₀) (t, q) :=
  (hasFDerivAt_symX4Repaired_q ωBD F₀ hq).differentiableAt

/-- Directional derivative of `symX4Repaired_q` at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem fderiv_symX4Repaired_q_apply (ωBD F₀ : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (symX4Repaired_q ωBD F₀) (t, q) w =
      mkConfig (-(w.2 0) / 3 * q 2 - q 0 / 3 * w.2 2)
        (w.2 1 * q 2 + q 1 * w.2 2)
        (1 / F₀ ^ 2 * (w.2 0 / q 0 - (1 + ωBD) * (w.2 1 / q 1))) := by
  rw [(hasFDerivAt_symX4Repaired_q ωBD F₀ hq).fderiv, smulRight_mkConfig_apply]
  congr 1
  · simp only [sub_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  · simp only [add_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul]
    ring
  · simp only [sub_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul, div_eq_mul_inv]
    ring

/-- General Fréchet derivative template for generators of the `\bar{X}_3` shape on
`positiveConfigDomain`. -/
lemma hasFDerivAt_symX3Bar_aux (c β₁ β₂ : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        (p.2 1 ^ β₁ * p.2 0 ^ β₂) • mkConfig 1 (-c * (p.2 1 / p.2 0)) 0)
      ((((q 1 ^ β₁ * q 0 ^ β₂) • ((β₁ / q 1) • phaseCoordProj 1 +
          (β₂ / q 0) • phaseCoordProj 0)).smulRight (mkConfig 1 0 0) +
        ((-c * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) •
          (((β₁ + 1) / q 1) • phaseCoordProj 1 +
            ((β₂ - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 1 0)) +
        (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (mkConfig 0 0 1)) (t, q) := by
  have h0 := hasFDerivAt_rpow_prod β₁ β₂ (t := t) hq
  have h1 := (hasFDerivAt_rpow_prod (β₁ + 1) (β₂ - 1) (t := t) hq).const_smul (-c)
  rw [smul_smul] at h1
  refine (hasFDerivAt_mkConfig h0 h1 (hasFDerivAt_const (0 : ℝ) (t, q))).congr_of_eventuallyEq ?_
  filter_upwards [mem_nhds_positiveConfigDomain hq] with p hp
  rw [smul_mkConfig_eq]
  ext i
  fin_cases i
  · simp [mkConfig_apply]
  · simp only [Fin.isValue, mul_one, neg_mul, mul_neg, mul_zero, Fin.mk_one, mkConfig_apply,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, neg_inj]
    rw [Real.rpow_add_one hp.2.ne', Real.rpow_sub_one hp.1.ne']
    ring
  · simp [mkConfig_apply]

/-- Fréchet derivative of `symX3BarRepaired_q` at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem hasFDerivAt_symX3BarRepaired_q (ωBD : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt (symX3BarRepaired_q ωBD)
      ((((q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) • ((beta1 ωBD / q 1) • phaseCoordProj 1 +
          (beta2 ωBD / q 0) • phaseCoordProj 0)).smulRight (mkConfig 1 0 0) +
        ((-(6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD)))) *
            (q 1 ^ (beta1 ωBD + 1) * q 0 ^ (beta2 ωBD - 1))) •
          (((beta1 ωBD + 1) / q 1) • phaseCoordProj 1 +
            ((beta2 ωBD - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 1 0)) +
        (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (mkConfig 0 0 1)) (t, q) :=
  hasFDerivAt_symX3Bar_aux (6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD)))) (beta1 ωBD) (beta2 ωBD) hq

/-- `symX3BarRepaired_q` is differentiable at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem differentiableAt_symX3BarRepaired_q (ωBD : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    DifferentiableAt ℝ (symX3BarRepaired_q ωBD) (t, q) :=
  (hasFDerivAt_symX3BarRepaired_q ωBD hq).differentiableAt

/-- Directional derivative of `symX3BarRepaired_q` at `(t, q)` for
`q ∈ positiveConfigDomain`. -/
theorem fderiv_symX3BarRepaired_q_apply (ωBD : ℝ) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (symX3BarRepaired_q ωBD) (t, q) w =
      (q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) •
        mkConfig (beta2 ωBD * (w.2 0 / q 0) + beta1 ωBD * (w.2 1 / q 1))
          (-(6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD)))) * (q 1 / q 0) *
            ((beta2 ωBD - 1) * (w.2 0 / q 0) + (beta1 ωBD + 1) * (w.2 1 / q 1)))
          0 := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  rw [(hasFDerivAt_symX3BarRepaired_q ωBD hq).fderiv, smulRight_mkConfig_apply,
    smul_mkConfig_eq]
  simp only [add_apply, smul_apply, phaseCoordProj_apply, zero_apply, smul_eq_mul, mul_zero]
  rw [Real.rpow_add_one hq1.ne', Real.rpow_sub_one hq0.ne']
  congr 1 <;> ring

/-- General Fréchet derivative template for generators of the `\bar{X}_4` shape on
`positiveConfigDomain`. -/
lemma hasFDerivAt_symX4Bar_aux (c₁ c₂ β₁ β₂ γ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        (p.2 1 ^ β₁ * p.2 0 ^ β₂) •
          mkConfig (-p.2 2) (c₁ * p.2 2 * (p.2 1 / p.2 0)) (c₂ / p.2 0 * p.2 1 ^ γ))
      (((-(q 1 ^ β₁ * q 0 ^ β₂) • phaseCoordProj 2 -
          (q 2 * (q 1 ^ β₁ * q 0 ^ β₂)) • ((β₁ / q 1) • phaseCoordProj 1 +
            (β₂ / q 0) • phaseCoordProj 0)).smulRight (mkConfig 1 0 0) +
        ((c₁ * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) • phaseCoordProj 2 +
          (c₁ * q 2 * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) •
            (((β₁ + 1) / q 1) • phaseCoordProj 1 +
              ((β₂ - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 1 0)) +
        ((c₂ * (q 1 ^ (β₁ + γ) * q 0 ^ (β₂ - 1))) •
          (((β₁ + γ) / q 1) • phaseCoordProj 1 +
            ((β₂ - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 0 1)) (t, q) := by
  have hc2 := hasFDerivAt_phaseCoord 2 (t, q)
  have hp0 := hasFDerivAt_rpow_prod β₁ β₂ (t := t) hq
  have hp1 := hasFDerivAt_rpow_prod (β₁ + 1) (β₂ - 1) (t := t) hq
  have h0 : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ -(p.2 2 * (p.2 1 ^ β₁ * p.2 0 ^ β₂)))
      (-(q 1 ^ β₁ * q 0 ^ β₂) • phaseCoordProj 2 -
        (q 2 * (q 1 ^ β₁ * q 0 ^ β₂)) • ((β₁ / q 1) • phaseCoordProj 1 +
          (β₂ / q 0) • phaseCoordProj 0)) (t, q) := by
    refine (hc2.mul hp0).neg.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul]; ring
  have h1 : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        c₁ * (p.2 2 * (p.2 1 ^ (β₁ + 1) * p.2 0 ^ (β₂ - 1))))
      ((c₁ * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) • phaseCoordProj 2 +
        (c₁ * q 2 * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) •
          (((β₁ + 1) / q 1) • phaseCoordProj 1 +
            ((β₂ - 1) / q 0) • phaseCoordProj 0)) (t, q) := by
    refine ((hc2.mul hp1).const_mul c₁).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul]; ring
  have h2 := (hasFDerivAt_rpow_prod (β₁ + γ) (β₂ - 1) (t := t) hq).const_smul c₂
  rw [smul_smul] at h2
  refine (hasFDerivAt_mkConfig h0 h1 h2).congr_of_eventuallyEq ?_
  filter_upwards [mem_nhds_positiveConfigDomain hq] with p hp
  rw [smul_mkConfig_eq]
  ext i
  fin_cases i
  · simp [mkConfig_apply]; ring
  · simp only [Fin.isValue, mul_neg, Fin.mk_one, mkConfig_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    rw [Real.rpow_add_one hp.2.ne', Real.rpow_sub_one hp.1.ne']
    ring
  · simp only [Fin.isValue, mul_neg, Fin.reduceFinMk, mkConfig_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    rw [Real.rpow_add hp.2, Real.rpow_sub_one hp.1.ne']
    ring

/-- Fréchet derivative of `symX4BarRepaired_q` at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem hasFDerivAt_symX4BarRepaired_q (ωBD F₀ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    HasFDerivAt (symX4BarRepaired_q ωBD F₀)
      (let sq := Real.sqrt (3 * (3 + 2 * ωBD))
      let c₁ := 6 / (3 + sq)
      let c₂ := 24 * (ωBD + 3 / 2) / (F₀ ^ 2 * (sq + 1) * (3 + sq))
      let β₁ := beta1 ωBD
      let β₂ := beta2 ωBD
      let γ := -(1 + sq) / 2
      ((-(q 1 ^ β₁ * q 0 ^ β₂) • phaseCoordProj 2 -
          (q 2 * (q 1 ^ β₁ * q 0 ^ β₂)) • ((β₁ / q 1) • phaseCoordProj 1 +
            (β₂ / q 0) • phaseCoordProj 0)).smulRight (mkConfig 1 0 0) +
        ((c₁ * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) • phaseCoordProj 2 +
          (c₁ * q 2 * (q 1 ^ (β₁ + 1) * q 0 ^ (β₂ - 1))) •
            (((β₁ + 1) / q 1) • phaseCoordProj 1 +
              ((β₂ - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 1 0)) +
        ((c₂ * (q 1 ^ (β₁ + γ) * q 0 ^ (β₂ - 1))) •
          (((β₁ + γ) / q 1) • phaseCoordProj 1 +
            ((β₂ - 1) / q 0) • phaseCoordProj 0)).smulRight (mkConfig 0 0 1)) (t, q) := by
  have haux := hasFDerivAt_symX4Bar_aux
    (6 / (3 + Real.sqrt (3 * (3 + 2 * ωBD))))
    (24 * (ωBD + 3 / 2) / (F₀ ^ 2 * (Real.sqrt (3 * (3 + 2 * ωBD)) + 1) *
      (3 + Real.sqrt (3 * (3 + 2 * ωBD)))))
    (beta1 ωBD) (beta2 ωBD) (-(1 + Real.sqrt (3 * (3 + 2 * ωBD))) / 2) (t := t) hq
  refine haux.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [symX4BarRepaired_q_apply]
  dsimp only
  congr 1
  ext i
  fin_cases i
  · simp [mkConfig_apply]
  · simp [mkConfig_apply]
  · simp [mkConfig_apply, div_div]

/-- `symX4BarRepaired_q` is differentiable at `(t, q)` for `q ∈ positiveConfigDomain`. -/
theorem differentiableAt_symX4BarRepaired_q (ωBD F₀ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain) :
    DifferentiableAt ℝ (symX4BarRepaired_q ωBD F₀) (t, q) :=
  (hasFDerivAt_symX4BarRepaired_q ωBD F₀ hq).differentiableAt

/-- Directional derivative of `symX4BarRepaired_q` at `(t, q)` for
`q ∈ positiveConfigDomain`. -/
theorem fderiv_symX4BarRepaired_q_apply (ωBD F₀ : ℝ) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain)
    (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (symX4BarRepaired_q ωBD F₀) (t, q) w =
      let sq := Real.sqrt (3 * (3 + 2 * ωBD))
      let c₁ := 6 / (3 + sq)
      let c₂ := 24 * (ωBD + 3 / 2) / (F₀ ^ 2 * (sq + 1) * (3 + sq))
      let β₁ := beta1 ωBD
      let β₂ := beta2 ωBD
      let γ := -(1 + sq) / 2
      (q 1 ^ β₁ * q 0 ^ β₂) •
        mkConfig
          (-(w.2 2) - q 2 * (β₂ * (w.2 0 / q 0) + β₁ * (w.2 1 / q 1)))
          (c₁ * (q 1 / q 0) * (w.2 2 + q 2 * ((β₂ - 1) * (w.2 0 / q 0) +
            (β₁ + 1) * (w.2 1 / q 1))))
          (c₂ / q 0 * q 1 ^ γ * ((β₂ - 1) * (w.2 0 / q 0) + (β₁ + γ) * (w.2 1 / q 1))) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  rw [(hasFDerivAt_symX4BarRepaired_q ωBD F₀ hq).fderiv, smulRight_mkConfig_apply,
    smul_mkConfig_eq]
  simp only [sub_apply, add_apply, smul_apply, phaseCoordProj_apply, smul_eq_mul]
  rw [Real.rpow_add_one hq1.ne', Real.rpow_sub_one hq0.ne', Real.rpow_add hq1]
  congr 1 <;> ring

/-- Fréchet derivative of `symX5Repaired_q κ` at any point `p`. -/
theorem hasFDerivAt_symX5Repaired_q (κ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (symX5Repaired_q κ)
      (((-(1 / 3 : ℝ)) • phaseCoordProj 0).smulRight (mkConfig 1 0 0) +
        (phaseCoordProj 1).smulRight (mkConfig 0 1 0) +
        ((1 / 2 - κ) • phaseCoordProj 2).smulRight (mkConfig 0 0 1)) p := by
  have h0 : HasFDerivAt (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦ -(x.2 0) / 3)
      ((-(1 / 3 : ℝ)) • phaseCoordProj 0) p := by
    refine (((hasFDerivAt_phaseCoord 0 p).const_mul (-(1 / 3 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by ring)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [smul_eq_mul]
  exact hasFDerivAt_mkConfig h0 (hasFDerivAt_phaseCoord 1 p)
    ((hasFDerivAt_phaseCoord 2 p).const_smul (1 / 2 - κ))

/-- `symX5Repaired_q κ` is differentiable everywhere. -/
theorem differentiableAt_symX5Repaired_q (κ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (symX5Repaired_q κ) p :=
  (hasFDerivAt_symX5Repaired_q κ p).differentiableAt

/-- Directional derivative of `symX5Repaired_q κ`:
`fderiv ℝ (symX5Repaired_q κ) p w = mkConfig (-(w.2 0) / 3) (w.2 1) ((1 / 2 - κ) * w.2 2)`. -/
@[simp]
theorem fderiv_symX5Repaired_q_apply (κ : ℝ) (p w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (symX5Repaired_q κ) p w = mkConfig (-(w.2 0) / 3) (w.2 1) ((1 / 2 - κ) * w.2 2) := by
  rw [(hasFDerivAt_symX5Repaired_q κ p).fderiv, smulRight_mkConfig_apply]
  congr 1
  · simp only [smul_apply, phaseCoordProj_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  · simp only [phaseCoordProj_apply]
  · simp only [smul_apply, phaseCoordProj_apply, smul_eq_mul]

/-! ### 4. Proposition 1 Proofs of Repaired Noether Symmetries -/

/-- Exact variation formula for `jordanPowerLagrangian` under purely spatial generators
`ξ = 0`. -/
lemma timeDepLagrangianVariation_jordanPower_zero_ξ
    (ωBD F₀ V₀ κ lam t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3))
    (η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    timeDepLagrangianVariation (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam)
      0 η t (q, v) =
      jordanPosDerivLM ωBD (F₀ * q 1 ^ κ) (F₀ * κ * q 1 ^ (κ - 1))
        (V₀ * q 1 ^ lam) (V₀ * lam * q 1 ^ (lam - 1)) q v (η (t, q)) +
        jordanVelDerivLM ωBD (powerCoupling F₀ κ) q v (fderiv ℝ η (t, q) (1, v)) := by
  have hq1 : 0 < q 1 := ((mem_positiveConfigDomain_iff q).mp hq).2
  have hF : HasDerivAt (powerCoupling F₀ κ) (F₀ * κ * q 1 ^ (κ - 1)) (q 1) := by
    have h := (Real.hasDerivAt_rpow_const (p := κ) (Or.inl hq1.ne')).const_mul F₀
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ powerCoupling_apply F₀ κ y)).congr_deriv ?_
    ring
  have hV : HasDerivAt (powerPotential V₀ lam) (V₀ * lam * q 1 ^ (lam - 1)) (q 1) := by
    have h := (Real.hasDerivAt_rpow_const (p := lam) (Or.inl hq1.ne')).const_mul V₀
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ powerPotential_apply V₀ lam y)).congr_deriv ?_
    ring
  have hpos_eq :
      fderiv ℝ (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam (y, v)) q =
        jordanPosDerivLM ωBD (F₀ * q 1 ^ κ) (F₀ * κ * q 1 ^ (κ - 1))
          (V₀ * q 1 ^ lam) (V₀ * lam * q 1 ^ (lam - 1)) q v := by
    have hfun : (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam (y, v)) =
        fun y ↦ jordanLagrangian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) (y, v) :=
      funext fun y ↦ jordanPowerLagrangian_def ωBD F₀ V₀ κ lam (y, v)
    rw [hfun]
    simpa [powerCoupling_apply, powerPotential_apply] using
      (hasFDerivAt_jordanLagrangian_pos ωBD hq1.ne' hF hV v).fderiv
  have hvel_eq :
      fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam (q, u)) v =
        jordanVelDerivLM ωBD (powerCoupling F₀ κ) q v := by
    have hfun : (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam (q, u)) =
        fun u ↦ jordanLagrangian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) (q, u) :=
      funext fun u ↦ jordanPowerLagrangian_def ωBD F₀ V₀ κ lam (q, u)
    rw [hfun]
    exact fderiv_jordanLagrangian_vel ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) q v
  rw [timeDepLagrangianVariation_apply, Pi.zero_apply, zero_mul, zero_add,
    noetherProlongationVel_zero_ξ, hpos_eq, hvel_eq]

private lemma isNoetherSymmetry_jordanPower_zero_ξ_iff
    (ωBD F₀ V₀ κ lam t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3))
    (η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam)
        0 η 0 t (q, v) ↔
      jordanPosDerivLM ωBD (F₀ * q 1 ^ κ) (F₀ * κ * q 1 ^ (κ - 1))
        (V₀ * q 1 ^ lam) (V₀ * lam * q 1 ^ (lam - 1)) q v (η (t, q)) +
        jordanVelDerivLM ωBD (powerCoupling F₀ κ) q v (fderiv ℝ η (t, q) (1, v)) = 0 := by
  rw [isNoetherSymmetry_def, timeDepLagrangianVariation_jordanPower_zero_ξ ωBD F₀ V₀ κ lam t hq v]
  simp

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]

private lemma modelB_rpow_identities (ωBD : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ modelBKappa ωBD * y ^ (modelBKappa ωBD - 1) = y ^ (modelBLam ωBD - 1) ∧
      (y ^ modelBKappa ωBD) ^ 2 = y ^ modelBLam ωBD ∧
      y ^ modelBLam ωBD = y ^ (modelBLam ωBD - 1) * y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_add hy, modelBLam_apply]
    ring_nf
  · rw [sq, ← Real.rpow_add hy, modelBLam_apply, two_mul]
  · rw [← Real.rpow_add_one hy.ne' (modelBLam ωBD - 1), sub_add_cancel]

private lemma modelB_params_of_pos {ωBD : ℝ} (hω : 0 < 3 + 2 * ωBD) :
    let s := Real.sqrt (3 * (3 + 2 * ωBD))
    0 < s ∧ s ^ 2 = 3 * (3 + 2 * ωBD) ∧
      ωBD = (s ^ 2 - 9) / 6 ∧
      modelBKappa ωBD = (s + 3) / 4 ∧
      modelBLam ωBD = (s + 3) / 2 ∧
      beta1 ωBD = (s ^ 2 - 2 * s - 3) / (4 * s) ∧
      beta2 ωBD = -(s + 3) / (2 * s) := by
  set r := Real.sqrt (3 + 2 * ωBD)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hω
  have hr_sq : r ^ 2 = 3 + 2 * ωBD := Real.sq_sqrt hω.le
  have hs_pos : 0 < Real.sqrt (3 * (3 + 2 * ωBD)) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) hω)
  have hs_sq : Real.sqrt (3 * (3 + 2 * ωBD)) ^ 2 = 3 * (3 + 2 * ωBD) :=
    Real.sq_sqrt (mul_pos (by norm_num) hω).le
  have hmul : Real.sqrt 3 * r = Real.sqrt (3 * (3 + 2 * ωBD)) :=
    (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) _).symm
  refine ⟨hs_pos, hs_sq, by linarith, by rw [modelBKappa_apply]; ring,
    by rw [modelBLam_apply, modelBKappa_apply]; ring, ?_,
    by rw [beta2_apply]; field_simp [hs_pos.ne']; ring⟩
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_eq : Real.sqrt (3 + 2 * ωBD) = r := rfl
  have hω_r : ωBD = (r ^ 2 - 3) / 2 := by linarith
  rw [beta1_apply, hr_eq, ← hmul, hω_r]
  field_simp [hr_pos.ne', h3_pos.ne']
  linear_combination -4 * h3_sq

/-- **Proposition 1 (`X_1`)**: `X_1 = ∂_t` is a Noether symmetry of `jordanPowerLagrangian` for
all parameters `ω_BD, F₀, V₀, κ, λ`. -/
theorem isNoetherSymmetry_X1 (ωBD F₀ V₀ κ lam t : ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam)
      symX1_t symX1_q (fun _ ↦ 0) t (q, v) :=
  isNoetherSymmetry_autonomous_timeTranslation (jordanPowerLagrangian ωBD F₀ V₀ κ lam) t (q, v)

/-- **Proposition 1 (`X_2`)**: `X_2 = ∂_ψ` is a Noether symmetry of `jordanPowerLagrangian` for
all parameters `ω_BD, F₀, V₀, κ, λ` on `positiveConfigDomain ×ˢ Set.univ`. -/
theorem isNoetherSymmetry_X2 (ωBD F₀ V₀ κ lam t : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain)
    (v : EuclideanSpace ℝ (Fin 3)) :
    isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam)
      0 symX2_q 0 t (q, v) := by
  rw [isNoetherSymmetry_jordanPower_zero_ξ_iff ωBD F₀ V₀ κ lam t hq v,
    (hasFDerivAt_symX2_q (t, q)).fderiv]
  simp [jordanPosDerivLM_apply, jordanVelDerivLM_apply, symX2_q_apply, mkConfig_apply]

/-- **Proposition 1 (`X_3`)**: `X_3 = a ∂_a - 3 φ ∂_φ` is a Noether symmetry of
`jordanPowerLagrangian` when `(κ, λ) = (1/2, 1)` on `positiveConfigDomain ×ˢ Set.univ`. -/
theorem isNoetherSymmetry_X3 (ωBD F₀ V₀ t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3)) :
    isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1)
      0 symX3_q 0 t (q, v) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  rw [isNoetherSymmetry_jordanPower_zero_ξ_iff ωBD F₀ V₀ (1 / 2) 1 t hq v,
    fderiv_symX3_q_apply, symX3_q_apply]
  simp only [jordanPosDerivLM_apply, jordanVelDerivLM_apply, powerCoupling_apply,
    mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.rpow_one, sub_self, Real.rpow_zero]
  have hhalf : q 1 ^ (1 / 2 : ℝ) * q 1 ^ (-1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hq1]; norm_num
  have hsq : (q 1 ^ (1 / 2 : ℝ)) ^ 2 = q 1 := rpow_half_sq hq1.le
  rw [show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by norm_num]
  have hF_sq : (F₀ * q 1 ^ (1 / 2 : ℝ)) ^ 2 = F₀ ^ 2 * q 1 := by linear_combination F₀ ^ 2 * hsq
  have hFF' : q 0 ^ 3 * (F₀ * q 1 ^ (1 / 2 : ℝ)) *
      (F₀ * (1 / 2 : ℝ) * q 1 ^ (-1 / 2 : ℝ)) = q 0 ^ 3 * F₀ ^ 2 / 2 := by
    linear_combination (q 0 ^ 3 * F₀ ^ 2 / 2) * hhalf
  rw [hF_sq, hFF']
  field_simp [hq0.ne', hq1.ne']
  ring

/-- **Proposition 1 (`X_4` repaired)**: With the corrected `1 / F₀²` factor in the `∂_ψ`
component, `X_4` is a Noether symmetry of `jordanPowerLagrangian` when `(κ, λ) = (1/2, 1)` and
`F₀ ≠ 0` on `positiveConfigDomain ×ˢ Set.univ`. -/
theorem isNoetherSymmetry_X4Repaired (ωBD F₀ V₀ t : ℝ) (hF₀ : F₀ ≠ 0)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain)
    (v : EuclideanSpace ℝ (Fin 3)) :
    isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1)
      0 (symX4Repaired_q ωBD F₀) 0 t (q, v) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  rw [isNoetherSymmetry_jordanPower_zero_ξ_iff ωBD F₀ V₀ (1 / 2) 1 t hq v,
    fderiv_symX4Repaired_q_apply ωBD F₀ hq, symX4Repaired_q_apply]
  simp only [jordanPosDerivLM_apply, jordanVelDerivLM_apply, powerCoupling_apply,
    mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.rpow_one, sub_self, Real.rpow_zero]
  have hhalf : q 1 ^ (1 / 2 : ℝ) * q 1 ^ (-1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hq1]; norm_num
  have hsq : (q 1 ^ (1 / 2 : ℝ)) ^ 2 = q 1 := rpow_half_sq hq1.le
  rw [show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by norm_num]
  have hF_sq : (F₀ * q 1 ^ (1 / 2 : ℝ)) ^ 2 = F₀ ^ 2 * q 1 := by linear_combination F₀ ^ 2 * hsq
  have hFF' : q 0 ^ 3 * (F₀ * q 1 ^ (1 / 2 : ℝ)) *
      (F₀ * (1 / 2 : ℝ) * q 1 ^ (-1 / 2 : ℝ)) = q 0 ^ 3 * F₀ ^ 2 / 2 := by
    linear_combination (q 0 ^ 3 * F₀ ^ 2 / 2) * hhalf
  rw [hF_sq, hFF']
  field_simp [hq0.ne', hq1.ne', hF₀]
  ring

/-- **Proposition 1 (`\bar{X}_3` repaired)**: With the corrected `6 / (3 + √(3(3 + 2 ω_BD)))`
factor, `\bar{X}_3` is a Noether symmetry of `jordanPowerLagrangian` for Model B parameters
`κ = modelBKappa ω_BD`, `λ = modelBLam ω_BD` whenever `0 < 3 + 2 * ω_BD`. -/
theorem isNoetherSymmetry_X3BarRepaired (ωBD F₀ V₀ t : ℝ) (hω : 0 < 3 + 2 * ωBD)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain)
    (v : EuclideanSpace ℝ (Fin 3)) :
    isNoetherSymmetry
      (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD))
      0 (symX3BarRepaired_q ωBD) 0 t (q, v) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  have hp := modelB_params_of_pos hω; dsimp only at hp
  rcases hp with ⟨hs_pos, _, hω_eq, hκ, hlam, hβ1, hβ2⟩
  rcases modelB_rpow_identities ωBD hq1 with ⟨hκ_sq, hκ_two, hlam_split⟩
  have hFκ_sq : (F₀ * q 1 ^ modelBKappa ωBD) ^ 2 = F₀ ^ 2 * q 1 ^ modelBLam ωBD := by
    linear_combination F₀ ^ 2 * hκ_two
  have hFFκ : q 0 ^ 3 * (F₀ * q 1 ^ modelBKappa ωBD) *
      (F₀ * modelBKappa ωBD * q 1 ^ (modelBKappa ωBD - 1)) =
      q 0 ^ 3 * F₀ ^ 2 * modelBKappa ωBD * q 1 ^ (modelBLam ωBD - 1) := by
    linear_combination q 0 ^ 3 * F₀ ^ 2 * modelBKappa ωBD * hκ_sq
  rw [isNoetherSymmetry_jordanPower_zero_ξ_iff ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD)
      t hq v, fderiv_symX3BarRepaired_q_apply ωBD hq, symX3BarRepaired_q_apply]
  simp_rw [smul_mkConfig_eq]
  simp only [jordanPosDerivLM_apply, jordanVelDerivLM_apply, powerCoupling_apply,
    mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, sub_zero]
  rw [hFFκ, hFκ_sq, hlam_split]
  generalize q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD = P
  generalize q 1 ^ (modelBLam ωBD - 1) = Qm
  rw [hβ1, hβ2, hκ, hlam]
  generalize Real.sqrt (3 * (3 + 2 * ωBD)) = s at hs_pos hω_eq ⊢
  have hs3 : 3 + s ≠ 0 := (by linarith : 0 < 3 + s).ne'
  rw [hω_eq]
  field_simp [hq0.ne', hq1.ne', hs_pos.ne', hs3]
  ring

/-- **Proposition 1 (`\bar{X}_4` repaired)**: With the corrected `6 / (3 + s)` factor in `∂_φ`
and `24 / (3 + s)` factor in `∂_ψ`, `\bar{X}_4` is a Noether symmetry of
`jordanPowerLagrangian` for Model B parameters `κ = modelBKappa ω_BD`, `λ = modelBLam ω_BD`
whenever `0 < 3 + 2 * ω_BD` and `F₀ ≠ 0`. -/
theorem isNoetherSymmetry_X4BarRepaired (ωBD F₀ V₀ t : ℝ) (hω : 0 < 3 + 2 * ωBD)
    (hF₀ : F₀ ≠ 0) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ positiveConfigDomain)
    (v : EuclideanSpace ℝ (Fin 3)) :
    isNoetherSymmetry
      (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD))
      0 (symX4BarRepaired_q ωBD F₀) 0 t (q, v) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  have hp := modelB_params_of_pos hω; dsimp only at hp
  rcases hp with ⟨hs_pos, _, hω_eq, hκ, hlam, hβ1, hβ2⟩
  rcases modelB_rpow_identities ωBD hq1 with ⟨hκ_sq, hκ_two, hlam_split⟩
  have hFκ_sq : (F₀ * q 1 ^ modelBKappa ωBD) ^ 2 = F₀ ^ 2 * q 1 ^ modelBLam ωBD := by
    linear_combination F₀ ^ 2 * hκ_two
  have hFFκ : q 0 ^ 3 * (F₀ * q 1 ^ modelBKappa ωBD) *
      (F₀ * modelBKappa ωBD * q 1 ^ (modelBKappa ωBD - 1)) =
      q 0 ^ 3 * F₀ ^ 2 * modelBKappa ωBD * q 1 ^ (modelBLam ωBD - 1) := by
    linear_combination q 0 ^ 3 * F₀ ^ 2 * modelBKappa ωBD * hκ_sq
  rw [isNoetherSymmetry_jordanPower_zero_ξ_iff ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD)
      t hq v, fderiv_symX4BarRepaired_q_apply ωBD F₀ hq, symX4BarRepaired_q_apply]
  dsimp only
  simp_rw [smul_mkConfig_eq]
  simp only [jordanPosDerivLM_apply, jordanVelDerivLM_apply, powerCoupling_apply,
    mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize Real.sqrt (3 * (3 + 2 * ωBD)) = s at hs_pos hω_eq hκ hlam hβ1 hβ2 ⊢
  have hs3 : 3 + s ≠ 0 := (by linarith : 0 < 3 + s).ne'
  have hs1 : s + 1 ≠ 0 := (by linarith : 0 < s + 1).ne'
  have hγ_mul : q 1 ^ modelBLam ωBD * q 1 ^ (-(1 + s) / 2) = q 1 := by
    rw [← Real.rpow_add hq1, hlam]
    have hexp : (s + 3) / 2 + -(1 + s) / 2 = 1 := by ring
    rw [hexp, Real.rpow_one]
  rw [hFFκ, hFκ_sq]
  have hγ_term : q 0 ^ 3 * (F₀ ^ 2 * q 1 ^ modelBLam ωBD) * v 2 *
      (q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD *
        (24 * (ωBD + 3 / 2) / (F₀ ^ 2 * (s + 1) * (3 + s)) / q 0 *
          q 1 ^ (-(1 + s) / 2) *
          ((beta2 ωBD - 1) * (v 0 / q 0) + (beta1 ωBD + -(1 + s) / 2) * (v 1 / q 1)))) =
      q 0 ^ 3 * F₀ ^ 2 * v 2 * (q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) *
        (24 * (ωBD + 3 / 2) / (F₀ ^ 2 * (s + 1) * (3 + s)) / q 0) *
        (q 1 ^ modelBLam ωBD * q 1 ^ (-(1 + s) / 2)) *
        ((beta2 ωBD - 1) * (v 0 / q 0) + (beta1 ωBD + -(1 + s) / 2) * (v 1 / q 1)) := by
    ring
  rw [hγ_term, hγ_mul, hlam_split]
  generalize q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD = P
  generalize q 1 ^ (modelBLam ωBD - 1) = Qm
  rw [hβ1, hβ2, hκ, hlam, hω_eq]
  field_simp [hq0.ne', hq1.ne', hs_pos.ne', hs3, hs1, hF₀]
  ring

/-- **Proposition 1 (`X_5` repaired)**: `X_5 = -(a / 3) ∂_a + φ ∂_φ + (1/2 - κ) ψ ∂_ψ` is a
Noether symmetry of `jordanPowerLagrangian` for arbitrary `κ` and `λ = 1` on
`positiveConfigDomain ×ˢ Set.univ`. -/
theorem isNoetherSymmetry_X5Repaired (ωBD F₀ V₀ κ t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (v : EuclideanSpace ℝ (Fin 3)) :
    isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ 1)
      0 (symX5Repaired_q κ) 0 t (q, v) := by
  obtain ⟨hq0, hq1⟩ := (mem_positiveConfigDomain_iff q).mp hq
  rw [isNoetherSymmetry_jordanPower_zero_ξ_iff ωBD F₀ V₀ κ 1 t hq v,
    fderiv_symX5Repaired_q_apply, symX5Repaired_q_apply]
  simp only [jordanPosDerivLM_apply, jordanVelDerivLM_apply, powerCoupling_apply,
    mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.rpow_one, sub_self, Real.rpow_zero]
  have hqm1 : q 1 ^ (κ - 1) = q 1 ^ κ / q 1 := by rw [Real.rpow_sub_one hq1.ne']
  rw [hqm1]
  field_simp [hq0.ne', hq1.ne']
  ring

end Papers.arxiv_2206_03302

end
