module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxiao Cui, Yonghui Xia, "Second-order
   differential equation with indefinite and repulsive singularities", arXiv:2204.03908 (v2),
   https://arxiv.org/abs/2204.03908, DOI: https://doi.org/10.1007/s40840-023-01497-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2204_03908.OperatorProperties

/-!
# Existence of Positive Periodic Solutions for Equations with Indefinite and Repulsive Singularities

This module formalizes the coefficient-radius conditions `(H₁)`, `(H₃)`, `(H₄)`, explicit outer
and inner radius bounds, and the three main existence theorems for positive `ω`-periodic solutions
of the damped second-order singular differential equation in the regimes `0 < ρ₂ < ρ₁`,
`0 < ρ₁ < ρ₂`, and `0 < ρ₁ = ρ₂`.

## Main declarations

- `Papers.arxiv_2204_03908.H1Condition`, `Papers.arxiv_2204_03908.h1Condition_def`,
  `Papers.arxiv_2204_03908.h1Condition_iff`, `Papers.arxiv_2204_03908.h1Condition_of_nonpos`:
  inner-radius condition `(H₁)` for `0 < ρ₂ < ρ₁` and equivalence with its radical form when
  `b_* ≤ 0`.
- `Papers.arxiv_2204_03908.H3Condition`, `Papers.arxiv_2204_03908.h3Condition_def`,
  `Papers.arxiv_2204_03908.h3Condition_iff`, `Papers.arxiv_2204_03908.h3Condition_of_nonpos`:
  inner-radius condition `(H₃)` for `0 < ρ₁ < ρ₂` and equivalence with its radical form when
  `b_* ≤ 0`.
- `Papers.arxiv_2204_03908.H4Condition`, `Papers.arxiv_2204_03908.h4Condition_def`,
  `Papers.arxiv_2204_03908.h4Condition_iff`: inner-radius condition `(H₄)` for `ρ₁ = ρ₂` with
  `b_* + c_* < 0`.
- `Papers.arxiv_2204_03908.OuterBound31`, `Papers.arxiv_2204_03908.OuterBound32`,
  `Papers.arxiv_2204_03908.OuterBound33`, `Papers.arxiv_2204_03908.InnerBound33CaseI`:
  explicit outer-sphere and Case I inner-sphere inequalities with `_def` and `_iff` APIs.
- `Papers.arxiv_2204_03908.theorem_3_1_of_outerBound`, `Papers.arxiv_2204_03908.theorem_3_1`:
  existence of positive `ω`-periodic solutions when `0 < ρ₂ < ρ₁`.
- `Papers.arxiv_2204_03908.theorem_3_2_of_outerBound`, `Papers.arxiv_2204_03908.theorem_3_2`:
  existence of positive `ω`-periodic solutions when `0 < ρ₁ < ρ₂`.
- `Papers.arxiv_2204_03908.theorem_3_3_case_one_of_bounds`,
  `Papers.arxiv_2204_03908.theorem_3_3_case_one_of_innerBound`,
  `Papers.arxiv_2204_03908.theorem_3_3_case_one`,
  `Papers.arxiv_2204_03908.theorem_3_3_case_two_of_outerBound`,
  `Papers.arxiv_2204_03908.theorem_3_3_case_two`, `Papers.arxiv_2204_03908.theorem_3_3`:
  existence of positive `ω`-periodic solutions when `0 < ρ₁ = ρ₂` in both Case I (`0 ≤ b_* + c_*`)
  and Case II (`b_* + c_* < 0`).
- `Papers.arxiv_2204_03908.h1Condition_pos_b_witness`,
  `Papers.arxiv_2204_03908.theorem_3_1_witness`,
  `Papers.arxiv_2204_03908.theorem_3_2_witness`,
  `Papers.arxiv_2204_03908.theorem_3_3_witness`: unconditional damped non-vacuity checks.

## Source correspondence

- `indefinite-repulsive-2022-4-27.tex`:
  - Section 3 (Theorem 3.1, condition `(H₁)`): `H1Condition`, `h1Condition_of_nonpos`,
    `OuterBound31`, `theorem_3_1_of_outerBound`, `theorem_3_1`.
  - Section 3 (Theorem 3.2, condition `(H₃)`): `H3Condition`, `h3Condition_of_nonpos`,
    `OuterBound32`, `theorem_3_2_of_outerBound`, `theorem_3_2`.
  - Section 3 (Theorem 3.3, condition `(H₄)`, Cases I and II): `InnerBound33CaseI`,
    `H4Condition`, `OuterBound33`, `theorem_3_3_case_one_of_bounds`,
    `theorem_3_3_case_one_of_innerBound`, `theorem_3_3_case_one`,
    `theorem_3_3_case_two_of_outerBound`, `theorem_3_3_case_two`, `theorem_3_3`.

## Formalization notes

- Quantifier scope for `(r, R)` (Theorem 3.1, Theorem 3.2, Theorem 3.3): the compiled source states
  `∃ R > r > 0` before conditions `(H₁)`–`(H₄)` and Case I (`b_* + c_* ≥ 0`) even though `R` does
  not appear in `(H₁)`–`(H₄)` and neither `r` nor `R` appears in `b_* + c_* ≥ 0`, whereas the proofs
  select `R > r` sufficiently large from `(H₂)` (and `r > 0` sufficiently small in Case I). We
  formalize both the fixed-radius versions (`theorem_3_1_of_outerBound`,
  `theorem_3_2_of_outerBound`, `theorem_3_3_case_one_of_bounds`,
  `theorem_3_3_case_two_of_outerBound`) and the repaired existential-radius versions (`theorem_3_1`,
  `theorem_3_2`, `theorem_3_3_case_one`, `theorem_3_3_case_two`, `theorem_3_3`).
- Sign of `b_*` in `(H₁)` and `(H₃)` (Theorem 3.1, Theorem 3.2): the source writes
  `(-b_* / e_*)^(1/(1-α))`, which is ill-posed as a real fractional power when `b_* > 0`; since
  `e_* * (σ * r)^(1-α) + b_* ≥ 0` holds automatically for all `r > 0` when `b_* ≥ 0`, `H1Condition`
  and `H3Condition` clamp the base via `max 0 (-b_* / e_*)` and reduce to the source expression
  when `b_* ≤ 0` (`h1Condition_of_nonpos`, `h3Condition_of_nonpos`).
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2204_03908

open FunctionalSpaces FixedPoint

/-! ### 1. Radius Conditions and Explicit Bounds -/

/-- Radius condition `(H₁)` for `0 < ρ₂ < ρ₁`, clamping `-b_* / e_*` at `0` so real fractional
powers remain valid when `b_* > 0`. -/
def H1Condition (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ r : ℝ) : Prop :=
  let α := transformExp ρ₁
  let l := fun t ↦ q t / α
  let σ := ODE.periodicConeSigma ω p l
  (1 / σ) * (max 0 (-periodicFunMin ω b / periodicFunMin ω e)) ^ (1 / (1 - α)) ≤ r ∧
    r ≤ (ODE.periodicGreenMin ω p l * periodicFunMin ω c * ω *
      σ ^ (1 - α - α * ρ₂) / α) ^ (1 / (α + α * ρ₂))

/-- Definitional equality expanding `Papers.arxiv_2204_03908.H1Condition`. -/
theorem h1Condition_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ r : ℝ) :
    H1Condition ω p q b c e ρ₁ ρ₂ r =
      (let α := transformExp ρ₁; let l := fun t ↦ q t / α; let σ := ODE.periodicConeSigma ω p l
       (1 / σ) * (max 0 (-periodicFunMin ω b / periodicFunMin ω e)) ^
         (1 / (1 - α)) ≤ r ∧
         r ≤ (ODE.periodicGreenMin ω p l * periodicFunMin ω c * ω *
           σ ^ (1 - α - α * ρ₂) / α) ^ (1 / (α + α * ρ₂))) := rfl

@[simp, grind =]
theorem h1Condition_iff (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ r : ℝ) :
    H1Condition ω p q b c e ρ₁ ρ₂ r ↔
      (1 / ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) *
          (max 0 (-periodicFunMin ω b / periodicFunMin ω e)) ^
            (1 / (1 - transformExp ρ₁)) ≤ r ∧
        r ≤ (ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
            periodicFunMin ω c * ω *
            ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁) ^
              (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) / transformExp ρ₁) ^
          (1 / (transformExp ρ₁ + transformExp ρ₁ * ρ₂)) := Iff.rfl

/-- Equivalence showing `H1Condition` matches `(1 / σ) * (-b_* / e_*) ^ (1 / (1 - α)) ≤ r ≤ ...`
whenever `b_* ≤ 0` and `0 < e_*`. -/
theorem h1Condition_of_nonpos {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ r : ℝ}
    (hb : periodicFunMin ω b ≤ 0) (he : 0 < periodicFunMin ω e) :
    H1Condition ω p q b c e ρ₁ ρ₂ r ↔
      (1 / ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) *
          (-periodicFunMin ω b / periodicFunMin ω e) ^
            (1 / (1 - transformExp ρ₁)) ≤ r ∧
        r ≤ (ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
            periodicFunMin ω c * ω *
            ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁) ^
              (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) / transformExp ρ₁) ^
          (1 / (transformExp ρ₁ + transformExp ρ₁ * ρ₂)) := by
  simp only [h1Condition_iff, max_eq_right (div_nonneg (neg_nonneg.mpr hb) he.le)]

/-- Radius condition `(H₃)` for `0 < ρ₁ < ρ₂`, clamping `-b_* / e_*` at `0` so real fractional
powers remain valid when `b_* > 0`. -/
def H3Condition (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ r : ℝ) : Prop :=
  let α := transformExp ρ₁
  let l := fun t ↦ q t / α
  (1 / ODE.periodicConeSigma ω p l) *
    (max 0 (-periodicFunMin ω b / periodicFunMin ω e)) ^ (1 / (1 - α)) ≤ r ∧
    r ≤ (ODE.periodicGreenMin ω p l * periodicFunMin ω c * ω / α) ^ (1 / (α + α * ρ₂))

/-- Definitional equality expanding `Papers.arxiv_2204_03908.H3Condition`. -/
theorem h3Condition_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ r : ℝ) :
    H3Condition ω p q b c e ρ₁ ρ₂ r =
      (let α := transformExp ρ₁; let l := fun t ↦ q t / α
       (1 / ODE.periodicConeSigma ω p l) *
         (max 0 (-periodicFunMin ω b / periodicFunMin ω e)) ^ (1 / (1 - α)) ≤ r ∧
         r ≤ (ODE.periodicGreenMin ω p l * periodicFunMin ω c * ω / α) ^
           (1 / (α + α * ρ₂))) := rfl

@[simp, grind =]
theorem h3Condition_iff (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ r : ℝ) :
    H3Condition ω p q b c e ρ₁ ρ₂ r ↔
      (1 / ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) *
          (max 0 (-periodicFunMin ω b / periodicFunMin ω e)) ^
            (1 / (1 - transformExp ρ₁)) ≤ r ∧
        r ≤ (ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
            periodicFunMin ω c * ω / transformExp ρ₁) ^
          (1 / (transformExp ρ₁ + transformExp ρ₁ * ρ₂)) := Iff.rfl

/-- Equivalence showing `H3Condition` matches `(1 / σ) * (-b_* / e_*) ^ (1 / (1 - α)) ≤ r ≤ ...`
whenever `b_* ≤ 0` and `0 < e_*`. -/
theorem h3Condition_of_nonpos {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ r : ℝ}
    (hb : periodicFunMin ω b ≤ 0) (he : 0 < periodicFunMin ω e) :
    H3Condition ω p q b c e ρ₁ ρ₂ r ↔
      (1 / ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) *
          (-periodicFunMin ω b / periodicFunMin ω e) ^
            (1 / (1 - transformExp ρ₁)) ≤ r ∧
        r ≤ (ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
            periodicFunMin ω c * ω / transformExp ρ₁) ^
          (1 / (transformExp ρ₁ + transformExp ρ₁ * ρ₂)) := by
  simp only [h3Condition_iff, max_eq_right (div_nonneg (neg_nonneg.mpr hb) he.le)]

/-- Radius condition `(H₄)` for `ρ₁ = ρ₂` with `b_* + c_* < 0`:
`(1 / σ) * (-(b_* + c_*) / e_*) ^ (1 / (1 - α)) < r ≤ G_* * b̄⁺ * ω / α`. -/
def H4Condition (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ r : ℝ) : Prop :=
  let α := transformExp ρ₁
  let l := fun t ↦ q t / α
  let bbarPlus := (1 / ω) * ∫ t in (0 : ℝ)..ω, max 0 (b t)
  (1 / ODE.periodicConeSigma ω p l) *
    (-(periodicFunMin ω b + periodicFunMin ω c) / periodicFunMin ω e) ^
      (1 / (1 - α)) < r ∧ r ≤ ODE.periodicGreenMin ω p l * bbarPlus * ω / α

/-- Definitional equality expanding `Papers.arxiv_2204_03908.H4Condition`. -/
theorem h4Condition_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ r : ℝ) :
    H4Condition ω p q b c e ρ₁ r =
      (let α := transformExp ρ₁; let l := fun t ↦ q t / α
       let bbarPlus := (1 / ω) * ∫ t in (0 : ℝ)..ω, max 0 (b t)
       (1 / ODE.periodicConeSigma ω p l) *
         (-(periodicFunMin ω b + periodicFunMin ω c) /
           periodicFunMin ω e) ^ (1 / (1 - α)) < r ∧
         r ≤ ODE.periodicGreenMin ω p l * bbarPlus * ω / α) := rfl

@[simp, grind =]
theorem h4Condition_iff (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ r : ℝ) :
    H4Condition ω p q b c e ρ₁ r ↔
      (1 / ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) *
          (-(periodicFunMin ω b + periodicFunMin ω c) /
            periodicFunMin ω e) ^ (1 / (1 - transformExp ρ₁)) < r ∧
        r ≤ ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
            ((1 / ω) * ∫ t in (0 : ℝ)..ω, max 0 (b t)) * ω / transformExp ρ₁ := Iff.rfl

/-- Explicit outer-sphere bound for `0 < ρ₂ < ρ₁`:
`(G* + δ * G_*) * ((c* / α) * R^(1-α-αρ₂) + (e* / α) * R^(1-α) + ((1-α) * δ² / σ) * R + b* / α)`
`* ω ≤ R`. -/
def OuterBound31 (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ R : ℝ) : Prop :=
  let α := transformExp ρ₁
  let l := fun t ↦ q t / α
  let δ := ODE.periodicConeDelta ω p l
  (ODE.periodicGreenMax ω p l + δ * ODE.periodicGreenMin ω p l) *
    ((periodicFunMax ω c / α) * R ^ (1 - α - α * ρ₂) +
      (periodicFunMax ω e / α) * R ^ (1 - α) +
      ((1 - α) * δ ^ 2 / ODE.periodicConeSigma ω p l) * R +
      periodicFunMax ω b / α) * ω ≤ R

/-- Definitional equality expanding `Papers.arxiv_2204_03908.OuterBound31`. -/
theorem outerBound31_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ R : ℝ) :
    OuterBound31 ω p q b c e ρ₁ ρ₂ R =
      (let α := transformExp ρ₁; let l := fun t ↦ q t / α; let δ := ODE.periodicConeDelta ω p l
       (ODE.periodicGreenMax ω p l + δ * ODE.periodicGreenMin ω p l) *
         ((periodicFunMax ω c / α) * R ^ (1 - α - α * ρ₂) +
           (periodicFunMax ω e / α) * R ^ (1 - α) +
           ((1 - α) * δ ^ 2 / ODE.periodicConeSigma ω p l) * R +
           periodicFunMax ω b / α) * ω ≤ R) := rfl

@[simp, grind =]
theorem outerBound31_iff (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ R : ℝ) :
    OuterBound31 ω p q b c e ρ₁ ρ₂ R ↔
      (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
          ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
            ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) *
        ((periodicFunMax ω c / transformExp ρ₁) *
            R ^ (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) +
          (periodicFunMax ω e / transformExp ρ₁) * R ^ (1 - transformExp ρ₁) +
          ((1 - transformExp ρ₁) *
            (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 /
            ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) * R +
          periodicFunMax ω b / transformExp ρ₁) * ω ≤ R := Iff.rfl

/-- Explicit outer-sphere bound for `0 < ρ₁ < ρ₂`:
`(G* + δ * G_*) * ((c* * σ^(1-α-αρ₂) / α) * R^(1-α-αρ₂) + (e* / α) * R^(1-α) +`
`((1-α) * δ² / σ) * R + b* / α) * ω ≤ R`. -/
def OuterBound32 (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ R : ℝ) : Prop :=
  let α := transformExp ρ₁
  let l := fun t ↦ q t / α
  let σ := ODE.periodicConeSigma ω p l
  let δ := ODE.periodicConeDelta ω p l
  (ODE.periodicGreenMax ω p l + δ * ODE.periodicGreenMin ω p l) *
    ((periodicFunMax ω c * σ ^ (1 - α - α * ρ₂) / α) * R ^ (1 - α - α * ρ₂) +
      (periodicFunMax ω e / α) * R ^ (1 - α) + ((1 - α) * δ ^ 2 / σ) * R +
      periodicFunMax ω b / α) * ω ≤ R

/-- Definitional equality expanding `Papers.arxiv_2204_03908.OuterBound32`. -/
theorem outerBound32_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ R : ℝ) :
    OuterBound32 ω p q b c e ρ₁ ρ₂ R =
      (let α := transformExp ρ₁; let l := fun t ↦ q t / α
       let σ := ODE.periodicConeSigma ω p l; let δ := ODE.periodicConeDelta ω p l
       (ODE.periodicGreenMax ω p l + δ * ODE.periodicGreenMin ω p l) *
         ((periodicFunMax ω c * σ ^ (1 - α - α * ρ₂) / α) * R ^ (1 - α - α * ρ₂) +
           (periodicFunMax ω e / α) * R ^ (1 - α) + ((1 - α) * δ ^ 2 / σ) * R +
           periodicFunMax ω b / α) * ω ≤ R) := rfl

@[simp, grind =]
theorem outerBound32_iff (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ R : ℝ) :
    OuterBound32 ω p q b c e ρ₁ ρ₂ R ↔
      (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
          ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
            ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) *
        ((periodicFunMax ω c *
            ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁) ^
              (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) / transformExp ρ₁) *
            R ^ (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) +
          (periodicFunMax ω e / transformExp ρ₁) * R ^ (1 - transformExp ρ₁) +
          ((1 - transformExp ρ₁) *
            (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 /
            ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) * R +
          periodicFunMax ω b / transformExp ρ₁) * ω ≤ R := Iff.rfl

/-- Explicit outer-sphere bound for `0 < ρ₁ = ρ₂`:
`(G* + δ * G_*) * ((e* / α) * R^(1-α) + ((1-α) * δ² / σ) * R + (b* + c*) / α) * ω ≤ R`. -/
def OuterBound33 (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ R : ℝ) : Prop :=
  let α := transformExp ρ₁
  let l := fun t ↦ q t / α
  let δ := ODE.periodicConeDelta ω p l
  (ODE.periodicGreenMax ω p l + δ * ODE.periodicGreenMin ω p l) *
    ((periodicFunMax ω e / α) * R ^ (1 - α) +
      ((1 - α) * δ ^ 2 / ODE.periodicConeSigma ω p l) * R +
      (periodicFunMax ω b + periodicFunMax ω c) / α) * ω ≤ R

/-- Definitional equality expanding `Papers.arxiv_2204_03908.OuterBound33`. -/
theorem outerBound33_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ R : ℝ) :
    OuterBound33 ω p q b c e ρ₁ R =
      (let α := transformExp ρ₁; let l := fun t ↦ q t / α; let δ := ODE.periodicConeDelta ω p l
       (ODE.periodicGreenMax ω p l + δ * ODE.periodicGreenMin ω p l) *
         ((periodicFunMax ω e / α) * R ^ (1 - α) +
           ((1 - α) * δ ^ 2 / ODE.periodicConeSigma ω p l) * R +
           (periodicFunMax ω b + periodicFunMax ω c) / α) * ω ≤ R) := rfl

@[simp, grind =]
theorem outerBound33_iff (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ R : ℝ) :
    OuterBound33 ω p q b c e ρ₁ R ↔
      (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
          ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
            ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) *
        ((periodicFunMax ω e / transformExp ρ₁) * R ^ (1 - transformExp ρ₁) +
          ((1 - transformExp ρ₁) *
            (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 /
            ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) * R +
          (periodicFunMax ω b + periodicFunMax ω c) / transformExp ρ₁) * ω ≤ R :=
  Iff.rfl

/-- Explicit inner-sphere bound `r ≤ (G_* * e_* * σ^(1-α) * ω / α) ^ (1 / α)` for `ρ₁ = ρ₂`
Case I (`0 ≤ b_* + c_*`). -/
def InnerBound33CaseI (ω : ℝ) (p q e : ℝ → ℝ) (ρ₁ r : ℝ) : Prop :=
  let α := transformExp ρ₁
  let l := fun t ↦ q t / α
  r ≤ (ODE.periodicGreenMin ω p l * periodicFunMin ω e *
    ODE.periodicConeSigma ω p l ^ (1 - α) * ω / α) ^ (1 / α)

/-- Definitional equality expanding `Papers.arxiv_2204_03908.InnerBound33CaseI`. -/
theorem innerBound33CaseI_def (ω : ℝ) (p q e : ℝ → ℝ) (ρ₁ r : ℝ) :
    InnerBound33CaseI ω p q e ρ₁ r =
      (let α := transformExp ρ₁; let l := fun t ↦ q t / α
       r ≤ (ODE.periodicGreenMin ω p l * periodicFunMin ω e *
         ODE.periodicConeSigma ω p l ^ (1 - α) * ω / α) ^ (1 / α)) := rfl

@[simp, grind =]
theorem innerBound33CaseI_iff (ω : ℝ) (p q e : ℝ → ℝ) (ρ₁ r : ℝ) :
    InnerBound33CaseI ω p q e ρ₁ r ↔
      r ≤ (ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
          periodicFunMin ω e *
          ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁) ^ (1 - transformExp ρ₁) *
          ω / transformExp ρ₁) ^ (1 / transformExp ρ₁) := Iff.rfl

/-! ### 2. Shared Cone-Annulus Forcing Bounds -/

section HelperBounds

variable {ω σ δ r R ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ} {y : PeriodicC1 ω ℝ}

private lemma e_min_mul_sigma_r_add_b_min_nonneg (hρ₁ : 0 < ρ₁) (hσ : 0 < σ) (hr : 0 < r)
    (he_pos : 0 < periodicFunMin ω e)
    (hlow : (1 / σ) * (max 0 (-periodicFunMin ω b / periodicFunMin ω e)) ^
        (1 / (1 - transformExp ρ₁)) ≤ r) :
    0 ≤ (periodicFunMin ω e / transformExp ρ₁) * (σ * r) ^ (1 - transformExp ρ₁) +
      periodicFunMin ω b / transformExp ρ₁ := by
  set α := transformExp ρ₁
  set bmin := periodicFunMin ω b
  set emin := periodicFunMin ω e
  have hα := transformExp_pos hρ₁
  have h1α := one_sub_transformExp_pos hρ₁
  have hcore : 0 ≤ emin * (σ * r) ^ (1 - α) + bmin := by
    rcases le_or_gt bmin 0 with hb_le | hb_pos
    · have hnn : 0 ≤ -bmin / emin := div_nonneg (neg_nonneg.mpr hb_le) he_pos.le
      rw [max_eq_right hnn] at hlow
      have hsr : (-bmin / emin) ^ (1 / (1 - α)) ≤ σ * r := by
        have hmul := mul_le_mul_of_nonneg_left hlow hσ.le
        have hcancel : σ * ((1 / σ) * (-bmin / emin) ^ (1 / (1 - α))) =
            (-bmin / emin) ^ (1 / (1 - α)) := by field_simp [hσ.ne']
        linarith
      have hpow : -bmin / emin ≤ (σ * r) ^ (1 - α) := by
        have hle := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hsr h1α.le
        rwa [← Real.rpow_mul hnn, one_div_mul_cancel h1α.ne', Real.rpow_one] at hle
      linarith [(div_le_iff₀ he_pos).mp hpow]
    · nlinarith [he_pos, Real.rpow_pos_of_pos (mul_pos hσ hr) (1 - α), hb_pos]
  rw [show (emin / α) * (σ * r) ^ (1 - α) + bmin / α =
    (emin * (σ * r) ^ (1 - α) + bmin) / α by ring]
  exact div_nonneg hcore hα.le

private lemma e_min_mul_sigma_r_add_bc_pos (hρ₁ : 0 < ρ₁) (hσ : 0 < σ)
    (he_pos : 0 < periodicFunMin ω e)
    (hbc : periodicFunMin ω b + periodicFunMin ω c < 0)
    (hlow : (1 / σ) * (-(periodicFunMin ω b + periodicFunMin ω c) /
        periodicFunMin ω e) ^ (1 / (1 - transformExp ρ₁)) < r) :
    0 < r ∧
      0 < (periodicFunMin ω e / transformExp ρ₁) * (σ * r) ^ (1 - transformExp ρ₁) +
        (periodicFunMin ω b + periodicFunMin ω c) / transformExp ρ₁ := by
  set α := transformExp ρ₁
  set bc := periodicFunMin ω b + periodicFunMin ω c
  set emin := periodicFunMin ω e
  have hα := transformExp_pos hρ₁
  have h1α := one_sub_transformExp_pos hρ₁
  have hpos_base : 0 < -bc / emin := div_pos (neg_pos.mpr hbc) he_pos
  have hr_pos : 0 < r := (by positivity : 0 ≤ (1 / σ) * (-bc / emin) ^ (1 / (1 - α))).trans_lt hlow
  have hsr : (-bc / emin) ^ (1 / (1 - α)) < σ * r := by
    have hmul := mul_lt_mul_of_pos_left hlow hσ
    have hcancel : σ * ((1 / σ) * (-bc / emin) ^ (1 / (1 - α))) =
        (-bc / emin) ^ (1 / (1 - α)) := by field_simp [hσ.ne']
    linarith
  have hpow : -bc / emin < (σ * r) ^ (1 - α) := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hpos_base.le _) hsr h1α
    rwa [← Real.rpow_mul hpos_base.le, one_div_mul_cancel h1α.ne', Real.rpow_one] at hlt
  have hcore : 0 < emin * (σ * r) ^ (1 - α) + bc := by linarith [(div_lt_iff₀ he_pos).mp hpow]
  rw [show (emin / α) * (σ * r) ^ (1 - α) + bc / α = (emin * (σ * r) ^ (1 - α) + bc) / α by ring]
  exact ⟨hr_pos, div_pos hcore hα⟩

private lemma apply_bounds_of_mem_posPeriodicCone_norm_eq (hω : 0 < ω) (hσ : 0 < σ) (hδ : 0 < δ)
    (hR : 0 < R) (hyK : y ∈ posPeriodicCone ω σ δ) (hyR : ‖y‖ = R) (t : ℝ) :
    σ * R ≤ y t ∧ 0 < y t ∧ y t ≤ R ∧ (y.derivFun t) ^ 2 / y t ≤ (δ ^ 2 / σ) * R := by
  have hy_low : σ * R ≤ y t :=
    hyR ▸ sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hyK t
  have hy_up : y t ≤ R :=
    (le_abs_self (y t)).trans ((Real.norm_eq_abs _ ▸ y.norm_apply_le t).trans hyR.le)
  have hd_up : |y.derivFun t| ≤ δ * R := (hyK.2 t).trans (mul_le_mul_of_nonneg_left hy_up hδ.le)
  have hnum : (y.derivFun t) ^ 2 ≤ (δ * R) ^ 2 := by
    rw [← sq_abs (y.derivFun t)]
    exact sq_le_sq' (by linarith [abs_nonneg (y.derivFun t), mul_nonneg hδ.le hR.le]) hd_up
  have hsq : (y.derivFun t) ^ 2 / y t ≤ (δ ^ 2 / σ) * R := by
    calc (y.derivFun t) ^ 2 / y t
        ≤ (δ * R) ^ 2 / (σ * R) := div_le_div₀ (by positivity) hnum (mul_pos hσ hR) hy_low
      _ = (δ ^ 2 / σ) * R := by field_simp [hR.ne', hσ.ne']
  exact ⟨hy_low, (mul_pos hσ hR).trans_le hy_low, hy_up, hsq⟩

private lemma le_mul_rpow_one_sub_of_le_rpow_one_div {M β : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hβ : 0 < β) (hup : r ≤ M ^ (1 / β)) : r ≤ M * r ^ (1 - β) := by
  have hpow : r ^ β ≤ M := by
    have hle := Real.rpow_le_rpow hr.le hup hβ.le
    rwa [← Real.rpow_mul hM, one_div_mul_cancel hβ.ne', Real.rpow_one] at hle
  calc r = r ^ (β + (1 - β)) := by rw [add_sub_cancel, Real.rpow_one]
    _ = r ^ β * r ^ (1 - β) := Real.rpow_add hr _ _
    _ ≤ M * r ^ (1 - β) := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.le _)

private lemma rhsFun_rest_ge_of_sigma_mul_le (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hσ : 0 < σ) (hr : 0 < r)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (he_min_pos : 0 < periodicFunMin ω e) {t : ℝ} (hy_low : σ * r ≤ y t) :
    (periodicFunMin ω e / transformExp ρ₁) * (σ * r) ^ (1 - transformExp ρ₁) +
        periodicFunMin ω b / transformExp ρ₁ ≤
      (e t / transformExp ρ₁) * (y t) ^ (1 - transformExp ρ₁) +
        (1 - transformExp ρ₁) * ((y.derivFun t) ^ 2 / y t) + b t / transformExp ρ₁ := by
  set α := transformExp ρ₁
  have hα := transformExp_pos hρ₁
  have h1α := one_sub_transformExp_pos hρ₁
  have hsr_pos := mul_pos hσ hr
  have he_ge := periodicFunMin_le hω he_cont he_per t
  have h_e := mul_le_mul (div_le_div_of_nonneg_right he_ge hα.le)
    (Real.rpow_le_rpow hsr_pos.le hy_low h1α.le)
    (Real.rpow_nonneg hsr_pos.le _) (div_nonneg (he_min_pos.le.trans he_ge) hα.le)
  have h_d : 0 ≤ (1 - α) * ((y.derivFun t) ^ 2 / y t) :=
    mul_nonneg h1α.le (div_nonneg (sq_nonneg _) (hsr_pos.trans_le hy_low).le)
  have h_b := div_le_div_of_nonneg_right (periodicFunMin_le hω hb_cont hb_per t) hα.le
  linarith

private lemma greenMin_mul_integral_ge_of_const_le {C₀ : ℝ} (hω : 0 < ω) (hr : 0 < r)
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hb_cont : Continuous b) (hc_cont : Continuous c) (he_cont : Continuous e)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hyK : y ∈ posPeriodicCone ω
      (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
      (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)))
    (hyr : ‖y‖ = r) (hconst : ∀ s ∈ Icc 0 ω, C₀ ≤ rhsFun b c e ρ₁ ρ₂ y s)
    (hr_le : r ≤ ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) * C₀ * ω) :
    r ≤ ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
      ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s := by
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hy_pos := pos_of_mem_posPeriodicCone_of_ne_zero hω hσ hyK
    (norm_pos_iff.mp (hyr ▸ hr))
  have hint : C₀ * ω ≤ ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s := by
    calc C₀ * ω = ∫ _ in (0 : ℝ)..ω, C₀ := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s :=
          intervalIntegral.integral_mono_on hω.le (continuous_const.intervalIntegrable 0 ω)
            ((continuous_rhsFun hb_cont hc_cont he_cont hy_pos).intervalIntegrable 0 ω) hconst
  exact (by linarith : r ≤ ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
    (C₀ * ω)).trans (mul_le_mul_of_nonneg_left hint hm.le)

private lemma rhsFun_nonneg_of_coneAnnulus (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hr : 0 < r)
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hlow : (1 / ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) *
        (max 0 (-periodicFunMin ω b / periodicFunMin ω e)) ^
          (1 / (1 - transformExp ρ₁)) ≤ r) :
    ∀ u ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ u t := by
  intro u hu t _
  set α := transformExp ρ₁
  set σ₀ := ODE.periodicConeSigma ω p (fun s ↦ q s / α)
  have hα := transformExp_pos hρ₁
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have he_min_pos := (periodicFunMin_pos_iff hω he_cont he_per).mpr he_pos
  have hrest_nn := e_min_mul_sigma_r_add_b_min_nonneg hρ₁ hσ hr he_min_pos hlow
  have hu_low : σ₀ * r ≤ u t := (mul_le_mul_of_nonneg_left hu.2.1 hσ.le).trans
    (sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hu.1 t)
  have hrest := rhsFun_rest_ge_of_sigma_mul_le hω hρ₁ hσ hr hb_cont hb_per he_cont he_per
    he_min_pos hu_low
  have hc_nn : 0 ≤ (c t / α) * (u t) ^ (1 - α - α * ρ₂) :=
    mul_nonneg (div_nonneg (hc_pos t).le hα.le)
      (Real.rpow_nonneg ((mul_pos hσ hr).trans_le hu_low).le _)
  rw [rhsFun_apply]; linarith

private lemma exists_outerBound_of_h2Condition {C₁ C₃ θ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hr : 0 < r) (hθ₁ : θ₁ < 1) (hH2 : H2Condition ω p q ρ₁) :
    ∃ R > r,
      let α := transformExp ρ₁; let l := fun t ↦ q t / α
      (ODE.periodicGreenMax ω p l + ODE.periodicConeDelta ω p l * ODE.periodicGreenMin ω p l) *
        (C₁ * R ^ θ₁ + (periodicFunMax ω e / α) * R ^ (1 - α) +
          ((1 - α) * (ODE.periodicConeDelta ω p l) ^ 2 / ODE.periodicConeSigma ω p l) * R +
          C₃) * ω ≤ R := by
  set α := transformExp ρ₁
  set l : ℝ → ℝ := fun t ↦ q t / α
  set G := ODE.periodicGreenMax ω p l + ODE.periodicConeDelta ω p l * ODE.periodicGreenMin ω p l
  obtain ⟨R₀, hrR, hR_ineq⟩ := exists_outerRadius_of_sublinear hr
    ((h2Condition_iff ω p q ρ₁).mp hH2)
    (A₁ := G * C₁ * ω) (A₂ := G * (periodicFunMax ω e / α) * ω) (A₃ := G * C₃ * ω)
    (θ₁ := θ₁) (θ₂ := 1 - α) hθ₁ (by linarith [transformExp_pos hρ₁])
  refine ⟨R₀, hrR, ?_⟩
  dsimp only
  calc G * (C₁ * R₀ ^ θ₁ + (periodicFunMax ω e / α) * R₀ ^ (1 - α) +
          ((1 - α) * (ODE.periodicConeDelta ω p l) ^ 2 / ODE.periodicConeSigma ω p l) * R₀ + C₃) * ω
      = G * C₁ * ω * R₀ ^ θ₁ + G * (periodicFunMax ω e / α) * ω * R₀ ^ (1 - α) +
          (1 - α) * G * (ODE.periodicConeDelta ω p l) ^ 2 * ω / ODE.periodicConeSigma ω p l * R₀ +
          G * C₃ * ω := by ring
    _ ≤ R₀ := hR_ineq

private lemma outer_norm_le_of_rhsFun_head_bound {A₀ B₃ : ℝ} (hω : 0 < ω) (hρ₁ : 0 < ρ₁)
    (hR_pos : 0 < R) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hrhs_nn : ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t)
    (hhead : ∀ t ∈ Icc 0 ω, (c t / transformExp ρ₁) *
        (y t) ^ (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) + b t / transformExp ρ₁ ≤ A₀ + B₃)
    (hB : (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
        ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
          ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) *
      (A₀ + (periodicFunMax ω e / transformExp ρ₁) * R ^ (1 - transformExp ρ₁) +
        ((1 - transformExp ρ₁) *
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 /
          ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁)) * R + B₃) * ω ≤ R)
    (hyK : y ∈ posPeriodicCone ω
      (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
      (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)))
    (hyR : ‖y‖ = R) : ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖ := by
  set α := transformExp ρ₁
  set σ₀ := ODE.periodicConeSigma ω p (fun t ↦ q t / α)
  set δ₀ := ODE.periodicConeDelta ω p (fun t ↦ q t / α)
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hδ := ODE.periodicConeDelta_pos hω.le hp_cont (hq_cont.div_const _) hpos
  let B := A₀ + (periodicFunMax ω e / α) * R ^ (1 - α) + ((1 - α) * δ₀ ^ 2 / σ₀) * R + B₃
  have hy_le : ∀ t ∈ Icc 0 ω, rhsFun b c e ρ₁ ρ₂ y t ≤ B := fun t ht ↦ by
    obtain ⟨_, hy_pos, hy_up, hsq⟩ :=
      apply_bounds_of_mem_posPeriodicCone_norm_eq hω hσ hδ hR_pos hyK hyR t
    have he_le := le_periodicFunMax hω he_cont he_per t
    have hα := transformExp_pos hρ₁
    have h1α := one_sub_transformExp_pos hρ₁
    have h1 := mul_le_mul (div_le_div_of_nonneg_right he_le hα.le)
      (Real.rpow_le_rpow hy_pos.le hy_up h1α.le)
      (Real.rpow_nonneg hy_pos.le _) (div_nonneg ((he_pos t).le.trans he_le) hα.le)
    have h2 : (1 - α) * ((y.derivFun t) ^ 2 / y t) ≤ ((1 - α) * δ₀ ^ 2 / σ₀) * R := by
      calc (1 - α) * ((y.derivFun t) ^ 2 / y t) ≤ (1 - α) * ((δ₀ ^ 2 / σ₀) * R) :=
            mul_le_mul_of_nonneg_left hsq h1α.le
        _ = ((1 - α) * δ₀ ^ 2 / σ₀) * R := by ring
    have hh := hhead t ht
    rw [rhsFun_apply]; dsimp only [B]; linarith
  exact norm_integralOp_le_of_bound hω hp_cont hp_per hq_cont hq_per hb_cont hb_per
    hc_cont hc_per he_cont he_per hpos hyK hrhs_nn hy_le (hyR ▸ hB)

private lemma outer_norm_le_of_outerBound33 (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂) (hr : 0 < r)
    (hrR : r < R) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hrhs_nn : ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t) (hR : OuterBound33 ω p q b c e ρ₁ R)
    (hyK : y ∈ posPeriodicCone ω
      (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
      (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)))
    (hyR : ‖y‖ = R) : ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖ := by
  set α := transformExp ρ₁
  have hα := transformExp_pos hρ₁
  have hexp0 := one_sub_transformExp_sub_mul_eq_zero hρ₁ hρ
  refine outer_norm_le_of_rhsFun_head_bound (A₀ := 0)
    (B₃ := (periodicFunMax ω b + periodicFunMax ω c) / α)
    hω hρ₁ (hr.trans hrR) hp_cont hp_per hq_cont hq_per hb_cont hb_per hc_cont hc_per
    he_cont he_per he_pos hpos hrhs_nn (fun t _ ↦ ?_) ?_ hyK hyR
  · rw [hexp0, Real.rpow_zero, mul_one, zero_add]
    calc c t / α + b t / α = (b t + c t) / α := by ring
      _ ≤ (periodicFunMax ω b + periodicFunMax ω c) / α :=
          div_le_div_of_nonneg_right (add_le_add (le_periodicFunMax hω hb_cont hb_per t)
            (le_periodicFunMax hω hc_cont hc_per t)) hα.le
  · simpa only [zero_add] using (outerBound33_iff ω p q b c e ρ₁ R).mp hR

end HelperBounds

/-! ### 3. Main Existence Theorems: Sublinear Singularity (`0 < ρ₂ < ρ₁`) -/

section MainResults

variable {ω r R ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}

/-- Fixed-annulus existence of positive `ω`-periodic solutions in the regime `0 < ρ₂ < ρ₁`
from `H1Condition` at `r` and `OuterBound31` at `R > r`. -/
theorem theorem_3_1_of_outerBound (hω : 0 < ω) (hρ₂ : 0 < ρ₂) (hρ : ρ₂ < ρ₁) (hr : 0 < r)
    (hrR : r < R) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hH1 : H1Condition ω p q b c e ρ₁ ρ₂ r) (hR : OuterBound31 ω p q b c e ρ₁ ρ₂ R) :
    ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  have hρ₁ := hρ₂.trans hρ
  set α := transformExp ρ₁
  set Gmin := ODE.periodicGreenMin ω p (fun t ↦ q t / α)
  set σ := ODE.periodicConeSigma ω p (fun t ↦ q t / α)
  set δ := ODE.periodicConeDelta ω p (fun t ↦ q t / α)
  set K := posPeriodicCone ω σ δ
  have hα := transformExp_pos hρ₁
  have hθ₁ := (one_sub_transformExp_sub_mul_pos_and_lt_one hρ hρ₂).1
  have hβ := transformExp_add_mul_pos hρ₁ hρ₂
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hδ := ODE.periodicConeDelta_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hc_min_pos := (periodicFunMin_pos_iff hω hc_cont hc_per).mpr hc_pos
  have he_min_pos := (periodicFunMin_pos_iff hω he_cont he_per).mpr he_pos
  have hH1' := (h1Condition_iff ω p q b c e ρ₁ ρ₂ r).mp hH1
  have hrhs_nn := rhsFun_nonneg_of_coneAnnulus (R := R) (ρ₂ := ρ₂) hω hρ₁ hr hp_cont hq_cont
    hb_cont hb_per hc_pos he_cont he_per he_pos hpos hH1'.1
  have h_outer : ∀ y ∈ K, ‖y‖ = R → ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖ :=
    fun y hyK hyR ↦ outer_norm_le_of_rhsFun_head_bound
      (A₀ := (periodicFunMax ω c / α) * R ^ (1 - α - α * ρ₂))
      (B₃ := periodicFunMax ω b / α)
      hω hρ₁ (hr.trans hrR) hp_cont hp_per hq_cont hq_per hb_cont hb_per hc_cont hc_per
      he_cont he_per he_pos hpos (fun t ht ↦ hrhs_nn y ⟨hyK, hyR.ge.trans' hrR.le, hyR.le⟩ t ht)
      (fun t _ ↦ by
        obtain ⟨_, hy_pos, hy_up, _⟩ :=
          apply_bounds_of_mem_posPeriodicCone_norm_eq hω hσ hδ (hr.trans hrR) hyK hyR t
        have hc_le := le_periodicFunMax hω hc_cont hc_per t
        exact add_le_add (mul_le_mul (div_le_div_of_nonneg_right hc_le hα.le)
          (Real.rpow_le_rpow hy_pos.le hy_up hθ₁.le) (Real.rpow_nonneg hy_pos.le _)
          (div_nonneg ((hc_pos t).le.trans hc_le) hα.le))
          (div_le_div_of_nonneg_right (le_periodicFunMax hω hb_cont hb_per t) hα.le))
      ((outerBound31_iff ω p q b c e ρ₁ ρ₂ R).mp hR) hyK hyR
  have h_inner : ∀ y ∈ K, ‖y‖ = r →
      r ≤ Gmin * ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s := fun y hyK hyr ↦ by
    set C₀ := (periodicFunMin ω c / α) * (σ * r) ^ (1 - α - α * ρ₂)
    have hrest_nn := e_min_mul_sigma_r_add_b_min_nonneg hρ₁ hσ hr he_min_pos hH1'.1
    have hconst : ∀ s ∈ Icc 0 ω, C₀ ≤ rhsFun b c e ρ₁ ρ₂ y s := fun s _ ↦ by
      have hy_low : σ * r ≤ y s :=
        hyr ▸ sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hyK s
      have hc_ge := periodicFunMin_le hω hc_cont hc_per s
      have hc_term : C₀ ≤ (c s / α) * (y s) ^ (1 - α - α * ρ₂) :=
        mul_le_mul (div_le_div_of_nonneg_right hc_ge hα.le)
          (Real.rpow_le_rpow (mul_pos hσ hr).le hy_low hθ₁.le)
          (Real.rpow_nonneg (mul_pos hσ hr).le _) (div_nonneg (hc_min_pos.le.trans hc_ge) hα.le)
      have hrest := rhsFun_rest_ge_of_sigma_mul_le hω hρ₁ hσ hr hb_cont hb_per he_cont he_per
        he_min_pos hy_low
      rw [rhsFun_apply]; linarith
    have hr_mul := le_mul_rpow_one_sub_of_le_rpow_one_div hr (by positivity) hβ hH1'.2
    have hr_le : r ≤ Gmin * C₀ * ω := by
      calc r ≤ (Gmin * periodicFunMin ω c * ω * σ ^ (1 - α - α * ρ₂) / α) *
              r ^ (1 - (α + α * ρ₂)) := hr_mul
        _ = Gmin * ((periodicFunMin ω c / α) *
              (σ ^ (1 - α - α * ρ₂) * r ^ (1 - α - α * ρ₂))) * ω := by
            rw [show 1 - (α + α * ρ₂) = 1 - α - α * ρ₂ by ring]; ring
        _ = Gmin * C₀ * ω := by rw [← Real.mul_rpow hσ.le hr.le]
    exact greenMin_mul_integral_ge_of_const_le hω hr hp_cont hq_cont hb_cont hc_cont he_cont
      hpos hyK hyr hconst hr_le
  exact exists_sol_of_coneAnnulus_bounds hω hρ₁ hr hrR hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per he_cont he_per hpos hrhs_nn h_outer h_inner

/-- Existence of a positive `ω`-periodic solution in the regime `0 < ρ₂ < ρ₁` under
`IsPositivePeriodicGreen`, `H2Condition`, and `H1Condition`. -/
theorem theorem_3_1 (hω : 0 < ω) (hρ₂ : 0 < ρ₂) (hρ : ρ₂ < ρ₁)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hH2 : H2Condition ω p q ρ₁) (hr : 0 < r) (hH1 : H1Condition ω p q b c e ρ₁ ρ₂ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  obtain ⟨R, hrR, hR⟩ := exists_outerBound_of_h2Condition
    (C₁ := periodicFunMax ω c / transformExp ρ₁)
    (C₃ := periodicFunMax ω b / transformExp ρ₁)
    (hρ₂.trans hρ) hr (one_sub_transformExp_sub_mul_pos_and_lt_one hρ hρ₂).2 hH2
  exact ⟨R, hrR, theorem_3_1_of_outerBound hω hρ₂ hρ hr hrR hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per hc_pos he_cont he_per he_pos hpos hH1
    ((outerBound31_iff ω p q b c e ρ₁ ρ₂ R).mpr hR)⟩

/-! ### 4. Main Existence Theorems: Superlinear Singularity (`0 < ρ₁ < ρ₂`) -/

/-- Fixed-annulus existence of positive `ω`-periodic solutions in the regime `0 < ρ₁ < ρ₂`
from `H3Condition` at `r` and `OuterBound32` at `R > r`. -/
theorem theorem_3_2_of_outerBound (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hr : 0 < r)
    (hrR : r < R) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hH3 : H3Condition ω p q b c e ρ₁ ρ₂ r) (hR : OuterBound32 ω p q b c e ρ₁ ρ₂ R) :
    ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  have hρ₂ := hρ₁.trans hρ
  set α := transformExp ρ₁
  set l : ℝ → ℝ := fun t ↦ q t / α
  set Gmin := ODE.periodicGreenMin ω p l
  set σ := ODE.periodicConeSigma ω p l
  set δ := ODE.periodicConeDelta ω p l
  set K := posPeriodicCone ω σ δ
  have hα := transformExp_pos hρ₁
  have hθ₁ := one_sub_transformExp_sub_mul_neg hρ₁ hρ
  have hβ := transformExp_add_mul_pos hρ₁ hρ₂
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hδ := ODE.periodicConeDelta_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hc_min_pos := (periodicFunMin_pos_iff hω hc_cont hc_per).mpr hc_pos
  have he_min_pos := (periodicFunMin_pos_iff hω he_cont he_per).mpr he_pos
  have hH3' := (h3Condition_iff ω p q b c e ρ₁ ρ₂ r).mp hH3
  have hrhs_nn := rhsFun_nonneg_of_coneAnnulus (R := R) (ρ₂ := ρ₂) hω hρ₁ hr hp_cont hq_cont
    hb_cont hb_per hc_pos he_cont he_per he_pos hpos hH3'.1
  have h_outer : ∀ y ∈ K, ‖y‖ = R → ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖ :=
    fun y hyK hyR ↦ outer_norm_le_of_rhsFun_head_bound
      (A₀ := (periodicFunMax ω c * σ ^ (1 - α - α * ρ₂) / α) * R ^ (1 - α - α * ρ₂))
      (B₃ := periodicFunMax ω b / α)
      hω hρ₁ (hr.trans hrR) hp_cont hp_per hq_cont hq_per hb_cont hb_per hc_cont hc_per
      he_cont he_per he_pos hpos (fun t ht ↦ hrhs_nn y ⟨hyK, hyR.ge.trans' hrR.le, hyR.le⟩ t ht)
      (fun t _ ↦ by
        have hR_pos := hr.trans hrR
        obtain ⟨hy_low, hy_pos, _, _⟩ :=
          apply_bounds_of_mem_posPeriodicCone_norm_eq hω hσ hδ hR_pos hyK hyR t
        have hc_le := le_periodicFunMax hω hc_cont hc_per t
        have hpow : (y t) ^ (1 - α - α * ρ₂) ≤ σ ^ (1 - α - α * ρ₂) * R ^ (1 - α - α * ρ₂) := by
          have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hσ hR_pos) hy_low hθ₁.le
          rwa [Real.mul_rpow hσ.le hR_pos.le] at hle
        have hc_term : (c t / α) * (y t) ^ (1 - α - α * ρ₂) ≤
            (periodicFunMax ω c * σ ^ (1 - α - α * ρ₂) / α) * R ^ (1 - α - α * ρ₂) := by
          calc (c t / α) * (y t) ^ (1 - α - α * ρ₂)
              ≤ (periodicFunMax ω c / α) *
                  (σ ^ (1 - α - α * ρ₂) * R ^ (1 - α - α * ρ₂)) :=
                mul_le_mul (div_le_div_of_nonneg_right hc_le hα.le) hpow
                  (Real.rpow_nonneg hy_pos.le _) (div_nonneg ((hc_pos t).le.trans hc_le) hα.le)
            _ = (periodicFunMax ω c * σ ^ (1 - α - α * ρ₂) / α) *
                  R ^ (1 - α - α * ρ₂) := by ring
        exact add_le_add hc_term
          (div_le_div_of_nonneg_right (le_periodicFunMax hω hb_cont hb_per t) hα.le))
      ((outerBound32_iff ω p q b c e ρ₁ ρ₂ R).mp hR) hyK hyR
  have h_inner : ∀ y ∈ K, ‖y‖ = r →
      r ≤ Gmin * ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s := fun y hyK hyr ↦ by
    set C₀ := (periodicFunMin ω c / α) * r ^ (1 - α - α * ρ₂)
    have hrest_nn := e_min_mul_sigma_r_add_b_min_nonneg hρ₁ hσ hr he_min_pos hH3'.1
    have hconst : ∀ s ∈ Icc 0 ω, C₀ ≤ rhsFun b c e ρ₁ ρ₂ y s := fun s _ ↦ by
      have hy_low : σ * r ≤ y s :=
        hyr ▸ sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hyK s
      have hy_up : y s ≤ r :=
        (le_abs_self (y s)).trans ((Real.norm_eq_abs _ ▸ y.norm_apply_le s).trans hyr.le)
      have hc_ge := periodicFunMin_le hω hc_cont hc_per s
      have hc_term : C₀ ≤ (c s / α) * (y s) ^ (1 - α - α * ρ₂) :=
        mul_le_mul (div_le_div_of_nonneg_right hc_ge hα.le)
          (Real.rpow_le_rpow_of_nonpos ((mul_pos hσ hr).trans_le hy_low) hy_up hθ₁.le)
          (Real.rpow_nonneg hr.le _) (div_nonneg (hc_min_pos.le.trans hc_ge) hα.le)
      have hrest := rhsFun_rest_ge_of_sigma_mul_le hω hρ₁ hσ hr hb_cont hb_per he_cont he_per
        he_min_pos hy_low
      rw [rhsFun_apply]; linarith
    have hr_mul := le_mul_rpow_one_sub_of_le_rpow_one_div hr (by positivity) hβ hH3'.2
    have hr_le : r ≤ Gmin * C₀ * ω := by
      calc r ≤ (Gmin * periodicFunMin ω c * ω / α) * r ^ (1 - (α + α * ρ₂)) := hr_mul
        _ = Gmin * C₀ * ω := by rw [show 1 - (α + α * ρ₂) = 1 - α - α * ρ₂ by ring]; ring
    exact greenMin_mul_integral_ge_of_const_le hω hr hp_cont hq_cont hb_cont hc_cont he_cont
      hpos hyK hyr hconst hr_le
  exact exists_sol_of_coneAnnulus_bounds hω hρ₁ hr hrR hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per he_cont he_per hpos hrhs_nn h_outer h_inner

/-- Existence of a positive `ω`-periodic solution in the regime `0 < ρ₁ < ρ₂` under
`IsPositivePeriodicGreen`, `H2Condition`, and `H3Condition`. -/
theorem theorem_3_2 (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_pos : ∀ t, 0 < c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hH2 : H2Condition ω p q ρ₁) (hr : 0 < r) (hH3 : H3Condition ω p q b c e ρ₁ ρ₂ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  set α := transformExp ρ₁
  set σ := ODE.periodicConeSigma ω p (fun t ↦ q t / α)
  obtain ⟨R, hrR, hR⟩ := exists_outerBound_of_h2Condition
    (C₁ := periodicFunMax ω c * σ ^ (1 - α - α * ρ₂) / α)
    (C₃ := periodicFunMax ω b / α) hρ₁ hr
    ((one_sub_transformExp_sub_mul_neg hρ₁ hρ).trans one_pos) hH2
  exact ⟨R, hrR, theorem_3_2_of_outerBound hω hρ₁ hρ hr hrR hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per hc_pos he_cont he_per he_pos hpos hH3
    ((outerBound32_iff ω p q b c e ρ₁ ρ₂ R).mpr hR)⟩

/-! ### 5. Main Existence Theorems: Equal Singularity (`0 < ρ₁ = ρ₂`) -/

/-- Fixed-annulus existence of positive `ω`-periodic solutions in the equal-exponent Case I regime
`0 < ρ₁ = ρ₂`, `0 ≤ b_* + c_*`, assuming `InnerBound33CaseI` at `r` and `OuterBound33` at
`R > r` (positivity of `c` is not needed here). -/
theorem theorem_3_3_case_one_of_bounds (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂) (hr : 0 < r)
    (hrR : r < R) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hbc : 0 ≤ periodicFunMin ω b + periodicFunMin ω c)
    (h_inner : InnerBound33CaseI ω p q e ρ₁ r) (hR : OuterBound33 ω p q b c e ρ₁ R) :
    ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  set α := transformExp ρ₁
  set Gmin := ODE.periodicGreenMin ω p (fun t ↦ q t / α)
  set σ := ODE.periodicConeSigma ω p (fun t ↦ q t / α)
  set K := posPeriodicCone ω σ (ODE.periodicConeDelta ω p (fun t ↦ q t / α))
  have hα := transformExp_pos hρ₁
  have h1α := one_sub_transformExp_pos hρ₁
  have hexp0 : 1 - α - α * ρ₂ = 0 := one_sub_transformExp_sub_mul_eq_zero hρ₁ hρ
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have he_min_pos := (periodicFunMin_pos_iff hω he_cont he_per).mpr he_pos
  have hrhs_nn : ∀ y ∈ coneAnnulus K r R, ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t := by
    intro y hy t _
    have hy_pos := pos_of_mem_posPeriodicCone_of_ne_zero hω hσ hy.1
      (ne_zero_of_mem_coneAnnulus hr hy) t
    have hb_ge := periodicFunMin_le hω hb_cont hb_per t
    have hc_ge := periodicFunMin_le hω hc_cont hc_per t
    have h1 : 0 ≤ (e t / α) * (y t) ^ (1 - α) :=
      mul_nonneg (div_nonneg (he_pos t).le hα.le) (Real.rpow_nonneg hy_pos.le _)
    have h2 : 0 ≤ (1 - α) * ((y.derivFun t) ^ 2 / y t) :=
      mul_nonneg h1α.le (div_nonneg (sq_nonneg _) hy_pos.le)
    have h3 : 0 ≤ c t / α + b t / α := by
      rw [show c t / α + b t / α = (b t + c t) / α by ring]
      exact div_nonneg (by linarith) hα.le
    rw [rhsFun_apply, hexp0, Real.rpow_zero, mul_one]; linarith
  have h_outer : ∀ y ∈ K, ‖y‖ = R → ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖ :=
    fun y hyK hyR ↦ outer_norm_le_of_outerBound33 hω hρ₁ hρ hr hrR hp_cont hp_per hq_cont
      hq_per hb_cont hb_per hc_cont hc_per he_cont he_per he_pos hpos
      (fun t ht ↦ hrhs_nn y ⟨hyK, hyR.ge.trans' hrR.le, hyR.le⟩ t ht) hR hyK hyR
  have h_inner_op : ∀ y ∈ K, ‖y‖ = r →
      r ≤ Gmin * ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s := fun y hyK hyr ↦ by
    set C₀ := (periodicFunMin ω e / α) * (σ * r) ^ (1 - α)
    have hconst : ∀ s ∈ Icc 0 ω, C₀ ≤ rhsFun b c e ρ₁ ρ₂ y s := fun s _ ↦ by
      have hy_low : σ * r ≤ y s :=
        hyr ▸ sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hyK s
      have hb_ge := periodicFunMin_le hω hb_cont hb_per s
      have hc_ge := periodicFunMin_le hω hc_cont hc_per s
      have hrest := rhsFun_rest_ge_of_sigma_mul_le hω hρ₁ hσ hr hb_cont hb_per he_cont he_per
        he_min_pos hy_low
      have h_bc : 0 ≤ c s / α + periodicFunMin ω b / α := by
        rw [show c s / α + periodicFunMin ω b / α =
          (periodicFunMin ω b + c s) / α by ring]
        exact div_nonneg (by linarith) hα.le
      rw [rhsFun_apply, hexp0, Real.rpow_zero, mul_one]; linarith
    have hm := ODE.periodicGreenMin_pos hω.le hp_cont (hq_cont.div_const _) hpos
    have hr_mul := le_mul_rpow_one_sub_of_le_rpow_one_div hr (by positivity) hα
      ((innerBound33CaseI_iff ω p q e ρ₁ r).mp h_inner)
    have hr_le : r ≤ Gmin * C₀ * ω := by
      calc r ≤ (Gmin * periodicFunMin ω e * σ ^ (1 - α) * ω / α) * r ^ (1 - α) := hr_mul
        _ = Gmin * ((periodicFunMin ω e / α) * (σ ^ (1 - α) * r ^ (1 - α))) * ω := by ring
        _ = Gmin * C₀ * ω := by rw [← Real.mul_rpow hσ.le hr.le]
    exact greenMin_mul_integral_ge_of_const_le hω hr hp_cont hq_cont hb_cont hc_cont he_cont
      hpos hyK hyr hconst hr_le
  exact exists_sol_of_coneAnnulus_bounds hω hρ₁ hr hrR hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per he_cont he_per hpos hrhs_nn h_outer h_inner_op

/-- Existence of a positive `ω`-periodic solution in the equal-exponent Case I regime `0 < ρ₁ = ρ₂`,
`0 ≤ b_* + c_*` for a given `r > 0` satisfying `InnerBound33CaseI` under `H2Condition`. -/
theorem theorem_3_3_case_one_of_innerBound (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hH2 : H2Condition ω p q ρ₁)
    (hbc : 0 ≤ periodicFunMin ω b + periodicFunMin ω c)
    (hr : 0 < r) (h_inner : InnerBound33CaseI ω p q e ρ₁ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  obtain ⟨R, hrR, hR⟩ := exists_outerBound_of_h2Condition (C₁ := 0)
    (C₃ := (periodicFunMax ω b + periodicFunMax ω c) / transformExp ρ₁)
    hρ₁ hr zero_lt_one hH2
  simp only [zero_mul, zero_add] at hR
  exact ⟨R, hrR, theorem_3_3_case_one_of_bounds hω hρ₁ hρ hr hrR hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per he_cont he_per he_pos hpos hbc h_inner
    ((outerBound33_iff ω p q b c e ρ₁ R).mpr hR)⟩

/-- Existence of a positive `ω`-periodic solution in the equal-exponent Case I regime `0 < ρ₁ = ρ₂`,
`0 ≤ b_* + c_*` under `IsPositivePeriodicGreen` and `H2Condition`. -/
theorem theorem_3_3_case_one (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hH2 : H2Condition ω p q ρ₁)
    (hbc : 0 ≤ periodicFunMin ω b + periodicFunMin ω c) :
    ∃ r > 0, ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  set α := transformExp ρ₁
  set l : ℝ → ℝ := fun t ↦ q t / α
  have hα := transformExp_pos hρ₁
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have he_min_pos := (periodicFunMin_pos_iff hω he_cont he_per).mpr he_pos
  let r₀ := (ODE.periodicGreenMin ω p l * periodicFunMin ω e *
    ODE.periodicConeSigma ω p l ^ (1 - α) * ω / α) ^ (1 / α)
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  exact ⟨r₀, hr₀, theorem_3_3_case_one_of_innerBound hω hρ₁ hρ hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per he_cont he_per he_pos hpos hH2 hbc hr₀
    ((innerBound33CaseI_iff ω p q e ρ₁ r₀).mpr le_rfl)⟩

/-- Fixed-annulus existence of positive `ω`-periodic solutions in the equal-exponent Case II regime
`0 < ρ₁ = ρ₂`, `b_* + c_* < 0`, assuming `0 ≤ c(t)`, `H4Condition` at `r`, and `OuterBound33` at
`R > r`. -/
theorem theorem_3_3_case_two_of_outerBound (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂)
    (hr : 0 < r) (hrR : r < R) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_nonneg : ∀ t, 0 ≤ c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hbc : periodicFunMin ω b + periodicFunMin ω c < 0)
    (hH4 : H4Condition ω p q b c e ρ₁ r) (hR : OuterBound33 ω p q b c e ρ₁ R) :
    ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  set α := transformExp ρ₁
  set Gmin := ODE.periodicGreenMin ω p (fun t ↦ q t / α)
  set σ := ODE.periodicConeSigma ω p (fun t ↦ q t / α)
  set K := posPeriodicCone ω σ (ODE.periodicConeDelta ω p (fun t ↦ q t / α))
  have hα := transformExp_pos hρ₁
  have hexp0 : 1 - α - α * ρ₂ = 0 := one_sub_transformExp_sub_mul_eq_zero hρ₁ hρ
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hc_min_nn := (periodicFunMin_nonneg_iff hω hc_cont hc_per).mpr hc_nonneg
  have he_min_pos := (periodicFunMin_pos_iff hω he_cont he_per).mpr he_pos
  have hH4' := (h4Condition_iff ω p q b c e ρ₁ r).mp hH4
  have h_pos_core := (e_min_mul_sigma_r_add_bc_pos hρ₁ hσ he_min_pos hbc hH4'.1).2
  have hsplit_bc : (periodicFunMin ω b + periodicFunMin ω c) / α =
      periodicFunMin ω b / α + periodicFunMin ω c / α := by ring
  have hrhs_nn : ∀ y ∈ coneAnnulus K r R, ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t := by
    intro y hy t _
    have hy_low : σ * r ≤ y t := (mul_le_mul_of_nonneg_left hy.2.1 hσ.le).trans
      (sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hy.1 t)
    have hrest := rhsFun_rest_ge_of_sigma_mul_le hω hρ₁ hσ hr hb_cont hb_per he_cont he_per
      he_min_pos hy_low
    have hc_ge := div_le_div_of_nonneg_right (periodicFunMin_le hω hc_cont hc_per t) hα.le
    rw [rhsFun_apply, hexp0, Real.rpow_zero, mul_one]; linarith
  have h_outer : ∀ y ∈ K, ‖y‖ = R → ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖ :=
    fun y hyK hyR ↦ outer_norm_le_of_outerBound33 hω hρ₁ hρ hr hrR hp_cont hp_per hq_cont
      hq_per hb_cont hb_per hc_cont hc_per he_cont he_per he_pos hpos
      (fun t ht ↦ hrhs_nn y ⟨hyK, hyR.ge.trans' hrR.le, hyR.le⟩ t ht) hR hyK hyR
  have h_inner : ∀ y ∈ K, ‖y‖ = r →
      r ≤ Gmin * ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s := fun y hyK hyr ↦ by
    have hy_pos_all := pos_of_mem_posPeriodicCone_of_ne_zero hω hσ hyK
      (norm_pos_iff.mp (hyr ▸ hr))
    have hb_nonpos : periodicFunMin ω b ≤ 0 := by linarith
    have hpt : ∀ s ∈ Icc 0 ω, max 0 (b s) / α ≤ rhsFun b c e ρ₁ ρ₂ y s := fun s _ ↦ by
      have hy_low : σ * r ≤ y s :=
        hyr ▸ sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hyK s
      have he_ge := periodicFunMin_le hω he_cont he_per s
      have hb_ge := periodicFunMin_le hω hb_cont hb_per s
      have hc_ge := periodicFunMin_le hω hc_cont hc_per s
      have hsr_pos := mul_pos hσ hr
      have h_e := mul_le_mul (div_le_div_of_nonneg_right he_ge hα.le)
        (Real.rpow_le_rpow hsr_pos.le hy_low (one_sub_transformExp_pos hρ₁).le)
        (Real.rpow_nonneg hsr_pos.le _) (div_nonneg (he_min_pos.le.trans he_ge) hα.le)
      have h_d : 0 ≤ (1 - α) * ((y.derivFun s) ^ 2 / y s) :=
        mul_nonneg (one_sub_transformExp_pos hρ₁).le
          (div_nonneg (sq_nonneg _) (hsr_pos.trans_le hy_low).le)
      have h_min_b : periodicFunMin ω b ≤ min 0 (b s) := le_min hb_nonpos hb_ge
      have h_split : b s = max 0 (b s) + min 0 (b s) := by
        rcases le_total 0 (b s) with hs | hs <;> simp [hs]
      have hdiv : c s / α + b s / α = max 0 (b s) / α + (min 0 (b s) + c s) / α := by
        conv_lhs => rw [h_split]
        ring
      have hbc_s := div_le_div_of_nonneg_right (show periodicFunMin ω b +
        periodicFunMin ω c ≤ min 0 (b s) + c s by linarith) hα.le
      rw [rhsFun_apply, hexp0, Real.rpow_zero, mul_one]; linarith
    have hint : (∫ s in (0 : ℝ)..ω, max 0 (b s)) / α ≤
        ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s := by
      calc (∫ s in (0 : ℝ)..ω, max 0 (b s)) / α
          = ∫ s in (0 : ℝ)..ω, α⁻¹ * max 0 (b s) := by
            rw [div_eq_inv_mul, intervalIntegral.integral_const_mul]
        _ = ∫ s in (0 : ℝ)..ω, max 0 (b s) / α :=
            intervalIntegral.integral_congr fun _ _ ↦ by ring
        _ ≤ ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s :=
            intervalIntegral.integral_mono_on hω.le
              (((continuous_const.max hb_cont).div_const α).intervalIntegrable 0 ω)
              ((continuous_rhsFun hb_cont hc_cont he_cont hy_pos_all).intervalIntegrable 0 ω) hpt
    have h_eq : Gmin * ((1 / ω) * ∫ s in (0 : ℝ)..ω, max 0 (b s)) * ω / α =
        Gmin * ((∫ s in (0 : ℝ)..ω, max 0 (b s)) / α) := by field_simp [hω.ne', hα.ne']
    exact (h_eq ▸ hH4'.2).trans (mul_le_mul_of_nonneg_left hint hm.le)
  exact exists_sol_of_coneAnnulus_bounds hω hρ₁ hr hrR hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per he_cont he_per hpos hrhs_nn h_outer h_inner

/-- Existence of a positive `ω`-periodic solution in the equal-exponent Case II regime
`0 < ρ₁ = ρ₂`, `b_* + c_* < 0` under `0 ≤ c(t)`, `IsPositivePeriodicGreen`, `H2Condition`, and
`H4Condition`. -/
theorem theorem_3_3_case_two (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_nonneg : ∀ t, 0 ≤ c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hH2 : H2Condition ω p q ρ₁)
    (hbc : periodicFunMin ω b + periodicFunMin ω c < 0)
    (hr : 0 < r) (hH4 : H4Condition ω p q b c e ρ₁ r) :
    ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  obtain ⟨R, hrR, hR⟩ := exists_outerBound_of_h2Condition (C₁ := 0)
    (C₃ := (periodicFunMax ω b + periodicFunMax ω c) / transformExp ρ₁)
    hρ₁ hr zero_lt_one hH2
  simp only [zero_mul, zero_add] at hR
  exact ⟨R, hrR, theorem_3_3_case_two_of_outerBound hω hρ₁ hρ hr hrR hp_cont hp_per hq_cont
    hq_per hb_cont hb_per hc_cont hc_per hc_nonneg he_cont he_per he_pos hpos hbc hH4
    ((outerBound33_iff ω p q b c e ρ₁ R).mpr hR)⟩

/-- Combined existence of a positive `ω`-periodic solution in the equal-exponent regime
`0 < ρ₁ = ρ₂` covering both Case I (`0 ≤ b_* + c_*`) and Case II (`b_* + c_* < 0` with an
inhabited `H4Condition` radius) for nonnegative `c(t) ≥ 0`. -/
theorem theorem_3_3 (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ = ρ₂)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω) (hc_nonneg : ∀ t, 0 ≤ c t)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω) (he_pos : ∀ t, 0 < e t)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hH2 : H2Condition ω p q ρ₁)
    (hcase : 0 ≤ periodicFunMin ω b + periodicFunMin ω c ∨
      (periodicFunMin ω b + periodicFunMin ω c < 0 ∧
        ∃ r₀ > 0, H4Condition ω p q b c e ρ₁ r₀)) :
    ∃ r₀ > 0, ∃ R > r₀, ∃ y ∈ coneAnnulus (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r₀ R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  rcases hcase with hbc | ⟨hbc, r₀, hr₀, hH4⟩
  · exact theorem_3_3_case_one hω hρ₁ hρ hp_cont hp_per hq_cont hq_per hb_cont hb_per
      hc_cont hc_per he_cont he_per he_pos hpos hH2 hbc
  · exact ⟨r₀, hr₀, theorem_3_3_case_two hω hρ₁ hρ hp_cont hp_per hq_cont hq_per hb_cont hb_per
      hc_cont hc_per hc_nonneg he_cont he_per he_pos hpos hH2 hbc hr₀ hH4⟩

end MainResults

/-! ### 6. Concrete Condition and Existence Witnesses -/

/-- Non-vacuity witness showing `H1Condition` is inhabited for `b ≡ 1 > 0` at a sufficiently
small positive radius `r`, where clamping `max 0 (-b_* / e_*) = 0` avoids ill-posed negative-base
fractional powers. -/
theorem h1Condition_pos_b_witness {ω : ℝ} {p q : ℝ → ℝ} (hω : 0 < ω)
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp 1)) :
    ∃ r > (0 : ℝ), H1Condition ω p q (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 (1 / 2) r := by
  set α := transformExp 1
  set l : ℝ → ℝ := fun t ↦ q t / α
  have hα := transformExp_pos one_pos
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont (hq_cont.div_const _) hpos
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont (hq_cont.div_const _) hpos
  let r := (ODE.periodicGreenMin ω p l * 1 * ω * ODE.periodicConeSigma ω p l ^
    (1 - α - α * (1 / 2)) / α) ^ (1 / (α + α * (1 / 2)))
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨r, hr, ?_⟩
  simp only [h1Condition_iff, periodicFunMin_const hω.le]
  refine ⟨?_, le_rfl⟩
  rw [max_eq_left (by norm_num : -1 / (1 : ℝ) ≤ 0),
    Real.zero_rpow (by rw [transformExp_def]; norm_num), mul_zero]
  exact hr.le

/-- Unconditional damped existence witness instantiating `theorem_3_1` on `ω = 1 / 2, p ≡ 2,
q ≡ 1 / 3, b ≡ 0, c ≡ 1, e ≡ 10, ρ₁ = 2, ρ₂ = 1` (`0 < ρ₂ < ρ₁`). -/
theorem theorem_3_1_witness :
    ∃ r > (0 : ℝ), ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone (1 / 2)
        (ODE.periodicConeSigma (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))
        (ODE.periodicConeDelta (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))) r R,
      IsTransformedSol (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 1 y ∧
        IsSol (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 1 (fun t ↦ (y t) ^ transformExp 2) := by
  have ⟨hpos, hH2⟩ := isPositivePeriodicGreen_and_h2Condition_damped_half
  have hω : (0 : ℝ) < 1 / 2 := by norm_num
  set α := transformExp 2
  set l : ℝ → ℝ := fun _ ↦ (1 / 3 : ℝ) / α
  have hα : 0 < α := transformExp_pos (by norm_num)
  have hm := ODE.periodicGreenMin_pos hω.le continuous_const continuous_const hpos
  have hσ := ODE.periodicConeSigma_pos hω.le continuous_const continuous_const hpos
  let r := (ODE.periodicGreenMin (1 / 2) (fun _ ↦ 2) l * 1 * (1 / 2) *
    ODE.periodicConeSigma (1 / 2) (fun _ ↦ 2) l ^ (1 - α - α * 1) / α) ^ (1 / (α + α * 1))
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hH1 : H1Condition (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
      2 1 r := by
    simp only [h1Condition_iff, periodicFunMin_const hω.le]
    refine ⟨?_, le_rfl⟩
    rw [neg_zero, zero_div, max_self, Real.zero_rpow (by rw [transformExp_def]; norm_num), mul_zero]
    exact hr.le
  exact ⟨r, hr, theorem_3_1 hω one_pos (by norm_num) continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) continuous_const
    (fun _ ↦ rfl) (fun _ ↦ one_pos) continuous_const (fun _ ↦ rfl) (fun _ ↦ by norm_num)
    hpos hH2 hr hH1⟩

/-- Unconditional damped existence witness instantiating `theorem_3_2` on `ω = 1 / 2, p ≡ 2,
q ≡ 1 / 3, b ≡ 0, c ≡ 1, e ≡ 10, ρ₁ = 2, ρ₂ = 3` (`0 < ρ₁ < ρ₂`). -/
theorem theorem_3_2_witness :
    ∃ r > (0 : ℝ), ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone (1 / 2)
        (ODE.periodicConeSigma (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))
        (ODE.periodicConeDelta (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))) r R,
      IsTransformedSol (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 3 y ∧
        IsSol (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 3 (fun t ↦ (y t) ^ transformExp 2) := by
  have ⟨hpos, hH2⟩ := isPositivePeriodicGreen_and_h2Condition_damped_half
  have hω : (0 : ℝ) < 1 / 2 := by norm_num
  set α := transformExp 2
  set l : ℝ → ℝ := fun _ ↦ (1 / 3 : ℝ) / α
  have hα : 0 < α := transformExp_pos (by norm_num)
  have hm := ODE.periodicGreenMin_pos hω.le continuous_const continuous_const hpos
  let r := (ODE.periodicGreenMin (1 / 2) (fun _ ↦ 2) l * 1 * (1 / 2) / α) ^ (1 / (α + α * 3))
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hH3 : H3Condition (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
      2 3 r := by
    simp only [h3Condition_iff, periodicFunMin_const hω.le]
    refine ⟨?_, le_rfl⟩
    rw [neg_zero, zero_div, max_self, Real.zero_rpow (by rw [transformExp_def]; norm_num), mul_zero]
    exact hr.le
  exact ⟨r, hr, theorem_3_2 hω (by norm_num) (by norm_num) continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) continuous_const
    (fun _ ↦ rfl) (fun _ ↦ one_pos) continuous_const (fun _ ↦ rfl) (fun _ ↦ by norm_num)
    hpos hH2 hr hH3⟩

/-- Unconditional damped existence witness instantiating `theorem_3_3` (Case I) on `ω = 1 / 2,
p ≡ 2, q ≡ 1 / 3, b ≡ 0, c ≡ 1, e ≡ 10, ρ₁ = 2, ρ₂ = 2`. -/
theorem theorem_3_3_witness :
    ∃ r > (0 : ℝ), ∃ R > r, ∃ y ∈ coneAnnulus (posPeriodicCone (1 / 2)
        (ODE.periodicConeSigma (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))
        (ODE.periodicConeDelta (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))) r R,
      IsTransformedSol (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 2 y ∧
        IsSol (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 2 (fun t ↦ (y t) ^ transformExp 2) := by
  have ⟨hpos, hH2⟩ := isPositivePeriodicGreen_and_h2Condition_damped_half
  have hω : (0 : ℝ) < 1 / 2 := by norm_num
  refine theorem_3_3 hω (by norm_num) rfl continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) continuous_const
    (fun _ ↦ rfl) (fun _ ↦ zero_le_one) continuous_const (fun _ ↦ rfl) (fun _ ↦ by norm_num)
    hpos hH2 (Or.inl ?_)
  rw [periodicFunMin_const hω.le, periodicFunMin_const hω.le]
  norm_num

end Papers.arxiv_2204_03908

end
