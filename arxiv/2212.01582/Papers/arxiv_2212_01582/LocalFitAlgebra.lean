module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tiskin, "The Chv\'atal-Sankoff
   problem: Understanding random string comparison through stochastic processes",
   arXiv:2212.01582, https://arxiv.org/abs/2212.01582. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01582.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8 Algebraic System, Exact Solution `B(opt)`, and Uniqueness

Formalizes the polynomial parameter system, exact radical solution $B(\mathit{opt})$, six-digit
numerical verification, and uniqueness in $[0, 1]^4$ from Section 8 of Alexander Tiskin's
*The Chvátal–Sankoff problem: Understanding random string comparison through stochastic processes*
(`arXiv:2212.01582`) under standard Lean axioms:

- **Parameter predicates & auxiliary variables**: `IsAdmissibleParams` ($[0, 1]^4$),
  `IsInteriorParams` ($(0, 1)^4$), `auxQ0`, `auxQ1`, `auxR0`, `auxR1`, `auxR2`, `auxR3`.
- **Equation predicates**: `SatisfiesTimeInv`, `SatisfiesTotalProb`, `SatisfiesLinkingEqs`, and
  `satisfiesLinkingEqs_iff_aux` (equivalence to the auxiliary-variable equations for $u \ne 1$).
- **Exact radical solution `B(opt)`**: `optQuarticPoly`, `uOpt`, `p0Opt`, `p1Opt`, `p2Opt`,
  `optQuarticPoly_uOpt`, `optQuarticPoly_strictAntiOn`, six-digit bounds (`uOpt_bounds`,
  `two_mul_uOpt_bounds`, `p0Opt_bounds`, `p1Opt_bounds`, `p2Opt_bounds`), `isInteriorParams_bOpt`,
  `auxQ0_bOpt`, `auxQ1_bOpt`, `bOpt_satisfiesTimeInv`, `bOpt_satisfiesTotalProb`,
  `bOpt_satisfiesLinkingEqs`.
- **Uniqueness theorem**: `unique_admissible_solution` on $[0, 1]^4$.

## Main declarations

- `Papers.arxiv_2212_01582.IsAdmissibleParams`, `Papers.arxiv_2212_01582.IsInteriorParams`
- `Papers.arxiv_2212_01582.auxQ0`, `Papers.arxiv_2212_01582.auxQ1`,
  `Papers.arxiv_2212_01582.auxR0`, `Papers.arxiv_2212_01582.auxR1`,
  `Papers.arxiv_2212_01582.auxR2`, `Papers.arxiv_2212_01582.auxR3`
- `Papers.arxiv_2212_01582.SatisfiesTimeInv`, `Papers.arxiv_2212_01582.SatisfiesTotalProb`,
  `Papers.arxiv_2212_01582.SatisfiesLinkingEqs`,
  `Papers.arxiv_2212_01582.satisfiesLinkingEqs_iff_aux`
- `Papers.arxiv_2212_01582.optQuarticPoly`, `Papers.arxiv_2212_01582.uOpt`,
  `Papers.arxiv_2212_01582.p0Opt`, `Papers.arxiv_2212_01582.p1Opt`,
  `Papers.arxiv_2212_01582.p2Opt`, `Papers.arxiv_2212_01582.optQuarticPoly_uOpt`,
  `Papers.arxiv_2212_01582.optQuarticPoly_strictAntiOn`
- `Papers.arxiv_2212_01582.uOpt_bounds`, `Papers.arxiv_2212_01582.two_mul_uOpt_bounds`,
  `Papers.arxiv_2212_01582.p0Opt_bounds`, `Papers.arxiv_2212_01582.p1Opt_bounds`,
  `Papers.arxiv_2212_01582.p2Opt_bounds`, `Papers.arxiv_2212_01582.isInteriorParams_bOpt`,
  `Papers.arxiv_2212_01582.bOpt_satisfiesTimeInv`,
  `Papers.arxiv_2212_01582.bOpt_satisfiesTotalProb`,
  `Papers.arxiv_2212_01582.bOpt_satisfiesLinkingEqs`,
  `Papers.arxiv_2212_01582.unique_admissible_solution`

## Source correspondence

- `arXiv:2212.01582` (`cs-problem_jms.tex`, Section 7 lines
  1062–1067 and Section 8 lines 1147–1159, 1198–1207, 1218–1225, 1280–1341, 1370–1412).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_01582

/-! ### Admissible parameters, auxiliary variables, and equation system -/

/-- Admissibility of model $B$ local-fit parameters: all four main variables $(u, p_0, p_1, p_2)$
lie in the closed unit interval $[0, 1]$. -/
def IsAdmissibleParams (u p₀ p₁ p₂ : ℝ) : Prop :=
  u ∈ Set.Icc (0 : ℝ) 1 ∧ p₀ ∈ Set.Icc (0 : ℝ) 1 ∧
    p₁ ∈ Set.Icc (0 : ℝ) 1 ∧ p₂ ∈ Set.Icc (0 : ℝ) 1

/-- Definitional characterization of `IsAdmissibleParams`. -/
lemma isAdmissibleParams_def (u p₀ p₁ p₂ : ℝ) :
    IsAdmissibleParams u p₀ p₁ p₂ ↔
      u ∈ Set.Icc (0 : ℝ) 1 ∧ p₀ ∈ Set.Icc (0 : ℝ) 1 ∧
        p₁ ∈ Set.Icc (0 : ℝ) 1 ∧ p₂ ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Strict interior parameter condition: all four main variables $(u, p_0, p_1, p_2)$ lie in the
open unit interval $(0, 1)$. -/
def IsInteriorParams (u p₀ p₁ p₂ : ℝ) : Prop :=
  u ∈ Set.Ioo (0 : ℝ) 1 ∧ p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    p₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ p₂ ∈ Set.Ioo (0 : ℝ) 1

/-- Definitional characterization of `IsInteriorParams`. -/
lemma isInteriorParams_def (u p₀ p₁ p₂ : ℝ) :
    IsInteriorParams u p₀ p₁ p₂ ↔
      u ∈ Set.Ioo (0 : ℝ) 1 ∧ p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        p₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ p₂ ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Any interior parameter tuple in $(0, 1)^4$ is admissible in $[0, 1]^4$. -/
lemma IsInteriorParams.isAdmissibleParams {u p₀ p₁ p₂ : ℝ}
    (h : IsInteriorParams u p₀ p₁ p₂) : IsAdmissibleParams u p₀ p₁ p₂ := by
  rw [isInteriorParams_def] at h
  rw [isAdmissibleParams_def]
  exact ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.1.le, h.2.1.2.le⟩,
    ⟨h.2.2.1.1.le, h.2.2.1.2.le⟩, ⟨h.2.2.2.1.le, h.2.2.2.2.le⟩⟩

/-- Auxiliary variable $q_0 = \bar{u} p_0 + u p_1$, giving the cell mismatch probability
conditioned on a single left entry hole. -/
def auxQ0 (u p₀ p₁ : ℝ) : ℝ := probCompl u * p₀ + u * p₁

/-- Definitional unfolding of `auxQ0`. -/
lemma auxQ0_def (u p₀ p₁ : ℝ) : auxQ0 u p₀ p₁ = probCompl u * p₀ + u * p₁ := by rfl

/-- Auxiliary variable $q_1 = \bar{u} p_2 + u p_0$, giving the cell mismatch probability
conditioned on a single left entry particle (with duality $p_3 = p_0$). -/
def auxQ1 (u p₀ p₂ : ℝ) : ℝ := probCompl u * p₂ + u * p₀

/-- Definitional unfolding of `auxQ1`. -/
lemma auxQ1_def (u p₀ p₂ : ℝ) : auxQ1 u p₀ p₂ = probCompl u * p₂ + u * p₀ := by rfl

/-- Reverse conditional cell-type probability $r_0 = p_0$ given two exiting holes. -/
def auxR0 (p₀ : ℝ) : ℝ := p₀

/-- Definitional unfolding of `auxR0`. -/
lemma auxR0_def (p₀ : ℝ) : auxR0 p₀ = p₀ := by rfl

/-- Reverse conditional cell-type probability $r_1 = 1 - (u^2 / \bar{u}^2) \bar{p}_1$ given
exiting hole on the bottom and exiting particle on the right. -/
noncomputable def auxR1 (u p₁ : ℝ) : ℝ := 1 - (u ^ 2 / (probCompl u) ^ 2) * probCompl p₁

/-- Definitional unfolding of `auxR1`. -/
lemma auxR1_def (u p₁ : ℝ) :
    auxR1 u p₁ = 1 - (u ^ 2 / (probCompl u) ^ 2) * probCompl p₁ := by rfl

/-- Reverse conditional cell-type probability $r_2 = 0$ given exiting particle on the bottom and
exiting hole on the right (since $\bar{r}_2 = 1$). -/
def auxR2 : ℝ := 0

/-- Definitional unfolding of `auxR2`. -/
lemma auxR2_def : auxR2 = 0 := by rfl

/-- Reverse conditional cell-type probability $r_3 = p_0$ given two exiting particles. -/
def auxR3 (p₀ : ℝ) : ℝ := p₀

/-- Definitional unfolding of `auxR3`. -/
lemma auxR3_def (p₀ : ℝ) : auxR3 p₀ = p₀ := by rfl

/-- Clearing the $\bar{u}^2$ denominator in `auxR1` for $u \ne 1$. -/
lemma probCompl_sq_mul_auxR1 {u p₁ : ℝ} (hu : u ≠ 1) :
    (probCompl u) ^ 2 * auxR1 u p₁ = (probCompl u) ^ 2 - u ^ 2 * probCompl p₁ := by
  have hU : probCompl u ≠ 0 := by rw [probCompl_def]; exact sub_ne_zero.mpr hu.symm
  rw [auxR1_def]
  field_simp

/-- Clearing the $\bar{u}^2$ denominator in `probCompl (auxR1 u p₁)` for $u \ne 1$. -/
lemma probCompl_sq_mul_probCompl_auxR1 {u p₁ : ℝ} (hu : u ≠ 1) :
    (probCompl u) ^ 2 * probCompl (auxR1 u p₁) = u ^ 2 * probCompl p₁ := by
  rw [probCompl_def (auxR1 u p₁), mul_sub, mul_one, probCompl_sq_mul_auxR1 hu]
  ring

/-- Time-invariance equation $u^2 = \bar{u}^2 \bar{p}_2$ for AB stationary states of model $B$. -/
def SatisfiesTimeInv (u p₂ : ℝ) : Prop :=
  u ^ 2 = (probCompl u) ^ 2 * probCompl p₂

/-- Definitional characterization of `SatisfiesTimeInv`. -/
lemma satisfiesTimeInv_def (u p₂ : ℝ) :
    SatisfiesTimeInv u p₂ ↔ u ^ 2 = (probCompl u) ^ 2 * probCompl p₂ := by rfl

/-- Under admissibility $(u, p_0, p_1, p_2) \in [0, 1]^4$, time-invariance forces $u \le 1 / 2$. -/
lemma SatisfiesTimeInv.le_half {u p₀ p₁ p₂ : ℝ} (hadm : IsAdmissibleParams u p₀ p₁ p₂)
    (hBI : SatisfiesTimeInv u p₂) : u ≤ 1 / 2 := by
  rw [isAdmissibleParams_def] at hadm
  rw [satisfiesTimeInv_def, probCompl_def, probCompl_def] at hBI
  have hu0 : 0 ≤ u := hadm.1.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hadm.1.2
  have hp2 : 1 - p₂ ≤ 1 := sub_le_self 1 hadm.2.2.2.1
  have hsq : u ^ 2 ≤ (1 - u) ^ 2 := by nlinarith [sq_nonneg (1 - u)]
  by_contra hgt
  push Not at hgt
  have hlt : 1 - u < u := by linarith
  have hsq_lt : (1 - u) ^ 2 < u ^ 2 := by nlinarith
  linarith

/-- Total probability equation $\bar{u}^2 p_2 + 2 u \bar{u} p_0 + u^2 p_1 = 1 / 2$ matching the
marginal mismatch probability $1 / 2$ of model $\mathit{CS}$. -/
def SatisfiesTotalProb (u p₀ p₁ p₂ : ℝ) : Prop :=
  (probCompl u) ^ 2 * p₂ + 2 * u * probCompl u * p₀ + u ^ 2 * p₁ = 1 / 2

/-- Definitional characterization of `SatisfiesTotalProb`. -/
lemma satisfiesTotalProb_def (u p₀ p₁ p₂ : ℝ) :
    SatisfiesTotalProb u p₀ p₁ p₂ ↔
      (probCompl u) ^ 2 * p₂ + 2 * u * probCompl u * p₀ + u ^ 2 * p₁ = 1 / 2 := by rfl

/-- Cleared-denominator polynomial linking equations over three diagonal half-steps relating
model $B$ parameters $(u, p_0, p_1, p_2)$ to model $\mathit{CS}$. -/
def SatisfiesLinkingEqs (u p₀ p₁ p₂ : ℝ) : Prop :=
  let U := probCompl u
  let q₀ := auxQ0 u p₀ p₁
  let q₁ := auxQ1 u p₀ p₂
  let u2R1 := u ^ 2 * probCompl p₁
  let u2r1 := U ^ 2 - u2R1
  (U ^ 2 * p₂ =
      2 * u ^ 2 * q₀ * probCompl q₀ +
        2 * U ^ 2 * u * (p₀ * p₂ * q₀ + probCompl p₀ * p₂ * probCompl q₀) +
        U ^ 2 * u2r1 * p₂ ^ 2) ∧
    (u * U * p₀ =
      U * u * (probCompl p₀ * probCompl q₁ * q₀ + p₀ * probCompl q₁ * probCompl q₀) +
        u * U * u * (p₀ * p₀ * q₀ + probCompl p₀ * p₀ * probCompl q₀) +
        u * U * u2r1 * p₀ * p₂ + U * u2R1 * probCompl q₁ * p₂) ∧
    (u ^ 2 * p₁ =
      u ^ 2 * u2r1 * p₀ ^ 2 + 2 * u * u2R1 * p₀ * probCompl q₁ + u2r1 * probCompl q₁ ^ 2)

/-- Definitional characterization of `SatisfiesLinkingEqs`. -/
lemma satisfiesLinkingEqs_def (u p₀ p₁ p₂ : ℝ) :
    SatisfiesLinkingEqs u p₀ p₁ p₂ ↔
      let U := probCompl u
      let q₀ := auxQ0 u p₀ p₁
      let q₁ := auxQ1 u p₀ p₂
      let u2R1 := u ^ 2 * probCompl p₁
      let u2r1 := U ^ 2 - u2R1
      (U ^ 2 * p₂ =
          2 * u ^ 2 * q₀ * probCompl q₀ +
            2 * U ^ 2 * u * (p₀ * p₂ * q₀ + probCompl p₀ * p₂ * probCompl q₀) +
            U ^ 2 * u2r1 * p₂ ^ 2) ∧
        (u * U * p₀ =
          U * u * (probCompl p₀ * probCompl q₁ * q₀ + p₀ * probCompl q₁ * probCompl q₀) +
            u * U * u * (p₀ * p₀ * q₀ + probCompl p₀ * p₀ * probCompl q₀) +
            u * U * u2r1 * p₀ * p₂ + U * u2R1 * probCompl q₁ * p₂) ∧
        (u ^ 2 * p₁ =
          u ^ 2 * u2r1 * p₀ ^ 2 + 2 * u * u2R1 * p₀ * probCompl q₁ +
            u2r1 * probCompl q₁ ^ 2) := by rfl

/-- For $u \ne 1$, `SatisfiesLinkingEqs` is equivalent to the three auxiliary-variable linking
equations written directly in terms of `auxQ0`, `auxQ1`, `auxR0`, `auxR1`, `auxR2`, and `auxR3`.
-/
theorem satisfiesLinkingEqs_iff_aux {u p₀ p₁ p₂ : ℝ} (hu : u ≠ 1) :
    SatisfiesLinkingEqs u p₀ p₁ p₂ ↔
      let U := probCompl u
      let q₀ := auxQ0 u p₀ p₁
      let q₁ := auxQ1 u p₀ p₂
      let r₀ := auxR0 p₀
      let r₁ := auxR1 u p₁
      let r₂ := auxR2
      let r₃ := auxR3 p₀
      (U ^ 2 * p₂ =
          2 * u ^ 2 * probCompl r₂ * q₀ * probCompl q₀ +
            2 * U ^ 2 * u * (r₀ * p₂ * q₀ + probCompl r₀ * p₂ * probCompl q₀) +
            U ^ 4 * r₁ * p₂ ^ 2) ∧
        (u * U * p₀ =
          U * u * (probCompl r₀ * probCompl q₁ * q₀ + r₀ * probCompl q₁ * probCompl q₀) +
            u * U * u * (r₀ * p₀ * q₀ + probCompl r₀ * p₀ * probCompl q₀) +
            u * U ^ 3 * r₁ * p₀ * p₂ + U ^ 3 * probCompl r₁ * probCompl q₁ * p₂) ∧
        (u ^ 2 * p₁ =
          u ^ 2 * U ^ 2 * r₁ * p₀ * r₃ +
            2 * u * U ^ 2 * probCompl r₁ * p₀ * probCompl q₁ +
            U ^ 2 * r₁ * probCompl q₁ ^ 2) := by
  have hr1 := probCompl_sq_mul_auxR1 (p₁ := p₁) hu
  have hR1 := probCompl_sq_mul_probCompl_auxR1 (p₁ := p₁) hu
  have h1 (a : ℝ) : a * probCompl u ^ 2 * auxR1 u p₁ =
      a * (probCompl u ^ 2 - u ^ 2 * probCompl p₁) := by rw [mul_assoc, hr1]
  have h2 (a : ℝ) : a * probCompl u ^ 2 * probCompl (auxR1 u p₁) =
      a * (u ^ 2 * probCompl p₁) := by rw [mul_assoc, hR1]
  have hU4 : probCompl u ^ 4 = probCompl u ^ 2 * probCompl u ^ 2 := by ring
  have hU3a : u * probCompl u ^ 3 = u * probCompl u * probCompl u ^ 2 := by ring
  have hU3 : probCompl u ^ 3 = probCompl u * probCompl u ^ 2 := by ring
  have hp0sq (x : ℝ) : x * p₀ ^ 2 = x * p₀ * p₀ := by ring
  rw [satisfiesLinkingEqs_def]
  dsimp only
  rw [auxR0_def, auxR2_def, auxR3_def, probCompl_zero, mul_one, hU4, hU3a, hU3, h1, h1, h1, h2, h2,
    hr1, hp0sq]

/-! ### Exact radical solution `B(opt)`, monotonicity, and 6-digit bounds -/

/-- Minimal quartic polynomial $3 u^4 + 12 u^3 - 19 u^2 + 8 u - 1$ satisfied by $u_{\mathrm{opt}}$.
-/
def optQuarticPoly (u : ℝ) : ℝ :=
  3 * u ^ 4 + 12 * u ^ 3 - 19 * u ^ 2 + 8 * u - 1

/-- Definitional unfolding of `optQuarticPoly`. -/
lemma optQuarticPoly_def (u : ℝ) :
    optQuarticPoly u = 3 * u ^ 4 + 12 * u ^ 3 - 19 * u ^ 2 + 8 * u - 1 := by rfl

private noncomputable def p0Poly (u : ℝ) : ℝ := -(8 : ℝ) / 3 + 49 / 6 * u - u ^ 2 - 1 / 2 * u ^ 3
private noncomputable def p1Poly (u : ℝ) : ℝ := 29 / 2 - 51 * u + 75 / 2 * u ^ 2 + 9 * u ^ 3
private noncomputable def p2Poly (u : ℝ) : ℝ := -(2 : ℝ) / 3 + 34 / 3 * u - 19 * u ^ 2 - 4 * u ^ 3

/-- Exact radical value $u_{\mathrm{opt}} = \sqrt{7 / 3} - \sqrt{(23 - 5\sqrt{21}) / 6} - 1$ for
model $B(\mathit{opt})$. -/
noncomputable def uOpt : ℝ :=
  Real.sqrt (7 / 3) - Real.sqrt ((23 - 5 * Real.sqrt 21) / 6) - 1

/-- Exact pseudo-rate $p_0 = p_3$ of model $B(\mathit{opt})$ as a cubic polynomial in `uOpt`. -/
noncomputable def p0Opt : ℝ := p0Poly uOpt

/-- Definitional unfolding of `p0Opt`. -/
lemma p0Opt_def : p0Opt = -(8 : ℝ) / 3 + 49 / 6 * uOpt - uOpt ^ 2 - 1 / 2 * uOpt ^ 3 := by rfl

/-- Exact pseudo-rate $p_1$ of model $B(\mathit{opt})$ as a cubic polynomial in `uOpt`. -/
noncomputable def p1Opt : ℝ := p1Poly uOpt

/-- Definitional unfolding of `p1Opt`. -/
lemma p1Opt_def : p1Opt = 29 / 2 - 51 * uOpt + 75 / 2 * uOpt ^ 2 + 9 * uOpt ^ 3 := by rfl

/-- Exact rate $p_2$ of model $B(\mathit{opt})$ as a cubic polynomial in `uOpt`. -/
noncomputable def p2Opt : ℝ := p2Poly uOpt

/-- Definitional unfolding of `p2Opt`. -/
lemma p2Opt_def : p2Opt = -(2 : ℝ) / 3 + 34 / 3 * uOpt - 19 * uOpt ^ 2 - 4 * uOpt ^ 3 := by rfl

private lemma three_mul_sqrt_seven_thirds : 3 * Real.sqrt (7 / 3) = Real.sqrt 21 := by
  have ha_sq : Real.sqrt (7 / 3) ^ 2 = 7 / 3 := Real.sq_sqrt (by norm_num)
  have hsq : (3 * Real.sqrt (7 / 3)) ^ 2 = 21 := by rw [mul_pow, ha_sq]; norm_num
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr hsq.symm |>.symm

/-- The radical value `uOpt` is a root of `optQuarticPoly`. -/
theorem optQuarticPoly_uOpt : optQuarticPoly uOpt = 0 := by
  let a : ℝ := Real.sqrt (7 / 3)
  let b : ℝ := Real.sqrt ((23 - 5 * Real.sqrt 21) / 6)
  have ha_sq : a ^ 2 = 7 / 3 := Real.sq_sqrt (by norm_num)
  have h21_sq : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hrad : 0 ≤ (23 - 5 * Real.sqrt 21) / 6 := by have := Real.sqrt_nonneg 21; nlinarith
  have hb_sq : b ^ 2 = (23 - 5 * Real.sqrt 21) / 6 := Real.sq_sqrt hrad
  have hb_eq : uOpt + 1 - a = -b := by change (a - b - 1) + 1 - a = -b; ring
  have h6b : 6 * (uOpt + 1 - a) ^ 2 = 23 - 15 * a := by
    rw [hb_eq, neg_sq, hb_sq, ← three_mul_sqrt_seven_thirds]; ring
  have hquad : 2 * uOpt ^ 2 + 4 * uOpt - 1 = (4 * uOpt - 1) * a := by
    have h1 : 6 * (uOpt + 1 - a) ^ 2 =
        6 * uOpt ^ 2 + 12 * uOpt + 6 - 12 * (uOpt + 1) * a + 6 * a ^ 2 := by ring
    rw [ha_sq] at h1
    linarith
  have hquad_sq : (2 * uOpt ^ 2 + 4 * uOpt - 1) ^ 2 = (4 * uOpt - 1) ^ 2 * (7 / 3) := by
    rw [hquad, mul_pow, ha_sq]
  have hq : 4 * optQuarticPoly uOpt =
      3 * (2 * uOpt ^ 2 + 4 * uOpt - 1) ^ 2 - 7 * (4 * uOpt - 1) ^ 2 := by
    rw [optQuarticPoly_def]; ring
  linarith

/-- `optQuarticPoly` is strictly decreasing on $[1/3, 1/2]$. -/
theorem optQuarticPoly_strictAntiOn :
    StrictAntiOn optQuarticPoly (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
  intro u hu v hv huv
  let x : ℝ := u - 1 / 3
  let y : ℝ := v - 1 / 3
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [hu.1]
  have hy0 : 0 ≤ y := by dsimp [y]; linarith [hv.1]
  have hx6 : x ≤ 1 / 6 := by dsimp [x]; linarith [hu.2]
  have hy6 : y ≤ 1 / 6 := by dsimp [y]; linarith [hv.2]
  have hxy : 0 < y - x := by dsimp [x, y]; linarith
  have hid : 36 * (optQuarticPoly v - optQuarticPoly u) =
      (y - x) * (-8 - 30 * (x + y) - 3 * x * (1 - 36 * x ^ 2) - 3 * y * (1 - 36 * y ^ 2) -
        3 * y * (1 - 36 * x ^ 2) - 3 * x * (1 - 36 * y ^ 2) -
        96 * x * (1 - 6 * x) - 96 * y * (1 - 6 * y) -
        48 * x * (1 - 6 * y) - 48 * y * (1 - 6 * x)) := by
    have hu_eq : u = 1 / 3 + x := by dsimp [x]; ring
    have hv_eq : v = 1 / 3 + y := by dsimp [y]; ring
    rw [hu_eq, hv_eq, optQuarticPoly_def, optQuarticPoly_def]; ring
  have hx6_nn : 0 ≤ 1 - 6 * x := by linarith
  have hy6_nn : 0 ≤ 1 - 6 * y := by linarith
  have hx36_nn : 0 ≤ 1 - 36 * x ^ 2 := by nlinarith
  have hy36_nn : 0 ≤ 1 - 36 * y ^ 2 := by nlinarith
  have hneg : -8 - 30 * (x + y) - 3 * x * (1 - 36 * x ^ 2) - 3 * y * (1 - 36 * y ^ 2) -
      3 * y * (1 - 36 * x ^ 2) - 3 * x * (1 - 36 * y ^ 2) -
      96 * x * (1 - 6 * x) - 96 * y * (1 - 6 * y) -
      48 * x * (1 - 6 * y) - 48 * y * (1 - 6 * x) < 0 := by
    nlinarith [mul_nonneg hx0 hx36_nn, mul_nonneg hy0 hy36_nn, mul_nonneg hy0 hx36_nn,
      mul_nonneg hx0 hy36_nn, mul_nonneg hx0 hx6_nn, mul_nonneg hy0 hy6_nn,
      mul_nonneg hx0 hy6_nn, mul_nonneg hy0 hx6_nn]
  linarith [mul_neg_of_pos_of_neg hxy hneg, hid]

/-- The exact root `uOpt` lies in the open interval $(1 / 3, 1 / 2)$. -/
theorem uOpt_mem_Ioo : uOpt ∈ Set.Ioo (1 / 3 : ℝ) (1 / 2) := by
  let a : ℝ := Real.sqrt (7 / 3)
  let b : ℝ := Real.sqrt ((23 - 5 * Real.sqrt 21) / 6)
  have ha_lo : 61 / 40 < a := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ha_hi : a < 153 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hb_rad : (23 - 5 * Real.sqrt 21) / 6 = (23 - 15 * a) / 6 := by
    rw [← three_mul_sqrt_seven_thirds]; ring
  have hb_lo : 1 / 12 < b := by refine Real.lt_sqrt_of_sq_lt ?_; rw [hb_rad]; linarith
  have hb_hi : b < 1 / 6 := by refine (Real.sqrt_lt' (by norm_num)).mpr ?_; rw [hb_rad]; linarith
  change a - b - 1 ∈ Set.Ioo (1 / 3 : ℝ) (1 / 2)
  exact ⟨by linarith, by linarith⟩

private lemma uOpt_tight_bounds : uOpt ∈ Set.Ioo (0.40702521 : ℝ) 0.40702522 := by
  have hmem : uOpt ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := ⟨uOpt_mem_Ioo.1.le, uOpt_mem_Ioo.2.le⟩
  have hq_lo : 0 < optQuarticPoly 0.40702521 := by rw [optQuarticPoly_def]; norm_num
  have hq_hi : optQuarticPoly 0.40702522 < 0 := by rw [optQuarticPoly_def]; norm_num
  have hanti := optQuarticPoly_strictAntiOn.antitoneOn
  refine ⟨lt_of_not_ge fun h ↦ ?_, lt_of_not_ge fun h ↦ ?_⟩
  · have := hanti hmem (by norm_num) h; rw [optQuarticPoly_uOpt] at this; linarith
  · have := hanti (by norm_num) hmem h; rw [optQuarticPoly_uOpt] at this; linarith

/-- Six-digit numerical bounds on $u_{\mathrm{opt}} = 0.407025\ldots$. -/
theorem uOpt_bounds : uOpt ∈ Set.Ioo (0.407025 : ℝ) 0.407026 :=
  ⟨by linarith [uOpt_tight_bounds.1], by linarith [uOpt_tight_bounds.2]⟩

/-- Six-digit numerical bounds on the peak flux complement estimate
$2 u_{\mathrm{opt}} = 0.814050\ldots$. -/
theorem two_mul_uOpt_bounds : 2 * uOpt ∈ Set.Ioo (0.814050 : ℝ) 0.814051 :=
  ⟨by linarith [uOpt_tight_bounds.1], by linarith [uOpt_tight_bounds.2]⟩

private lemma cubic_taylor_mem_Ioo {f lo hi c₀ c₁ c₂ c₃ M₁ M₂ M₃ : ℝ}
    (hf : f = c₀ + c₁ * (uOpt - 0.40702521) + c₂ * (uOpt - 0.40702521) ^ 2 +
      c₃ * (uOpt - 0.40702521) ^ 3)
    (hc₁ : -M₁ ≤ c₁ ∧ c₁ ≤ M₁) (hc₂ : -M₂ ≤ c₂ ∧ c₂ ≤ M₂) (hc₃ : -M₃ ≤ c₃ ∧ c₃ ≤ M₃)
    (hlo : lo < c₀ - M₁ * 1e-8 - M₂ * (1e-8) ^ 2 - M₃ * (1e-8) ^ 3)
    (hhi : c₀ + M₁ * 1e-8 + M₂ * (1e-8) ^ 2 + M₃ * (1e-8) ^ 3 < hi) :
    f ∈ Set.Ioo lo hi := by
  let t : ℝ := uOpt - 0.40702521
  have ht0 : 0 < t := sub_pos.mpr uOpt_tight_bounds.1
  have ht1 : t < 1e-8 := by dsimp [t]; linarith [uOpt_tight_bounds.2]
  have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ (1e-8 : ℝ) ^ 2 := ⟨sq_nonneg t, by nlinarith⟩
  have ht3 : 0 ≤ t ^ 3 ∧ t ^ 3 ≤ (1e-8 : ℝ) ^ 3 := ⟨by positivity, by nlinarith⟩
  have hb1 : -M₁ * 1e-8 ≤ c₁ * t ∧ c₁ * t ≤ M₁ * 1e-8 := ⟨by nlinarith, by nlinarith⟩
  have hb2 : -M₂ * (1e-8) ^ 2 ≤ c₂ * t ^ 2 ∧ c₂ * t ^ 2 ≤ M₂ * (1e-8) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have hb3 : -M₃ * (1e-8) ^ 3 ≤ c₃ * t ^ 3 ∧ c₃ * t ^ 3 ≤ M₃ * (1e-8) ^ 3 :=
    ⟨by nlinarith, by nlinarith⟩
  change f = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 at hf
  rw [hf]; exact ⟨by linarith, by linarith⟩

/-- Six-digit numerical bounds on $p_{0,\mathrm{opt}} = 0.457987\ldots$. -/
theorem p0Opt_bounds : p0Opt ∈ Set.Ioo (0.457987 : ℝ) 0.457988 := by
  let a : ℝ := 0.40702521
  have hexp : p0Opt = (-(8 : ℝ) / 3 + 49 / 6 * a - a ^ 2 - 1 / 2 * a ^ 3) +
      (49 / 6 - 2 * a - 3 / 2 * a ^ 2) * (uOpt - a) +
      (-1 - 3 / 2 * a) * (uOpt - a) ^ 2 + (-(1 : ℝ) / 2) * (uOpt - a) ^ 3 := by
    rw [p0Opt_def, show uOpt = a + (uOpt - a) by ring]; ring
  exact cubic_taylor_mem_Ioo (M₁ := 8) (M₂ := 2) (M₃ := 1) hexp
    (by dsimp [a]; norm_num) (by dsimp [a]; norm_num) (by norm_num)
    (by dsimp [a]; norm_num) (by dsimp [a]; norm_num)

/-- Six-digit numerical bounds on $p_{1,\mathrm{opt}} = 0.561206\ldots$. -/
theorem p1Opt_bounds : p1Opt ∈ Set.Ioo (0.561206 : ℝ) 0.561207 := by
  let a : ℝ := 0.40702521
  have hexp : p1Opt = (29 / 2 - 51 * a + 75 / 2 * a ^ 2 + 9 * a ^ 3) +
      (-51 + 75 * a + 27 * a ^ 2) * (uOpt - a) +
      (75 / 2 + 27 * a) * (uOpt - a) ^ 2 + (9 : ℝ) * (uOpt - a) ^ 3 := by
    rw [p1Opt_def, show uOpt = a + (uOpt - a) by ring]; ring
  exact cubic_taylor_mem_Ioo (M₁ := 17) (M₂ := 50) (M₃ := 9) hexp
    (by dsimp [a]; norm_num) (by dsimp [a]; norm_num) (by norm_num)
    (by dsimp [a]; norm_num) (by dsimp [a]; norm_num)

/-- Six-digit numerical bounds on $p_{2,\mathrm{opt}} = 0.528838\ldots$. -/
theorem p2Opt_bounds : p2Opt ∈ Set.Ioo (0.528838 : ℝ) 0.528839 := by
  let a : ℝ := 0.40702521
  have hexp : p2Opt = (-(2 : ℝ) / 3 + 34 / 3 * a - 19 * a ^ 2 - 4 * a ^ 3) +
      (34 / 3 - 38 * a - 12 * a ^ 2) * (uOpt - a) +
      (-19 - 12 * a) * (uOpt - a) ^ 2 + (-(4 : ℝ)) * (uOpt - a) ^ 3 := by
    rw [p2Opt_def, show uOpt = a + (uOpt - a) by ring]; ring
  exact cubic_taylor_mem_Ioo (M₁ := 7) (M₂ := 25) (M₃ := 4) hexp
    (by dsimp [a]; norm_num) (by dsimp [a]; norm_num) (by norm_num)
    (by dsimp [a]; norm_num) (by dsimp [a]; norm_num)

/-- All parameters of model $B(\mathit{opt})$ lie in the strict interior $(0, 1)^4$. -/
theorem isInteriorParams_bOpt : IsInteriorParams uOpt p0Opt p1Opt p2Opt := by
  rw [isInteriorParams_def]
  exact ⟨⟨by linarith [uOpt_bounds.1], by linarith [uOpt_bounds.2]⟩,
    ⟨by linarith [p0Opt_bounds.1], by linarith [p0Opt_bounds.2]⟩,
    ⟨by linarith [p1Opt_bounds.1], by linarith [p1Opt_bounds.2]⟩,
    ⟨by linarith [p2Opt_bounds.1], by linarith [p2Opt_bounds.2]⟩⟩

/-- Auxiliary variable $q_0$ evaluates to $1 / 2$ at $B(\mathit{opt})$. -/
theorem auxQ0_bOpt : auxQ0 uOpt p0Opt p1Opt = 1 / 2 := by
  have hid : 6 * (auxQ0 uOpt p0Opt p1Opt - 1 / 2) = 19 * optQuarticPoly uOpt := by
    rw [auxQ0_def, probCompl_def, p0Opt_def, p1Opt_def, optQuarticPoly_def]
    ring
  rw [optQuarticPoly_uOpt, mul_zero] at hid
  linarith

/-- Auxiliary variable $q_1$ evaluates to $1 / 2$ at $B(\mathit{opt})$. -/
theorem auxQ1_bOpt : auxQ1 uOpt p0Opt p2Opt = 1 / 2 := by
  have hid : 6 * (auxQ1 uOpt p0Opt p2Opt - 1 / 2) = 7 * optQuarticPoly uOpt := by
    rw [auxQ1_def, probCompl_def, p0Opt_def, p2Opt_def, optQuarticPoly_def]
    ring
  rw [optQuarticPoly_uOpt, mul_zero] at hid
  linarith

/-- Model $B(\mathit{opt})$ satisfies the time-invariance equation. -/
theorem bOpt_satisfiesTimeInv : SatisfiesTimeInv uOpt p2Opt := by
  have hid : 3 * (uOpt ^ 2 - (probCompl uOpt) ^ 2 * probCompl p2Opt) =
      (5 - 4 * uOpt) * optQuarticPoly uOpt := by
    simp only [probCompl_def, p2Opt_def, optQuarticPoly_def]
    ring
  rw [optQuarticPoly_uOpt, mul_zero] at hid
  rw [satisfiesTimeInv_def]
  linarith

/-- Model $B(\mathit{opt})$ satisfies the total probability equation. -/
theorem bOpt_satisfiesTotalProb : SatisfiesTotalProb uOpt p0Opt p1Opt p2Opt := by
  have hid : 6 * ((probCompl uOpt) ^ 2 * p2Opt + 2 * uOpt * probCompl uOpt * p0Opt +
        uOpt ^ 2 * p1Opt - 1 / 2) = (12 * uOpt + 7) * optQuarticPoly uOpt := by
    simp only [probCompl_def, p0Opt_def, p1Opt_def, p2Opt_def, optQuarticPoly_def]
    ring
  rw [optQuarticPoly_uOpt, mul_zero] at hid
  rw [satisfiesTotalProb_def]
  linarith

/-- Model $B(\mathit{opt})$ satisfies all three linking equations. -/
theorem bOpt_satisfiesLinkingEqs : SatisfiesLinkingEqs uOpt p0Opt p1Opt p2Opt := by
  have hq0 : auxQ0 uOpt p0Opt p1Opt = 1 / 2 := auxQ0_bOpt
  have hq1 : auxQ1 uOpt p0Opt p2Opt = 1 / 2 := auxQ1_bOpt
  have h6a_id : 18 * ((probCompl uOpt) ^ 2 * p2Opt -
        (2 * uOpt ^ 2 * (1 / 2) * probCompl (1 / 2) +
          2 * (probCompl uOpt) ^ 2 * uOpt *
            (p0Opt * p2Opt * (1 / 2) + probCompl p0Opt * p2Opt * probCompl (1 / 2)) +
          (probCompl uOpt) ^ 2 * ((probCompl uOpt) ^ 2 - uOpt ^ 2 * probCompl p1Opt) *
            p2Opt ^ 2)) =
      -optQuarticPoly uOpt * (864 * uOpt ^ 9 + 6624 * uOpt ^ 8 + 126 * uOpt ^ 7 -
        44115 * uOpt ^ 6 + 61224 * uOpt ^ 5 - 29783 * uOpt ^ 4 + 6258 * uOpt ^ 3 -
        1559 * uOpt ^ 2 + 384 * uOpt - 20) := by
    simp only [probCompl_def, p0Opt_def, p1Opt_def, p2Opt_def, optQuarticPoly_def]
    ring
  have h6b_id : 36 * (uOpt * probCompl uOpt * p0Opt -
        (probCompl uOpt * uOpt *
            (probCompl p0Opt * probCompl (1 / 2) * (1 / 2) +
              p0Opt * probCompl (1 / 2) * probCompl (1 / 2)) +
          uOpt * probCompl uOpt * uOpt *
            (p0Opt * p0Opt * (1 / 2) + probCompl p0Opt * p0Opt * probCompl (1 / 2)) +
          uOpt * probCompl uOpt * ((probCompl uOpt) ^ 2 - uOpt ^ 2 * probCompl p1Opt) *
            p0Opt * p2Opt +
          probCompl uOpt * (uOpt ^ 2 * probCompl p1Opt) * probCompl (1 / 2) * p2Opt)) =
      optQuarticPoly uOpt * uOpt * (uOpt - 1) * (216 * uOpt ^ 7 + 1494 * uOpt ^ 6 -
        1845 * uOpt ^ 5 - 17142 * uOpt ^ 4 + 12885 * uOpt ^ 3 - 362 * uOpt ^ 2 +
        240 * uOpt - 169) := by
    simp only [probCompl_def, p0Opt_def, p1Opt_def, p2Opt_def, optQuarticPoly_def]
    ring
  have h6c_id : 72 * (uOpt ^ 2 * p1Opt -
        (uOpt ^ 2 * ((probCompl uOpt) ^ 2 - uOpt ^ 2 * probCompl p1Opt) * p0Opt ^ 2 +
          2 * uOpt * (uOpt ^ 2 * probCompl p1Opt) * p0Opt * probCompl (1 / 2) +
          ((probCompl uOpt) ^ 2 - uOpt ^ 2 * probCompl p1Opt) * probCompl (1 / 2) ^ 2)) =
      -optQuarticPoly uOpt * (54 * uOpt ^ 9 + 225 * uOpt ^ 8 - 1512 * uOpt ^ 7 -
        3210 * uOpt ^ 6 + 15156 * uOpt ^ 5 - 6572 * uOpt ^ 4 - 1358 * uOpt ^ 3 -
        251 * uOpt ^ 2 - 108 * uOpt - 18) := by
    simp only [probCompl_def, p0Opt_def, p1Opt_def, optQuarticPoly_def]
    ring
  rw [optQuarticPoly_uOpt] at h6a_id h6b_id h6c_id
  rw [satisfiesLinkingEqs_def]
  dsimp only
  rw [hq0, hq1]
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### Algebraic elimination certificates and uniqueness in `[0, 1]^4` -/

private def na2 (u : ℝ) : ℝ := 4 * u * (u - 1) ^ 3 * (u ^ 2 + 3 * u - 2)
private def na1 (u : ℝ) : ℝ := 4 * (u - 1) * (u ^ 4 - 6 * u ^ 2 + 5 * u - 1)
private def na0 (u : ℝ) : ℝ := -u ^ 2 * (2 * u - 1)

private def nb3 (u : ℝ) : ℝ := 8 * u * (u - 1) ^ 4
private def nb2 (u : ℝ) : ℝ := -4 * (u - 1) ^ 2 * (u ^ 3 - 2 * u ^ 2 + 4 * u - 1)
private def nb1 (u : ℝ) : ℝ := -2 * (u - 1) * (2 * u ^ 3 - 2 * u ^ 2 + 4 * u - 1)
private def nb0 (u : ℝ) : ℝ := -u ^ 2

private def nc3 (u : ℝ) : ℝ := -16 * u ^ 3 * (u - 1) ^ 3
private def nc2 (u : ℝ) : ℝ := 4 * u ^ 3 * (u - 6) * (u - 1) ^ 2
private def nc1 (u : ℝ) : ℝ := 4 * u * (u - 1) * (u + 1) * (u ^ 2 - 3 * u + 1)
private def nc0 (u : ℝ) : ℝ := (2 * u - 1) * (2 * u ^ 2 - 4 * u + 1)

private def a1_1 (u : ℝ) : ℝ := -4 * (u - 1) * (311 * u ^ 3 + 106 * u ^ 2 - 293 * u + 64)
private def a1_0 (u : ℝ) : ℝ := -280 * u ^ 5 + 548 * u ^ 4 - 981 * u ^ 3 + 91 * u ^ 2 + 310 * u - 64
private def b1_1 (u : ℝ) : ℝ := 8 * u ^ 2 * (u - 1) * (389 * u ^ 2 - 325 * u + 64)
private def b1_0 (u : ℝ) : ℝ :=
  -2 * (280 * u ^ 6 - 128 * u ^ 5 - 1521 * u ^ 4 + 41 * u ^ 3 + 1662 * u ^ 2 - 906 * u + 128)
private def c1_1 (u : ℝ) : ℝ := 4 * (u - 1) ^ 2 * (389 * u ^ 2 - 325 * u + 64)
private def c1_0 (u : ℝ) : ℝ := -280 * u ^ 5 - 292 * u ^ 4 - 177 * u ^ 3 + 207 * u ^ 2 + 45 * u - 15

private def a2_1 (u : ℝ) : ℝ := -2 * (u - 1) * (5704 * u ^ 3 + 161 * u ^ 2 - 6496 * u + 2192)
private def a2_0 (u : ℝ) : ℝ :=
  -2590 * u ^ 5 + 5771 * u ^ 4 - 10269 * u ^ 3 + 3067 * u ^ 2 + 3556 * u - 1096
private def b2_1 (u : ℝ) : ℝ := 4 * u ^ 2 * (u - 1) * (7246 * u ^ 2 - 7772 * u + 2147)
private def b2_0 (u : ℝ) : ℝ :=
  -5180 * u ^ 6 + 3772 * u ^ 5 + 27855 * u ^ 4 - 8440 * u ^ 3 - 32682 * u ^ 2 +
    23862 * u - 4384
private def c2_1 (u : ℝ) : ℝ := 2 * (u - 1) ^ 2 * (7246 * u ^ 2 - 7772 * u + 2147)
private def c2_0 (u : ℝ) : ℝ :=
  -2590 * u ^ 5 - 1999 * u ^ 4 - 726 * u ^ 3 + 2538 * u ^ 2 - 225 * u - 240

private lemma poly_combo_eq {p₀ r₄ r₃ r₂ r₁ r₀ a₂ a₁ a₀ b₃ b₂ b₁ b₀ c₃ c₂ c₁ c₀
    α₁ α₀ β₁ β₀ γ₁ γ₀ : ℝ}
    (h4 : β₁ * b₃ + γ₁ * c₃ = r₄)
    (h3 : α₁ * a₂ + β₁ * b₂ + β₀ * b₃ + γ₁ * c₂ + γ₀ * c₃ = r₃)
    (h2 : α₁ * a₁ + α₀ * a₂ + β₁ * b₁ + β₀ * b₂ + γ₁ * c₁ + γ₀ * c₂ = r₂)
    (h1 : α₁ * a₀ + α₀ * a₁ + β₁ * b₀ + β₀ * b₁ + γ₁ * c₀ + γ₀ * c₁ = r₁)
    (h0 : α₀ * a₀ + β₀ * b₀ + γ₀ * c₀ = r₀) :
    (α₁ * p₀ + α₀) * (a₂ * p₀ ^ 2 + a₁ * p₀ + a₀) +
      (β₁ * p₀ + β₀) * (b₃ * p₀ ^ 3 + b₂ * p₀ ^ 2 + b₁ * p₀ + b₀) +
      (γ₁ * p₀ + γ₀) * (c₃ * p₀ ^ 3 + c₂ * p₀ ^ 2 + c₁ * p₀ + c₀) =
      r₄ * p₀ ^ 4 + r₃ * p₀ ^ 3 + r₂ * p₀ ^ 2 + r₁ * p₀ + r₀ := by
  subst r₄ r₃ r₂ r₁ r₀
  ring

private lemma certA_optQ_identity (u p₀ : ℝ) :
    (a1_1 u * p₀ + a1_0 u) * (na2 u * p₀ ^ 2 + na1 u * p₀ + na0 u) +
      (b1_1 u * p₀ + b1_0 u) * (nb3 u * p₀ ^ 3 + nb2 u * p₀ ^ 2 + nb1 u * p₀ + nb0 u) +
      (c1_1 u * p₀ + c1_0 u) * (nc3 u * p₀ ^ 3 + nc2 u * p₀ ^ 2 + nc1 u * p₀ + nc0 u) =
      15 * (u - 1) * optQuarticPoly u := by
  have hcomb := poly_combo_eq (p₀ := p₀)
    (r₄ := 0) (r₃ := 0) (r₂ := 0) (r₁ := 0) (r₀ := 15 * (u - 1) * optQuarticPoly u)
    (a₂ := na2 u) (a₁ := na1 u) (a₀ := na0 u)
    (b₃ := nb3 u) (b₂ := nb2 u) (b₁ := nb1 u) (b₀ := nb0 u)
    (c₃ := nc3 u) (c₂ := nc2 u) (c₁ := nc1 u) (c₀ := nc0 u)
    (α₁ := a1_1 u) (α₀ := a1_0 u) (β₁ := b1_1 u) (β₀ := b1_0 u) (γ₁ := c1_1 u) (γ₀ := c1_0 u)
    (by dsimp [b1_1, nb3, c1_1, nc3]; ring)
    (by dsimp [a1_1, na2, b1_1, nb2, b1_0, nb3, c1_1, nc2, c1_0, nc3]; ring)
    (by dsimp [a1_1, na1, a1_0, na2, b1_1, nb1, b1_0, nb2, c1_1, nc1, c1_0, nc2]; ring)
    (by dsimp [a1_1, na0, a1_0, na1, b1_1, nb0, b1_0, nb1, c1_1, nc0, c1_0, nc1]; ring)
    (by rw [optQuarticPoly_def]; dsimp [a1_0, na0, b1_0, nb0, c1_0, nc0]; ring)
  linarith

private lemma certA_lin_p0_identity (u p₀ : ℝ) :
    (a2_1 u * p₀ + a2_0 u) * (na2 u * p₀ ^ 2 + na1 u * p₀ + na0 u) +
      (b2_1 u * p₀ + b2_0 u) * (nb3 u * p₀ ^ 3 + nb2 u * p₀ ^ 2 + nb1 u * p₀ + nb0 u) +
      (c2_1 u * p₀ + c2_0 u) * (nc3 u * p₀ ^ 3 + nc2 u * p₀ ^ 2 + nc1 u * p₀ + nc0 u) =
      15 * (u - 1) ^ 2 * (6 * p₀ + 3 * u ^ 3 + 6 * u ^ 2 - 49 * u + 16) := by
  have hcomb := poly_combo_eq (p₀ := p₀)
    (r₄ := 0) (r₃ := 0) (r₂ := 0) (r₁ := 15 * (u - 1) ^ 2 * 6)
    (r₀ := 15 * (u - 1) ^ 2 * (3 * u ^ 3 + 6 * u ^ 2 - 49 * u + 16))
    (a₂ := na2 u) (a₁ := na1 u) (a₀ := na0 u)
    (b₃ := nb3 u) (b₂ := nb2 u) (b₁ := nb1 u) (b₀ := nb0 u)
    (c₃ := nc3 u) (c₂ := nc2 u) (c₁ := nc1 u) (c₀ := nc0 u)
    (α₁ := a2_1 u) (α₀ := a2_0 u) (β₁ := b2_1 u) (β₀ := b2_0 u) (γ₁ := c2_1 u) (γ₀ := c2_0 u)
    (by dsimp [b2_1, nb3, c2_1, nc3]; ring)
    (by dsimp [a2_1, na2, b2_1, nb2, b2_0, nb3, c2_1, nc2, c2_0, nc3]; ring)
    (by dsimp [a2_1, na1, a2_0, na2, b2_1, nb1, b2_0, nb2, c2_1, nc1, c2_0, nc2]; ring)
    (by dsimp [a2_1, na0, a2_0, na1, b2_1, nb0, b2_0, nb1, c2_1, nc0, c2_0, nc1]; ring)
    (by dsimp [a2_0, na0, b2_0, nb0, c2_0, nc0]; ring)
  linarith

private lemma p0Poly_neg_on_Ioc {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 1 / 3) :
    0 < 3 * u ^ 3 + 6 * u ^ 2 - 49 * u + 16 := by
  have hid : (1 / 3 : ℝ) * (3 * u ^ 3 + 6 * u ^ 2 - 49 * u + 16) =
      144 * (1 / 3 - u) ^ 3 + 285 * (1 / 3 - u) ^ 2 * u +
        144 * (1 / 3 - u) * u ^ 2 + 4 * u ^ 3 := by ring
  have h13 : 0 ≤ 1 / 3 - u := sub_nonneg.mpr hu3
  have hpos : 0 < 144 * (1 / 3 - u) ^ 3 + 285 * (1 / 3 - u) ^ 2 * u +
      144 * (1 / 3 - u) * u ^ 2 + 4 * u ^ 3 := by
    by_cases h6 : u ≤ 1 / 6
    · have h16 : 0 < 1 / 3 - u := by linarith
      nlinarith [mul_nonneg (sq_nonneg (1 / 3 - u)) hu0, mul_nonneg h13 (sq_nonneg u),
        pow_pos h16 3, pow_nonneg hu0 3]
    · have hu_pos : 0 < u := by linarith
      nlinarith [mul_nonneg (sq_nonneg (1 / 3 - u)) hu0, mul_nonneg h13 (sq_nonneg u),
        pow_nonneg h13 3, pow_pos hu_pos 3]
  linarith

private lemma na_nb_nc_eq_zero {u p₀ p₁ p₂ : ℝ} (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hBI : SatisfiesTimeInv u p₂) (hBT : SatisfiesTotalProb u p₀ p₁ p₂)
    (hBS : SatisfiesLinkingEqs u p₀ p₁ p₂) :
    (na2 u * p₀ ^ 2 + na1 u * p₀ + na0 u = 0) ∧
      (nb3 u * p₀ ^ 3 + nb2 u * p₀ ^ 2 + nb1 u * p₀ + nb0 u = 0) ∧
      (nc3 u * p₀ ^ 3 + nc2 u * p₀ ^ 2 + nc1 u * p₀ + nc0 u = 0) := by
  have hU : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  rw [satisfiesTimeInv_def, probCompl_def, probCompl_def] at hBI
  rw [satisfiesTotalProb_def, probCompl_def] at hBT
  have hp2 : p₂ = (1 - 2 * u) / (1 - u) ^ 2 := by field_simp; linarith
  have hp1 : p₁ = (2 * u - 1 / 2 - 2 * u * (1 - u) * p₀) / u ^ 2 := by
    have hp2' : (1 - u) ^ 2 * p₂ = 1 - 2 * u := by linarith
    field_simp
    linarith
  rw [satisfiesLinkingEqs_def] at hBS
  rcases hBS with ⟨h6a, h6b, h6c⟩
  simp only [auxQ0_def, auxQ1_def, probCompl_def] at h6a h6b h6c
  have hna_eq : 2 * (1 - u) ^ 2 *
      ((1 - u) ^ 2 * p₂ -
        (2 * u ^ 2 * ((1 - u) * p₀ + u * p₁) * (1 - ((1 - u) * p₀ + u * p₁)) +
          2 * (1 - u) ^ 2 * u *
            (p₀ * p₂ * ((1 - u) * p₀ + u * p₁) +
              (1 - p₀) * p₂ * (1 - ((1 - u) * p₀ + u * p₁))) +
          (1 - u) ^ 2 * ((1 - u) ^ 2 - u ^ 2 * (1 - p₁)) * p₂ ^ 2)) =
      na2 u * p₀ ^ 2 + na1 u * p₀ + na0 u := by
    rw [hp2, hp1]; dsimp [na2, na1, na0]; field_simp; ring
  have hnb_eq : 2 * (1 - u) ^ 2 *
      (u * (1 - u) * p₀ -
        ((1 - u) * u *
            ((1 - p₀) * (1 - ((1 - u) * p₂ + u * p₀)) * ((1 - u) * p₀ + u * p₁) +
              p₀ * (1 - ((1 - u) * p₂ + u * p₀)) * (1 - ((1 - u) * p₀ + u * p₁))) +
          u * (1 - u) * u *
            (p₀ * p₀ * ((1 - u) * p₀ + u * p₁) +
              (1 - p₀) * p₀ * (1 - ((1 - u) * p₀ + u * p₁))) +
          u * (1 - u) * ((1 - u) ^ 2 - u ^ 2 * (1 - p₁)) * p₀ * p₂ +
          (1 - u) * (u ^ 2 * (1 - p₁)) * (1 - ((1 - u) * p₂ + u * p₀)) * p₂)) =
      u * (nb3 u * p₀ ^ 3 + nb2 u * p₀ ^ 2 + nb1 u * p₀ + nb0 u) := by
    rw [hp2, hp1]; dsimp [nb3, nb2, nb1, nb0]; field_simp; ring
  have hnc_eq : 2 * (1 - u) ^ 2 *
      (u ^ 2 * p₁ -
        (u ^ 2 * ((1 - u) ^ 2 - u ^ 2 * (1 - p₁)) * p₀ ^ 2 +
          2 * u * (u ^ 2 * (1 - p₁)) * p₀ * (1 - ((1 - u) * p₂ + u * p₀)) +
          ((1 - u) ^ 2 - u ^ 2 * (1 - p₁)) * (1 - ((1 - u) * p₂ + u * p₀)) ^ 2)) =
      nc3 u * p₀ ^ 3 + nc2 u * p₀ ^ 2 + nc1 u * p₀ + nc0 u := by
    rw [hp2, hp1]; dsimp [nc3, nc2, nc1, nc0]; field_simp; ring
  have hna0 : na2 u * p₀ ^ 2 + na1 u * p₀ + na0 u = 0 := by rw [← hna_eq, h6a]; ring
  have hnb0_u : u * (nb3 u * p₀ ^ 3 + nb2 u * p₀ ^ 2 + nb1 u * p₀ + nb0 u) = 0 := by
    rw [← hnb_eq, h6b]; ring
  have hnb0 : nb3 u * p₀ ^ 3 + nb2 u * p₀ ^ 2 + nb1 u * p₀ + nb0 u = 0 :=
    (mul_eq_zero.mp hnb0_u).resolve_left hu0
  have hnc0 : nc3 u * p₀ ^ 3 + nc2 u * p₀ ^ 2 + nc1 u * p₀ + nc0 u = 0 := by
    rw [← hnc_eq, h6c]; ring
  exact ⟨hna0, hnb0, hnc0⟩

/-- **Uniqueness theorem**: $(u_{\mathrm{opt}}, p_{0,\mathrm{opt}}, p_{1,\mathrm{opt}},
p_{2,\mathrm{opt}})$ is the unique admissible solution in $[0, 1]^4$ of `SatisfiesTimeInv`,
`SatisfiesTotalProb`, and `SatisfiesLinkingEqs`. -/
theorem unique_admissible_solution {u p₀ p₁ p₂ : ℝ} (hadm : IsAdmissibleParams u p₀ p₁ p₂)
    (hBI : SatisfiesTimeInv u p₂) (hBT : SatisfiesTotalProb u p₀ p₁ p₂)
    (hBS : SatisfiesLinkingEqs u p₀ p₁ p₂) :
    u = uOpt ∧ p₀ = p0Opt ∧ p₁ = p1Opt ∧ p₂ = p2Opt := by
  have hu_le : u ≤ 1 / 2 := hBI.le_half hadm
  rw [isAdmissibleParams_def] at hadm
  have hu0 : u ≠ 0 := by
    intro h0
    rw [satisfiesTimeInv_def, h0] at hBI
    rw [satisfiesTotalProb_def, h0] at hBT
    simp only [probCompl_def] at hBI hBT
    linarith
  have hu_pos : 0 < u := lt_of_le_of_ne hadm.1.1 hu0.symm
  have hu_half : u ≠ 1 / 2 := by
    intro hh
    rw [satisfiesTimeInv_def, hh] at hBI
    simp only [probCompl_def] at hBI
    have hp2 : p₂ = 0 := by linarith
    rw [satisfiesTotalProb_def, hh, hp2] at hBT
    simp only [probCompl_def] at hBT
    have hsum : 2 * p₀ + p₁ = 2 := by linarith
    rw [satisfiesLinkingEqs_def] at hBS
    rcases hBS with ⟨h6a, h6b, _⟩
    simp only [auxQ0_def, auxQ1_def, probCompl_def, hh, hp2] at h6a h6b
    have hq0_sq : (1 / 2 * p₀ + 1 / 2 * p₁) * (1 - (1 / 2 * p₀ + 1 / 2 * p₁)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hq0_sq with hq0 | hq0
    · linarith [hadm.2.1.1, hadm.2.2.1.1]
    · have hp0 : p₀ = 1 := by linarith [hadm.2.1.2, hadm.2.2.1.2]
      have hp1 : p₁ = 1 := by linarith [hadm.2.1.2, hadm.2.2.1.2]
      rw [hp0, hp1] at h6b
      linarith
  have hu_lt : u < 1 / 2 := lt_of_le_of_ne hu_le hu_half
  have hu1 : u ≠ 1 := by linarith
  obtain ⟨hna0, hnb0, hnc0⟩ := na_nb_nc_eq_zero hu0 hu1 hBI hBT hBS
  have hQ0_mul := certA_optQ_identity u p₀
  rw [hna0, hnb0, hnc0, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hQ0_mul
  have hQ0 : optQuarticPoly u = 0 := by
    have hmul : 15 * (u - 1) ≠ 0 := by intro h; linarith
    exact (mul_eq_zero.mp hQ0_mul.symm).resolve_left hmul
  have hlin_mul := certA_lin_p0_identity u p₀
  rw [hna0, hnb0, hnc0, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hlin_mul
  have hlin : 6 * p₀ + 3 * u ^ 3 + 6 * u ^ 2 - 49 * u + 16 = 0 := by
    have hmul : 15 * (u - 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith))
    exact (mul_eq_zero.mp hlin_mul.symm).resolve_left hmul
  have hu_gt_third : 1 / 3 < u := by
    by_contra hle; push Not at hle
    have hpos := p0Poly_neg_on_Ioc hu_pos.le hle
    linarith [hadm.2.1.1]
  have hu_mem : u ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := ⟨hu_gt_third.le, hu_le⟩
  have huOpt_mem : uOpt ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) :=
    ⟨uOpt_mem_Ioo.1.le, uOpt_mem_Ioo.2.le⟩
  have hu_eq : u = uOpt :=
    optQuarticPoly_strictAntiOn.injOn hu_mem huOpt_mem (by rw [hQ0, optQuarticPoly_uOpt])
  have hp0_eq : p₀ = p0Opt := by rw [p0Opt_def, ← hu_eq]; linarith
  have hp2_eq : p₂ = p2Opt := by
    have hBI' := bOpt_satisfiesTimeInv
    rw [satisfiesTimeInv_def, ← hu_eq] at hBI'
    rw [satisfiesTimeInv_def] at hBI
    simp only [probCompl_def] at hBI hBI'
    have hsub : (1 - u) ^ 2 * (p₂ - p2Opt) = 0 := by linarith
    have hU2 : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    linarith [(mul_eq_zero.mp hsub).resolve_left hU2]
  have hp1_eq : p₁ = p1Opt := by
    have hBT' := bOpt_satisfiesTotalProb
    rw [satisfiesTotalProb_def, ← hu_eq, ← hp0_eq, ← hp2_eq] at hBT'
    rw [satisfiesTotalProb_def] at hBT
    simp only [probCompl_def] at hBT hBT'
    have hsub : u ^ 2 * (p₁ - p1Opt) = 0 := by linarith
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
    linarith [(mul_eq_zero.mp hsub).resolve_left hu2]
  exact ⟨hu_eq, hp0_eq, hp1_eq, hp2_eq⟩

end Papers.arxiv_2212_01582
