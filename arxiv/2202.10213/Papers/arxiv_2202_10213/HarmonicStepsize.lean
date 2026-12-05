module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   Natasa Krejic, "A harmonic framework for stepsize selection in gradient methods",
   arXiv:2202.10213, https://arxiv.org/abs/2202.10213. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10213.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.Basic

/-!
# Properties and Target Sensitivity of Quadratic TBB Stepsizes

This module formalizes Sections 3.1 and 3.2 of Ferrandi, Hochstenbach, and Krejić
(`arXiv:2202.10213`):

- **Equation (5) (`aratio`)**: Ratio identities `α^{BB1} / α^{BB2} = β^{BB2} / β^{BB1} = cos² θ`
  for the angle `θ` between `s` and `A s`.
- **Proposition 1 (`prop:beta`)**: Pole characterization, Möbius transformations in terms of
  `α^{BB1}, α^{BB2}` and `β^{BB1}, β^{BB2}`, strict antitonicity on `(-∞, α^{BB2})` and
  `(α^{BB2}, ∞)`, limits `lim_{τ → ±∞} β(τ) = β^{BB1}`, spectral and sign interval bounds for
  `τ < 0`, `0 < τ < λ₁`, and `τ > λₙ`, and bijectivity `ℝ \ {α^{BB2}} → ℝ \ {β^{BB1}}` (and
  extended bijection `Option ℝ \ {some α^{BB2}} → ℝ`).
- **Unlabelled Proposition on `α(τ)`**: Pole characterization `τ ≠ α^{BB1}`, Möbius forms,
  strict monotonicity on `(-∞, α^{BB1})` and `(α^{BB1}, ∞)`, and limits
  `lim_{τ → ±∞} α(τ) = α^{BB1}`.
- **Section 3.2 (Target sensitivity)**: First-order expansions and `O(τ²)` / `O(τ⁻²)` remainders
  for `(β(τ) - β^{BB2}) / β^{BB2}` near `τ = 0` (with `(β^{BB1} - β^{BB2}) / β^{BB2} = tan² θ`)
  and for `(β(τ) - β^{BB1}) / β^{BB1}` as `τ → ±∞`.
-/

public section

open Filter Set Topology Asymptotics
open scoped InnerProductSpace Real

namespace Papers.arxiv_2202_10213

section AngleRatios

variable {n : ℕ}

/-- Ratio of quadratic BB1 and BB2 inverse stepsizes equals `cos² θ`, where `θ` is the angle
between `s` and `A s` (Section 3.1, Eq. (5)). -/
theorem quadBB1InvStep_div_quadBB2InvStep {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    quadBB1InvStep A s / quadBB2InvStep A s =
      Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2 := by
  have hsAs : 0 < ⟪s, matOp A s⟫_ℝ := (matOp_isSPD hA).inner_pos hs
  have hAs_ne : matOp A s ≠ 0 := fun h0 ↦ by simp [h0] at hsAs
  exact bb1InvStep_div_bb2InvStep_eq_cos_sq hs hAs_ne hsAs.ne'

/-- Ratio of quadratic BB2 and BB1 stepsizes equals `cos² θ`, where `θ` is the angle between `s`
and `A s` (Section 3.1, Eq. (5)). -/
theorem quadBB2Step_div_quadBB1Step {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    quadBB2Step A s / quadBB1Step A s =
      Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2 := by
  have hsAs : 0 < ⟪s, matOp A s⟫_ℝ := (matOp_isSPD hA).inner_pos hs
  have hAs_ne : matOp A s ≠ 0 := fun h0 ↦ by simp [h0] at hsAs
  exact bb2Step_div_bb1Step_eq_cos_sq hs hAs_ne hsAs.ne'

end AngleRatios

section QuadraticTBBStep

variable {n : ℕ}

private theorem quadBB1Step_mul_quadBB1InvStep {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    quadBB1Step A s * quadBB1InvStep A s = 1 :=
  bb1Step_mul_bb1InvStep (hs.inner_ne_zero hA) (real_inner_self_pos.mpr hs.ne_zero).ne'

private theorem quadBB2Step_mul_quadBB2InvStep {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    quadBB2Step A s * quadBB2InvStep A s = 1 :=
  bb2Step_mul_bb2InvStep (hs.inner_ne_zero hA) (real_inner_self_pos.mpr hs.map_ne_zero).ne'

/-- The denominator `⟪A s, (A - τ I) s⟫` of `β_A(s, τ)` is nonzero if and only if
`τ ≠ α^{BB2}_A(s)` (Section 3.1, Proposition 1). -/
theorem quadTBBStep_denom_ne_zero_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) (τ : ℝ) :
    ⟪matOp A s, matOp A s - τ • s⟫_ℝ ≠ 0 ↔ τ ≠ quadBB2InvStep A s := by
  have hsAs : ⟪s, matOp A s⟫_ℝ ≠ 0 := hs.inner_ne_zero hA
  have hcomm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_right, inner_smul_right, hcomm, quadBB2InvStep_def,
    ne_eq, ne_eq, sub_eq_zero, eq_div_iff hsAs]
  exact not_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Möbius representation of `β_A(s, τ)` in terms of `β^{BB1}`, `α^{BB1}`, and `α^{BB2}`:
`β(τ) = β^{BB1} (τ - α^{BB1}) / (τ - α^{BB2})` for `τ ≠ α^{BB2}` (Proposition 1(ii)). -/
theorem quadTBBStep_eq_mobius_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ}
    (hτ : τ ≠ quadBB2InvStep A s) :
    quadTBBStep A s τ =
      quadBB1Step A s * ((τ - quadBB1InvStep A s) / (τ - quadBB2InvStep A s)) := by
  have hcomm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  have hden1 : ⟪matOp A s, matOp A s⟫_ℝ - τ * ⟪s, matOp A s⟫_ℝ ≠ 0 := by
    have h := (quadTBBStep_denom_ne_zero_iff hA hs τ).mpr hτ
    rwa [inner_sub_right, inner_smul_right, hcomm] at h
  have hden2 : τ - ⟪matOp A s, matOp A s⟫_ℝ / ⟪s, matOp A s⟫_ℝ ≠ 0 := by
    simpa [quadBB2InvStep_def] using sub_ne_zero.mpr hτ
  rw [quadTBBStep_eq_shifted_quad, quadBB1Step_def, quadBB1InvStep_def, quadBB2InvStep_def,
    hcomm, ← mul_div_assoc, div_eq_div_iff hden1 hden2]
  have ha : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.ne_zero).ne'
  have hb : ⟪s, matOp A s⟫_ℝ ≠ 0 := hs.inner_ne_zero hA
  field_simp [ha, hb]
  ring

/-- Möbius representation of `β_A(s, τ)` in terms of `β^{BB1}` and `β^{BB2}`:
`β(τ) = β^{BB2} (β^{BB1} τ - 1) / (β^{BB2} τ - 1)` for `τ ≠ α^{BB2}` (Proposition 1(ii)). -/
theorem quadTBBStep_eq_mobius_step {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ}
    (hτ : τ ≠ quadBB2InvStep A s) :
    quadTBBStep A s τ =
      quadBB2Step A s * ((quadBB1Step A s * τ - 1) / (quadBB2Step A s * τ - 1)) := by
  have hcomm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  have ha : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.ne_zero).ne'
  have hb : ⟪s, matOp A s⟫_ℝ ≠ 0 := hs.inner_ne_zero hA
  have hc : ⟪matOp A s, matOp A s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.map_ne_zero).ne'
  have hden1 : ⟪matOp A s, matOp A s⟫_ℝ - τ * ⟪s, matOp A s⟫_ℝ ≠ 0 := by
    have h := (quadTBBStep_denom_ne_zero_iff hA hs τ).mpr hτ
    rwa [inner_sub_right, inner_smul_right, hcomm] at h
  have hden2 : ⟪s, matOp A s⟫_ℝ / ⟪matOp A s, matOp A s⟫_ℝ * τ - 1 ≠ 0 := by
    intro hzero
    apply hden1
    have heq : ⟪s, matOp A s⟫_ℝ / ⟪matOp A s, matOp A s⟫_ℝ * τ = 1 := sub_eq_zero.mp hzero
    have heq2 : ⟪s, matOp A s⟫_ℝ * τ = ⟪matOp A s, matOp A s⟫_ℝ := by
      calc
        ⟪s, matOp A s⟫_ℝ * τ =
            (⟪s, matOp A s⟫_ℝ / ⟪matOp A s, matOp A s⟫_ℝ * τ) *
              ⟪matOp A s, matOp A s⟫_ℝ := by field_simp [hc]
        _ = 1 * ⟪matOp A s, matOp A s⟫_ℝ := by rw [heq]
        _ = ⟪matOp A s, matOp A s⟫_ℝ := one_mul _
    linarith
  rw [quadTBBStep_eq_shifted_quad, quadBB1Step_def, quadBB2Step_def,
    hcomm, ← mul_div_assoc, div_eq_div_iff hden1 hden2]
  field_simp [ha, hb, hc]
  ring

private theorem quadTBBStep_eq_add_div {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ}
    (hτ : τ ≠ quadBB2InvStep A s) :
    quadTBBStep A s τ =
      quadBB1Step A s +
        quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ - quadBB2InvStep A s) := by
  have hden : τ - quadBB2InvStep A s ≠ 0 := sub_ne_zero.mpr hτ
  rw [quadTBBStep_eq_mobius_inv hA hs hτ]
  field_simp [hden]
  ring

private theorem quadTBBStep_residue_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    0 < quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) :=
  mul_pos (hs.quadBB1Step_pos hA) (sub_pos.mpr (hs.quadBB1InvStep_lt_quadBB2InvStep hA))

/-- `β_A(s, ·)` is strictly decreasing on `(-∞, α^{BB2}_A(s))` (Proposition 1(i)). -/
theorem quadTBBStep_strictAntiOn_Iio {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    StrictAntiOn (quadTBBStep A s) (Set.Iio (quadBB2InvStep A s)) := by
  intro τ₁ h₁ τ₂ h₂ hlt
  rw [quadTBBStep_eq_add_div hA hs (ne_of_lt h₁), quadTBBStep_eq_add_div hA hs (ne_of_lt h₂)]
  have hC := quadTBBStep_residue_pos hA hs
  have hd1 : τ₁ - quadBB2InvStep A s < 0 := sub_neg.mpr h₁
  have hd2 : τ₂ - quadBB2InvStep A s < 0 := sub_neg.mpr h₂
  have hdiv :
      quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) / (τ₂ - quadBB2InvStep A s) <
        quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ₁ - quadBB2InvStep A s) := by
    rw [← neg_lt_neg_iff, ← div_neg, ← div_neg,
      div_lt_div_iff_of_pos_left hC (neg_pos.mpr hd1) (neg_pos.mpr hd2)]
    linarith
  linarith

/-- `β_A(s, ·)` is strictly decreasing on `(α^{BB2}_A(s), ∞)` (Proposition 1(i)). -/
theorem quadTBBStep_strictAntiOn_Ioi {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    StrictAntiOn (quadTBBStep A s) (Set.Ioi (quadBB2InvStep A s)) := by
  intro τ₁ h₁ τ₂ h₂ hlt
  rw [quadTBBStep_eq_add_div hA hs (ne_of_gt h₁), quadTBBStep_eq_add_div hA hs (ne_of_gt h₂)]
  have hC := quadTBBStep_residue_pos hA hs
  have hd1 : 0 < τ₁ - quadBB2InvStep A s := sub_pos.mpr h₁
  have hd2 : 0 < τ₂ - quadBB2InvStep A s := sub_pos.mpr h₂
  have hdiv :
      quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) / (τ₂ - quadBB2InvStep A s) <
        quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ₁ - quadBB2InvStep A s) := by
    rw [div_lt_div_iff_of_pos_left hC hd2 hd1]
    linarith
  linarith

/-- `lim_{τ → +∞} β_A(s, τ) = β^{BB1}_A(s)` (Proposition 1(iii)). -/
theorem tendsto_quadTBBStep_atTop {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    Tendsto (quadTBBStep A s) atTop (nhds (quadBB1Step A s)) := by
  have hev :
      (fun τ ↦
        quadBB1Step A s +
          quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB2InvStep A s)) =ᶠ[atTop]
        quadTBBStep A s := by
    filter_upwards [eventually_gt_atTop (quadBB2InvStep A s)] with τ hτ
    exact (quadTBBStep_eq_add_div hA hs (ne_of_gt hτ)).symm
  refine Tendsto.congr' hev ?_
  have hsub : Tendsto (fun τ : ℝ ↦ τ - quadBB2InvStep A s) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-quadBB2InvStep A s) tendsto_id
  have hdiv :
      Tendsto
        (fun τ : ℝ ↦
          quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB2InvStep A s))
        atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsub
  simpa using tendsto_const_nhds.add hdiv

/-- `lim_{τ → -∞} β_A(s, τ) = β^{BB1}_A(s)` (Proposition 1(iii)). -/
theorem tendsto_quadTBBStep_atBot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    Tendsto (quadTBBStep A s) atBot (nhds (quadBB1Step A s)) := by
  have hev :
      (fun τ ↦
        quadBB1Step A s +
          quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB2InvStep A s)) =ᶠ[atBot]
        quadTBBStep A s := by
    filter_upwards [eventually_lt_atBot (quadBB2InvStep A s)] with τ hτ
    exact (quadTBBStep_eq_add_div hA hs (ne_of_lt hτ)).symm
  refine Tendsto.congr' hev ?_
  have hsub : Tendsto (fun τ : ℝ ↦ τ - quadBB2InvStep A s) atBot atBot :=
    tendsto_atBot_add_const_right atBot (-quadBB2InvStep A s) tendsto_id
  have hdiv :
      Tendsto
        (fun τ : ℝ ↦
          quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB2InvStep A s))
        atBot (nhds 0) :=
    tendsto_const_nhds.div_atBot hsub
  simpa using tendsto_const_nhds.add hdiv

/-- For `τ < 0`, `β^{BB2}_A(s) < β_A(s, τ) < β^{BB1}_A(s)` (Proposition 1(iv)). -/
theorem quadTBBStep_bounds_of_neg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ} (hτ : τ < 0) :
    quadBB2Step A s < quadTBBStep A s τ ∧ quadTBBStep A s τ < quadBB1Step A s := by
  have ha2 : 0 < quadBB2InvStep A s := hs.quadBB2InvStep_pos hA
  have hτ_lt : τ < quadBB2InvStep A s := lt_trans hτ ha2
  refine ⟨?_, ?_⟩
  · simpa [quadTBBStep_zero] using quadTBBStep_strictAntiOn_Iio hA hs hτ_lt ha2 hτ
  · rw [quadTBBStep_eq_add_div hA hs (ne_of_lt hτ_lt)]
    have hneg :
        quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ - quadBB2InvStep A s) < 0 :=
      div_neg_of_pos_of_neg (quadTBBStep_residue_pos hA hs) (sub_neg.mpr hτ_lt)
    linarith

/-- For `0 < τ < λ₁`, `((1 - β^{BB1} λ₁) / (1 - β^{BB2} λ₁)) β^{BB2} < β(τ) < β^{BB2}` and the
prefactor is strictly positive (Proposition 1(v)). -/
theorem quadTBBStep_bounds_of_Ioo_zero_lambdaMin {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < lambdaMin hA) :
    0 < (1 - quadBB1Step A s * lambdaMin hA) / (1 - quadBB2Step A s * lambdaMin hA) ∧
      ((1 - quadBB1Step A s * lambdaMin hA) / (1 - quadBB2Step A s * lambdaMin hA)) *
          quadBB2Step A s < quadTBBStep A s τ ∧
      quadTBBStep A s τ < quadBB2Step A s := by
  have hl1_lt_a1 : lambdaMin hA < quadBB1InvStep A s := hs.lambdaMin_lt_quadBB1InvStep hA
  have hl1_lt_a2 : lambdaMin hA < quadBB2InvStep A s := hs.lambdaMin_lt_quadBB2InvStep hA
  have ha2_pos : 0 < quadBB2InvStep A s := hs.quadBB2InvStep_pos hA
  have hτ_lt_a2 : τ < quadBB2InvStep A s := lt_trans hτ1 hl1_lt_a2
  have h1 : 0 < 1 - quadBB1Step A s * lambdaMin hA := by
    have hmul := mul_lt_mul_of_pos_left hl1_lt_a1 (hs.quadBB1Step_pos hA)
    rw [quadBB1Step_mul_quadBB1InvStep hA hs] at hmul
    linarith
  have h2 : 0 < 1 - quadBB2Step A s * lambdaMin hA := by
    have hmul := mul_lt_mul_of_pos_left hl1_lt_a2 (hs.quadBB2Step_pos hA)
    rw [quadBB2Step_mul_quadBB2InvStep hA hs] at hmul
    linarith
  refine ⟨div_pos h1 h2, ?_, ?_⟩
  · have hstep := quadTBBStep_strictAntiOn_Iio hA hs hτ_lt_a2 hl1_lt_a2 hτ1
    rw [quadTBBStep_eq_mobius_step hA hs (ne_of_lt hl1_lt_a2)] at hstep
    have heq :
        quadBB2Step A s *
            ((quadBB1Step A s * lambdaMin hA - 1) / (quadBB2Step A s * lambdaMin hA - 1)) =
          ((1 - quadBB1Step A s * lambdaMin hA) / (1 - quadBB2Step A s * lambdaMin hA)) *
            quadBB2Step A s := by
      have hd1 : quadBB2Step A s * lambdaMin hA - 1 ≠ 0 := by linarith
      have hd2 : 1 - quadBB2Step A s * lambdaMin hA ≠ 0 := by linarith
      field_simp [hd1, hd2]
      ring
    rwa [heq] at hstep
  · simpa [quadTBBStep_zero] using quadTBBStep_strictAntiOn_Iio hA hs ha2_pos hτ_lt_a2 hτ0

/-- For `τ > λₙ`, `β^{BB1} < β(τ) < ((λₙ - α^{BB1}) / (λₙ - α^{BB2})) β^{BB1}`
(Proposition 1(vi)). -/
theorem quadTBBStep_bounds_of_gt_lambdaMax {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s)
    {τ : ℝ} (hτ : lambdaMax hA < τ) :
    quadBB1Step A s < quadTBBStep A s τ ∧
      quadTBBStep A s τ <
        ((lambdaMax hA - quadBB1InvStep A s) / (lambdaMax hA - quadBB2InvStep A s)) *
          quadBB1Step A s := by
  have ha2_lt_ln : quadBB2InvStep A s < lambdaMax hA := hs.quadBB2InvStep_lt_lambdaMax hA
  have ha2_lt_τ : quadBB2InvStep A s < τ := lt_trans ha2_lt_ln hτ
  refine ⟨?_, ?_⟩
  · rw [quadTBBStep_eq_add_div hA hs (ne_of_gt ha2_lt_τ)]
    have hpos :
        0 <
          quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB2InvStep A s) :=
      div_pos (quadTBBStep_residue_pos hA hs) (sub_pos.mpr ha2_lt_τ)
    linarith
  · have hstep := quadTBBStep_strictAntiOn_Ioi hA hs ha2_lt_ln ha2_lt_τ hτ
    rw [quadTBBStep_eq_mobius_inv hA hs (ne_of_gt ha2_lt_ln), mul_comm] at hstep
    exact hstep

private noncomputable def quadTBBStepInv (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  quadBB1InvStep A s * ((quadBB2InvStep A s * t - 1) / (quadBB1InvStep A s * t - 1))

private theorem quadTBBStepInv_denom_ne_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {t : ℝ}
    (ht : t ≠ quadBB1Step A s) :
    quadBB1InvStep A s * t - 1 ≠ 0 := by
  intro hzero
  apply ht
  have hmul : quadBB1InvStep A s * t = quadBB1InvStep A s * quadBB1Step A s := by
    rw [mul_comm (quadBB1InvStep A s) (quadBB1Step A s),
      quadBB1Step_mul_quadBB1InvStep hA hs]
    linarith
  exact mul_left_cancel₀ (hs.quadBB1InvStep_pos hA).ne' hmul

private theorem quadTBBStepInv_eq_add_div {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {t : ℝ}
    (ht : t ≠ quadBB1Step A s) :
    quadTBBStepInv A s t =
      quadBB2InvStep A s +
        (quadBB2InvStep A s - quadBB1InvStep A s) / (quadBB1InvStep A s * t - 1) := by
  have hden := quadTBBStepInv_denom_ne_zero hA hs ht
  rw [quadTBBStepInv]
  field_simp [hden]
  ring

/-- Left-inverse formula for `β_A(s, ·)` on `ℝ \ {α^{BB2}_A(s)}` (Proposition 1(vii)). -/
theorem quadTBBStep_left_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ}
    (hτ : τ ≠ quadBB2InvStep A s) :
    quadBB1InvStep A s *
        ((quadBB2InvStep A s * quadTBBStep A s τ - 1) /
          (quadBB1InvStep A s * quadTBBStep A s τ - 1)) = τ := by
  have hC_ne : quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) ≠ 0 :=
    (quadTBBStep_residue_pos hA hs).ne'
  have hden : τ - quadBB2InvStep A s ≠ 0 := sub_ne_zero.mpr hτ
  have ht_ne : quadTBBStep A s τ ≠ quadBB1Step A s := by
    rw [quadTBBStep_eq_add_div hA hs hτ]
    intro heq
    exact div_ne_zero hC_ne hden (by linarith)
  change quadTBBStepInv A s (quadTBBStep A s τ) = τ
  rw [quadTBBStepInv_eq_add_div hA hs ht_ne, quadTBBStep_eq_add_div hA hs hτ]
  have hprod : quadBB1InvStep A s * quadBB1Step A s = 1 := by
    rw [mul_comm]
    exact quadBB1Step_mul_quadBB1InvStep hA hs
  have hlin :
      quadBB1InvStep A s *
          (quadBB1Step A s +
            quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
              (τ - quadBB2InvStep A s)) -
        1 =
        (quadBB2InvStep A s - quadBB1InvStep A s) / (τ - quadBB2InvStep A s) := by
    calc
      quadBB1InvStep A s *
            (quadBB1Step A s +
              quadBB1Step A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
                (τ - quadBB2InvStep A s)) -
          1
          = (quadBB1InvStep A s * quadBB1Step A s - 1) +
              (quadBB1InvStep A s * quadBB1Step A s) *
                (quadBB2InvStep A s - quadBB1InvStep A s) / (τ - quadBB2InvStep A s) := by
            ring
      _ = (quadBB2InvStep A s - quadBB1InvStep A s) / (τ - quadBB2InvStep A s) := by
            rw [hprod]
            ring
  have hdiff_ne : quadBB2InvStep A s - quadBB1InvStep A s ≠ 0 :=
    (sub_pos.mpr (hs.quadBB1InvStep_lt_quadBB2InvStep hA)).ne'
  rw [hlin, div_div_eq_mul_div, mul_div_cancel_left₀ _ hdiff_ne]
  ring

/-- Right-inverse formula for `β_A(s, ·)` on `ℝ \ {β^{BB1}_A(s)}` (Proposition 1(vii)). -/
theorem quadTBBStep_right_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {t : ℝ}
    (ht : t ≠ quadBB1Step A s) :
    quadTBBStep A s
        (quadBB1InvStep A s *
          ((quadBB2InvStep A s * t - 1) / (quadBB1InvStep A s * t - 1))) = t := by
  have hdiff_ne : quadBB2InvStep A s - quadBB1InvStep A s ≠ 0 :=
    (sub_pos.mpr (hs.quadBB1InvStep_lt_quadBB2InvStep hA)).ne'
  have hden := quadTBBStepInv_denom_ne_zero hA hs ht
  change quadTBBStep A s (quadTBBStepInv A s t) = t
  have hinv_ne : quadTBBStepInv A s t ≠ quadBB2InvStep A s := by
    rw [quadTBBStepInv_eq_add_div hA hs ht]
    intro heq
    exact div_ne_zero hdiff_ne hden (by linarith)
  rw [quadTBBStep_eq_add_div hA hs hinv_ne, quadTBBStepInv_eq_add_div hA hs ht]
  have hsub :
      quadBB2InvStep A s +
          (quadBB2InvStep A s - quadBB1InvStep A s) / (quadBB1InvStep A s * t - 1) -
        quadBB2InvStep A s =
        (quadBB2InvStep A s - quadBB1InvStep A s) / (quadBB1InvStep A s * t - 1) := by ring
  rw [hsub, mul_div_assoc, div_div_eq_mul_div, mul_div_cancel_left₀ _ hdiff_ne]
  calc
    quadBB1Step A s + quadBB1Step A s * (quadBB1InvStep A s * t - 1)
        = (quadBB1Step A s * quadBB1InvStep A s) * t := by ring
    _ = t := by rw [quadBB1Step_mul_quadBB1InvStep hA hs, one_mul]

/-- `β_A(s, ·)` is a bijection from `ℝ \ {α^{BB2}_A(s)}` onto `ℝ \ {β^{BB1}_A(s)}`
(Proposition 1(vii)). -/
theorem quadTBBStep_bijOn {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    Set.BijOn (quadTBBStep A s) {τ | τ ≠ quadBB2InvStep A s} {t | t ≠ quadBB1Step A s} := by
  refine ⟨fun τ (hτ : τ ≠ quadBB2InvStep A s) ↦ ?_, fun τ₁ h₁ τ₂ h₂ heq ↦ ?_,
    fun t (ht : t ≠ quadBB1Step A s) ↦ ?_⟩
  · change quadTBBStep A s τ ≠ quadBB1Step A s
    rw [quadTBBStep_eq_add_div hA hs hτ]
    intro heq
    exact div_ne_zero (quadTBBStep_residue_pos hA hs).ne' (sub_ne_zero.mpr hτ) (by linarith)
  · rw [← quadTBBStep_left_inv hA hs h₁, ← quadTBBStep_left_inv hA hs h₂, heq]
  · have hdiff_ne : quadBB2InvStep A s - quadBB1InvStep A s ≠ 0 :=
      (sub_pos.mpr (hs.quadBB1InvStep_lt_quadBB2InvStep hA)).ne'
    have hden := quadTBBStepInv_denom_ne_zero hA hs ht
    refine ⟨quadTBBStepInv A s t, ?_, quadTBBStep_right_inv hA hs ht⟩
    change quadTBBStepInv A s t ≠ quadBB2InvStep A s
    rw [quadTBBStepInv_eq_add_div hA hs ht]
    intro heq
    exact div_ne_zero hdiff_ne hden (by linarith)

/-- Extended by `none ↦ β^{BB1}_A(s)` at infinity, `β_A(s, ·)` is a bijection from
`Option ℝ \ {some (α^{BB2}_A(s))}` onto `ℝ` (Proposition 1(vii)). -/
theorem quadTBBStepExt_bijOn {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    Set.BijOn (fun x : Option ℝ ↦ Option.elim x (quadBB1Step A s) (quadTBBStep A s))
      {x | x ≠ some (quadBB2InvStep A s)} Set.univ := by
  have hbij := quadTBBStep_bijOn hA hs
  refine ⟨fun _ _ ↦ trivial, fun x hx y hy heq ↦ ?_, fun t _ ↦ ?_⟩
  · cases x with
    | none =>
      cases y with
      | none => rfl
      | some τ =>
        have hτ : τ ≠ quadBB2InvStep A s := by simpa using hy
        exact absurd heq.symm (hbij.mapsTo hτ)
    | some τ₁ =>
      cases y with
      | none =>
        have hτ₁ : τ₁ ≠ quadBB2InvStep A s := by simpa using hx
        exact absurd heq (hbij.mapsTo hτ₁)
      | some τ₂ =>
        have hτ₁ : τ₁ ≠ quadBB2InvStep A s := by simpa using hx
        have hτ₂ : τ₂ ≠ quadBB2InvStep A s := by simpa using hy
        exact congrArg some (hbij.injOn hτ₁ hτ₂ heq)
  · by_cases ht : t = quadBB1Step A s
    · exact ⟨none, by simp, ht.symm⟩
    · rcases hbij.surjOn ht with ⟨τ, hτ, hval⟩
      exact ⟨some τ, by simpa using hτ, hval⟩

end QuadraticTBBStep

section QuadraticTBBInvStep

variable {n : ℕ}

/-- The denominator `⟪s, (A - τ I) s⟫` of `α_A(s, τ)` is nonzero if and only if
`τ ≠ α^{BB1}_A(s)` (Section 3.1, unlabelled Proposition). -/
theorem quadTBBInvStep_denom_ne_zero_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) (τ : ℝ) :
    ⟪s, matOp A s - τ • s⟫_ℝ ≠ 0 ↔ τ ≠ quadBB1InvStep A s := by
  have _ := hs.inner_pos hA
  have hss : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.ne_zero).ne'
  rw [inner_sub_right, inner_smul_right, quadBB1InvStep_def, ne_eq, ne_eq, sub_eq_zero,
    eq_div_iff hss]
  exact not_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Möbius representation of `α_A(s, τ)` in terms of `α^{BB1}` and `α^{BB2}`:
`α(τ) = α^{BB1} (τ - α^{BB2}) / (τ - α^{BB1})` for `τ ≠ α^{BB1}` (Section 3.1, Prop. (ii)). -/
theorem quadTBBInvStep_eq_mobius_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ}
    (hτ : τ ≠ quadBB1InvStep A s) :
    quadTBBInvStep A s τ =
      quadBB1InvStep A s * ((τ - quadBB2InvStep A s) / (τ - quadBB1InvStep A s)) := by
  have hcomm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  have hden1 : ⟪s, matOp A s⟫_ℝ - τ * ⟪s, s⟫_ℝ ≠ 0 := by
    have h := (quadTBBInvStep_denom_ne_zero_iff hA hs τ).mpr hτ
    rwa [inner_sub_right, inner_smul_right] at h
  have hden2 : τ - ⟪s, matOp A s⟫_ℝ / ⟪s, s⟫_ℝ ≠ 0 := by
    simpa [quadBB1InvStep_def] using sub_ne_zero.mpr hτ
  rw [quadTBBInvStep_eq_shifted_quad, quadBB1InvStep_def, quadBB2InvStep_def,
    hcomm, ← mul_div_assoc, div_eq_div_iff hden1 hden2]
  have ha : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.ne_zero).ne'
  have hb : ⟪s, matOp A s⟫_ℝ ≠ 0 := hs.inner_ne_zero hA
  field_simp [ha, hb]
  ring

/-- Möbius representation of `α_A(s, τ)` in terms of `α^{BB2}`, `β^{BB2}`, and `β^{BB1}`:
`α(τ) = α^{BB2} (β^{BB2} τ - 1) / (β^{BB1} τ - 1)` for `τ ≠ α^{BB1}` (Section 3.1, Prop. (ii)). -/
theorem quadTBBInvStep_eq_mobius_step {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ}
    (hτ : τ ≠ quadBB1InvStep A s) :
    quadTBBInvStep A s τ =
      quadBB2InvStep A s * ((quadBB2Step A s * τ - 1) / (quadBB1Step A s * τ - 1)) := by
  have hcomm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm _ _
  have ha : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.ne_zero).ne'
  have hb : ⟪s, matOp A s⟫_ℝ ≠ 0 := hs.inner_ne_zero hA
  have hc : ⟪matOp A s, matOp A s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.map_ne_zero).ne'
  have hden1 : ⟪s, matOp A s⟫_ℝ - τ * ⟪s, s⟫_ℝ ≠ 0 := by
    have h := (quadTBBInvStep_denom_ne_zero_iff hA hs τ).mpr hτ
    rwa [inner_sub_right, inner_smul_right] at h
  have hden2 : ⟪s, s⟫_ℝ / ⟪s, matOp A s⟫_ℝ * τ - 1 ≠ 0 := by
    intro hzero
    apply hden1
    have heq : ⟪s, s⟫_ℝ / ⟪s, matOp A s⟫_ℝ * τ = 1 := sub_eq_zero.mp hzero
    have heq2 : ⟪s, s⟫_ℝ * τ = ⟪s, matOp A s⟫_ℝ := by
      calc
        ⟪s, s⟫_ℝ * τ = (⟪s, s⟫_ℝ / ⟪s, matOp A s⟫_ℝ * τ) * ⟪s, matOp A s⟫_ℝ := by
          field_simp [hb]
        _ = 1 * ⟪s, matOp A s⟫_ℝ := by rw [heq]
        _ = ⟪s, matOp A s⟫_ℝ := one_mul _
    linarith
  rw [quadTBBInvStep_eq_shifted_quad, quadBB2InvStep_def, quadBB1Step_def, quadBB2Step_def,
    hcomm, ← mul_div_assoc, div_eq_div_iff hden1 hden2]
  field_simp [ha, hb, hc]
  ring

private theorem quadTBBInvStep_eq_sub_div {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ}
    (hτ : τ ≠ quadBB1InvStep A s) :
    quadTBBInvStep A s τ =
      quadBB1InvStep A s -
        quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ - quadBB1InvStep A s) := by
  have hden : τ - quadBB1InvStep A s ≠ 0 := sub_ne_zero.mpr hτ
  rw [quadTBBInvStep_eq_mobius_inv hA hs hτ]
  field_simp [hden]
  ring

private theorem quadTBBInvStep_residue_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    0 < quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) :=
  mul_pos (hs.quadBB1InvStep_pos hA) (sub_pos.mpr (hs.quadBB1InvStep_lt_quadBB2InvStep hA))

/-- `α_A(s, ·)` is strictly increasing on `(-∞, α^{BB1}_A(s))` (Section 3.1, Prop. (i)). -/
theorem quadTBBInvStep_strictMonoOn_Iio {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    StrictMonoOn (quadTBBInvStep A s) (Set.Iio (quadBB1InvStep A s)) := by
  intro τ₁ h₁ τ₂ h₂ hlt
  rw [quadTBBInvStep_eq_sub_div hA hs (ne_of_lt h₁),
    quadTBBInvStep_eq_sub_div hA hs (ne_of_lt h₂)]
  have hD := quadTBBInvStep_residue_pos hA hs
  have hd1 : τ₁ - quadBB1InvStep A s < 0 := sub_neg.mpr h₁
  have hd2 : τ₂ - quadBB1InvStep A s < 0 := sub_neg.mpr h₂
  have hdiv :
      quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ₂ - quadBB1InvStep A s) <
        quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ₁ - quadBB1InvStep A s) := by
    rw [← neg_lt_neg_iff, ← div_neg, ← div_neg,
      div_lt_div_iff_of_pos_left hD (neg_pos.mpr hd1) (neg_pos.mpr hd2)]
    linarith
  linarith

/-- `α_A(s, ·)` is strictly increasing on `(α^{BB1}_A(s), ∞)` (Section 3.1, Prop. (i)). -/
theorem quadTBBInvStep_strictMonoOn_Ioi {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    StrictMonoOn (quadTBBInvStep A s) (Set.Ioi (quadBB1InvStep A s)) := by
  intro τ₁ h₁ τ₂ h₂ hlt
  rw [quadTBBInvStep_eq_sub_div hA hs (ne_of_gt h₁),
    quadTBBInvStep_eq_sub_div hA hs (ne_of_gt h₂)]
  have hD := quadTBBInvStep_residue_pos hA hs
  have hd1 : 0 < τ₁ - quadBB1InvStep A s := sub_pos.mpr h₁
  have hd2 : 0 < τ₂ - quadBB1InvStep A s := sub_pos.mpr h₂
  have hdiv :
      quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ₂ - quadBB1InvStep A s) <
        quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
          (τ₁ - quadBB1InvStep A s) := by
    rw [div_lt_div_iff_of_pos_left hD hd2 hd1]
    linarith
  linarith

/-- `lim_{τ → +∞} α_A(s, τ) = α^{BB1}_A(s)` (Section 3.1, Prop. (iii)). -/
theorem tendsto_quadTBBInvStep_atTop {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    Tendsto (quadTBBInvStep A s) atTop (nhds (quadBB1InvStep A s)) := by
  have hev :
      (fun τ ↦
        quadBB1InvStep A s -
          quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB1InvStep A s)) =ᶠ[atTop]
        quadTBBInvStep A s := by
    filter_upwards [eventually_gt_atTop (quadBB1InvStep A s)] with τ hτ
    exact (quadTBBInvStep_eq_sub_div hA hs (ne_of_gt hτ)).symm
  refine Tendsto.congr' hev ?_
  have hsub : Tendsto (fun τ : ℝ ↦ τ - quadBB1InvStep A s) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-quadBB1InvStep A s) tendsto_id
  have hdiv :
      Tendsto
        (fun τ : ℝ ↦
          quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB1InvStep A s))
        atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsub
  simpa using tendsto_const_nhds.sub hdiv

/-- `lim_{τ → -∞} α_A(s, τ) = α^{BB1}_A(s)` (Section 3.1, Prop. (iii)). -/
theorem tendsto_quadTBBInvStep_atBot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    Tendsto (quadTBBInvStep A s) atBot (nhds (quadBB1InvStep A s)) := by
  have hev :
      (fun τ ↦
        quadBB1InvStep A s -
          quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB1InvStep A s)) =ᶠ[atBot]
        quadTBBInvStep A s := by
    filter_upwards [eventually_lt_atBot (quadBB1InvStep A s)] with τ hτ
    exact (quadTBBInvStep_eq_sub_div hA hs (ne_of_lt hτ)).symm
  refine Tendsto.congr' hev ?_
  have hsub : Tendsto (fun τ : ℝ ↦ τ - quadBB1InvStep A s) atBot atBot :=
    tendsto_atBot_add_const_right atBot (-quadBB1InvStep A s) tendsto_id
  have hdiv :
      Tendsto
        (fun τ : ℝ ↦
          quadBB1InvStep A s * (quadBB2InvStep A s - quadBB1InvStep A s) /
            (τ - quadBB1InvStep A s))
        atBot (nhds 0) :=
    tendsto_const_nhds.div_atBot hsub
  simpa using tendsto_const_nhds.sub hdiv

end QuadraticTBBInvStep

section TargetSensitivity

variable {n : ℕ}

private theorem quadTBBStep_rel_zero_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {τ : ℝ}
    (hτ : τ ≠ quadBB2InvStep A s) :
    (quadTBBStep A s τ - quadBB2Step A s) / quadBB2Step A s =
      (-(quadBB1Step A s - quadBB2Step A s) * τ) / (1 - quadBB2Step A s * τ) := by
  have hβ2_ne : quadBB2Step A s ≠ 0 := (hs.quadBB2Step_pos hA).ne'
  have hsAs : ⟪s, matOp A s⟫_ℝ ≠ 0 := hs.inner_ne_zero hA
  have hAsAs : ⟪matOp A s, matOp A s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs.map_ne_zero).ne'
  have hd1 : quadBB2Step A s * τ - 1 ≠ 0 := by
    intro hzero
    apply hτ
    rw [quadBB2Step_def] at hzero
    rw [quadBB2InvStep_def, eq_div_iff hsAs]
    field_simp [hAsAs] at hzero
    linarith
  have hd2 : 1 - quadBB2Step A s * τ ≠ 0 := by
    intro hzero
    apply hd1
    linarith
  rw [quadTBBStep_eq_mobius_step hA hs hτ]
  field_simp [hβ2_ne, hd1, hd2]
  ring

/-- Derivative of the relative stepsize perturbation `(β_A(s, τ) - β^{BB2}) / β^{BB2}` at `τ = 0`
is `-(β^{BB1} - β^{BB2})` (Section 3.2). -/
theorem hasDerivAt_quadTBBStep_rel_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    HasDerivAt (fun τ ↦ (quadTBBStep A s τ - quadBB2Step A s) / quadBB2Step A s)
      (-(quadBB1Step A s - quadBB2Step A s)) 0 := by
  have hnum :
      HasDerivAt (fun τ : ℝ ↦ -(quadBB1Step A s - quadBB2Step A s) * τ)
        (-(quadBB1Step A s - quadBB2Step A s)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(quadBB1Step A s - quadBB2Step A s))
  have hden :
      HasDerivAt (fun τ : ℝ ↦ 1 - quadBB2Step A s * τ) (-quadBB2Step A s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (quadBB2Step A s)).const_sub 1
  have hquot :
      HasDerivAt
        (fun τ : ℝ ↦ (-(quadBB1Step A s - quadBB2Step A s) * τ) / (1 - quadBB2Step A s * τ))
        (-(quadBB1Step A s - quadBB2Step A s)) 0 := by
    convert hnum.div hden (by norm_num : (1 : ℝ) - quadBB2Step A s * 0 ≠ 0) using 1
    ring
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds (hs.quadBB2InvStep_pos hA).ne] with τ hτ
  exact quadTBBStep_rel_zero_eq hA hs hτ

/-- First-order Taylor approximation `(β_A(s, τ) - β^{BB2}) / β^{BB2} = -τ (β^{BB1} - β^{BB2}) +
O(τ²)` as `τ → 0` (Section 3.2). -/
theorem isBigO_quadTBBStep_rel_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    (fun τ ↦
      (quadTBBStep A s τ - quadBB2Step A s) / quadBB2Step A s -
        (-τ * (quadBB1Step A s - quadBB2Step A s))) =O[nhds 0]
      (fun τ ↦ τ ^ 2) := by
  have hβ2_pos : 0 < quadBB2Step A s := hs.quadBB2Step_pos hA
  have hdiff_nonneg : 0 ≤ quadBB1Step A s - quadBB2Step A s :=
    sub_nonneg.mpr (hs.quadBB2Step_lt_quadBB1Step hA).le
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (quadBB1Step A s - quadBB2Step A s) * quadBB2Step A s, ?_⟩
  have hball : Metric.ball (0 : ℝ) (1 / (2 * quadBB2Step A s)) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [hball, eventually_ne_nhds (hs.quadBB2InvStep_pos hA).ne] with τ hτ_ball hτ_ne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ_ball
  have hprod_le : quadBB2Step A s * τ ≤ 1 / 2 := by
    have habs : |quadBB2Step A s * τ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hβ2_pos]
      have hmul := mul_le_mul_of_nonneg_left hτ_ball.le hβ2_pos.le
      have hhalf : quadBB2Step A s * (1 / (2 * quadBB2Step A s)) = 1 / 2 := by
        field_simp [hβ2_pos.ne']
      linarith
    exact (le_abs_self _).trans habs
  have hden_ge : (1 : ℝ) / 2 ≤ 1 - quadBB2Step A s * τ := by linarith
  have hden_pos : 0 < 1 - quadBB2Step A s * τ := by linarith
  rw [quadTBBStep_rel_zero_eq hA hs hτ_ne]
  have hid :
      (-(quadBB1Step A s - quadBB2Step A s) * τ) / (1 - quadBB2Step A s * τ) -
          -τ * (quadBB1Step A s - quadBB2Step A s) =
        (-(quadBB1Step A s - quadBB2Step A s) * quadBB2Step A s /
          (1 - quadBB2Step A s * τ)) * τ ^ 2 := by
    field_simp [hden_pos.ne']
    ring
  rw [hid, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_neg, abs_of_nonneg hdiff_nonneg,
    abs_of_pos hβ2_pos, abs_of_pos hden_pos, Real.norm_eq_abs, abs_sq]
  have hquot_le :
      (quadBB1Step A s - quadBB2Step A s) * quadBB2Step A s / (1 - quadBB2Step A s * τ) ≤
        2 * (quadBB1Step A s - quadBB2Step A s) * quadBB2Step A s := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [mul_nonneg hdiff_nonneg hβ2_pos.le]
  exact mul_le_mul_of_nonneg_right hquot_le (sq_nonneg _)

/-- Exact identity `β^{BB1}_A(s) - β^{BB2}_A(s) = β^{BB2}_A(s) tan² θ` (Section 3.2). -/
theorem quadBB1Step_sub_quadBB2Step_eq_mul_tan_sq {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    quadBB1Step A s - quadBB2Step A s =
      quadBB2Step A s * Real.tan (InnerProductGeometry.angle s (matOp A s)) ^ 2 := by
  set θ := InnerProductGeometry.angle s (matOp A s)
  have hcos_sq : quadBB2Step A s / quadBB1Step A s = Real.cos θ ^ 2 :=
    quadBB2Step_div_quadBB1Step hA hs.ne_zero
  have hβ1_pos : 0 < quadBB1Step A s := hs.quadBB1Step_pos hA
  have hβ2_pos : 0 < quadBB2Step A s := hs.quadBB2Step_pos hA
  have hcos_ne : Real.cos θ ≠ 0 := by
    intro hzero
    have hdiv_pos : 0 < quadBB2Step A s / quadBB1Step A s := div_pos hβ2_pos hβ1_pos
    rw [hcos_sq, hzero] at hdiv_pos
    norm_num at hdiv_pos
  have hβ1_eq : quadBB1Step A s = quadBB2Step A s / Real.cos θ ^ 2 := by
    rw [← hcos_sq]
    field_simp [hβ1_pos.ne', hβ2_pos.ne']
  rw [hβ1_eq, Real.tan_eq_sin_div_cos]
  have htrig : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hcos_ne]
  nlinarith

private theorem quadTBBStep_inv_rel_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {ζ : ℝ}
    (hζ0 : ζ ≠ 0) (hζ_den : 1 - quadBB2InvStep A s * ζ ≠ 0) :
    (quadTBBStep A s ζ⁻¹ - quadBB1Step A s) / quadBB1Step A s =
      (-(quadBB1InvStep A s - quadBB2InvStep A s) * ζ) / (1 - quadBB2InvStep A s * ζ) := by
  have hβ1_ne : quadBB1Step A s ≠ 0 := (hs.quadBB1Step_pos hA).ne'
  have hinv_ne : ζ⁻¹ ≠ quadBB2InvStep A s := by
    intro heq
    apply hζ_den
    rw [← heq, inv_mul_cancel₀ hζ0, sub_self]
  have hζ_den' : 1 - ζ * quadBB2InvStep A s ≠ 0 := by
    intro hzero
    apply hζ_den
    linarith
  rw [quadTBBStep_eq_mobius_inv hA hs hinv_ne]
  have hsub : ζ⁻¹ - quadBB2InvStep A s ≠ 0 := sub_ne_zero.mpr hinv_ne
  field_simp [hβ1_ne, hζ0, hζ_den, hζ_den', hsub]
  ring

private theorem quadTBBStep_inv_rel_ext_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) {ζ : ℝ}
    (hζ_den : 1 - quadBB2InvStep A s * ζ ≠ 0) :
    (if ζ = 0 then 0 else (quadTBBStep A s ζ⁻¹ - quadBB1Step A s) / quadBB1Step A s) =
      (-(quadBB1InvStep A s - quadBB2InvStep A s) * ζ) / (1 - quadBB2InvStep A s * ζ) := by
  by_cases hζ0 : ζ = 0
  · subst hζ0
    simp
  · simp only [hζ0, ↓reduceIte]
    exact quadTBBStep_inv_rel_eq hA hs hζ0 hζ_den

/-- Derivative with respect to `ζ = τ⁻¹` at `ζ = 0` of the relative perturbation
`(β_A(s, ζ⁻¹) - β^{BB1}) / β^{BB1}` is `-(α^{BB1} - α^{BB2})` (Section 3.2). -/
theorem hasDerivAt_quadTBBStep_inv_rel_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    HasDerivAt
      (fun ζ ↦
        if ζ = 0 then 0 else (quadTBBStep A s ζ⁻¹ - quadBB1Step A s) / quadBB1Step A s)
      (-(quadBB1InvStep A s - quadBB2InvStep A s)) 0 := by
  have ha2_pos : 0 < quadBB2InvStep A s := hs.quadBB2InvStep_pos hA
  have hnum :
      HasDerivAt (fun ζ : ℝ ↦ -(quadBB1InvStep A s - quadBB2InvStep A s) * ζ)
        (-(quadBB1InvStep A s - quadBB2InvStep A s)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(quadBB1InvStep A s - quadBB2InvStep A s))
  have hden :
      HasDerivAt (fun ζ : ℝ ↦ 1 - quadBB2InvStep A s * ζ) (-quadBB2InvStep A s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (quadBB2InvStep A s)).const_sub 1
  have hquot :
      HasDerivAt
        (fun ζ : ℝ ↦
          (-(quadBB1InvStep A s - quadBB2InvStep A s) * ζ) / (1 - quadBB2InvStep A s * ζ))
        (-(quadBB1InvStep A s - quadBB2InvStep A s)) 0 := by
    convert hnum.div hden (by norm_num : (1 : ℝ) - quadBB2InvStep A s * 0 ≠ 0) using 1
    ring
  refine hquot.congr_of_eventuallyEq ?_
  have hball : Metric.ball (0 : ℝ) (1 / (2 * quadBB2InvStep A s)) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [hball] with ζ hζ_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hζ_ball
  have hden_ne : 1 - quadBB2InvStep A s * ζ ≠ 0 := by
    have habs : |quadBB2InvStep A s * ζ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ha2_pos]
      have hmul := mul_le_mul_of_nonneg_left hζ_ball.le ha2_pos.le
      have hhalf : quadBB2InvStep A s * (1 / (2 * quadBB2InvStep A s)) = 1 / 2 := by
        field_simp [ha2_pos.ne']
      linarith
    linarith [(le_abs_self _).trans habs]
  exact quadTBBStep_inv_rel_ext_eq hA hs hden_ne

/-- First-order Taylor approximation in `ζ = τ⁻¹` near `ζ = 0` (continuously extended by `0` at
`ζ = 0`) for `(β_A(s, ζ⁻¹) - β^{BB1}) / β^{BB1}` (Section 3.2). -/
theorem isBigO_quadTBBStep_inv_rel_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    (fun ζ ↦
      (if ζ = 0 then 0 else (quadTBBStep A s ζ⁻¹ - quadBB1Step A s) / quadBB1Step A s) -
        (-ζ * (quadBB1InvStep A s - quadBB2InvStep A s))) =O[nhds 0]
      (fun ζ ↦ ζ ^ 2) := by
  have ha2_pos : 0 < quadBB2InvStep A s := hs.quadBB2InvStep_pos hA
  have hpos_diff : 0 ≤ quadBB2InvStep A s - quadBB1InvStep A s :=
    sub_nonneg.mpr (hs.quadBB1InvStep_lt_quadBB2InvStep hA).le
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (quadBB2InvStep A s - quadBB1InvStep A s) * quadBB2InvStep A s, ?_⟩
  have hball : Metric.ball (0 : ℝ) (1 / (2 * quadBB2InvStep A s)) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [hball] with ζ hζ_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hζ_ball
  have hprod_le : quadBB2InvStep A s * ζ ≤ 1 / 2 := by
    have habs : |quadBB2InvStep A s * ζ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ha2_pos]
      have hmul := mul_le_mul_of_nonneg_left hζ_ball.le ha2_pos.le
      have hhalf : quadBB2InvStep A s * (1 / (2 * quadBB2InvStep A s)) = 1 / 2 := by
        field_simp [ha2_pos.ne']
      linarith
    exact (le_abs_self _).trans habs
  have hden_ge : (1 : ℝ) / 2 ≤ 1 - quadBB2InvStep A s * ζ := by linarith
  have hden_pos : 0 < 1 - quadBB2InvStep A s * ζ := by linarith
  rw [quadTBBStep_inv_rel_ext_eq hA hs hden_pos.ne']
  have hid :
      (-(quadBB1InvStep A s - quadBB2InvStep A s) * ζ) / (1 - quadBB2InvStep A s * ζ) -
          -ζ * (quadBB1InvStep A s - quadBB2InvStep A s) =
        ((quadBB2InvStep A s - quadBB1InvStep A s) * quadBB2InvStep A s /
          (1 - quadBB2InvStep A s * ζ)) * ζ ^ 2 := by
    field_simp [hden_pos.ne']
    ring
  rw [hid, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg hpos_diff,
    abs_of_pos ha2_pos, abs_of_pos hden_pos, Real.norm_eq_abs, abs_sq]
  have hquot_le :
      (quadBB2InvStep A s - quadBB1InvStep A s) * quadBB2InvStep A s /
          (1 - quadBB2InvStep A s * ζ) ≤
        2 * (quadBB2InvStep A s - quadBB1InvStep A s) * quadBB2InvStep A s := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [mul_nonneg hpos_diff ha2_pos.le]
  exact mul_le_mul_of_nonneg_right hquot_le (sq_nonneg _)

/-- Punctured-neighborhood `O(ζ²)` expansion of `(β_A(s, ζ⁻¹) - β^{BB1}) / β^{BB1}` on
`nhdsWithin 0 {0}ᶜ` (Section 3.2). -/
theorem isBigO_quadTBBStep_inv_rel_punctured {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    (fun ζ ↦
      (quadTBBStep A s ζ⁻¹ - quadBB1Step A s) / quadBB1Step A s -
        (-ζ * (quadBB1InvStep A s - quadBB2InvStep A s))) =O[nhdsWithin 0 {0}ᶜ]
      (fun ζ ↦ ζ ^ 2) := by
  have h0 := (isBigO_quadTBBStep_inv_rel_zero hA hs).mono
    (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) {0}ᶜ ≤ nhds 0)
  refine h0.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
  simp [hζ]

/-- Large-`τ` asymptotic expansion `(β_A(s, τ) - β^{BB1}) / β^{BB1} = -τ⁻¹ (α^{BB1} - α^{BB2}) +
O(τ⁻²)` as `τ → +∞` (Section 3.2). -/
theorem isBigO_quadTBBStep_rel_atTop {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    (fun τ ↦
      (quadTBBStep A s τ - quadBB1Step A s) / quadBB1Step A s -
        (-τ⁻¹ * (quadBB1InvStep A s - quadBB2InvStep A s))) =O[atTop]
      (fun τ ↦ (τ⁻¹) ^ 2) := by
  have htend : Tendsto (fun τ : ℝ ↦ τ⁻¹) atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_mono_right (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
      tendsto_inv_atTop_nhdsGT_zero
  simpa [Function.comp_def] using (isBigO_quadTBBStep_inv_rel_punctured hA hs).comp_tendsto htend

/-- Large-`τ` asymptotic expansion `(β_A(s, τ) - β^{BB1}) / β^{BB1} = -τ⁻¹ (α^{BB1} - α^{BB2}) +
O(τ⁻²)` as `τ → -∞` (Section 3.2). -/
theorem isBigO_quadTBBStep_rel_atBot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : NotEigenvector A s) :
    (fun τ ↦
      (quadTBBStep A s τ - quadBB1Step A s) / quadBB1Step A s -
        (-τ⁻¹ * (quadBB1InvStep A s - quadBB2InvStep A s))) =O[atBot]
      (fun τ ↦ (τ⁻¹) ^ 2) := by
  have htend : Tendsto (fun τ : ℝ ↦ τ⁻¹) atBot (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_mono_right (fun x (hx : x ∈ Set.Iio (0 : ℝ)) ↦ hx.ne)
      tendsto_inv_atBot_nhdsLT_zero
  simpa [Function.comp_def] using (isBigO_quadTBBStep_inv_rel_punctured hA hs).comp_tendsto htend

end TargetSensitivity

end Papers.arxiv_2202_10213
