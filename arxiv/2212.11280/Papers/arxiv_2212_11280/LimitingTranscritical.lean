module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2212_11280.SingleHumpBifurcation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Limiting `k = ℓ = 2` Periodic Coexistence States and Asymmetric `3+2` / `2+3` Thresholds

Critical bifurcation threshold `lamCrit2x2`, 1D reduction maps `phiLim2x2` and `psiLim2x2`,
exact `T`-periodic coexistence-state bijections, multiplicity `≥ 2` above `lamCrit2x2` for the
`(ii.41)` and `(ii.42)` `2+2` configurations, and exact Poincaré conjugations reducing the
asymmetric `3+2` (`(ii.53)`) and `2+3` (`(ii.54)`) cases to `(ii.41)` and `(ii.42)` in
`arXiv:2212.11280v1` (`\label{sec2.5}`, `(ii.41)`–`(ii.48)`, `(ii.53)`–`(ii.54)`),
proved under standard Lean axioms. Note: `LG-MH-Z4.tex:2123,2127` swapped the `(ii.53)` and
`(ii.54)` critical threshold formulas. -/

public section
namespace Papers.arxiv_2212_11280
open Function intervalIntegral Real Set

/-! ### 1. Critical Threshold, 1D Reduction Functions, and Derivative Analysis -/

/-- Critical bifurcation threshold `√((A₁ + A₂) * (B₁ + B₂) / (A₁ * A₂ * B₁ * B₂))` (`(ii.43)`). -/
noncomputable def lamCrit2x2 (A₁ A₂ B₁ B₂ : ℝ) : ℝ :=
  √((A₁ + A₂) * (B₁ + B₂) / (A₁ * A₂ * B₁ * B₂))

theorem lamCrit2x2_def (A₁ A₂ B₁ B₂ : ℝ) :
    lamCrit2x2 A₁ A₂ B₁ B₂ = √((A₁ + A₂) * (B₁ + B₂) / (A₁ * A₂ * B₁ * B₂)) := by rfl

/-- Positivity of `lamCrit2x2` when `A₁, A₂, B₁, B₂ > 0`. -/
theorem lamCrit2x2_pos {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) : 0 < lamCrit2x2 A₁ A₂ B₁ B₂ := by
  rw [lamCrit2x2_def]; exact sqrt_pos.mpr (by positivity)

/-- Squared critical threshold `(lamCrit2x2 A₁ A₂ B₁ B₂) ^ 2` for positive weights. -/
theorem lamCrit2x2_sq {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) :
    (lamCrit2x2 A₁ A₂ B₁ B₂) ^ 2 = (A₁ + A₂) * (B₁ + B₂) / (A₁ * A₂ * B₁ * B₂) := by
  rw [lamCrit2x2_def, sq_sqrt (by positivity)]

/-- Symmetry of `lamCrit2x2` under swapping `(A₁, A₂)` and `(B₁, B₂)`. -/
theorem lamCrit2x2_swap (A₁ A₂ B₁ B₂ : ℝ) :
    lamCrit2x2 B₁ B₂ A₁ A₂ = lamCrit2x2 A₁ A₂ B₁ B₂ := by
  simp only [lamCrit2x2_def]; congr 1; ring

/-- Specialization `lamCrit2x2 A A B B = 2 / √(A * B)` recovering single-hump thresholds. -/
theorem lamCrit2x2_diag {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    lamCrit2x2 A A B B = 2 / √(A * B) := by
  rw [lamCrit2x2_def, show (A + A) * (B + B) / (A * A * B * B) = (2 / √(A * B)) ^ 2 by
    rw [div_pow, sq_sqrt (mul_pos hA hB).le]; field_simp; ring, sqrt_sq (by positivity)]

/-- Reduced 1D `T`-periodic equation `Φ(λ, x)` for the `(ii.41)` `2+2` case. -/
noncomputable def phiLim2x2 (A₁ A₂ B₁ B₂ lam x : ℝ) : ℝ :=
  x * (A₂ * exp (B₂ * (exp ((1 - x) * lam * A₁) - 1) /
    (B₁ * exp ((1 - x) * lam * A₁) + B₂) * lam * B₁) + A₁) - (A₁ + A₂)

@[simp, grind =] theorem phiLim2x2_apply (A₁ A₂ B₁ B₂ lam x : ℝ) :
    phiLim2x2 A₁ A₂ B₁ B₂ lam x =
      x * (A₂ * exp (B₂ * (exp ((1 - x) * lam * A₁) - 1) /
        (B₁ * exp ((1 - x) * lam * A₁) + B₂) * lam * B₁) + A₁) - (A₁ + A₂) := by rfl

/-- Reduced 1D `T`-periodic equation `Ψ(λ, x)` for the `(ii.42)` `2+2` case. -/
noncomputable def psiLim2x2 (A₁ A₂ B₁ B₂ lam x : ℝ) : ℝ :=
  x * (B₂ * exp (A₂ * (1 - exp ((x - 1) * lam * B₁)) /
    (A₁ * exp ((x - 1) * lam * B₁) + A₂) * lam * A₁) + B₁) - (B₁ + B₂)

@[simp, grind =] theorem psiLim2x2_apply (A₁ A₂ B₁ B₂ lam x : ℝ) :
    psiLim2x2 A₁ A₂ B₁ B₂ lam x =
      x * (B₂ * exp (A₂ * (1 - exp ((x - 1) * lam * B₁)) /
        (A₁ * exp ((x - 1) * lam * B₁) + A₂) * lam * A₁) + B₁) - (B₁ + B₂) := by rfl

/-- Exact duality `psiLim2x2 A₁ A₂ B₁ B₂ lam x = phiLim2x2 B₁ B₂ A₁ A₂ (-lam) x`. -/
theorem psiLim2x2_eq_phiLim2x2 (A₁ A₂ B₁ B₂ lam x : ℝ) :
    psiLim2x2 A₁ A₂ B₁ B₂ lam x = phiLim2x2 B₁ B₂ A₁ A₂ (-lam) x := by
  simp only [psiLim2x2_apply, phiLim2x2_apply]
  rw [show (x - 1) * lam * B₁ = (1 - x) * (-lam) * B₁ by ring,
    show A₂ * (1 - exp ((1 - x) * (-lam) * B₁)) /
      (A₁ * exp ((1 - x) * (-lam) * B₁) + A₂) * lam * A₁ =
      A₂ * (exp ((1 - x) * (-lam) * B₁) - 1) /
        (A₁ * exp ((1 - x) * (-lam) * B₁) + A₂) * (-lam) * A₁ by ring]

/-- Diagonal specialization of `phiLim2x2` when `A₁ = A₂` and `B₁ = B₂`, matching Section 2.1. -/
theorem phiLim2x2_diag (A B lam x : ℝ) :
    phiLim2x2 A A B B lam x = A * (x * (exp ((exp ((1 - x) * lam * A) - 1) /
      (exp ((1 - x) * lam * A) + 1) * lam * B) + 1) - 2) := by
  by_cases hB : B = 0
  · simp [hB, phiLim2x2_apply]; ring
  · simp only [phiLim2x2_apply]
    rw [show B * (exp ((1 - x) * lam * A) - 1) / (B * exp ((1 - x) * lam * A) + B) =
      (exp ((1 - x) * lam * A) - 1) / (exp ((1 - x) * lam * A) + 1) by field_simp [hB]]; ring

/-- Diagonal specialization of `psiLim2x2` when `A₁ = A₂` and `B₁ = B₂`, matching Section 2.1. -/
theorem psiLim2x2_diag (A B lam x : ℝ) :
    psiLim2x2 A A B B lam x = B * (x * (exp ((1 - exp ((x - 1) * lam * B)) /
      (exp ((x - 1) * lam * B) + 1) * lam * A) + 1) - 2) := by
  rw [psiLim2x2_eq_phiLim2x2, phiLim2x2_diag, show (1 - x) * (-lam) * B = (x - 1) * lam * B by
    ring, show (exp ((x - 1) * lam * B) - 1) / (exp ((x - 1) * lam * B) + 1) * (-lam) * A =
    (1 - exp ((x - 1) * lam * B)) / (exp ((x - 1) * lam * B) + 1) * lam * A by ring]

/-- Closed-form spatial derivative `∂_x Φ(λ, x)` of `phiLim2x2`. -/
noncomputable def phiLim2x2Deriv (A₁ A₂ B₁ B₂ lam x : ℝ) : ℝ :=
  let E := exp ((1 - x) * lam * A₁); let D := B₁ * E + B₂
  let H := B₂ * (E - 1) / D * lam * B₁
  let Hx := -(lam ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) * E) / D ^ 2
  A₂ * exp H + A₁ + x * A₂ * exp H * Hx

theorem phiLim2x2Deriv_apply (A₁ A₂ B₁ B₂ lam x : ℝ) :
    phiLim2x2Deriv A₁ A₂ B₁ B₂ lam x =
      let E := exp ((1 - x) * lam * A₁); let D := B₁ * E + B₂
      let H := B₂ * (E - 1) / D * lam * B₁
      let Hx := -(lam ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) * E) / D ^ 2
      A₂ * exp H + A₁ + x * A₂ * exp H * Hx := by rfl

/-- `phiLim2x2` is strictly negative for `x ≤ 0` when `A₁, A₂ > 0`. -/
theorem phiLim2x2_nonpos {A₁ A₂ B₁ B₂ lam x : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hx : x ≤ 0) : phiLim2x2 A₁ A₂ B₁ B₂ lam x < 0 := by
  rw [phiLim2x2_apply]
  have hpos : 0 < A₂ * exp (B₂ * (exp ((1 - x) * lam * A₁) - 1) /
      (B₁ * exp ((1 - x) * lam * A₁) + B₂) * lam * B₁) + A₁ := by positivity
  nlinarith

/-- Equilibrium root `phiLim2x2 A₁ A₂ B₁ B₂ lam 1 = 0`. -/
theorem phiLim2x2_one (A₁ A₂ B₁ B₂ lam : ℝ) : phiLim2x2 A₁ A₂ B₁ B₂ lam 1 = 0 := by
  simp [phiLim2x2_apply]; ring

/-- `phiLim2x2` is strictly positive for `x ≥ 1 + A₂ / A₁` when `A₁, A₂ > 0`. -/
theorem phiLim2x2_ge_pos {A₁ A₂ B₁ B₂ lam x : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hx : 1 + A₂ / A₁ ≤ x) : 0 < phiLim2x2 A₁ A₂ B₁ B₂ lam x := by
  rw [phiLim2x2_apply]
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hxA : A₁ + A₂ ≤ x * A₁ := by
    calc A₁ + A₂ = (1 + A₂ / A₁) * A₁ := by field_simp [hA₁.ne']
      _ ≤ x * A₁ := mul_le_mul_of_nonneg_right hx hA₁.le
  have hexp : 0 < x * A₂ * exp (B₂ * (exp ((1 - x) * lam * A₁) - 1) /
      (B₁ * exp ((1 - x) * lam * A₁) + B₂) * lam * B₁) := by positivity
  linarith

/-- Spatial derivative identity `HasDerivAt (phiLim2x2 ... lam) (phiLim2x2Deriv ... lam x) x`. -/
theorem hasDerivAt_phiLim2x2 {A₁ A₂ B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (lam x : ℝ) :
    HasDerivAt (phiLim2x2 A₁ A₂ B₁ B₂ lam) (phiLim2x2Deriv A₁ A₂ B₁ B₂ lam x) x := by
  have hfn : phiLim2x2 A₁ A₂ B₁ B₂ lam = fun s ↦
      s * (A₂ * exp (B₂ * (exp ((1 - s) * lam * A₁) - 1) /
        (B₁ * exp ((1 - s) * lam * A₁) + B₂) * lam * B₁) + A₁) - (A₁ + A₂) :=
    funext fun s ↦ phiLim2x2_apply _ _ _ _ _ s
  rw [hfn, phiLim2x2Deriv_apply]
  set E := exp ((1 - x) * lam * A₁); set D := B₁ * E + B₂
  have hD_pos : 0 < D := by positivity
  have hE : HasDerivAt (fun s ↦ exp ((1 - s) * lam * A₁)) (-(lam * A₁) * E) x := by
    have ha : HasDerivAt (fun s ↦ (1 - s) * lam * A₁) (-(lam * A₁)) x := by
      simpa using (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).mul_const
        lam).mul_const A₁
    simpa [E, mul_comm] using ha.exp
  have hQ : HasDerivAt (fun s ↦ B₂ * (exp ((1 - s) * lam * A₁) - 1) /
      (B₁ * exp ((1 - s) * lam * A₁) + B₂))
      ((B₂ * (-(lam * A₁) * E) * D - B₂ * (E - 1) * (B₁ * (-(lam * A₁) * E))) / D ^ 2) x :=
    ((hE.sub_const 1).const_mul B₂).fun_div ((hE.const_mul B₁).add_const B₂) hD_pos.ne'
  have hH : HasDerivAt (fun s ↦ B₂ * (exp ((1 - s) * lam * A₁) - 1) /
      (B₁ * exp ((1 - s) * lam * A₁) + B₂) * lam * B₁)
      (-(lam ^ 2 * A₁ * B₁ * B₂ * (B₁ + B₂) * E) / D ^ 2) x :=
    ((hQ.mul_const lam).mul_const B₁).congr_deriv (by dsimp [D]; ring)
  exact (((hasDerivAt_id' x).fun_mul (((hH.exp.const_mul A₂).add_const A₁))).sub_const
    (A₁ + A₂)).congr_deriv (by simp only; ring)

/-- Closed-form value of `phiLim2x2Deriv A₁ A₂ B₁ B₂ lam 1`. -/
theorem phiLim2x2Deriv_one {A₁ A₂ B₁ B₂ : ℝ} (hB : B₁ + B₂ ≠ 0) (lam : ℝ) :
    phiLim2x2Deriv A₁ A₂ B₁ B₂ lam 1 = A₁ + A₂ - lam ^ 2 * (A₁ * A₂ * B₁ * B₂ / (B₁ + B₂)) := by
  rw [phiLim2x2Deriv_apply]; simp only [sub_self, zero_mul, exp_zero, mul_one]
  rw [show B₂ * 0 / (B₁ + B₂) * lam * B₁ = 0 by ring, exp_zero]; field_simp [hB]; ring

/-- `phiLim2x2Deriv ... lam 1 < 0` iff `(lamCrit2x2 A₁ A₂ B₁ B₂) ^ 2 < lam ^ 2`. -/
theorem phiLim2x2Deriv_one_neg_iff_sq_gt {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (lam : ℝ) :
    phiLim2x2Deriv A₁ A₂ B₁ B₂ lam 1 < 0 ↔ (lamCrit2x2 A₁ A₂ B₁ B₂) ^ 2 < lam ^ 2 := by
  have hB : B₁ + B₂ ≠ 0 := (add_pos hB₁ hB₂).ne'
  rw [phiLim2x2Deriv_one hB, lamCrit2x2_sq hA₁ hA₂ hB₁ hB₂]
  have hc_pos : 0 < A₁ * A₂ * B₁ * B₂ / (B₁ + B₂) := by positivity
  rw [sub_lt_zero, ← div_lt_iff₀ hc_pos]
  exact ⟨fun h ↦ by convert h using 1; field_simp, fun h ↦ by convert h using 1; field_simp⟩

/-- Existence of two nontrivial roots `xm ∈ (0, 1)` and `xp ∈ (1, 1 + A₂ / A₁)` of `phiLim2x2`
whenever `lamCrit2x2 ^ 2 < lam ^ 2`. -/
theorem exists_two_roots_phiLim2x2_of_sq_gt {A₁ A₂ B₁ B₂ lam : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hlam : (lamCrit2x2 A₁ A₂ B₁ B₂) ^ 2 < lam ^ 2) :
    (∃ xm ∈ Ioo (0 : ℝ) 1, phiLim2x2 A₁ A₂ B₁ B₂ lam xm = 0) ∧
      ∃ xp ∈ Ioo (1 : ℝ) (1 + A₂ / A₁), phiLim2x2 A₁ A₂ B₁ B₂ lam xp = 0 := by
  have hd := hasDerivAt_phiLim2x2 (A₁ := A₁) (A₂ := A₂) hB₁ hB₂ lam 1
  have hd_neg : phiLim2x2Deriv A₁ A₂ B₁ B₂ lam 1 < 0 :=
    (phiLim2x2Deriv_one_neg_iff_sq_gt hA₁ hA₂ hB₁ hB₂ lam).mpr hlam
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (gt_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨r, hr_pos, hr⟩ := hslope
  set δ := min (r / 2) (min (1 / 2) (A₂ / (2 * A₁)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hδ_1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_A : δ ≤ A₂ / (2 * A₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hc : Continuous (phiLim2x2 A₁ A₂ B₁ B₂ lam) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_phiLim2x2 hB₁ hB₂ lam x).continuousAt
  set x₁ : ℝ := 1 - δ; set x₂ : ℝ := 1 + δ
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₁_lt1 : x₁ < 1 := by linarith
  have hx₁_dist : dist x₁ 1 < r := by
    rw [Real.dist_eq, show x₁ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]; exact hδ_r
  have hx₁_gt0 : 0 < phiLim2x2 A₁ A₂ B₁ B₂ lam x₁ := by
    have hsl := hr hx₁_dist hx₁_lt1.ne
    simp only [slope_def_field, phiLim2x2_one, sub_zero] at hsl
    rw [show x₁ - 1 = -δ by ring, div_neg_iff] at hsl
    rcases hsl with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1; linarith]
  have hx₂_gt1 : 1 < x₂ := by linarith
  have hx₂_ltM : x₂ < 1 + A₂ / A₁ := by
    have hA_pos : 0 < A₂ / A₁ := div_pos hA₂ hA₁
    linarith [show δ ≤ (A₂ / A₁) / 2 by convert hδ_A using 1; ring]
  have hx₂_dist : dist x₂ 1 < r := by
    rw [Real.dist_eq, show x₂ - 1 = δ by ring, abs_of_pos hδ_pos]; exact hδ_r
  have hx₂_lt0 : phiLim2x2 A₁ A₂ B₁ B₂ lam x₂ < 0 := by
    have hsl := hr hx₂_dist hx₂_gt1.ne'
    simp only [slope_def_field, phiLim2x2_one, sub_zero] at hsl
    rw [show x₂ - 1 = δ by ring, div_lt_iff₀ hδ_pos, zero_mul] at hsl; exact hsl
  obtain ⟨xm, hxm_mem, hxm_zero⟩ := intermediate_value_Icc hx₁_pos.le hc.continuousOn
    ⟨(phiLim2x2_nonpos hA₁ hA₂ le_rfl).le, hx₁_gt0.le⟩
  obtain ⟨xp, hxp_mem, hxp_zero⟩ := intermediate_value_Icc hx₂_ltM.le hc.continuousOn
    ⟨hx₂_lt0.le, (phiLim2x2_ge_pos hA₁ hA₂ le_rfl).le⟩
  refine ⟨⟨xm, ⟨?_, hxm_mem.2.trans_lt hx₁_lt1⟩, hxm_zero⟩,
    ⟨xp, ⟨hx₂_gt1.trans_le hxp_mem.1, ?_⟩, hxp_zero⟩⟩
  · exact lt_of_le_of_ne hxm_mem.1 fun h ↦ by
      have hp := phiLim2x2_nonpos (B₁ := B₁) (B₂ := B₂) hA₁ hA₂ (lam := lam) le_rfl
      rw [← h] at hxm_zero; exact absurd hxm_zero hp.ne
  · exact lt_of_le_of_ne hxp_mem.2 fun h ↦ by
      have hp := phiLim2x2_ge_pos (B₁ := B₁) (B₂ := B₂) hA₁ hA₂ (lam := lam)
        (le_refl (1 + A₂ / A₁))
      rw [← h, hxp_zero] at hp; exact hp.false

/-- Two nontrivial roots `xm ∈ (0, 1)` and `xp ∈ (1, 1 + A₂ / A₁)` of `phiLim2x2` for
`lam > lamCrit2x2 A₁ A₂ B₁ B₂`. -/
theorem exists_two_roots_phiLim2x2 {A₁ A₂ B₁ B₂ lam : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hlam : lamCrit2x2 A₁ A₂ B₁ B₂ < lam) :
    (∃ xm ∈ Ioo (0 : ℝ) 1, phiLim2x2 A₁ A₂ B₁ B₂ lam xm = 0) ∧
      ∃ xp ∈ Ioo (1 : ℝ) (1 + A₂ / A₁), phiLim2x2 A₁ A₂ B₁ B₂ lam xp = 0 :=
  exists_two_roots_phiLim2x2_of_sq_gt hA₁ hA₂ hB₁ hB₂
    (sq_lt_sq' (by linarith [lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂]) hlam)

/-- Equilibrium root `psiLim2x2 A₁ A₂ B₁ B₂ lam 1 = 0`. -/
theorem psiLim2x2_one (A₁ A₂ B₁ B₂ lam : ℝ) : psiLim2x2 A₁ A₂ B₁ B₂ lam 1 = 0 := by
  rw [psiLim2x2_eq_phiLim2x2, phiLim2x2_one]

/-- `psiLim2x2` is strictly negative for `x ≤ 0` when `B₁, B₂ > 0`. -/
theorem psiLim2x2_nonpos {A₁ A₂ B₁ B₂ lam x : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hx : x ≤ 0) :
    psiLim2x2 A₁ A₂ B₁ B₂ lam x < 0 := by
  rw [psiLim2x2_eq_phiLim2x2]; exact phiLim2x2_nonpos hB₁ hB₂ hx

/-- `psiLim2x2` is strictly positive for `x ≥ 1 + B₂ / B₁` when `B₁, B₂ > 0`. -/
theorem psiLim2x2_ge_pos {A₁ A₂ B₁ B₂ lam x : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hx : 1 + B₂ / B₁ ≤ x) : 0 < psiLim2x2 A₁ A₂ B₁ B₂ lam x := by
  rw [psiLim2x2_eq_phiLim2x2]; exact phiLim2x2_ge_pos hB₁ hB₂ hx

/-- Derivative of `psiLim2x2` at `x = 1`. -/
theorem hasDerivAt_psiLim2x2_one {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (lam : ℝ) :
    HasDerivAt (psiLim2x2 A₁ A₂ B₁ B₂ lam)
      (B₁ + B₂ - lam ^ 2 * (A₁ * A₂ * B₁ * B₂ / (A₁ + A₂))) 1 := by
  rw [show psiLim2x2 A₁ A₂ B₁ B₂ lam = phiLim2x2 B₁ B₂ A₁ A₂ (-lam) from
    funext fun x ↦ psiLim2x2_eq_phiLim2x2 _ _ _ _ _ x]
  have hd := hasDerivAt_phiLim2x2 (A₁ := B₁) (A₂ := B₂) hA₁ hA₂ (-lam) 1
  rw [phiLim2x2Deriv_one (add_pos hA₁ hA₂).ne'] at hd
  exact hd.congr_deriv (by ring)

/-- Two nontrivial roots `xm ∈ (0, 1)` and `xp ∈ (1, 1 + B₂ / B₁)` of `psiLim2x2` for
`lam > lamCrit2x2 A₁ A₂ B₁ B₂`. -/
theorem exists_two_roots_psiLim2x2 {A₁ A₂ B₁ B₂ lam : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hlam : lamCrit2x2 A₁ A₂ B₁ B₂ < lam) :
    (∃ xm ∈ Ioo (0 : ℝ) 1, psiLim2x2 A₁ A₂ B₁ B₂ lam xm = 0) ∧
      ∃ xp ∈ Ioo (1 : ℝ) (1 + B₂ / B₁), psiLim2x2 A₁ A₂ B₁ B₂ lam xp = 0 := by
  simp_rw [psiLim2x2_eq_phiLim2x2]
  refine exists_two_roots_phiLim2x2_of_sq_gt hB₁ hB₂ hA₁ hA₂ ?_
  rw [lamCrit2x2_swap, neg_sq]; exact sq_lt_sq' (by linarith [lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂]) hlam

/-! ### 2. Exact `2+2` Poincaré Maps, 1D Bijections, and Theorem 2.7 Existence -/

private lemma vanish_on_uIcc_of_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (h : ∀ s ∈ Ioo a b, f s = 0) : ∀ s ∈ uIcc a b, f s = 0 :=
  uIcc_of_le hab.le ▸ fun _ hs ↦ closure_minimal (t := f ⁻¹' {0}) h
    (isClosed_singleton.preimage hf) (closure_Ioo hab.ne ▸ hs)

private lemma integral_eq_subinterval_of_vanish {f : ℝ → ℝ} {a c d b : ℝ} (hf : Continuous f)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hl : ∀ s ∈ Ioo a c, f s = 0)
    (hr : ∀ s ∈ Ioo d b, f s = 0) : ∫ s in a..b, f s = ∫ s in c..d, f s := by
  have hi1 : ∫ s in a..c, f s = 0 := by
    rcases eq_or_lt_of_le hac with rfl | hlt; · simp
    rw [integral_congr (g := fun _ ↦ (0 : ℝ)) (vanish_on_uIcc_of_Ioo hlt hf hl)]; simp
  have hi2 : ∫ s in d..b, f s = 0 := by
    rcases eq_or_lt_of_le hdb with rfl | hlt; · simp
    rw [integral_congr (g := fun _ ↦ (0 : ℝ)) (vanish_on_uIcc_of_Ioo hlt hf hr)]; simp
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable a d) (hf.intervalIntegrable d b),
    ← integral_add_adjacent_intervals (hf.intervalIntegrable a c) (hf.intervalIntegrable c d),
    hi1, hi2, zero_add, add_zero]

private lemma disj_of_le (a b A B : ℝ) (h : b ≤ A ∨ B ≤ a) {s : ℝ} (hs : s ∈ Ioo a b) :
    s ∉ Icc A B := fun hs' ↦ by rcases h with h | h <;> linarith [hs.1, hs.2, hs'.1, hs'.2]

private lemma disj2 {f : ℝ → ℝ} {T a b A₁ B₁ A₂ B₂ : ℝ} (h0 : 0 ≤ a) (hb : b ≤ T)
    (hf : ∀ t ∈ Icc 0 T, t ∉ Icc A₁ B₁ → t ∉ Icc A₂ B₂ → f t = 0)
    (h1 : b ≤ A₁ ∨ B₁ ≤ a) (h2 : b ≤ A₂ ∨ B₂ ≤ a) : ∀ s ∈ Ioo a b, f s = 0 :=
  fun s hs ↦ hf s ⟨h0.trans hs.1.le, hs.2.le.trans hb⟩
    (disj_of_le a b A₁ B₁ h1 hs) (disj_of_le a b A₂ B₂ h2 hs)

private lemma disj3 {f : ℝ → ℝ} {T a b A₁ B₁ A₂ B₂ A₃ B₃ : ℝ} (h0 : 0 ≤ a) (hb : b ≤ T)
    (hf : ∀ t ∈ Icc 0 T, t ∉ Icc A₁ B₁ → t ∉ Icc A₂ B₂ → t ∉ Icc A₃ B₃ → f t = 0)
    (h1 : b ≤ A₁ ∨ B₁ ≤ a) (h2 : b ≤ A₂ ∨ B₂ ≤ a) (h3 : b ≤ A₃ ∨ B₃ ≤ a) :
    ∀ s ∈ Ioo a b, f s = 0 :=
  fun s hs ↦ hf s ⟨h0.trans hs.1.le, hs.2.le.trans hb⟩ (disj_of_le a b A₁ B₁ h1 hs)
    (disj_of_le a b A₂ B₂ h2 hs) (disj_of_le a b A₃ B₃ h3 hs)

private lemma alphaShear_pos {lam A : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    0 < (alphaShear lam A p).1 ∧ 0 < (alphaShear lam A p).2 := ⟨mul_pos hp.1 (exp_pos _), hp.2⟩

private lemma betaShear_pos {lam B : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    0 < (betaShear lam B p).1 ∧ 0 < (betaShear lam B p).2 := ⟨hp.1, mul_pos hp.2 (exp_pos _)⟩

private lemma flow_alpha_step {lam a b c d : ℝ} {α β : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hβ0 : ∀ s ∈ Ioo a d, β s = 0) (hαl : ∀ s ∈ Ioo a b, α s = 0)
    (hαr : ∀ s ∈ Ioo c d, α s = 0) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β a d p = alphaShear lam (∫ s in b..c, α s) p := by
  rw [volterraFlow_on_beta_zero hα hβ
      (vanish_on_uIcc_of_Ioo (hab.trans_lt (hbc.trans_le hcd)) hβ hβ0) hp,
    integral_eq_subinterval_of_vanish hα hab hbc hcd hαl hαr]

private lemma flow_beta_step {lam a b c d : ℝ} {α β : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hα0 : ∀ s ∈ Ioo a d, α s = 0) (hβl : ∀ s ∈ Ioo a b, β s = 0)
    (hβr : ∀ s ∈ Ioo c d, β s = 0) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β a d p = betaShear lam (∫ s in b..c, β s) p := by
  rw [volterraFlow_on_alpha_zero hα hβ
      (vanish_on_uIcc_of_Ioo (hab.trans_lt (hbc.trans_le hcd)) hα hα0) hp,
    integral_eq_subinterval_of_vanish hβ hab hbc hcd hβl hβr]

/-- Fixed-point equivalence for `singleHumpMapAB lam A₂ B₂ ∘ singleHumpMapAB lam A₁ B₁` on
`posQuadrant` via `(ii.46)` and `phiLim2x2`. -/
theorem singleHumpMapAB_comp_fixed_iff {A₁ A₂ B₁ B₂ lam : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hlam : lam ≠ 0) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    singleHumpMapAB lam A₂ B₂ (singleHumpMapAB lam A₁ B₁ p) = p ↔
      p.1 = (B₁ + B₂) / (B₂ + B₁ * exp ((1 - p.2) * lam * A₁)) ∧
        phiLim2x2 A₁ A₂ B₁ B₂ lam p.2 = 0 := by
  set u₀ := p.1; set v₀ := p.2
  set E := exp ((1 - v₀) * lam * A₁); set D := B₂ + B₁ * E
  have hD : 0 < D := by positivity
  set u₁ := u₀ * E; set v₁ := v₀ * exp ((u₁ - 1) * lam * B₁)
  set u₂ := u₁ * exp ((1 - v₁) * lam * A₂); set v₂ := v₁ * exp ((u₂ - 1) * lam * B₂)
  change (u₂, v₂) = (u₀, v₀) ↔ _; rw [Prod.ext_iff]; dsimp only
  have hu2_eq : u₂ = u₀ * exp ((1 - v₀) * lam * A₁ + (1 - v₁) * lam * A₂) := by
    dsimp [u₂, u₁, E]; rw [mul_assoc, exp_add]
  have hv2_eq : v₂ = v₀ * exp ((u₁ - 1) * lam * B₁ + (u₂ - 1) * lam * B₂) := by
    dsimp [v₂, v₁]; rw [mul_assoc, exp_add]
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hphi⟩ ↦ ?_⟩
  · have he1 : (1 - v₀) * lam * A₁ + (1 - v₁) * lam * A₂ = 0 :=
      (exp_eq_one_iff _).mp (mul_left_cancel₀ hp.1.ne' (by rw [← hu2_eq, hu, mul_one]))
    have he2 : (u₁ - 1) * lam * B₁ + (u₀ - 1) * lam * B₂ = 0 := (exp_eq_one_iff _).mp
      (mul_left_cancel₀ hp.2.ne' (by rw [← hu, ← hv2_eq, hv, mul_one]))
    have hA_rel : (1 - v₀) * A₁ = (v₁ - 1) * A₂ := by
      have hm : ((1 - v₀) * A₁ + (1 - v₁) * A₂) * lam = 0 := by linear_combination he1
      linarith [(mul_eq_zero.mp hm).resolve_right hlam]
    have hB_rel : (u₁ - 1) * B₁ = (1 - u₀) * B₂ := by
      have hm : ((u₁ - 1) * B₁ + (u₀ - 1) * B₂) * lam = 0 := by linear_combination he2
      linarith [(mul_eq_zero.mp hm).resolve_right hlam]
    have hu0 : u₀ = (B₁ + B₂) / D :=
      eq_div_of_mul_eq hD.ne' (by dsimp [D, u₁] at hB_rel ⊢; linarith)
    have hu1_sub : u₁ - 1 = B₂ * (E - 1) / (B₁ * E + B₂) := by
      dsimp [u₁]; rw [hu0, show B₁ * E + B₂ = D by dsimp [D]; ring]; field_simp [hD.ne']
      dsimp [D]; ring
    refine ⟨hu0, ?_⟩
    rw [phiLim2x2_apply, show B₂ * (exp ((1 - v₀) * lam * A₁) - 1) /
      (B₁ * exp ((1 - v₀) * lam * A₁) + B₂) = u₁ - 1 from hu1_sub.symm]
    dsimp [v₁] at hA_rel; linarith
  · have hu1_sub : u₁ - 1 = B₂ * (E - 1) / (B₁ * E + B₂) := by
      dsimp [u₁]; rw [hu, show B₁ * E + B₂ = D by dsimp [D]; ring]; field_simp [hD.ne']
      dsimp [D]; ring
    have hA_rel : (1 - v₀) * A₁ = (v₁ - 1) * A₂ := by
      rw [phiLim2x2_apply, show B₂ * (exp ((1 - v₀) * lam * A₁) - 1) /
        (B₁ * exp ((1 - v₀) * lam * A₁) + B₂) = u₁ - 1 from hu1_sub.symm] at hphi
      dsimp [v₁]; linarith
    have hu_out : u₂ = u₀ := by
      rw [hu2_eq, show (1 - v₀) * lam * A₁ + (1 - v₁) * lam * A₂ =
        ((1 - v₀) * A₁ - (v₁ - 1) * A₂) * lam by ring, hA_rel, sub_self, zero_mul, exp_zero,
        mul_one]
    have hB_rel : (u₁ - 1) * B₁ + (u₀ - 1) * B₂ = 0 := by
      dsimp [u₁]; rw [hu]; field_simp [hD.ne']; dsimp [D]; ring
    exact ⟨hu_out, by rw [hv2_eq, hu_out, show (u₁ - 1) * lam * B₁ + (u₀ - 1) * lam * B₂ =
      ((u₁ - 1) * B₁ + (u₀ - 1) * B₂) * lam by ring, hB_rel, zero_mul, exp_zero, mul_one]⟩

/-- Fixed-point equivalence for `singleHumpMapBA lam A₂ B₂ ∘ singleHumpMapBA lam A₁ B₁` on
`posQuadrant` via `psiLim2x2`. -/
theorem singleHumpMapBA_comp_fixed_iff {A₁ A₂ B₁ B₂ lam : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hlam : lam ≠ 0) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    singleHumpMapBA lam A₂ B₂ (singleHumpMapBA lam A₁ B₁ p) = p ↔
      p.2 = (A₁ + A₂) / (A₂ + A₁ * exp ((p.1 - 1) * lam * B₁)) ∧
        psiLim2x2 A₁ A₂ B₁ B₂ lam p.1 = 0 := by
  have hswap : (singleHumpMapBA lam A₂ B₂ (singleHumpMapBA lam A₁ B₁ p)).swap =
      singleHumpMapAB (-lam) B₂ A₂ (singleHumpMapAB (-lam) B₁ A₁ p.swap) := by
    ext <;> simp only [Prod.fst_swap, Prod.snd_swap, singleHumpMapBA_apply, singleHumpMapAB_apply,
      alphaShear_apply, betaShear_apply] <;> ring_nf
  have hsw : singleHumpMapBA lam A₂ B₂ (singleHumpMapBA lam A₁ B₁ p) = p ↔
      singleHumpMapAB (-lam) B₂ A₂ (singleHumpMapAB (-lam) B₁ A₁ p.swap) = p.swap := by
    rw [← Prod.swap_inj, hswap]
  rw [hsw, singleHumpMapAB_comp_fixed_iff hA₁ hA₂ (neg_ne_zero.mpr hlam) ⟨hp.2, hp.1⟩,
    psiLim2x2_eq_phiLim2x2]
  simp only [Prod.fst_swap, Prod.snd_swap, show (1 - p.1) * (-lam) * B₁ = (p.1 - 1) * lam * B₁
    by ring]

private noncomputable def equivZerosOfConj {T lam : ℝ} {α β : ℝ → ℝ} (hlam : 0 < lam)
    (hw : AdmissibleWeights T α β) (toS invS F : ℝ × ℝ → ℝ × ℝ)
    (mkFromCoord : ℝ → ℝ × ℝ) (coord : ℝ × ℝ → ℝ) (φ : ℝ → ℝ)
    (hSL : ∀ p, invS (toS p) = p) (hSR : ∀ q, toS (invS q) = q)
    (hSpos : ∀ p, 0 < p.1 ∧ 0 < p.2 → 0 < (toS p).1 ∧ 0 < (toS p).2)
    (hinvPos : ∀ q, 0 < q.1 ∧ 0 < q.2 → 0 < (invS q).1 ∧ 0 < (invS q).2)
    (hP : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β (toS p) = toS (F p))
    (hFiff : ∀ p, 0 < p.1 ∧ 0 < p.2 → (F p = p ↔ p = mkFromCoord (coord p) ∧ φ (coord p) = 0))
    (hmkPos : ∀ x, 0 < x → 0 < (mkFromCoord x).1 ∧ 0 < (mkFromCoord x).2)
    (hcoordMk : ∀ x, coord (mkFromCoord x) = x) (hcoordS : ∀ p, coord (toS p) = coord p)
    (hcoordPos : ∀ p, 0 < p.1 ∧ 0 < p.2 → 0 < coord p) :
    {z : ℝ → ℝ × ℝ // IsCoexistenceState T lam α β z} ≃ {x : ℝ // 0 < x ∧ φ x = 0} :=
  have hSinj : Injective toS := (show LeftInverse invS toS from hSL).injective
  have hfix (p : ℝ × ℝ) (hp : 0 < p.1 ∧ 0 < p.2) :
      volterraPoincareMap T lam α β (toS p) = toS p ↔ F p = p := by rw [hP p hp, hSinj.eq_iff]
  let E : {z₀ : ℝ × ℝ // (0 < z₀.1 ∧ 0 < z₀.2) ∧ (volterraPoincareMap T lam α β)^[1] z₀ = z₀} ≃
      {x : ℝ // 0 < x ∧ φ x = 0} :=
    { toFun := fun q ↦
        let p := invS q.1; have hp := hinvPos q.1 q.2.1; have hqp : toS p = q.1 := hSR q.1
        have hfp := (hfix p hp).mp (by simpa [hqp] using q.2.2)
        ⟨coord q.1, hcoordPos q.1 q.2.1, by rw [← hqp, hcoordS]; exact ((hFiff p hp).mp hfp).2⟩
      invFun := fun x ↦
        let p := mkFromCoord x.1; have hp := hmkPos x.1 x.2.1
        have hfp : F p = p :=
          (hFiff p hp).mpr ⟨by simp [p, hcoordMk], by simp [p, hcoordMk, x.2.2]⟩
        ⟨toS p, hSpos p hp, by simpa using (hfix p hp).mpr hfp⟩
      left_inv := fun q ↦ Subtype.ext <| by
        set p := invS q.1; have hp := hinvPos q.1 q.2.1; have hqp : toS p = q.1 := hSR q.1
        have hfp := (hfix p hp).mp (by simpa [hqp] using q.2.2)
        change toS (mkFromCoord (coord q.1)) = q.1
        rw [← hqp, hcoordS, ← ((hFiff p hp).mp hfp).1]
      right_inv := fun _ ↦ Subtype.ext <| by
        change coord (toS (mkFromCoord _)) = _; rw [hcoordS, hcoordMk] }
  (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by
    simp only [Equiv.refl_apply, Nat.cast_one, one_mul]).trans
    ((coexistenceStateEquivFixedPoints hlam.le hw le_rfl).trans E)

private lemma u0_pair_eq_one_iff {B₁ B₂ lam A x : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    ((B₁ + B₂) / (B₂ + B₁ * exp ((1 - x) * lam * A)), x) = (1, 1) ↔ x = 1 := by
  refine ⟨fun h ↦ (Prod.mk.inj h).2, fun hx ↦ Prod.ext ?_ hx⟩
  rw [hx, sub_self, zero_mul, zero_mul, exp_zero, mul_one, add_comm]
  exact div_self (add_pos hB₂ hB₁).ne'

private lemma v0_pair_eq_one_iff {A₁ A₂ lam B x : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    (x, (A₁ + A₂) / (A₂ + A₁ * exp ((x - 1) * lam * B))) = (1, 1) ↔ x = 1 := by
  refine ⟨fun h ↦ (Prod.mk.inj h).1, fun hx ↦ Prod.ext hx ?_⟩
  rw [hx, sub_self, zero_mul, zero_mul, exp_zero, mul_one, add_comm]
  exact div_self (add_pos hA₂ hA₁).ne'

private lemma nontrivial_of_equiv_pair {T lam : ℝ} {α β : ℝ → ℝ} {φ : ℝ → ℝ}
    (E : {z : ℝ → ℝ × ℝ // IsCoexistenceState T lam α β z} ≃ {x : ℝ // 0 < x ∧ φ x = 0})
    (h_one : ∀ x : {x : ℝ // 0 < x ∧ φ x = 0}, (E.symm x).1 0 = (1, 1) ↔ x.1 = 1)
    {x₁ x₂ : ℝ} (hx1_pos : 0 < x₁) (hx1_lt1 : x₁ < 1) (hx1_z : φ x₁ = 0)
    (hx2_gt1 : 1 < x₂) (hx2_z : φ x₂ = 0) :
    ∃ z₁ z₂, z₁ ≠ z₂ ∧ IsNontrivialCoexistenceState T lam α β z₁ ∧
      IsNontrivialCoexistenceState T lam α β z₂ := by
  let r₁ : {x : ℝ // 0 < x ∧ φ x = 0} := ⟨x₁, hx1_pos, hx1_z⟩
  let r₂ : {x : ℝ // 0 < x ∧ φ x = 0} := ⟨x₂, zero_lt_one.trans hx2_gt1, hx2_z⟩
  have hne : E.symm r₁ ≠ E.symm r₂ := fun h ↦ by
    have := congrArg (fun p : {x : ℝ // 0 < x ∧ φ x = 0} ↦ p.1) (E.symm.injective h); linarith
  exact ⟨(E.symm r₁).1, (E.symm r₂).1, fun h ↦ hne (Subtype.ext h),
    ⟨(E.symm r₁).2, mt (h_one r₁).mp hx1_lt1.ne⟩,
    ⟨(E.symm r₂).2, mt (h_one r₂).mp hx2_gt1.ne'⟩⟩

private lemma disj_Ioo {f : ℝ → ℝ} {d a b A₁ B₁ A₂ B₂ : ℝ} (h0 : 0 ≤ a) (hb : b ≤ d)
    (hf : ∀ t ∈ Ioo 0 d, t ∉ Icc A₁ B₁ → t ∉ Icc A₂ B₂ → f t = 0)
    (h1 : b ≤ A₁ ∨ B₁ ≤ a) (h2 : b ≤ A₂ ∨ B₂ ≤ a) : ∀ s ∈ Ioo a b, f s = 0 :=
  fun s hs ↦ hf s ⟨h0.trans_lt hs.1, hs.2.trans_le hb⟩
    (disj_of_le a b A₁ B₁ h1 hs) (disj_of_le a b A₂ B₂ h2 hs)

private lemma flow_ABAB {d t01 t11 t21 t31 t02 t12 t22 t32 lam : ℝ} {α β : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hαc : Continuous α) (hβc : Continuous β) (hαn : ∀ s, 0 ≤ α s)
    (hβn : ∀ s, 0 ≤ β s) (ht01 : 0 ≤ t01) (ht11 : t01 < t11) (ht12 : t11 ≤ t21)
    (ht21 : t21 < t31) (ht30 : t31 ≤ t02) (ht02 : t02 < t12) (ht12' : t12 ≤ t22)
    (ht22 : t22 < t32) (ht32 : t32 ≤ d)
    (hα : ∀ t ∈ Ioo 0 d, t ∉ Icc t01 t11 → t ∉ Icc t02 t12 → α t = 0)
    (hβ : ∀ t ∈ Ioo 0 d, t ∉ Icc t21 t31 → t ∉ Icc t22 t32 → β t = 0)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β 0 d p =
      singleHumpMapAB lam (∫ s in t02..t12, α s) (∫ s in t22..t32, β s)
        (singleHumpMapAB lam (∫ s in t01..t11, α s) (∫ s in t21..t31, β s) p) := by
  rw [← volterraFlow_comp hlam hαc hβc hαn hβn 0 t12 d p,
    ← volterraFlow_comp hlam hαc hβc hαn hβn 0 t31 t12 p,
    ← volterraFlow_comp hlam hαc hβc hαn hβn 0 t11 t31 p,
    flow_alpha_step hαc hβc ht01 ht11 le_rfl
      (disj_Ioo le_rfl (by linarith) hβ (.inl (by linarith)) (.inl (by linarith)))
      (disj_Ioo le_rfl (by linarith) hα (.inl le_rfl) (.inl (by linarith)))
      (fun _ hs ↦ by linarith [hs.1, hs.2]) hp,
    flow_beta_step hαc hβc ht12 ht21 le_rfl
      (disj_Ioo (by linarith) (by linarith) hα (.inr le_rfl) (.inl (by linarith)))
      (disj_Ioo (by linarith) (by linarith) hβ (.inl le_rfl) (.inl (by linarith)))
      (fun _ hs ↦ by linarith [hs.1, hs.2]) (alphaShear_pos hp),
    flow_alpha_step hαc hβc ht30 ht02 le_rfl
      (disj_Ioo (by linarith) (by linarith) hβ (.inr le_rfl) (.inl ht12'))
      (disj_Ioo (by linarith) (by linarith) hα (.inr (by linarith)) (.inl le_rfl))
      (fun _ hs ↦ by linarith [hs.1, hs.2]) (betaShear_pos (alphaShear_pos hp)),
    flow_beta_step hαc hβc ht12' ht22 ht32
      (disj_Ioo (by linarith) le_rfl hα (.inr (by linarith)) (.inr le_rfl))
      (disj_Ioo (by linarith) (by linarith) hβ (.inr (by linarith)) (.inl le_rfl))
      (disj_Ioo (by linarith) le_rfl hβ (.inr (by linarith)) (.inr le_rfl))
      (alphaShear_pos (betaShear_pos (alphaShear_pos hp)))]; rfl

private lemma flow_BABA {d t01 t11 t21 t31 t02 t12 t22 t32 lam : ℝ} {α β : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hαc : Continuous α) (hβc : Continuous β) (hαn : ∀ s, 0 ≤ α s)
    (hβn : ∀ s, 0 ≤ β s) (ht01 : 0 ≤ t01) (ht11 : t01 < t11) (ht12 : t11 ≤ t21)
    (ht21 : t21 < t31) (ht30 : t31 ≤ t02) (ht02 : t02 < t12) (ht12' : t12 ≤ t22)
    (ht22 : t22 < t32) (ht32 : t32 ≤ d)
    (hβ : ∀ t ∈ Ioo 0 d, t ∉ Icc t01 t11 → t ∉ Icc t02 t12 → β t = 0)
    (hα : ∀ t ∈ Ioo 0 d, t ∉ Icc t21 t31 → t ∉ Icc t22 t32 → α t = 0)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β 0 d p =
      singleHumpMapBA lam (∫ s in t22..t32, α s) (∫ s in t02..t12, β s)
        (singleHumpMapBA lam (∫ s in t21..t31, α s) (∫ s in t01..t11, β s) p) := by
  rw [← volterraFlow_comp hlam hαc hβc hαn hβn 0 t12 d p,
    ← volterraFlow_comp hlam hαc hβc hαn hβn 0 t31 t12 p,
    ← volterraFlow_comp hlam hαc hβc hαn hβn 0 t11 t31 p,
    flow_beta_step hαc hβc ht01 ht11 le_rfl
      (disj_Ioo le_rfl (by linarith) hα (.inl (by linarith)) (.inl (by linarith)))
      (disj_Ioo le_rfl (by linarith) hβ (.inl le_rfl) (.inl (by linarith)))
      (fun _ hs ↦ by linarith [hs.1, hs.2]) hp,
    flow_alpha_step hαc hβc ht12 ht21 le_rfl
      (disj_Ioo (by linarith) (by linarith) hβ (.inr le_rfl) (.inl (by linarith)))
      (disj_Ioo (by linarith) (by linarith) hα (.inl le_rfl) (.inl (by linarith)))
      (fun _ hs ↦ by linarith [hs.1, hs.2]) (betaShear_pos hp),
    flow_beta_step hαc hβc ht30 ht02 le_rfl
      (disj_Ioo (by linarith) (by linarith) hα (.inr le_rfl) (.inl ht12'))
      (disj_Ioo (by linarith) (by linarith) hβ (.inr (by linarith)) (.inl le_rfl))
      (fun _ hs ↦ by linarith [hs.1, hs.2]) (alphaShear_pos (betaShear_pos hp)),
    flow_alpha_step hαc hβc ht12' ht22 ht32
      (disj_Ioo (by linarith) le_rfl hβ (.inr (by linarith)) (.inr le_rfl))
      (disj_Ioo (by linarith) (by linarith) hα (.inr (by linarith)) (.inl le_rfl))
      (disj_Ioo (by linarith) le_rfl hα (.inr (by linarith)) (.inr le_rfl))
      (betaShear_pos (alphaShear_pos (betaShear_pos hp)))]; rfl

section II41
variable {T t01 t11 t21 t31 t02 t12 t22 t32 : ℝ} {α β : ℝ → ℝ}
  (hw : AdmissibleWeights T α β)
  (ht01 : 0 ≤ t01) (ht11 : t01 < t11) (ht12 : t11 ≤ t21) (ht21 : t21 < t31)
  (ht30 : t31 ≤ t02) (ht02 : t02 < t12) (ht12' : t12 ≤ t22) (ht22 : t22 < t32) (ht32 : t32 ≤ T)
  (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t01 t11 → t ∉ Icc t02 t12 → α t = 0)
  (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t21 t31 → t ∉ Icc t22 t32 → β t = 0)
include hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht32 hα hβ

/-- Period-`T` Poincaré map for the `(ii.41)` `2+2` configuration equals
`singleHumpMapAB lam A₂ B₂ ∘ singleHumpMapAB lam A₁ B₁` on `posQuadrant`. -/
theorem volterraPoincareMap_eq_singleHumpMapAB_comp {lam : ℝ} (hlam : 0 ≤ lam)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraPoincareMap T lam α β p =
      singleHumpMapAB lam (∫ s in t02..t12, α s) (∫ s in t22..t32, β s)
        (singleHumpMapAB lam (∫ s in t01..t11, α s) (∫ s in t21..t31, β s) p) :=
  (volterraPoincareMap_apply T lam α β p).trans <|
    flow_ABAB hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg ht01 ht11 ht12 ht21 ht30 ht02
      ht12' ht22 ht32 (fun t ht ↦ hα t ⟨ht.1.le, ht.2.le⟩) (fun t ht ↦ hβ t ⟨ht.1.le, ht.2.le⟩) hp

/-- Explicit bijection between `T`-periodic coexistence states under `(ii.41)` and positive
zeros of `phiLim2x2`. -/
noncomputable def coexistenceStateEquivPhiZeros_ii41 {lam : ℝ} (hlam : 0 < lam)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s) :
    {z : ℝ → ℝ × ℝ // IsCoexistenceState T lam α β z} ≃
      {x : ℝ // 0 < x ∧
        phiLim2x2 (∫ s in t01..t11, α s) (∫ s in t02..t12, α s)
          (∫ s in t21..t31, β s) (∫ s in t22..t32, β s) lam x = 0} :=
  let A₁ := ∫ s in t01..t11, α s; let A₂ := ∫ s in t02..t12, α s
  let B₁ := ∫ s in t21..t31, β s; let B₂ := ∫ s in t22..t32, β s
  let u₀Fn : ℝ → ℝ := fun x ↦ (B₁ + B₂) / (B₂ + B₁ * exp ((1 - x) * lam * A₁))
  equivZerosOfConj hlam hw (fun p ↦ p) (fun p ↦ p)
    (fun p ↦ singleHumpMapAB lam A₂ B₂ (singleHumpMapAB lam A₁ B₁ p))
    (fun x ↦ (u₀Fn x, x)) Prod.snd (phiLim2x2 A₁ A₂ B₁ B₂ lam)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ h ↦ h)
    (fun _ hp ↦ volterraPoincareMap_eq_singleHumpMapAB_comp hw ht01 ht11 ht12 ht21 ht30
      ht02 ht12' ht22 ht32 hα hβ hlam.le hp)
    (fun p hp ↦ (singleHumpMapAB_comp_fixed_iff hB₁ hB₂ hlam.ne' hp).trans
      ⟨fun ⟨h1, h2⟩ ↦ ⟨Prod.ext h1 rfl, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨congrArg Prod.fst h1, h2⟩⟩)
    (fun _ hx ↦ ⟨by dsimp [u₀Fn]; positivity, hx⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ hp ↦ hp.2

/-- Forward evaluation of `coexistenceStateEquivPhiZeros_ii41` at `t = 0`. -/
theorem coexistenceStateEquivPhiZeros_ii41_apply {lam : ℝ} (hlam : 0 < lam)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s)
    (z : {z : ℝ → ℝ × ℝ // IsCoexistenceState T lam α β z}) :
    (coexistenceStateEquivPhiZeros_ii41 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht32
      hα hβ hlam hB₁ hB₂ z).1 = (z.1 0).2 := by
  rfl

/-- Initial value at `t = 0` of the `(ii.41)` inverse map. -/
theorem coexistenceStateEquivPhiZeros_ii41_symm_zero {lam : ℝ} (hlam : 0 < lam)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s)
    (x : {x : ℝ // 0 < x ∧ phiLim2x2 (∫ s in t01..t11, α s) (∫ s in t02..t12, α s)
      (∫ s in t21..t31, β s) (∫ s in t22..t32, β s) lam x = 0}) :
    ((coexistenceStateEquivPhiZeros_ii41 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht32
      hα hβ hlam hB₁ hB₂).symm x).1 0 =
      (((∫ s in t21..t31, β s) + (∫ s in t22..t32, β s)) /
        ((∫ s in t22..t32, β s) + (∫ s in t21..t31, β s) * exp ((1 - x.1) * lam *
          (∫ s in t01..t11, α s))), x.1) := by
  dsimp only [coexistenceStateEquivPhiZeros_ii41, equivZerosOfConj]
  exact volterraFlow_init lam α β 0
    ⟨div_pos (add_pos hB₁ hB₂) (add_pos hB₂ (mul_pos hB₁ (exp_pos _))), x.2.1⟩

/-- Theorem 2.7 (`(ii.41)` case): for `lam > lamCrit2x2`, there exist at least two distinct
nontrivial `T`-periodic coexistence states. -/
theorem theorem2_7_existence_ii41 {lam : ℝ}
    (hA₁ : 0 < ∫ s in t01..t11, α s) (hA₂ : 0 < ∫ s in t02..t12, α s)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s)
    (hlam : lamCrit2x2 (∫ s in t01..t11, α s) (∫ s in t02..t12, α s)
      (∫ s in t21..t31, β s) (∫ s in t22..t32, β s) < lam) :
    ∃ z₁ z₂, z₁ ≠ z₂ ∧ IsNontrivialCoexistenceState T lam α β z₁ ∧
      IsNontrivialCoexistenceState T lam α β z₂ := by
  have hlam_pos : 0 < lam := (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂).trans hlam
  obtain ⟨⟨xm, hxm, hzm⟩, ⟨xp, hxp, hzp⟩⟩ := exists_two_roots_phiLim2x2 hA₁ hA₂ hB₁ hB₂ hlam
  let E := coexistenceStateEquivPhiZeros_ii41 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
    ht22 ht32 hα hβ hlam_pos hB₁ hB₂
  refine nontrivial_of_equiv_pair E (fun x ↦ ?_) hxm.1 hxm.2 hzm hxp.1 hzp
  rw [coexistenceStateEquivPhiZeros_ii41_symm_zero]
  exact u0_pair_eq_one_iff hB₁ hB₂

end II41

section II42
variable {T t01 t11 t21 t31 t02 t12 t22 t32 : ℝ} {α β : ℝ → ℝ}
  (hw : AdmissibleWeights T α β)
  (ht01 : 0 ≤ t01) (ht11 : t01 < t11) (ht12 : t11 ≤ t21) (ht21 : t21 < t31)
  (ht30 : t31 ≤ t02) (ht02 : t02 < t12) (ht12' : t12 ≤ t22) (ht22 : t22 < t32) (ht32 : t32 ≤ T)
  (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t01 t11 → t ∉ Icc t02 t12 → β t = 0)
  (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t21 t31 → t ∉ Icc t22 t32 → α t = 0)
include hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht32 hβ hα

/-- Period-`T` Poincaré map for the `(ii.42)` `2+2` configuration equals
`singleHumpMapBA lam A₂ B₂ ∘ singleHumpMapBA lam A₁ B₁` on `posQuadrant`. -/
theorem volterraPoincareMap_eq_singleHumpMapBA_comp {lam : ℝ} (hlam : 0 ≤ lam)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraPoincareMap T lam α β p =
      singleHumpMapBA lam (∫ s in t22..t32, α s) (∫ s in t02..t12, β s)
        (singleHumpMapBA lam (∫ s in t21..t31, α s) (∫ s in t01..t11, β s) p) :=
  (volterraPoincareMap_apply T lam α β p).trans <|
    flow_BABA hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg ht01 ht11 ht12 ht21 ht30 ht02
      ht12' ht22 ht32 (fun t ht ↦ hβ t ⟨ht.1.le, ht.2.le⟩) (fun t ht ↦ hα t ⟨ht.1.le, ht.2.le⟩) hp

/-- Explicit bijection between `T`-periodic coexistence states under `(ii.42)` and positive
zeros of `psiLim2x2`. -/
noncomputable def coexistenceStateEquivPsiZeros_ii42 {lam : ℝ} (hlam : 0 < lam)
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s) :
    {z : ℝ → ℝ × ℝ // IsCoexistenceState T lam α β z} ≃
      {x : ℝ // 0 < x ∧
        psiLim2x2 (∫ s in t21..t31, α s) (∫ s in t22..t32, α s)
          (∫ s in t01..t11, β s) (∫ s in t02..t12, β s) lam x = 0} :=
  let A₁ := ∫ s in t21..t31, α s; let A₂ := ∫ s in t22..t32, α s
  let B₁ := ∫ s in t01..t11, β s; let B₂ := ∫ s in t02..t12, β s
  let v₀Fn : ℝ → ℝ := fun x ↦ (A₁ + A₂) / (A₂ + A₁ * exp ((x - 1) * lam * B₁))
  equivZerosOfConj hlam hw (fun p ↦ p) (fun p ↦ p)
    (fun p ↦ singleHumpMapBA lam A₂ B₂ (singleHumpMapBA lam A₁ B₁ p))
    (fun x ↦ (x, v₀Fn x)) Prod.fst (psiLim2x2 A₁ A₂ B₁ B₂ lam)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ h ↦ h) (fun _ h ↦ h)
    (fun _ hp ↦ volterraPoincareMap_eq_singleHumpMapBA_comp hw ht01 ht11 ht12 ht21 ht30
      ht02 ht12' ht22 ht32 hβ hα hlam.le hp)
    (fun p hp ↦ (singleHumpMapBA_comp_fixed_iff hA₁ hA₂ hlam.ne' hp).trans
      ⟨fun ⟨h1, h2⟩ ↦ ⟨Prod.ext rfl h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨congrArg Prod.snd h1, h2⟩⟩)
    (fun _ hx ↦ ⟨hx, by dsimp [v₀Fn]; positivity⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ hp ↦ hp.1

/-- Forward evaluation of `coexistenceStateEquivPsiZeros_ii42` at `t = 0`. -/
theorem coexistenceStateEquivPsiZeros_ii42_apply {lam : ℝ} (hlam : 0 < lam)
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s)
    (z : {z : ℝ → ℝ × ℝ // IsCoexistenceState T lam α β z}) :
    (coexistenceStateEquivPsiZeros_ii42 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht32
      hβ hα hlam hA₁ hA₂ z).1 = (z.1 0).1 := by
  rfl

/-- Initial value at `t = 0` of the `(ii.42)` inverse map. -/
theorem coexistenceStateEquivPsiZeros_ii42_symm_zero {lam : ℝ} (hlam : 0 < lam)
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s)
    (x : {x : ℝ // 0 < x ∧ psiLim2x2 (∫ s in t21..t31, α s) (∫ s in t22..t32, α s)
      (∫ s in t01..t11, β s) (∫ s in t02..t12, β s) lam x = 0}) :
    ((coexistenceStateEquivPsiZeros_ii42 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht32
      hβ hα hlam hA₁ hA₂).symm x).1 0 =
      (x.1, ((∫ s in t21..t31, α s) + (∫ s in t22..t32, α s)) /
        ((∫ s in t22..t32, α s) + (∫ s in t21..t31, α s) * exp ((x.1 - 1) * lam *
          (∫ s in t01..t11, β s)))) := by
  dsimp only [coexistenceStateEquivPsiZeros_ii42, equivZerosOfConj]
  exact volterraFlow_init lam α β 0
    ⟨x.2.1, div_pos (add_pos hA₁ hA₂) (add_pos hA₂ (mul_pos hA₁ (exp_pos _)))⟩

/-- Theorem 2.7 (`(ii.42)` case): for `lam > lamCrit2x2`, there exist at least two distinct
nontrivial `T`-periodic coexistence states. -/
theorem theorem2_7_existence_ii42 {lam : ℝ}
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s)
    (hB₁ : 0 < ∫ s in t01..t11, β s) (hB₂ : 0 < ∫ s in t02..t12, β s)
    (hlam : lamCrit2x2 (∫ s in t21..t31, α s) (∫ s in t22..t32, α s)
      (∫ s in t01..t11, β s) (∫ s in t02..t12, β s) < lam) :
    ∃ z₁ z₂, z₁ ≠ z₂ ∧ IsNontrivialCoexistenceState T lam α β z₁ ∧
      IsNontrivialCoexistenceState T lam α β z₂ := by
  have hlam_pos : 0 < lam := (lamCrit2x2_pos hA₁ hA₂ hB₁ hB₂).trans hlam
  obtain ⟨⟨xm, hxm, hzm⟩, ⟨xp, hxp, hzp⟩⟩ := exists_two_roots_psiLim2x2 hA₁ hA₂ hB₁ hB₂ hlam
  let E := coexistenceStateEquivPsiZeros_ii42 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
    ht22 ht32 hβ hα hlam_pos hA₁ hA₂
  refine nontrivial_of_equiv_pair E (fun x ↦ ?_) hxm.1 hxm.2 hzm hxp.1 hzp
  rw [coexistenceStateEquivPsiZeros_ii42_symm_zero]
  exact v0_pair_eq_one_iff hA₁ hA₂

end II42

/-! ### 3. Asymmetric `3+2` (`(ii.53)`) and `2+3` (`(ii.54)`) Reductions -/

section II53
variable {T t01 t11 t21 t31 t02 t12 t22 t32 t03 t13 : ℝ} {α β : ℝ → ℝ}
  (hw : AdmissibleWeights T α β)
  (ht01 : 0 ≤ t01) (ht11 : t01 < t11) (ht12 : t11 ≤ t21) (ht21 : t21 < t31)
  (ht30 : t31 ≤ t02) (ht02 : t02 < t12) (ht12' : t12 ≤ t22) (ht22 : t22 < t32)
  (ht33 : t32 ≤ t03) (ht03 : t03 < t13) (ht13 : t13 ≤ T)
  (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t01 t11 → t ∉ Icc t02 t12 → t ∉ Icc t03 t13 → α t = 0)
  (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t21 t31 → t ∉ Icc t22 t32 → β t = 0)
include hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht33 ht03 ht13 hα hβ

/-- Period-`T` Poincaré map for `(ii.53)` (`k = 3, ℓ = 2`) conjugates via `alphaShear lam A₃` to
the `(ii.41)` map with `(A₁ + A₃, A₂, B₁, B₂)`. -/
theorem volterraPoincareMap_ii53_conj {lam : ℝ} (hlam : 0 ≤ lam)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    let A₁ := ∫ s in t01..t11, α s; let A₂ := ∫ s in t02..t12, α s
    let A₃ := ∫ s in t03..t13, α s
    let B₁ := ∫ s in t21..t31, β s; let B₂ := ∫ s in t22..t32, β s
    volterraPoincareMap T lam α β p =
      alphaShear lam A₃ (singleHumpMapAB lam A₂ B₂ (singleHumpMapAB lam A₁ B₁ p)) ∧
    volterraPoincareMap T lam α β (alphaShear lam A₃ p) =
      alphaShear lam A₃ (singleHumpMapAB lam A₂ B₂ (singleHumpMapAB lam (A₁ + A₃) B₁ p)) := by
  intro A₁ A₂ A₃ B₁ B₂
  have h1 := hw.2.1; have h2 := hw.2.2.1
  have htT : t32 ≤ T := ht33.trans (ht03.le.trans ht13)
  have hP (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) : volterraPoincareMap T lam α β q =
      alphaShear lam A₃ (singleHumpMapAB lam A₂ B₂ (singleHumpMapAB lam A₁ B₁ q)) := by
    rw [volterraPoincareMap_apply, ← volterraFlow_comp hlam h1 h2 hw.alpha_nonneg hw.beta_nonneg
        0 t32 T q,
      flow_ABAB hlam h1 h2 hw.alpha_nonneg hw.beta_nonneg ht01 ht11 ht12 ht21 ht30 ht02 ht12'
        ht22 le_rfl (fun t ht h1' h2' ↦ hα t ⟨ht.1.le, ht.2.le.trans htT⟩ h1' h2'
          (fun h3' ↦ by linarith [ht.2, h3'.1]))
        (fun t ht ↦ hβ t ⟨ht.1.le, ht.2.le.trans htT⟩) hq,
      flow_alpha_step h1 h2 ht33 ht03 ht13
        (disj2 (by linarith) le_rfl hβ (.inr (by linarith)) (.inr le_rfl))
        (disj3 (by linarith) (by linarith) hα (.inr (by linarith)) (.inr (by linarith))
          (.inl le_rfl))
        (disj3 (by linarith) le_rfl hα (.inr (by linarith)) (.inr (by linarith)) (.inr le_rfl))
        ((bijOn_singleHumpMapAB_posQuadrant lam A₂ B₂).mapsTo
          ((bijOn_singleHumpMapAB_posQuadrant lam A₁ B₁).mapsTo hq))]
  refine ⟨hP p hp, ?_⟩
  rw [hP (alphaShear lam A₃ p) (alphaShear_pos hp)]
  simp only [singleHumpMapAB_apply, alphaShear_add]; ring_nf

/-- Explicit bijection between `T`-periodic coexistence states under `(ii.53)` (`k = 3, ℓ = 2`)
and positive zeros of `phiLim2x2 (A₁ + A₃) A₂ B₁ B₂ lam`. -/
noncomputable def coexistenceStateEquivPhiZeros_ii53 {lam : ℝ} (hlam : 0 < lam)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s) :
    {z : ℝ → ℝ × ℝ // IsCoexistenceState T lam α β z} ≃
      {x : ℝ // 0 < x ∧
        phiLim2x2 ((∫ s in t01..t11, α s) + (∫ s in t03..t13, α s)) (∫ s in t02..t12, α s)
          (∫ s in t21..t31, β s) (∫ s in t22..t32, β s) lam x = 0} :=
  let A₁ := ∫ s in t01..t11, α s; let A₂ := ∫ s in t02..t12, α s
  let A₃ := ∫ s in t03..t13, α s
  let B₁ := ∫ s in t21..t31, β s; let B₂ := ∫ s in t22..t32, β s
  let u₀Fn : ℝ → ℝ := fun x ↦ (B₁ + B₂) / (B₂ + B₁ * exp ((1 - x) * lam * (A₁ + A₃)))
  equivZerosOfConj hlam hw (alphaShear lam A₃) (alphaShear (-lam) A₃)
    (fun p ↦ singleHumpMapAB lam A₂ B₂ (singleHumpMapAB lam (A₁ + A₃) B₁ p))
    (fun x ↦ (u₀Fn x, x)) Prod.snd (phiLim2x2 (A₁ + A₃) A₂ B₁ B₂ lam)
    (fun p ↦ alphaShear_inv lam A₃ p)
    (fun q ↦ by simpa using alphaShear_inv (-lam) A₃ q)
    (fun _ h ↦ alphaShear_pos h) (fun _ h ↦ alphaShear_pos h)
    (fun p hp ↦ (volterraPoincareMap_ii53_conj hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
      ht22 ht33 ht03 ht13 hα hβ hlam.le hp).2)
    (fun p hp ↦ (singleHumpMapAB_comp_fixed_iff hB₁ hB₂ hlam.ne' hp).trans
      ⟨fun ⟨h1, h2⟩ ↦ ⟨Prod.ext h1 rfl, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨congrArg Prod.fst h1, h2⟩⟩)
    (fun _ hx ↦ ⟨by dsimp [u₀Fn]; positivity, hx⟩) (fun _ ↦ rfl)
    (fun _ ↦ by simp [alphaShear_apply]) fun _ hp ↦ hp.2

/-- Initial value at `t = 0` of the `(ii.53)` inverse map. -/
theorem coexistenceStateEquivPhiZeros_ii53_symm_zero {lam : ℝ} (hlam : 0 < lam)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s)
    (x : {x : ℝ // 0 < x ∧
      phiLim2x2 ((∫ s in t01..t11, α s) + (∫ s in t03..t13, α s)) (∫ s in t02..t12, α s)
        (∫ s in t21..t31, β s) (∫ s in t22..t32, β s) lam x = 0}) :
    ((coexistenceStateEquivPhiZeros_ii53 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22
      ht33 ht03 ht13 hα hβ hlam hB₁ hB₂).symm x).1 0 =
      alphaShear lam (∫ s in t03..t13, α s)
        (((∫ s in t21..t31, β s) + (∫ s in t22..t32, β s)) /
          ((∫ s in t22..t32, β s) + (∫ s in t21..t31, β s) * exp ((1 - x.1) * lam *
            ((∫ s in t01..t11, α s) + (∫ s in t03..t13, α s)))), x.1) := by
  dsimp only [coexistenceStateEquivPhiZeros_ii53, equivZerosOfConj]
  exact volterraFlow_init lam α β 0
    (alphaShear_pos ⟨div_pos (add_pos hB₁ hB₂) (add_pos hB₂ (mul_pos hB₁ (exp_pos _))), x.2.1⟩)

/-- Theorem 2.7 (`(ii.53)` `3+2` case): at least two distinct nontrivial `T`-periodic
coexistence states exist for `lam > √((A₁ + A₂ + A₃) * (B₁ + B₂) / (A₂ * (A₁ + A₃) * B₁ * B₂))`
(true formula; `LG-MH-Z4.tex:2123` swapped `(ii.53)` and `(ii.54)`). -/
theorem theorem2_7_existence_ii53 {lam : ℝ}
    (hA₁ : 0 < ∫ s in t01..t11, α s) (hA₂ : 0 < ∫ s in t02..t12, α s)
    (hA₃ : 0 < ∫ s in t03..t13, α s)
    (hB₁ : 0 < ∫ s in t21..t31, β s) (hB₂ : 0 < ∫ s in t22..t32, β s)
    (hlam : √(((∫ s in t01..t11, α s) + (∫ s in t02..t12, α s) + (∫ s in t03..t13, α s)) *
      ((∫ s in t21..t31, β s) + (∫ s in t22..t32, β s)) /
      ((∫ s in t02..t12, α s) * ((∫ s in t01..t11, α s) + (∫ s in t03..t13, α s)) *
        (∫ s in t21..t31, β s) * (∫ s in t22..t32, β s))) < lam) :
    ∃ z₁ z₂, z₁ ≠ z₂ ∧ IsNontrivialCoexistenceState T lam α β z₁ ∧
      IsNontrivialCoexistenceState T lam α β z₂ := by
  have hlam' : lamCrit2x2 ((∫ s in t01..t11, α s) + (∫ s in t03..t13, α s))
      (∫ s in t02..t12, α s) (∫ s in t21..t31, β s) (∫ s in t22..t32, β s) < lam := by
    rw [lamCrit2x2_def]; convert hlam using 2; ring
  have hlam_pos : 0 < lam := (lamCrit2x2_pos (add_pos hA₁ hA₃) hA₂ hB₁ hB₂).trans hlam'
  obtain ⟨⟨xm, hxm, hzm⟩, ⟨xp, hxp, hzp⟩⟩ :=
    exists_two_roots_phiLim2x2 (add_pos hA₁ hA₃) hA₂ hB₁ hB₂ hlam'
  let E := coexistenceStateEquivPhiZeros_ii53 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
    ht22 ht33 ht03 ht13 hα hβ hlam_pos hB₁ hB₂
  refine nontrivial_of_equiv_pair E (fun x ↦ ?_) hxm.1 hxm.2 hzm hxp.1 hzp
  rw [coexistenceStateEquivPhiZeros_ii53_symm_zero, alphaShear_eq_one_iff]
  exact u0_pair_eq_one_iff hB₁ hB₂

end II53

section II54
variable {T t01 t11 t21 t31 t02 t12 t22 t32 t03 t13 : ℝ} {α β : ℝ → ℝ}
  (hw : AdmissibleWeights T α β)
  (ht01 : 0 ≤ t01) (ht11 : t01 < t11) (ht12 : t11 ≤ t21) (ht21 : t21 < t31)
  (ht30 : t31 ≤ t02) (ht02 : t02 < t12) (ht12' : t12 ≤ t22) (ht22 : t22 < t32)
  (ht33 : t32 ≤ t03) (ht03 : t03 < t13) (ht13 : t13 ≤ T)
  (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t01 t11 → t ∉ Icc t02 t12 → t ∉ Icc t03 t13 → β t = 0)
  (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t21 t31 → t ∉ Icc t22 t32 → α t = 0)
include hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22 ht33 ht03 ht13 hβ hα

/-- Period-`T` Poincaré map for `(ii.54)` (`k = 2, ℓ = 3`) conjugates via `betaShear lam B₃` to
the `(ii.42)` map with `(A₁, A₂, B₁ + B₃, B₂)`. -/
theorem volterraPoincareMap_ii54_conj {lam : ℝ} (hlam : 0 ≤ lam)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    let B₁ := ∫ s in t01..t11, β s; let B₂ := ∫ s in t02..t12, β s
    let B₃ := ∫ s in t03..t13, β s
    let A₁ := ∫ s in t21..t31, α s; let A₂ := ∫ s in t22..t32, α s
    volterraPoincareMap T lam α β p =
      betaShear lam B₃ (singleHumpMapBA lam A₂ B₂ (singleHumpMapBA lam A₁ B₁ p)) ∧
    volterraPoincareMap T lam α β (betaShear lam B₃ p) =
      betaShear lam B₃ (singleHumpMapBA lam A₂ B₂ (singleHumpMapBA lam A₁ (B₁ + B₃) p)) := by
  intro B₁ B₂ B₃ A₁ A₂
  have h1 := hw.2.1; have h2 := hw.2.2.1
  have htT : t32 ≤ T := ht33.trans (ht03.le.trans ht13)
  have hP (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) : volterraPoincareMap T lam α β q =
      betaShear lam B₃ (singleHumpMapBA lam A₂ B₂ (singleHumpMapBA lam A₁ B₁ q)) := by
    rw [volterraPoincareMap_apply, ← volterraFlow_comp hlam h1 h2 hw.alpha_nonneg hw.beta_nonneg
        0 t32 T q,
      flow_BABA hlam h1 h2 hw.alpha_nonneg hw.beta_nonneg ht01 ht11 ht12 ht21 ht30 ht02 ht12'
        ht22 le_rfl (fun t ht h1' h2' ↦ hβ t ⟨ht.1.le, ht.2.le.trans htT⟩ h1' h2'
          (fun h3' ↦ by linarith [ht.2, h3'.1]))
        (fun t ht ↦ hα t ⟨ht.1.le, ht.2.le.trans htT⟩) hq,
      flow_beta_step h1 h2 ht33 ht03 ht13
        (disj2 (by linarith) le_rfl hα (.inr (by linarith)) (.inr le_rfl))
        (disj3 (by linarith) (by linarith) hβ (.inr (by linarith)) (.inr (by linarith))
          (.inl le_rfl))
        (disj3 (by linarith) le_rfl hβ (.inr (by linarith)) (.inr (by linarith)) (.inr le_rfl))
        ((bijOn_singleHumpMapBA_posQuadrant lam A₂ B₂).mapsTo
          ((bijOn_singleHumpMapBA_posQuadrant lam A₁ B₁).mapsTo hq))]
  refine ⟨hP p hp, ?_⟩
  rw [hP (betaShear lam B₃ p) (betaShear_pos hp)]
  simp only [singleHumpMapBA_apply, betaShear_add]; ring_nf

/-- Explicit bijection between `T`-periodic coexistence states under `(ii.54)` (`k = 2, ℓ = 3`)
and positive zeros of `psiLim2x2 A₁ A₂ (B₁ + B₃) B₂ lam`. -/
noncomputable def coexistenceStateEquivPsiZeros_ii54 {lam : ℝ} (hlam : 0 < lam)
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s) :
    {z : ℝ → ℝ × ℝ // IsCoexistenceState T lam α β z} ≃
      {x : ℝ // 0 < x ∧
        psiLim2x2 (∫ s in t21..t31, α s) (∫ s in t22..t32, α s)
          ((∫ s in t01..t11, β s) + (∫ s in t03..t13, β s)) (∫ s in t02..t12, β s) lam x = 0} :=
  let B₁ := ∫ s in t01..t11, β s; let B₂ := ∫ s in t02..t12, β s
  let B₃ := ∫ s in t03..t13, β s
  let A₁ := ∫ s in t21..t31, α s; let A₂ := ∫ s in t22..t32, α s
  let v₀Fn : ℝ → ℝ := fun x ↦ (A₁ + A₂) / (A₂ + A₁ * exp ((x - 1) * lam * (B₁ + B₃)))
  equivZerosOfConj hlam hw (betaShear lam B₃) (betaShear (-lam) B₃)
    (fun p ↦ singleHumpMapBA lam A₂ B₂ (singleHumpMapBA lam A₁ (B₁ + B₃) p))
    (fun x ↦ (x, v₀Fn x)) Prod.fst (psiLim2x2 A₁ A₂ (B₁ + B₃) B₂ lam)
    (fun p ↦ betaShear_inv lam B₃ p)
    (fun q ↦ by simpa using betaShear_inv (-lam) B₃ q)
    (fun _ h ↦ betaShear_pos h) (fun _ h ↦ betaShear_pos h)
    (fun p hp ↦ (volterraPoincareMap_ii54_conj hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
      ht22 ht33 ht03 ht13 hβ hα hlam.le hp).2)
    (fun p hp ↦ (singleHumpMapBA_comp_fixed_iff hA₁ hA₂ hlam.ne' hp).trans
      ⟨fun ⟨h1, h2⟩ ↦ ⟨Prod.ext rfl h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨congrArg Prod.snd h1, h2⟩⟩)
    (fun _ hx ↦ ⟨hx, by dsimp [v₀Fn]; positivity⟩) (fun _ ↦ rfl)
    (fun _ ↦ by simp [betaShear_apply]) fun _ hp ↦ hp.1

/-- Initial value at `t = 0` of the `(ii.54)` inverse map. -/
theorem coexistenceStateEquivPsiZeros_ii54_symm_zero {lam : ℝ} (hlam : 0 < lam)
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s)
    (x : {x : ℝ // 0 < x ∧
      psiLim2x2 (∫ s in t21..t31, α s) (∫ s in t22..t32, α s)
        ((∫ s in t01..t11, β s) + (∫ s in t03..t13, β s)) (∫ s in t02..t12, β s) lam x = 0}) :
    ((coexistenceStateEquivPsiZeros_ii54 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12' ht22
      ht33 ht03 ht13 hβ hα hlam hA₁ hA₂).symm x).1 0 =
      betaShear lam (∫ s in t03..t13, β s)
        (x.1, ((∫ s in t21..t31, α s) + (∫ s in t22..t32, α s)) /
          ((∫ s in t22..t32, α s) + (∫ s in t21..t31, α s) * exp ((x.1 - 1) * lam *
            ((∫ s in t01..t11, β s) + (∫ s in t03..t13, β s))))) := by
  dsimp only [coexistenceStateEquivPsiZeros_ii54, equivZerosOfConj]
  exact volterraFlow_init lam α β 0
    (betaShear_pos ⟨x.2.1, div_pos (add_pos hA₁ hA₂) (add_pos hA₂ (mul_pos hA₁ (exp_pos _)))⟩)

/-- Theorem 2.7 (`(ii.54)` `2+3` case): at least two distinct nontrivial `T`-periodic
coexistence states exist for `lam > √((B₁ + B₂ + B₃) * (A₁ + A₂) / (B₂ * (B₁ + B₃) * A₁ * A₂))`
(true formula; `LG-MH-Z4.tex:2127` swapped `(ii.53)` and `(ii.54)`). -/
theorem theorem2_7_existence_ii54 {lam : ℝ}
    (hA₁ : 0 < ∫ s in t21..t31, α s) (hA₂ : 0 < ∫ s in t22..t32, α s)
    (hB₁ : 0 < ∫ s in t01..t11, β s) (hB₂ : 0 < ∫ s in t02..t12, β s)
    (hB₃ : 0 < ∫ s in t03..t13, β s)
    (hlam : √(((∫ s in t01..t11, β s) + (∫ s in t02..t12, β s) + (∫ s in t03..t13, β s)) *
      ((∫ s in t21..t31, α s) + (∫ s in t22..t32, α s)) /
      ((∫ s in t02..t12, β s) * ((∫ s in t01..t11, β s) + (∫ s in t03..t13, β s)) *
        (∫ s in t21..t31, α s) * (∫ s in t22..t32, α s))) < lam) :
    ∃ z₁ z₂, z₁ ≠ z₂ ∧ IsNontrivialCoexistenceState T lam α β z₁ ∧
      IsNontrivialCoexistenceState T lam α β z₂ := by
  have hlam' : lamCrit2x2 (∫ s in t21..t31, α s) (∫ s in t22..t32, α s)
      ((∫ s in t01..t11, β s) + (∫ s in t03..t13, β s)) (∫ s in t02..t12, β s) < lam := by
    rw [lamCrit2x2_def]; convert hlam using 2; ring
  have hlam_pos : 0 < lam := (lamCrit2x2_pos hA₁ hA₂ (add_pos hB₁ hB₃) hB₂).trans hlam'
  obtain ⟨⟨xm, hxm, hzm⟩, ⟨xp, hxp, hzp⟩⟩ :=
    exists_two_roots_psiLim2x2 hA₁ hA₂ (add_pos hB₁ hB₃) hB₂ hlam'
  let E := coexistenceStateEquivPsiZeros_ii54 hw ht01 ht11 ht12 ht21 ht30 ht02 ht12'
    ht22 ht33 ht03 ht13 hβ hα hlam_pos hA₁ hA₂
  refine nontrivial_of_equiv_pair E (fun x ↦ ?_) hxm.1 hxm.2 hzm hxp.1 hzp
  have hbeq : ∀ q : ℝ × ℝ, betaShear lam (∫ s in t03..t13, β s) q = (1, 1) ↔ q = (1, 1) :=
    fun q ↦ ⟨fun h ↦ (show LeftInverse (betaShear (-lam) (∫ s in t03..t13, β s))
        (betaShear lam (∫ s in t03..t13, β s)) from betaShear_inv _ _).injective
        (h.trans (by ext <;> simp [betaShear_apply])),
      by rintro rfl; ext <;> simp [betaShear_apply]⟩
  rw [coexistenceStateEquivPsiZeros_ii54_symm_zero, hbeq]
  exact v0_pair_eq_one_iff hA₁ hA₂

end II54

/-- Explicit parameter check showing the `(ii.53)` and `(ii.54)` critical thresholds differ when
weights are asymmetric (noting `LG-MH-Z4.tex:2123,2127` swapped the two expressions). -/
theorem swapped_ii53_ii54_thresholds_distinct :
    lamCrit2x2 (1 + 1) 4 1 2 ≠ lamCrit2x2 1 4 (1 + 1) 2 ∧
      lamCrit2x2 (1 + 1) 4 1 2 < lamCrit2x2 1 4 (1 + 1) 2 := by
  have hlt : lamCrit2x2 (1 + 1) 4 1 2 < lamCrit2x2 1 4 (1 + 1) 2 := by
    rw [lamCrit2x2_def, lamCrit2x2_def]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hlt.ne, hlt⟩

end Papers.arxiv_2212_11280
