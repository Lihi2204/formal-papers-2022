module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, Hadi Abbaszadehpeivasti,
   Etienne de Klerk, "Convergence rate analysis of the gradient descent-ascent method for
   convex-concave saddle-point problems", arXiv:2209.01272, https://arxiv.org/abs/2209.01272.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01272.Defs
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Convergence Rate of GDA for Strongly Convex-Strongly Concave Problems

This module formalizes Section 2 of Zamani, Abbaszadehpeivasti, and de Klerk (`arXiv:2209.01272`)
under standard Lean axioms:

* **Lemma 2.1**: `gdaRatePoly_strictConvexOn`, `gdaRatePoly_convexOn`,
  `gdaRatePoly_mem_Ico`, and `gdaRate_mem_Ico`.
* **Theorem 2.2** (`\label{T_GDA}`, `\eqref{C_GDA}`): `gda_one_step_rate` and `gda_iter_rate`.
* **VI-bound dominance**: `gdaRate_dominates_vi` and `gda_step_interval_subset_vi`.
* **Proposition 2.3** (`\label{Pro.1}`, `\eqref{Opt_t}`, `\eqref{Opt_al}`):
  `gdaOptStep_mem_Ioo`, `gdaRate_gdaOptStep`, `gdaOptStep_isMinOn`, `gdaOptStep_unique_min`,
  `gdaOptStep_zero`, and `gdaOptRate_zero`.
-/

public section

namespace Papers.arxiv_2209_01272

open scoped RealInnerProductSpace
open Set Filter PaperLib.Optimization.FirstOrder

/-! ### Lemma 2.1: Convexity and range of the rate polynomial -/

section Lemma1

private noncomputable def rateSqrt (L μ c t : ℝ) : ℝ :=
  Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * c ^ 2 * t ^ 2)

private noncomputable def rateV (L μ c t : ℝ) : ℝ :=
  (L ^ 2 + μ ^ 2 + 2 * c ^ 2) * t + (L - μ) * rateSqrt L μ c t

private theorem sqrt_add_sq_convex (u₁ v₁ u₂ v₂ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt ((a * u₁ + b * u₂) ^ 2 + (a * v₁ + b * v₂) ^ 2) ≤
      a * Real.sqrt (u₁ ^ 2 + v₁ ^ 2) + b * Real.sqrt (u₂ ^ 2 + v₂ ^ 2) := by
  set r₁ := Real.sqrt (u₁ ^ 2 + v₁ ^ 2)
  set r₂ := Real.sqrt (u₂ ^ 2 + v₂ ^ 2)
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁sq : r₁ ^ 2 = u₁ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂sq : r₂ ^ 2 = u₂ ^ 2 + v₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : u₁ * u₂ + v₁ * v₂ ≤ r₁ * r₂ := by
    have hsq : (u₁ * u₂ + v₁ * v₂) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
      rw [mul_pow, hr₁sq, hr₂sq]; nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
    nlinarith [mul_nonneg hr₁ hr₂]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hexp : (a * r₁ + b * r₂) ^ 2 =
      a ^ 2 * (u₁ ^ 2 + v₁ ^ 2) + b ^ 2 * (u₂ ^ 2 + v₂ ^ 2) + 2 * a * b * (r₁ * r₂) := by
    linear_combination a ^ 2 * hr₁sq + b ^ 2 * hr₂sq
  rw [hexp]; nlinarith [mul_nonneg ha hb]

private theorem rateV_convexOn {L μ c : ℝ} (hμL : μ ≤ L) : ConvexOn ℝ univ (rateV L μ c) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hs : rateSqrt L μ c (a * t₁ + b * t₂) ≤ a * rateSqrt L μ c t₁ + b * rateSqrt L μ c t₂ := by
    simp only [rateSqrt]
    have h1 : L * (a * t₁ + b * t₂) + μ * (a * t₁ + b * t₂) - 2 =
        a * (L * t₁ + μ * t₁ - 2) + b * (L * t₂ + μ * t₂ - 2) := by linear_combination 2 * hab
    have h2 : 4 * c ^ 2 * (a * t₁ + b * t₂) ^ 2 = (a * (2 * c * t₁) + b * (2 * c * t₂)) ^ 2 := by
      ring
    rw [h1, h2, show 4 * c ^ 2 * t₁ ^ 2 = (2 * c * t₁) ^ 2 by ring,
      show 4 * c ^ 2 * t₂ ^ 2 = (2 * c * t₂) ^ 2 by ring]
    exact sqrt_add_sq_convex _ _ _ _ a b ha hb
  simp only [rateV, smul_eq_mul]; nlinarith

private theorem rateV_strictMono {L μ c : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    StrictMono (rateV L μ c) := by
  intro t₁ t₂ hlt
  have hd : 0 < t₂ - t₁ := sub_pos.2 hlt
  have hL : 0 < L := hμ.trans_le hμL
  have htri := sqrt_add_sq_convex (L * t₂ + μ * t₂ - 2) (2 * c * t₂)
    (-(t₂ - t₁) * (L + μ)) (-(t₂ - t₁) * (2 * c)) 1 1 zero_le_one zero_le_one
  simp only [one_mul] at htri
  have h1 : L * t₂ + μ * t₂ - 2 + -(t₂ - t₁) * (L + μ) = L * t₁ + μ * t₁ - 2 := by ring
  have h2 : (2 * c * t₂ + -(t₂ - t₁) * (2 * c)) ^ 2 = 4 * c ^ 2 * t₁ ^ 2 := by ring
  have h3 : (-(t₂ - t₁) * (L + μ)) ^ 2 + (-(t₂ - t₁) * (2 * c)) ^ 2 =
      (t₂ - t₁) ^ 2 * ((L + μ) ^ 2 + 4 * c ^ 2) := by ring
  rw [h1, h2, show (2 * c * t₂) ^ 2 = 4 * c ^ 2 * t₂ ^ 2 by ring, h3,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le] at htri
  set S := Real.sqrt ((L + μ) ^ 2 + 4 * c ^ 2)
  have hSsq : S ^ 2 = (L + μ) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hcoeff : (L - μ) * S < L ^ 2 + μ ^ 2 + 2 * c ^ 2 := by
    have hsq : ((L - μ) * S) ^ 2 < (L ^ 2 + μ ^ 2 + 2 * c ^ 2) ^ 2 := by
      rw [mul_pow, hSsq]; nlinarith [sq_nonneg (L * μ + c ^ 2), mul_pos hL hμ]
    nlinarith [mul_nonneg (sub_nonneg.2 hμL) (Real.sqrt_nonneg ((L + μ) ^ 2 + 4 * c ^ 2)),
      show 0 < L ^ 2 + μ ^ 2 + 2 * c ^ 2 by positivity]
  have hsr : (L - μ) * (rateSqrt L μ c t₁ - rateSqrt L μ c t₂) ≤ (L - μ) * ((t₂ - t₁) * S) := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 hμL)
    simp only [rateSqrt]; linarith
  simp only [rateV]; nlinarith

private theorem gdaRatePoly_strictConvexOn_Ici {L μ c : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    StrictConvexOn ℝ (Ici 0) (gdaRatePoly L μ c) := by
  have heq : ∀ t, gdaRatePoly L μ c t = (1 / 2 : ℝ) * (t * rateV L μ c t) - (L + μ) * t := by
    intro t; rw [gdaRatePoly_def]; simp only [rateV, rateSqrt]; ring
  refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ hne a b ha hb hab ↦ ?_⟩
  simp only [heq, smul_eq_mul]
  have hv_conv := (rateV_convexOn (c := c) hμL).2 (mem_univ t₁) (mem_univ t₂) ha.le hb.le hab
  simp only [smul_eq_mul] at hv_conv
  have hmul : (a * t₁ + b * t₂) * rateV L μ c (a * t₁ + b * t₂) ≤
      (a * t₁ + b * t₂) * (a * rateV L μ c t₁ + b * rateV L μ c t₂) :=
    mul_le_mul_of_nonneg_left hv_conv (by have : 0 ≤ t₁ := ht₁; have : 0 ≤ t₂ := ht₂; nlinarith)
  have hprod_pos : 0 < (t₂ - t₁) * (rateV L μ c t₂ - rateV L μ c t₁) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos (sub_pos.2 hlt) (sub_pos.2 (rateV_strictMono hμ hμL hlt))
    · exact mul_pos_of_neg_of_neg (sub_neg.2 hgt) (sub_neg.2 (rateV_strictMono hμ hμL hgt))
  have hid : (a * t₁ + b * t₂) * (a * rateV L μ c t₁ + b * rateV L μ c t₂) =
      a * (t₁ * rateV L μ c t₁) + b * (t₂ * rateV L μ c t₂) -
        a * b * ((t₂ - t₁) * (rateV L μ c t₂ - rateV L μ c t₁)) := by
    linear_combination (a * t₁ * rateV L μ c t₁ + b * t₂ * rateV L μ c t₂) * hab
  nlinarith [mul_pos ha hb]

private theorem gdaRatePoly_zero (L μ c : ℝ) : gdaRatePoly L μ c 0 = 0 := by
  rw [gdaRatePoly_def]; ring

private theorem gdaRatePoly_upper_endpoint {L μ c : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    gdaRatePoly L μ c (2 * μ / (μ * L + c ^ 2)) = 0 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hden : 0 < μ * L + c ^ 2 := by positivity
  set T := 2 * μ / (μ * L + c ^ 2)
  have hrad : (L * T + μ * T - 2) ^ 2 + 4 * c ^ 2 * T ^ 2 =
      (2 * (μ ^ 2 + c ^ 2) / (μ * L + c ^ 2)) ^ 2 := by dsimp only [T]; field_simp; ring
  rw [gdaRatePoly_def, hrad, Real.sqrt_sq (by positivity)]
  dsimp only [T]; field_simp; ring

/-- The auxiliary rate polynomial `gdaRatePoly` is strictly convex on `(0, 2μ / (μL + c²))`. -/
theorem gdaRatePoly_strictConvexOn {L μ c : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    StrictConvexOn ℝ (Ioo 0 (2 * μ / (μ * L + c ^ 2))) (gdaRatePoly L μ c) :=
  (gdaRatePoly_strictConvexOn_Ici hμ hμL).subset (fun _ ht ↦ ht.1.le) (convex_Ioo _ _)

/-- The auxiliary rate polynomial `gdaRatePoly` is convex on `(0, 2μ / (μL + c²))`. -/
theorem gdaRatePoly_convexOn {L μ c : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    ConvexOn ℝ (Ioo 0 (2 * μ / (μ * L + c ^ 2))) (gdaRatePoly L μ c) :=
  (gdaRatePoly_strictConvexOn hμ hμL).convexOn

/-- On `(0, 2μ / (μL + c²))`, the auxiliary rate polynomial lies in `[-1, 0)`. -/
theorem gdaRatePoly_mem_Ico {L μ c t : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (ht : t ∈ Ioo 0 (2 * μ / (μ * L + c ^ 2))) :
    gdaRatePoly L μ c t ∈ Ico (-1) 0 := by
  have hL : 0 < L := hμ.trans_le hμL
  set T := 2 * μ / (μ * L + c ^ 2)
  have hT : 0 < T := by positivity
  constructor
  · rw [gdaRatePoly_def]
    have hsqrt0 : 0 ≤ (1 / 2 : ℝ) * (L - μ) * t *
        Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * c ^ 2 * t ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hμL)) ht.1.le)
        (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (L * t - 1), sq_nonneg (μ * t - 1), sq_nonneg (c * t)]
  · have hb : 0 < t / T := div_pos ht.1 hT
    have ha : 0 < 1 - t / T := sub_pos.2 ((div_lt_one hT).2 ht.2)
    have hcomb : (1 - t / T) * 0 + (t / T) * T = t := by field_simp; ring
    have hT0 : gdaRatePoly L μ c T = 0 := gdaRatePoly_upper_endpoint hμ hμL
    have hsc := (gdaRatePoly_strictConvexOn_Ici (c := c) hμ hμL).2
      (le_refl 0) hT.le hT.ne ha hb (by ring)
    simp only [smul_eq_mul, hcomb, gdaRatePoly_zero, hT0] at hsc
    linarith

/-- On `(0, 2μ / (μL + Lxy²))`, the contraction factor `gdaRate` lies in `[0, 1)`. -/
theorem gdaRate_mem_Ico {L μ Lxy t : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (ht : t ∈ Ioo 0 (2 * μ / (μ * L + Lxy ^ 2))) :
    gdaRate L μ Lxy t ∈ Ico 0 1 := by
  have hm := gdaRatePoly_mem_Ico hμ hμL ht
  rw [gdaRate_eq_one_add_poly]
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

end Lemma1

/-! ### Theorem 2.2: One-step and multi-step GDA contraction rate -/

section TheoremGDA

private theorem pep_multipliers_pos {L μ t : ℝ} (hμ : 0 < μ) (hμL : μ < L) (ht : 0 < t) :
    let β := Real.sqrt ((t * (L + μ) - 2) ^ 2 + 4 * t ^ 2)
    let den := 2 * t ^ 2 * (L + μ) ^ 2 * (L * μ + 1) - 8 * L * μ * t * (L + μ) + 8 * L * μ
    0 < β ∧ 0 < den ∧
      0 < t * (-β + t * (L * (β + t * (L + μ) - 3) - μ + 2 * t) + 2) / β ∧
      0 < t * (t ^ 2 * (μ * (L + μ) + 2) - μ * t * β + β - t * (L + 3 * μ) + 2) / β ∧
      0 < t ^ 2 * (β + L * t - μ * t) / (2 * β) ∧
      0 < (1 / 2 : ℝ) * t * ((L ^ 2 + μ ^ 2) * β / (L - μ) - 2 * t ^ 2 * (L - μ) / β +
        (L + μ) * (t * (L + μ) - 2)) ∧
      0 < t * (β + L * t - μ * t) ^ 2 / (4 * (L - μ) * β) := by
  have hL : 0 < L := hμ.trans hμL
  have hLμ : 0 < L - μ := sub_pos.2 hμL
  set D := t * (L + μ) - 2
  set β := Real.sqrt (D ^ 2 + 4 * t ^ 2)
  have hβ : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hβsq : β ^ 2 = D ^ 2 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hβD : 0 < β + D ∧ 0 < β - D := by
    have : D ^ 2 < β ^ 2 := by nlinarith only [hβsq, ht]
    exact ⟨by nlinarith only [this, hβ], by nlinarith only [this, hβ]⟩
  set den := 2 * t ^ 2 * (L + μ) ^ 2 * (L * μ + 1) - 8 * L * μ * t * (L + μ) + 8 * L * μ
  have hden_eq : den = 2 * L * μ * D ^ 2 + 2 * t ^ 2 * (L + μ) ^ 2 := by
    dsimp only [den, D]; ring
  have hden : 0 < den := by rw [hden_eq]; positivity
  have hγ1 : 0 < t * (-β + t * (L * (β + t * (L + μ) - 3) - μ + 2 * t) + 2) / β := by
    set A₁ := L * t ^ 2 * (L + μ) + 2 * t ^ 2 - (3 * L + μ) * t + 2
    set B₁ := L * t - 1
    have hnum : -β + t * (L * (β + t * (L + μ) - 3) - μ + 2 * t) + 2 = A₁ + B₁ * β := by
      dsimp only [A₁, B₁]; ring
    have hAB : 0 < A₁ + B₁ * β := by
      have hrel : A₁ = 2 * t ^ 2 + B₁ * D := by dsimp only [A₁, B₁, D]; ring
      rcases le_or_gt 0 B₁ with hB | hB
      · nlinarith only [hrel, hB, hβD.1, ht]
      · have hLt : L * t < 1 := by dsimp only [B₁] at hB; linarith
        have hμt : μ * t < 1 := by nlinarith only [hLt, hμL, ht]
        have hDneg : D < 0 := by dsimp only [D]; linarith only [hLt, hμt]
        have hApos : 0 < A₁ := by nlinarith only [hrel, hB, hDneg, ht]
        have hid : A₁ ^ 2 - B₁ ^ 2 * β ^ 2 = 4 * t ^ 2 * ((1 - L * t) * (1 - μ * t) + t ^ 2) := by
          dsimp only [A₁, B₁, D]; linear_combination -((L * t - 1) ^ 2) * hβsq
        have hpos : 0 < (1 - L * t) * (1 - μ * t) + t ^ 2 := by nlinarith only [hLt, hμt, ht]
        have hsq : B₁ ^ 2 * β ^ 2 < A₁ ^ 2 := by nlinarith only [hid, hpos, sq_pos_of_pos ht]
        nlinarith only [hApos, hsq, mul_neg_of_neg_of_pos hB hβ]
    rw [hnum]; exact div_pos (mul_pos ht hAB) hβ
  have hγ2 : 0 < t * (t ^ 2 * (μ * (L + μ) + 2) - μ * t * β + β - t * (L + 3 * μ) + 2) / β := by
    set A₂ := t ^ 2 * (μ * (L + μ) + 2) - t * (L + 3 * μ) + 2
    set B₂ := 1 - μ * t
    have hnum : t ^ 2 * (μ * (L + μ) + 2) - μ * t * β + β - t * (L + 3 * μ) + 2 =
        A₂ + B₂ * β := by dsimp only [A₂, B₂]; ring
    have hAB : 0 < A₂ + B₂ * β := by
      have hrel : A₂ = 2 * t ^ 2 - B₂ * D := by dsimp only [A₂, B₂, D]; ring
      rcases le_or_gt 0 B₂ with hB | hB
      · nlinarith only [hrel, hB, hβD.2, ht]
      · have hμt : 1 < μ * t := by dsimp only [B₂] at hB; linarith
        have hLt : 1 < L * t := by nlinarith only [hμt, hμL, ht]
        have hDpos : 0 < D := by dsimp only [D]; linarith only [hLt, hμt]
        have hApos : 0 < A₂ := by nlinarith only [hrel, hB, hDpos, ht]
        have hid : A₂ ^ 2 - B₂ ^ 2 * β ^ 2 = 4 * t ^ 2 * ((L * t - 1) * (μ * t - 1) + t ^ 2) := by
          dsimp only [A₂, B₂, D]; linear_combination -((1 - μ * t) ^ 2) * hβsq
        have hpos : 0 < (L * t - 1) * (μ * t - 1) + t ^ 2 := by nlinarith only [hLt, hμt, ht]
        have hsq : B₂ ^ 2 * β ^ 2 < A₂ ^ 2 := by nlinarith only [hid, hpos, sq_pos_of_pos ht]
        nlinarith only [hApos, hsq, mul_neg_of_neg_of_pos hB hβ]
    rw [hnum]; exact div_pos (mul_pos ht hAB) hβ
  have hβt : 0 < β + L * t - μ * t := by nlinarith only [hβ, hLμ, ht]
  have hζ1 : 0 < (1 / 2 : ℝ) * t * ((L ^ 2 + μ ^ 2) * β / (L - μ) - 2 * t ^ 2 * (L - μ) / β +
      (L + μ) * D) := by
    set N := (L ^ 2 + μ ^ 2) * D ^ 2 + 2 * t ^ 2 * (L + μ) ^ 2
    have hN : 0 < N := by positivity
    have hnum_eq : (L ^ 2 + μ ^ 2) * β / (L - μ) - 2 * t ^ 2 * (L - μ) / β + (L + μ) * D =
        (N + (L ^ 2 - μ ^ 2) * D * β) / ((L - μ) * β) := by
      have h1 : (L ^ 2 + μ ^ 2) * β ^ 2 - 2 * t ^ 2 * (L - μ) ^ 2 = N := by
        dsimp only [N]; linear_combination (L ^ 2 + μ ^ 2) * hβsq
      field_simp [hLμ.ne', hβ.ne']; linear_combination h1
    have hid : N ^ 2 - ((L ^ 2 - μ ^ 2) * D * β) ^ 2 = den ^ 2 := by
      rw [hden_eq]; dsimp only [N]; linear_combination -((L ^ 2 - μ ^ 2) * D) ^ 2 * hβsq
    have hpos : 0 < N + (L ^ 2 - μ ^ 2) * D * β := by
      nlinarith only [hN, hid, sq_pos_of_pos hden]
    rw [hnum_eq]; positivity
  exact ⟨hβ, hden, hγ1, hγ2, by positivity, hζ1, by positivity⟩

private lemma pep_alg_23 {z₁ z₃ z₄ B : ℝ} (hz₁ : z₁ ≠ 0)
    (hB : B = 2 * z₁ * z₃) (h4 : 4 * z₁ * z₄ = B ^ 2) :
    (0 : ℝ) = 2 * z₁ * z₃ ^ 2 - 2 * z₄ := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hz₁)
  calc 2 * z₁ * (0 : ℝ) = B ^ 2 - B ^ 2 := by ring
    _ = (2 * z₁ * z₃) ^ 2 - 4 * z₁ * z₄ := by rw [← hB, h4]
    _ = 2 * z₁ * (2 * z₁ * z₃ ^ 2 - 2 * z₄) := by ring

private lemma pep_alg_22 {z₁ z₃ z₄ B x : ℝ} (hz₁ : z₁ ≠ 0)
    (hB : B = 2 * z₁ * z₃) (h4 : 4 * z₁ * z₄ = B ^ 2) (hx : 4 * z₁ * x = -(2 * B ^ 2)) :
    x = -z₁ * z₃ ^ 2 - z₄ := by
  have h4z₁ : (4 : ℝ) * z₁ ≠ 0 := mul_ne_zero (by norm_num) hz₁
  apply mul_left_cancel₀ h4z₁
  calc 4 * z₁ * x = -(B ^ 2) - B ^ 2 := by rw [hx]; ring
    _ = -(2 * z₁ * z₃) ^ 2 - 4 * z₁ * z₄ := by rw [← hB, h4]
    _ = 4 * z₁ * (-z₁ * z₃ ^ 2 - z₄) := by ring

private lemma pep_alg_11 {z₁ z₂ z₄ A B x : ℝ} (hz₁ : z₁ ≠ 0)
    (hA : A = 2 * z₁ * z₂) (h4 : 4 * z₁ * z₄ = B ^ 2) (hx : 4 * z₁ * x = -(A ^ 2 + B ^ 2)) :
    x = -z₁ * z₂ ^ 2 - z₄ := by
  have h4z₁ : (4 : ℝ) * z₁ ≠ 0 := mul_ne_zero (by norm_num) hz₁
  apply mul_left_cancel₀ h4z₁
  calc 4 * z₁ * x = -(A ^ 2) - B ^ 2 := by rw [hx]; ring
    _ = -(2 * z₁ * z₂) ^ 2 - 4 * z₁ * z₄ := by rw [← hA, h4]
    _ = 4 * z₁ * (-z₁ * z₂ ^ 2 - z₄) := by ring

private lemma pep_alg_12 {z₁ z₂ z₃ z₄ A B x : ℝ} (hz₁ : z₁ ≠ 0)
    (hA : A = 2 * z₁ * z₂) (hB : B = 2 * z₁ * z₃) (h4 : 4 * z₁ * z₄ = B ^ 2)
    (hx : 2 * z₁ * x = -(A * B) + B ^ 2) :
    x = -2 * z₁ * z₂ * z₃ + 2 * z₄ := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hz₁)
  calc 2 * z₁ * x = -(A * B) + B ^ 2 := hx
    _ = -((2 * z₁ * z₂) * (2 * z₁ * z₃)) + 4 * z₁ * z₄ := by rw [← hA, ← hB, ← h4]
    _ = 2 * z₁ * (-2 * z₁ * z₂ * z₃ + 2 * z₄) := by ring

private lemma pep_alg_13 {z₁ z₂ z₃ z₄ A B x : ℝ} (hz₁ : z₁ ≠ 0)
    (hA : A = 2 * z₁ * z₂) (hB : B = 2 * z₁ * z₃) (h4 : 4 * z₁ * z₄ = B ^ 2)
    (hx : 2 * z₁ * x = A * B + B ^ 2) :
    x = 2 * z₁ * z₂ * z₃ + 2 * z₄ := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hz₁)
  calc 2 * z₁ * x = A * B + B ^ 2 := hx
    _ = (2 * z₁ * z₂) * (2 * z₁ * z₃) + 4 * z₁ * z₄ := by rw [← hA, ← hB, ← h4]
    _ = 2 * z₁ * (2 * z₁ * z₂ * z₃ + 2 * z₄) := by ring

private theorem pep_coeff_identities {L μ t β : ℝ} (hLμ : L - μ ≠ 0) (hβ : β ≠ 0)
    (hden : 2 * t ^ 2 * (L + μ) ^ 2 * (L * μ + 1) - 8 * L * μ * t * (L + μ) + 8 * L * μ ≠ 0)
    (hβsq : β ^ 2 = (t * (L + μ) - 2) ^ 2 + 4 * t ^ 2)
    (hζ1 : (1 / 2 : ℝ) * t * ((L ^ 2 + μ ^ 2) * β / (L - μ) - 2 * t ^ 2 * (L - μ) / β +
      (L + μ) * (t * (L + μ) - 2)) ≠ 0) :
    let den := 2 * t ^ 2 * (L + μ) ^ 2 * (L * μ + 1) - 8 * L * μ * t * (L + μ) + 8 * L * μ
    let αbar := 1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2) * t ^ 2 - (L + μ) * t +
      (1 / 2 : ℝ) * (L - μ) * t * β
    let γ₁ := t * (-β + t * (L * (β + t * (L + μ) - 3) - μ + 2 * t) + 2) / β
    let γ₂ := t * (t ^ 2 * (μ * (L + μ) + 2) - μ * t * β + β - t * (L + 3 * μ) + 2) / β
    let γ₃ := t ^ 2 * (β + L * t - μ * t) / (2 * β)
    let ζ₁ := (1 / 2 : ℝ) * t * ((L ^ 2 + μ ^ 2) * β / (L - μ) - 2 * t ^ 2 * (L - μ) / β +
      (L + μ) * (t * (L + μ) - 2))
    let ζ₂ := -((L ^ 2 * t - L - μ ^ 2 * t + μ) * β - L ^ 2 * t * (L * t + μ * t - 3) -
      (L + μ) * (μ ^ 2 * t ^ 2 - 2 * μ * t + 2 * t ^ 2 + 2) + μ ^ 2 * t) / den
    let ζ₃ := -(t * (L ^ 2 + 6 * L * μ + μ ^ 2) - 2 * t ^ 2 * (L + μ) * (L * μ + 1) -
      (L - μ) * β - 2 * (L + μ)) / den
    let ζ₄ := t * (β + L * t - μ * t) ^ 2 / (4 * (L - μ) * β)
    (1 - αbar - 2 * (γ₁ + γ₂) * (L * μ / (2 * (L - μ))) + 2 * γ₃ = -ζ₁) ∧
    (t ^ 2 - (γ₁ + γ₂) / (2 * (L - μ)) - γ₃ = -ζ₁ * ζ₂ ^ 2 - ζ₄) ∧
    (-(γ₁ + γ₂) / (2 * (L - μ)) - γ₃ = -ζ₁ * ζ₃ ^ 2 - ζ₄) ∧
    (-2 * t + γ₂ + (γ₁ + γ₂) * (μ / (L - μ)) = 2 * ζ₁ * ζ₂) ∧
    (γ₁ + (γ₁ + γ₂) * (μ / (L - μ)) = 2 * ζ₁ * ζ₃) ∧
    (2 * γ₃ = -2 * ζ₁ * ζ₂ * ζ₃ + 2 * ζ₄) ∧
    (2 * ((γ₁ + γ₂) / (2 * (L - μ))) = 2 * ζ₁ * ζ₂ * ζ₃ + 2 * ζ₄) ∧
    ((0 : ℝ) = 2 * ζ₁ * ζ₃ ^ 2 - 2 * ζ₄) := by
  intro den αbar γ₁ γ₂ γ₃ ζ₁ ζ₂ ζ₃ ζ₄
  have hden' : den ≠ 0 := hden
  have hζ1' : ζ₁ ≠ 0 := hζ1
  have hβ3 : β ^ 3 = β * ((t * (L + μ) - 2) ^ 2 + 4 * t ^ 2) := by
    rw [show β ^ 3 = β * β ^ 2 by ring, hβsq]
  have hc_uu : 1 - αbar - 2 * (γ₁ + γ₂) * (L * μ / (2 * (L - μ))) + 2 * γ₃ = -ζ₁ := by
    dsimp only [αbar, γ₁, γ₂, γ₃, ζ₁]
    field_simp [hLμ, hβ]
    ring_nf; simp only [hβsq]; ring
  have hc_u1 : -2 * t + γ₂ + (γ₁ + γ₂) * (μ / (L - μ)) = 2 * ζ₁ * ζ₂ := by
    dsimp only [γ₁, γ₂, ζ₁, ζ₂]
    field_simp [hLμ, hβ, hden']
    dsimp only [den]; ring_nf; simp only [hβ3, hβsq]; ring
  have hc_u2 : γ₁ + (γ₁ + γ₂) * (μ / (L - μ)) = 2 * ζ₁ * ζ₃ := by
    dsimp only [γ₁, γ₂, ζ₁, ζ₃]
    field_simp [hLμ, hβ, hden']
    dsimp only [den]; ring_nf; simp only [hβ3, hβsq]; ring
  set A := -2 * t + γ₂ + (γ₁ + γ₂) * (μ / (L - μ))
  set B := γ₁ + (γ₁ + γ₂) * (μ / (L - μ))
  have h4z4 : 4 * ζ₁ * ζ₄ = B ^ 2 := by
    dsimp only [B, γ₁, γ₂, ζ₁, ζ₄]
    field_simp [hLμ, hβ]
    have hβ4 : β ^ 4 = ((t * (L + μ) - 2) ^ 2 + 4 * t ^ 2) ^ 2 := by
      rw [show β ^ 4 = (β ^ 2) ^ 2 by ring, hβsq]
    ring_nf; simp only [hβ4, hβ3, hβsq]; ring
  have hc_23 : (0 : ℝ) = 2 * ζ₁ * ζ₃ ^ 2 - 2 * ζ₄ := pep_alg_23 hζ1' hc_u2 h4z4
  have hc_22 : -(γ₁ + γ₂) / (2 * (L - μ)) - γ₃ = -ζ₁ * ζ₃ ^ 2 - ζ₄ := by
    refine pep_alg_22 hζ1' hc_u2 h4z4 ?_
    dsimp only [B, γ₁, γ₂, γ₃, ζ₁]; field_simp [hLμ, hβ]; ring_nf; simp only [hβ3, hβsq]; ring
  have hc_11 : t ^ 2 - (γ₁ + γ₂) / (2 * (L - μ)) - γ₃ = -ζ₁ * ζ₂ ^ 2 - ζ₄ := by
    refine pep_alg_11 hζ1' hc_u1 h4z4 ?_
    dsimp only [A, B, γ₁, γ₂, γ₃, ζ₁]; field_simp [hLμ, hβ]; ring_nf; simp only [hβsq]; ring
  have hc_12 : 2 * γ₃ = -2 * ζ₁ * ζ₂ * ζ₃ + 2 * ζ₄ := by
    refine pep_alg_12 hζ1' hc_u1 hc_u2 h4z4 ?_
    dsimp only [A, B, γ₁, γ₂, γ₃, ζ₁]; field_simp [hLμ, hβ]; ring_nf; simp only [hβ3, hβsq]; ring
  have hc_13 : 2 * ((γ₁ + γ₂) / (2 * (L - μ))) = 2 * ζ₁ * ζ₂ * ζ₃ + 2 * ζ₄ := by
    refine pep_alg_13 hζ1' hc_u1 hc_u2 h4z4 ?_
    dsimp only [A, B, γ₁, γ₂, ζ₁]; field_simp [hLμ, hβ]; ring_nf; simp only [hβ3, hβsq]; ring
  exact ⟨hc_uu, hc_11, hc_22, hc_u1, hc_u2, hc_12, hc_13, hc_23⟩

private theorem pep_quad_nonpos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L μ t : ℝ} (hμ : 0 < μ) (hμL : μ < L) (ht : 0 < t) (u g₁₁ g₁ₛ gₛ₁ : H) :
    let β := Real.sqrt ((t * (L + μ) - 2) ^ 2 + 4 * t ^ 2)
    let αbar := 1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2) * t ^ 2 - (L + μ) * t +
      (1 / 2 : ℝ) * (L - μ) * t * β
    let γ₁ := t * (-β + t * (L * (β + t * (L + μ) - 3) - μ + 2 * t) + 2) / β
    let γ₂ := t * (t ^ 2 * (μ * (L + μ) + 2) - μ * t * β + β - t * (L + 3 * μ) + 2) / β
    let γ₃ := t ^ 2 * (β + L * t - μ * t) / (2 * β)
    let cL := L / (2 * (L - μ))
    ‖u - t • g₁₁‖ ^ 2 - αbar * ‖u‖ ^ 2 +
      γ₁ * (-⟪gₛ₁, u⟫ - cL * (1 / L * ‖g₁₁ - gₛ₁‖ ^ 2 + μ * ‖u‖ ^ 2 -
        2 * μ / L * ⟪gₛ₁ - g₁₁, -u⟫)) +
      γ₂ * (⟪g₁₁, u⟫ - cL * (1 / L * ‖gₛ₁ - g₁₁‖ ^ 2 + μ * ‖u‖ ^ 2 -
        2 * μ / L * ⟪g₁₁ - gₛ₁, u⟫)) +
      γ₂ * (-cL * (1 / L * ‖g₁ₛ‖ ^ 2 + μ * ‖u‖ ^ 2 - 2 * μ / L * ⟪g₁ₛ, u⟫)) +
      γ₁ * (⟪g₁ₛ, u⟫ - cL * (1 / L * ‖g₁ₛ‖ ^ 2 + μ * ‖u‖ ^ 2 - 2 * μ / L * ⟪g₁ₛ, u⟫)) +
      γ₃ * (2 * ‖u‖ ^ 2 - ‖g₁₁ - g₁ₛ‖ ^ 2 - ‖gₛ₁‖ ^ 2) ≤ 0 := by
  have hL : 0 < L := hμ.trans hμL
  have hLμ : 0 < L - μ := sub_pos.2 hμL
  set β := Real.sqrt ((t * (L + μ) - 2) ^ 2 + 4 * t ^ 2)
  set den := 2 * t ^ 2 * (L + μ) ^ 2 * (L * μ + 1) - 8 * L * μ * t * (L + μ) + 8 * L * μ
  have ⟨hβ, hden, _, _, _, hζ1, hζ4⟩ := pep_multipliers_pos hμ hμL ht
  have hβsq : β ^ 2 = (t * (L + μ) - 2) ^ 2 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  set αbar := 1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2) * t ^ 2 - (L + μ) * t +
    (1 / 2 : ℝ) * (L - μ) * t * β
  set γ₁ := t * (-β + t * (L * (β + t * (L + μ) - 3) - μ + 2 * t) + 2) / β
  set γ₂ := t * (t ^ 2 * (μ * (L + μ) + 2) - μ * t * β + β - t * (L + 3 * μ) + 2) / β
  set γ₃ := t ^ 2 * (β + L * t - μ * t) / (2 * β)
  set cL := L / (2 * (L - μ))
  set ζ₁ := (1 / 2 : ℝ) * t * ((L ^ 2 + μ ^ 2) * β / (L - μ) - 2 * t ^ 2 * (L - μ) / β +
    (L + μ) * (t * (L + μ) - 2))
  set ζ₂ := -((L ^ 2 * t - L - μ ^ 2 * t + μ) * β - L ^ 2 * t * (L * t + μ * t - 3) -
    (L + μ) * (μ ^ 2 * t ^ 2 - 2 * μ * t + 2 * t ^ 2 + 2) + μ ^ 2 * t) / den
  set ζ₃ := -(t * (L ^ 2 + 6 * L * μ + μ ^ 2) - 2 * t ^ 2 * (L + μ) * (L * μ + 1) -
    (L - μ) * β - 2 * (L + μ)) / den
  set ζ₄ := t * (β + L * t - μ * t) ^ 2 / (4 * (L - μ) * β)
  have ⟨hc_uu, hc_11, hc_22, hc_u1, hc_u2, hc_12, hc_13, hc_23⟩ :=
    pep_coeff_identities hLμ.ne' hβ.ne' hden.ne' hβsq hζ1.ne'
  have hnu1 : ‖u - t • g₁₁‖ ^ 2 = ‖u‖ ^ 2 - 2 * t * ⟪u, g₁₁⟫ + t ^ 2 * ‖g₁₁‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hng13 : ‖g₁₁ - gₛ₁‖ ^ 2 = ‖g₁₁‖ ^ 2 - 2 * ⟪g₁₁, gₛ₁⟫ + ‖gₛ₁‖ ^ 2 := norm_sub_sq_real _ _
  have hng31 : ‖gₛ₁ - g₁₁‖ ^ 2 = ‖g₁₁‖ ^ 2 - 2 * ⟪g₁₁, gₛ₁⟫ + ‖gₛ₁‖ ^ 2 := by
    rw [norm_sub_rev, hng13]
  have hng12 : ‖g₁₁ - g₁ₛ‖ ^ 2 = ‖g₁₁‖ ^ 2 - 2 * ⟪g₁₁, g₁ₛ⟫ + ‖g₁ₛ‖ ^ 2 := norm_sub_sq_real _ _
  have hi_s1 : ⟪gₛ₁, u⟫ = ⟪u, gₛ₁⟫ := real_inner_comm _ _
  have hi_11 : ⟪g₁₁, u⟫ = ⟪u, g₁₁⟫ := real_inner_comm _ _
  have hi_1s : ⟪g₁ₛ, u⟫ = ⟪u, g₁ₛ⟫ := real_inner_comm _ _
  have hi_d1 : ⟪gₛ₁ - g₁₁, -u⟫ = ⟪u, g₁₁⟫ - ⟪u, gₛ₁⟫ := by
    rw [inner_neg_right, inner_sub_left, real_inner_comm gₛ₁ u, real_inner_comm g₁₁ u]; ring
  have hi_d2 : ⟪g₁₁ - gₛ₁, u⟫ = ⟪u, g₁₁⟫ - ⟪u, gₛ₁⟫ := by
    rw [inner_sub_left, real_inner_comm g₁₁ u, real_inner_comm gₛ₁ u]
  have hrhs1 : ‖u - ζ₂ • g₁₁ - ζ₃ • (g₁ₛ - gₛ₁)‖ ^ 2 =
      ‖u‖ ^ 2 + ζ₂ ^ 2 * ‖g₁₁‖ ^ 2 + ζ₃ ^ 2 * ‖g₁ₛ‖ ^ 2 + ζ₃ ^ 2 * ‖gₛ₁‖ ^ 2 -
        2 * ζ₂ * ⟪u, g₁₁⟫ - 2 * ζ₃ * ⟪u, g₁ₛ⟫ + 2 * ζ₃ * ⟪u, gₛ₁⟫ +
        2 * ζ₂ * ζ₃ * ⟪g₁₁, g₁ₛ⟫ - 2 * ζ₂ * ζ₃ * ⟪g₁₁, gₛ₁⟫ - 2 * ζ₃ ^ 2 * ⟪g₁ₛ, gₛ₁⟫ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, norm_sub_sq_real,
      inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, inner_sub_right, inner_sub_right]; ring
  have hrhs2 : ‖g₁₁ - g₁ₛ - gₛ₁‖ ^ 2 =
      ‖g₁₁‖ ^ 2 + ‖g₁ₛ‖ ^ 2 + ‖gₛ₁‖ ^ 2 -
        2 * ⟪g₁₁, g₁ₛ⟫ - 2 * ⟪g₁₁, gₛ₁⟫ + 2 * ⟪g₁ₛ, gₛ₁⟫ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
  have hcL1 : cL * (1 / L) = 1 / (2 * (L - μ)) := by dsimp only [cL]; field_simp [hL.ne', hLμ.ne']
  have hcL2 : cL * (2 * μ / L) = μ / (L - μ) := by dsimp only [cL]; field_simp [hL.ne', hLμ.ne']
  have hcL3 : cL * μ = L * μ / (2 * (L - μ)) := by dsimp only [cL]; ring
  have hid :
      ‖u - t • g₁₁‖ ^ 2 - αbar * ‖u‖ ^ 2 +
        γ₁ * (-⟪gₛ₁, u⟫ - cL * (1 / L * ‖g₁₁ - gₛ₁‖ ^ 2 + μ * ‖u‖ ^ 2 -
          2 * μ / L * ⟪gₛ₁ - g₁₁, -u⟫)) +
        γ₂ * (⟪g₁₁, u⟫ - cL * (1 / L * ‖gₛ₁ - g₁₁‖ ^ 2 + μ * ‖u‖ ^ 2 -
          2 * μ / L * ⟪g₁₁ - gₛ₁, u⟫)) +
        γ₂ * (-cL * (1 / L * ‖g₁ₛ‖ ^ 2 + μ * ‖u‖ ^ 2 - 2 * μ / L * ⟪g₁ₛ, u⟫)) +
        γ₁ * (⟪g₁ₛ, u⟫ - cL * (1 / L * ‖g₁ₛ‖ ^ 2 + μ * ‖u‖ ^ 2 - 2 * μ / L * ⟪g₁ₛ, u⟫)) +
        γ₃ * (2 * ‖u‖ ^ 2 - ‖g₁₁ - g₁ₛ‖ ^ 2 - ‖gₛ₁‖ ^ 2) =
      -ζ₁ * ‖u - ζ₂ • g₁₁ - ζ₃ • (g₁ₛ - gₛ₁)‖ ^ 2 - ζ₄ * ‖g₁₁ - g₁ₛ - gₛ₁‖ ^ 2 := by
    rw [hnu1, hng13, hng31, hng12, hi_s1, hi_11, hi_1s, hi_d1, hi_d2, hrhs1, hrhs2]
    linear_combination
      hc_uu * ‖u‖ ^ 2 + hc_11 * ‖g₁₁‖ ^ 2 + hc_22 * (‖g₁ₛ‖ ^ 2 + ‖gₛ₁‖ ^ 2) +
      hc_u1 * ⟪u, g₁₁⟫ + hc_u2 * (⟪u, g₁ₛ⟫ - ⟪u, gₛ₁⟫) +
      hc_12 * ⟪g₁₁, g₁ₛ⟫ + hc_13 * ⟪g₁₁, gₛ₁⟫ + hc_23 * ⟪g₁ₛ, gₛ₁⟫ -
      (γ₁ + γ₂) * (‖g₁₁‖ ^ 2 - 2 * ⟪g₁₁, gₛ₁⟫ + ‖gₛ₁‖ ^ 2 + ‖g₁ₛ‖ ^ 2) * hcL1 +
      (γ₁ + γ₂) * (⟪u, g₁₁⟫ - ⟪u, gₛ₁⟫ + ⟪u, g₁ₛ⟫) * hcL2 -
      2 * (γ₁ + γ₂) * ‖u‖ ^ 2 * hcL3
  change ‖u - t • g₁₁‖ ^ 2 - αbar * ‖u‖ ^ 2 +
      γ₁ * (-⟪gₛ₁, u⟫ - cL * (1 / L * ‖g₁₁ - gₛ₁‖ ^ 2 + μ * ‖u‖ ^ 2 -
        2 * μ / L * ⟪gₛ₁ - g₁₁, -u⟫)) +
      γ₂ * (⟪g₁₁, u⟫ - cL * (1 / L * ‖gₛ₁ - g₁₁‖ ^ 2 + μ * ‖u‖ ^ 2 -
        2 * μ / L * ⟪g₁₁ - gₛ₁, u⟫)) +
      γ₂ * (-cL * (1 / L * ‖g₁ₛ‖ ^ 2 + μ * ‖u‖ ^ 2 - 2 * μ / L * ⟪g₁ₛ, u⟫)) +
      γ₁ * (⟪g₁ₛ, u⟫ - cL * (1 / L * ‖g₁ₛ‖ ^ 2 + μ * ‖u‖ ^ 2 - 2 * μ / L * ⟪g₁ₛ, u⟫)) +
      γ₃ * (2 * ‖u‖ ^ 2 - ‖g₁₁ - g₁ₛ‖ ^ 2 - ‖gₛ₁‖ ^ 2) ≤ 0
  rw [hid]
  nlinarith only [hζ1, hζ4, sq_nonneg ‖u - ζ₂ • g₁₁ - ζ₃ • (g₁ₛ - gₛ₁)‖,
    sq_nonneg ‖g₁₁ - g₁ₛ - gₛ₁‖]

private theorem gda_one_step_core {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {L μ t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave L L 1 μ μ func)
    (hμ : 0 < μ) (hμL : μ < L) (ht : 0 < t)
    (hs : WithLp.toLp 2 ((0 : E), (0 : F)) ∈ saddlePointSet func)
    (x₁ : E) (y₁ : F) :
    ‖x₁ - t • gradX func x₁ y₁‖ ^ 2 + ‖y₁ + t • gradY func x₁ y₁‖ ^ 2 ≤
      gdaRate L μ 1 t * (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2) := by
  have hL : 0 < L := hμ.trans hμL
  have hLμ : 0 < L - μ := sub_pos.2 hμL
  set β := Real.sqrt ((t * (L + μ) - 2) ^ 2 + 4 * t ^ 2)
  have ⟨_, _, hγ1, hγ2, hγ3, _, _⟩ := pep_multipliers_pos hμ hμL ht
  set αbar := 1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2) * t ^ 2 - (L + μ) * t +
    (1 / 2 : ℝ) * (L - μ) * t * β
  set γ₁ := t * (-β + t * (L * (β + t * (L + μ) - 3) - μ + 2 * t) + 2) / β
  set γ₂ := t * (t ^ 2 * (μ * (L + μ) + 2) - μ * t * β + β - t * (L + 3 * μ) + 2) / β
  set γ₃ := t ^ 2 * (β + L * t - μ * t) / (2 * β)
  set cL := L / (2 * (L - μ))
  have hα : gdaRate L μ 1 t = αbar := by
    rw [gdaRate_def]; dsimp only [αbar, β]
    rw [show (L * t + μ * t - 2) ^ 2 + 4 * 1 ^ 2 * t ^ 2 =
      (t * (L + μ) - 2) ^ 2 + 4 * t ^ 2 by ring]; ring
  set gx₁₁ := gradX func x₁ y₁
  set gx₁ₛ := gradX func x₁ 0
  set gxₛ₁ := gradX func 0 y₁
  set gy₁₁ := gradY func x₁ y₁
  set gy₁ₛ := gradY func x₁ 0
  set gyₛ₁ := gradY func 0 y₁
  set hy₁₁ := -gy₁₁
  set hy₁ₛ := -gyₛ₁
  set hyₛ₁ := -gy₁ₛ
  have hgx00 : gradX func 0 0 = 0 := gradX_eq_zero_of_mem_saddlePointSet h hs
  have hgy00 : gradY func 0 0 = 0 := gradY_eq_zero_of_mem_saddlePointSet h hs
  have hfac : 1 / (2 * (1 - μ / L)) = cL := by dsimp only [cL]; field_simp [hL.ne', hLμ.ne']
  have hx1 := h.pepInterpolationResidual_x_nonpos hμL y₁ x₁ 0
  have hx2 := h.pepInterpolationResidual_x_nonpos hμL y₁ 0 x₁
  have hx3 := h.pepInterpolationResidual_x_nonpos hμL 0 x₁ 0
  have hx4 := h.pepInterpolationResidual_x_nonpos hμL 0 0 x₁
  have hy1 := h.pepInterpolationResidual_neg_y_nonpos hμL x₁ y₁ 0
  have hy2 := h.pepInterpolationResidual_neg_y_nonpos hμL x₁ 0 y₁
  have hy3 := h.pepInterpolationResidual_neg_y_nonpos hμL 0 y₁ 0
  have hy4 := h.pepInterpolationResidual_neg_y_nonpos hμL 0 0 y₁
  simp only [Optimization.pepInterpolationResidual_def, hfac, sub_zero, zero_sub, hgx00, hgy00,
    neg_zero, norm_neg, inner_zero_left, inner_neg_right, inner_neg_left, neg_neg]
    at hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4
  have hcl1 : ‖gx₁₁ - gx₁ₛ‖ ^ 2 ≤ ‖y₁‖ ^ 2 := by
    have h1 := h.gradX_lipschitz_y x₁ 0 y₁; simp only [one_mul, sub_zero] at h1
    nlinarith only [h1, norm_nonneg (gx₁₁ - gx₁ₛ), norm_nonneg y₁]
  have hcl2 : ‖gxₛ₁‖ ^ 2 ≤ ‖y₁‖ ^ 2 := by
    have h1 := h.gradX_lipschitz_y 0 0 y₁; simp only [hgx00, sub_zero, one_mul] at h1
    nlinarith only [h1, norm_nonneg gxₛ₁, norm_nonneg y₁]
  have hcl3 : ‖hy₁₁ - hy₁ₛ‖ ^ 2 ≤ ‖x₁‖ ^ 2 := by
    have h1 := h.gradY_lipschitz_x 0 x₁ y₁; simp only [one_mul, sub_zero] at h1
    rw [show hy₁₁ - hy₁ₛ = -(gy₁₁ - gyₛ₁) by dsimp only [hy₁₁, hy₁ₛ]; abel, norm_neg]
    nlinarith only [h1, norm_nonneg (gy₁₁ - gyₛ₁), norm_nonneg x₁]
  have hcl4 : ‖hyₛ₁‖ ^ 2 ≤ ‖x₁‖ ^ 2 := by
    have h1 := h.gradY_lipschitz_x 0 x₁ 0; simp only [hgy00, sub_zero, one_mul] at h1
    rw [show hyₛ₁ = -gy₁ₛ by rfl, norm_neg]; nlinarith only [h1, norm_nonneg gy₁ₛ, norm_nonneg x₁]
  have hqx : ‖x₁ - t • gx₁₁‖ ^ 2 - αbar * ‖x₁‖ ^ 2 +
      γ₁ * (-⟪gxₛ₁, x₁⟫ - cL * (1 / L * ‖gx₁₁ - gxₛ₁‖ ^ 2 + μ * ‖x₁‖ ^ 2 -
        2 * μ / L * ⟪gxₛ₁ - gx₁₁, -x₁⟫)) +
      γ₂ * (⟪gx₁₁, x₁⟫ - cL * (1 / L * ‖gxₛ₁ - gx₁₁‖ ^ 2 + μ * ‖x₁‖ ^ 2 -
        2 * μ / L * ⟪gx₁₁ - gxₛ₁, x₁⟫)) +
      γ₂ * (-cL * (1 / L * ‖gx₁ₛ‖ ^ 2 + μ * ‖x₁‖ ^ 2 - 2 * μ / L * ⟪gx₁ₛ, x₁⟫)) +
      γ₁ * (⟪gx₁ₛ, x₁⟫ - cL * (1 / L * ‖gx₁ₛ‖ ^ 2 + μ * ‖x₁‖ ^ 2 - 2 * μ / L * ⟪gx₁ₛ, x₁⟫)) +
      γ₃ * (2 * ‖x₁‖ ^ 2 - ‖gx₁₁ - gx₁ₛ‖ ^ 2 - ‖gxₛ₁‖ ^ 2) ≤ 0 :=
    pep_quad_nonpos hμ hμL ht x₁ gx₁₁ gx₁ₛ gxₛ₁
  have hqy : ‖y₁ - t • hy₁₁‖ ^ 2 - αbar * ‖y₁‖ ^ 2 +
      γ₁ * (-⟪hyₛ₁, y₁⟫ - cL * (1 / L * ‖hy₁₁ - hyₛ₁‖ ^ 2 + μ * ‖y₁‖ ^ 2 -
        2 * μ / L * ⟪hyₛ₁ - hy₁₁, -y₁⟫)) +
      γ₂ * (⟪hy₁₁, y₁⟫ - cL * (1 / L * ‖hyₛ₁ - hy₁₁‖ ^ 2 + μ * ‖y₁‖ ^ 2 -
        2 * μ / L * ⟪hy₁₁ - hyₛ₁, y₁⟫)) +
      γ₂ * (-cL * (1 / L * ‖hy₁ₛ‖ ^ 2 + μ * ‖y₁‖ ^ 2 - 2 * μ / L * ⟪hy₁ₛ, y₁⟫)) +
      γ₁ * (⟪hy₁ₛ, y₁⟫ - cL * (1 / L * ‖hy₁ₛ‖ ^ 2 + μ * ‖y₁‖ ^ 2 - 2 * μ / L * ⟪hy₁ₛ, y₁⟫)) +
      γ₃ * (2 * ‖y₁‖ ^ 2 - ‖hy₁₁ - hy₁ₛ‖ ^ 2 - ‖hyₛ₁‖ ^ 2) ≤ 0 :=
    pep_quad_nonpos hμ hμL ht y₁ hy₁₁ hy₁ₛ hyₛ₁
  rw [show y₁ - t • hy₁₁ = y₁ + t • gy₁₁ by dsimp only [hy₁₁]; rw [smul_neg, sub_neg_eq_add]] at hqy
  have hx1' : 0 ≤ func x₁ y₁ - func 0 y₁ - ⟪gxₛ₁, x₁⟫ -
      cL * (1 / L * ‖gx₁₁ - gxₛ₁‖ ^ 2 + μ * ‖x₁‖ ^ 2 - 2 * μ / L * ⟪gxₛ₁ - gx₁₁, -x₁⟫) := by
    rw [inner_neg_right]; linarith only [hx1]
  have hx2' : 0 ≤ func 0 y₁ - func x₁ y₁ + ⟪gx₁₁, x₁⟫ -
      cL * (1 / L * ‖gxₛ₁ - gx₁₁‖ ^ 2 + μ * ‖x₁‖ ^ 2 - 2 * μ / L * ⟪gx₁₁ - gxₛ₁, x₁⟫) := by
    linarith only [hx2]
  have hx3' : 0 ≤ func x₁ 0 - func 0 0 -
      cL * (1 / L * ‖gx₁ₛ‖ ^ 2 + μ * ‖x₁‖ ^ 2 - 2 * μ / L * ⟪gx₁ₛ, x₁⟫) := by linarith only [hx3]
  have hx4' : 0 ≤ func 0 0 - func x₁ 0 + ⟪gx₁ₛ, x₁⟫ -
      cL * (1 / L * ‖gx₁ₛ‖ ^ 2 + μ * ‖x₁‖ ^ 2 - 2 * μ / L * ⟪gx₁ₛ, x₁⟫) := by linarith only [hx4]
  have hy1' : 0 ≤ -func x₁ y₁ + func x₁ 0 - ⟪hyₛ₁, y₁⟫ -
      cL * (1 / L * ‖hy₁₁ - hyₛ₁‖ ^ 2 + μ * ‖y₁‖ ^ 2 - 2 * μ / L * ⟪hyₛ₁ - hy₁₁, -y₁⟫) := by
    dsimp only [hy₁₁, hy₁ₛ, hyₛ₁, gy₁₁, gy₁ₛ, gyₛ₁]
    simp only [sub_neg_eq_add, inner_neg_left, inner_neg_right,
      show -gradY func x₁ y₁ + gradY func x₁ 0 = -(gradY func x₁ y₁ - gradY func x₁ 0) by abel,
      show -gradY func x₁ 0 + gradY func x₁ y₁ = gradY func x₁ y₁ - gradY func x₁ 0 by abel,
      norm_neg] at hy1 ⊢
    linarith only [hy1]
  have hy2' : 0 ≤ -func x₁ 0 + func x₁ y₁ + ⟪hy₁₁, y₁⟫ -
      cL * (1 / L * ‖hyₛ₁ - hy₁₁‖ ^ 2 + μ * ‖y₁‖ ^ 2 - 2 * μ / L * ⟪hy₁₁ - hyₛ₁, y₁⟫) := by
    dsimp only [hy₁₁, hy₁ₛ, hyₛ₁, gy₁₁, gy₁ₛ, gyₛ₁]
    simp only [sub_neg_eq_add, inner_neg_left,
      show -gradY func x₁ 0 + gradY func x₁ y₁ = gradY func x₁ y₁ - gradY func x₁ 0 by abel,
      show -gradY func x₁ y₁ + gradY func x₁ 0 = -(gradY func x₁ y₁ - gradY func x₁ 0) by abel]
      at hy2 ⊢
    linarith only [hy2]
  have hy3' : 0 ≤ -func 0 y₁ + func 0 0 -
      cL * (1 / L * ‖hy₁ₛ‖ ^ 2 + μ * ‖y₁‖ ^ 2 - 2 * μ / L * ⟪hy₁ₛ, y₁⟫) := by
    dsimp only [hy₁₁, hy₁ₛ, hyₛ₁, gy₁₁, gy₁ₛ, gyₛ₁]
    simp only [norm_neg, inner_neg_left]
    linarith only [hy3]
  have hy4' : 0 ≤ -func 0 0 + func 0 y₁ + ⟪hy₁ₛ, y₁⟫ -
      cL * (1 / L * ‖hy₁ₛ‖ ^ 2 + μ * ‖y₁‖ ^ 2 - 2 * μ / L * ⟪hy₁ₛ, y₁⟫) := by
    dsimp only [hy₁₁, hy₁ₛ, hyₛ₁, gy₁₁, gy₁ₛ, gyₛ₁]
    simp only [norm_neg, inner_neg_left]
    linarith only [hy4]
  rw [hα]
  linarith only [hqx, hqy,
    mul_nonneg hγ1.le hx1', mul_nonneg hγ2.le hx2', mul_nonneg hγ2.le hx3', mul_nonneg hγ1.le hx4',
    mul_nonneg hγ1.le hy1', mul_nonneg hγ2.le hy2', mul_nonneg hγ2.le hy3', mul_nonneg hγ1.le hy4',
    mul_nonneg hγ3.le (sub_nonneg.2 hcl1), mul_nonneg hγ3.le (sub_nonneg.2 hcl2),
    mul_nonneg hγ3.le (sub_nonneg.2 hcl3), mul_nonneg hγ3.le (sub_nonneg.2 hcl4)]

private theorem gda_one_step_rescaled {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {L Lxy μ t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave L L Lxy μ μ func)
    (hμ : 0 < μ) (hμL : μ < L) (hLxy : 0 < Lxy) (ht : 0 < t)
    {xStar : E} {yStar : F} (hs : WithLp.toLp 2 (xStar, yStar) ∈ saddlePointSet func)
    (x₁ : E) (y₁ : F) :
    ‖x₁ - t • gradX func x₁ y₁ - xStar‖ ^ 2 + ‖y₁ + t • gradY func x₁ y₁ - yStar‖ ^ 2 ≤
      gdaRate L μ Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) := by
  set c := 1 / Lxy
  have hc : 0 < c := by positivity
  set func' : E → F → ℝ := fun x y ↦ c * func (x + xStar) (y + yStar)
  have h' : IsSmoothConvexConcave (c * L) (c * L) (c * Lxy) (c * μ) (c * μ) func' :=
    (h.translate xStar yStar).const_mul hc
  rw [show c * Lxy = 1 by dsimp only [c]; field_simp [hLxy.ne']] at h'
  have hs' : WithLp.toLp 2 ((0 : E), (0 : F)) ∈ saddlePointSet func' := by
    rw [mem_saddlePointSet_iff_le] at hs ⊢
    exact ⟨fun y' ↦ by simpa [func'] using mul_le_mul_of_nonneg_left (hs.1 (y' + yStar)) hc.le,
      fun x' ↦ by simpa [func'] using mul_le_mul_of_nonneg_left (hs.2 (x' + xStar)) hc.le⟩
  have hgx' : ∀ x y, gradX func' x y = c • gradX func (x + xStar) (y + yStar) := by
    intro x y
    have htr : HasFDerivAt (fun x' ↦ func (x' + xStar) (y + yStar))
        (innerSL ℝ (gradX func (x + xStar) (y + yStar))) x := by
      simpa [Function.comp_def] using ((h.hasLipschitzGrad_x (y + yStar)).hasFDerivAt
        (x + xStar)).comp x ((hasFDerivAt_id x).add_const xStar)
    have hfd : HasFDerivAt (fun x' ↦ func' x' y)
        (innerSL ℝ (c • gradX func (x + xStar) (y + yStar))) x := by
      convert htr.const_mul c using 1; ext v; simp
    exact gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd)
  have hgy' : ∀ x y, gradY func' x y = c • gradY func (x + xStar) (y + yStar) := by
    intro x y
    have htr : HasFDerivAt (fun y' ↦ func (x + xStar) (y' + yStar))
        (innerSL ℝ (gradY func (x + xStar) (y + yStar))) y := by
      simpa [Function.comp_def] using ((h.hasLipschitzGrad_y (x + xStar)).hasFDerivAt
        (y + yStar)).comp y ((hasFDerivAt_id y).add_const yStar)
    have hfd : HasFDerivAt (fun y' ↦ func' x y')
        (innerSL ℝ (c • gradY func (x + xStar) (y + yStar))) y := by
      convert htr.const_mul c using 1; ext v; simp
    exact gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd)
  have hcore := gda_one_step_core h' (mul_pos hc hμ) (mul_lt_mul_of_pos_left hμL hc)
    (mul_pos hLxy ht) hs' (x₁ - xStar) (y₁ - yStar)
  have hct : Lxy * t * c = t := by dsimp only [c]; field_simp [hLxy.ne']
  have hx_eq : (x₁ - xStar) - (Lxy * t) • gradX func' (x₁ - xStar) (y₁ - yStar) =
      x₁ - t • gradX func x₁ y₁ - xStar := by
    rw [hgx', sub_add_cancel, sub_add_cancel, smul_smul, hct]; abel
  have hy_eq : (y₁ - yStar) + (Lxy * t) • gradY func' (x₁ - xStar) (y₁ - yStar) =
      y₁ + t • gradY func x₁ y₁ - yStar := by
    rw [hgy', sub_add_cancel, sub_add_cancel, smul_smul, hct]; abel
  have hrate : gdaRate (c * L) (c * μ) 1 (Lxy * t) = gdaRate L μ Lxy t := by
    rw [gdaRate_def, gdaRate_def]
    have hrad : (c * L * (Lxy * t) + c * μ * (Lxy * t) - 2) ^ 2 + 4 * 1 ^ 2 * (Lxy * t) ^ 2 =
        (L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2 := by
      dsimp only [c]; field_simp [hLxy.ne']
    rw [hrad]; dsimp only [c]; field_simp [hLxy.ne']
  rw [hx_eq, hy_eq, hrate] at hcore
  exact hcore

private theorem min_le_max_of_nontrivial {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hne : Nontrivial E ∨ Nontrivial F) :
    min μx μy ≤ max Lx Ly := by
  rcases hne with hE | hF
  · obtain ⟨u, v, huv⟩ := hE.exists_pair_ne
    have hlo := (h.hasBoundedCurvature_x 0).add_inner_add_half_le_of_mem_subdifferential
      (h.gradX_mem_subdifferential u 0) v
    have hhi := (h.hasBoundedCurvature_x 0).le_add_inner_add_half_of_mem_subdifferential
      (h.gradX_mem_subdifferential u 0) v
    have hpos : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 huv.symm))
    exact (min_le_left μx μy).trans ((by nlinarith : μx ≤ Lx).trans (le_max_left Lx Ly))
  · obtain ⟨u, v, huv⟩ := hF.exists_pair_ne
    have hlo := (h.hasBoundedCurvature_neg_y 0).add_inner_add_half_le_of_mem_subdifferential
      (h.neg_gradY_mem_subdifferential 0 u) v
    have hhi := (h.hasBoundedCurvature_neg_y 0).le_add_inner_add_half_of_mem_subdifferential
      (h.neg_gradY_mem_subdifferential 0 u) v
    have hpos : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 huv.symm))
    exact (min_le_right μx μy).trans ((by nlinarith : μy ≤ Ly).trans (le_max_right Lx Ly))

/-- One-step linear convergence rate for gradient descent-ascent on strongly convex-strongly
concave smooth saddle-point problems. -/
theorem gda_one_step_rate {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Lx Ly Lxy μx μy t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hμ : 0 < min μx μy)
    (ht : t ∈ Ioo 0 (2 * min μx μy / (min μx μy * max Lx Ly + Lxy ^ 2)))
    {xStar : E} {yStar : F} (hs : WithLp.toLp 2 (xStar, yStar) ∈ saddlePointSet func)
    (x₁ : E) (y₁ : F) :
    let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
    ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 ≤
      gdaRate (max Lx Ly) (min μx μy) Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) := by
  dsimp only
  rw [gdaStep_def]
  by_cases htriv : Subsingleton E ∧ Subsingleton F
  · rcases htriv with ⟨hE, hF⟩
    rw [Subsingleton.elim (x₁ - t • gradX func x₁ y₁) xStar,
      Subsingleton.elim (y₁ + t • gradY func x₁ y₁) yStar,
      Subsingleton.elim x₁ xStar, Subsingleton.elim y₁ yStar]
    simp
  · have hne : Nontrivial E ∨ Nontrivial F := by
      rw [not_and_or, ← not_nontrivial_iff_subsingleton, ← not_nontrivial_iff_subsingleton,
        not_not, not_not] at htriv
      exact htriv
    set L := max Lx Ly
    set μ := min μx μy
    have hμL : μ ≤ L := min_le_max_of_nontrivial h hne
    have hbound : ∀ ε : ℝ, 0 < ε →
        ‖x₁ - t • gradX func x₁ y₁ - xStar‖ ^ 2 + ‖y₁ + t • gradY func x₁ y₁ - yStar‖ ^ 2 ≤
          gdaRate (L + ε) μ (Lxy + ε) t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) := by
      intro ε hε
      exact gda_one_step_rescaled
        (h.mono ((le_max_left Lx Ly).trans (by linarith))
          ((le_max_right Lx Ly).trans (by linarith)) (by linarith)
          hμ.le (min_le_left μx μy) hμ.le (min_le_right μx μy))
        hμ (by linarith) (add_pos_of_nonneg_of_pos h.lxy_nonneg hε) ht.1 hs x₁ y₁
    have hcont : Continuous (fun ε : ℝ ↦
        gdaRate (L + ε) μ (Lxy + ε) t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2)) := by
      have heq : (fun ε : ℝ ↦
            gdaRate (L + ε) μ (Lxy + ε) t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2)) =
          fun ε ↦ (1 + (1 / 2 : ℝ) * ((L + ε) ^ 2 + μ ^ 2 + 2 * (Lxy + ε) ^ 2) * t ^ 2 -
            ((L + ε) + μ) * t + (1 / 2 : ℝ) * ((L + ε) - μ) * t *
              Real.sqrt (((L + ε) * t + μ * t - 2) ^ 2 + 4 * (Lxy + ε) ^ 2 * t ^ 2)) *
            (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) := by
        ext ε; rw [gdaRate_def]
      rw [heq]; fun_prop
    have htend : Tendsto (fun ε : ℝ ↦
        gdaRate (L + ε) μ (Lxy + ε) t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2))
        (nhdsWithin 0 (Ioi 0))
        (nhds (gdaRate L μ Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2))) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound ε hε)

/-- Multi-step linear convergence rate for `k` iterations of gradient descent-ascent. -/
theorem gda_iter_rate {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Lx Ly Lxy μx μy t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hμ : 0 < min μx μy)
    (ht : t ∈ Ioo 0 (2 * min μx μy / (min μx μy * max Lx Ly + Lxy ^ 2)))
    {xStar : E} {yStar : F} (hs : WithLp.toLp 2 (xStar, yStar) ∈ saddlePointSet func)
    (k : ℕ) (z₁ : WithLp 2 (E × F)) :
    ‖(WithLp.ofLp (gdaIter func t k z₁)).1 - xStar‖ ^ 2 +
      ‖(WithLp.ofLp (gdaIter func t k z₁)).2 - yStar‖ ^ 2 ≤
      gdaRate (max Lx Ly) (min μx μy) Lxy t ^ k *
        (‖(WithLp.ofLp z₁).1 - xStar‖ ^ 2 + ‖(WithLp.ofLp z₁).2 - yStar‖ ^ 2) := by
  by_cases htriv : Subsingleton E ∧ Subsingleton F
  · rcases htriv with ⟨hE, hF⟩
    rw [Subsingleton.elim (WithLp.ofLp (gdaIter func t k z₁)).1 xStar,
      Subsingleton.elim (WithLp.ofLp (gdaIter func t k z₁)).2 yStar,
      Subsingleton.elim (WithLp.ofLp z₁).1 xStar,
      Subsingleton.elim (WithLp.ofLp z₁).2 yStar]
    simp
  · have hne : Nontrivial E ∨ Nontrivial F := by
      rw [not_and_or, ← not_nontrivial_iff_subsingleton, ← not_nontrivial_iff_subsingleton,
        not_not, not_not] at htriv
      exact htriv
    have hr0 : 0 ≤ gdaRate (max Lx Ly) (min μx μy) Lxy t :=
      (gdaRate_mem_Ico hμ (min_le_max_of_nontrivial h hne) ht).1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [gdaIter_succ]
      set w := gdaIter func t k z₁
      have hstep := gda_one_step_rate h hμ ht hs (WithLp.ofLp w).1 (WithLp.ofLp w).2
      dsimp only at hstep
      have hw : WithLp.toLp 2 ((WithLp.ofLp w).1, (WithLp.ofLp w).2) = w := rfl
      rw [hw] at hstep
      calc ‖(WithLp.ofLp (gdaStep func t w)).1 - xStar‖ ^ 2 +
              ‖(WithLp.ofLp (gdaStep func t w)).2 - yStar‖ ^ 2
          ≤ gdaRate (max Lx Ly) (min μx μy) Lxy t *
              (‖(WithLp.ofLp w).1 - xStar‖ ^ 2 + ‖(WithLp.ofLp w).2 - yStar‖ ^ 2) := hstep
        _ ≤ gdaRate (max Lx Ly) (min μx μy) Lxy t *
              (gdaRate (max Lx Ly) (min μx μy) Lxy t ^ k *
                (‖(WithLp.ofLp z₁).1 - xStar‖ ^ 2 + ‖(WithLp.ofLp z₁).2 - yStar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left ih hr0
        _ = gdaRate (max Lx Ly) (min μx μy) Lxy t ^ (k + 1) *
              (‖(WithLp.ofLp z₁).1 - xStar‖ ^ 2 + ‖(WithLp.ofLp z₁).2 - yStar‖ ^ 2) := by ring

end TheoremGDA

/-! ### Dominance over the variational-inequality convergence bound -/

section VIDominance

/-- The exact GDA convergence factor strictly improves upon the classical variational-inequality
bound on `(0, μ / (2L²))`, with gap at least `(2L² + Lμ - μ²) t² ≥ 2L² t²`. -/
theorem gdaRate_dominates_vi {L μ t : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (ht : t ∈ Ioo 0 (μ / (2 * L ^ 2))) :
    2 * L ^ 2 * t ^ 2 ≤ (2 * L ^ 2 + L * μ - μ ^ 2) * t ^ 2 ∧
      (2 * L ^ 2 + L * μ - μ ^ 2) * t ^ 2 ≤
        (1 + 4 * L ^ 2 * t ^ 2 - 2 * μ * t) - gdaRate L μ L t := by
  have hL : 0 < L := hμ.trans_le hμL
  constructor
  · nlinarith [sq_nonneg t, mul_nonneg hμ.le (sub_nonneg.2 hμL)]
  · have h2Lt : 2 * L * t < 1 := by
      have h1 : t * (2 * L ^ 2) < μ := (lt_div_iff₀ (by positivity)).1 ht.2
      nlinarith
    have hsub : 0 ≤ 2 - L * t - μ * t := by nlinarith [ht.1]
    have hsqrt_le : Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * L ^ 2 * t ^ 2) ≤
        2 - L * t - μ * t + 2 * L * t := by
      rw [Real.sqrt_le_iff]
      refine ⟨by nlinarith [ht.1], ?_⟩
      nlinarith [mul_nonneg (mul_nonneg hL.le ht.1.le) hsub]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.2 hμL)) ht.1.le)
    rw [gdaRate_def]; nlinarith

/-- Monotonicity of `gdaRate L μ Lxy t` in the coupling constant `Lxy ≥ 0` when `μ ≤ L` and
`0 ≤ t`. -/
theorem gdaRate_mono_lxy {L μ Lxy₁ Lxy₂ t : ℝ} (hμL : μ ≤ L) (hLxy₁ : 0 ≤ Lxy₁)
    (hLxy : Lxy₁ ≤ Lxy₂) (ht : 0 ≤ t) :
    gdaRate L μ Lxy₁ t ≤ gdaRate L μ Lxy₂ t := by
  rw [gdaRate_def, gdaRate_def]
  have hLxy₂ : 0 ≤ Lxy₂ := hLxy₁.trans hLxy
  have hsq : Lxy₁ ^ 2 ≤ Lxy₂ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * Lxy₁ ^ 2 * t ^ 2) ≤
      Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * Lxy₂ ^ 2 * t ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  have hmul := mul_le_mul_of_nonneg_left hsqrt
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.2 hμL)) ht)
  nlinarith [sq_nonneg t]

/-- For any `0 ≤ Lxy ≤ L` and `0 < μ ≤ L`, the GDA rate `gdaRate L μ Lxy t` dominates the
classical variational-inequality bound `1 + 4 L² t² - 2 μ t` on `(0, μ / (2 L²))`. -/
theorem gdaRate_dominates_vi_of_le {L μ Lxy t : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hLxy0 : 0 ≤ Lxy) (hLxy : Lxy ≤ L) (ht : t ∈ Ioo 0 (μ / (2 * L ^ 2))) :
    2 * L ^ 2 * t ^ 2 ≤ (2 * L ^ 2 + L * μ - μ ^ 2) * t ^ 2 ∧
      (2 * L ^ 2 + L * μ - μ ^ 2) * t ^ 2 ≤
        (1 + 4 * L ^ 2 * t ^ 2 - 2 * μ * t) - gdaRate L μ Lxy t := by
  obtain ⟨h1, h2⟩ := gdaRate_dominates_vi hμ hμL ht
  have hmono := gdaRate_mono_lxy hμL hLxy0 hLxy ht.1.le
  exact ⟨h1, by linarith⟩

/-- The variational-inequality step-size interval `(0, μ / (2L²))` is contained in the GDA
step-size interval `(0, 2μ / (L(L + μ)))`. -/
theorem gda_step_interval_subset_vi {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    Ioo 0 (μ / (2 * L ^ 2)) ⊆ Ioo 0 (2 * μ / (L * (L + μ))) := by
  have hL : 0 < L := hμ.trans_le hμL
  intro t ht
  refine ⟨ht.1, ht.2.trans_le ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hμ hL]

end VIDominance

/-! ### Proposition 2.3: Optimal step length and optimal contraction factor -/

section OptimalStep

private theorem gdaOptStep_sqrt_rad {L μ Lxy : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hLxy : 0 ≤ Lxy) :
    Real.sqrt ((L * gdaOptStep L μ Lxy + μ * gdaOptStep L μ Lxy - 2) ^ 2 +
        4 * Lxy ^ 2 * gdaOptStep L μ Lxy ^ 2) =
      2 * Lxy / Real.sqrt (Lxy ^ 2 + L * μ) := by
  have hL : 0 < L := hμ.trans_le hμL
  set S := Real.sqrt (Lxy ^ 2 + L * μ)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hSsq : S ^ 2 = Lxy ^ 2 + L * μ := Real.sq_sqrt (by positivity)
  have hD : 0 < 4 * Lxy ^ 2 + (L + μ) ^ 2 := by positivity
  have hrad : (L * gdaOptStep L μ Lxy + μ * gdaOptStep L μ Lxy - 2) ^ 2 +
      4 * Lxy ^ 2 * gdaOptStep L μ Lxy ^ 2 = (2 * Lxy / S) ^ 2 := by
    rw [gdaOptStep_def]
    change (L * (2 * ((L + μ) * S + Lxy * (μ - L)) / ((4 * Lxy ^ 2 + (L + μ) ^ 2) * S)) +
        μ * (2 * ((L + μ) * S + Lxy * (μ - L)) / ((4 * Lxy ^ 2 + (L + μ) ^ 2) * S)) - 2) ^ 2 +
      4 * Lxy ^ 2 * (2 * ((L + μ) * S + Lxy * (μ - L)) / ((4 * Lxy ^ 2 + (L + μ) ^ 2) * S)) ^ 2 =
      (2 * Lxy / S) ^ 2
    field_simp [hD.ne', hS.ne']; ring_nf; simp only [hSsq]; ring
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- Evaluating `gdaRate` at the optimal step length `gdaOptStep` yields `gdaOptRate`. -/
theorem gdaRate_gdaOptStep {L μ Lxy : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hLxy : 0 ≤ Lxy) :
    gdaRate L μ Lxy (gdaOptStep L μ Lxy) = gdaOptRate L μ Lxy := by
  have hL : 0 < L := hμ.trans_le hμL
  set S := Real.sqrt (Lxy ^ 2 + L * μ)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hSsq : S ^ 2 = Lxy ^ 2 + L * μ := Real.sq_sqrt (by positivity)
  have hD : 0 < 4 * Lxy ^ 2 + (L + μ) ^ 2 := by positivity
  have hD' : (L + μ) ^ 2 + 4 * Lxy ^ 2 ≠ 0 := by linarith
  have hcomm : Real.sqrt (L * μ + Lxy ^ 2) = S := by dsimp only [S]; rw [add_comm]
  rw [gdaRate_def, gdaOptStep_sqrt_rad hμ hμL hLxy, gdaOptStep_def, gdaOptRate_def, hcomm]
  change 1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2 * Lxy ^ 2) *
      (2 * ((L + μ) * S + Lxy * (μ - L)) / ((4 * Lxy ^ 2 + (L + μ) ^ 2) * S)) ^ 2 -
      (L + μ) * (2 * ((L + μ) * S + Lxy * (μ - L)) / ((4 * Lxy ^ 2 + (L + μ) ^ 2) * S)) +
      (1 / 2 : ℝ) * (L - μ) *
        (2 * ((L + μ) * S + Lxy * (μ - L)) / ((4 * Lxy ^ 2 + (L + μ) ^ 2) * S)) *
        (2 * Lxy / S) =
    (8 * Lxy * (L ^ 2 - μ ^ 2) * S + (L ^ 2 - μ ^ 2) ^ 2 + 16 * Lxy ^ 2 * (L * μ + Lxy ^ 2)) /
      ((L + μ) ^ 2 + 4 * Lxy ^ 2) ^ 2
  field_simp [hD.ne', hD', hS.ne']; ring_nf
  simp only [show S ^ 3 = S * S ^ 2 by ring, hSsq]; ring

/-- Quantitative contraction gap at the optimal step length:
`1 - gdaOptRate L μ Lxy > 1 / (2 * (L / μ + Lxy ^ 2 / μ ^ 2))`, giving iteration complexity
`O((L / μ + Lxy² / μ²) ln(1 / ε))`. -/
theorem one_sub_gdaOptRate_gt {L μ Lxy : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hLxy : 0 ≤ Lxy) :
    1 / (2 * (L / μ + Lxy ^ 2 / μ ^ 2)) < 1 - gdaOptRate L μ Lxy := by
  have hL : 0 < L := hμ.trans_le hμL
  set S := Real.sqrt (Lxy ^ 2 + L * μ)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hSsq : S ^ 2 = Lxy ^ 2 + L * μ := Real.sq_sqrt (by positivity)
  set D := (L + μ) ^ 2 + 4 * Lxy ^ 2
  have hD : 0 < D := by positivity
  set A := D ^ 2 - (L ^ 2 - μ ^ 2) ^ 2 - 16 * Lxy ^ 2 * (L * μ + Lxy ^ 2)
  set B := 8 * Lxy * (L ^ 2 - μ ^ 2) * S
  have hA_eq : A = 4 * L * μ * (L + μ) ^ 2 + 8 * Lxy ^ 2 * (L ^ 2 + μ ^ 2) := by
    dsimp only [A, D]; ring
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]; have : 0 ≤ L ^ 2 - μ ^ 2 := by nlinarith
    positivity
  have hid : A ^ 2 - B ^ 2 = 16 * L ^ 2 * μ ^ 2 * D ^ 2 := by
    rw [hA_eq]; dsimp only [B, D]; linear_combination -(8 * Lxy * (L ^ 2 - μ ^ 2)) ^ 2 * hSsq
  have hBA : B < A := by
    nlinarith [hA_pos, hB_nonneg, hid, show 0 < 16 * L ^ 2 * μ ^ 2 * D ^ 2 by positivity]
  have hA_le : A ≤ 16 * L ^ 2 * (L * μ + Lxy ^ 2) := by
    rw [hA_eq]
    have h1 : (L + μ) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    have h2 : L ^ 2 + μ ^ 2 ≤ 2 * L ^ 2 := by nlinarith
    nlinarith [mul_pos hL hμ, sq_nonneg Lxy]
  have hAB_lt : A + B < 32 * L ^ 2 * (L * μ + Lxy ^ 2) := by linarith
  have hAB_pos : 0 < A + B := by linarith
  have h1sub : 1 - gdaOptRate L μ Lxy = (A - B) / D ^ 2 := by
    rw [gdaOptRate_def, show Real.sqrt (L * μ + Lxy ^ 2) = S by dsimp only [S]; rw [add_comm]]
    dsimp only [A, B, D]
    field_simp [hD.ne']
    ring
  have h1sub_eq : 1 - gdaOptRate L μ Lxy = 16 * L ^ 2 * μ ^ 2 / (A + B) := by
    rw [h1sub, div_eq_div_iff (pow_ne_zero 2 hD.ne') hAB_pos.ne']
    linear_combination hid
  rw [h1sub_eq, show 1 / (2 * (L / μ + Lxy ^ 2 / μ ^ 2)) =
      16 * L ^ 2 * μ ^ 2 / (32 * L ^ 2 * (L * μ + Lxy ^ 2)) by
    field_simp [hμ.ne', hL.ne', (show L * μ + Lxy ^ 2 ≠ 0 by positivity)]; ring]
  exact div_lt_div_of_pos_left (by positivity) hAB_pos hAB_lt

/-- The optimal step length `gdaOptStep` lies strictly inside `(0, 2μ / (μL + Lxy²))`. -/
theorem gdaOptStep_mem_Ioo {L μ Lxy : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hLxy : 0 ≤ Lxy) :
    gdaOptStep L μ Lxy ∈ Ioo 0 (2 * μ / (μ * L + Lxy ^ 2)) := by
  have hL : 0 < L := hμ.trans_le hμL
  set S := Real.sqrt (Lxy ^ 2 + L * μ)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hSsq : S ^ 2 = Lxy ^ 2 + L * μ := Real.sq_sqrt (by positivity)
  have ht_pos : 0 < gdaOptStep L μ Lxy := by
    rw [gdaOptStep_def]
    change 0 < 2 * ((L + μ) * S + Lxy * (μ - L)) / ((4 * Lxy ^ 2 + (L + μ) ^ 2) * S)
    have hnum : 0 < (L + μ) * S + Lxy * (μ - L) := by
      have hsq : (Lxy * (L - μ)) ^ 2 < ((L + μ) * S) ^ 2 := by
        rw [mul_pow, mul_pow, hSsq]
        nlinarith [mul_pos hL hμ, sq_nonneg Lxy, sq_nonneg (L + μ)]
      nlinarith [mul_nonneg hLxy (sub_nonneg.2 hμL), mul_pos (add_pos hL hμ) hS]
    positivity
  have hopt_lt_one : gdaOptRate L μ Lxy < 1 := by
    have hgap := one_sub_gdaOptRate_gt hμ hμL hLxy
    have hpos : (0 : ℝ) < 1 / (2 * (L / μ + Lxy ^ 2 / μ ^ 2)) := by positivity
    linarith
  have hpoly_neg : gdaRatePoly L μ Lxy (gdaOptStep L μ Lxy) < 0 := by
    have hr := gdaRate_gdaOptStep hμ hμL hLxy
    rw [gdaRate_eq_one_add_poly] at hr; linarith
  refine ⟨ht_pos, ?_⟩
  by_contra hge
  push Not at hge
  set T := 2 * μ / (μ * L + Lxy ^ 2)
  set tStar := gdaOptStep L μ Lxy
  have hT : 0 < T := by positivity
  have hT0 : gdaRatePoly L μ Lxy T = 0 := gdaRatePoly_upper_endpoint hμ hμL
  have hcomb : (1 - T / tStar) * 0 + (T / tStar) * tStar = T := by field_simp [ht_pos.ne']; ring
  have hle := (gdaRatePoly_strictConvexOn_Ici (c := Lxy) hμ hμL).convexOn.2
    (le_refl 0) ht_pos.le (sub_nonneg.2 ((div_le_one ht_pos).2 hge)) (div_nonneg hT.le ht_pos.le)
    (by ring)
  simp only [smul_eq_mul, hcomb, gdaRatePoly_zero, hT0] at hle
  nlinarith [div_pos hT ht_pos]

private theorem hasDerivAt_gdaRate_gdaOptStep {L μ Lxy : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hLxy : 0 < Lxy) :
    HasDerivAt (gdaRate L μ Lxy) 0 (gdaOptStep L μ Lxy) := by
  have hL : 0 < L := hμ.trans_le hμL
  set tStar := gdaOptStep L μ Lxy
  set S := Real.sqrt (Lxy ^ 2 + L * μ)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hSsq : S ^ 2 = Lxy ^ 2 + L * μ := Real.sq_sqrt (by positivity)
  have hD : 0 < 4 * Lxy ^ 2 + (L + μ) ^ 2 := by positivity
  have hsqrt_val : Real.sqrt ((L * tStar + μ * tStar - 2) ^ 2 + 4 * Lxy ^ 2 * tStar ^ 2) =
      2 * Lxy / S := gdaOptStep_sqrt_rad hμ hμL hLxy.le
  have hrad_ne : (L * tStar + μ * tStar - 2) ^ 2 + 4 * Lxy ^ 2 * tStar ^ 2 ≠ 0 := by
    have h0 : 0 ≤ (L * tStar + μ * tStar - 2) ^ 2 + 4 * Lxy ^ 2 * tStar ^ 2 := by positivity
    rw [← Real.sq_sqrt h0, hsqrt_val]; positivity
  have hlin : HasDerivAt (fun t ↦ L * t + μ * t - 2) (L + μ) tStar := by
    simpa using (((hasDerivAt_id tStar).const_mul L).add
      ((hasDerivAt_id tStar).const_mul μ)).sub_const 2
  have hrad_d : HasDerivAt (fun t ↦ (L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2)
      (2 * (L * tStar + μ * tStar - 2) * (L + μ) + 8 * Lxy ^ 2 * tStar) tStar := by
    have h1 := hlin.fun_pow 2
    have h2 := ((hasDerivAt_id tStar).fun_pow 2).const_mul (4 * Lxy ^ 2)
    have hadd := h1.fun_add h2
    convert hadd using 1
    · ext t; simp only [id_eq]
    · simp only [id_eq]; norm_num; ring
  have hsqrt_d : HasDerivAt (fun t ↦ Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2))
      ((2 * (L * tStar + μ * tStar - 2) * (L + μ) + 8 * Lxy ^ 2 * tStar) /
        (2 * Real.sqrt ((L * tStar + μ * tStar - 2) ^ 2 + 4 * Lxy ^ 2 * tStar ^ 2))) tStar := by
    have hc := (Real.hasDerivAt_sqrt hrad_ne).comp tStar hrad_d
    change HasDerivAt (fun t ↦ Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2)) _ tStar
      at hc
    convert hc using 1; ring
  have hprod_d : HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * (L - μ) * t *
        Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2))
      ((1 / 2 : ℝ) * (L - μ) *
          Real.sqrt ((L * tStar + μ * tStar - 2) ^ 2 + 4 * Lxy ^ 2 * tStar ^ 2) +
        (1 / 2 : ℝ) * (L - μ) * tStar *
          ((2 * (L * tStar + μ * tStar - 2) * (L + μ) + 8 * Lxy ^ 2 * tStar) /
            (2 * Real.sqrt
              ((L * tStar + μ * tStar - 2) ^ 2 + 4 * Lxy ^ 2 * tStar ^ 2)))) tStar := by
    have hpre : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (L - μ) * t) ((1 / 2 : ℝ) * (L - μ)) tStar := by
      simpa using (hasDerivAt_id tStar).const_mul ((1 / 2 : ℝ) * (L - μ))
    exact hpre.mul hsqrt_d
  have hpoly_d : HasDerivAt
      (fun t ↦ 1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2 * Lxy ^ 2) * t ^ 2 - (L + μ) * t)
      ((L ^ 2 + μ ^ 2 + 2 * Lxy ^ 2) * tStar - (L + μ)) tStar := by
    have h1 := ((hasDerivAt_id tStar).fun_pow 2).const_mul
      ((1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2 * Lxy ^ 2))
    have hsub := ((hasDerivAt_const tStar (1 : ℝ)).fun_add h1).fun_sub
      ((hasDerivAt_id tStar).const_mul (L + μ))
    convert hsub using 1
    · ext t; simp only [id_eq]
    · simp only [id_eq]; norm_num; ring
  have hfull := hpoly_d.fun_add hprod_d
  have heq : gdaRate L μ Lxy = fun t ↦
      (1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2 * Lxy ^ 2) * t ^ 2 - (L + μ) * t) +
        (1 / 2 : ℝ) * (L - μ) * t * Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2) := by
    ext t; exact gdaRate_def L μ Lxy t
  rw [heq]
  convert hfull using 1
  rw [hsqrt_val]
  have htStar_def : tStar = 2 * ((L + μ) * S + Lxy * (μ - L)) / ((4 * Lxy ^ 2 + (L + μ) ^ 2) * S) :=
    gdaOptStep_def L μ Lxy
  rw [htStar_def]
  field_simp [hD.ne', hS.ne', hLxy.ne']
  ring_nf

/-- In the separable case `Lxy = 0`, the optimal step length simplifies to `2 / (L + μ)`. -/
theorem gdaOptStep_zero {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    gdaOptStep L μ 0 = 2 / (L + μ) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hS : 0 < Real.sqrt (L * μ) := Real.sqrt_pos.2 (by positivity)
  rw [gdaOptStep_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_mul, add_zero,
    mul_zero]
  field_simp [hS.ne', (add_pos hL hμ).ne']

/-- In the separable case `Lxy = 0`, the optimal contraction factor simplifies to
`((L - μ) / (L + μ))²`. -/
theorem gdaOptRate_zero {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    gdaOptRate L μ 0 = ((L - μ) / (L + μ)) ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  rw [gdaOptRate_def]
  simp only [mul_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  field_simp [(add_pos hL hμ).ne']; ring

/-- The optimal step length `gdaOptStep` is the unique strict minimizer of `gdaRate` on
`[0, 2μ / (μL + Lxy²)]`. -/
theorem gdaOptStep_unique_min {L μ Lxy t : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hLxy : 0 ≤ Lxy)
    (ht : t ∈ Icc 0 (2 * μ / (μ * L + Lxy ^ 2))) (hne : t ≠ gdaOptStep L μ Lxy) :
    gdaOptRate L μ Lxy < gdaRate L μ Lxy t := by
  have hL : 0 < L := hμ.trans_le hμL
  rcases hLxy.eq_or_lt with rfl | hLxy_pos
  · rw [gdaOptStep_zero hμ hμL] at hne
    rw [gdaOptRate_zero hμ hμL, gdaRate_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_mul, Real.sqrt_sq_eq_abs]
    have h0 : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.2 hμL) (add_pos hL hμ).le
    rcases le_or_gt ((L + μ) * t) 2 with hle | hgt
    · rw [abs_of_nonpos (by linarith)]
      rw [show 1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2) * t ^ 2 - (L + μ) * t +
          (1 / 2 : ℝ) * (L - μ) * t * -(L * t + μ * t - 2) = (1 - μ * t) ^ 2 by ring]
      have hlt : t < 2 / (L + μ) :=
        lt_of_le_of_ne ((le_div_iff₀ (add_pos hL hμ)).2 (by linarith)) hne
      have h1 : (L - μ) / (L + μ) < 1 - μ * t := by
        have h2 := mul_lt_mul_of_pos_left hlt hμ
        have h3 : 1 - μ * (2 / (L + μ)) = (L - μ) / (L + μ) := by
          field_simp [(add_pos hL hμ).ne']; ring
        linarith
      nlinarith
    · rw [abs_of_pos (by linarith)]
      rw [show 1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2) * t ^ 2 - (L + μ) * t +
          (1 / 2 : ℝ) * (L - μ) * t * (L * t + μ * t - 2) = (L * t - 1) ^ 2 by ring]
      have hlt : 2 / (L + μ) < t := (div_lt_iff₀ (add_pos hL hμ)).2 (by linarith)
      have h1 : (L - μ) / (L + μ) < L * t - 1 := by
        have h2 := mul_lt_mul_of_pos_left hlt hL
        have h3 : L * (2 / (L + μ)) - 1 = (L - μ) / (L + μ) := by
          field_simp [(add_pos hL hμ).ne']; ring
        linarith
      nlinarith
  · rw [← gdaRate_gdaOptStep hμ hμL hLxy_pos.le]
    set tStar := gdaOptStep L μ Lxy
    have htStar_pos : 0 < tStar := (gdaOptStep_mem_Ioo hμ hμL hLxy_pos.le).1
    have hsc_poly := gdaRatePoly_strictConvexOn_Ici (c := Lxy) hμ hμL
    have hsc : StrictConvexOn ℝ (Ici 0) (gdaRate L μ Lxy) := by
      refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
      have h1 := hsc_poly.2 hx hy hxy ha hb hab
      simp only [gdaRate_eq_one_add_poly, smul_eq_mul] at h1 ⊢; nlinarith
    set m := (1 / 2 : ℝ) * tStar + (1 / 2 : ℝ) * t
    have hm_nonneg : 0 ≤ m := by dsimp only [m]; linarith [htStar_pos, ht.1]
    have hderiv : HasDerivAt (gdaRate L μ Lxy) 0 (tStar + (0 : ℝ) * (m - tStar)) := by
      simpa using hasDerivAt_gdaRate_gdaOptStep hμ hμL hLxy_pos
    have hcomp : HasDerivAt (fun θ : ℝ ↦ gdaRate L μ Lxy (tStar + θ * (m - tStar))) 0 0 := by
      have haff : HasDerivAt (fun θ : ℝ ↦ tStar + θ * (m - tStar)) (m - tStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (m - tStar)).const_add tStar
      have hc := hderiv.comp (0 : ℝ) haff
      rw [zero_mul] at hc
      exact hc
    have htend : Tendsto (fun θ : ℝ ↦
        (gdaRate L μ Lxy (tStar + θ * (m - tStar)) - gdaRate L μ Lxy tStar) / θ)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ hx.ne'))
      simpa [zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul] using h1
    have hsec : ∀ᶠ θ : ℝ in nhdsWithin 0 (Ioi 0),
        (gdaRate L μ Lxy (tStar + θ * (m - tStar)) - gdaRate L μ Lxy tStar) / θ ≤
          gdaRate L μ Lxy m - gdaRate L μ Lxy tStar := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
      have hle := hsc.convexOn.2 htStar_pos.le hm_nonneg (sub_nonneg.2 hθ.2.le) hθ.1.le (by ring)
      simp only [smul_eq_mul] at hle
      rw [show (1 - θ) * tStar + θ * m = tStar + θ * (m - tStar) by ring] at hle
      rw [div_le_iff₀ hθ.1]; linarith
    have hle_m : gdaRate L μ Lxy tStar ≤ gdaRate L μ Lxy m := by
      linarith [le_of_tendsto htend hsec]
    have hstrict_m := hsc.2 htStar_pos.le ht.1 hne.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict_m
    linarith

/-- The optimal step length `gdaOptStep` minimizes `gdaRate` over `[0, 2μ / (μL + Lxy²)]`. -/
theorem gdaOptStep_isMinOn {L μ Lxy : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hLxy : 0 ≤ Lxy) :
    IsMinOn (gdaRate L μ Lxy) (Icc 0 (2 * μ / (μ * L + Lxy ^ 2))) (gdaOptStep L μ Lxy) := by
  intro t ht
  by_cases heq : t = gdaOptStep L μ Lxy
  · simp [heq]
  · change gdaRate L μ Lxy (gdaOptStep L μ Lxy) ≤ gdaRate L μ Lxy t
    rw [gdaRate_gdaOptStep hμ hμL hLxy]
    exact (gdaOptStep_unique_min hμ hμL hLxy ht heq).le

/-- Membership-parametrized form of Proposition 2.3 (`\label{Pro.1}`, equations `\eqref{Opt_t}`
and `\eqref{Opt_al}`): for any `F ∈ ℱ(Lx, Ly, Lxy, μx, μy)` on nontrivial Hilbert spaces with
`μ = min μx μy > 0` and `L = max Lx Ly`, `tStar = gdaOptStep L μ Lxy` lies in `(0, 2μ/(μL+Lxy²))`,
achieves `gdaRate L μ Lxy tStar = gdaOptRate L μ Lxy`, uniquely minimizes the rate on
`[0, 2μ/(μL+Lxy²)]`, and yields the one-step contraction factor `gdaOptRate L μ Lxy`. -/
theorem prop1_optimal_step_of_mem {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (hne : Nontrivial E ∨ Nontrivial F)
    {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (hμ : 0 < min μx μy) :
    let L := max Lx Ly
    let μ := min μx μy
    let tStar := gdaOptStep L μ Lxy
    tStar ∈ Ioo 0 (2 * μ / (μ * L + Lxy ^ 2)) ∧
      gdaRate L μ Lxy tStar = gdaOptRate L μ Lxy ∧
      IsMinOn (gdaRate L μ Lxy) (Icc 0 (2 * μ / (μ * L + Lxy ^ 2))) tStar ∧
      (∀ t ∈ Icc 0 (2 * μ / (μ * L + Lxy ^ 2)), t ≠ tStar →
        gdaOptRate L μ Lxy < gdaRate L μ Lxy t) ∧
      (∀ (xStar x₁ : E) (yStar y₁ : F),
        WithLp.toLp 2 (xStar, yStar) ∈ saddlePointSet func →
        let z₂ := WithLp.ofLp (gdaStep func tStar (WithLp.toLp 2 (x₁, y₁)))
        ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 ≤
          gdaOptRate L μ Lxy * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2)) := by
  have hμL : min μx μy ≤ max Lx Ly := min_le_max_of_nontrivial h hne
  have hmem := gdaOptStep_mem_Ioo hμ hμL h.lxy_nonneg
  have hval := gdaRate_gdaOptStep hμ hμL h.lxy_nonneg
  refine ⟨hmem, hval, gdaOptStep_isMinOn hμ hμL h.lxy_nonneg,
    fun t ht hne_t ↦ gdaOptStep_unique_min hμ hμL h.lxy_nonneg ht hne_t, ?_⟩
  intro xStar x₁ yStar y₁ hs
  have hstep := gda_one_step_rate h hμ hmem hs x₁ y₁
  rwa [hval] at hstep

end OptimalStep

end Papers.arxiv_2209_01272
