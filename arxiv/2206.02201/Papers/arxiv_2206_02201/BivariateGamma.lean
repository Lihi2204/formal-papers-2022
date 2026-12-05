module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2206_02201.LaguerrePolynomials
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Analytic.Binomial
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Bivariate Gamma Density, Measure, Marginals, and Conditional Density

Formalization of the repaired Kibble bivariate Gamma probability density `bivariateGammaPDF`,
its Bessel `I_{β - 1}` and Negative-Binomial–Gamma mixture series, `bivariateGammaMeasure` and
its Gamma marginals, the conditional density `bivariateGammaCondPDF`, and literal-density
normalization witnesses for the missing `Γ(β)` factor in `arXiv:2206.02201`, in Lean with
standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_02201

open Filter MeasureTheory Polynomial ProbabilityTheory Set

open scoped Nat Topology

/-! ### 1. Repaired bivariate Gamma probability density -/

/-- The correlated bivariate Gamma probability density `f_G(x, y | β, ρ)` on `(0, ∞) × (0, ∞)`,
including the normalizing factor `Real.Gamma β`. -/
def bivariateGammaPDF (β ρ x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    if ρ = 0 then gammaPDFReal β 1 x * gammaPDFReal β 1 y
    else gammaPDFReal β 1 x * gammaPDFReal β 1 y *
      (Real.Gamma β * Real.exp (-(ρ * (x + y) / (1 - ρ))) /
        ((1 - ρ) * (x * y * ρ) ^ ((β - 1) / 2)) *
        Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ)))
  else 0

/-- Definitional expansion of `bivariateGammaPDF`. -/
theorem bivariateGammaPDF_def (β ρ x y : ℝ) :
    bivariateGammaPDF β ρ x y =
      if 0 < x ∧ 0 < y then
        if ρ = 0 then gammaPDFReal β 1 x * gammaPDFReal β 1 y
        else gammaPDFReal β 1 x * gammaPDFReal β 1 y *
          (Real.Gamma β * Real.exp (-(ρ * (x + y) / (1 - ρ))) /
            ((1 - ρ) * (x * y * ρ) ^ ((β - 1) / 2)) *
            Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ)))
      else 0 :=
  rfl

/-- Outside `(0, ∞) × (0, ∞)`, `bivariateGammaPDF` vanishes. -/
theorem bivariateGammaPDF_of_not_pos (β ρ : ℝ) {x y : ℝ} (h : ¬ (0 < x ∧ 0 < y)) :
    bivariateGammaPDF β ρ x y = 0 := by
  rw [bivariateGammaPDF_def, ite_eq_right_iff.mpr fun hxy ↦ (h hxy).elim]

/-- At `ρ = 0` and `0 < x, 0 < y`, `bivariateGammaPDF β 0 x y` factors as
`gammaPDFReal β 1 x * gammaPDFReal β 1 y`. -/
@[simp, grind =]
theorem bivariateGammaPDF_zero (β : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bivariateGammaPDF β 0 x y = gammaPDFReal β 1 x * gammaPDFReal β 1 y := by
  rw [bivariateGammaPDF_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx, hy⟩).elim,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma gammaPDFReal_one_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    0 < gammaPDFReal β 1 x := by
  rw [gammaPDFReal_one_of_pos β hx]
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  positivity

/-- Positivity of `bivariateGammaPDF β ρ x y` for `0 < β`, `0 ≤ ρ < 1`, and `0 < x, 0 < y`. -/
theorem bivariateGammaPDF_pos {β ρ x y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hx : 0 < x) (hy : 0 < y) :
    0 < bivariateGammaPDF β ρ x y := by
  rw [bivariateGammaPDF_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx, hy⟩).elim]
  split_ifs with hρz
  · exact mul_pos (gammaPDFReal_one_pos hβ hx) (gammaPDFReal_one_pos hβ hy)
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hbess := Real.besselI_pos (by linarith : -1 < β - 1)
      (by positivity : 0 < 2 * Real.sqrt (x * y * ρ) / (1 - ρ))
    have hG := Real.Gamma_pos_of_pos hβ
    have hfx := gammaPDFReal_one_pos hβ hx
    have hfy := gammaPDFReal_one_pos hβ hy
    positivity

/-- Nonnegativity of `bivariateGammaPDF β ρ x y` for `0 < β` and `0 ≤ ρ < 1`. -/
theorem bivariateGammaPDF_nonneg {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x y : ℝ) :
    0 ≤ bivariateGammaPDF β ρ x y := by
  by_cases hxy : 0 < x ∧ 0 < y
  · exact (bivariateGammaPDF_pos hβ hρ0 hρ1 hxy.1 hxy.2).le
  · rw [bivariateGammaPDF_of_not_pos β ρ hxy]

/-- Symmetry of `bivariateGammaPDF β ρ x y` in `x` and `y`. -/
theorem bivariateGammaPDF_symm (β ρ x y : ℝ) :
    bivariateGammaPDF β ρ x y = bivariateGammaPDF β ρ y x := by
  by_cases hxy : 0 < x ∧ 0 < y
  · rw [bivariateGammaPDF_def, bivariateGammaPDF_def]
    simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
    split_ifs with hρz
    · exact mul_comm _ _
    · rw [mul_comm (gammaPDFReal β 1 x), add_comm x y, mul_comm x y]
  · have hyx : ¬ (0 < y ∧ 0 < x) := fun h ↦ hxy ⟨h.2, h.1⟩
    rw [bivariateGammaPDF_of_not_pos β ρ hxy, bivariateGammaPDF_of_not_pos β ρ hyx]

/-- Joint Borel measurability of `(x, y) ↦ bivariateGammaPDF β ρ x y`. -/
theorem measurable_bivariateGammaPDF (β ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ bivariateGammaPDF β ρ p.1 p.2) := by
  have hquad : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_Ioi.preimage measurable_snd)
  have hf1 : Measurable (fun p : ℝ × ℝ ↦ gammaPDFReal β 1 p.1) :=
    (ProbabilityTheory.measurable_gammaPDFReal β 1).comp measurable_fst
  have hf2 : Measurable (fun p : ℝ × ℝ ↦ gammaPDFReal β 1 p.2) :=
    (ProbabilityTheory.measurable_gammaPDFReal β 1).comp measurable_snd
  have hexp : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-(ρ * (p.1 + p.2) / (1 - ρ)))) :=
    Real.measurable_exp.comp
      (((measurable_const.mul (measurable_fst.add measurable_snd)).div_const (1 - ρ)).neg)
  have hpow : Measurable (fun p : ℝ × ℝ ↦ (p.1 * p.2 * ρ) ^ ((β - 1) / 2)) :=
    ((measurable_fst.mul measurable_snd).mul_const ρ).pow_const ((β - 1) / 2)
  have hbess : Measurable
      (fun p : ℝ × ℝ ↦ Real.besselI (β - 1) (2 * Real.sqrt (p.1 * p.2 * ρ) / (1 - ρ))) :=
    Real.measurable_besselI.comp (measurable_const.prodMk ((measurable_const.mul
      (Real.continuous_sqrt.measurable.comp
        ((measurable_fst.mul measurable_snd).mul_const ρ))).div_const (1 - ρ)))
  simp_rw [bivariateGammaPDF_def]
  refine Measurable.ite hquad ?_ measurable_const
  split_ifs with hρz
  · exact hf1.mul hf2
  · exact (hf1.mul hf2).mul
      (((measurable_const.mul hexp).div (measurable_const.mul hpow)).mul hbess)

/-- Continuity of `x ↦ bivariateGammaPDF β ρ x y` on `(0, ∞)` for `0 ≤ ρ < 1` and `0 < y`. -/
theorem continuousOn_bivariateGammaPDF_fst (β : ℝ) {ρ y : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hy : 0 < y) :
    ContinuousOn (fun x ↦ bivariateGammaPDF β ρ x y) (Ioi 0) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  by_cases hρz : ρ = 0
  · subst hρz
    exact ((TauCeti.Probability.continuousOn_gammaPDFReal β 1).mul continuousOn_const).congr
      fun x hx ↦ bivariateGammaPDF_zero β hx hy
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    refine ContinuousOn.congr (fun x hx ↦ ?_) fun x hx ↦ by
      rw [bivariateGammaPDF_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx, hy⟩).elim,
        ite_eq_right_iff.mpr fun h ↦ (hρz h).elim]
    have hxpos : 0 < x := hx
    have hxyρ : 0 < x * y * ρ := by positivity
    have harg_ne : 2 * Real.sqrt (x * y * ρ) / (1 - ρ) ≠ 0 := by positivity
    have hden_ne : (1 - ρ) * (x * y * ρ) ^ ((β - 1) / 2) ≠ 0 := by positivity
    have hexp : ContinuousAt (fun t ↦ Real.exp (-(ρ * (t + y) / (1 - ρ)))) x := by fun_prop
    have hpow : ContinuousAt (fun t ↦ (t * y * ρ) ^ ((β - 1) / 2)) x :=
      ((continuous_id.mul continuous_const).mul continuous_const).continuousAt.rpow_const
        (Or.inl hxyρ.ne')
    have harg_cont : ContinuousAt (fun t ↦ 2 * Real.sqrt (t * y * ρ) / (1 - ρ)) x := by fun_prop
    have hbess : ContinuousAt
        (fun t ↦ Real.besselI (β - 1) (2 * Real.sqrt (t * y * ρ) / (1 - ρ))) x :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ Real.besselI p.1 p.2)
        (f := fun t : ℝ ↦ (β - 1, 2 * Real.sqrt (t * y * ρ) / (1 - ρ)))
        (Real.continuousAt_besselI (Or.inl harg_ne)) (continuousAt_const.prodMk harg_cont)
    exact ((TauCeti.Probability.continuousOn_gammaPDFReal β 1 x hx).mul
      continuousWithinAt_const).mul (((continuousAt_const.mul hexp).div
        (continuousAt_const.mul hpow) hden_ne).mul hbess).continuousWithinAt

/-! ### 2. Bessel power series and Negative-Binomial–Gamma mixture -/

private lemma mul_rpow_sub_one {a b : ℝ} (ha : 0 < a) : a * a ^ (b - 1) = a ^ b := by
  have h1 : a * a ^ (b - 1) = a ^ (1 : ℝ) * a ^ (b - 1) := by rw [Real.rpow_one]
  rw [h1, ← Real.rpow_add ha, add_sub_cancel]

/-- Power-series expansion of `bivariateGammaPDF β ρ x y` obtained from `Real.hasSum_besselI`. -/
theorem hasSum_bivariateGammaPDF_besselI {β ρ x y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hx : 0 < x) (hy : 0 < y) :
    HasSum
      (fun j : ℕ ↦
        gammaPDFReal β 1 x * gammaPDFReal β 1 y *
          (Real.exp (-(ρ * (x + y) / (1 - ρ))) / (1 - ρ) ^ β) *
          ((x * y * ρ) ^ j / ((1 - ρ) ^ (2 * j) * (j.factorial : ℝ) *
            (ascPochhammer ℝ j).eval β)))
      (bivariateGammaPDF β ρ x y) := by
  by_cases hρz : ρ = 0
  · subst hρz
    rw [bivariateGammaPDF_zero β hx hy]
    convert hasSum_single (f := fun j : ℕ ↦
      gammaPDFReal β 1 x * gammaPDFReal β 1 y *
        (Real.exp (-(0 * (x + y) / (1 - 0))) / (1 - 0) ^ β) *
        ((x * y * 0) ^ j / ((1 - 0) ^ (2 * j) * (j.factorial : ℝ) *
          (ascPochhammer ℝ j).eval β))) 0 fun j hj ↦ ?_ using 1
    · simp
    · simp [zero_pow hj]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hxyρ : 0 < x * y * ρ := by positivity
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    set z : ℝ := 2 * Real.sqrt (x * y * ρ) / (1 - ρ)
    set C : ℝ := gammaPDFReal β 1 x * gammaPDFReal β 1 y *
      (Real.Gamma β * Real.exp (-(ρ * (x + y) / (1 - ρ))) /
        ((1 - ρ) * (x * y * ρ) ^ ((β - 1) / 2)))
    have hbpdf : bivariateGammaPDF β ρ x y = C * Real.besselI (β - 1) z := by
      rw [bivariateGammaPDF_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx, hy⟩).elim,
        ite_eq_right_iff.mpr fun h ↦ (hρz h).elim]
      simp only [C, z, mul_assoc]
    rw [hbpdf]
    refine ((Real.hasSum_besselI (β - 1) z).mul_left C).congr_fun fun j ↦ ?_
    have hz2 : z / 2 = Real.sqrt (x * y * ρ) / (1 - ρ) := by dsimp only [z]; ring
    have hz2_pos : 0 < z / 2 := by rw [hz2]; positivity
    have hpow : (z / 2) ^ (2 * (j : ℝ) + (β - 1)) =
        ((x * y * ρ) ^ ((β - 1) / 2) / (1 - ρ) ^ (β - 1)) *
          ((x * y * ρ) ^ j / (1 - ρ) ^ (2 * j)) := by
      rw [add_comm, Real.rpow_add hz2_pos, Real.rpow_mul hz2_pos.le, Real.rpow_two,
        Real.rpow_natCast, hz2, Real.div_rpow (Real.sqrt_nonneg _) h1ρ.le, div_pow,
        Real.sq_sqrt hxyρ.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hxyρ.le,
        show (1 / 2 : ℝ) * (β - 1) = (β - 1) / 2 by ring, div_pow, ← pow_mul]
    have hgamma : Real.Gamma ((j : ℝ) + (β - 1) + 1) =
        (ascPochhammer ℝ j).eval β * Real.Gamma β := by
      rw [show (j : ℝ) + (β - 1) + 1 = β + j by ring, ascPochhammer_eval_eq_Gamma_div_real hβ j,
        div_mul_cancel₀ _ hGβ.ne']
    have hPj : 0 < (ascPochhammer ℝ j).eval β := ascPochhammer_eval_pos_of_pos hβ j
    dsimp only [C]; rw [hpow, hgamma]; field_simp; exact mul_rpow_sub_one h1ρ

private def negBinWeight (β ρ : ℝ) (j : ℕ) : ℝ :=
  (1 - ρ) ^ β * (ascPochhammer ℝ j).eval β * ρ ^ j / (j.factorial : ℝ)

private lemma negBinWeight_nonneg {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (j : ℕ) :
    0 ≤ negBinWeight β ρ j := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hP : 0 < (ascPochhammer ℝ j).eval β := ascPochhammer_eval_pos_of_pos hβ j
  dsimp only [negBinWeight]; positivity

private lemma hasSum_ascPochhammer_div_factorial_mul_pow (β : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) * x ^ n)
      ((1 - x) ^ (-β)) := by
  have hx1 : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  have hnn : ‖x‖₊ < 1 := NNReal.coe_lt_coe.mp (by simpa [Real.norm_eq_abs] using hx)
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero β).hasSum (y := x)
    (by simpa [eNorm_eq_nnNorm] using hnn)
  rw [zero_add, one_div, ← Real.rpow_neg hx1.le] at hs
  refine hs.congr_fun fun n ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hchoose : (n.factorial : ℝ) * Ring.choose (β + (n : ℝ) - 1) n =
      (ascPochhammer ℝ n).eval β := by
    have hsmeval : (descPochhammer ℤ n).smeval (β + (n : ℝ) - 1) =
        (descPochhammer ℝ n).eval (β + (n : ℝ) - 1) := by
      rw [eval_eq_smeval, ← descPochhammer_map (Int.castRingHom ℝ)]
      induction (descPochhammer ℤ n) using Polynomial.induction_on' with
      | add p q hp hq => simp [smeval_add, hp, hq]
      | monomial k c => simp [Polynomial.map_monomial, smeval_monomial, zsmul_eq_mul]
    rw [show β = (β + (n : ℝ) - 1) - (n : ℝ) + 1 by ring, ← descPochhammer_eval_eq_ascPochhammer,
      ← hsmeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
    congr 2; ring
  rw [← hchoose]; field_simp

/-- The Negative-Binomial mixture weights sum to `1` for `β : ℝ` and `0 ≤ ρ < 1`. -/
theorem hasSum_negBinWeight (β : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun j : ℕ ↦ (1 - ρ) ^ β * (ascPochhammer ℝ j).eval β * ρ ^ j / (j.factorial : ℝ))
      1 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hρabs : |ρ| < 1 := by rw [abs_of_nonneg hρ0]; exact hρ1
  have hprod : (1 - ρ) ^ β * (1 - ρ) ^ (-β) = 1 := by
    rw [← Real.rpow_add h1ρ, add_neg_cancel, Real.rpow_zero]
  have hs := (hasSum_ascPochhammer_div_factorial_mul_pow β hρabs).mul_left ((1 - ρ) ^ β)
  rw [hprod] at hs
  exact hs.congr_fun fun j ↦ by ring

private lemma gammaPDFReal_add_nat_div_one_sub {β ρ x : ℝ} (hβ : 0 < β) (hρ1 : ρ < 1)
    (hx : 0 < x) (j : ℕ) :
    gammaPDFReal (β + j) (1 / (1 - ρ)) x =
      gammaPDFReal β 1 x *
        (Real.exp (-(ρ * x / (1 - ρ))) * x ^ j /
          ((1 - ρ) ^ (β + j) * (ascPochhammer ℝ j).eval β)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hexp : Real.exp (-(1 / (1 - ρ) * x)) = Real.exp (-x) * Real.exp (-(ρ * x / (1 - ρ))) := by
    rw [← Real.exp_add]; congr 1; field_simp [h1ρ.ne']; ring
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGβj : 0 < Real.Gamma (β + j) := Real.Gamma_pos_of_pos (by positivity)
  have hPj : 0 < (ascPochhammer ℝ j).eval β := ascPochhammer_eval_pos_of_pos hβ j
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, gammaPDFReal_one_of_pos β hx, hexp,
    ascPochhammer_eval_eq_Gamma_div_real hβ j,
    Real.rpow_add (by positivity : 0 < 1 / (1 - ρ)), Real.rpow_natCast, one_div,
    Real.inv_rpow h1ρ.le, inv_pow, Real.rpow_add h1ρ, Real.rpow_natCast,
    show β + (j : ℝ) - 1 = (β - 1) + (j : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast]
  field_simp

private lemma negBinWeight_mul_gammaPDFReal_eq {β ρ y : ℝ} (hβ : 0 < β) (hρ1 : ρ < 1)
    (hy : 0 < y) (j : ℕ) :
    negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) y =
      gammaPDFReal β 1 y *
        (Real.exp (-(ρ * y / (1 - ρ))) * (ρ * y / (1 - ρ)) ^ j / (j.factorial : ℝ)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hPj : 0 < (ascPochhammer ℝ j).eval β := ascPochhammer_eval_pos_of_pos hβ j
  dsimp only [negBinWeight]
  rw [gammaPDFReal_add_nat_div_one_sub hβ hρ1 hy j, Real.rpow_add h1ρ, Real.rpow_natCast,
    div_pow, mul_pow]
  field_simp

/-- Negative-Binomial–Gamma mixture expansion of `bivariateGammaPDF β ρ x y` on
`(0, ∞) × (0, ∞)`. -/
theorem hasSum_bivariateGammaPDF_gammaPDF {β ρ x y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hx : 0 < x) (hy : 0 < y) :
    HasSum
      (fun j : ℕ ↦
        ((1 - ρ) ^ β * (ascPochhammer ℝ j).eval β * ρ ^ j / (j.factorial : ℝ)) *
          gammaPDFReal (β + j) (1 / (1 - ρ)) x * gammaPDFReal (β + j) (1 / (1 - ρ)) y)
      (bivariateGammaPDF β ρ x y) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine (hasSum_bivariateGammaPDF_besselI hβ hρ0 hρ1 hx hy).congr_fun fun j ↦ ?_
  change negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) x *
      gammaPDFReal (β + j) (1 / (1 - ρ)) y = _
  have hexp : Real.exp (-(ρ * x / (1 - ρ))) * Real.exp (-(ρ * y / (1 - ρ))) =
      Real.exp (-(ρ * (x + y) / (1 - ρ))) := by rw [← Real.exp_add]; congr 1; ring
  have h1ρ2j : (1 - ρ) ^ (2 * j) = (1 - ρ) ^ j * (1 - ρ) ^ j := by rw [two_mul, pow_add]
  have hPj : 0 < (ascPochhammer ℝ j).eval β := ascPochhammer_eval_pos_of_pos hβ j
  rw [mul_right_comm, negBinWeight_mul_gammaPDFReal_eq hβ hρ1 hy j,
    gammaPDFReal_add_nat_div_one_sub hβ hρ1 hx j, Real.rpow_add h1ρ, Real.rpow_natCast,
    div_pow, mul_pow, h1ρ2j]
  field_simp
  rw [mul_pow, ← hexp]; ring

/-! ### 3. Bivariate Gamma probability measure and marginals -/

/-- The correlated bivariate Gamma probability measure on `ℝ × ℝ`. -/
def bivariateGammaMeasure (β ρ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2))

/-- Definitional expansion of `bivariateGammaMeasure`. -/
theorem bivariateGammaMeasure_def (β ρ : ℝ) :
    bivariateGammaMeasure β ρ =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2)) :=
  rfl

/-- Bochner integration against `bivariateGammaMeasure β ρ`. -/
theorem integral_bivariateGammaMeasure_eq {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂(bivariateGammaMeasure β ρ) = ∫ p : ℝ × ℝ, bivariateGammaPDF β ρ p.1 p.2 * f p := by
  rw [bivariateGammaMeasure_def]
  simpa only [smul_eq_mul] using
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_bivariateGammaPDF β ρ).aemeasurable
      (Filter.Eventually.of_forall fun p ↦ bivariateGammaPDF_nonneg hβ hρ0 hρ1 p.1 p.2) f

private lemma lintegral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (gammaPDFReal a r x) = 1 := by
  have : IsProbabilityMeasure (gammaMeasure a r) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  have h1 : (gammaMeasure a r) Set.univ = 1 := measure_univ
  rwa [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1

private lemma lintegral_Ioi_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a r x) = 1 := by
  have hsupp : (fun x : ℝ ↦ ENNReal.ofReal (gammaPDFReal a r x)).support ⊆ Ici (0 : ℝ) := by
    intro x hx
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, mem_Ici] at hx ⊢
    by_contra hxn
    rw [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ (hxn h).elim] at hx
    exact lt_irrefl 0 hx
  rw [setLIntegral_congr Ioi_ae_eq_Ici, setLIntegral_eq_of_support_subset hsupp]
  exact lintegral_gammaPDFReal_eq_one ha hr

private lemma lintegral_Ioi_bivariateGammaPDF_fst {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hy : 0 < y) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (bivariateGammaPDF β ρ x y) =
      ENNReal.ofReal (gammaPDFReal β 1 y) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hwy_nn : ∀ j : ℕ, 0 ≤ negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) y := fun j ↦
    mul_nonneg (negBinWeight_nonneg hβ hρ0 hρ1 j)
      (gammaPDFReal_nonneg (by positivity) (by positivity) y)
  have hpt : EqOn (fun x ↦ ENNReal.ofReal (bivariateGammaPDF β ρ x y))
      (fun x ↦ ∑' j : ℕ,
        ENNReal.ofReal (negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) y) *
          ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) x))
      (Ioi (0 : ℝ)) := fun x hx ↦ by
    dsimp only
    have hs : HasSum (fun j : ℕ ↦ negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) x *
        gammaPDFReal (β + j) (1 / (1 - ρ)) y) (bivariateGammaPDF β ρ x y) :=
      hasSum_bivariateGammaPDF_gammaPDF hβ hρ0 hρ1 hx hy
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (mul_nonneg
      (negBinWeight_nonneg hβ hρ0 hρ1 j) (gammaPDFReal_nonneg (by positivity) (by positivity) x))
      (gammaPDFReal_nonneg (by positivity) (by positivity) y)) hs.summable]
    exact tsum_congr fun j ↦ by rw [mul_right_comm, ENNReal.ofReal_mul (hwy_nn j)]
  have htsum := lintegral_tsum (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun j x ↦ ENNReal.ofReal (negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) y) *
      ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) x))
    fun j ↦ (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (ProbabilityTheory.measurable_gammaPDFReal (β + j) (1 / (1 - ρ))))).aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, htsum]
  have hterm : ∀ j : ℕ, (∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) y) *
        ENNReal.ofReal (gammaPDFReal (β + j) (1 / (1 - ρ)) x)) =
      ENNReal.ofReal (negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) y) := fun j ↦ by
    have hcm := lintegral_const_mul (μ := volume.restrict (Ioi (0 : ℝ)))
      (ENNReal.ofReal (negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) y))
      (ENNReal.measurable_ofReal.comp
        (ProbabilityTheory.measurable_gammaPDFReal (β + j) (1 / (1 - ρ))))
    dsimp only [Function.comp_def] at hcm
    exact hcm.trans
      (by rw [lintegral_Ioi_gammaPDFReal_eq_one (by positivity) (by positivity), mul_one])
  simp_rw [hterm]
  have hs_exp : HasSum (fun j : ℕ ↦ negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) y)
      (gammaPDFReal β 1 y) := by
    have h1 : gammaPDFReal β 1 y =
        (gammaPDFReal β 1 y * Real.exp (-(ρ * y / (1 - ρ)))) * Real.exp (ρ * y / (1 - ρ)) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1]
    have hexp_hs : HasSum (fun j : ℕ ↦ (ρ * y / (1 - ρ)) ^ j / (j.factorial : ℝ))
        (Real.exp (ρ * y / (1 - ρ))) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (ρ * y / (1 - ρ))
    exact (hexp_hs.mul_left (gammaPDFReal β 1 y * Real.exp (-(ρ * y / (1 - ρ))))).congr_fun
      fun j ↦ by rw [negBinWeight_mul_gammaPDFReal_eq hβ hρ1 hy j]; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg hwy_nn hs_exp.summable, hs_exp.tsum_eq]

private lemma lintegral_bivariateGammaPDF_slice_ae {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (∫⁻ y : ℝ, ENNReal.ofReal (bivariateGammaPDF β ρ x y)) =
        ENNReal.ofReal (gammaPDFReal β 1 x) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hg : gammaPDFReal β 1 x = 0 := by simp [gammaPDFReal, not_le.mpr hxneg]
    simp [bivariateGammaPDF_of_not_pos β ρ (fun h ↦ not_lt_of_gt hxneg h.1), hg]
  · exact (hx0 rfl).elim
  · have hsupp : (fun y : ℝ ↦ ENNReal.ofReal (bivariateGammaPDF β ρ y x)).support ⊆ Ioi (0 : ℝ)
    := by
      intro y hy
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hy
      by_contra hyn
      rw [bivariateGammaPDF_of_not_pos β ρ (fun h ↦ hyn h.1)] at hy
      exact lt_irrefl 0 hy
    simp_rw [bivariateGammaPDF_symm β ρ x]
    rw [← setLIntegral_eq_of_support_subset hsupp,
      lintegral_Ioi_bivariateGammaPDF_fst hβ hρ0 hρ1 hxpos]

/-- Total `ENNReal` mass of `bivariateGammaPDF β ρ` over `ℝ × ℝ` is `1`. -/
theorem lintegral_bivariateGammaPDF {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2) = 1 := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_bivariateGammaPDF β ρ)
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable,
    lintegral_congr_ae (lintegral_bivariateGammaPDF_slice_ae hβ hρ0 hρ1)]
  exact lintegral_gammaPDFReal_eq_one hβ zero_lt_one

/-- For `0 < β` and `0 ≤ ρ < 1`, `bivariateGammaMeasure β ρ` is a probability measure. -/
theorem isProbabilityMeasure_bivariateGammaMeasure {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    IsProbabilityMeasure (bivariateGammaMeasure β ρ) := by
  refine ⟨?_⟩
  rw [bivariateGammaMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_bivariateGammaPDF hβ hρ0 hρ1

/-- Integrability of `bivariateGammaPDF β ρ` over `ℝ × ℝ` for `0 < β` and `0 ≤ ρ < 1`. -/
theorem integrable_bivariateGammaPDF {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Integrable (fun p : ℝ × ℝ ↦ bivariateGammaPDF β ρ p.1 p.2) := by
  refine ⟨(measurable_bivariateGammaPDF β ρ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := fun p : ℝ × ℝ ↦ bivariateGammaPDF β ρ p.1 p.2)
      (Filter.Eventually.of_forall fun p ↦ bivariateGammaPDF_nonneg hβ hρ0 hρ1 p.1 p.2),
    lintegral_bivariateGammaPDF hβ hρ0 hρ1]
  exact ENNReal.one_lt_top

/-- Total Bochner integral of `bivariateGammaPDF β ρ` over `ℝ × ℝ` equals `1`. -/
theorem integral_bivariateGammaPDF {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∫ p : ℝ × ℝ, bivariateGammaPDF β ρ p.1 p.2) = 1 := by
  have : IsProbabilityMeasure (bivariateGammaMeasure β ρ) :=
    isProbabilityMeasure_bivariateGammaMeasure hβ hρ0 hρ1
  have h1 := integral_bivariateGammaMeasure_eq hβ hρ0 hρ1 (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
  exact h1.symm

/-- Integrability of `x ↦ bivariateGammaPDF β ρ x y` on `(0, ∞)`. -/
theorem integrableOn_Ioi_bivariateGammaPDF_fst {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hy : 0 < y) :
    IntegrableOn (fun x ↦ bivariateGammaPDF β ρ x y) (Ioi 0) := by
  have hmeas : Measurable (fun x ↦ bivariateGammaPDF β ρ x y) :=
    (measurable_bivariateGammaPDF β ρ).comp (measurable_id.prodMk measurable_const)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := fun x ↦ bivariateGammaPDF β ρ x y)
      (Filter.Eventually.of_forall fun x ↦ bivariateGammaPDF_nonneg hβ hρ0 hρ1 x y),
    lintegral_Ioi_bivariateGammaPDF_fst hβ hρ0 hρ1 hy]
  exact ENNReal.ofReal_lt_top

/-- Integrating out the first coordinate of `bivariateGammaPDF β ρ` over `(0, ∞)` recovers
`gammaPDFReal β 1 y`. -/
theorem setIntegral_Ioi_bivariateGammaPDF_fst {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hy : 0 < y) :
    (∫ x in Ioi (0 : ℝ), bivariateGammaPDF β ρ x y) = gammaPDFReal β 1 y := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ bivariateGammaPDF_nonneg hβ hρ0 hρ1 x y)
      ((measurable_bivariateGammaPDF β ρ).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
    lintegral_Ioi_bivariateGammaPDF_fst hβ hρ0 hρ1 hy,
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg hβ zero_lt_one y)]

/-- The first marginal of `bivariateGammaMeasure β ρ` is `gammaMeasure β 1`. -/
theorem map_fst_bivariateGammaMeasure {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (bivariateGammaMeasure β ρ).map Prod.fst = gammaMeasure β 1 := by
  ext s hs
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_bivariateGammaPDF β ρ)
  rw [Measure.map_apply measurable_fst hs, bivariateGammaMeasure_def,
    withDensity_apply _ (measurable_fst hs),
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext ⟨x, y⟩; simp,
    Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ hmeas.aemeasurable,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs]
  exact lintegral_congr_ae (ae_restrict_of_ae (lintegral_bivariateGammaPDF_slice_ae hβ hρ0 hρ1))

/-- The second marginal of `bivariateGammaMeasure β ρ` is `gammaMeasure β 1`. -/
theorem map_snd_bivariateGammaMeasure {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (bivariateGammaMeasure β ρ).map Prod.snd = gammaMeasure β 1 := by
  have hswap : (bivariateGammaMeasure β ρ).map Prod.swap = bivariateGammaMeasure β ρ := by
    ext A hA
    rw [Measure.map_apply measurable_swap hA, bivariateGammaMeasure_def,
      withDensity_apply _ (measurable_swap hA), withDensity_apply _ hA]
    have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
      Measure.measurePreserving_swap
    have hcomp := hmp.setLIntegral_comp_preimage hA
      (ENNReal.measurable_ofReal.comp (measurable_bivariateGammaPDF β ρ))
    dsimp only [Function.comp_def] at hcomp
    refine (setLIntegral_congr_fun (measurable_swap hA) fun p _ ↦ ?_).trans hcomp
    simp [bivariateGammaPDF_symm]
  rw [← hswap, Measure.map_map measurable_snd measurable_swap]
  exact map_fst_bivariateGammaMeasure hβ hρ0 hρ1

/-! ### 4. Conditional density `bivariateGammaCondPDF` -/

/-- The conditional density `f_{X | Y = y}(x | β, ρ) = f_G(x, y | β, ρ) / f_g(y | β)`. -/
def bivariateGammaCondPDF (β ρ y x : ℝ) : ℝ :=
  bivariateGammaPDF β ρ x y / gammaPDFReal β 1 y

/-- Definitional expansion of `bivariateGammaCondPDF`. -/
theorem bivariateGammaCondPDF_def (β ρ y x : ℝ) :
    bivariateGammaCondPDF β ρ y x = bivariateGammaPDF β ρ x y / gammaPDFReal β 1 y :=
  rfl

/-- Nonnegativity of `bivariateGammaCondPDF β ρ y x` for `0 < β` and `0 ≤ ρ < 1`. -/
theorem bivariateGammaCondPDF_nonneg {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (y x : ℝ) :
    0 ≤ bivariateGammaCondPDF β ρ y x :=
  div_nonneg (bivariateGammaPDF_nonneg hβ hρ0 hρ1 x y) (gammaPDFReal_nonneg hβ zero_lt_one y)

/-- Poisson–Gamma mixture expansion of `bivariateGammaCondPDF β ρ y x`. -/
theorem hasSum_bivariateGammaCondPDF {β ρ y x : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hy : 0 < y) (hx : 0 < x) :
    HasSum
      (fun j : ℕ ↦
        (Real.exp (-(ρ * y / (1 - ρ))) * (ρ * y / (1 - ρ)) ^ j / (j.factorial : ℝ)) *
          gammaPDFReal (β + j) (1 / (1 - ρ)) x)
      (bivariateGammaCondPDF β ρ y x) := by
  have hfy_ne : gammaPDFReal β 1 y ≠ 0 := (gammaPDFReal_one_pos hβ hy).ne'
  rw [bivariateGammaCondPDF_def]
  refine ((hasSum_bivariateGammaPDF_gammaPDF hβ hρ0 hρ1 hx hy).div_const
    (gammaPDFReal β 1 y)).congr_fun fun j ↦ ?_
  symm
  change negBinWeight β ρ j * gammaPDFReal (β + j) (1 / (1 - ρ)) x *
      gammaPDFReal (β + j) (1 / (1 - ρ)) y / gammaPDFReal β 1 y = _
  rw [mul_right_comm, negBinWeight_mul_gammaPDFReal_eq hβ hρ1 hy j]
  field_simp

/-- Integrability of `x ↦ bivariateGammaCondPDF β ρ y x` on `(0, ∞)`. -/
theorem integrableOn_Ioi_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hy : 0 < y) :
    IntegrableOn (fun x ↦ bivariateGammaCondPDF β ρ y x) (Ioi 0) :=
  (integrableOn_Ioi_bivariateGammaPDF_fst hβ hρ0 hρ1 hy).div_const _

/-- Total conditional probability mass `∫ x in Ioi 0, bivariateGammaCondPDF β ρ y x = 1`. -/
theorem setIntegral_Ioi_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hy : 0 < y) :
    (∫ x in Ioi (0 : ℝ), bivariateGammaCondPDF β ρ y x) = 1 := by
  simp_rw [bivariateGammaCondPDF_def]
  rw [integral_div, setIntegral_Ioi_bivariateGammaPDF_fst hβ hρ0 hρ1 hy,
    div_self (gammaPDFReal_one_pos hβ hy).ne']

/-! ### 5. Literal-density normalization and counterexample witnesses -/

/-- The literal unnormalized bivariate Gamma formula printed in `arXiv:2206.02201`, which omits
the normalizing factor `Real.Gamma β`. -/
def bivariateGammaPDFLiteral (β ρ x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    gammaPDFReal β 1 x * gammaPDFReal β 1 y *
      (Real.exp (-(ρ * (x + y) / (1 - ρ))) / ((1 - ρ) * (x * y * ρ) ^ ((β - 1) / 2)) *
        Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ)))
  else 0

/-- Definitional expansion of `bivariateGammaPDFLiteral`. -/
theorem bivariateGammaPDFLiteral_def (β ρ x y : ℝ) :
    bivariateGammaPDFLiteral β ρ x y =
      if 0 < x ∧ 0 < y then
        gammaPDFReal β 1 x * gammaPDFReal β 1 y *
          (Real.exp (-(ρ * (x + y) / (1 - ρ))) / ((1 - ρ) * (x * y * ρ) ^ ((β - 1) / 2)) *
            Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ)))
      else 0 :=
  rfl

/-- For `0 < β` and `0 < ρ`, `bivariateGammaPDFLiteral β ρ x y` equals
`(Real.Gamma β)⁻¹ * bivariateGammaPDF β ρ x y`. -/
theorem bivariateGammaPDFLiteral_eq_inv_Gamma_mul {β ρ x y : ℝ} (hβ : 0 < β) (hρ0 : 0 < ρ) :
    bivariateGammaPDFLiteral β ρ x y = (Real.Gamma β)⁻¹ * bivariateGammaPDF β ρ x y := by
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [bivariateGammaPDFLiteral_def, bivariateGammaPDF_def]
  split_ifs with hxy hρz
  · exact (hρ0.ne' hρz).elim
  · field_simp
  · ring

/-- Over `ℝ × ℝ`, the literal formula integrates to `(Real.Gamma β)⁻¹` rather than `1`. -/
theorem integral_bivariateGammaPDFLiteral {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∫ p : ℝ × ℝ, bivariateGammaPDFLiteral β ρ p.1 p.2) = (Real.Gamma β)⁻¹ := by
  simp_rw [bivariateGammaPDFLiteral_eq_inv_Gamma_mul hβ hρ0]
  rw [integral_const_mul, integral_bivariateGammaPDF hβ hρ0.le hρ1, mul_one]

/-- Counterexample witness at `β = 3, ρ = 1 / 2`: the literal formula integrates to
`1 / 2 ≠ 1`. -/
theorem integral_bivariateGammaPDFLiteral_three_half_ne_one :
    (∫ p : ℝ × ℝ, bivariateGammaPDFLiteral 3 (1 / 2) p.1 p.2) = 1 / 2 ∧
      (∫ p : ℝ × ℝ, bivariateGammaPDFLiteral 3 (1 / 2) p.1 p.2) ≠ 1 := by
  have hint := integral_bivariateGammaPDFLiteral (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]; norm_num
  rw [hG3] at hint; norm_num at hint
  exact ⟨hint, by norm_num [hint]⟩

private lemma tendsto_besselI_factor_nhdsGT_zero (β : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto
      (fun ρ : ℝ ↦
        (2 * Real.sqrt (x * y * ρ) / (1 - ρ) / 2) ^ (-(β - 1)) *
          Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ)))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.Gamma β)⁻¹) := by
  set z : ℝ → ℝ := fun ρ ↦ 2 * Real.sqrt (x * y * ρ) / (1 - ρ)
  have hz_cont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz_tendsto : Tendsto z (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z
      (by simpa [z] using hz_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    exact div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity))) h1ρ
  simpa only [Function.comp_def, sub_add_cancel] using
    (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero (β - 1)).comp hz_tendsto

/-- As `ρ → 0⁺`, `bivariateGammaPDF β ρ x y` tends to `gammaPDFReal β 1 x * gammaPDFReal β 1 y`. -/
theorem tendsto_bivariateGammaPDF_nhdsGT_zero {β x y : ℝ} (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun ρ : ℝ ↦ bivariateGammaPDF β ρ x y) (nhdsWithin 0 (Ioi 0))
      (nhds (gammaPDFReal β 1 x * gammaPDFReal β 1 y)) := by
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hpref_cont : ContinuousAt
      (fun ρ : ℝ ↦ Real.Gamma β * Real.exp (-(ρ * (x + y) / (1 - ρ))) / (1 - ρ) ^ β) 0 := by
    fun_prop (disch := norm_num)
  have hpref_lim : Tendsto
      (fun ρ : ℝ ↦ Real.Gamma β * Real.exp (-(ρ * (x + y) / (1 - ρ))) / (1 - ρ) ^ β)
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.Gamma β)) := by
    simpa using hpref_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hprod_lim := (hpref_lim.mul (tendsto_besselI_factor_nhdsGT_zero β hx hy)).const_mul
    (gammaPDFReal β 1 x * gammaPDFReal β 1 y)
  rw [mul_inv_cancel₀ hG, mul_one] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hxyρ : 0 < x * y * ρ := by positivity
  rw [bivariateGammaPDF_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx, hy⟩).elim,
    ite_eq_right_iff.mpr fun h ↦ (hρ0.ne' h).elim]
  have hz2 : 2 * Real.sqrt (x * y * ρ) / (1 - ρ) / 2 = Real.sqrt (x * y * ρ) / (1 - ρ) := by ring
  have hz2_pos : 0 < Real.sqrt (x * y * ρ) / (1 - ρ) := by positivity
  rw [hz2, Real.rpow_neg hz2_pos.le, Real.div_rpow (Real.sqrt_nonneg _) h1ρ.le, inv_div,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hxyρ.le,
    show (1 / 2 : ℝ) * (β - 1) = (β - 1) / 2 by ring, div_eq_mul_inv,
    show x * y * ρ = ρ * x * y by ring]
  field_simp
  rw [mul_rpow_sub_one h1ρ]

/-- As `ρ → 0⁺`, `bivariateGammaPDFLiteral β ρ x y` tends to
`(Real.Gamma β)⁻¹ * (gammaPDFReal β 1 x * gammaPDFReal β 1 y)`. -/
theorem tendsto_bivariateGammaPDFLiteral_nhdsGT_zero {β x y : ℝ} (hβ : 0 < β) (hx : 0 < x)
    (hy : 0 < y) :
    Tendsto (fun ρ : ℝ ↦ bivariateGammaPDFLiteral β ρ x y) (nhdsWithin 0 (Ioi 0))
      (nhds ((Real.Gamma β)⁻¹ * (gammaPDFReal β 1 x * gammaPDFReal β 1 y))) := by
  refine ((tendsto_bivariateGammaPDF_nhdsGT_zero hβ hx hy).const_mul (Real.Gamma β)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (bivariateGammaPDFLiteral_eq_inv_Gamma_mul hβ hρ).symm

end Papers.arxiv_2206_02201
