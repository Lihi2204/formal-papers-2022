module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2206_00572.Defs
public import Papers.arxiv_2206_00572.DvdmCore
public import Papers.arxiv_2206_00572.Transport
import PaperLib.Analysis.KineticTransport.GaussianMoments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Spatially Inhomogeneous Joint Witness for the DVDM-BGK Transport Theorems

This module provides `inhomogeneousDvdmRelaxation`: a genuine spatially inhomogeneous `D = 2`,
`Dx = 1`, `N = 3` non-equilibrium `IsDvdmBgkSolution` with nonzero spatial derivatives `∂_{x₀} f`
and nonzero spatial entropy flux divergence `∂_{x₀} J₀ ≠ 0`, directly exercising
`dvdmBgk_positivity`, `dvdmBgk_macro_conservation`, and `dvdmBgk_hTheorem`.
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal Topology

private lemma integrable_smul_elemMoment_inh {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {g : Fin N → ℝ → ℝ}
    (hg0 : ∀ m, Integrable (g m)) (hg1 : ∀ m, Integrable (fun ξ ↦ ξ * g m ξ))
    (hg2 : ∀ m, Integrable (fun ξ ↦ ξ ^ 2 * g m ξ)) (m : Fin N) :
    Integrable (fun ξ : ℝ ↦ g m ξ • dvdmElemMoment l m ξ) := by
  have h2 : Integrable (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * g m ξ) :=
    ((hg2 m).div_const 2).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
  refine ((dvdmSplitCLE D).symm.toContinuousLinearMap.integrable_comp
    ((hg0 m).prodMk (((hg1 m).smul_const (l m)).prodMk h2))).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  apply dvdm_ext <;> simp [dvdmElemMoment_def, smul_smul, mul_comm]

private noncomputable def inhDir : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 1, -(EuclideanSpace.single 0 1), EuclideanSpace.single 1 1]

private lemma isDvdmDirectionSet_inhDir : IsDvdmDirectionSet inhDir := by
  refine ⟨fun m ↦ ?_, fun η hη ↦ ?_⟩
  · fin_cases m <;> simp [inhDir]
  · ext i
    fin_cases i
    · simpa [inhDir, EuclideanSpace.inner_single_left] using hη 0
    · simpa [inhDir, EuclideanSpace.inner_single_left] using hη 2

private lemma integrable_abs_pow_mul_exp_neg_half (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ k * Real.exp (-(ξ ^ 2 / 2))) := by
  have heq : (fun ξ : ℝ ↦ |ξ| ^ k * Real.exp (-(ξ ^ 2 / 2))) =
      fun ξ ↦ √(2 * Real.pi) * (|ξ| ^ k * gaussianPDFReal 0 1 ξ) := by
    ext ξ; rw [gaussianPDFReal_def]
    have hsq : √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    push_cast; field_simp [hsq]; simp
  have hint : Integrable (fun ξ : ℝ ↦ |ξ| ^ k * gaussianPDFReal 0 1 ξ) := by
    refine (KineticTransport.integrable_pow_mul_gaussianPDFReal 0 one_ne_zero k).norm.congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (gaussianPDFReal_pos 0 1 ξ one_ne_zero)]
  rw [heq]; exact hint.const_mul _

private noncomputable def inhE0 (ξ : ℝ) : ℝ := Real.exp (-(ξ ^ 2 / 2))

private noncomputable def inhG (ξ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-((ξ - 1) ^ 2 + ξ ^ 2 / 2))

private lemma inhG_le_E0 (ξ : ℝ) : inhG ξ ≤ inhE0 ξ := by
  have he : Real.exp (-((ξ - 1) ^ 2 + ξ ^ 2 / 2)) ≤ Real.exp (-(ξ ^ 2 / 2)) :=
    Real.exp_le_exp.mpr (by linarith [sq_nonneg (ξ - 1)])
  dsimp only [inhG, inhE0]; linarith [Real.exp_pos (-(ξ ^ 2 / 2))]

private lemma inhG_neg_le_E0 (ξ : ℝ) : inhG (-ξ) ≤ inhE0 ξ := by
  simpa [inhE0] using inhG_le_E0 (-ξ)

private noncomputable def inhF (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => inhE0 ξ + Real.exp (-t) * Real.sin (x 0 - t * ξ) * inhG ξ
  | ⟨1, _⟩ => inhE0 ξ - Real.exp (-t) * Real.sin (x 0 + t * ξ) * inhG (-ξ)
  | ⟨2, _⟩ => inhE0 ξ

private noncomputable def inhDt (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ =>
      (-Real.exp (-t) * Real.sin (x 0 - t * ξ) -
        Real.exp (-t) * (ξ * Real.cos (x 0 - t * ξ))) * inhG ξ
  | ⟨1, _⟩ =>
      (Real.exp (-t) * Real.sin (x 0 + t * ξ) -
        Real.exp (-t) * (ξ * Real.cos (x 0 + t * ξ))) * inhG (-ξ)
  | ⟨2, _⟩ => 0

private noncomputable def inhDxCoeff
    (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => Real.exp (-t) * Real.cos (x 0 - t * ξ) * inhG ξ
  | ⟨1, _⟩ => -(Real.exp (-t) * Real.cos (x 0 + t * ξ) * inhG (-ξ))
  | ⟨2, _⟩ => 0

private lemma inhF_symm (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    inhF 0 t x ξ + inhF 1 t x (-ξ) = 2 * inhE0 ξ := by
  simp only [inhF, inhE0, inhG]
  have h1 : (-ξ - 1) ^ 2 = (ξ + 1) ^ 2 := by ring
  have h2 : (- -ξ - 1) ^ 2 = (ξ - 1) ^ 2 := by ring
  have h3 : (-ξ) ^ 2 / 2 = ξ ^ 2 / 2 := by ring
  have h4 : (- -ξ) ^ 2 / 2 = ξ ^ 2 / 2 := by ring
  have h5 : x 0 + t * (-ξ) = x 0 - t * ξ := by ring
  rw [h2, h3, h4, h5]; ring

private lemma inhF_deriv_t (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    HasDerivAt (fun s ↦ inhF m s x ξ) (inhDt m t x ξ) t := by
  fin_cases m
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have ha : HasDerivAt (fun s : ℝ ↦ x 0 - s * ξ) (-ξ) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ x 0 - s * ξ) (0 - 1 * ξ) t :=
        (hasDerivAt_const t (x 0)).sub ((hasDerivAt_id t).mul_const ξ)
      exact hm.congr_deriv (by ring)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (x 0 - s * ξ))
        (Real.cos (x 0 - t * ξ) * (-ξ)) t := (Real.hasDerivAt_sin _).comp t ha
    refine ((hasDerivAt_const t (inhE0 ξ)).add ((hexp.mul hsin).mul_const (inhG ξ))).congr_deriv
      ?_
    dsimp only [inhDt]; ring
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have ha : HasDerivAt (fun s : ℝ ↦ x 0 + s * ξ) ξ t := by
      have hm : HasDerivAt (fun s : ℝ ↦ x 0 + s * ξ) (0 + 1 * ξ) t :=
        (hasDerivAt_const t (x 0)).add ((hasDerivAt_id t).mul_const ξ)
      exact hm.congr_deriv (by ring)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (x 0 + s * ξ))
        (Real.cos (x 0 + t * ξ) * ξ) t := (Real.hasDerivAt_sin _).comp t ha
    refine ((hasDerivAt_const t (inhE0 ξ)).sub
      ((hexp.mul hsin).mul_const (inhG (-ξ)))).congr_deriv ?_
    dsimp only [inhDt]; ring
  · simpa [inhF, inhDt] using hasDerivAt_const t (inhE0 ξ)

private lemma inhG_pos (ξ : ℝ) : 0 < inhG ξ := by
  dsimp only [inhG]; positivity

private lemma inhF_fderiv_x (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ inhF m t y ξ)
      (inhDxCoeff m t x ξ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) p0 x := p0.hasFDerivAt
  fin_cases m
  · have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0 - t * ξ))
        (Real.cos (x 0 - t * ξ) • p0) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (x 0 - t * ξ)).comp_hasFDerivAt x (hp0.sub_const (t * ξ))
    refine ((hasFDerivAt_const (inhE0 ξ) x).add
      ((hsin.const_mul (Real.exp (-t))).mul_const (inhG ξ))).congr_fderiv ?_
    ext v; simp [p0, inhDxCoeff]; ring
  · have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0 + t * ξ))
        (Real.cos (x 0 + t * ξ) • p0) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (x 0 + t * ξ)).comp_hasFDerivAt x (hp0.add_const (t * ξ))
    refine ((hasFDerivAt_const (inhE0 ξ) x).sub
      ((hsin.const_mul (Real.exp (-t))).mul_const (inhG (-ξ)))).congr_fderiv ?_
    ext v; simp [p0, inhDxCoeff]; ring
  · have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ inhF 2 t y ξ)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
      hasFDerivAt_const (inhE0 ξ) x
    simpa [inhDxCoeff] using hc

private lemma inhF_continuous (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Continuous (fun ξ ↦ inhF m t x ξ) := by
  fin_cases m <;> dsimp only [inhF, inhE0, inhG] <;> fun_prop

private lemma inhDt_continuous (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Continuous (fun ξ ↦ inhDt m t x ξ) := by
  fin_cases m <;> dsimp only [inhDt, inhG] <;> fun_prop

private lemma inhDxCoeff_continuous (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Continuous (fun ξ ↦ inhDxCoeff m t x ξ) := by
  fin_cases m <;> dsimp only [inhDxCoeff, inhG] <;> fun_prop

private lemma inhG_le_quarter_E0 (ξ : ℝ) : inhG ξ ≤ (1 / 4 : ℝ) * inhE0 ξ := by
  dsimp only [inhG, inhE0]
  rw [show -((ξ - 1) ^ 2 + ξ ^ 2 / 2) = -((ξ - 1) ^ 2) + -(ξ ^ 2 / 2) by ring, Real.exp_add]
  have hle : Real.exp (-((ξ - 1) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  nlinarith [Real.exp_pos (-(ξ ^ 2 / 2))]

private lemma inhF_bounds (m : Fin 3) {s : ℝ} (hs : -1 / 2 ≤ s)
    (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    (1 / 2 : ℝ) * inhE0 ξ ≤ inhF m s x ξ ∧ inhF m s x ξ ≤ (3 / 2 : ℝ) * inhE0 ξ := by
  have hex_le : Real.exp (-s) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hex2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have h01 : inhG ξ ≤ (1 / 4 : ℝ) * inhE0 ξ := inhG_le_quarter_E0 ξ
  have h02 : inhG (-ξ) ≤ (1 / 4 : ℝ) * inhE0 ξ := by
    simpa [inhE0] using inhG_le_quarter_E0 (-ξ)
  fin_cases m
  · have hb : |Real.exp (-s) * Real.sin (x 0 - s * ξ) * inhG ξ| ≤ (1 / 2 : ℝ) * inhE0 ξ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inhG_pos ξ)]
      calc Real.exp (-s) * |Real.sin (x 0 - s * ξ)| * inhG ξ
          ≤ (2 * 1) * ((1 / 4 : ℝ) * inhE0 ξ) :=
            mul_le_mul (mul_le_mul (hex_le.trans he2.le) (Real.abs_sin_le_one _)
              (abs_nonneg _) zero_le_two) h01 (inhG_pos ξ).le (by positivity)
        _ = (1 / 2 : ℝ) * inhE0 ξ := by ring
    have := abs_le.mp hb; dsimp only [inhF]; constructor <;> linarith
  · have hb : |Real.exp (-s) * Real.sin (x 0 + s * ξ) * inhG (-ξ)| ≤ (1 / 2 : ℝ) * inhE0 ξ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inhG_pos (-ξ))]
      calc Real.exp (-s) * |Real.sin (x 0 + s * ξ)| * inhG (-ξ)
          ≤ (2 * 1) * ((1 / 4 : ℝ) * inhE0 ξ) :=
            mul_le_mul (mul_le_mul (hex_le.trans he2.le) (Real.abs_sin_le_one _)
              (abs_nonneg _) zero_le_two) h02 (inhG_pos (-ξ)).le (by positivity)
        _ = (1 / 2 : ℝ) * inhE0 ξ := by ring
    have := abs_le.mp hb; dsimp only [inhF]; constructor <;> linarith
  · dsimp only [inhF]; constructor <;> linarith [Real.exp_pos (-(ξ ^ 2 / 2)), inhE0.eq_1 ξ]

private lemma inhF_bounds_nonneg (m : Fin 3) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    (3 / 4 : ℝ) * inhE0 ξ ≤ inhF m t x ξ ∧ inhF m t x ξ ≤ (5 / 4 : ℝ) * inhE0 ξ := by
  have hex_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h01 : inhG ξ ≤ (1 / 4 : ℝ) * inhE0 ξ := inhG_le_quarter_E0 ξ
  have h02 : inhG (-ξ) ≤ (1 / 4 : ℝ) * inhE0 ξ := by
    simpa [inhE0] using inhG_le_quarter_E0 (-ξ)
  fin_cases m
  · have hb : |Real.exp (-t) * Real.sin (x 0 - t * ξ) * inhG ξ| ≤ (1 / 4 : ℝ) * inhE0 ξ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inhG_pos ξ)]
      calc Real.exp (-t) * |Real.sin (x 0 - t * ξ)| * inhG ξ
          ≤ (1 * 1) * ((1 / 4 : ℝ) * inhE0 ξ) :=
            mul_le_mul (mul_le_mul hex_le (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
              h01 (inhG_pos ξ).le (by positivity)
        _ = (1 / 4 : ℝ) * inhE0 ξ := by ring
    have := abs_le.mp hb; dsimp only [inhF]; constructor <;> linarith
  · have hb : |Real.exp (-t) * Real.sin (x 0 + t * ξ) * inhG (-ξ)| ≤ (1 / 4 : ℝ) * inhE0 ξ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inhG_pos (-ξ))]
      calc Real.exp (-t) * |Real.sin (x 0 + t * ξ)| * inhG (-ξ)
          ≤ (1 * 1) * ((1 / 4 : ℝ) * inhE0 ξ) :=
            mul_le_mul (mul_le_mul hex_le (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
              h02 (inhG_pos (-ξ)).le (by positivity)
        _ = (1 / 4 : ℝ) * inhE0 ξ := by ring
    have := abs_le.mp hb; dsimp only [inhF]; constructor <;> linarith
  · dsimp only [inhF]; constructor <;> linarith [Real.exp_pos (-(ξ ^ 2 / 2)), inhE0.eq_1 ξ]

private lemma inhF_pos_of_ge (m : Fin 3) {s : ℝ} (hs : -1 / 2 ≤ s)
    (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) : 0 < inhF m s x ξ :=
  lt_of_lt_of_le (by dsimp [inhE0]; positivity) (inhF_bounds m hs x ξ).1

private lemma abs_log_inhF_le (m : Fin 3) {s : ℝ} (hs : -1 / 2 ≤ s)
    (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    |Real.log (inhF m s x ξ)| ≤ (|Real.log (3 / 2 : ℝ)| + |Real.log (1 / 2 : ℝ)|) + ξ ^ 2 / 2 := by
  have hbd := inhF_bounds m hs x ξ
  have hE0 : 0 < inhE0 ξ := by dsimp [inhE0]; positivity
  have hlo := Real.log_le_log (by positivity) hbd.1
  have hhi := Real.log_le_log (inhF_pos_of_ge m hs x ξ) hbd.2
  rw [Real.log_mul (by norm_num) hE0.ne'] at hlo hhi
  rw [show Real.log (inhE0 ξ) = -(ξ ^ 2 / 2) from by simp [inhE0]] at hlo hhi
  have hneg : -(|Real.log (3 / 2 : ℝ)| + |Real.log (1 / 2 : ℝ)| + ξ ^ 2 / 2) ≤
      Real.log (inhF m s x ξ) := by
    linarith [neg_abs_le (Real.log (1 / 2 : ℝ)), abs_nonneg (Real.log (3 / 2 : ℝ))]
  have hpos : Real.log (inhF m s x ξ) ≤
      (|Real.log (3 / 2 : ℝ)| + |Real.log (1 / 2 : ℝ)|) + ξ ^ 2 / 2 := by
    linarith [le_abs_self (Real.log (3 / 2 : ℝ)), abs_nonneg (Real.log (1 / 2 : ℝ)),
      sq_nonneg ξ]
  exact abs_le.mpr ⟨by linarith, hpos⟩

private lemma abs_inhDt_le (m : Fin 3) {s M : ℝ} (hsM : Real.exp (-s) ≤ M)
    (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    |inhDt m s x ξ| ≤ M * (1 + |ξ|) * inhE0 ξ := by
  fin_cases m
  · dsimp only [inhDt]
    have htr : |-Real.exp (-s) * Real.sin (x 0 - s * ξ) -
        Real.exp (-s) * (ξ * Real.cos (x 0 - s * ξ))| ≤ M * (1 + |ξ|) := by
      rw [show -Real.exp (-s) * Real.sin (x 0 - s * ξ) -
          Real.exp (-s) * (ξ * Real.cos (x 0 - s * ξ)) =
          Real.exp (-s) * (-(Real.sin (x 0 - s * ξ) + ξ * Real.cos (x 0 - s * ξ))) by ring,
        abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hsc : |Real.sin (x 0 - s * ξ) + ξ * Real.cos (x 0 - s * ξ)| ≤ 1 + |ξ| := by
        calc |Real.sin (x 0 - s * ξ) + ξ * Real.cos (x 0 - s * ξ)|
            ≤ |Real.sin (x 0 - s * ξ)| + |ξ * Real.cos (x 0 - s * ξ)| := abs_add_le _ _
          _ = |Real.sin (x 0 - s * ξ)| + |ξ| * |Real.cos (x 0 - s * ξ)| := by rw [abs_mul]
          _ ≤ 1 + |ξ| * 1 :=
              add_le_add (Real.abs_sin_le_one _)
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          _ = 1 + |ξ| := by ring
      exact mul_le_mul hsM hsc (abs_nonneg _) ((Real.exp_pos _).le.trans hsM)
    rw [abs_mul, abs_of_pos (inhG_pos ξ)]
    exact mul_le_mul htr (inhG_le_E0 ξ) (inhG_pos ξ).le
      (mul_nonneg ((Real.exp_pos _).le.trans hsM) (by positivity))
  · dsimp only [inhDt]
    have htr : |Real.exp (-s) * Real.sin (x 0 + s * ξ) -
        Real.exp (-s) * (ξ * Real.cos (x 0 + s * ξ))| ≤ M * (1 + |ξ|) := by
      rw [show Real.exp (-s) * Real.sin (x 0 + s * ξ) -
          Real.exp (-s) * (ξ * Real.cos (x 0 + s * ξ)) =
          Real.exp (-s) * (Real.sin (x 0 + s * ξ) - ξ * Real.cos (x 0 + s * ξ)) by ring,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsc : |Real.sin (x 0 + s * ξ) - ξ * Real.cos (x 0 + s * ξ)| ≤ 1 + |ξ| := by
        calc |Real.sin (x 0 + s * ξ) - ξ * Real.cos (x 0 + s * ξ)|
            ≤ |Real.sin (x 0 + s * ξ)| + |ξ * Real.cos (x 0 + s * ξ)| := abs_sub _ _
          _ = |Real.sin (x 0 + s * ξ)| + |ξ| * |Real.cos (x 0 + s * ξ)| := by rw [abs_mul]
          _ ≤ 1 + |ξ| * 1 :=
              add_le_add (Real.abs_sin_le_one _)
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          _ = 1 + |ξ| := by ring
      exact mul_le_mul hsM hsc (abs_nonneg _) ((Real.exp_pos _).le.trans hsM)
    rw [abs_mul, abs_of_pos (inhG_pos (-ξ))]
    exact mul_le_mul htr (inhG_neg_le_E0 ξ) (inhG_pos (-ξ)).le
      (mul_nonneg ((Real.exp_pos _).le.trans hsM) (by positivity))
  · simp only [inhDt, abs_zero]
    have hM : 0 ≤ M := (Real.exp_pos (-s)).le.trans hsM
    dsimp [inhE0]; positivity

private lemma abs_inhDxCoeff_le (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    |inhDxCoeff m t x ξ| ≤ Real.exp (-t) * inhE0 ξ := by
  fin_cases m
  · dsimp only [inhDxCoeff]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inhG_pos ξ)]
    calc Real.exp (-t) * |Real.cos (x 0 - t * ξ)| * inhG ξ
        ≤ (Real.exp (-t) * 1) * inhE0 ξ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
            (inhG_le_E0 ξ) (inhG_pos ξ).le (by positivity)
      _ = Real.exp (-t) * inhE0 ξ := by ring
  · dsimp only [inhDxCoeff]
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inhG_pos (-ξ))]
    calc Real.exp (-t) * |Real.cos (x 0 + t * ξ)| * inhG (-ξ)
        ≤ (Real.exp (-t) * 1) * inhE0 ξ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
            (inhG_neg_le_E0 ξ) (inhG_pos (-ξ)).le (by positivity)
      _ = Real.exp (-t) * inhE0 ξ := by ring
  · simp only [inhDxCoeff, abs_zero]; dsimp [inhE0]; positivity

private lemma inh_elemMoment_norm_le (m : Fin 3) (ξ : ℝ) :
    ‖dvdmElemMoment inhDir m ξ‖ ≤ 2 + 2 * ξ ^ 2 := by
  have hsq : ‖dvdmElemMoment inhDir m ξ‖ ^ 2 ≤ (2 + 2 * ξ ^ 2) ^ 2 := by
    rw [norm_sq_eq_dvdmHead_mid_last, dvdmHead_dvdmElemMoment, dvdmMid_dvdmElemMoment,
      dvdmLast_dvdmElemMoment, norm_smul, Real.norm_eq_abs,
      (isDvdmDirectionSet_inhDir.unit_norm m), mul_one, sq_abs]
    have hxi4 : (ξ ^ 2 / 2) ^ 2 ≤ ξ ^ 4 := by nlinarith [sq_nonneg (ξ ^ 2)]
    nlinarith [sq_nonneg ξ]
  nlinarith [norm_nonneg (dvdmElemMoment inhDir m ξ), sq_nonneg ξ]

/-- **Joint spatially inhomogeneous non-vacuity witness (`inhomogeneousDvdmRelaxation`)**:
with `D = 2`, `Dx = 1`, `N = 3`, directions `l = ![e₀, -e₀, e₁]`, `τ = 1`, and constant equilibrium
parameter `α₀ = dvdmPack 0 0 (-1)`, the symmetry-matched wave `inhF`
(`f₀(t,x,ξ) = E₀(ξ) + e^{-t} sin(x₀ - tξ) g(ξ)`,
`f₁(t,x,ξ) = E₀(ξ) - e^{-t} sin(x₀ + tξ) g(-ξ)`, `f₂(t,x,ξ) = E₀(ξ)`) is a strictly positive,
spatially inhomogeneous `IsDvdmBgkSolution` with nonzero `∂_{x₀} f` and nonzero spatial
entropy-flux derivative `∂_{x₀} J₀ ≠ 0` at `(t, x) = (0, (π / 4) e₀)`, invoking
`dvdmBgk_positivity`, `dvdmBgk_macro_conservation`, and `dvdmBgk_hTheorem`. -/
theorem inhomogeneousDvdmRelaxation :
    ∃ (l : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (α : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (2 + 2))),
      IsDvdmDirectionSet l ∧
      IsDvdmBgkSolution (by decide : 1 ≤ 2) l 1 f α ∧
      (∀ (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ),
        0 ≤ t → 0 < f m t x ξ) ∧
      (∃ (ξ : ℝ),
        fderiv ℝ (fun y ↦ f 0 0 y ξ) 0 (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0) ∧
      (fderiv ℝ (fun y ↦ dvdmEntropyFlux (by decide : 1 ≤ 2) l (fun m ξ ↦ f m 0 y ξ) 0)
          (EuclideanSpace.single 0 (Real.pi / 4)) (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)), 0 ≤ t →
        deriv (fun s ↦ dvdmMacroVec l (fun m ξ ↦ f m s x ξ)) t +
          ∑ i : Fin 1,
            fderiv ℝ (fun y ↦
              dvdmMacroFlux (by decide : 1 ≤ 2) l (fun m ξ ↦ f m t y ξ) i) x
              (EuclideanSpace.single i (1 : ℝ)) = 0) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)), 0 ≤ t →
        deriv (fun s ↦ dvdmEntropy (fun m ξ ↦ f m s x ξ)) t +
          ∑ i : Fin 1,
            fderiv ℝ (fun y ↦
              dvdmEntropyFlux (by decide : 1 ≤ 2) l (fun m ξ ↦ f m t y ξ) i) x
              (EuclideanSpace.single i (1 : ℝ)) ≤ 0) := by
  let l := inhDir
  have hDx : 1 ≤ 2 := by decide
  let α₀ : EuclideanSpace ℝ (Fin (2 + 2)) := dvdmPack 0 0 (-1)
  have hα₀ : α₀ ∈ dvdmDomain := by rw [mem_dvdmDomain_iff]; simp [α₀]
  let f : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := inhF
  let α : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (2 + 2)) := fun _ _ ↦ α₀
  have hE₀_eq : ∀ m ξ, dvdmExpEquil l α₀ m ξ = inhE0 ξ := fun m ξ ↦ by
    simp [dvdmExpEquil_apply, inner_dvdmElemMoment, α₀, inhE0]
  have hf_pow_int : ∀ (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      Integrable (fun ξ : ℝ ↦ ξ ^ k * f m t x ξ) := fun m t x k ↦ by
    have hm : AEStronglyMeasurable (fun ξ ↦ ξ ^ k * f m t x ξ) volume :=
      ((continuous_pow k).mul (inhF_continuous m t x)).aestronglyMeasurable
    have hbd : ∀ ξ, |f m t x ξ| ≤ (1 + Real.exp (-t)) * inhE0 ξ := fun ξ ↦ by
      fin_cases m
      · dsimp only [f, inhF]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (by dsimp only [inhE0]; positivity), abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (inhG_pos ξ)]
        have hsin := Real.abs_sin_le_one (x 0 - t * ξ)
        have hge := inhG_le_E0 ξ
        have hex := Real.exp_pos (-t)
        have h1 : Real.exp (-t) * |Real.sin (x 0 - t * ξ)| * inhG ξ ≤ Real.exp (-t) * inhE0 ξ :=
          calc Real.exp (-t) * |Real.sin (x 0 - t * ξ)| * inhG ξ
              ≤ (Real.exp (-t) * 1) * inhE0 ξ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsin hex.le) hge (inhG_pos ξ).le
                  (mul_nonneg hex.le zero_le_one)
            _ = Real.exp (-t) * inhE0 ξ := by ring
        linarith
      · dsimp only [f, inhF]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (by dsimp only [inhE0]; positivity), abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (inhG_pos (-ξ))]
        have hsin := Real.abs_sin_le_one (x 0 + t * ξ)
        have hge := inhG_neg_le_E0 ξ
        have hex := Real.exp_pos (-t)
        have h1 : Real.exp (-t) * |Real.sin (x 0 + t * ξ)| * inhG (-ξ) ≤
            Real.exp (-t) * inhE0 ξ :=
          calc Real.exp (-t) * |Real.sin (x 0 + t * ξ)| * inhG (-ξ)
              ≤ (Real.exp (-t) * 1) * inhE0 ξ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsin hex.le) hge (inhG_pos (-ξ)).le
                  (mul_nonneg hex.le zero_le_one)
            _ = Real.exp (-t) * inhE0 ξ := by ring
        linarith
      · dsimp only [f, inhF]
        rw [abs_of_pos (by dsimp only [inhE0]; positivity)]
        nlinarith [Real.exp_pos (-t), show 0 < inhE0 ξ by dsimp [inhE0]; positivity]
    refine ((integrable_abs_pow_mul_exp_neg_half k).const_mul (1 + Real.exp (-t))).mono' hm
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |ξ| ^ k * |f m t x ξ| ≤ |ξ| ^ k * ((1 + Real.exp (-t)) * inhE0 ξ) :=
          mul_le_mul_of_nonneg_left (hbd ξ) (by positivity)
      _ = (1 + Real.exp (-t)) * (|ξ| ^ k * Real.exp (-(ξ ^ 2 / 2))) := by
          dsimp [inhE0]; ring
  have hf_mom : ∀ t x m, Integrable (fun ξ : ℝ ↦ f m t x ξ • dvdmElemMoment l m ξ) :=
    fun t x m ↦ integrable_smul_elemMoment_inh l
      (fun m' ↦ by simpa using hf_pow_int m' t x 0)
      (fun m' ↦ by simpa [pow_one] using hf_pow_int m' t x 1)
      (fun m' ↦ hf_pow_int m' t x 2) m
  have h_pair_mom : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      (∫ ξ : ℝ, ξ ^ k * f 0 t x ξ) + (-1 : ℝ) ^ k * (∫ ξ : ℝ, ξ ^ k * f 1 t x ξ) =
        2 * (∫ ξ : ℝ, ξ ^ k * inhE0 ξ) := by
    intro t x k
    have hneg_sub : (∫ ξ : ℝ, ξ ^ k * f 1 t x ξ) =
        (-1 : ℝ) ^ k * ∫ ξ : ℝ, ξ ^ k * f 1 t x (-ξ) := by
      rw [← integral_neg_eq_self (fun ξ ↦ ξ ^ k * f 1 t x ξ)]
      rw [show (fun ξ : ℝ ↦ (-ξ) ^ k * f 1 t x (-ξ)) =
          fun ξ ↦ (-1 : ℝ) ^ k * (ξ ^ k * f 1 t x (-ξ)) from funext fun ξ ↦ by
            rw [neg_pow]; ring, integral_const_mul]
    have hneg1_int : Integrable (fun ξ ↦ ξ ^ k * f 1 t x (-ξ)) := by
      refine (((hf_pow_int 1 t x k).comp_neg).const_mul ((-1 : ℝ) ^ k)).congr
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [Function.comp_def]
      calc (-1 : ℝ) ^ k * ((-ξ) ^ k * f 1 t x (-ξ))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (ξ ^ k * f 1 t x (-ξ)) := by rw [neg_pow]; ring
        _ = ξ ^ k * f 1 t x (-ξ) := by
            rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
    rw [hneg_sub, ← mul_assoc, ← mul_pow, show ((-1 : ℝ) * -1) = 1 by norm_num, one_pow, one_mul,
      ← integral_add (hf_pow_int 0 t x k) hneg1_int]
    have hpt : (fun ξ : ℝ ↦ ξ ^ k * f 0 t x ξ + ξ ^ k * f 1 t x (-ξ)) =
        fun ξ ↦ 2 * (ξ ^ k * inhE0 ξ) := by
      ext ξ; have hs := inhF_symm t x ξ
      calc ξ ^ k * f 0 t x ξ + ξ ^ k * f 1 t x (-ξ)
          = ξ ^ k * (inhF 0 t x ξ + inhF 1 t x (-ξ)) := by dsimp only [f]; ring
        _ = 2 * (ξ ^ k * inhE0 ξ) := by rw [hs]; ring
    rw [hpt, integral_const_mul]
  have hmacro_eq : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      dvdmMacroVec l (fun m ξ ↦ dvdmExpEquil l (α t x) m ξ) =
        dvdmMacroVec l (fun m ξ ↦ f m t x ξ) := fun t x ↦ by
    have hE_mom : ∀ m, Integrable (fun ξ ↦ dvdmExpEquil l α₀ m ξ • dvdmElemMoment l m ξ) :=
      fun m ↦ integrable_dvdmExpEquil_smul_moment l hα₀ m
    refine dvdm_ext ?_ ?_ ?_
    · rw [dvdmHead_dvdmMacroVec l hE_mom, dvdmHead_dvdmMacroVec l (hf_mom t x),
        dvdmBracket_apply, dvdmBracket_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      have hp0 := h_pair_mom t x 0; simp only [pow_zero, one_mul, Fin.isValue] at hp0
      simp only [Fin.isValue, hE₀_eq, show (fun ξ ↦ f 2 t x ξ) = inhE0 from rfl]; linarith
    · rw [dvdmMid_dvdmMacroVec l hE_mom, dvdmMid_dvdmMacroVec l (hf_mom t x),
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hp1 := h_pair_mom t x 1; simp only [pow_one, Fin.isValue] at hp1
      have hl1 : l 1 = -(l 0) := by ext i; fin_cases i <;> simp [l, inhDir]
      have hm_eq : ∀ m : Fin 3, (∫ ξ : ℝ, ξ * dvdmExpEquil l α₀ m ξ) = 0 := fun m ↦ by
        rw [integral_mul_dvdmExpEquil l hα₀ m, dvdmDirVel_def]; simp [α₀]
      have h_odd_E0 : (∫ ξ : ℝ, ξ * inhE0 ξ) = 0 := by
        have hm2 := hm_eq 2
        rw [show (fun ξ : ℝ ↦ ξ * dvdmExpEquil l α₀ 2 ξ) = fun ξ ↦ ξ * inhE0 ξ from
          funext fun ξ ↦ by rw [hE₀_eq 2 ξ]] at hm2
        exact hm2
      have h2_zero : (∫ ξ : ℝ, ξ * f 2 t x ξ) • l 2 = 0 := by
        rw [show (fun ξ : ℝ ↦ ξ * f 2 t x ξ) = fun ξ ↦ ξ * inhE0 ξ from rfl, h_odd_E0,
          zero_smul]
      have hcomb : (∫ ξ : ℝ, ξ * f 0 t x ξ) • l 0 + (∫ ξ : ℝ, ξ * f 1 t x ξ) • l 1 =
          ((∫ ξ : ℝ, ξ * f 0 t x ξ) + (-1 : ℝ) * (∫ ξ : ℝ, ξ * f 1 t x ξ)) • l 0 := by
        rw [hl1, smul_neg]; module
      simp only [Fin.isValue, hm_eq 0, hm_eq 1, hm_eq 2, zero_smul, add_zero]
      rw [h2_zero, add_zero, hcomb, hp1, h_odd_E0, mul_zero, zero_smul]
    · rw [dvdmLast_dvdmMacroVec l hE_mom, dvdmLast_dvdmMacroVec l (hf_mom t x),
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hp2 := h_pair_mom t x 2; simp only [neg_one_sq, one_mul, Fin.isValue] at hp2
      have hdiv : ∀ g : ℝ → ℝ, (∫ ξ : ℝ, (ξ ^ 2 / 2) * g ξ) = (∫ ξ : ℝ, ξ ^ 2 * g ξ) / 2 :=
        fun g ↦ by
          rw [show (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * g ξ) = fun ξ ↦ (ξ ^ 2 * g ξ) / 2 from
            funext fun _ ↦ by ring, integral_div]
      simp only [Fin.isValue, hdiv, hE₀_eq, show (fun ξ ↦ f 2 t x ξ) = inhE0 from rfl]; linarith
  have hsol : IsDvdmBgkSolution hDx l 1 f α :=
    { pos_tau := one_pos
      mem_domain := fun _ _ _ ↦ hα₀
      integrable_moment := fun t _ x m ↦ hf_mom t x m
      macroVec_eq := fun t _ x ↦ hmacro_eq t x
      differentiableAt := fun t _ x ξ m ↦ by
        have hp2 : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiable.comp differentiable_snd
        fin_cases m
        · exact ((((differentiable_fst.neg).exp).mul
            ((hp2.sub (differentiable_fst.mul_const ξ)).sin)).mul_const _).const_add _ (t, x)
        · exact (((((differentiable_fst.neg).exp).mul
            ((hp2.add (differentiable_fst.mul_const ξ)).sin)).mul_const _).const_sub _) (t, x)
        · exact differentiableAt_const _
      pde := fun t _ x ξ m ↦ by
        have hdt : deriv (fun s ↦ f m s x ξ) t = inhDt m t x ξ := (inhF_deriv_t m t x ξ).deriv
        have hdx : fderiv ℝ (fun y ↦ f m t y ξ) x =
            inhDxCoeff m t x ξ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
          (inhF_fderiv_x m t x ξ).fderiv
        rw [hdt, hdx, smul_apply, smul_eq_mul]
        fin_cases m
        · have hsp : dvdmSpatialProj hDx (l 0) = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
            ext i; fin_cases i; simp [dvdmSpatialProj_apply, l, inhDir]
          have hproj : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 0)) =
              ξ := by
            rw [hsp, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
            simp
          change inhDt 0 t x ξ + inhDxCoeff 0 t x ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 0)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l α₀ 0 ξ - inhF 0 t x ξ)
          rw [hproj, hE₀_eq 0 ξ]
          simp only [inhF, inhDt, inhDxCoeff]
          ring
        · have hsp : dvdmSpatialProj hDx (l 1) = -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
            ext i; fin_cases i; simp [dvdmSpatialProj_apply, l, inhDir]
          have hproj : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 1)) =
              -ξ := by
            rw [hsp, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
              PiLp.single_apply]
            simp
          change inhDt 1 t x ξ + inhDxCoeff 1 t x ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 1)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l α₀ 1 ξ - inhF 1 t x ξ)
          rw [hproj, hE₀_eq 1 ξ]
          simp only [inhF, inhDt, inhDxCoeff]
          ring
        · change inhDt 2 t x ξ + inhDxCoeff 2 t x ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 2)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l α₀ 2 ξ - inhF 2 t x ξ)
          rw [hE₀_eq 2 ξ]
          simp [inhF, inhDt, inhDxCoeff] }
  have hpos : ∀ (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ),
      0 ≤ t → 0 < f m t x ξ := fun m t x ξ ht ↦
    dvdmBgk_positivity hsol ht x ξ m (inhF_pos_of_ge m (by norm_num) _ ξ)
  have hf_nz : ∃ ξ : ℝ,
      fderiv ℝ (fun y ↦ f 0 0 y ξ) 0 (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
    refine ⟨0, ?_⟩
    rw [(inhF_fderiv_x 0 0 0 0).fderiv, smul_apply, smul_eq_mul, PiLp.proj_apply,
      PiLp.single_apply]
    simp only [inhDxCoeff, inhG, neg_zero, Real.exp_zero, mul_zero, sub_zero,
      mul_one, zero_sub, neg_one_sq, ↓reduceIte, PiLp.zero_apply, Real.cos_zero,
      ne_eq, one_ne_zero, not_false_eq_true, mul_eq_zero, one_div, inv_eq_zero,
      OfNat.ofNat_ne_zero, Real.exp_ne_zero, or_self]
  have hconsv : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)), 0 ≤ t →
      deriv (fun s ↦ dvdmMacroVec l (fun m ξ ↦ f m s x ξ)) t +
        ∑ i : Fin 1, fderiv ℝ (fun y ↦ dvdmMacroFlux hDx l (fun m ξ ↦ f m t y ξ) i) x
          (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro t x ht
    let B : Set ℝ := Metric.ball t 1
    have hB : B ∈ 𝓝 t := Metric.ball_mem_nhds t one_pos
    let M : ℝ := Real.exp (|t| + 1)
    have ht_meas : ∀ m : Fin 3, ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun ξ ↦ f m s x ξ • dvdmElemMoment l m ξ) volume :=
      fun m ↦ Filter.Eventually.of_forall fun s ↦ (hf_mom s x m).aestronglyMeasurable
    have ht_deriv_meas : ∀ m : Fin 3,
        AEStronglyMeasurable (fun ξ ↦ deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ)
          volume := fun m ↦ by
      have heq : (fun ξ ↦ deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ) =
          fun ξ ↦ inhDt m t x ξ • dvdmElemMoment l m ξ :=
        funext fun ξ ↦ by rw [(inhF_deriv_t m t x ξ).deriv]
      rw [heq]
      exact ((inhDt_continuous m t x).smul (continuous_dvdmElemMoment l m)).aestronglyMeasurable
    have ht_bound : ∀ m : Fin 3, ∃ bound : ℝ → ℝ, Integrable bound ∧
        ∀ᵐ ξ ∂volume, ∀ s ∈ B,
          ‖deriv (fun r ↦ f m r x ξ) s • dvdmElemMoment l m ξ‖ ≤ bound ξ := fun m ↦ by
      let bound : ℝ → ℝ := fun ξ ↦
        M * ((2 * |ξ| ^ 0 + 2 * |ξ| ^ 1 + 2 * |ξ| ^ 2 + 2 * |ξ| ^ 3) * inhE0 ξ)
      have hbound_int : Integrable bound :=
        (((((integrable_abs_pow_mul_exp_neg_half 0).const_mul 2).add
          ((integrable_abs_pow_mul_exp_neg_half 1).const_mul 2)).add
          ((integrable_abs_pow_mul_exp_neg_half 2).const_mul 2)).add
          ((integrable_abs_pow_mul_exp_neg_half 3).const_mul 2)).const_mul M |>.congr
            (Filter.Eventually.of_forall fun ξ ↦ by
              dsimp only [bound, inhE0]; simp only [Pi.add_apply]; ring)
      refine ⟨bound, hbound_int, Filter.Eventually.of_forall fun ξ s hs ↦ ?_⟩
      have hs_exp : Real.exp (-s) ≤ M := Real.exp_le_exp.mpr (by
        have hdist : |s - t| < 1 := by simpa [B, Metric.mem_ball, Real.dist_eq] using hs
        linarith [neg_abs_le s, abs_sub_abs_le_abs_sub s t])
      rw [(inhF_deriv_t m s x ξ).deriv, norm_smul, Real.norm_eq_abs]
      calc |inhDt m s x ξ| * ‖dvdmElemMoment l m ξ‖
          ≤ (M * (1 + |ξ|) * inhE0 ξ) * (2 + 2 * ξ ^ 2) :=
            mul_le_mul (abs_inhDt_le m hs_exp x ξ) (inh_elemMoment_norm_le m ξ) (norm_nonneg _)
              (mul_nonneg (mul_nonneg ((Real.exp_pos (-s)).le.trans hs_exp) (by positivity))
                (by dsimp [inhE0]; positivity))
        _ = bound ξ := by
            dsimp only [bound]
            rw [pow_zero, pow_one, ← sq_abs, pow_succ |ξ| 2]
            ring
    have hx_flux_int : ∀ (m : Fin 3) (i : Fin 1),
        Integrable (fun ξ ↦ (ξ * l m (Fin.castLE hDx i) * f m t x ξ) • dvdmElemMoment l m ξ) :=
      fun m i ↦ (integrable_smul_elemMoment_inh l
        (fun m' ↦ (hf_pow_int m' t x 1).const_mul (l m' (Fin.castLE hDx i)))
        (fun m' ↦ ((hf_pow_int m' t x 2).const_mul (l m' (Fin.castLE hDx i))).congr
          (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; ring))
        (fun m' ↦ ((hf_pow_int m' t x 3).const_mul (l m' (Fin.castLE hDx i))).congr
          (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; ring)) m).congr
        (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp only; rw [show l m (Fin.castLE hDx i) * (ξ ^ 1 * f m t x ξ) =
            ξ * l m (Fin.castLE hDx i) * f m t x ξ by rw [pow_one]; ring])
    have hfd_cont : ∀ m y, Continuous (fun ξ ↦
        ContinuousLinearMap.smulRight (fderiv ℝ (fun z ↦ f m t z ξ) y)
          ((ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ)) := fun m y ↦ by
      have hfd_eq : (fun ξ ↦ ContinuousLinearMap.smulRight (fderiv ℝ (fun z ↦ f m t z ξ) y)
          ((ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ)) = fun ξ ↦
          inhDxCoeff m t y ξ •
            ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
              ((ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ) := by
        ext ξ v k; rw [(inhF_fderiv_x m t y ξ).fderiv]; simp; ring
      rw [hfd_eq]
      exact (inhDxCoeff_continuous m t y).smul
        ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin 4))
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).continuous.comp
          ((continuous_id.mul continuous_const).smul (continuous_dvdmElemMoment l m)))
    have hp0_norm :
        ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using PiLp.norm_apply_le v 0
    refine dvdmBgk_macro_conservation hsol ht x hB ht_meas ht_deriv_meas ht_bound
      (fun m ↦ Filter.Eventually.of_forall fun ξ s _ ↦ (inhF_deriv_t m s x ξ).differentiableAt)
      Filter.univ_mem hx_flux_int
      (fun i m ↦ Filter.Eventually.of_forall fun y ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact ((continuous_id.mul continuous_const).mul (inhF_continuous m t y)).smul
          (continuous_dvdmElemMoment l m) |>.aestronglyMeasurable)
      (fun i m ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact (hfd_cont m x).aestronglyMeasurable)
      (fun i m ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        refine ⟨fun ξ ↦ Real.exp (-t) * (2 * |ξ| ^ 1 + 2 * |ξ| ^ 3) * inhE0 ξ, ?_,
          Filter.Eventually.of_forall fun ξ y _ ↦ ?_⟩
        · exact (((integrable_abs_pow_mul_exp_neg_half 1).const_mul 2).add
            ((integrable_abs_pow_mul_exp_neg_half 3).const_mul 2)).const_mul (Real.exp (-t))
            |>.congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp [inhE0]; ring)
        · have heq_smul :
              ContinuousLinearMap.smulRight (fderiv ℝ (fun z ↦ f m t z ξ) y)
                ((ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ) =
              inhDxCoeff m t y ξ • ContinuousLinearMap.smulRight
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
                ((ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ) := by
            ext v k; rw [(inhF_fderiv_x m t y ξ).fderiv]; simp; ring
          rw [heq_smul]
          have hl_bd : |l m (Fin.castLE hDx 0)| ≤ 1 := by
            fin_cases m <;> simp [l, inhDir]
          have hsm_le : ‖(ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ‖ ≤
              |ξ| * (2 + 2 * ξ ^ 2) := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (by
              calc |ξ| * |l m (Fin.castLE hDx 0)| ≤ |ξ| * 1 :=
                    mul_le_mul_of_nonneg_left hl_bd (abs_nonneg _)
                _ = |ξ| := mul_one _)
              (inh_elemMoment_norm_le m ξ) (norm_nonneg _) (abs_nonneg _)
          have hsr_le : ‖ContinuousLinearMap.smulRight
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
                ((ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ)‖ ≤
              ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
                  EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ *
                ‖(ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
              rw [ContinuousLinearMap.smulRight_apply, norm_smul]
              calc ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v)‖ *
                      ‖(ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ‖
                  ≤ (‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
                        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ * ‖v‖) *
                      ‖(ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ‖ :=
                    mul_le_mul_of_nonneg_right
                      (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
                _ = (‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
                        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ *
                      ‖(ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ‖) * ‖v‖ := by ring
          calc ‖inhDxCoeff m t y ξ • ContinuousLinearMap.smulRight
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
                ((ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ)‖
              ≤ |inhDxCoeff m t y ξ| *
                  ‖ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
                    ((ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ)‖ := by
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ |inhDxCoeff m t y ξ| * (‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
                    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ *
                  ‖(ξ * l m (Fin.castLE hDx 0)) • dvdmElemMoment l m ξ‖) :=
                mul_le_mul_of_nonneg_left hsr_le (abs_nonneg _)
            _ ≤ (Real.exp (-t) * inhE0 ξ) * (1 * (|ξ| * (2 + 2 * ξ ^ 2))) :=
                mul_le_mul (abs_inhDxCoeff_le m t y ξ)
                  (mul_le_mul hp0_norm hsm_le (norm_nonneg _) zero_le_one)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_nonneg (Real.exp_pos _).le (by dsimp [inhE0]; positivity))
            _ = Real.exp (-t) * (2 * |ξ| ^ 1 + 2 * |ξ| ^ 3) * inhE0 ξ := by
                rw [one_mul, pow_one, ← sq_abs, pow_succ |ξ| 2]; ring)
      (fun m ↦ Filter.Eventually.of_forall fun ξ y _ ↦ (inhF_fderiv_x m t y ξ).differentiableAt)
  let K : ℝ := |Real.log (3 / 2 : ℝ)| + |Real.log (1 / 2 : ℝ)| + 1
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hf_ent : ∀ (m : Fin 3) {s : ℝ} (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin 1)),
      Integrable (fun ξ : ℝ ↦ f m s x ξ * Real.log (f m s x ξ) - f m s x ξ) := by
    intro m s hs x
    have hc : Continuous (fun ξ ↦ f m s x ξ * Real.log (f m s x ξ) - f m s x ξ) :=
      ((inhF_continuous m s x).mul ((inhF_continuous m s x).log fun ξ ↦
        (hpos m s x ξ hs).ne')).sub (inhF_continuous m s x)
    have hdom : Integrable (fun ξ : ℝ ↦ (5 / 4 : ℝ) * (K * |ξ| ^ 0 + (1 / 2 : ℝ) * |ξ| ^ 2) *
        inhE0 ξ) :=
      (((integrable_abs_pow_mul_exp_neg_half 0).const_mul K).add
        ((integrable_abs_pow_mul_exp_neg_half 2).const_mul (1 / 2 : ℝ))).const_mul (5 / 4 : ℝ)
        |>.congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp [inhE0]; ring)
    refine hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hbd := inhF_bounds_nonneg m hs x ξ
    have hlog1 : |Real.log (f m s x ξ) - 1| ≤ K + ξ ^ 2 / 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one]; dsimp only [K]
      linarith [abs_log_inhF_le m (by linarith : (-1 / 2 : ℝ) ≤ s) x ξ]
    rw [Real.norm_eq_abs, show f m s x ξ * Real.log (f m s x ξ) - f m s x ξ =
        f m s x ξ * (Real.log (f m s x ξ) - 1) by ring, abs_mul,
      abs_of_nonneg (hpos m s x ξ hs).le]
    calc f m s x ξ * |Real.log (f m s x ξ) - 1|
        ≤ ((5 / 4 : ℝ) * inhE0 ξ) * (K + ξ ^ 2 / 2) :=
          mul_le_mul hbd.2 hlog1 (abs_nonneg _) (by dsimp [inhE0]; positivity)
      _ = (5 / 4 : ℝ) * (K * |ξ| ^ 0 + (1 / 2 : ℝ) * |ξ| ^ 2) * inhE0 ξ := by
          rw [pow_zero, sq_abs]; ring
  have hf_ent_flux : ∀ (m : Fin 3) {s : ℝ} (hs : 0 ≤ s) (x : EuclideanSpace ℝ (Fin 1))
      (i : Fin 1),
      Integrable (fun ξ : ℝ ↦
        ξ * l m (Fin.castLE hDx i) * (f m s x ξ * Real.log (f m s x ξ) - f m s x ξ)) := by
    intro m s hs x i
    have hc : Continuous (fun ξ ↦
        ξ * l m (Fin.castLE hDx i) * (f m s x ξ * Real.log (f m s x ξ) - f m s x ξ)) :=
      (continuous_id.mul continuous_const).mul
        (((inhF_continuous m s x).mul ((inhF_continuous m s x).log fun ξ ↦
          (hpos m s x ξ hs).ne')).sub (inhF_continuous m s x))
    have hdom : Integrable (fun ξ : ℝ ↦
        (5 / 4 : ℝ) * (K * |ξ| ^ 1 + (1 / 2 : ℝ) * |ξ| ^ 3) * inhE0 ξ) :=
      (((integrable_abs_pow_mul_exp_neg_half 1).const_mul K).add
        ((integrable_abs_pow_mul_exp_neg_half 3).const_mul (1 / 2 : ℝ))).const_mul (5 / 4 : ℝ)
        |>.congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp [inhE0]; ring)
    refine hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hl_bd : |l m (Fin.castLE hDx i)| ≤ 1 := by
      fin_cases m <;> fin_cases i <;> simp [l, inhDir]
    have hbd := inhF_bounds_nonneg m hs x ξ
    have hlog1 : |Real.log (f m s x ξ) - 1| ≤ K + ξ ^ 2 / 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one]; dsimp only [K]
      linarith [abs_log_inhF_le m (by linarith : (-1 / 2 : ℝ) ≤ s) x ξ]
    rw [Real.norm_eq_abs, show ξ * l m (Fin.castLE hDx i) *
        (f m s x ξ * Real.log (f m s x ξ) - f m s x ξ) =
        l m (Fin.castLE hDx i) * (ξ * (f m s x ξ * (Real.log (f m s x ξ) - 1))) by ring,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (hpos m s x ξ hs).le]
    calc |l m (Fin.castLE hDx i)| * (|ξ| * (f m s x ξ * |Real.log (f m s x ξ) - 1|))
        ≤ 1 * (|ξ| * (((5 / 4 : ℝ) * inhE0 ξ) * (K + ξ ^ 2 / 2))) :=
          mul_le_mul hl_bd
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hbd.2 hlog1 (abs_nonneg _) (by dsimp [inhE0]; positivity))
              (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (mul_nonneg (hpos m s x ξ hs).le (abs_nonneg _))) zero_le_one
      _ = (5 / 4 : ℝ) * (K * |ξ| ^ 1 + (1 / 2 : ℝ) * |ξ| ^ 3) * inhE0 ξ := by
          rw [pow_one, ← sq_abs, pow_succ |ξ| 2]; ring
  have h_flux_fderiv_m : ∀ (t : ℝ) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 1)) (m : Fin 3),
      Integrable (fun ξ : ℝ ↦
        (ξ * l m (Fin.castLE hDx 0) * Real.log (f m t x ξ)) • fderiv ℝ (fun y ↦ f m t y ξ) x) ∧
      HasFDerivAt
        (fun y ↦ ∫ ξ : ℝ,
          ξ * l m (Fin.castLE hDx 0) * (f m t y ξ * Real.log (f m t y ξ) - f m t y ξ))
        (∫ ξ : ℝ, (ξ * l m (Fin.castLE hDx 0) * Real.log (f m t x ξ)) •
          fderiv ℝ (fun y ↦ f m t y ξ) x) x := by
    intro t ht x m
    have hp0_norm :
        ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using PiLp.norm_apply_le v 0
    let bound : ℝ → ℝ := fun ξ ↦ Real.exp (-t) * (K * |ξ| ^ 1 + (1 / 2 : ℝ) * |ξ| ^ 3) * inhE0 ξ
    have hbound_int : Integrable bound :=
      (((integrable_abs_pow_mul_exp_neg_half 1).const_mul K).add
        ((integrable_abs_pow_mul_exp_neg_half 3).const_mul (1 / 2 : ℝ))).const_mul (Real.exp (-t))
        |>.congr (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp only [bound, inhE0]; simp only [Pi.add_apply]; ring)
    have hx_deriv_meas : AEStronglyMeasurable (fun ξ : ℝ ↦
        (ξ * l m (Fin.castLE hDx 0) * Real.log (f m t x ξ)) •
          fderiv ℝ (fun y ↦ f m t y ξ) x) volume := by
      have heq : (fun ξ : ℝ ↦ (ξ * l m (Fin.castLE hDx 0) * Real.log (f m t x ξ)) •
          fderiv ℝ (fun y ↦ f m t y ξ) x) = fun ξ ↦
          (ξ * l m (Fin.castLE hDx 0) * Real.log (f m t x ξ) * inhDxCoeff m t x ξ) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext ξ v; rw [(inhF_fderiv_x m t x ξ).fderiv, smul_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      rw [heq]
      have hlog_c : Continuous (fun ξ ↦ Real.log (f m t x ξ)) :=
        (inhF_continuous m t x).log fun ξ ↦ (hpos m t x ξ ht).ne'
      exact ((((continuous_id.mul continuous_const).mul hlog_c).mul
        (inhDxCoeff_continuous m t x)).smul continuous_const).aestronglyMeasurable
    have hbound_le : ∀ᵐ ξ ∂volume, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        ‖(ξ * l m (Fin.castLE hDx 0) * Real.log (f m t y ξ)) •
          fderiv ℝ (fun z ↦ f m t z ξ) y‖ ≤ bound ξ := by
      refine Filter.Eventually.of_forall fun ξ y _ ↦ ?_
      have hl_bd : |l m (Fin.castLE hDx 0)| ≤ 1 := by
        fin_cases m <;> simp [l, inhDir]
      rw [(inhF_fderiv_x m t y ξ).fderiv, smul_smul, norm_smul, Real.norm_eq_abs]
      have hlog_y : |Real.log (f m t y ξ)| ≤ K + ξ ^ 2 / 2 := by
        dsimp only [K]; linarith [abs_log_inhF_le m (by linarith : (-1 / 2 : ℝ) ≤ t) y ξ]
      calc |ξ * l m (Fin.castLE hDx 0) * Real.log (f m t y ξ) * inhDxCoeff m t y ξ| *
            ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖
          ≤ (|ξ| * 1 * (K + ξ ^ 2 / 2) * (Real.exp (-t) * inhE0 ξ)) * 1 := by
            rw [abs_mul, abs_mul, abs_mul]
            exact mul_le_mul
              (mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left hl_bd (abs_nonneg _)) hlog_y (abs_nonneg _)
                  (mul_nonneg (abs_nonneg _) zero_le_one))
                (abs_inhDxCoeff_le m t y ξ) (abs_nonneg _) (by positivity))
              hp0_norm (norm_nonneg _) (by dsimp [inhE0]; positivity)
        _ = bound ξ := by
            dsimp only [bound]; rw [pow_one, ← sq_abs, pow_succ |ξ| 2]; ring
    have hdiff_y : ∀ᵐ ξ ∂volume, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        HasFDerivAt
          (fun z ↦ ξ * l m (Fin.castLE hDx 0) * (f m t z ξ * Real.log (f m t z ξ) - f m t z ξ))
          ((ξ * l m (Fin.castLE hDx 0) * Real.log (f m t y ξ)) •
            fderiv ℝ (fun z ↦ f m t z ξ) y) y := by
      refine Filter.Eventually.of_forall fun ξ y _ ↦ ?_
      have hg := (inhF_fderiv_x m t y ξ).differentiableAt.hasFDerivAt
      have hlog := (Real.hasDerivAt_mul_log (hpos m t y ξ ht).ne').comp_hasFDerivAt y hg
      have hfd_ml : HasFDerivAt (fun z ↦ f m t z ξ * Real.log (f m t z ξ) - f m t z ξ)
          (Real.log (f m t y ξ) • fderiv ℝ (fun z ↦ f m t z ξ) y) y := by
        refine (hlog.sub hg).congr_fderiv ?_
        ext v; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
      refine (hfd_ml.const_mul (ξ * l m (Fin.castLE hDx 0))).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have hG'_int : Integrable (fun ξ ↦
        (ξ * l m (Fin.castLE hDx 0) * Real.log (f m t x ξ)) • fderiv ℝ (fun y ↦ f m t y ξ) x) :=
      hbound_int.mono' hx_deriv_meas (hbound_le.mono fun ξ hξ ↦ hξ x (Set.mem_univ x))
    refine ⟨hG'_int, hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦ ((continuous_id.mul continuous_const).mul
        (((inhF_continuous m t y).mul ((inhF_continuous m t y).log fun ξ ↦
          (hpos m t y ξ ht).ne')).sub (inhF_continuous m t y))).aestronglyMeasurable)
      (hf_ent_flux m ht x 0) hx_deriv_meas hbound_le hbound_int hdiff_y⟩
  have hflux_nz :
      fderiv ℝ (fun y ↦ dvdmEntropyFlux hDx l (fun m ξ ↦ f m 0 y ξ) 0)
          (EuclideanSpace.single 0 (Real.pi / 4)) (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.pi / 4)
    have hsum_fd :
        HasFDerivAt (fun y ↦ dvdmEntropyFlux hDx l (fun m ξ ↦ f m 0 y ξ) 0)
          (∑ m : Fin 3, ∫ ξ : ℝ,
            (ξ * l m (Fin.castLE hDx 0) * Real.log (f m 0 x0 ξ)) •
              fderiv ℝ (fun y ↦ f m 0 y ξ) x0) x0 := by
      simp only [dvdmEntropyFlux_apply]
      exact HasFDerivAt.fun_sum fun m _ ↦ (h_flux_fderiv_m 0 le_rfl x0 m).2
    let e_eval : (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 (1 : ℝ))
    have hev_eq :
        fderiv ℝ (fun y ↦ dvdmEntropyFlux hDx l (fun m ξ ↦ f m 0 y ξ) 0) x0
            (EuclideanSpace.single 0 (1 : ℝ)) =
          ∑ m : Fin 3, ∫ ξ : ℝ,
            ξ * l m (Fin.castLE hDx 0) * Real.log (f m 0 x0 ξ) *
              (fderiv ℝ (fun y ↦ f m 0 y ξ) x0 (EuclideanSpace.single 0 (1 : ℝ))) := by
      rw [hsum_fd.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcomm := e_eval.integral_comp_comm (h_flux_fderiv_m 0 le_rfl x0 m).1
      change e_eval (∫ ξ : ℝ, (ξ * l m (Fin.castLE hDx 0) * Real.log (f m 0 x0 ξ)) •
          fderiv ℝ (fun y ↦ f m 0 y ξ) x0) = _
      rw [← hcomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      change ((ξ * l m (Fin.castLE hDx 0) * Real.log (f m 0 x0 ξ)) •
          fderiv ℝ (fun y ↦ f m 0 y ξ) x0) (EuclideanSpace.single 0 (1 : ℝ)) = _
      simp only [smul_apply, smul_eq_mul, mul_assoc]
    rw [hev_eq, Fin.sum_univ_three]
    let s : ℝ := Real.sqrt 2 / 2
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hx0_coord : x0 0 = Real.pi / 4 := by simp [x0]
    have hsin_x0 : Real.sin (x0 0) = s := by rw [hx0_coord, Real.sin_pi_div_four]
    have hcos_x0 : Real.cos (x0 0) = s := by rw [hx0_coord, Real.cos_pi_div_four]
    let g0 : ℝ → ℝ := fun ξ ↦
      ξ * (s * inhG ξ) * Real.log (inhE0 ξ + s * inhG ξ)
    let g1 : ℝ → ℝ := fun ξ ↦
      -(ξ * (s * inhG ξ) * Real.log (inhE0 ξ - s * inhG ξ))
    have ht0_pt : (fun ξ : ℝ ↦ ξ * l 0 (Fin.castLE hDx 0) * Real.log (f 0 0 x0 ξ) *
        (fderiv ℝ (fun y ↦ f 0 0 y ξ) x0 (EuclideanSpace.single 0 (1 : ℝ)))) = g0 := by
      ext ξ
      have hf0 : f 0 0 x0 ξ = inhE0 ξ + s * inhG ξ := by
        simp [f, inhF, hsin_x0]
      have hl0 : l 0 (Fin.castLE hDx 0) = 1 := by simp [l, inhDir]
      rw [hf0, hl0, (inhF_fderiv_x 0 0 x0 ξ).fderiv, smul_apply, smul_eq_mul,
        PiLp.proj_apply, PiLp.single_apply]
      simp [inhDxCoeff, hcos_x0, g0]; ring
    have ht1_int_eq : (∫ ξ : ℝ, ξ * l 1 (Fin.castLE hDx 0) * Real.log (f 1 0 x0 ξ) *
        (fderiv ℝ (fun y ↦ f 1 0 y ξ) x0 (EuclideanSpace.single 0 (1 : ℝ)))) =
        ∫ ξ : ℝ, g1 ξ := by
      have ht1_pt : (fun ξ : ℝ ↦ ξ * l 1 (Fin.castLE hDx 0) * Real.log (f 1 0 x0 ξ) *
          (fderiv ℝ (fun y ↦ f 1 0 y ξ) x0 (EuclideanSpace.single 0 (1 : ℝ)))) =
          fun ξ ↦ g1 (-ξ) := by
        ext ξ
        have hf1 : f 1 0 x0 ξ = inhE0 (-ξ) - s * inhG (-ξ) := by
          simp [f, inhF, inhE0, hsin_x0]
        have hl1 : l 1 (Fin.castLE hDx 0) = -1 := by simp [l, inhDir]
        rw [hf1, hl1, (inhF_fderiv_x 1 0 x0 ξ).fderiv, smul_apply, smul_eq_mul,
          PiLp.proj_apply, PiLp.single_apply]
        simp [inhDxCoeff, hcos_x0, g1]; ring
      rw [ht1_pt, integral_neg_eq_self g1]
    have ht2 : ∫ ξ : ℝ, ξ * l 2 (Fin.castLE hDx 0) * Real.log (f 2 0 x0 ξ) *
        (fderiv ℝ (fun y ↦ f 2 0 y ξ) x0 (EuclideanSpace.single 0 (1 : ℝ))) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hfd2 : fderiv ℝ (fun y ↦ f 2 0 y ξ) x0 =
          inhDxCoeff 2 0 x0 ξ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
        (inhF_fderiv_x 2 0 x0 ξ).fderiv
      dsimp only; rw [hfd2]; simp [inhDxCoeff]
    have hg0_int : Integrable g0 := by
      have heq0 : g0 = fun ξ ↦ ξ * l 0 (Fin.castLE hDx 0) * Real.log (f 0 0 x0 ξ) *
          (fderiv ℝ (fun y ↦ f 0 0 y ξ) x0 (EuclideanSpace.single 0 (1 : ℝ))) := ht0_pt.symm
      rw [heq0]
      exact (e_eval.integrable_comp (h_flux_fderiv_m 0 le_rfl x0 0).1).congr
        (Filter.Eventually.of_forall fun ξ ↦ by
          change ((ξ * l 0 (Fin.castLE hDx 0) * Real.log (f 0 0 x0 ξ)) •
              fderiv ℝ (fun y ↦ f 0 0 y ξ) x0) (EuclideanSpace.single 0 (1 : ℝ)) = _
          simp only [smul_apply, smul_eq_mul, mul_assoc])
    have hg1_int : Integrable g1 := by
      have hg1_neg : Integrable (fun ξ ↦ g1 (-ξ)) := by
        refine (e_eval.integrable_comp (h_flux_fderiv_m 0 le_rfl x0 1).1).congr
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        change ((ξ * l 1 (Fin.castLE hDx 0) * Real.log (f 1 0 x0 ξ)) •
            fderiv ℝ (fun y ↦ f 1 0 y ξ) x0) (EuclideanSpace.single 0 (1 : ℝ)) = g1 (-ξ)
        have hf1 : f 1 0 x0 ξ = inhE0 (-ξ) - s * inhG (-ξ) := by
          simp [f, inhF, inhE0, hsin_x0]
        have hl1 : l 1 (Fin.castLE hDx 0) = -1 := by simp [l, inhDir]
        rw [smul_apply, smul_eq_mul, mul_assoc, mul_assoc, hf1, hl1,
          (inhF_fderiv_x 1 0 x0 ξ).fderiv, smul_apply, smul_eq_mul, PiLp.proj_apply,
          PiLp.single_apply]
        simp [inhDxCoeff, hcos_x0, g1]; ring
      simpa using hg1_neg.comp_neg
    let integrand : ℝ → ℝ := fun ξ ↦
      ξ * (s * inhG ξ) *
        (Real.log (inhE0 ξ + s * inhG ξ) - Real.log (inhE0 ξ - s * inhG ξ))
    have hsum_int : (∫ ξ : ℝ, g0 ξ) + (∫ ξ : ℝ, g1 ξ) = ∫ ξ : ℝ, integrand ξ := by
      rw [← integral_add hg0_int hg1_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [g0, g1, integrand]; ring
    have hint_all : Integrable integrand := by
      refine (hg0_int.add hg1_int).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [Pi.add_apply, g0, g1, integrand]; ring
    have hsum_pos : 0 < ∫ ξ : ℝ, integrand ξ := by
      have hsymm : (∫ ξ : ℝ, integrand ξ) =
          ∫ ξ in Set.Ioi (0 : ℝ), (integrand ξ + integrand (-ξ)) := by
        have hsp := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_all
        have hneg_part : (∫ ξ in Set.Iic (0 : ℝ), integrand ξ) =
            ∫ ξ in Set.Ioi (0 : ℝ), integrand (-ξ) := by
          have hcomp := integral_comp_neg_Ioi (0 : ℝ) integrand
          rw [neg_zero] at hcomp
          exact hcomp.symm
        rw [Set.compl_Ioi, hneg_part] at hsp
        rw [← hsp, integral_add hint_all.integrableOn hint_all.comp_neg.integrableOn]
      rw [hsymm]
      have hs_lt_one : s < 1 := by
        have hsq : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
        dsimp [s]; linarith
      have hG_gt_neg : ∀ {ξ : ℝ}, 0 < ξ → inhG (-ξ) < inhG ξ := fun {ξ} hξ ↦ by
        dsimp only [inhG]
        have hex : Real.exp (-((-ξ - 1) ^ 2 + (-ξ) ^ 2 / 2)) <
            Real.exp (-((ξ - 1) ^ 2 + ξ ^ 2 / 2)) :=
          Real.exp_lt_exp.mpr (by linarith)
        linarith
      have hsG_lt_E0 : ∀ ξ : ℝ, s * inhG ξ < inhE0 ξ := fun ξ ↦ by
        have hE0_pos : 0 < inhE0 ξ := by dsimp [inhE0]; positivity
        calc s * inhG ξ ≤ 1 * ((1 / 4 : ℝ) * inhE0 ξ) :=
              mul_le_mul hs_lt_one.le (inhG_le_quarter_E0 ξ) (inhG_pos ξ).le zero_le_one
          _ < inhE0 ξ := by linarith
      have hL_pos_and_mono : ∀ {ξ : ℝ}, 0 < ξ →
          0 < Real.log (inhE0 (-ξ) + s * inhG (-ξ)) - Real.log (inhE0 (-ξ) - s * inhG (-ξ)) ∧
          Real.log (inhE0 (-ξ) + s * inhG (-ξ)) - Real.log (inhE0 (-ξ) - s * inhG (-ξ)) <
            Real.log (inhE0 ξ + s * inhG ξ) - Real.log (inhE0 ξ - s * inhG ξ) := fun {ξ} hξ ↦ by
        have hE_eq : inhE0 (-ξ) = inhE0 ξ := by simp [inhE0]
        have hE_pos : 0 < inhE0 ξ := by dsimp [inhE0]; positivity
        have hG_n : 0 < inhG (-ξ) := inhG_pos (-ξ)
        have hG_p : 0 < inhG ξ := inhG_pos ξ
        have hGn_lt : inhG (-ξ) < inhG ξ := hG_gt_neg hξ
        have hsub_n : 0 < inhE0 ξ - s * inhG (-ξ) := by linarith [hsG_lt_E0 (-ξ), hE_eq]
        have hsub_p : 0 < inhE0 ξ - s * inhG ξ := sub_pos.mpr (hsG_lt_E0 ξ)
        have hadd_n : inhE0 ξ - s * inhG (-ξ) < inhE0 ξ + s * inhG (-ξ) := by
          linarith [mul_pos hs_pos hG_n]
        have hadd_lt : inhE0 ξ + s * inhG (-ξ) < inhE0 ξ + s * inhG ξ := by
          linarith [mul_lt_mul_of_pos_left hGn_lt hs_pos]
        have hsub_lt : inhE0 ξ - s * inhG ξ < inhE0 ξ - s * inhG (-ξ) := by
          linarith [mul_lt_mul_of_pos_left hGn_lt hs_pos]
        rw [hE_eq]
        refine ⟨sub_pos.mpr (Real.log_lt_log hsub_n hadd_n), ?_⟩
        exact sub_lt_sub (Real.log_lt_log (by positivity) hadd_lt)
          (Real.log_lt_log hsub_p hsub_lt)
      have hpos_on : ∀ ξ ∈ Set.Ioi (0 : ℝ), 0 < integrand ξ + integrand (-ξ) := fun ξ hξ ↦ by
        have hξ_pos : 0 < ξ := hξ
        obtain ⟨hLn_pos, hL_lt⟩ := hL_pos_and_mono hξ_pos
        have hG_lt : inhG (-ξ) < inhG ξ := hG_gt_neg hξ_pos
        have hprod_lt : inhG (-ξ) *
            (Real.log (inhE0 (-ξ) + s * inhG (-ξ)) - Real.log (inhE0 (-ξ) - s * inhG (-ξ))) <
            inhG ξ * (Real.log (inhE0 ξ + s * inhG ξ) - Real.log (inhE0 ξ - s * inhG ξ)) :=
          calc inhG (-ξ) *
                (Real.log (inhE0 (-ξ) + s * inhG (-ξ)) - Real.log (inhE0 (-ξ) - s * inhG (-ξ)))
              < inhG ξ *
                (Real.log (inhE0 (-ξ) + s * inhG (-ξ)) - Real.log (inhE0 (-ξ) - s * inhG (-ξ))) :=
                mul_lt_mul_of_pos_right hG_lt hLn_pos
            _ < inhG ξ * (Real.log (inhE0 ξ + s * inhG ξ) - Real.log (inhE0 ξ - s * inhG ξ)) :=
                mul_lt_mul_of_pos_left hL_lt (inhG_pos ξ)
        have h_simp : integrand ξ + integrand (-ξ) =
            ξ * s * (inhG ξ * (Real.log (inhE0 ξ + s * inhG ξ) - Real.log (inhE0 ξ - s * inhG ξ)) -
              inhG (-ξ) * (Real.log (inhE0 (-ξ) + s * inhG (-ξ)) -
                Real.log (inhE0 (-ξ) - s * inhG (-ξ)))) := by
          dsimp only [integrand]; ring
        rw [h_simp]; exact mul_pos (mul_pos hξ_pos hs_pos) (sub_pos.mpr hprod_lt)
      have hint_oi : IntegrableOn (fun ξ ↦ integrand ξ + integrand (-ξ)) (Set.Ioi (0 : ℝ)) :=
        hint_all.integrableOn.add hint_all.comp_neg.integrableOn
      have hnn : ∀ᵐ ξ ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ integrand ξ + integrand (-ξ) := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun ξ hξ ↦ (hpos_on ξ hξ).le
      exact (setIntegral_pos_iff_support_of_nonneg_ae hnn hint_oi).mpr (by
        have hsub : Set.Ioi (0 : ℝ) ⊆
            Function.support (fun ξ ↦ integrand ξ + integrand (-ξ)) ∩ Set.Ioi (0 : ℝ) :=
          fun ξ hξ ↦ ⟨(hpos_on ξ hξ).ne', hξ⟩
        exact lt_of_lt_of_le (by simp) (measure_mono hsub))
    rw [ht0_pt, ht1_int_eq, ht2, add_zero, hsum_int]
    exact hsum_pos.ne'
  have hH_thm : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)), 0 ≤ t →
      deriv (fun s ↦ dvdmEntropy (fun m ξ ↦ f m s x ξ)) t +
        ∑ i : Fin 1, fderiv ℝ (fun y ↦ dvdmEntropyFlux hDx l (fun m ξ ↦ f m t y ξ) i) x
          (EuclideanSpace.single i (1 : ℝ)) ≤ 0 := by
    intro t x ht
    let st : Set ℝ := Metric.ball t (1 / 2)
    have hst_mem : st ∈ 𝓝 t := Metric.ball_mem_nhds t (by norm_num)
    let M : ℝ := Real.exp (|t| + 1)
    have hst_ge : ∀ s ∈ st, -1 / 2 ≤ s := fun s hs ↦ by
      have hdist : |s - t| < 1 / 2 := by simpa [st, Metric.mem_ball, Real.dist_eq] using hs
      linarith [abs_lt.mp hdist]
    have hst_pos : ∀ (m : Fin 3) (s : ℝ) (ξ : ℝ), s ∈ st → 0 < f m s x ξ :=
      fun m s ξ hs ↦ inhF_pos_of_ge m (hst_ge s hs) x ξ
    have ht_meas : ∀ m : Fin 3, ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun ξ ↦ f m s x ξ * Real.log (f m s x ξ) - f m s x ξ) volume := by
      intro m
      filter_upwards [hst_mem] with s hs
      exact (((inhF_continuous m s x).mul ((inhF_continuous m s x).log fun ξ ↦
        (hst_pos m s ξ hs).ne')).sub (inhF_continuous m s x)).aestronglyMeasurable
    have ht_deriv_meas : ∀ m : Fin 3,
        AEStronglyMeasurable
          (fun ξ ↦ Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t) volume := fun m ↦ by
      have heq : (fun ξ ↦ Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t) =
          fun ξ ↦ Real.log (f m t x ξ) * inhDt m t x ξ :=
        funext fun ξ ↦ by rw [(inhF_deriv_t m t x ξ).deriv]
      rw [heq]
      exact (((inhF_continuous m t x).log fun ξ ↦ (hpos m t x ξ ht).ne').mul
        (inhDt_continuous m t x)).aestronglyMeasurable
    have ht_bound : ∀ m : Fin 3, ∃ bound : ℝ → ℝ, Integrable bound ∧
        ∀ᵐ ξ ∂volume, ∀ s ∈ st,
          ‖Real.log (f m s x ξ) * deriv (fun r ↦ f m r x ξ) s‖ ≤ bound ξ := fun m ↦ by
      let bound : ℝ → ℝ := fun ξ ↦
        M * ((K * (|ξ| ^ 0 + |ξ| ^ 1) + (1 / 2 : ℝ) * (|ξ| ^ 2 + |ξ| ^ 3)) * inhE0 ξ)
      have hbound_int : Integrable bound := by
        have hsum : Integrable (fun ξ ↦
            M * (K * (|ξ| ^ 0 * Real.exp (-(ξ ^ 2 / 2)) + |ξ| ^ 1 * Real.exp (-(ξ ^ 2 / 2))) +
              (1 / 2 : ℝ) * (|ξ| ^ 2 * Real.exp (-(ξ ^ 2 / 2)) +
                |ξ| ^ 3 * Real.exp (-(ξ ^ 2 / 2))))) :=
          ((((integrable_abs_pow_mul_exp_neg_half 0).add
            (integrable_abs_pow_mul_exp_neg_half 1)).const_mul K).add
            (((integrable_abs_pow_mul_exp_neg_half 2).add
            (integrable_abs_pow_mul_exp_neg_half 3)).const_mul (1 / 2 : ℝ))).const_mul M
        refine hsum.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [bound, inhE0]; ring
      refine ⟨bound, hbound_int, Filter.Eventually.of_forall fun ξ s hs ↦ ?_⟩
      have hs_exp : Real.exp (-s) ≤ M := Real.exp_le_exp.mpr (by
        have hdist : |s - t| < 1 / 2 := by simpa [st, Metric.mem_ball, Real.dist_eq] using hs
        linarith [neg_abs_le s, abs_sub_abs_le_abs_sub s t])
      have hlog_st : |Real.log (f m s x ξ)| ≤ K + ξ ^ 2 / 2 := by
        dsimp only [K]; linarith [abs_log_inhF_le m (hst_ge s hs) x ξ]
      rw [(inhF_deriv_t m s x ξ).deriv, Real.norm_eq_abs, abs_mul]
      calc |Real.log (f m s x ξ)| * |inhDt m s x ξ|
          ≤ (K + ξ ^ 2 / 2) * (M * (1 + |ξ|) * inhE0 ξ) :=
            mul_le_mul hlog_st (abs_inhDt_le m hs_exp x ξ) (abs_nonneg _)
              (by positivity)
        _ = bound ξ := by
            dsimp only [bound]; rw [pow_zero, pow_one, ← sq_abs, pow_succ |ξ| 2]; ring
    exact dvdmBgk_hTheorem hsol ht x (fun m ξ ↦ hpos m t x ξ ht) hst_mem
      (fun m ↦ hf_ent m ht x) ht_meas ht_deriv_meas ht_bound
      (fun m ↦ Filter.Eventually.of_forall fun ξ s hs ↦ hst_pos m s ξ hs)
      (fun m ↦ Filter.Eventually.of_forall fun ξ s _ ↦ (inhF_deriv_t m s x ξ).differentiableAt)
      Filter.univ_mem
      (fun m i ↦ hf_ent_flux m ht x i)
      (fun i m ↦ Filter.Eventually.of_forall fun y ↦ by
        fin_cases i
        exact ((continuous_id.mul continuous_const).mul (((inhF_continuous m t y).mul
          ((inhF_continuous m t y).log fun ξ ↦ (hpos m t y ξ ht).ne')).sub
            (inhF_continuous m t y))).aestronglyMeasurable)
      (fun i m ↦ by fin_cases i; exact (h_flux_fderiv_m t ht x m).1.aestronglyMeasurable)
      (fun i m ↦ by
        fin_cases i
        refine ⟨fun ξ ↦ Real.exp (-t) * (K * |ξ| ^ 1 + (1 / 2 : ℝ) * |ξ| ^ 3) * inhE0 ξ, ?_, ?_⟩
        · exact (((integrable_abs_pow_mul_exp_neg_half 1).const_mul K).add
            ((integrable_abs_pow_mul_exp_neg_half 3).const_mul (1 / 2 : ℝ))).const_mul
              (Real.exp (-t)) |>.congr (Filter.Eventually.of_forall fun ξ ↦ by
                dsimp [inhE0]; ring)
        · refine Filter.Eventually.of_forall fun ξ y _ ↦ ?_
          have hl_bd : |l m (Fin.castLE hDx 0)| ≤ 1 := by
            fin_cases m <;> simp [l, inhDir]
          have hp0_norm :
              ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
                EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
              simpa using PiLp.norm_apply_le v 0
          have hfd_y : fderiv ℝ (fun z ↦ f m t z ξ) y =
              inhDxCoeff m t y ξ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
            (inhF_fderiv_x m t y ξ).fderiv
          dsimp only; rw [hfd_y, smul_smul, norm_smul, Real.norm_eq_abs]
          have hlog_y : |Real.log (f m t y ξ)| ≤ K + ξ ^ 2 / 2 := by
            dsimp only [K]; linarith [abs_log_inhF_le m (by linarith : (-1 / 2 : ℝ) ≤ t) y ξ]
          calc |ξ * l m (Fin.castLE hDx 0) * Real.log (f m t y ξ) * inhDxCoeff m t y ξ| *
                ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
                  EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖
              ≤ (|ξ| * 1 * (K + ξ ^ 2 / 2) * (Real.exp (-t) * inhE0 ξ)) * 1 := by
                rw [abs_mul, abs_mul, abs_mul]
                exact mul_le_mul
                  (mul_le_mul
                    (mul_le_mul (mul_le_mul_of_nonneg_left hl_bd (abs_nonneg _)) hlog_y
                      (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one))
                    (abs_inhDxCoeff_le m t y ξ) (abs_nonneg _) (by positivity))
                  hp0_norm (norm_nonneg _) (by dsimp [inhE0]; positivity)
            _ = Real.exp (-t) * (K * |ξ| ^ 1 + (1 / 2 : ℝ) * |ξ| ^ 3) * inhE0 ξ := by
                rw [pow_one, ← sq_abs, pow_succ |ξ| 2]; ring)
      (fun m ↦ Filter.Eventually.of_forall fun ξ y _ ↦ hpos m t y ξ ht)
      (fun m ↦ Filter.Eventually.of_forall fun ξ y _ ↦ (inhF_fderiv_x m t y ξ).differentiableAt)
  exact ⟨l, f, α, isDvdmDirectionSet_inhDir, hsol, hpos, hf_nz, hflux_nz, hconsv, hH_thm⟩

end Papers.arxiv_2206_00572
