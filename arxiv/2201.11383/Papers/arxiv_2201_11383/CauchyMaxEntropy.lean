module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yen-Chi Lee, Min-Hsiu Hsieh, "On the Capacity of Zero-Drift First Arrival Position Channels in
   Diffusive Molecular Communication", arXiv:2201.11383 (v1), https://arxiv.org/abs/2201.11383,
   DOI: https://doi.org/10.1109/ICC51166.2024.10622901. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.MultivariateT.Basic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Papers.arxiv_2201_11383.CauchyMoments
import Papers.arxiv_2201_11383.MultivariateCauchy
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.MultivariateT.PDF

/-!
# Differential Entropies and Maximum-Entropy Characterizations of Cauchy Laws

Formalization of the closed-form differential entropies and maximum-entropy characterizations
(with equality rigidity) for univariate, $p$-variate, and isotropic bivariate Cauchy
distributions, together with the counterexample to the unscaled logarithmic constraint for
`k ≠ 1`, from Yen-Chi Lee and Min-Hsiu Hsieh, *On the Capacity of Zero-Drift First Arrival
Position Channels in Diffusive Molecular Communication* (`arXiv:2201.11383v1`,
<https://arxiv.org/abs/2201.11383>).

## Main declarations

* `Papers.arxiv_2201_11383.cauchyEntropyConst`,
  `Papers.arxiv_2201_11383.cauchyEntropyConst_one`,
  `Papers.arxiv_2201_11383.cauchyEntropyConst_two`,
  `Papers.arxiv_2201_11383.diffEntropy_cauchyMeasure`,
  `Papers.arxiv_2201_11383.relDiffEntropy_multivariateCauchy`,
  `Papers.arxiv_2201_11383.relDiffEntropy_bivariateIsoCauchy`: dimension-dependent Cauchy
  entropy constant `Φ(p)` and closed-form differential entropies `log (4 π γ)`,
  `(1 / 2) log (det S) + Φ(p)`, and `log (2 π e³ k²)`.
* `Papers.arxiv_2201_11383.diffEntropy_le_of_integral_log_eq`,
  `Papers.arxiv_2201_11383.diffEntropy_eq_iff_cauchyMeasure`,
  `Papers.arxiv_2201_11383.relDiffEntropy_le_of_integral_log_quad_eq`,
  `Papers.arxiv_2201_11383.relDiffEntropy_eq_iff_multivariateCauchy`,
  `Papers.arxiv_2201_11383.relDiffEntropy_le_of_integral_log_norm_sq_eq`,
  `Papers.arxiv_2201_11383.relDiffEntropy_eq_iff_bivariateIsoCauchy`: maximum-entropy
  inequalities and uniqueness characterizations under logarithmic moment constraints.
* `Papers.arxiv_2201_11383.exists_not_diffEntropy_le_of_integral_log_one_add_sq_eq`:
  counterexample showing `Cauchy(0, k)` does not maximize differential entropy under the unscaled
  constraint `𝔼_μ[log (1 + X²)] = 2 log (1 + k)` when `k ≠ 1`.

## Source correspondence

`arXiv:2201.11383v1`:

* Section IV-B (`section-MR-B.tex`, Eqs. `(9)`–`(10)`, lines 4–13):
  `diffEntropy_le_of_integral_log_eq`, `diffEntropy_eq_iff_cauchyMeasure`, and
  `exists_not_diffEntropy_le_of_integral_log_one_add_sq_eq`.
* Section IV-C (`section-MR-C.tex`, Eq. `(15)`, lines 8–13):
  `relDiffEntropy_le_of_integral_log_norm_sq_eq` and `relDiffEntropy_eq_iff_bivariateIsoCauchy`.
* Appendix A (`Appendix-A.tex`, ): `cauchyEntropyConst`,
  `cauchyEntropyConst_def`, `cauchyEntropyConst_one`, `cauchyEntropyConst_two`,
  `diffEntropy_cauchyMeasure`, `relDiffEntropy_multivariateCauchy`,
  `relDiffEntropy_bivariateIsoCauchy`, `relDiffEntropy_le_of_integral_log_quad_eq`, and
  `relDiffEntropy_eq_iff_multivariateCauchy`.

## Formalization Notes

* Section IV-B (`section-MR-B.tex`, Eqs. `(9)`–`(10)`, lines 4–13): the source states that
  `𝔼_X[log (1 + (X / k)²)] = 2 log 2` is equivalent to `𝔼_X[log (1 + X²)] = 2 log (1 + k)` and
  that `Cauchy(0, k)` maximizes differential entropy under either constraint. While `Cauchy(0, k)`
  satisfies both equations (`integral_log_one_add_sq_cauchyMeasure_unscaled`), the uniform
  distribution on `[-1/2, 1/2]` satisfies the unscaled equation for a positive `k < 1 / 23` while
  having differential entropy `0 > log (4 π k)`
  (`exists_not_diffEntropy_le_of_integral_log_one_add_sq_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_11383

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

private lemma posDef_smul_one_fin2_ent {γ : ℝ} (hγ : 0 < γ) :
    (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hγ)

private lemma det_smul_one_fin2 (γ : ℝ) :
    (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = γ ^ 4 := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  ring

private lemma inner_inv_smul_one_fin2_ent {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin x⟫ = ‖γ⁻¹ • x‖ ^ 2 := by
  have hinv : (γ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (γ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hγ).ne', one_smul]
  rw [hinv, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hγ, mul_pow, inv_pow]

private lemma aestronglyMeasurable_log_comp_ent {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun x ↦ Real.log (f x)) μ :=
  (Real.measurable_log.comp hf).aestronglyMeasurable

private lemma digamma_one_sub_digamma_one_half_ent :
    Real.digamma 1 - Real.digamma (1 / 2) = 2 * Real.log 2 := by
  rw [Real.digamma_sub_digamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one]
  have hint_orig :=
    Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      (Real.exp (-(1 / 2) * t) - Real.exp (-1 * t)) / (1 - Real.exp (-t)) =
        Real.exp (-t / 2) / (1 + Real.exp (-t / 2)) := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    set x : ℝ := Real.exp (-t / 2)
    have hx_lt : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    have hne2 : 1 + x ≠ 0 := by positivity
    have hhalf : Real.exp (-(1 / 2) * t) = x := by dsimp only [x]; congr 1; ring
    have h1' : Real.exp (-1 * t) = x * x := by
      dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
    have h2' : Real.exp (-t) = x * x := by
      dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
    rw [hhalf, h1', h2', show 1 - x * x = (1 - x) * (1 + x) by ring]
    field_simp [hne1, hne2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_deriv : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / 2) / (1 + Real.exp (-t / 2)))
      (Ioi 0) :=
    hint_orig.congr_fun hcongr measurableSet_Ioi
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2)))
        (Real.exp (-t / 2) / (1 + Real.exp (-t / 2))) t := by
    intro t _
    have h1' : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
      convert (hasDerivAt_id' t).neg.div_const (2 : ℝ) using 1; ring
    have h2' : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s / 2))
        (Real.exp (-t / 2) * (-(1 / 2))) t := by
      simpa using (h1'.exp.const_add (1 : ℝ))
    have hpos : 0 < 1 + Real.exp (-t / 2) := by positivity
    convert (h2'.log hpos.ne').const_mul (-2 : ℝ) using 1; ring
  have hcont_zero :
      ContinuousWithinAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) (Ici 0) 0 := by
    have hc : Continuous (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) :=
      continuous_const.mul (Continuous.log (by fun_prop) fun s ↦ by positivity)
    exact hc.continuousAt.continuousWithinAt
  have htendsto_top :
      Tendsto (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ -s / 2) atTop atBot := by
      have hhalf : Tendsto (fun s : ℝ ↦ s * (1 / 2 : ℝ)) atTop atTop :=
        Tendsto.atTop_mul_const (by norm_num) tendsto_id
      refine (tendsto_neg_atTop_atBot.comp hhalf).congr fun s ↦ ?_
      dsimp only [Function.comp_apply]; ring
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 + Real.exp (-s / 2))) atTop (𝓝 0) := by
      have h' := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using hexp.const_add (1 : ℝ))
      simpa [Function.comp_def, Real.log_one] using h'
    simpa using hlog.const_mul (-2 : ℝ)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_zero hderiv hint_deriv htendsto_top
  have hval0 : -2 * Real.log (1 + Real.exp (-(0 : ℝ) / 2)) = -2 * Real.log 2 := by norm_num
  linarith

private lemma digamma_three_halves_sub_digamma_one_half_ent :
    Real.digamma (3 / 2) - Real.digamma (1 / 2) = 2 := by
  have hreg : ∀ m : ℕ, (1 / 2 : ℝ) ≠ -(m : ℝ) := by
    intro m; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.digamma_apply_add_one hreg]
  ring

/-! ### Differential entropies of univariate and multivariate Cauchy distributions -/

/-- Dimension-dependent entropy constant `Φ(p)` of a $p$-variate Cauchy distribution. -/
def cauchyEntropyConst (p : ℕ) : ℝ :=
  Real.log (Real.pi ^ ((p : ℝ) / 2) / Real.Gamma ((p : ℝ) / 2) *
    ProbabilityTheory.beta ((p : ℝ) / 2) (1 / 2)) +
    ((1 + (p : ℝ)) / 2) * (Real.digamma ((1 + (p : ℝ)) / 2) - Real.digamma (1 / 2))

/-- Definitional unfolding of `cauchyEntropyConst`. -/
theorem cauchyEntropyConst_def (p : ℕ) :
    cauchyEntropyConst p =
      Real.log (Real.pi ^ ((p : ℝ) / 2) / Real.Gamma ((p : ℝ) / 2) *
        ProbabilityTheory.beta ((p : ℝ) / 2) (1 / 2)) +
        ((1 + (p : ℝ)) / 2) * (Real.digamma ((1 + (p : ℝ)) / 2) - Real.digamma (1 / 2)) := by
  unfold cauchyEntropyConst
  rfl

private lemma cauchy_norm_const_inv {p : ℝ} (hp : 0 < p) {D : ℝ} (hD : 0 < D) :
    (Real.Gamma ((1 + p) / 2) /
      (Real.Gamma (1 / 2) * Real.pi ^ (p / 2) * √D))⁻¹ =
      √D * (Real.pi ^ (p / 2) / Real.Gamma (p / 2) * ProbabilityTheory.beta (p / 2) (1 / 2)) := by
  have h1p : 0 < 1 + p := by linarith
  have hGp : Real.Gamma (p / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hp)).ne'
  have hG12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGsum : Real.Gamma ((1 + p) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [ProbabilityTheory.beta, show p / 2 + 1 / 2 = (1 + p) / 2 by ring]
  field_simp [hGp, hG12, hGsum]

/-- Evaluation of the dimension constant `Φ(1) = log (4 π)`. -/
theorem cauchyEntropyConst_one : cauchyEntropyConst 1 = Real.log (4 * Real.pi) := by
  dsimp only [cauchyEntropyConst]
  simp only [Nat.cast_one]
  have hpi_sqrt : Real.pi ^ ((1 : ℝ) / 2) = √Real.pi := (Real.sqrt_eq_rpow Real.pi).symm
  have hbeta : ProbabilityTheory.beta ((1 : ℝ) / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  rw [hpi_sqrt, Real.Gamma_one_half_eq, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne',
    one_mul, hbeta, show (1 + (1 : ℝ)) / 2 = 1 by norm_num, digamma_one_sub_digamma_one_half_ent,
    show (4 : ℝ) * Real.pi = Real.pi * 2 ^ 2 by ring,
    Real.log_mul Real.pi_ne_zero (by positivity), Real.log_pow]
  ring

/-- Evaluation of the dimension constant `Φ(2) = log (2 π e³)`. -/
theorem cauchyEntropyConst_two :
    cauchyEntropyConst 2 = Real.log (2 * Real.pi * Real.exp 3) := by
  dsimp only [cauchyEntropyConst]
  simp only [Nat.cast_ofNat]
  rw [div_self two_ne_zero, Real.rpow_one, Real.Gamma_one, div_one,
    ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 1 / 2), one_div_one_div,
    show (1 + (2 : ℝ)) / 2 = 3 / 2 by norm_num, digamma_three_halves_sub_digamma_one_half_ent,
    Real.log_mul (by positivity) (Real.exp_pos 3).ne', Real.log_mul two_ne_zero Real.pi_ne_zero,
    Real.log_mul Real.pi_ne_zero two_ne_zero, Real.log_exp]
  ring

private lemma bivIso_entropy_const {k : ℝ} (hk : 0 < k) :
    (1 / 2 * Real.log (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det +
      cauchyEntropyConst (Fintype.card (Fin 2))) =
      Real.log (2 * Real.pi * Real.exp 3 * k ^ 2) := by
  rw [det_smul_one_fin2 k, Fintype.card_fin, cauchyEntropyConst_two,
    Real.log_mul (by positivity) (pow_pos hk 2).ne',
    show k ^ 4 = (k ^ 2) ^ 2 by ring, Real.log_pow, Real.log_pow]
  ring

/-! ### Maximum-entropy characterizations and equality rigidity -/

private lemma relDiffEntropy_eq_sub_klDiv_of_log_density {X : Type*} [MeasurableSpace X]
    {m μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : X → ℝ} {c Z : ℝ} (hZ : 0 < Z)
    (hν : ν = m.withDensity fun x ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-c * g x)))
    (hg_meas : AEStronglyMeasurable g m) (hg_int : Integrable g μ) :
    relDiffEntropy m μ = ((c * ∫ x, g x ∂μ + Real.log Z : ℝ) : EReal) - (klDiv μ ν : EReal) := by
  let f : X → ℝ := fun x ↦ -c * g x
  have hpdf_meas : AEStronglyMeasurable (fun x ↦ Z⁻¹ * Real.exp (f x)) m :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hg_meas.const_mul (-c))).const_mul Z⁻¹
  have hpdf_int : Integrable (fun x ↦ Z⁻¹ * Real.exp (f x)) m :=
    integrable_of_eq_withDensity hν hpdf_meas.aemeasurable (ae_of_all _ fun x ↦ by positivity)
  have hexp_int : Integrable (fun x ↦ Real.exp (f x)) m := by
    refine (hpdf_int.const_mul Z).congr (ae_of_all _ fun x ↦ ?_)
    simp [mul_inv_cancel_left₀ hZ.ne']
  have hZ_eq : ∫ x, Real.exp (f x) ∂m = Z := by
    have h1 : ∫ x, (1 : ℝ) ∂ν = 1 := by simp [probReal_univ]
    rw [hν, integral_withDensity_ofReal hpdf_meas.aemeasurable (ae_of_all _ fun x ↦ by positivity),
      show (fun x ↦ (Z⁻¹ * Real.exp (-c * g x)) • (1 : ℝ)) =
        fun x ↦ Z⁻¹ * Real.exp (f x) from funext fun x ↦ by simp [f],
      integral_const_mul] at h1
    simpa using (inv_mul_eq_iff_eq_mul₀ hZ.ne').mp h1
  have htilt : m.tilted f = ν := by
    rw [Measure.tilted, hZ_eq, hν]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    rw [div_eq_inv_mul]
  have hf_int : Integrable f μ := hg_int.const_mul (-c)
  have hf_val : ∫ x, f x ∂μ = -(c * ∫ x, g x ∂μ) := by
    dsimp only [f]
    rw [integral_const_mul, neg_mul]
  have hbridge : (klDiv μ ν : EReal) =
      TauCeti.boltzmannEntropy m μ + ((c * ∫ x, g x ∂μ + Real.log Z : ℝ) : EReal) := by
    rw [TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp [measure_univ]),
      ← htilt, TauCeti.boltzmannEntropy_tilted hexp_int hf_int, hf_val, hZ_eq, probReal_univ,
      one_mul, EReal.coe_neg, sub_eq_add_neg, neg_neg, add_assoc, ← EReal.coe_add]
  rw [relDiffEntropy_def]
  set B := TauCeti.boltzmannEntropy m μ
  set L := c * ∫ x, g x ∂μ + Real.log Z
  cases hB : B with
  | bot =>
    have hlt : (klDiv μ ν : EReal) < 0 := by
      rw [hbridge, hB, EReal.bot_add]
      exact EReal.bot_lt_coe 0
    exact absurd hlt (not_lt.mpr (EReal.coe_ennreal_nonneg _))
  | top =>
    have htop : (klDiv μ ν : EReal) = ⊤ := by simpa [hB, EReal.top_add_coe] using hbridge
    rw [htop, EReal.sub_top, EReal.neg_top]
  | coe r =>
    rw [hB, ← EReal.coe_add] at hbridge
    rw [hbridge, ← EReal.coe_sub, ← EReal.coe_neg]
    congr 1
    ring

private lemma sub_klDiv_eq_iff_eq {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (L : ℝ) :
    (L : EReal) - (klDiv μ ν : EReal) = (L : EReal) ↔ μ = ν := by
  set D := klDiv μ ν
  suffices ((L : EReal) - (D : EReal) = (L : EReal) ↔ D = 0) by
    rw [this, klDiv_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases eq_or_ne D ∞ with hD | hD
  · rw [hD, EReal.coe_ennreal_top, EReal.sub_top] at h
    exact absurd h (EReal.bot_lt_coe L).ne
  · rw [← EReal.coe_ennreal_toReal hD, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
    rw [← ENNReal.ofReal_toReal hD, show D.toReal = 0 by linarith, ENNReal.ofReal_zero]

private lemma cauchy_kl_bridge {k : ℝ} (hk : 0 < k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (h_mom : ∫ x : ℝ, Real.log (1 + (x / k) ^ 2) ∂μ = 2 * Real.log 2) :
    relDiffEntropy volume μ =
      (Real.log (4 * Real.pi * k) : EReal) -
        (klDiv μ (cauchyMeasure 0 (NNReal.mk k hk.le)) : EReal) := by
  let k' : ℝ≥0 := NNReal.mk k hk.le
  have hk_ne : k' ≠ 0 := fun h ↦ hk.ne' (congrArg NNReal.toReal h)
  have hg_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (x / k) ^ 2)) volume :=
    aestronglyMeasurable_log_comp_ent (by fun_prop)
  have hg_int : Integrable (fun x : ℝ ↦ Real.log (1 + (x / k) ^ 2)) μ :=
    Integrable.of_integral_ne_zero (by rw [h_mom]; positivity)
  have hν : cauchyMeasure 0 k' =
      volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal ((Real.pi * k)⁻¹ * Real.exp (-1 * Real.log (1 + (x / k) ^ 2))) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 hk_ne]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [cauchyPDF_def 0 k' x, univariateCauchyPDF_eq' 0 hk x, sub_zero,
      show -1 * Real.log (1 + (x / k) ^ 2) = -Real.log (1 + (x / k) ^ 2) by ring,
      Real.exp_neg, Real.exp_log (by positivity)]
  have hbridge := relDiffEntropy_eq_sub_klDiv_of_log_density (c := 1)
    (mul_pos Real.pi_pos hk) hν hg_meas hg_int
  have hlog4 : Real.log (4 * Real.pi * k) = 2 * Real.log 2 + Real.log (Real.pi * k) := by
    rw [show (4 : ℝ) * Real.pi * k = (Real.pi * k) * 2 ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  rw [hbridge, h_mom, one_mul, hlog4]

/-- Closed-form Lebesgue differential entropy `h(Cauchy(x₀, γ)) = log (4 π γ)` for `γ > 0`. -/
theorem diffEntropy_cauchyMeasure (x₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    diffEntropy (cauchyMeasure x₀ (NNReal.mk γ hγ.le)) = (Real.log (4 * Real.pi * γ) : EReal) := by
  let γ' : ℝ≥0 := NNReal.mk γ hγ.le
  have hloc : diffEntropy (cauchyMeasure x₀ γ') = diffEntropy (cauchyMeasure 0 γ') := by
    have haff : (cauchyMeasure 0 γ').map (fun x : ℝ ↦ x + x₀) = cauchyMeasure x₀ γ' := by
      have h := cauchyMeasure_map_affine 0 γ' x₀ 1
      simp only [one_mul, mul_zero, add_zero, nnNorm_one] at h
      simpa only [add_comm x₀] using h
    rw [← haff, diffEntropy_map_add_const]
  rw [hloc, diffEntropy_def, cauchy_kl_bridge hγ (cauchyMeasure 0 γ')
    (integral_log_one_add_sq_cauchyMeasure hγ)]
  exact (sub_klDiv_eq_iff_eq (cauchyMeasure 0 γ') (cauchyMeasure 0 γ')
    (Real.log (4 * Real.pi * γ))).mpr rfl

/-- **Univariate Cauchy maximum-entropy inequality**: any probability measure `μ` on `ℝ` with
`𝔼_μ[log (1 + (X / k) ^ 2)] = 2 log 2` (`k > 0`) satisfies `h(μ) ≤ log (4 π k)`. -/
theorem diffEntropy_le_of_integral_log_eq {k : ℝ} (hk : 0 < k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (h_mom : ∫ x : ℝ, Real.log (1 + (x / k) ^ 2) ∂μ = 2 * Real.log 2) :
    diffEntropy μ ≤ (Real.log (4 * Real.pi * k) : EReal) := by
  rw [diffEntropy_def, cauchy_kl_bridge hk μ h_mom]
  exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- **Univariate Cauchy maximum-entropy equality characterization**: under
`𝔼_μ[log (1 + (X / k) ^ 2)] = 2 log 2` (`k > 0`), `h(μ) = log (4 π k)` holds if and only if
`μ = Cauchy(0, k)`. -/
theorem diffEntropy_eq_iff_cauchyMeasure {k : ℝ} (hk : 0 < k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (h_mom : ∫ x : ℝ, Real.log (1 + (x / k) ^ 2) ∂μ = 2 * Real.log 2) :
    diffEntropy μ = (Real.log (4 * Real.pi * k) : EReal) ↔
      μ = cauchyMeasure 0 (NNReal.mk k hk.le) := by
  rw [diffEntropy_def, cauchy_kl_bridge hk μ h_mom]
  exact sub_klDiv_eq_iff_eq μ (cauchyMeasure 0 (NNReal.mk k hk.le)) (Real.log (4 * Real.pi * k))

private lemma multivariateCauchy_kl_bridge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (h_mom : ∫ x : EuclideanSpace ℝ ι, Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫) ∂μ =
      Real.digamma ((1 + (Fintype.card ι : ℝ)) / 2) - Real.digamma (1 / 2)) :
    relDiffEntropy volume μ =
      ((1 / 2 * Real.log S.det + cauchyEntropyConst (Fintype.card ι) : ℝ) : EReal) -
        (klDiv μ (multivariateTMeasure 0 S 1) : EReal) := by
  let p : ℝ := (Fintype.card ι : ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr hι
  have h1p : 0 < 1 + p := by linarith
  have hD : 0 < S.det := hS.det_pos
  have _ := isProbabilityMeasure_multivariateTMeasure (0 : EuclideanSpace ℝ ι) zero_lt_one
    hS.posSemidef
  have hpsi_pos : 0 < Real.digamma ((1 + p) / 2) - Real.digamma (1 / 2) :=
    sub_pos.mpr (Real.strictMonoOn_digamma_Ioi (Set.mem_Ioi.mpr (by norm_num))
      (Set.mem_Ioi.mpr (by positivity)) (by linarith))
  have hg_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫)) volume :=
    aestronglyMeasurable_log_comp_ent (continuous_const.add
      (continuous_id.inner S⁻¹.toEuclideanLin.continuous_of_finiteDimensional)).measurable
  have hg_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫))
      μ := Integrable.of_integral_ne_zero (by rw [h_mom]; exact hpsi_pos.ne')
  let Z : ℝ := √S.det * (Real.pi ^ (p / 2) / Real.Gamma (p / 2) *
    ProbabilityTheory.beta (p / 2) (1 / 2))
  have hZ : 0 < Z := by
    have : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp)
    have : 0 < ProbabilityTheory.beta (p / 2) (1 / 2) :=
      ProbabilityTheory.beta_pos (half_pos hp) (by norm_num)
    positivity
  have hν : multivariateTMeasure 0 S 1 =
      volume.withDensity fun x : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (Z⁻¹ * Real.exp (-((1 + p) / 2) *
          Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫))) := by
    rw [multivariateTMeasure_eq_withDensity 0 zero_lt_one hS]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hq : 0 ≤ ⟪x, S⁻¹.toEuclideanLin x⟫ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right x
    have hZ_inv : Z⁻¹ = Real.Gamma ((1 + p) / 2) /
        (Real.Gamma (1 / 2) * Real.pi ^ (p / 2) * √S.det) := by
      dsimp only [Z]
      rw [← cauchy_norm_const_inv hp hD, inv_inv]
    dsimp only
    rw [multivariateTPDF_eq_ofReal, multivariateTPDFReal_of_posDef 0 zero_lt_one hS x, hZ_inv]
    simp only [sub_zero, one_mul, div_one, p]
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + ⟪x, S⁻¹.toEuclideanLin x⟫)]
    congr 3
    ring
  have hbridge := relDiffEntropy_eq_sub_klDiv_of_log_density (c := (1 + p) / 2) hZ hν hg_meas hg_int
  have hlogZ : Real.log Z = 1 / 2 * Real.log S.det +
      Real.log (Real.pi ^ (p / 2) / Real.Gamma (p / 2) *
        ProbabilityTheory.beta (p / 2) (1 / 2)) := by
    have hpos_beta : 0 < Real.pi ^ (p / 2) / Real.Gamma (p / 2) *
        ProbabilityTheory.beta (p / 2) (1 / 2) := by
      have : 0 < Real.Gamma (p / 2) := Real.Gamma_pos_of_pos (half_pos hp)
      have : 0 < ProbabilityTheory.beta (p / 2) (1 / 2) :=
        ProbabilityTheory.beta_pos (half_pos hp) (by norm_num)
      positivity
    dsimp only [Z]
    rw [Real.log_mul (Real.sqrt_pos.mpr hD).ne' hpos_beta.ne', Real.log_sqrt hD.le]
    ring
  rw [hbridge, h_mom, hlogZ]
  congr 2
  dsimp only [cauchyEntropyConst, p]
  ring

/-- Closed-form differential entropy `h(Cauchy_p(0, S)) = (1 / 2) log (det S) + Φ(p)` for a
central $p$-variate Cauchy distribution with `p > 0` and positive-definite scale `S`. -/
theorem relDiffEntropy_multivariateCauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    relDiffEntropy volume (multivariateTMeasure 0 S 1) =
      ((1 / 2 * Real.log S.det + cauchyEntropyConst (Fintype.card ι) : ℝ) : EReal) := by
  have _ := isProbabilityMeasure_multivariateTMeasure (0 : EuclideanSpace ℝ ι) zero_lt_one
    hS.posSemidef
  rw [multivariateCauchy_kl_bridge hι hS (multivariateTMeasure 0 S 1)
    (integral_log_one_add_quad_multivariateCauchy hι hS)]
  exact (sub_klDiv_eq_iff_eq (multivariateTMeasure 0 S 1) (multivariateTMeasure 0 S 1)
    (1 / 2 * Real.log S.det + cauchyEntropyConst (Fintype.card ι))).mpr rfl

/-- Closed-form differential entropy `h(Cauchy₂(0, k² I₂)) = log (2 π e³ k²)` for `k > 0`. -/
theorem relDiffEntropy_bivariateIsoCauchy {k : ℝ} (hk : 0 < k) :
    relDiffEntropy volume (multivariateTMeasure 0 (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) =
      (Real.log (2 * Real.pi * Real.exp 3 * k ^ 2) : EReal) := by
  rw [relDiffEntropy_multivariateCauchy (ι := Fin 2) (by simp) (posDef_smul_one_fin2_ent hk),
    bivIso_entropy_const hk]

/-- **Multivariate Cauchy maximum-entropy inequality**: any probability measure `μ` on
`EuclideanSpace ℝ ι` (`p > 0`, `S` positive definite) with
`𝔼_μ[log (1 + ⟪x, S⁻¹ x⟫)] = ψ((1 + p) / 2) - ψ(1 / 2)` satisfies
`h(μ) ≤ (1 / 2) log (det S) + Φ(p)`. -/
theorem relDiffEntropy_le_of_integral_log_quad_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (h_mom : ∫ x : EuclideanSpace ℝ ι, Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫) ∂μ =
      Real.digamma ((1 + (Fintype.card ι : ℝ)) / 2) - Real.digamma (1 / 2)) :
    relDiffEntropy volume μ ≤
      ((1 / 2 * Real.log S.det + cauchyEntropyConst (Fintype.card ι) : ℝ) : EReal) := by
  rw [multivariateCauchy_kl_bridge hι hS μ h_mom]
  exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- **Multivariate Cauchy maximum-entropy equality characterization**: under
`𝔼_μ[log (1 + ⟪x, S⁻¹ x⟫)] = ψ((1 + p) / 2) - ψ(1 / 2)`, `h(μ) = (1 / 2) log (det S) + Φ(p)`
holds if and only if `μ = Cauchy_p(0, S)`. -/
theorem relDiffEntropy_eq_iff_multivariateCauchy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (h_mom : ∫ x : EuclideanSpace ℝ ι, Real.log (1 + ⟪x, S⁻¹.toEuclideanLin x⟫) ∂μ =
      Real.digamma ((1 + (Fintype.card ι : ℝ)) / 2) - Real.digamma (1 / 2)) :
    relDiffEntropy volume μ =
      ((1 / 2 * Real.log S.det + cauchyEntropyConst (Fintype.card ι) : ℝ) : EReal) ↔
      μ = multivariateTMeasure 0 S 1 := by
  have _ := isProbabilityMeasure_multivariateTMeasure (0 : EuclideanSpace ℝ ι) zero_lt_one
    hS.posSemidef
  rw [multivariateCauchy_kl_bridge hι hS μ h_mom]
  exact sub_klDiv_eq_iff_eq μ (multivariateTMeasure 0 S 1)
    (1 / 2 * Real.log S.det + cauchyEntropyConst (Fintype.card ι))

private lemma norm_sq_mom_to_quad_mom {k : ℝ} (hk : 0 < k)
    (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (h_mom : ∫ x : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • x‖ ^ 2) ∂μ = 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      Real.log (1 + ⟪x, (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin x⟫) ∂μ =
      Real.digamma ((1 + (Fintype.card (Fin 2) : ℝ)) / 2) - Real.digamma (1 / 2) := by
  have hcongr : ∫ x : EuclideanSpace ℝ (Fin 2),
      Real.log (1 + ⟪x, (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin x⟫) ∂μ =
      ∫ x : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • x‖ ^ 2) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [inner_inv_smul_one_fin2_ent hk x]
  rw [hcongr, h_mom]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [show (1 + (2 : ℝ)) / 2 = 3 / 2 by norm_num, digamma_three_halves_sub_digamma_one_half_ent]

/-- **Isotropic bivariate Cauchy maximum-entropy inequality**: any probability measure `μ` on
`EuclideanSpace ℝ (Fin 2)` with `𝔼_μ[log (1 + ‖k⁻¹ • X‖ ^ 2)] = 2` (`k > 0`) satisfies
`h(μ) ≤ log (2 π e³ k²)`. -/
theorem relDiffEntropy_le_of_integral_log_norm_sq_eq {k : ℝ} (hk : 0 < k)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (h_mom : ∫ x : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • x‖ ^ 2) ∂μ = 2) :
    relDiffEntropy volume μ ≤ (Real.log (2 * Real.pi * Real.exp 3 * k ^ 2) : EReal) := by
  have hle := relDiffEntropy_le_of_integral_log_quad_eq (ι := Fin 2) (by simp)
    (posDef_smul_one_fin2_ent hk) μ (norm_sq_mom_to_quad_mom hk μ h_mom)
  rwa [bivIso_entropy_const hk] at hle

/-- **Isotropic bivariate Cauchy maximum-entropy equality characterization**: under
`𝔼_μ[log (1 + ‖k⁻¹ • X‖ ^ 2)] = 2` (`k > 0`), `h(μ) = log (2 π e³ k²)` holds if and only if
`μ = Cauchy₂(0, k² I₂)`. -/
theorem relDiffEntropy_eq_iff_bivariateIsoCauchy {k : ℝ} (hk : 0 < k)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (h_mom : ∫ x : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • x‖ ^ 2) ∂μ = 2) :
    relDiffEntropy volume μ = (Real.log (2 * Real.pi * Real.exp 3 * k ^ 2) : EReal) ↔
      μ = multivariateTMeasure 0 (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  have heq := relDiffEntropy_eq_iff_multivariateCauchy (ι := Fin 2) (by simp)
    (posDef_smul_one_fin2_ent hk) μ (norm_sq_mom_to_quad_mom hk μ h_mom)
  rwa [bivIso_entropy_const hk] at heq

/-- Counterexample showing that `Cauchy(0, k)` does not maximize differential entropy under the
unscaled constraint `𝔼_μ[log (1 + X ^ 2)] = 2 log (1 + k)` when `k ≠ 1`: the uniform law on
`[-1/2, 1/2]` satisfies this constraint for a positive `k` with `4 π k < 1`, achieving
differential entropy `0 > log (4 π k)`. -/
theorem exists_not_diffEntropy_le_of_integral_log_one_add_sq_eq :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (k : ℝ),
      0 < k ∧
        (∫ x : ℝ, Real.log (1 + x ^ 2) ∂μ = 2 * Real.log (1 + k)) ∧
        ¬ (diffEntropy μ ≤ (Real.log (4 * Real.pi * k) : EReal)) := by
  let S : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let μ : Measure ℝ := volume.restrict S
  have hvol : volume S = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hprob : IsProbabilityMeasure μ := ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  have h_ent : diffEntropy μ = 0 := by
    let f_nn : ℝ → ℝ≥0 := S.indicator (fun _ ↦ 1)
    have hwd : μ = volume.withDensity fun x ↦ (f_nn x : ℝ≥0∞) := by
      dsimp only [μ]
      rw [← withDensity_indicator_one measurableSet_Icc]
      change volume.withDensity (S.indicator 1) = volume.withDensity fun x ↦ (f_nn x : ℝ≥0∞)
      refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [f_nn]
      by_cases hx : x ∈ S <;> simp [hx]
    have hf_meas : AEMeasurable f_nn volume :=
      (measurable_const.indicator measurableSet_Icc).aemeasurable
    have hzero : (fun x : ℝ ↦ (f_nn x : ℝ) * Real.log (f_nn x)) = 0 := by
      ext x
      dsimp only [f_nn]
      by_cases hx : x ∈ S <;> simp [hx]
    rw [diffEntropy_def, relDiffEntropy_def, hwd, TauCeti.boltzmannEntropy_withDensity hf_meas,
      hzero, TauCeti.potentialEnergy_of_integrable (integrable_zero _ _ _)]
    simp
  let c : ℝ := ∫ x : ℝ, Real.log (1 + x ^ 2) ∂μ
  have hint_sq : IntegrableOn (fun x : ℝ ↦ x ^ 2) S volume :=
    (continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hint_log : IntegrableOn (fun x : ℝ ↦ Real.log (1 + x ^ 2)) S volume := by
    refine hint_sq.mono' (aestronglyMeasurable_log_comp_ent (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg x]))]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_int_sq : ∫ x in S, x ^ 2 = 1 / 12 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
    norm_num
  have hc_le : c ≤ 1 / 12 := by
    dsimp only [c, μ]
    rw [← h_int_sq]
    refine setIntegral_mono_on hint_log hint_sq measurableSet_Icc fun x _ ↦ ?_
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hc_ge : 1 / 15 ≤ c := by
    dsimp only [c, μ]
    have hlower : ∫ x in S, (4 / 5 : ℝ) * x ^ 2 = 1 / 15 := by
      rw [integral_const_mul, h_int_sq]
      norm_num
    rw [← hlower]
    refine setIntegral_mono_on (hint_sq.const_mul (4 / 5)) hint_log measurableSet_Icc fun x hx ↦ ?_
    have hx_sq : x ^ 2 ≤ 1 / 4 := by
      rw [mem_Icc] at hx
      nlinarith
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have hfrac : (4 / 5 : ℝ) * x ^ 2 ≤ 1 - (1 + x ^ 2)⁻¹ := by
      rw [le_sub_iff_add_le]
      have hmul : ((4 / 5 : ℝ) * x ^ 2 + (1 + x ^ 2)⁻¹) * (1 + x ^ 2) ≤ 1 * (1 + x ^ 2) := by
        rw [add_mul, inv_mul_cancel₀ h1x.ne']
        nlinarith [sq_nonneg x]
      exact le_of_mul_le_mul_right hmul h1x
    exact hfrac.trans (Real.one_sub_inv_le_log_of_pos h1x)
  let k : ℝ := Real.exp (c / 2) - 1
  have hk_pos : 0 < k := by
    have : 1 < Real.exp (c / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have hk_mom : ∫ x : ℝ, Real.log (1 + x ^ 2) ∂μ = 2 * Real.log (1 + k) := by
    have h1k : 1 + k = Real.exp (c / 2) := by
      dsimp only [k]
      ring
    rw [h1k, Real.log_exp]
    dsimp only [c]
    ring
  have hk_le : k ≤ 1 / 23 := by
    have hexp_neg : 1 - c / 2 ≤ Real.exp (-(c / 2)) := by
      linarith [Real.add_one_le_exp (-(c / 2))]
    have hexp_pos : 0 < 1 - c / 2 := by linarith
    have hexp_le : Real.exp (c / 2) ≤ (1 - c / 2)⁻¹ := by
      rw [Real.exp_neg] at hexp_neg
      have h1 := inv_anti₀ hexp_pos hexp_neg
      rwa [inv_inv] at h1
    have hinv_le : (1 - c / 2)⁻¹ ≤ 24 / 23 := by
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 23 / 24) (by linarith : 23 / 24 ≤ 1 - c / 2)
      norm_num at h2
      exact h2
    dsimp only [k]
    linarith
  have h4pik_lt : 4 * Real.pi * k < 1 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    nlinarith
  have hlog_neg : Real.log (4 * Real.pi * k) < 0 :=
    Real.log_neg (by positivity) h4pik_lt
  refine ⟨μ, hprob, k, hk_pos, hk_mom, ?_⟩
  rw [h_ent]
  exact not_le.mpr (EReal.coe_lt_coe_iff.mpr hlog_neg)

end Papers.arxiv_2201_11383
