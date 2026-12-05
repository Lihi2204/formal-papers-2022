module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2212_09544.RubenCoeff
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Ruben (1962) Gamma-Series Density Identity

Formalizes the infinite Gamma-mixture series density identity of Ruben (1962) for weighted sums
of independent `χ²_1` random variables (`appendices.tex` §B) from Gardini, Greco, and Trivisano
(`arXiv:2212.09544v1`) under standard Lean axioms.

## Main results

* `rubenPDFReal_eq_density`: nonnegativity of `rubenPDFReal lam ρ` and exact equality of
  `volume.withDensity (ENNReal.ofReal ∘ rubenPDFReal lam ρ)` with the law of `∑_{i=1}^r λ_i χ²_1`,
  proved via Laplace-transform uniqueness.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped ENNReal NNReal

private lemma pi_chiSquared_one_eq_map_sq (α : Type*) [Fintype α] :
    (Measure.pi fun _ : α ↦ TauCeti.Probability.chiSquaredMeasure 1) =
      (Measure.pi fun _ : α ↦ gaussianReal 0 1).map (fun c : α → ℝ ↦ fun j ↦ c j ^ 2) := by
  have : ∀ _ : α, IsProbabilityMeasure ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ x ^ 2)) :=
    fun _ ↦ by
      rw [TauCeti.Probability.gaussianReal_map_sq]
      exact TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  simp only [← TauCeti.Probability.gaussianReal_map_sq]
  exact (Measure.pi_map_pi fun _ ↦ (measurable_id.pow_const 2).aemeasurable).symm

private lemma measurable_linear_pi {α : Type*} [Fintype α] (c : α → ℝ) :
    Measurable (fun w : α → ℝ ↦ ∑ k : α, c k * w k) :=
  Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)

/-! ### Ruben (1962) infinite Gamma-series density (`appendices.tex` §B) -/

section RubenDensity

private lemma integral_rubenPDFReal_mul_exp {r : ℕ} (hr : 1 ≤ r) {lam : Fin r → ℝ}
    (hlam : ∀ i, 0 < lam i) {ρ : ℝ} (hρ : 0 < ρ) (hconv : ∀ i, |1 - ρ / lam i| < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q ↦ rubenPDFReal lam ρ q * Real.exp (-t * q)) ∧
      ∫ q, rubenPDFReal lam ρ q * Real.exp (-t * q) =
        ∏ i : Fin r, (1 + 2 * t * lam i) ^ (-1 / 2 : ℝ) := by
  let rate : ℝ := (2 * ρ)⁻¹
  have hrate : 0 < rate := inv_pos.mpr (by positivity)
  let F : ℕ → ℝ → ℝ := fun k q ↦
    rubenCoeff lam ρ k * ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) rate q *
      Real.exp (-t * q)
  have hshape (k : ℕ) : 0 < (r : ℝ) / 2 + k := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hF_bound (k : ℕ) (q : ℝ) : ‖F k q‖ ≤
      ‖rubenCoeff lam ρ k‖ * ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) rate q := by
    dsimp only [F]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hq : 0 ≤ q
    · rw [abs_of_nonneg (ProbabilityTheory.gammaPDFReal_nonneg (hshape k) hrate q)]
      exact mul_le_of_le_one_right
        (mul_nonneg (abs_nonneg _) (ProbabilityTheory.gammaPDFReal_nonneg (hshape k) hrate q))
        (Real.exp_le_one_iff.mpr (by nlinarith))
    · simp [ProbabilityTheory.gammaPDFReal, hq]
  have hterm_int (k : ℕ) : Integrable (F k) :=
    ((TauCeti.Probability.integrable_gammaPDFReal (hshape k) hrate).const_mul _).mono'
      (by fun_prop) (Filter.Eventually.of_forall (hF_bound k))
  have hterm_val (k : ℕ) : ∫ q, F k q =
      rubenCoeff lam ρ k * (1 + 2 * ρ * t) ^ (-((r : ℝ) / 2 + k)) := by
    dsimp only [F]; simp_rw [mul_assoc]; rw [integral_const_mul]; congr 1
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (hshape k) hrate (t := -t) (by linarith)
    rw [mgf, TauCeti.Probability.integral_gammaMeasure_eq (hshape k) hrate] at hmgf
    simp only [smul_eq_mul, id_eq] at hmgf
    rw [hmgf]; congr 1; dsimp only [rate]; field_simp; ring
  have hnorm_bound (k : ℕ) : ∫ q, ‖F k q‖ ≤ ‖rubenCoeff lam ρ k‖ := by
    have hp := ProbabilityTheory.isProbabilityMeasure_gammaMeasure (hshape k) hrate
    have h1 := TauCeti.Probability.integral_gammaMeasure_eq (hshape k) hrate (fun _ : ℝ ↦ (1 : ℝ))
    simp only [integral_const, Measure.real, hp.measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one] at h1
    calc ∫ q, ‖F k q‖ ≤ ∫ q, ‖rubenCoeff lam ρ k‖ *
          ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) rate q :=
        integral_mono (hterm_int k).norm
          ((TauCeti.Probability.integrable_gammaPDFReal (hshape k) hrate).const_mul _)
          (hF_bound k)
      _ = ‖rubenCoeff lam ρ k‖ * ∫ q, ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) rate q :=
        integral_const_mul _ _
      _ = ‖rubenCoeff lam ρ k‖ := by rw [← h1, mul_one]
  have hsum_norm : Summable fun k ↦ ∫ q, ‖F k q‖ :=
    (summable_norm_rubenCoeff hconv).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_bound
  have hae_eq : (fun q ↦ ∑' k, F k q) =ᵐ[volume]
      fun q ↦ rubenPDFReal lam ρ q * Real.exp (-t * q) := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 0} = 0)] with q (hq0 : q ≠ 0)
    by_cases hq : 0 < q
    · rw [rubenPDFReal_of_pos lam ρ hq, ← tsum_mul_right]
    · have hqle : q ≤ 0 := not_lt.mp hq
      rw [@rubenPDFReal_of_nonpos r lam ρ q hqle, zero_mul]
      have h0 : ∀ k, F k q = 0 := fun k ↦ by
        dsimp only [F, ProbabilityTheory.gammaPDFReal]
        simp [not_le.mpr (lt_of_le_of_ne hqle hq0)]
      simp [h0]
  have hint_tsum : Integrable (fun q ↦ ∑' k, F k q) := by
    refine ⟨AEStronglyMeasurable.tsum fun k ↦ (hterm_int k).aestronglyMeasurable, ?_⟩
    have hle : ∫⁻ q, ‖∑' k, F k q‖ₑ ≤ ∑' k, ∫⁻ q, ‖F k q‖ₑ :=
      (lintegral_mono fun q ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
        (lintegral_tsum fun k ↦ (hterm_int k).aestronglyMeasurable.eNorm)
    have h1 (k : ℕ) : ∫⁻ q, ‖F k q‖ₑ = ENNReal.ofReal (∫ q, ‖F k q‖) := by
      simp_rw [← ofReal_norm]
      exact (ofReal_integral_eq_lintegral_ofReal (hterm_int k).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    simp_rw [h1] at hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hsum_norm] at hle
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_tsum.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsum_norm]
  simp_rw [hterm_val]
  have h12ρ : 0 < 1 + 2 * ρ * t := by positivity
  have hpow_split (k : ℕ) :
      (1 + 2 * ρ * t) ^ (-((r : ℝ) / 2 + k)) =
        (1 + 2 * ρ * t) ^ (-((r : ℝ) / 2)) * ((1 + 2 * ρ * t)⁻¹) ^ k := by
    rw [neg_add, Real.rpow_add h12ρ, Real.rpow_neg h12ρ.le (k : ℝ),
      Real.rpow_natCast, inv_pow]
  simp_rw [hpow_split, ← mul_assoc, mul_comm _ ((1 + 2 * ρ * t) ^ (-((r : ℝ) / 2))),
    mul_assoc]
  rw [tsum_mul_left]
  have hz_abs : |(1 + 2 * ρ * t)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr h12ρ)]
    exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg (mul_nonneg zero_le_two hρ.le) ht])
  have hs := (hasSum_rubenCoeff_mul_pow hconv hz_abs).tsum_eq
  simp_rw [← mul_assoc] at hs ⊢
  rw [hs]
  have hsplit : (1 + 2 * ρ * t) ^ (-((r : ℝ) / 2)) =
      ∏ _ : Fin r, (1 + 2 * ρ * t) ^ (-1 / 2 : ℝ) := by
    have : -((r : ℝ) / 2) = ∑ _ : Fin r, (-1 / 2 : ℝ) := by simp; ring
    rw [this, Real.rpow_sum_of_pos h12ρ]
  rw [hsplit, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hli : 0 < lam i := hlam i
  have h2 : √(ρ / lam i) = (lam i / ρ) ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show ρ / lam i = (lam i / ρ)⁻¹ by rw [inv_div],
      Real.inv_rpow (div_nonneg hli.le hρ.le),
      ← Real.rpow_neg (div_nonneg hli.le hρ.le), show -(1 / 2 : ℝ) = -1 / 2 by ring]
  have hterm_pos : 0 < 1 - (1 - ρ / lam i) * (1 + 2 * ρ * t)⁻¹ := by
    have : 1 - (1 - ρ / lam i) * (1 + 2 * ρ * t)⁻¹ =
        (ρ / lam i) * (1 + 2 * t * lam i) / (1 + 2 * ρ * t) := by field_simp; ring
    rw [this]; positivity
  rw [h2, ← Real.mul_rpow h12ρ.le (div_nonneg hli.le hρ.le),
    ← Real.mul_rpow (mul_nonneg h12ρ.le (div_nonneg hli.le hρ.le)) hterm_pos.le]
  congr 1; field_simp; ring

private lemma continuousOn_rubenPDFReal_Ioi {r : ℕ} (hr : 1 ≤ r) {lam : Fin r → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hconv : ∀ i, |1 - ρ / lam i| < 1) :
    ContinuousOn (rubenPDFReal lam ρ) (Ioi 0) := by
  intro q₀ hq₀
  let a : ℝ := q₀ / 2
  let b : ℝ := q₀ + 1
  have ha : 0 < a := half_pos hq₀
  have hb : 0 ≤ b := by dsimp only [b]; linarith [mem_Ioi.mp hq₀]
  let rate : ℝ := (2 * ρ)⁻¹
  have hrate : 0 < rate := inv_pos.mpr (by positivity)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hshape0 : 0 < (r : ℝ) / 2 := by linarith
  let C : ℝ := rate ^ ((r : ℝ) / 2) / Real.Gamma ((r : ℝ) / 2) *
    max (a ^ ((r : ℝ) / 2 - 1)) (b ^ ((r : ℝ) / 2 - 1))
  have hC : 0 ≤ C := by
    dsimp only [C, rate, a]
    have := Real.Gamma_pos_of_pos hshape0
    positivity
  have h2rb_nn : 0 ≤ 2 * rate * b := by positivity
  have hbound : ∀ k : ℕ, ∀ q ∈ Icc a b,
      ‖rubenCoeff lam ρ k * ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) rate q‖ ≤
        ‖rubenCoeff lam ρ k‖ * (C * (2 * rate * b) ^ k / (k.factorial : ℝ)) := by
    intro k q hq
    have hq_pos : 0 < q := lt_of_lt_of_le ha hq.1
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsk : 0 < (r : ℝ) / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [ProbabilityTheory.gammaPDFReal, ite_eq_left_iff.mpr (fun h ↦ absurd hq_pos.le h),
      abs_of_nonneg (by have := Real.Gamma_pos_of_pos hsk; positivity)]
    clear hsk
    have hgamma : Real.Gamma ((r : ℝ) / 2) * ((1 / 2 : ℝ) ^ k * (k.factorial : ℝ)) ≤
        Real.Gamma ((r : ℝ) / 2 + k) := by
      rw [← Real.prod_range_add_mul_Gamma hshape0 k, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hshape0).le
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
        calc ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) *
              ((∏ x ∈ Finset.range k, ((x + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ))
            = ((1 / 2 : ℝ) ^ k * ∏ x ∈ Finset.range k, ((x + 1 : ℕ) : ℝ)) *
                ((1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (∏ j ∈ Finset.range k, ((r : ℝ) / 2 + j)) * ((r : ℝ) / 2 + k) :=
              mul_le_mul ihk (by push_cast; linarith) (by positivity) (by positivity)
    have hsk : 0 < (r : ℝ) / 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hexp : Real.exp (-(rate * q)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpow2 : q ^ ((r : ℝ) / 2 - 1) ≤
        max (a ^ ((r : ℝ) / 2 - 1)) (b ^ ((r : ℝ) / 2 - 1)) := by
      by_cases hexp_sign : 0 ≤ (r : ℝ) / 2 - 1
      · exact le_max_of_le_right (Real.rpow_le_rpow hq_pos.le hq.2 hexp_sign)
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ha hq.1 (not_le.mp hexp_sign).le)
    have hnum_nn : 0 ≤ rate ^ ((r : ℝ) / 2 + k) / Real.Gamma ((r : ℝ) / 2 + k) *
        q ^ ((r : ℝ) / 2 + k - 1) := by have := Real.Gamma_pos_of_pos hsk; positivity
    have hgam0_ne : Real.Gamma ((r : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hshape0).ne'
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc rate ^ ((r : ℝ) / 2 + k) / Real.Gamma ((r : ℝ) / 2 + k) *
          q ^ ((r : ℝ) / 2 + k - 1) * Real.exp (-(rate * q))
        ≤ rate ^ ((r : ℝ) / 2 + k) / Real.Gamma ((r : ℝ) / 2 + k) *
            q ^ ((r : ℝ) / 2 + k - 1) * 1 := mul_le_mul_of_nonneg_left hexp hnum_nn
      _ ≤ (rate ^ ((r : ℝ) / 2) * rate ^ k) /
            (Real.Gamma ((r : ℝ) / 2) * ((1 / 2 : ℝ) ^ k * (k.factorial : ℝ))) *
            (max (a ^ ((r : ℝ) / 2 - 1)) (b ^ ((r : ℝ) / 2 - 1)) * b ^ k) := by
          rw [mul_one, Real.rpow_add hrate, Real.rpow_natCast,
            show (r : ℝ) / 2 + (k : ℝ) - 1 = ((r : ℝ) / 2 - 1) + (k : ℝ) by ring,
            Real.rpow_add hq_pos, Real.rpow_natCast]
          exact mul_le_mul
            (div_le_div_of_nonneg_left (by positivity)
              (by have := Real.Gamma_pos_of_pos hshape0; positivity) hgamma)
            (mul_le_mul hpow2 (pow_le_pow_left₀ hq_pos.le hq.2 k) (pow_nonneg hq_pos.le _)
              (le_max_of_le_left (Real.rpow_nonneg ha.le _)))
            (by positivity) (by positivity)
      _ = C * (2 * rate * b) ^ k / (k.factorial : ℝ) := by
          dsimp only [C]; rw [mul_pow, mul_pow]; field_simp
          rw [mul_right_comm ((1 / 2 : ℝ) ^ k), ← mul_pow]; norm_num
  have hsumm_u : Summable fun k : ℕ ↦
      ‖rubenCoeff lam ρ k‖ * (C * (2 * rate * b) ^ k / (k.factorial : ℝ)) := by
    refine ((summable_norm_rubenCoeff hconv).mul_left (C * Real.exp (2 * rate * b))).of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _)
        (div_nonneg (mul_nonneg hC (pow_nonneg h2rb_nn k)) (Nat.cast_nonneg _))) fun k ↦ ?_
    have hfac : (2 * rate * b) ^ k / (k.factorial : ℝ) ≤ Real.exp (2 * rate * b) := by
      have hs := Real.sum_le_exp_of_nonneg h2rb_nn (k + 1)
      rw [Finset.sum_range_succ] at hs
      linarith [Finset.sum_nonneg (s := Finset.range k) fun i _ ↦
        div_nonneg (pow_nonneg h2rb_nn i) (Nat.cast_nonneg i.factorial)]
    calc ‖rubenCoeff lam ρ k‖ * (C * (2 * rate * b) ^ k / (k.factorial : ℝ))
        = C * ((2 * rate * b) ^ k / (k.factorial : ℝ)) * ‖rubenCoeff lam ρ k‖ := by ring
      _ ≤ C * Real.exp (2 * rate * b) * ‖rubenCoeff lam ρ k‖ := by gcongr
  have hcont_Icc : ContinuousOn (rubenPDFReal lam ρ) (Icc a b) := by
    let g_k : ℕ → ℝ → ℝ := fun k x ↦
      rate ^ ((r : ℝ) / 2 + k) / Real.Gamma ((r : ℝ) / 2 + k) *
        x ^ ((r : ℝ) / 2 + k - 1) * Real.exp (-(rate * x))
    have hg_cont : ∀ k : ℕ, ContinuousOn (g_k k) (Icc a b) := fun k ↦
      ContinuousOn.mul
        (continuousOn_const.mul (continuousOn_id.rpow_const
          fun x hx ↦ Or.inl (lt_of_lt_of_le ha (Set.mem_Icc.mp hx).1).ne'))
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    have htsum_cont : ContinuousOn (fun q ↦ ∑' k : ℕ,
        rubenCoeff lam ρ k * ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) rate q)
        (Icc a b) :=
      continuousOn_tsum (fun k ↦ ContinuousOn.mul continuousOn_const
        ((hg_cont k).congr fun x hx ↦ by
          have hxpos : 0 < x := lt_of_lt_of_le ha (Set.mem_Icc.mp hx).1
          simp only [g_k, ProbabilityTheory.gammaPDFReal, hxpos.le, ↓reduceIte]))
        hsumm_u hbound
    exact htsum_cont.congr fun q hq ↦ rubenPDFReal_of_pos lam ρ (lt_of_lt_of_le ha hq.1)
  exact ((hcont_Icc.mono Ioo_subset_Icc_self).continuousAt
    (Ioo_mem_nhds (by dsimp [a]; linarith [mem_Ioi.mp hq₀])
      (by dsimp [b]; linarith))).continuousWithinAt

/-- Ruben (1962) density identity (`appendices.tex` §B): for `r ≥ 1`, `λ_i > 0`, and `ρ > 0`
with `|1 - ρ / λ_i| < 1`, `rubenPDFReal lam ρ` is nonnegative and is the Lebesgue density of
`∑_{i=1}^r λ_i χ²_1`. -/
theorem rubenPDFReal_eq_density {r : ℕ} (hr : 1 ≤ r) {lam : Fin r → ℝ}
    (hlam : ∀ i, 0 < lam i) {ρ : ℝ} (hρ : 0 < ρ) (hconv : ∀ i, |1 - ρ / lam i| < 1) :
    (∀ q : ℝ, 0 ≤ rubenPDFReal lam ρ q) ∧
      volume.withDensity (fun q ↦ ENNReal.ofReal (rubenPDFReal lam ρ q)) =
        (Measure.pi fun _ : Fin r ↦ TauCeti.Probability.chiSquaredMeasure 1).map
          (fun w ↦ ∑ i : Fin r, lam i * w i) := by
  let fPos : ℝ → ℝ := fun q ↦ max (rubenPDFReal lam ρ q) 0
  let fNeg : ℝ → ℝ := fun q ↦ max (-rubenPDFReal lam ρ q) 0
  have hf_meas : Measurable (rubenPDFReal lam ρ) := by
    have heq : rubenPDFReal lam ρ = fun q ↦ if 0 < q then ∑' k : ℕ,
        rubenCoeff lam ρ k * ProbabilityTheory.gammaPDFReal ((r : ℝ) / 2 + k) (2 * ρ)⁻¹ q
        else 0 := by ext q; exact rubenPDFReal_def lam ρ q
    rw [heq]
    exact Measurable.ite measurableSet_Ioi
      (Measurable.tsum fun k ↦ measurable_const.mul (ProbabilityTheory.measurable_gammaPDFReal _ _))
      measurable_const
  have hfPos_meas : Measurable fPos := hf_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hf_meas.neg.max measurable_const
  have hf_int0 := (integral_rubenPDFReal_mul_exp hr hlam hρ hconv le_rfl).1
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hf_int0
  have hfPos_int : Integrable fPos := hf_int0.sup (integrable_zero _ _ _)
  have hfNeg_int : Integrable fNeg := hf_int0.neg.sup (integrable_zero _ _ _)
  let μW : Measure ℝ := (Measure.pi fun _ : Fin r ↦ TauCeti.Probability.chiSquaredMeasure 1).map
    (fun w ↦ ∑ i : Fin r, lam i * w i)
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hμW_prob : IsProbabilityMeasure μW :=
    ⟨by rw [Measure.map_apply (measurable_linear_pi lam) MeasurableSet.univ, Set.preimage_univ]
        exact IsProbabilityMeasure.measure_univ⟩
  have hμW_nonneg : ∀ᵐ x ∂μW, 0 ≤ x := by
    dsimp only [μW]; rw [ae_map_iff (measurable_linear_pi lam).aemeasurable measurableSet_Ici]
    have hall : ∀ᵐ w ∂(Measure.pi fun _ : Fin r ↦ TauCeti.Probability.chiSquaredMeasure 1),
        ∀ i, 0 ≤ w i :=
      ae_all_iff.mpr fun i ↦
        (MeasureTheory.measurePreserving_eval
          (fun _ : Fin r ↦ TauCeti.Probability.chiSquaredMeasure 1) i).quasiMeasurePreserving.ae
          (TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1)
    filter_upwards [hall] with w hw
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i).le (hw i)
  let νPos : Measure ℝ := volume.withDensity fun q ↦ ENNReal.ofReal (fPos q)
  let νNeg : Measure ℝ := volume.withDensity fun q ↦ ENNReal.ofReal (fNeg q)
  have hfin_part : ∀ (g : ℝ → ℝ), Integrable g → (∀ q, 0 ≤ g q) →
      IsFiniteMeasure (volume.withDensity fun q ↦ ENNReal.ofReal (g q)) := fun g hg hgnn ↦ by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hgnn)]
    exact ENNReal.ofReal_lt_top
  have hνPos_fin : IsFiniteMeasure νPos := hfin_part fPos hfPos_int (fun _ ↦ le_max_right _ _)
  have hνNeg_fin : IsFiniteMeasure νNeg := hfin_part fNeg hfNeg_int (fun _ ↦ le_max_right _ _)
  have hlap_part : ∀ (g : ℝ → ℝ), Measurable g → Integrable g → (∀ x ≤ 0, g x = 0) →
      (∀ x, 0 ≤ g x) → ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x ↦ g x * Real.exp (-t * x)) ∧
        ∫ x, Real.exp (-t * x) ∂(volume.withDensity fun q ↦ ENNReal.ofReal (g q)) =
          ∫ x, g x * Real.exp (-t * x) := by
    intro g hgm hgi hg0 hgnn t ht
    have hmul_int : Integrable (fun x ↦ g x * Real.exp (-t * x)) := by
      refine (hgi.const_mul 1).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgnn x), abs_of_pos (Real.exp_pos _), one_mul]
      by_cases hx : 0 ≤ x
      · exact mul_le_of_le_one_right (hgnn x) (Real.exp_le_one_iff.mpr (by nlinarith))
      · simp [hg0 x (not_le.mp hx).le]
    refine ⟨hmul_int, ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [ENNReal.toReal_ofReal (hgnn x), smul_eq_mul])
  have hlap_eq : ∀ t : ℝ, 0 ≤ t →
      ∫ x, Real.exp (-t * x) ∂(μW + νNeg) = ∫ x, Real.exp (-t * x) ∂νPos := by
    intro t ht
    have hP := hlap_part fPos hfPos_meas hfPos_int
      (fun x hx ↦ by simp [fPos, @rubenPDFReal_of_nonpos r lam ρ x hx])
      (fun _ ↦ le_max_right _ _) t ht
    have hN := hlap_part fNeg hfNeg_meas hfNeg_int
      (fun x hx ↦ by simp [fNeg, @rubenPDFReal_of_nonpos r lam ρ x hx])
      (fun _ ↦ le_max_right _ _) t ht
    have hint_μW : Integrable (fun x ↦ Real.exp (-t * x)) μW := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards [hμW_nonneg] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hint_νNeg : Integrable (fun x ↦ Real.exp (-t * x)) νNeg := by
      rw [integrable_withDensity_iff hfNeg_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hN.1.congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (le_max_right (-rubenPDFReal lam ρ x) 0), mul_comm])
    rw [integral_add_measure hint_μW hint_νNeg, hP.2, hN.2]
    have hμW_lap : ∫ x, Real.exp (-t * x) ∂μW =
        ∏ i : Fin r, (1 + 2 * t * lam i) ^ (-1 / 2 : ℝ) := by
      dsimp only [μW]; rw [pi_chiSquared_one_eq_map_sq (Fin r),
        Measure.map_map (measurable_linear_pi lam) (by fun_prop),
        integral_map ((measurable_linear_pi lam).aemeasurable.comp_measurable (by fun_prop))
          (by fun_prop)]
      have hmgf := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal
        (w := fun i : Fin r ↦ -t * lam i) (t := 1) (fun i ↦ by
          have : 0 ≤ t * lam i := mul_nonneg ht (hlam i).le; linarith)
      simp only [mgf, one_mul] at hmgf
      have hrew : (fun c : Fin r → ℝ ↦
          Real.exp (-t * ((fun w ↦ ∑ i : Fin r, lam i * w i) ∘ fun c j ↦ c j ^ 2) c)) =
          fun c : Fin r → ℝ ↦ Real.exp (∑ i : Fin r, (-t * lam i) * c i ^ 2) := by
        funext c; simp only [Function.comp_apply]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew, hmgf]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; ring
    rw [hμW_lap, ← (integral_rubenPDFReal_mul_exp hr hlam hρ hconv ht).2,
      ← integral_add (integral_rubenPDFReal_mul_exp hr hlam hρ hconv ht).1 hN.1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsplit : rubenPDFReal lam ρ x + fNeg x = fPos x := by
      rcases le_total (rubenPDFReal lam ρ x) 0 with h | h <;>
        simp [fPos, fNeg, h]
    dsimp only; rw [← add_mul, hsplit]
  have hpart_nn : ∀ (g : ℝ → ℝ), Measurable g → (∀ x ≤ 0, g x = 0) →
      ∀ᵐ x ∂(volume.withDensity fun q ↦ ENNReal.ofReal (g q)), 0 ≤ x := by
    intro g hgm hg0; rw [ae_withDensity_iff hgm.ennreal_ofReal]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    by_contra hlt; simp [hg0 x (not_le.mp hlt).le] at hx
  have hνPos_nn := hpart_nn fPos hfPos_meas
    (fun x hx ↦ by simp [fPos, @rubenPDFReal_of_nonpos r lam ρ x hx])
  have hνNeg_nn := hpart_nn fNeg hfNeg_meas
    (fun x hx ↦ by simp [fNeg, @rubenPDFReal_of_nonpos r lam ρ x hx])
  have hnn_eq : (μW + νNeg).map Real.toNNReal = νPos.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have htoNNReal_int : ∀ (m : Measure ℝ) [IsFiniteMeasure m], (∀ᵐ x ∂m, 0 ≤ x) →
        ∫ y : ℝ≥0, Real.exp (-t * (y : ℝ)) ∂(m.map Real.toNNReal) =
          ∫ x : ℝ, Real.exp (-t * x) ∂m := fun m _ hm ↦ by
      rw [integral_map (by fun_prop) (by fun_prop)]
      exact integral_congr_ae (hm.mono fun x hx ↦ by simp [Real.coe_toNNReal x hx])
    rw [htoNNReal_int (μW + νNeg) (ae_add_measure_iff.mpr ⟨hμW_nonneg, hνNeg_nn⟩),
      htoNNReal_int νPos hνPos_nn, hlap_eq t ht]
  rw [Measure.map_add _ _ (by fun_prop)] at hnn_eq
  have hνNeg_zero : νNeg = 0 := by
    let A : Set ℝ := {q : ℝ | 0 < q ∧ rubenPDFReal lam ρ q < 0}
    have hA_meas : MeasurableSet A :=
      measurableSet_Ioi.inter (measurableSet_lt hf_meas measurable_const)
    have hpre_A : Real.toNNReal ⁻¹' (Subtype.val ⁻¹' A) = A := by
      ext x
      change ((x.toNNReal : ℝ) ∈ A) ↔ x ∈ A
      by_cases hx : 0 < x
      · simp [Real.coe_toNNReal x hx.le]
      · have hxle : x ≤ 0 := not_lt.mp hx
        simp [A, hx, Real.toNNReal_of_nonpos hxle]
    have hνPos_A : νPos A = 0 := by
      rw [withDensity_apply _ hA_meas, setLIntegral_eq_zero_iff hA_meas hfPos_meas.ennreal_ofReal]
      filter_upwards with x hx
      simp [fPos, hx.2.le]
    have hsub_meas : MeasurableSet (Subtype.val ⁻¹' A : Set ℝ≥0) :=
      hA_meas.preimage measurable_subtype_coe
    have h1 := congrArg (fun m ↦ m (Subtype.val ⁻¹' A)) hnn_eq
    rw [add_apply, Measure.map_apply measurable_real_toNNReal hsub_meas,
      Measure.map_apply measurable_real_toNNReal hsub_meas,
      Measure.map_apply measurable_real_toNNReal hsub_meas,
      hpre_A, hνPos_A] at h1
    have hνNeg_A : νNeg A = 0 := (add_eq_zero.mp h1).2
    have hνNeg_Ac : νNeg Aᶜ = 0 := by
      rw [withDensity_apply _ hA_meas.compl,
        setLIntegral_eq_zero_iff hA_meas.compl hfNeg_meas.ennreal_ofReal]
      filter_upwards with x hx
      have hx' : ¬(0 < x ∧ rubenPDFReal lam ρ x < 0) := hx
      rw [not_and_or, not_lt] at hx'
      rcases hx' with hx0 | hfx
      · simp [fNeg, @rubenPDFReal_of_nonpos r lam ρ x hx0]
      · simp [fNeg, not_lt.mp hfx]
    have huniv0 : νNeg Set.univ = 0 := by
      rw [← Set.union_compl_self A, measure_union disjoint_compl_right hA_meas.compl,
        hνNeg_A, hνNeg_Ac, add_zero]
    exact Measure.measure_univ_eq_zero.mp huniv0
  have hae_nonneg : ∀ᵐ q ∂volume, 0 ≤ rubenPDFReal lam ρ q := by
    have h0 : ∫⁻ q, ENNReal.ofReal (fNeg q) = 0 := by
      simpa [νNeg, withDensity_apply _ MeasurableSet.univ] using
        congrArg (fun m ↦ m Set.univ) hνNeg_zero
    rw [lintegral_eq_zero_iff hfNeg_meas.ennreal_ofReal] at h0
    filter_upwards [h0] with q hq
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hq; dsimp only [fNeg] at hq
    linarith [le_max_left (-rubenPDFReal lam ρ q) 0]
  have hnonneg_all : ∀ q : ℝ, 0 ≤ rubenPDFReal lam ρ q := by
    intro q; by_cases hq : 0 < q
    · by_contra hlt
      have hopen : IsOpen ((Ioi (0 : ℝ)) ∩ {x | rubenPDFReal lam ρ x < 0}) :=
        (continuousOn_rubenPDFReal_Ioi hr hρ hconv).isOpen_inter_preimage isOpen_Ioi isOpen_Iio
      have hvol : 0 < volume ((Ioi (0 : ℝ)) ∩ {x | rubenPDFReal lam ρ x < 0}) :=
        hopen.measure_pos volume ⟨q, hq, not_le.mp hlt⟩
      have hsub : (Ioi (0 : ℝ)) ∩ {x | rubenPDFReal lam ρ x < 0} ⊆
          {x | ¬ (0 ≤ rubenPDFReal lam ρ x)} := fun _ hx ↦ not_le.mpr hx.2
      exact ne_of_gt (lt_of_lt_of_le hvol (measure_mono hsub)) hae_nonneg
    · rw [@rubenPDFReal_of_nonpos r lam ρ q (not_lt.mp hq)]
  refine ⟨hnonneg_all, ?_⟩
  have hμ_eq : μW = νPos := by
    have h1 := congrArg (fun m : Measure ℝ≥0 ↦ m.map NNReal.toReal) hnn_eq
    rw [hνNeg_zero, Measure.map_zero, add_zero] at h1
    have hmap_back : ∀ (m : Measure ℝ), (∀ᵐ x ∂m, 0 ≤ x) →
        (m.map Real.toNNReal).map NNReal.toReal = m := fun m hm ↦ by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[m] id :=
        hm.mono fun x hx ↦ Real.coe_toNNReal x hx
      rw [Measure.map_congr hid, Measure.map_id]
    rwa [hmap_back μW hμW_nonneg, hmap_back νPos hνPos_nn] at h1
  change (volume.withDensity fun q ↦ ENNReal.ofReal (rubenPDFReal lam ρ q)) = μW
  rw [hμ_eq]; dsimp only [νPos]; congr 1; funext q; simp [fPos, max_eq_left (hnonneg_all q)]

end RubenDensity

end Papers.arxiv_2212_09544
