module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninh Pham, Tao Liu, "Falconn++: A
   Locality-sensitive Filtering Approach for Approximate Nearest Neighbor Search",
   arXiv:2206.01382, https://arxiv.org/abs/2206.01382. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01382.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Tail Bounds, Theorem 1 (CEOs Gaussian Model), and Exponent Analysis (`arXiv:2206.01382`)

This module proves:

* **Mills' ratio upper bound** (`measureReal_Ici_stdGaussian_le_mills`, Appendix A):
  `Pr[Z ≥ a] ≤ (a * √(2π))⁻¹ * exp (-a ^ 2 / 2)` for `Z ∼ N(0, 1)` and `a > 0`, together with the
  matching lower tail bound `measureReal_Ioi_stdGaussian_ge_div_exp`.
* **Monotonicity of `Δμ / σ`** (`strictMonoOn_deltaMuDivSigma`, Appendix A):
  `s ↦ (s ^ 2 / 2 - r ^ 2 / 2) / √(s ^ 2 * (1 - s ^ 2 / 4))` is strictly increasing on `[r, 2)`.
* **Theorem 1 (`thm:main`, Section 3.2 & Appendix A)** under the asymptotic Gaussian CEOs model
  of Lemma 2:
  - Close points (`‖x - q‖ ≤ r`) survive threshold `t = (1 - r ^ 2 / 2) * √(2 * ln D)` with
    probability at least `q₁ = 1 / 2` (`theorem_one_close_gaussian`).
  - Far points (`‖y - q‖ ≥ c * r`, `c * r < 2`) survive with probability at most
    `q₂ = (γ * √(2π))⁻¹ * exp (-γ ^ 2 / 2)` (`theorem_one_far_gaussian`), with `q₂ < q₁` once
    `γ ≥ 1` (`falconnQ2_lt_falconnQ1_of_one_le_gamma`) and `ρ(q₁, q₂(D)) → 0` as `D → ∞`
    (`tendsto_lshExponent_falconnQ1_falconnQ2_zero`).
* **Section 3.3 algebraic exponent formulas and parameter constraints**: exact identities for
  `ln(1 / q₂)`, `γ ^ 2 / 2`, Falconn's exponent `falconnRho`, the hypothetical independent-product
  exponent limit `falconnPlusRho`, small-radius limits, and `D ≤ n ^ ρ ↔ r ≥ 2 / √(1 + l)`.
* **Appendix B global threshold existence**: existence and uniqueness of `t_u` satisfying
  `Pr[Z ≥ t_u] ^ 2 = α / (4 * D ^ 2)` (`existsUnique_theoreticalLSF_threshold`).
-/

public section

namespace Papers.arxiv_2206_01382

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal ENNReal Topology RealInnerProductSpace

/-! ### Mills' Ratio Upper Bound and Gaussian Tail Lower Bound -/

section MillsRatio

/-- **Mills' ratio upper bound (Appendix A)**: for `Z ∼ N(0, 1)` and `a > 0`,
`Pr[Z ≥ a] ≤ (a * √(2π))⁻¹ * exp (-a ^ 2 / 2)`. -/
theorem measureReal_Ici_stdGaussian_le_mills {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 1).real (Ici a) ≤
      (a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) := by
  have heq : (gaussianReal 0 1).real (Ici a) = ∫ t in Ioi a, gaussianPDFReal 0 1 t := by
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero a,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero a]
  rw [heq]
  -- Evaluate `∫ t in Ioi a, t * exp (-(t ^ 2 / 2)) = exp (-(a ^ 2 / 2))` via FTC on `(a, ∞)`.
  have hderiv : ∀ t ∈ Ici a,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2)))
        (t * Real.exp (-(t ^ 2 / 2))) t := by
    intro t _
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa [pow_one] using hasDerivAt_pow 2 t
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-t) t := by
      have h := (hsq.div_const 2).neg
      convert h using 1
      field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
      h1.exp
    convert h2.neg using 1
    ring
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two)
    have hneg : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsq
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have hnonneg : ∀ t ∈ Ioi a, 0 ≤ t * Real.exp (-(t ^ 2 / 2)) := fun t ht ↦
    mul_nonneg (ha.trans ht).le (Real.exp_pos _).le
  have hint_dom : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 / 2))) (Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv a le_rfl).continuousAt.continuousWithinAt
      (fun t ht ↦ hderiv t (le_of_lt ht)) hnonneg htend
  have hval : ∫ t in Ioi a, t * Real.exp (-(t ^ 2 / 2)) = Real.exp (-(a ^ 2 / 2)) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
    simpa using h
  have hmono : ∫ t in Ioi a, gaussianPDFReal 0 1 t ≤
      ∫ t in Ioi a, (a * Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(t ^ 2 / 2))) := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (hint_dom.const_mul _) measurableSet_Ioi fun t ht ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hta : 1 ≤ t / a := (one_le_div ha).2 (le_of_lt ht)
    have hrew : (a * Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(t ^ 2 / 2))) =
        (t / a) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2))) := by
      rw [mul_inv, div_eq_mul_inv]
      ring
    rw [hrew]
    exact le_mul_of_one_le_left (by positivity) hta
  calc ∫ t in Ioi a, gaussianPDFReal 0 1 t
      ≤ ∫ t in Ioi a, (a * Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(t ^ 2 / 2))) := hmono
    _ = (a * Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Ioi a, t * Real.exp (-(t ^ 2 / 2)) :=
        integral_const_mul _ _
    _ = (a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) := by
        rw [hval, neg_div]

/-- Mills' ratio upper bound for the open upper tail `Ioi a` of `N(0, 1)`. -/
theorem measureReal_Ioi_stdGaussian_le_mills {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 1).real (Ioi a) ≤
      (a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) :=
  (measureReal_mono Ioi_subset_Ici_self).trans (measureReal_Ici_stdGaussian_le_mills ha)

/-- Mills' ratio upper bound for a general nondegenerate Gaussian `N(m, v)` at threshold `t > m`. -/
theorem measureReal_Ici_gaussianReal_le_mills {m t : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hmt : m < t) :
    (gaussianReal m v).real (Ici t) ≤
      (((t - m) / Real.sqrt (v : ℝ)) * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((t - m) / Real.sqrt (v : ℝ)) ^ 2 / 2) := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have ha : 0 < (t - m) / Real.sqrt (v : ℝ) := div_pos (sub_pos.2 hmt) (Real.sqrt_pos.2 hvpos)
  have hstd : (gaussianReal m v).real (Ici t) =
      (gaussianReal 0 1).real (Ici ((t - m) / Real.sqrt (v : ℝ))) := by
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf m hv t,
      TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub]
    congr 1
    ring
  rw [hstd]
  exact measureReal_Ici_stdGaussian_le_mills ha

/-- Two-sided Mills' ratio upper bound for `|Z|` with `Z ∼ N(0, 1)` and `a > 0`. -/
theorem measureReal_abs_ge_stdGaussian_le_mills {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 1).real {z : ℝ | a ≤ |z|} ≤
      2 * ((a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2)) := by
  have hsub : {z : ℝ | a ≤ |z|} ⊆ Ici a ∪ Iic (-a) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, le_abs] at hz
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr (show z ≤ -a by linarith)
  have hneg : (gaussianReal 0 1).real (Iic (-a)) = (gaussianReal 0 1).real (Ici a) := by
    rw [← cdf_eq_real, TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero a]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub]
  calc (gaussianReal 0 1).real {z : ℝ | a ≤ |z|}
      ≤ (gaussianReal 0 1).real (Ici a ∪ Iic (-a)) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real (Ici a) + (gaussianReal 0 1).real (Iic (-a)) :=
        measureReal_union_le _ _
    _ = 2 * (gaussianReal 0 1).real (Ici a) := by rw [hneg]; ring
    _ ≤ 2 * ((a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left (measureReal_Ici_stdGaussian_le_mills ha) zero_le_two

/-- Two-sided sub-Gaussian tail bound for `|Z|` under `Z ∼ N(0, 1)`:
`Pr[|Z| ≥ a] ≤ 2 * exp (-a ^ 2 / 2)` for every `a ≥ 0`. -/
theorem measureReal_abs_ge_stdGaussian_le_two_exp {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {z : ℝ | a ≤ |z|} ≤ 2 * Real.exp (-(a ^ 2) / 2) := by
  by_cases ha1 : 1 ≤ a
  · refine (measureReal_abs_ge_stdGaussian_le_mills (zero_lt_one.trans_le ha1)).trans ?_
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    have hinv : (a * Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith)
    calc 2 * ((a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2))
        ≤ 2 * (1 * Real.exp (-(a ^ 2) / 2)) := by gcongr
      _ = 2 * Real.exp (-(a ^ 2) / 2) := by ring
  · push Not at ha1
    have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlow : (1 / 2 : ℝ) ≤ Real.exp (-(a ^ 2) / 2) := by
      calc (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ (Real.exp_pos _) (by simpa [one_div] using he12)
        _ = Real.exp (-(1 / 2 : ℝ)) := (Real.exp_neg _).symm
        _ ≤ Real.exp (-(a ^ 2) / 2) := Real.exp_le_exp.2 (by nlinarith)
    exact measureReal_le_one.trans (by linarith)

/-- Elementary Gaussian upper tail lower bound for every `s ≥ 0`:
`exp (-3 / 2) / ((s + 1) * √(2π)) * exp (-s ^ 2 / 2) ≤ (gaussianReal 0 1).real (Ioi s)`. -/
theorem measureReal_Ioi_stdGaussian_ge_div_exp {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-3 / 2) / ((s + 1) * Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2) / 2) ≤
      (gaussianReal 0 1).real (Ioi s) := by
  have hs1 : 0 < s + 1 := by linarith
  have hbase := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (s := s) (t := (s + 1)⁻¹) 1 hs
  refine le_trans ?_ hbase
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsq : (s + (s + 1)⁻¹) ^ 2 ≤ s ^ 2 + 3 := by
    have h1 : s * (s + 1)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hs1]
      linarith
    have h2 : (s + 1)⁻¹ ^ 2 ≤ 1 := by
      have hinv : (s + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [inv_nonneg.2 hs1.le]
    nlinarith
  have hexp : Real.exp (-3 / 2) * Real.exp (-(s ^ 2) / 2) ≤
      Real.exp (-((s + (s + 1)⁻¹) ^ 2 / 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hrew : Real.exp (-3 / 2) / ((s + 1) * Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2) / 2) =
      (s + 1)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-3 / 2) * Real.exp (-(s ^ 2) / 2))) := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [hrew]
  gcongr

/-- Lower bound for the upper tail of `|Z|` under `Z ∼ N(0, 1)` for `s ≥ 0`. -/
theorem measureReal_abs_gt_stdGaussian_ge_div_exp {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-3 / 2) / ((s + 1) * Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2) / 2) ≤
      (gaussianReal 0 1).real {z : ℝ | s < |z|} :=
  (measureReal_Ioi_stdGaussian_ge_div_exp hs).trans
    (measureReal_mono fun z (hz : s < z) ↦ hz.trans_le (le_abs_self z))

end MillsRatio

/-! ### Monotonicity of `Δμ / σ` and Theorem 1 (CEOs Gaussian Model) -/

section TheoremOneGaussian

/-- The normalized mean-gap ratio `Δμ / (σ * √(2 ln D)) = (s ^ 2 / 2 - r ^ 2 / 2) /
√(s ^ 2 * (1 - s ^ 2 / 4))` from Appendix A. -/
@[expose] noncomputable def deltaMuDivSigma (r s : ℝ) : ℝ :=
  (s ^ 2 / 2 - r ^ 2 / 2) / Real.sqrt (s ^ 2 * (1 - s ^ 2 / 4))

/-- Nonnegativity of `deltaMuDivSigma r s` when `0 ≤ r ≤ s`. -/
theorem deltaMuDivSigma_nonneg {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    0 ≤ deltaMuDivSigma r s := by
  unfold deltaMuDivSigma
  have hsq : r ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hr (hr.trans hrs)).2 hrs
  exact div_nonneg (by linarith) (Real.sqrt_nonneg _)

/-- Squared value of `deltaMuDivSigma r s` for `0 < s < 2`. -/
theorem deltaMuDivSigma_sq_eq {r s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    deltaMuDivSigma r s ^ 2 = (s ^ 2 / 2 - r ^ 2 / 2) ^ 2 / (s ^ 2 * (1 - s ^ 2 / 4)) := by
  have hden : 0 < s ^ 2 * (1 - s ^ 2 / 4) := by
    have : s ^ 2 < 4 := by nlinarith
    have : 0 < 1 - s ^ 2 / 4 := by linarith
    positivity
  unfold deltaMuDivSigma
  rw [div_pow, Real.sq_sqrt hden.le]

/-- At distance `s = c * r`, `deltaMuDivSigma r (c * r) * √(2 ln D) = falconnGamma c r D`
(Appendix A). -/
theorem deltaMuDivSigma_mul_eq_falconnGamma {c r : ℝ} {D : ℕ} (hr : 0 < r) (hc : 1 < c)
    (hcr : c * r < 2) :
    deltaMuDivSigma r (c * r) * Real.sqrt (2 * Real.log (D : ℝ)) = falconnGamma c r D := by
  have hc0 : 0 < c := one_pos.trans hc
  have hcr0 : 0 < c * r := mul_pos hc0 hr
  have h4 : 0 < 4 - c ^ 2 * r ^ 2 := by
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ hcr0.le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  have hden : Real.sqrt ((c * r) ^ 2 * (1 - (c * r) ^ 2 / 4)) =
      c * r / 2 * Real.sqrt (4 - c ^ 2 * r ^ 2) := by
    have hrew : (c * r) ^ 2 * (1 - (c * r) ^ 2 / 4) =
        (c * r / 2) ^ 2 * (4 - c ^ 2 * r ^ 2) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold deltaMuDivSigma
  rw [falconnGamma_eq_mul_sqrt, hden]
  have hsqrt4 : Real.sqrt (4 - c ^ 2 * r ^ 2) ≠ 0 := (Real.sqrt_pos.2 h4).ne'
  field_simp [hc0.ne', hr.ne', hsqrt4]

/-- **Appendix A monotonicity**: for `0 < r`, `s ↦ deltaMuDivSigma r s` is strictly increasing
on `[r, 2)`. -/
theorem strictMonoOn_deltaMuDivSigma {r : ℝ} (hr0 : 0 < r) :
    StrictMonoOn (deltaMuDivSigma r) (Ico r 2) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  set u₀ : ℝ := r ^ 2 / 2
  set u₁ : ℝ := s₁ ^ 2 / 2
  set u₂ : ℝ := s₂ ^ 2 / 2
  have hs₁0 : 0 < s₁ := hr0.trans_le hs₁.1
  have hs₂0 : 0 < s₂ := hs₁0.trans hs₁₂
  have hu₀0 : 0 < u₀ := by positivity
  have hu₀1 : u₀ ≤ u₁ := by
    dsimp [u₀, u₁]
    nlinarith [hs₁.1]
  have hu₁₂ : u₁ < u₂ := by
    dsimp [u₁, u₂]
    nlinarith
  have hu₁2 : u₁ < 2 := by
    dsimp [u₁]
    nlinarith [hs₁.2]
  have hu₂2 : u₂ < 2 := by
    dsimp [u₂]
    nlinarith [hs₂.2]
  have hden₁ : 0 < u₁ * (2 - u₁) := mul_pos (hu₀0.trans_le hu₀1) (by linarith)
  have hden₂ : 0 < u₂ * (2 - u₂) := mul_pos (hu₀0.trans (hu₀1.trans_lt hu₁₂)) (by linarith)
  have hrew : ∀ s : ℝ, s ^ 2 * (1 - s ^ 2 / 4) = (s ^ 2 / 2) * (2 - s ^ 2 / 2) := fun s ↦ by ring
  unfold deltaMuDivSigma
  rw [hrew s₁, hrew s₂]
  change (u₁ - u₀) / Real.sqrt (u₁ * (2 - u₁)) < (u₂ - u₀) / Real.sqrt (u₂ * (2 - u₂))
  have hnum₁ : 0 ≤ u₁ - u₀ := sub_nonneg.2 hu₀1
  have hnum₂ : 0 < u₂ - u₀ := sub_pos.2 (hu₀1.trans_lt hu₁₂)
  rw [← sq_lt_sq₀ (div_nonneg hnum₁ (Real.sqrt_nonneg _))
      (div_nonneg hnum₂.le (Real.sqrt_nonneg _)),
    div_pow, div_pow, Real.sq_sqrt hden₁.le, Real.sq_sqrt hden₂.le,
    div_lt_div_iff₀ hden₁ hden₂]
  -- Exact algebraic factorization showing positivity for all `0 < u₀ ≤ u₁ < u₂ < 2`.
  have hdiff :
      (u₂ - u₀) ^ 2 * (u₁ * (2 - u₁)) - (u₁ - u₀) ^ 2 * (u₂ * (2 - u₂)) =
        (u₂ - u₁) * ((u₁ - u₀) * ((2 - u₂) * u₀ + (u₂ - u₀)) +
          (u₂ - u₀) * ((2 - u₁) * u₀ + (u₁ - u₀))) := by
    ring
  have hterm1 : 0 ≤ (u₁ - u₀) * ((2 - u₂) * u₀ + (u₂ - u₀)) :=
    mul_nonneg hnum₁ (by nlinarith)
  have hterm2 : 0 < (u₂ - u₀) * ((2 - u₁) * u₀ + (u₁ - u₀)) :=
    mul_pos hnum₂ (by nlinarith)
  have hpos : 0 < (u₂ - u₀) ^ 2 * (u₁ * (2 - u₁)) - (u₁ - u₀) ^ 2 * (u₂ * (2 - u₂)) := by
    rw [hdiff]
    exact mul_pos (sub_pos.2 hu₁₂) (by linarith)
  linarith

/-- The Mills' ratio upper bound `a ↦ (a * √(2π))⁻¹ * exp (-a ^ 2 / 2)` is strictly decreasing
on `(0, ∞)`. -/
theorem strictAntiOn_millsBound :
    StrictAntiOn (fun a : ℝ ↦ (a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2))
      (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have h1 : (b * Real.sqrt (2 * Real.pi))⁻¹ < (a * Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_strictAnti₀ (by positivity) (mul_lt_mul_of_pos_right hab (by positivity))
  have h2 : Real.exp (-(b ^ 2) / 2) < Real.exp (-(a ^ 2) / 2) := by
    rw [Real.exp_lt_exp]
    nlinarith
  exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)

/-- **Theorem 1, close-point bound (`thm:main`, Section 3.2 & Appendix A)** under the asymptotic
CEOs Gaussian law `X ∼ N(⟪x, q⟫ * √(2 ln D), 1 - ⟪x, q⟫ ^ 2)`:
for `‖x‖ = ‖q‖ = 1` with `‖x - q‖ ≤ r` (`0 < r`), `Pr[X ≥ t] ≥ q₁ = 1 / 2`. -/
theorem theorem_one_close_gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x q : E} {r : ℝ} {D : ℕ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) (hr : 0 < r)
    (hnear : ‖x - q‖ ≤ r) :
    falconnQ1 ≤ (gaussianReal (ceosMean x q D) (ceosVar x q)).real
      (Ici (falconnThreshold r D)) := by
  have hlog : 0 ≤ Real.sqrt (2 * Real.log (D : ℝ)) := Real.sqrt_nonneg _
  have hinner : 1 - r ^ 2 / 2 ≤ ⟪x, q⟫ :=
    (norm_sub_le_iff_one_sub_half_sq_le_inner hx hq hr.le).1 hnear
  have htm : falconnThreshold r D ≤ ceosMean x q D := by
    rw [falconnThreshold_eq_mul_sqrt, ceosMean_eq_inner_mul_sqrt]
    exact mul_le_mul_of_nonneg_right hinner hlog
  by_cases hv : ceosVar x q = 0
  · rw [hv, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_mem htm, Pi.one_apply, ENNReal.toReal_one, falconnQ1_eq_half]
    norm_num
  · rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf _ hv, falconnQ1_eq_half,
      ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (div_nonneg (sub_nonneg.2 htm) (Real.sqrt_nonneg _))

/-- **Theorem 1, far-point bound (`thm:main`, Section 3.2 & Appendix A)** under the asymptotic
CEOs Gaussian law `Y ∼ N(⟪y, q⟫ * √(2 ln D), 1 - ⟪y, q⟫ ^ 2)`:
for `‖y‖ = ‖q‖ = 1` with `c * r ≤ ‖y - q‖` (`0 < r`, `1 < c`, `c * r < 2`, `1 < D`),
`Pr[Y ≥ t] ≤ q₂ = (γ * √(2π))⁻¹ * exp (-γ ^ 2 / 2)`. -/
theorem theorem_one_far_gaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y q : E} {c r : ℝ} {D : ℕ} (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) (hr : 0 < r) (hc : 1 < c)
    (hcr : c * r < 2) (hD : 1 < D) (hfar : c * r ≤ ‖y - q‖) :
    (gaussianReal (ceosMean y q D) (ceosVar y q)).real
      (Ici (falconnThreshold r D)) ≤ falconnQ2 c r D := by
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  have hsqrtLog : 0 < Real.sqrt (2 * Real.log (D : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hle2 : ‖y - q‖ ≤ 2 := norm_sub_le_two_of_norm_eq_one hy hq
  rcases eq_or_lt_of_le hle2 with heq2 | hlt2
  · -- Antipodal boundary `‖y - q‖ = 2`: `⟪y, q⟫ = -1`, variance is `0`, `mean < t`, prob is `0`.
    have hinner : ⟪y, q⟫ = -1 := by
      rw [inner_eq_one_sub_half_norm_sub_sq hy hq, heq2]
      norm_num
    have hv0 : ceosVar y q = 0 := by
      apply NNReal.coe_injective
      rw [ceosVar_coe_of_norm_eq_one hy hq, hinner]
      norm_num
    have hlt : ceosMean y q D < falconnThreshold r D := by
      rw [ceosMean_eq_inner_mul_sqrt, falconnThreshold_eq_mul_sqrt, hinner]
      have h1 : (-1 : ℝ) < 1 - r ^ 2 / 2 := by nlinarith
      exact mul_lt_mul_of_pos_right h1 hsqrtLog
    rw [hv0, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (not_le.2 hlt), ENNReal.toReal_zero]
    exact (falconnQ2_pos hr hc hcr hD).le
  · -- Nondegenerate interior `c * r ≤ ‖y - q‖ < 2`.
    have hvar_eq : (ceosVar y q : ℝ) = ‖y - q‖ ^ 2 * (1 - ‖y - q‖ ^ 2 / 4) := by
      rw [ceosVar_coe_of_norm_eq_one hy hq, one_sub_inner_sq_eq hy hq]
    have hny_pos : 0 < ‖y - q‖ := (mul_pos (one_pos.trans hc) hr).trans_le hfar
    have hvar_pos : 0 < (ceosVar y q : ℝ) := by
      rw [hvar_eq]
      have h4 : 0 < 1 - ‖y - q‖ ^ 2 / 4 := by nlinarith
      positivity
    have hv_ne : ceosVar y q ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at hvar_pos
      exact lt_irrefl 0 hvar_pos
    have hgap : falconnThreshold r D - ceosMean y q D =
        (‖y - q‖ ^ 2 / 2 - r ^ 2 / 2) * Real.sqrt (2 * Real.log (D : ℝ)) := by
      rw [falconnThreshold_eq_mul_sqrt, ceosMean_eq_inner_mul_sqrt,
        inner_eq_one_sub_half_norm_sub_sq hy hq]
      ring
    have hmt : ceosMean y q D < falconnThreshold r D := by
      rw [← sub_pos, hgap]
      have hnr : r < ‖y - q‖ := lt_of_lt_of_le (by nlinarith) hfar
      have hsq : 0 < ‖y - q‖ ^ 2 / 2 - r ^ 2 / 2 := by nlinarith
      exact mul_pos hsq hsqrtLog
    have hstd_eq : (falconnThreshold r D - ceosMean y q D) / Real.sqrt (ceosVar y q : ℝ) =
        deltaMuDivSigma r ‖y - q‖ * Real.sqrt (2 * Real.log (D : ℝ)) := by
      rw [hgap, hvar_eq, deltaMuDivSigma, mul_div_right_comm]
    have hγ_le : falconnGamma c r D ≤
        (falconnThreshold r D - ceosMean y q D) / Real.sqrt (ceosVar y q : ℝ) := by
      rw [hstd_eq, ← deltaMuDivSigma_mul_eq_falconnGamma hr hc hcr]
      have hmono := (strictMonoOn_deltaMuDivSigma hr).monotoneOn
        ⟨by nlinarith, hcr⟩ ⟨by nlinarith, hlt2⟩ hfar
      exact mul_le_mul_of_nonneg_right hmono hsqrtLog.le
    have hγ_pos : 0 < falconnGamma c r D := falconnGamma_pos hr hc hcr hD
    have hmills := measureReal_Ici_gaussianReal_le_mills hv_ne hmt
    have hanti := strictAntiOn_millsBound.antitoneOn hγ_pos (hγ_pos.trans_le hγ_le) hγ_le
    exact hmills.trans hanti

/-- Whenever `1 ≤ falconnGamma c r D`, we have `falconnQ2 c r D < falconnQ1 = 1 / 2`
(Theorem 1, `thm:main`). -/
theorem falconnQ2_lt_falconnQ1_of_one_le_gamma {c r : ℝ} {D : ℕ}
    (hγ : 1 ≤ falconnGamma c r D) :
    falconnQ2 c r D < falconnQ1 := by
  have hγpos : 0 < falconnGamma c r D := zero_lt_one.trans_le hγ
  have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt zero_le_two]
    nlinarith [Real.pi_gt_three]
  have hden : 2 < falconnGamma c r D * Real.sqrt (2 * Real.pi) := by
    nlinarith
  have hinv : (falconnGamma c r D * Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ zero_lt_two hden
  have hexp : Real.exp (-(falconnGamma c r D) ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (falconnGamma c r D)])
  rw [falconnQ2_eq_mills, falconnQ1_eq_half]
  calc (falconnGamma c r D * Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(falconnGamma c r D) ^ 2 / 2)
      ≤ (falconnGamma c r D * Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ < 1 / 2 := by simpa using hinv

/-- For `0 < r`, `1 < c`, `c * r < 2`, `falconnGamma c r D → ∞` as `D → ∞`. -/
theorem tendsto_falconnGamma_atTop {c r : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    Tendsto (fun D : ℕ ↦ falconnGamma c r D) atTop atTop := by
  have hc0 : 0 < c := one_pos.trans hc
  have h1 : 0 < 1 - 1 / c ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos hc0 2)]
    nlinarith
  have h4 : 0 < 4 - c ^ 2 * r ^ 2 := by
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ (mul_pos hc0 hr).le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  have hcoeff : 0 < c * r * (1 - 1 / c ^ 2) / Real.sqrt (4 - c ^ 2 * r ^ 2) := by positivity
  have hlog : Tendsto (fun D : ℕ ↦ Real.sqrt (2 * Real.log (D : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two)
  exact hlog.const_mul_atTop hcoeff

/-- For sufficiently large `D`, `falconnQ2 c r D < falconnQ1 = 1 / 2` (Theorem 1). -/
theorem eventually_falconnQ2_lt_falconnQ1 {c r : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    ∀ᶠ D : ℕ in atTop, falconnQ2 c r D < falconnQ1 := by
  filter_upwards [(tendsto_falconnGamma_atTop hr hc hcr).eventually_ge_atTop 1] with D hD
  exact falconnQ2_lt_falconnQ1_of_one_le_gamma hD

end TheoremOneGaussian

/-! ### Section 3.3: Algebraic Formulas for `q₂`, `ρ`, `ρ'`, and Parameter Bounds -/

section ExponentAnalysis

/-- Exact identity `ln(1 / q₂) = ln(√(2π)) + ln γ + γ ^ 2 / 2` (Section 3.3). -/
theorem log_inv_falconnQ2_eq {c r : ℝ} {D : ℕ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2)
    (hD : 1 < D) :
    Real.log (1 / falconnQ2 c r D) =
      Real.log (Real.sqrt (2 * Real.pi)) + Real.log (falconnGamma c r D) +
        (falconnGamma c r D) ^ 2 / 2 := by
  have hγ : 0 < falconnGamma c r D := falconnGamma_pos hr hc hcr hD
  have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hq : 1 / falconnQ2 c r D =
      (falconnGamma c r D * Real.sqrt (2 * Real.pi)) *
        Real.exp ((falconnGamma c r D) ^ 2 / 2) := by
    rw [falconnQ2_eq_mills, one_div, mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg]
  rw [hq, Real.log_mul (mul_pos hγ hπ).ne' (Real.exp_pos _).ne',
    Real.log_mul hγ.ne' hπ.ne', Real.log_exp]
  ring

/-- Exact identity `γ ^ 2 / 2 = ((1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1)) * ln D`
(Section 3.3). -/
theorem falconnGamma_sq_div_two_eq {c r : ℝ} {D : ℕ} (hr : 0 < r) (hc : 1 < c)
    (hcr : c * r < 2) (hD : 1 < D) :
    (falconnGamma c r D) ^ 2 / 2 =
      (1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1) * Real.log (D : ℝ) := by
  have hc0 : 0 < c := one_pos.trans hc
  have hcr0 : 0 < c * r := mul_pos hc0 hr
  have h4 : 0 < 4 - c ^ 2 * r ^ 2 := by
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ hcr0.le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD.le)
  rw [falconnGamma_eq_mul_sqrt, mul_pow, div_pow, Real.sq_sqrt h4.le, Real.sq_sqrt (by positivity)]
  have hden : 4 / (c ^ 2 * r ^ 2) - 1 = (4 - c ^ 2 * r ^ 2) / (c ^ 2 * r ^ 2) := by
    field_simp [hc0.ne', hr.ne']
  rw [hden]
  field_simp [hc0.ne', hr.ne', h4.ne']

/-- Asymptotic growth of `ln(1 / q₂) / ln D`:
`lim_{D → ∞} ln(1 / falconnQ2 c r D) / ln D = (1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1)`
(Section 3.3). -/
theorem tendsto_log_inv_falconnQ2_div_log {c r : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    Tendsto (fun D : ℕ ↦ Real.log (1 / falconnQ2 c r D) / Real.log (D : ℝ)) atTop
      (𝓝 ((1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1))) := by
  set α : ℝ := (1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1)
  have hlog_top : Tendsto (fun D : ℕ ↦ Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun D : ℕ ↦ Real.log (Real.sqrt (2 * Real.pi)) / Real.log (D : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hγ_top : Tendsto (fun D : ℕ ↦ falconnGamma c r D) atTop atTop :=
    tendsto_falconnGamma_atTop hr hc hcr
  have hlogγ_div_γ2 : Tendsto (fun D : ℕ ↦ Real.log (falconnGamma c r D) /
      ((falconnGamma c r D) ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x ^ (2 : ℝ))) atTop (𝓝 (2 * 0)) :=
      h1.const_mul 2
    rw [mul_zero] at h2
    refine (h2.comp hγ_top).congr' ?_
    filter_upwards [hγ_top.eventually_gt_atTop 0] with D hD
    simp only [Function.comp_apply, Real.rpow_two]
    ring
  have hlogγ_div_log : Tendsto (fun D : ℕ ↦ Real.log (falconnGamma c r D) / Real.log (D : ℝ))
      atTop (𝓝 0) := by
    have hmul := hlogγ_div_γ2.const_mul α
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with D hD
    have hlogD : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hD)).ne'
    have hγ2 : (falconnGamma c r D) ^ 2 / 2 = α * Real.log (D : ℝ) :=
      falconnGamma_sq_div_two_eq hr hc hcr hD
    have hγpos : 0 < falconnGamma c r D := falconnGamma_pos hr hc hcr hD
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hγ2
      linarith [sq_pos_of_pos hγpos]
    rw [hγ2]
    field_simp [hlogD, hα_ne]
  have hsum : Tendsto (fun D : ℕ ↦
      Real.log (Real.sqrt (2 * Real.pi)) / Real.log (D : ℝ) +
      Real.log (falconnGamma c r D) / Real.log (D : ℝ) + α) atTop (𝓝 (0 + 0 + α)) :=
    (hconst.add hlogγ_div_log).add tendsto_const_nhds
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with D hD
  have hlogD : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hD)).ne'
  have hγ2 : (falconnGamma c r D) ^ 2 / 2 = α * Real.log (D : ℝ) :=
    falconnGamma_sq_div_two_eq hr hc hcr hD
  rw [log_inv_falconnQ2_eq hr hc hcr hD, hγ2]
  field_simp [hlogD]

/-- **Section 3.2 (line 525)**: as `D → ∞`, `lshExponent falconnQ1 (falconnQ2 c r D) → 0`, so for
sufficiently large `D`, `ln(1 / q₁) / ln(1 / q₂) < 1 / c ^ 2`. -/
theorem tendsto_lshExponent_falconnQ1_falconnQ2_zero {c r : ℝ} (hr : 0 < r) (hc : 1 < c)
    (hcr : c * r < 2) :
    Tendsto (fun D : ℕ ↦ lshExponent falconnQ1 (falconnQ2 c r D)) atTop (𝓝 0) := by
  have hc0 : 0 < c := one_pos.trans hc
  have hα : 0 < (1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1) := by
    have h1 : 0 < 1 - 1 / c ^ 2 := by
      rw [sub_pos, div_lt_one (pow_pos hc0 2)]
      nlinarith
    have h2 : 0 < 4 / (c ^ 2 * r ^ 2) - 1 := by
      rw [sub_pos, one_lt_div (by positivity)]
      have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ (mul_pos hc0 hr).le (by positivity)).2 hcr
      nlinarith [mul_pow c r 2]
    positivity
  have hlog_top : Tendsto (fun D : ℕ ↦ Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun D : ℕ ↦ Real.log (1 / falconnQ2 c r D)) atTop atTop := by
    have hmul := (tendsto_log_inv_falconnQ2_div_log hr hc hcr).pos_mul_atTop hα hlog_top
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with D hD
    have hlogD : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hD)).ne'
    exact div_mul_cancel₀ _ hlogD
  have hlim := tendsto_const_nhds (x := Real.log (1 / falconnQ1)) |>.div_atTop hden
  refine hlim.congr fun D ↦ ?_
  rw [lshExponent_eq_neg_log_div, one_div, one_div, Real.log_inv, Real.log_inv]

/-- For sufficiently large `D`, `lshExponent falconnQ1 (falconnQ2 c r D) < 1 / c ^ 2`
(Section 3.2). -/
theorem eventually_lshExponent_falconnQ1_falconnQ2_lt {c r : ℝ} (hr : 0 < r) (hc : 1 < c)
    (hcr : c * r < 2) :
    ∀ᶠ D : ℕ in atTop, lshExponent falconnQ1 (falconnQ2 c r D) < 1 / c ^ 2 := by
  have hc0 : 0 < c := one_pos.trans hc
  exact (tendsto_lshExponent_falconnQ1_falconnQ2_zero hr hc hcr).eventually
    (Iio_mem_nhds (by positivity))

/-- Simplified form `falconnRho c r = (1 / c ^ 2) * ((4 - c ^ 2 * r ^ 2) / (4 - r ^ 2))`. -/
theorem falconnRho_eq {c r : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    falconnRho c r = (1 / c ^ 2) * ((4 - c ^ 2 * r ^ 2) / (4 - r ^ 2)) := by
  have hc0 : 0 < c := one_pos.trans hc
  have hr2 : r < 2 := by nlinarith
  have h4r : 4 - r ^ 2 ≠ 0 := by nlinarith
  rw [falconnRho_eq_ratio]
  field_simp [hc0.ne', hr.ne', h4r]

/-- `falconnRho c r > 0` for `0 < r`, `1 < c`, `c * r < 2`. -/
theorem falconnRho_pos {c r : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    0 < falconnRho c r := by
  rw [falconnRho_eq hr hc hcr]
  have hc0 : 0 < c := one_pos.trans hc
  have h4cr : 0 < 4 - c ^ 2 * r ^ 2 := by
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ (mul_pos hc0 hr).le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  have h4r : 0 < 4 - r ^ 2 := by nlinarith
  positivity

/-- For `0 < r`, `1 < c`, `c * r < 2`, `falconnRho c r < 1 / c ^ 2`. -/
theorem falconnRho_lt_inv_sq {c r : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    falconnRho c r < 1 / c ^ 2 := by
  rw [falconnRho_eq hr hc hcr]
  have hc0 : 0 < c := one_pos.trans hc
  have h4r : 0 < 4 - r ^ 2 := by nlinarith
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hlt : (4 - c ^ 2 * r ^ 2) / (4 - r ^ 2) < 1 := by
    rw [div_lt_one h4r]
    nlinarith [sq_pos_of_pos hr]
  nlinarith [one_div_pos.2 (pow_pos hc0 2)]

/-- At orthogonal far distance `c * r = √2`, `falconnRho c r = 1 / (2 * c ^ 2 - 1)`
(matching the optimal spherical LSH exponent). -/
theorem falconnRho_of_mul_eq_sqrt_two {c r : ℝ} (hr : 0 < r) (hc : 1 < c)
    (hcr : c * r = Real.sqrt 2) :
    falconnRho c r = 1 / (2 * c ^ 2 - 1) := by
  have hc0 : 0 < c := one_pos.trans hc
  have hlt2 : c * r < 2 := by
    rw [hcr]
    rw [Real.sqrt_lt' zero_lt_two]
    norm_num
  rw [falconnRho_eq hr hc hlt2]
  have hsq : c ^ 2 * r ^ 2 = 2 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hcr
    rw [mul_pow, Real.sq_sqrt zero_le_two] at h
    exact h
  have hr2 : r ^ 2 = 2 / c ^ 2 := by
    field_simp [hc0.ne']
    linarith
  have hden2 : 2 * c ^ 2 - 1 ≠ 0 := by nlinarith
  have h4r : 4 - 2 / c ^ 2 = 2 * (2 * c ^ 2 - 1) / c ^ 2 := by
    field_simp [hc0.ne']
    ring
  rw [hsq, hr2, h4r]
  field_simp [hc0.ne', hden2]
  ring

/-- Strictly smaller algebraic relation `falconnPlusRho c r < falconnRho c r` (Section 3.3). -/
theorem falconnPlusRho_lt_falconnRho {c r : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    falconnPlusRho c r < falconnRho c r := by
  have hρ := falconnRho_pos hr hc hcr
  have hc0 : 0 < c := one_pos.trans hc
  have hsq : 0 < (1 - 1 / c ^ 2) ^ 2 := by
    have h1 : 0 < 1 - 1 / c ^ 2 := by
      rw [sub_pos, div_lt_one (pow_pos hc0 2)]
      nlinarith
    positivity
  rw [falconnPlusRho_eq_div]
  exact div_lt_self hρ (by linarith)

/-- Small-radius limit of Falconn's exponent: `lim_{r → 0⁺} falconnRho c r = 1 / c ^ 2`
(Section 2.2). -/
theorem tendsto_falconnRho_zero {c : ℝ} (hc : 1 < c) :
    Tendsto (fun r : ℝ ↦ falconnRho c r) (𝓝[>] 0) (𝓝 (1 / c ^ 2)) := by
  have hc0 : 0 < c := one_pos.trans hc
  have hlim : Tendsto (fun r : ℝ ↦ (1 / c ^ 2) * ((4 - c ^ 2 * r ^ 2) / (4 - r ^ 2)))
      (𝓝[>] 0) (𝓝 ((1 / c ^ 2) * ((4 - c ^ 2 * 0 ^ 2) / (4 - 0 ^ 2)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : ContinuousAt
        (fun r : ℝ ↦ (1 / c ^ 2) * ((4 - c ^ 2 * r ^ 2) / (4 - r ^ 2))) 0 := by
      fun_prop (disch := norm_num)
    exact hcont.tendsto
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    div_self (show (4 : ℝ) ≠ 0 by norm_num), mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 / c by positivity)] with r hr
  have hcr : c * r < 2 := by
    calc c * r < c * (2 / c) := mul_lt_mul_of_pos_left hr.2 hc0
      _ = 2 := mul_div_cancel₀ 2 hc0.ne'
  exact (falconnRho_eq hr.1 hc hcr).symm

/-- Small-radius limit of `falconnPlusRho c r`:
`lim_{r → 0⁺} falconnPlusRho c r = 1 / (2 * c ^ 2 - 2 + 1 / c ^ 2)` (Section 3.3, line 543). -/
theorem tendsto_falconnPlusRho_zero {c : ℝ} (hc : 1 < c) :
    Tendsto (fun r : ℝ ↦ falconnPlusRho c r) (𝓝[>] 0)
      (𝓝 (1 / (2 * c ^ 2 - 2 + 1 / c ^ 2))) := by
  have hc0 : 0 < c := one_pos.trans hc
  have hden : 1 + (1 - 1 / c ^ 2) ^ 2 ≠ 0 := by positivity
  have hlim := (tendsto_falconnRho_zero hc).div_const (1 + (1 - 1 / c ^ 2) ^ 2)
  have heq : 1 / c ^ 2 / (1 + (1 - 1 / c ^ 2) ^ 2) = 1 / (2 * c ^ 2 - 2 + 1 / c ^ 2) := by
    have h2 : 2 * c ^ 2 - 2 + 1 / c ^ 2 ≠ 0 := by
      have : 0 < 2 * c ^ 2 - 2 := by nlinarith
      positivity
    rw [div_div]
    congr 1
    field_simp [hc0.ne']
    ring
  rwa [heq] at hlim

/-- **Section 3.3 hypothetical independent-product exponent limit**: if
`p₁(D) = D ^ (-1 / (4 / r ^ 2 - 1))` and `p₂(D) = D ^ (-1 / (4 / (c ^ 2 * r ^ 2) - 1))`, then
`lshExponent (q₁ * p₁ D) (q₂ D * p₂ D)` converges to `falconnPlusRho c r` as `D → ∞`. (See
`CrossPolytope.lean` for the proof that the actual cross-polytope bucket filter does not realize
the product `q₂ * p₂`.) -/
theorem tendsto_lshExponent_falconnPlus_product {c r : ℝ} (hr : 0 < r) (hc : 1 < c)
    (hcr : c * r < 2) :
    Tendsto (fun D : ℕ ↦
      lshExponent (falconnQ1 * (D : ℝ) ^ (-(1 / (4 / r ^ 2 - 1))))
        (falconnQ2 c r D * (D : ℝ) ^ (-(1 / (4 / (c ^ 2 * r ^ 2) - 1)))))
      atTop (𝓝 (falconnPlusRho c r)) := by
  have hc0 : 0 < c := one_pos.trans hc
  set a₁ : ℝ := 1 / (4 / r ^ 2 - 1)
  set a₂ : ℝ := 1 / (4 / (c ^ 2 * r ^ 2) - 1)
  set b₂ : ℝ := (1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1)
  have h4r : 0 < 4 / r ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (pow_pos hr 2)]
    nlinarith
  have h4cr : 0 < 4 / (c ^ 2 * r ^ 2) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ (mul_pos hc0 hr).le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  have hlog_top : Tendsto (fun D : ℕ ↦ Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun D : ℕ ↦
      Real.log (1 / (falconnQ1 * (D : ℝ) ^ (-a₁))) / Real.log (D : ℝ))
      atTop (𝓝 a₁) := by
    have h0 : Tendsto (fun D : ℕ ↦ Real.log (1 / falconnQ1) / Real.log (D : ℝ) + a₁)
        atTop (𝓝 (0 + a₁)) :=
      (tendsto_const_nhds.div_atTop hlog_top).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with D hD
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD)
    have hlogD : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hD)).ne'
    have hq1 : (0 : ℝ) < falconnQ1 := by rw [falconnQ1_eq_half]; norm_num
    rw [one_div, one_div, mul_inv,
      Real.log_mul (inv_ne_zero hq1.ne') (inv_ne_zero (Real.rpow_pos_of_pos hDpos _).ne'),
      Real.log_inv, Real.log_inv, Real.log_rpow hDpos]
    field_simp [hlogD]
  have hden : Tendsto (fun D : ℕ ↦
      Real.log (1 / (falconnQ2 c r D * (D : ℝ) ^ (-a₂))) / Real.log (D : ℝ))
      atTop (𝓝 (b₂ + a₂)) := by
    have h0 : Tendsto (fun D : ℕ ↦
        Real.log (1 / falconnQ2 c r D) / Real.log (D : ℝ) + a₂)
        atTop (𝓝 (b₂ + a₂)) :=
      (tendsto_log_inv_falconnQ2_div_log hr hc hcr).add tendsto_const_nhds
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with D hD
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD)
    have hlogD : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hD)).ne'
    have hq2 : 0 < falconnQ2 c r D := falconnQ2_pos hr hc hcr hD
    rw [one_div, one_div, mul_inv,
      Real.log_mul (inv_ne_zero hq2.ne') (inv_ne_zero (Real.rpow_pos_of_pos hDpos _).ne'),
      Real.log_inv, Real.log_inv, Real.log_rpow hDpos]
    field_simp [hlogD]
  have hden_pos : b₂ + a₂ ≠ 0 := by positivity
  have hquot : Tendsto (fun D : ℕ ↦
      (Real.log (1 / (falconnQ1 * (D : ℝ) ^ (-a₁))) / Real.log (D : ℝ)) /
      (Real.log (1 / (falconnQ2 c r D * (D : ℝ) ^ (-a₂))) / Real.log (D : ℝ)))
      atTop (𝓝 (a₁ / (b₂ + a₂))) :=
    hnum.div hden hden_pos
  have hlim_eq : a₁ / (b₂ + a₂) = falconnPlusRho c r := by
    dsimp [a₁, a₂, b₂]
    rw [falconnPlusRho_eq_div, falconnRho_eq_ratio]
    have h1 : 1 + (1 - 1 / c ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp [h4r.ne', h4cr.ne', h1]
    ring
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with D hD
  have hlogD : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hD)).ne'
  rw [lshExponent_eq_neg_log_div, one_div, one_div, Real.log_inv, Real.log_inv,
    div_div_div_cancel_right₀ hlogD]

/-- **Section 3.3 (Discussion on the lower bound, lines 581–587)**: with `l > 0` concatenated
hashes, the parameter choice `D = n ^ (ρ * (4 / r ^ 2 - 1) / l)` satisfies `D ≤ n ^ ρ` if and
only if `r ≥ 2 / √(1 + l)`. -/
theorem rpow_paramD_le_iff {n ρ r l : ℝ} (hn : 1 < n) (hρ : 0 < ρ) (hr : 0 < r) (hl : 0 < l) :
    n ^ (ρ * (4 / r ^ 2 - 1) / l) ≤ n ^ ρ ↔ 2 / Real.sqrt (1 + l) ≤ r := by
  have h1 : n ^ (ρ * (4 / r ^ 2 - 1) / l) ≤ n ^ ρ ↔ ρ * (4 / r ^ 2 - 1) / l ≤ ρ :=
    Real.rpow_le_rpow_left_iff hn
  rw [h1, div_le_iff₀ hl, mul_le_mul_iff_right₀ hρ, sub_le_iff_le_add, div_le_iff₀ (pow_pos hr 2)]
  have hsq : 2 / Real.sqrt (1 + l) ≤ r ↔ (2 / Real.sqrt (1 + l)) ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ (by positivity) hr.le).symm
  rw [hsq, div_pow, Real.sq_sqrt (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Section 3.3 equation (line 583)**: `(1 + (1 - 1 / c ^ 2) ^ 2) / (4 / (c ^ 2 * r ^ 2) - 1) =
1 / (falconnPlusRho c r * (4 / r ^ 2 - 1))`. -/
theorem falconnPlusRho_param_identity {c r : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) :
    (1 + (1 - 1 / c ^ 2) ^ 2) / (4 / (c ^ 2 * r ^ 2) - 1) =
      1 / (falconnPlusRho c r * (4 / r ^ 2 - 1)) := by
  have hc0 : 0 < c := one_pos.trans hc
  have h4r : 0 < 4 / r ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (pow_pos hr 2)]
    nlinarith
  have h4cr : 0 < 4 / (c ^ 2 * r ^ 2) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ (mul_pos hc0 hr).le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  have h1 : 1 + (1 - 1 / c ^ 2) ^ 2 ≠ 0 := by positivity
  have h4r' : 4 - r ^ 2 ≠ 0 := by nlinarith
  have h4cr' : 4 - c ^ 2 * r ^ 2 ≠ 0 := by
    have : (c * r) ^ 2 < 2 ^ 2 := (sq_lt_sq₀ (mul_pos hc0 hr).le (by positivity)).2 hcr
    nlinarith [mul_pow c r 2]
  rw [falconnPlusRho_eq_div, falconnRho_eq_ratio]
  field_simp [h4r.ne', h4cr.ne', h1, h4r', h4cr']

end ExponentAnalysis

/-! ### Appendix B: Existence and Uniqueness of Theoretical LSF Global Threshold -/

section TheoreticalLSFThreshold

/-- **Appendix B (line 993)**: for `0 < α < 4 * D ^ 2` (`D ≥ 1`), there exists a unique global
threshold `t_u : ℝ` such that `(Pr_{Z ∼ N(0, 1)}[Z ≥ t_u]) ^ 2 = α / (4 * D ^ 2)`. -/
theorem existsUnique_theoreticalLSF_threshold {α : ℝ} {D : ℕ} (hD : 0 < D) (hα0 : 0 < α)
    (hα1 : α < 4 * (D : ℝ) ^ 2) :
    ∃! t : ℝ, ((gaussianReal 0 1).real (Ici t)) ^ 2 = α / (4 * (D : ℝ) ^ 2) := by
  have hDpos : (0 : ℝ) < 4 * (D : ℝ) ^ 2 := by positivity
  set p : ℝ := Real.sqrt (α / (4 * (D : ℝ) ^ 2))
  have hp0 : 0 < p := Real.sqrt_pos.2 (div_pos hα0 hDpos)
  have hp1 : p < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact (div_lt_one hDpos).2 hα1
  have hy : 1 - 2 * p ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨Real.sqrt 2 * Real.erfInv (1 - 2 * p), ?_, ?_⟩
  · have htail : (gaussianReal 0 1).real (Ici (Real.sqrt 2 * Real.erfInv (1 - 2 * p))) = p := by
      rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero,
        TauCeti.Probability.cdf_gaussianReal_zero_one]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub, neg_div, TauCeti.Real.erf_neg,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne', Real.erf_erfInv hy]
      ring
    dsimp only
    rw [htail, Real.sq_sqrt (div_pos hα0 hDpos).le]
  · intro t ht
    have htail_nonneg : 0 ≤ (gaussianReal 0 1).real (Ici t) := measureReal_nonneg
    have htail_eq : (gaussianReal 0 1).real (Ici t) = p := by
      have hsq : ((gaussianReal 0 1).real (Ici t)) ^ 2 = p ^ 2 := by
        rw [ht, Real.sq_sqrt (div_pos hα0 hDpos).le]
      nlinarith
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero,
      TauCeti.Probability.cdf_gaussianReal_zero_one] at htail_eq
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub, neg_div,
      TauCeti.Real.erf_neg] at htail_eq
    have herf : TauCeti.Real.erf (t / Real.sqrt 2) = 1 - 2 * p := by linarith
    have hinv : t / Real.sqrt 2 = Real.erfInv (1 - 2 * p) :=
      ((Real.erfInv_eq_iff hy).2 herf).symm
    rw [← hinv, mul_div_cancel₀ _ (Real.sqrt_pos.2 zero_lt_two).ne']

end TheoreticalLSFThreshold

end Papers.arxiv_2206_01382

end
