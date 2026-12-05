module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Seifi, Amir K. Khandani, "Diversity
   Multiplexing Trade-off and Selection Gain in Media-Based Modulation", arXiv:2202.02882 (v1),
   https://arxiv.org/abs/2202.02882. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2202_02882.Defs
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gauss Hypergeometric Closed Form and Tight Upper Bound for Exact MBM PEP

This module formalizes the Gauss hypergeometric representation of the exact ensemble pairwise
error probability (PEP) and its tight elementary upper bound from Section 4 of Seifi and
Khandani (`arXiv:2202.02882v1`).

## Main declarations

- `Papers.arxiv_2202_02882.exactPEPHypergeom` and
  `Papers.arxiv_2202_02882.exactPEPIntegral_eq_exactPEPHypergeom`: closed-form representation of
  $\overline{\phi(\mathbf{h}_0, \mathbf{h}_i)}$ in terms of ${}_2F_1(1, \frac{n+1}{2};
  \frac{n+2}{2}; \frac{1}{1+c})$ (equation `(134)`).
- `Papers.arxiv_2202_02882.pepTightUpperBound`,
  `Papers.arxiv_2202_02882.one_le_ordinaryHypergeometric_one_and_le`,
  `Papers.arxiv_2202_02882.lowerBound_le_exactPEPHypergeom`,
  `Papers.arxiv_2202_02882.exactPEPHypergeom_le_pepTightUpperBound`, and
  `Papers.arxiv_2202_02882.exactPEPIntegral_le_pepTightUpperBound`: tight closed-form upper
  bound and $k = 0$ lower bound on the ensemble PEP (equation `(142)`).

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 4 (, lines 131–145):
    - `\eqref{eq:closed_form}` (line 134): `exactPEPHypergeom`,
      `exactPEPIntegral_eq_exactPEPHypergeom`.
    - `\eqref{eq:tight_upper_bound}` (line 142): `pepTightUpperBound`,
      `one_le_ordinaryHypergeometric_one_and_le`, `exactPEPHypergeom_le_pepTightUpperBound`,
      `exactPEPIntegral_le_pepTightUpperBound`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2202_02882

open scoped NNReal ENNReal Nat Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

/-! ### Gauss Hypergeometric Closed Form of Exact PEP -/

/-- Closed-form Gauss hypergeometric representation of the exact ensemble pairwise error
probability:
$$\overline{\phi(\mathbf{h}_0, \mathbf{h}_i)} =
\frac{\sqrt{c / \pi}\, \Gamma\!\left(\frac{n+1}{2}\right)}
{2 (1 + c)^{(n+1)/2}\, \Gamma\!\left(\frac{n+2}{2}\right)}
\, {}_2F_1\!\left(1, \frac{n+1}{2}; \frac{n+2}{2}; \frac{1}{1+c}\right),$$
where $c = \mathsf{snr} / 2$. -/
noncomputable def exactPEPHypergeom (n : ℕ) (c : ℝ) : ℝ :=
  (Real.sqrt (c / Real.pi) * Real.Gamma (((n : ℝ) + 1) / 2)) /
    (2 * (1 + c) ^ (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 2) / 2)) *
    ordinaryHypergeometric (1 : ℝ) (((n : ℝ) + 1) / 2) (((n : ℝ) + 2) / 2) (1 / (1 + c))

theorem exactPEPHypergeom_def (n : ℕ) (c : ℝ) :
    exactPEPHypergeom n c =
      (Real.sqrt (c / Real.pi) * Real.Gamma (((n : ℝ) + 1) / 2)) /
        (2 * (1 + c) ^ (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 2) / 2)) *
        ordinaryHypergeometric (1 : ℝ) (((n : ℝ) + 1) / 2) (((n : ℝ) + 2) / 2) (1 / (1 + c)) := by
  unfold exactPEPHypergeom; rfl

/-- Change-of-variables representation of $Q(\sqrt{2 c u})$ for $c, u > 0$:
$$Q(\sqrt{2 c u}) = \frac{\sqrt{c}}{2\sqrt{\pi}}
\int_0^\infty u^{1/2} (1 + s)^{-1/2} e^{-c u (1 + s)}\, \mathrm{d}s.$$ -/
private lemma gaussianQ_sqrt_two_mul_eq_integral {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    gaussianQ (Real.sqrt (2 * c * u)) =
      (Real.sqrt c / (2 * Real.sqrt Real.pi)) *
        ∫ s in Ioi (0 : ℝ), u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(c * u * (1 + s))) := by
  have h2cu : 0 < 2 * c * u := by positivity
  let ψ : ℝ → ℝ := fun s ↦ Real.sqrt (2 * c * u * (1 + s))
  let ψ' : ℝ → ℝ := fun s ↦ (c * u) / Real.sqrt (2 * c * u * (1 + s))
  have himg : ψ '' Ioi (0 : ℝ) = Ioi (Real.sqrt (2 * c * u)) := by
    ext t
    simp only [ψ, mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact Real.sqrt_lt_sqrt h2cu.le (by nlinarith)
    · intro ht
      have ht_pos : 0 < t := lt_trans (Real.sqrt_pos.mpr h2cu) ht
      have ht_sq : 2 * c * u < t ^ 2 := by
        have hsq : Real.sqrt (2 * c * u) ^ 2 < t ^ 2 :=
          pow_lt_pow_left₀ ht (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt h2cu.le] at hsq
      refine ⟨t ^ 2 / (2 * c * u) - 1, ?_, ?_⟩
      · rw [sub_pos, one_lt_div h2cu]
        exact ht_sq
      · have harg : 2 * c * u * (1 + (t ^ 2 / (2 * c * u) - 1)) = t ^ 2 := by
          field_simp [h2cu.ne']
          ring
        rw [harg, Real.sqrt_sq ht_pos.le]
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' s) (Ioi (0 : ℝ)) s := by
    intro s hs
    have hs_pos : 0 < 2 * c * u * (1 + s) := by nlinarith [Set.mem_Ioi.mp hs]
    have hinner : HasDerivAt (fun x : ℝ ↦ 2 * c * u * (1 + x)) (2 * c * u) s := by
      simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).const_mul (2 * c * u)
    have hsqrt := HasDerivAt.sqrt hinner hs_pos.ne'
    have hval : (2 * c * u) / (2 * Real.sqrt (2 * c * u * (1 + s))) = ψ' s := by
      simp only [ψ']
      field_simp [hs_pos.ne']
    rw [hval] at hsqrt
    exact hsqrt.hasDerivWithinAt
  have hinj : InjOn ψ (Ioi (0 : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    have hs₁_pos : 0 < 2 * c * u * (1 + s₁) := by nlinarith [Set.mem_Ioi.mp hs₁]
    have hs₂_pos : 0 < 2 * c * u * (1 + s₂) := by nlinarith [Set.mem_Ioi.mp hs₂]
    have hsq : Real.sqrt (2 * c * u * (1 + s₁)) ^ 2 = Real.sqrt (2 * c * u * (1 + s₂)) ^ 2 :=
      congrArg (· ^ 2) hEq
    rw [Real.sq_sqrt hs₁_pos.le, Real.sq_sqrt hs₂_pos.le] at hsq
    nlinarith
  rw [gaussianQ_def, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : EqOn (fun s ↦ |ψ' s| • Real.exp (-(ψ s) ^ 2 / 2))
      (fun s ↦ (Real.sqrt (c * u / 2)) *
        (u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) * Real.exp (-(c * u * (1 + s)))) /
        u ^ ((1 : ℝ) / 2))
      (Ioi (0 : ℝ)) := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [Set.mem_Ioi.mp hs]
    have harg : 0 < 2 * c * u * (1 + s) := by positivity
    have hψ'_pos : 0 < ψ' s := div_pos (mul_pos hc hu) (Real.sqrt_pos.mpr harg)
    have hψ_sq : -(ψ s) ^ 2 / 2 = -(c * u * (1 + s)) := by
      simp only [ψ]
      rw [Real.sq_sqrt harg.le]
      ring
    have hu_rpow_ne : u ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have h1s_rpow : (1 + s) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + s))⁻¹ := by
      rw [neg_div, Real.rpow_neg hs1.le, Real.sqrt_eq_rpow]
    have hsqrt_prod : Real.sqrt (2 * c * u * (1 + s)) =
        2 * Real.sqrt (c * u / 2) * Real.sqrt (1 + s) := by
      have h1 : 2 * c * u * (1 + s) = (4 * (c * u / 2)) * (1 + s) := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hpull_u :
        Real.sqrt (c * u / 2) *
          (u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) * Real.exp (-(c * u * (1 + s)))) /
          u ^ ((1 : ℝ) / 2) =
        (Real.sqrt (c * u / 2) * (1 + s) ^ (-(1 : ℝ) / 2) * Real.exp (-(c * u * (1 + s)))) *
          u ^ ((1 : ℝ) / 2) / u ^ ((1 : ℝ) / 2) := by ring
    simp only [smul_eq_mul, abs_of_pos hψ'_pos, hψ_sq, ψ']
    rw [hpull_u, mul_div_cancel_right₀ _ hu_rpow_ne, h1s_rpow, hsqrt_prod]
    have hcu2_ne : Real.sqrt (c * u / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1_ne : Real.sqrt (1 + s) ≠ 0 := (Real.sqrt_pos.mpr hs1).ne'
    field_simp [hcu2_ne, hs1_ne]
    rw [Real.sq_sqrt (by positivity : 0 ≤ c * u / 2)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hpull : ∀ s : ℝ,
      (Real.sqrt (c * u / 2)) *
        (u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) * Real.exp (-(c * u * (1 + s)))) /
        u ^ ((1 : ℝ) / 2) =
      (Real.sqrt (c * u / 2) * (u ^ ((1 : ℝ) / 2))⁻¹) *
        (u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) * Real.exp (-(c * u * (1 + s)))) := by
    intro s; ring
  simp_rw [hpull]
  rw [integral_const_mul, ← mul_assoc]
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt (c * u / 2) * (u ^ ((1 : ℝ) / 2))⁻¹) =
      Real.sqrt c / (2 * Real.sqrt Real.pi) := by
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_div (by positivity), Real.sqrt_mul hc.le,
      ← Real.sqrt_eq_rpow]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hu_sq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    field_simp [h2, hpi, hu_sq]
    rw [Real.sq_sqrt two_pos.le]
  rw [hconst]

/-- Rescaling $x = 2u$ in `exactPEPIntegral` simplifies the chi-squared density factor. -/
private lemma exactPEPIntegral_eq_rescaled {n : ℕ} (hn : 1 ≤ n) (snr : ℝ) :
    exactPEPIntegral n snr =
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        ∫ u in Ioi (0 : ℝ),
          gaussianQ (Real.sqrt (2 * halfSnr snr * u)) * u ^ ((n : ℝ) / 2 - 1) * Real.exp (-u) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [exactPEPIntegral_def]
  have hscale := MeasureTheory.integral_comp_mul_right_Ioi
    (fun x : ℝ ↦ gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x)
    (0 : ℝ) (two_pos : (0 : ℝ) < 2)
  simp only [zero_mul, smul_eq_mul] at hscale
  have h2 : ∫ x in Ioi (0 : ℝ),
      gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x =
      2 * ∫ u in Ioi (0 : ℝ),
        gaussianQ (Real.sqrt (snr * (u * 2) / 2)) *
          TauCeti.Probability.chiSquaredPDFReal n (u * 2) := by
    linarith
  rw [h2]
  have hcongr : EqOn
      (fun u : ℝ ↦ gaussianQ (Real.sqrt (snr * (u * 2) / 2)) *
        TauCeti.Probability.chiSquaredPDFReal n (u * 2))
      (fun u : ℝ ↦ (2 * Real.Gamma ((n : ℝ) / 2))⁻¹ *
        (gaussianQ (Real.sqrt (2 * halfSnr snr * u)) * u ^ ((n : ℝ) / 2 - 1) * Real.exp (-u)))
      (Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only
    have hu_pos : 0 < u := mem_Ioi.mp hu
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg (by positivity)]
    have hsnr_eq : snr * (u * 2) / 2 = 2 * halfSnr snr * u := by
      rw [halfSnr_def]; ring
    have hexp_eq : -(u * 2) / 2 = -u := by ring
    have hrpow_eq : (u * 2) ^ ((n : ℝ) / 2 - 1) * ((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹ =
        2⁻¹ * u ^ ((n : ℝ) / 2 - 1) := by
      rw [Real.mul_rpow hu_pos.le zero_le_two, Real.rpow_sub two_pos, Real.rpow_one]
      have h2pow : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      field_simp [h2pow]
    rw [hsnr_eq, hexp_eq, div_eq_mul_inv, mul_inv]
    calc gaussianQ (Real.sqrt (2 * halfSnr snr * u)) *
          ((u * 2) ^ ((n : ℝ) / 2 - 1) * Real.exp (-u) *
            (((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹ * (Real.Gamma ((n : ℝ) / 2))⁻¹))
        = gaussianQ (Real.sqrt (2 * halfSnr snr * u)) *
            ((u * 2) ^ ((n : ℝ) / 2 - 1) * ((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹) *
            Real.exp (-u) * (Real.Gamma ((n : ℝ) / 2))⁻¹ := by ring
      _ = gaussianQ (Real.sqrt (2 * halfSnr snr * u)) *
            (2⁻¹ * u ^ ((n : ℝ) / 2 - 1)) *
            Real.exp (-u) * (Real.Gamma ((n : ℝ) / 2))⁻¹ := by rw [hrpow_eq]
      _ = (2 * Real.Gamma ((n : ℝ) / 2))⁻¹ *
            (gaussianQ (Real.sqrt (2 * halfSnr snr * u)) * u ^ ((n : ℝ) / 2 - 1) *
              Real.exp (-u)) := by rw [mul_inv]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

/-- Fubini/Tonelli swap reducing `exactPEPIntegral n snr` to a single radial integral in $s > 0$. -/
private lemma exactPEPIntegral_eq_integral_Ioi_s {n : ℕ} (hn : 1 ≤ n) {snr : ℝ} (hsnr : 0 < snr) :
    exactPEPIntegral n snr =
      (Real.sqrt (halfSnr snr / Real.pi) * Real.Gamma (((n : ℝ) + 1) / 2)) /
        (2 * Real.Gamma ((n : ℝ) / 2)) *
        ∫ s in Ioi (0 : ℝ),
          (1 + s) ^ (-(1 : ℝ) / 2) * (1 + halfSnr snr * (1 + s)) ^ (-(((n : ℝ) + 1) / 2)) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < halfSnr snr := by rw [halfSnr_def]; positivity
  set c := halfSnr snr
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u s ↦
    u ^ (((n : ℝ) + 1) / 2 - 1) * (1 + s) ^ (-(1 : ℝ) / 2) *
      Real.exp (-((1 + c * (1 + s)) * u))
  have hF_nonneg : ∀ u ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ), 0 ≤ F u s := by
    intro u hu s hs
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
      (Real.rpow_nonneg (by linarith [mem_Ioi.mp hs]) _)) (Real.exp_nonneg _)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hcont : ContinuousOn (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact ContinuousOn.rpow_const continuous_fst.continuousOn
          fun p hp ↦ Or.inl (mem_Ioi.mp hp.1).ne'
      · exact ContinuousOn.rpow_const (continuous_const.add continuous_snd).continuousOn
          fun p hp ↦ Or.inl (by linarith [mem_Ioi.mp hp.2])
      · fun_prop
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hF_int_u : ∀ s ∈ Ioi (0 : ℝ), Integrable (fun u ↦ F u s) μ := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    have hint := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (s := ((n : ℝ) + 1) / 2) (c := 1 + c * (1 + s)) (a := 0)
      (by positivity) (by positivity) le_rfl
    have heq : (fun u ↦ F u s) = fun u ↦
        (1 + s) ^ (-(1 : ℝ) / 2) *
          (u ^ (((n : ℝ) + 1) / 2 - 1) * Real.exp (-((1 + c * (1 + s)) * u))) := by
      ext u; simp only [F]; ring
    rw [heq]
    exact hint.const_mul _
  have hF_eval_u : ∀ s ∈ Ioi (0 : ℝ),
      ∫ u, F u s ∂μ =
        (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2)) *
          Real.Gamma (((n : ℝ) + 1) / 2) := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    have heq : (fun u ↦ F u s) = fun u ↦
        (1 + s) ^ (-(1 : ℝ) / 2) *
          (u ^ (((n : ℝ) + 1) / 2 - 1) * Real.exp (-((1 + c * (1 + s)) * u))) := by
      ext u; simp only [F]; ring
    rw [heq, integral_const_mul,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity) (by positivity)]
    ring
  have hint_s : Integrable
      (fun s : ℝ ↦ (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))) μ := by
    have hdom : Integrable
        (fun s : ℝ ↦ c ^ (-(((n : ℝ) + 1) / 2)) *
          (s ^ ((1 : ℝ) - 1) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2)))) μ :=
      (TauCeti.integrableOn_rpow_mul_one_add_rpow
        (a := (1 : ℝ)) (b := (n : ℝ) / 2) zero_lt_one (by positivity)).const_mul _
    have hmeas_s : AEStronglyMeasurable
        (fun s : ℝ ↦ (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))) μ := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
          fun s hs ↦ Or.inl (by linarith [mem_Ioi.mp hs])
      · have hcont_lin : Continuous
            (fun s : ℝ ↦ 1 + c * (1 + s)) :=
          continuous_const.add (continuous_const.mul (continuous_const.add continuous_id))
        exact ContinuousOn.rpow_const hcont_lin.continuousOn
          fun s hs ↦ Or.inl (by have := mem_Ioi.mp hs; nlinarith)
    refine hdom.mono' hmeas_s (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
    have hs1 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    have hcs1 : c * (1 + s) ≤ 1 + c * (1 + s) := by linarith
    have h1cs1 : 0 ≤ 1 + c * (1 + s) := by nlinarith
    have hrpow_le : (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2)) ≤
        (c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc hs1) hcs1 (by linarith)
    rw [Real.mul_rpow hc.le hs1.le] at hrpow_le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs1.le _) (Real.rpow_nonneg h1cs1 _))]
    calc (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))
        ≤ (1 + s) ^ (-(1 : ℝ) / 2) *
            (c ^ (-(((n : ℝ) + 1) / 2)) * (1 + s) ^ (-(((n : ℝ) + 1) / 2))) :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hs1.le _)
      _ = c ^ (-(((n : ℝ) + 1) / 2)) *
            (s ^ ((1 : ℝ) - 1) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2))) := by
          rw [sub_self, Real.rpow_zero, one_mul, mul_left_comm, ← Real.rpow_add hs1]
          congr 2; ring
  have hF_prod_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi hF_int_u, ?_⟩
    have hnorm_eq : ∀ᵐ s ∂μ, ∫ u, ‖F u s‖ ∂μ =
        Real.Gamma (((n : ℝ) + 1) / 2) *
          ((1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hnn : ∀ᵐ u ∂μ, 0 ≤ F u s :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hF_nonneg u hu s hs
      rw [integral_congr_ae (hnn.mono fun u hu ↦ Real.norm_of_nonneg hu), hF_eval_u s hs]
      ring
    exact (hint_s.const_mul (Real.Gamma (((n : ℝ) + 1) / 2))).congr (hnorm_eq.mono fun _ h ↦ h.symm)
  rw [exactPEPIntegral_eq_rescaled hn snr]
  have hcongr_u : EqOn
      (fun u : ℝ ↦ gaussianQ (Real.sqrt (2 * c * u)) * u ^ ((n : ℝ) / 2 - 1) * Real.exp (-u))
      (fun u : ℝ ↦ (Real.sqrt c / (2 * Real.sqrt Real.pi)) * ∫ s, F u s ∂μ)
      (Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only
    have hu_pos : 0 < u := mem_Ioi.mp hu
    rw [gaussianQ_sqrt_two_mul_eq_integral hc hu_pos]
    have hmul : (fun s : ℝ ↦
        u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) * Real.exp (-(c * u * (1 + s))) *
          (u ^ ((n : ℝ) / 2 - 1) * Real.exp (-u))) =
        fun s ↦ F u s := by
      ext s
      simp only [F]
      calc u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) * Real.exp (-(c * u * (1 + s))) *
            (u ^ ((n : ℝ) / 2 - 1) * Real.exp (-u))
          = (u ^ ((1 : ℝ) / 2) * u ^ ((n : ℝ) / 2 - 1)) * (1 + s) ^ (-(1 : ℝ) / 2) *
              (Real.exp (-(c * u * (1 + s))) * Real.exp (-u)) := by ring
        _ = u ^ (((n : ℝ) + 1) / 2 - 1) * (1 + s) ^ (-(1 : ℝ) / 2) *
              Real.exp (-((1 + c * (1 + s)) * u)) := by
            rw [← Real.rpow_add hu_pos, ← Real.exp_add,
              show (1 : ℝ) / 2 + ((n : ℝ) / 2 - 1) = ((n : ℝ) + 1) / 2 - 1 by ring,
              show -(c * u * (1 + s)) + -u = -((1 + c * (1 + s)) * u) by ring]
    calc (Real.sqrt c / (2 * Real.sqrt Real.pi)) *
          (∫ s in Ioi (0 : ℝ), u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(c * u * (1 + s)))) *
          u ^ ((n : ℝ) / 2 - 1) * Real.exp (-u)
        = (Real.sqrt c / (2 * Real.sqrt Real.pi)) *
            ((∫ s in Ioi (0 : ℝ), u ^ ((1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(c * u * (1 + s)))) *
              (u ^ ((n : ℝ) / 2 - 1) * Real.exp (-u))) := by ring
      _ = (Real.sqrt c / (2 * Real.sqrt Real.pi)) * ∫ s, F u s ∂μ := by
          rw [← integral_mul_const, hmul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_u, integral_const_mul,
    MeasureTheory.integral_integral_swap hF_prod_int]
  have hcongr_s : EqOn (fun s ↦ ∫ u, F u s ∂μ)
      (fun s ↦ Real.Gamma (((n : ℝ) + 1) / 2) *
        ((1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))))
      (Ioi (0 : ℝ)) := by
    intro s hs
    dsimp only
    rw [hF_eval_u s hs]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_s, integral_const_mul, Real.sqrt_div hc.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hconst : (Real.Gamma ((n : ℝ) / 2))⁻¹ *
      ((Real.sqrt c / (2 * Real.sqrt Real.pi)) * Real.Gamma (((n : ℝ) + 1) / 2)) =
      (Real.sqrt c / Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) /
        (2 * Real.Gamma ((n : ℝ) / 2)) := by
    field_simp [hpi, hgn]
  calc (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        ((Real.sqrt c / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma (((n : ℝ) + 1) / 2) *
            ∫ s in Ioi (0 : ℝ),
              (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))))
      = ((Real.Gamma ((n : ℝ) / 2))⁻¹ *
          ((Real.sqrt c / (2 * Real.sqrt Real.pi)) * Real.Gamma (((n : ℝ) + 1) / 2))) *
        ∫ s in Ioi (0 : ℝ),
          (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2)) := by
          ring
    _ = (Real.sqrt c / Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) /
          (2 * Real.Gamma ((n : ℝ) / 2)) *
        ∫ s in Ioi (0 : ℝ),
          (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2)) :=
          congrArg (· * ∫ s in Ioi (0 : ℝ),
            (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))) hconst

/-- Series evaluation of the radial $s$-integral via the negative binomial expansion and Euler's
second beta integral. -/
private lemma integral_Ioi_s_hasSum {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    HasSum
      (fun k : ℕ ↦
        (Real.Gamma (((n : ℝ) + 1) / 2 + k) * Real.Gamma ((n : ℝ) / 2)) /
          (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 2) / 2 + k)) *
          (1 / (1 + c)) ^ k)
      ((1 + c) ^ (((n : ℝ) + 1) / 2) *
        ∫ s in Ioi (0 : ℝ),
          (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hc1 : 0 < 1 + c := by linarith
  set z : ℝ := 1 / (1 + c)
  have hz0 : 0 < z := div_pos zero_lt_one hc1
  have hz1 : z < 1 := by rw [div_lt_one hc1]; linarith
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k s ↦
    (Real.Gamma (((n : ℝ) + 1) / 2 + k) /
        (Real.Gamma (((n : ℝ) + 1) / 2) * (k ! : ℝ))) * z ^ k *
      (s ^ (((k : ℝ) + 1) - 1) * (1 + s) ^ (-(((k : ℝ) + 1) + (n : ℝ) / 2)))
  let bound : ℕ → ℝ → ℝ := fun k s ↦
    (Real.Gamma (((n : ℝ) + 1) / 2 + k) /
        (Real.Gamma (((n : ℝ) + 1) / 2) * (k ! : ℝ))) * z ^ k *
      (s ^ ((1 : ℝ) - 1) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2)))
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) ν := by
    intro k
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul continuous_const.continuousOn (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.rpow_const continuous_id.continuousOn fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne'
    · exact ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ Or.inl (by linarith [mem_Ioi.mp hs])
  have h_bound : ∀ k : ℕ, ∀ᵐ s ∂ν, ‖F k s‖ ≤ bound k s := by
    intro k
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hs1 : 0 < 1 + s := by linarith
    have hcoeff_nn : 0 ≤ (Real.Gamma (((n : ℝ) + 1) / 2 + k) /
        (Real.Gamma (((n : ℝ) + 1) / 2) * (k ! : ℝ))) * z ^ k := by
      have hg1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2 + k)
      have hg2 := Real.Gamma_pos_of_pos ha
      positivity
    have hF_nn : 0 ≤ F k s :=
      mul_nonneg hcoeff_nn (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hs1.le _))
    rw [Real.norm_of_nonneg hF_nn]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    have hspow : s ^ (((k : ℝ) + 1) - 1) * (1 + s) ^ (-(((k : ℝ) + 1) + (n : ℝ) / 2)) =
        (s / (1 + s)) ^ k * (s ^ ((1 : ℝ) - 1) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2))) := by
      rw [add_sub_cancel_right, Real.rpow_natCast, div_pow,
        ← Real.rpow_natCast (1 + s) k, sub_self, Real.rpow_zero, one_mul]
      calc s ^ k * (1 + s) ^ (-(((k : ℝ) + 1) + (n : ℝ) / 2))
          = s ^ k * ((1 + s) ^ (-(k : ℝ)) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2))) := by
              rw [← Real.rpow_add hs1]
              congr 2; ring
        _ = (s ^ k / (1 + s) ^ (k : ℝ)) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2)) := by
              rw [Real.rpow_neg hs1.le]; ring
    rw [hspow]
    have hratio : (s / (1 + s)) ^ k ≤ 1 :=
      pow_le_one₀ (div_nonneg hs0.le hs1.le) ((div_le_one hs1).mpr (by linarith))
    have hbase_nn : 0 ≤ s ^ ((1 : ℝ) - 1) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2)) :=
      mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hs1.le _)
    simpa using mul_le_mul_of_nonneg_right hratio hbase_nn
  have hbase_int : Integrable
      (fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2))) ν :=
    TauCeti.integrableOn_rpow_mul_one_add_rpow zero_lt_one (by positivity)
  have h_sum : ∀ᵐ s ∂ν, Summable fun k : ℕ ↦ bound k s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ ?_
    exact (Real.hasSum_negBinom ha hz0.le hz1).summable.mul_right _
  have h_int : Integrable (fun s : ℝ ↦ ∑' k : ℕ, bound k s) ν := by
    have heq : (fun s : ℝ ↦ ∑' k : ℕ, bound k s) = fun s : ℝ ↦
        (∑' k : ℕ, (Real.Gamma (((n : ℝ) + 1) / 2 + k) /
          (Real.Gamma (((n : ℝ) + 1) / 2) * (k ! : ℝ))) * z ^ k) *
          (s ^ ((1 : ℝ) - 1) * (1 + s) ^ (-((1 : ℝ) + (n : ℝ) / 2))) := by
      ext s; exact tsum_mul_right
    rw [heq]
    exact hbase_int.const_mul _
  have h_lim : ∀ᵐ s ∂ν, HasSum (fun k : ℕ ↦ F k s)
      ((1 + s) ^ (-(((n : ℝ) + 2) / 2)) * (1 - z * (s / (1 + s))) ^ (-(((n : ℝ) + 1) / 2))) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hs1 : 0 < 1 + s := by linarith
    have ht0 : 0 ≤ z * (s / (1 + s)) := mul_nonneg hz0.le (div_nonneg hs0.le hs1.le)
    have ht1 : z * (s / (1 + s)) < 1 := by
      have hlt : s / (1 + s) < 1 := (div_lt_one hs1).mpr (by linarith)
      nlinarith
    have hnb := (Real.hasSum_negBinom ha ht0 ht1).mul_left ((1 + s) ^ (-(((n : ℝ) + 2) / 2)))
    have hterm : (fun k : ℕ ↦
        (1 + s) ^ (-(((n : ℝ) + 2) / 2)) *
          ((Real.Gamma (((n : ℝ) + 1) / 2 + k) /
            (Real.Gamma (((n : ℝ) + 1) / 2) * (k ! : ℝ))) * (z * (s / (1 + s))) ^ k)) =
        fun k ↦ F k s := by
      ext k
      simp only [F]
      rw [mul_pow, div_pow s (1 + s) k, add_sub_cancel_right, ← Real.rpow_natCast s k,
        ← Real.rpow_natCast (1 + s) k]
      calc (1 + s) ^ (-(((n : ℝ) + 2) / 2)) *
            ((Real.Gamma (((n : ℝ) + 1) / 2 + k) /
              (Real.Gamma (((n : ℝ) + 1) / 2) * (k ! : ℝ))) *
              (z ^ k * (s ^ (k : ℝ) / (1 + s) ^ (k : ℝ))))
          = (Real.Gamma (((n : ℝ) + 1) / 2 + k) /
              (Real.Gamma (((n : ℝ) + 1) / 2) * (k ! : ℝ))) * z ^ k *
              (s ^ (k : ℝ) * ((1 + s) ^ (-(((n : ℝ) + 2) / 2)) * ((1 + s) ^ (k : ℝ))⁻¹)) := by
            rw [div_eq_mul_inv]; ring
        _ = (Real.Gamma (((n : ℝ) + 1) / 2 + k) /
              (Real.Gamma (((n : ℝ) + 1) / 2) * (k ! : ℝ))) * z ^ k *
              (s ^ (k : ℝ) * (1 + s) ^ (-(((k : ℝ) + 1) + (n : ℝ) / 2))) := by
            rw [← Real.rpow_neg hs1.le, ← Real.rpow_add hs1]
            congr 3; ring
    rwa [hterm] at hnb
  have hdom_sum := MeasureTheory.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound h_sum h_int h_lim
  have heval_k : (fun k : ℕ ↦ ∫ s, F k s ∂ν) = fun k : ℕ ↦
      (Real.Gamma (((n : ℝ) + 1) / 2 + k) * Real.Gamma ((n : ℝ) / 2)) /
        (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 2) / 2 + k)) *
        (1 / (1 + c)) ^ k := by
    ext k
    simp only [F, ν, z]
    rw [integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow (by positivity) (by positivity)]
    have hbeta_eq : ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) / 2) =
        Real.Gamma ((k : ℝ) + 1) * Real.Gamma ((n : ℝ) / 2) /
          Real.Gamma (((n : ℝ) + 2) / 2 + k) := by
      have h1 := TauCeti.integral_rpow_mul_one_sub_rpow
        (a := (k : ℝ) + 1) (b := (n : ℝ) / 2) (by positivity) (by positivity)
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        Real.betaIntegral_eq_gamma_div (by positivity) (by positivity)] at h1
      have hsum_arg : (k : ℝ) + 1 + (n : ℝ) / 2 = ((n : ℝ) + 2) / 2 + k := by ring
      rw [hsum_arg] at h1
      exact h1.symm
    rw [hbeta_eq, Real.Gamma_nat_eq_factorial k]
    have hk_fac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hga_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hgb_ne : Real.Gamma (((n : ℝ) + 2) / 2 + k) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hk_fac_ne, hga_ne, hgb_ne]
  rw [heval_k] at hdom_sum
  have hcongr_rhs : EqOn
      (fun s : ℝ ↦ (1 + s) ^ (-(((n : ℝ) + 2) / 2)) *
        (1 - z * (s / (1 + s))) ^ (-(((n : ℝ) + 1) / 2)))
      (fun s : ℝ ↦ (1 + c) ^ (((n : ℝ) + 1) / 2) *
        ((1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2))))
      (Ioi (0 : ℝ)) := by
    intro s hs
    dsimp only
    have hs1 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    have hfac_pos : 0 < 1 - z * (s / (1 + s)) := by
      have hlt : s / (1 + s) < 1 := (div_lt_one hs1).mpr (by linarith)
      nlinarith
    have hid : 1 + c * (1 + s) = (1 + c) * ((1 + s) * (1 - z * (s / (1 + s)))) := by
      simp only [z]
      field_simp [hc1.ne', hs1.ne']
      ring
    have hrpow_id : (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2)) =
        (1 + c) ^ (-(((n : ℝ) + 1) / 2)) *
          ((1 + s) ^ (-(((n : ℝ) + 1) / 2)) *
            (1 - z * (s / (1 + s))) ^ (-(((n : ℝ) + 1) / 2))) := by
      rw [hid, Real.mul_rpow hc1.le (mul_pos hs1 hfac_pos).le,
        Real.mul_rpow hs1.le hfac_pos.le]
    have hc_cancel : (1 + c) ^ (((n : ℝ) + 1) / 2) * (1 + c) ^ (-(((n : ℝ) + 1) / 2)) = 1 := by
      rw [← Real.rpow_add hc1, add_neg_cancel, Real.rpow_zero]
    have hs_combine : (1 + s) ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(((n : ℝ) + 1) / 2)) =
        (1 + s) ^ (-(((n : ℝ) + 2) / 2)) := by
      rw [← Real.rpow_add hs1]; congr 1; ring
    rw [hrpow_id, ← hs_combine]
    linear_combination
      ((1 + s) ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(((n : ℝ) + 1) / 2)) *
        (1 - z * (s / (1 + s))) ^ (-(((n : ℝ) + 1) / 2))) * hc_cancel.symm
  have hrhs_eq : ∫ s in Ioi (0 : ℝ),
      (1 + s) ^ (-(((n : ℝ) + 2) / 2)) * (1 - z * (s / (1 + s))) ^ (-(((n : ℝ) + 1) / 2)) =
      (1 + c) ^ (((n : ℝ) + 1) / 2) *
        ∫ s in Ioi (0 : ℝ),
          (1 + s) ^ (-(1 : ℝ) / 2) * (1 + c * (1 + s)) ^ (-(((n : ℝ) + 1) / 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_rhs, integral_const_mul]
  rwa [hrhs_eq] at hdom_sum

/-- **Closed-form Gauss hypergeometric identity for the exact ensemble PEP** (equation `(134)`):
for all $n \ge 1$ and $\mathsf{snr} > 0$,
$$\overline{\phi(\mathbf{h}_0, \mathbf{h}_i)} =
\frac{\sqrt{c / \pi}\, \Gamma\!\left(\frac{n+1}{2}\right)}
{2 (1 + c)^{(n+1)/2}\, \Gamma\!\left(\frac{n+2}{2}\right)}
\, {}_2F_1\!\left(1, \frac{n+1}{2}; \frac{n+2}{2}; \frac{1}{1+c}\right),$$
with $c = \mathsf{snr} / 2$. -/
theorem exactPEPIntegral_eq_exactPEPHypergeom {n : ℕ} (hn : 1 ≤ n) {snr : ℝ} (hsnr : 0 < snr) :
    exactPEPIntegral n snr = exactPEPHypergeom n (halfSnr snr) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < halfSnr snr := by rw [halfSnr_def]; positivity
  set c := halfSnr snr
  have hc1 : 0 < 1 + c := by linarith
  have ha : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hb : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
  have htsum_eq := (integral_Ioi_s_hasSum hn hc).tsum_eq
  have hhyper :
      ordinaryHypergeometric (1 : ℝ) (((n : ℝ) + 1) / 2) (((n : ℝ) + 2) / 2) (1 / (1 + c)) =
      ∑' k : ℕ,
        ((k !⁻¹ : ℝ) * (ascPochhammer ℝ k).eval (1 : ℝ) *
          (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / 2) *
          ((ascPochhammer ℝ k).eval (((n : ℝ) + 2) / 2))⁻¹) * (1 / (1 + c)) ^ k := by
    simpa [smul_eq_mul] using
      congr_fun (ordinaryHypergeometric_eq_tsum (1 : ℝ) (((n : ℝ) + 1) / 2) (((n : ℝ) + 2) / 2))
        (1 / (1 + c))
  have hterm_eq : (fun k : ℕ ↦
      ((k !⁻¹ : ℝ) * (ascPochhammer ℝ k).eval (1 : ℝ) *
        (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / 2) *
        ((ascPochhammer ℝ k).eval (((n : ℝ) + 2) / 2))⁻¹) * (1 / (1 + c)) ^ k) =
      fun k : ℕ ↦
        (Real.Gamma (((n : ℝ) + 2) / 2) / Real.Gamma ((n : ℝ) / 2)) *
          ((Real.Gamma (((n : ℝ) + 1) / 2 + k) * Real.Gamma ((n : ℝ) / 2)) /
            (Real.Gamma (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 2) / 2 + k)) *
            (1 / (1 + c)) ^ k) := by
    ext k
    have hp1 : (ascPochhammer ℝ k).eval (1 : ℝ) = (k ! : ℝ) := by
      rw [← Real.Gamma_add_nat_div_Gamma_eq (1 : ℝ)
          (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
        Real.Gamma_one, div_one, add_comm, Real.Gamma_nat_eq_factorial k]
    have hpa : (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / 2) =
        Real.Gamma (((n : ℝ) + 1) / 2 + k) / Real.Gamma (((n : ℝ) + 1) / 2) :=
      (Real.Gamma_add_nat_div_Gamma_eq (((n : ℝ) + 1) / 2)
        (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).symm
    have hpb : (ascPochhammer ℝ k).eval (((n : ℝ) + 2) / 2) =
        Real.Gamma (((n : ℝ) + 2) / 2 + k) / Real.Gamma (((n : ℝ) + 2) / 2) :=
      (Real.Gamma_add_nat_div_Gamma_eq (((n : ℝ) + 2) / 2)
        (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).symm
    rw [hp1, hpa, hpb]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hgn_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hga_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hgb_ne : Real.Gamma (((n : ℝ) + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    have hgbk_ne : Real.Gamma (((n : ℝ) + 2) / 2 + k) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hk_ne, hgn_ne, hga_ne, hgb_ne, hgbk_ne]
  rw [exactPEPIntegral_eq_integral_Ioi_s hn hsnr, exactPEPHypergeom_def, hhyper, hterm_eq,
    tsum_mul_left, htsum_eq]
  have hgn_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgb_ne : Real.Gamma (((n : ℝ) + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hc1_rpow_ne : (1 + c) ^ (((n : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc1 _).ne'
  field_simp [hgn_ne, hgb_ne, hc1_rpow_ne]
  ring

/-! ### Tight Upper Bound on Pairwise Error Probability -/

/-- Tight closed-form upper bound on the exact ensemble pairwise error probability:
$$\overline{\phi(\mathbf{h}_0, \mathbf{h}_i)} \le
\frac{\Gamma\!\left(\frac{n+1}{2}\right)}{2 \sqrt{\pi}\, \Gamma\!\left(\frac{n+2}{2}\right)}
(1 + c)^{-n / 2} \left(1 + \frac{n + 1}{(n + 2) c}\right),$$
where $c = \mathsf{snr} / 2$. -/
noncomputable def pepTightUpperBound (n : ℕ) (c : ℝ) : ℝ :=
  (Real.Gamma (((n : ℝ) + 1) / 2) /
    (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
    (1 + c) ^ (-(n : ℝ) / 2) * (1 + ((n : ℝ) + 1) / (((n : ℝ) + 2) * c))

theorem pepTightUpperBound_def (n : ℕ) (c : ℝ) :
    pepTightUpperBound n c =
      (Real.Gamma (((n : ℝ) + 1) / 2) /
        (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
        (1 + c) ^ (-(n : ℝ) / 2) * (1 + ((n : ℝ) + 1) / (((n : ℝ) + 2) * c)) := by
  unfold pepTightUpperBound; rfl

/-- For $0 < a \le b$ and $k \ge 1$, the rising-factorial ratio satisfies
$(a)_k / (b)_k \le a / b$. -/
private lemma ascPochhammer_div_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ k : ℕ, 1 ≤ k → (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b ≤ a / b
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have ih := ascPochhammer_div_le_of_le ha hab (k + 1) (by omega)
    rw [ascPochhammer_succ_eval (n := k + 1), ascPochhammer_succ_eval (n := k + 1),
      mul_div_mul_comm]
    have ha_pos : 0 < (ascPochhammer ℝ (k + 1)).eval a := ascPochhammer_pos (k + 1) a ha
    have hb_pos : 0 < (ascPochhammer ℝ (k + 1)).eval b := ascPochhammer_pos (k + 1) b hb
    have hstep : (a + ((k + 1 : ℕ) : ℝ)) / (b + ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    simpa only [mul_one] using mul_le_mul ih hstep (by positivity) (by positivity)

/-- Lower and upper bounds on ${}_2F_1(1, a; b; z)$ for $0 < a \le b$ and $0 \le z < 1$:
$$1 \le {}_2F_1(1, a; b; z) \le 1 + \frac{a}{b} \cdot \frac{z}{1 - z}.$$ -/
theorem one_le_ordinaryHypergeometric_one_and_le {a b z : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    1 ≤ ordinaryHypergeometric (1 : ℝ) a b z ∧
      ordinaryHypergeometric (1 : ℝ) a b z ≤ 1 + (a / b) * (z / (1 - z)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hhyper : ordinaryHypergeometric (1 : ℝ) a b z =
      ∑' k : ℕ, ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b) * z ^ k := by
    have h0 := congr_fun (ordinaryHypergeometric_eq_tsum (1 : ℝ) a b) z
    simp only [smul_eq_mul] at h0
    rw [h0]
    congr 1 with k
    have hp1 : (ascPochhammer ℝ k).eval (1 : ℝ) = (k ! : ℝ) := by
      rw [← Real.Gamma_add_nat_div_Gamma_eq (1 : ℝ)
          (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
        Real.Gamma_one, div_one, add_comm, Real.Gamma_nat_eq_factorial k]
    rw [hp1]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk_ne]
  let f : ℕ → ℝ := fun k ↦ ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b) * z ^ k
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (a / b) * z ^ k
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (div_nonneg (ascPochhammer_pos k a ha).le (ascPochhammer_pos k b hb).le)
      (pow_nonneg hz0 k)
  have hfg : ∀ k : ℕ, f k ≤ g k := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [f, g]
    · simp only [g, hk.ne', ↓reduceIte, f]
      exact mul_le_mul_of_nonneg_right (ascPochhammer_div_le_of_le ha hab k hk) (pow_nonneg hz0 k)
  have hgeom : HasSum (fun k : ℕ ↦ z ^ k) (1 - z)⁻¹ := by
    simpa [Real.norm_of_nonneg hz0] using
      hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hz0])
  have hg_sum : HasSum g (1 + (a / b) * (z / (1 - z))) := by
    have hshift : HasSum (fun k : ℕ ↦ (a / b) * z ^ (k + 1)) ((a / b) * (z / (1 - z))) := by
      have h1 : (fun k : ℕ ↦ (a / b) * z ^ (k + 1)) = fun k : ℕ ↦ ((a / b) * z) * z ^ k := by
        ext k; rw [pow_succ']; ring
      rw [h1]
      simpa only [div_eq_mul_inv, mul_assoc] using hgeom.mul_left ((a / b) * z)
    have hsplit : 1 + (a / b) * (z / (1 - z)) =
        (a / b) * (z / (1 - z)) + ∑ i ∈ Finset.range 1, g i := by
      simp [g, add_comm]
    rw [hsplit, ← hasSum_nat_add_iff 1]
    exact hshift.congr_fun fun k ↦ by simp [g]
  have hf_summable : Summable f := Summable.of_nonneg_of_le hf_nn hfg hg_sum.summable
  rw [hhyper]
  refine ⟨?_, ?_⟩
  · have h0 : f 0 = 1 := by simp [f]
    rw [← h0]; exact hf_summable.le_tsum 0 (fun k _ ↦ hf_nn k)
  · rw [← hg_sum.tsum_eq]; exact hf_summable.tsum_le_tsum hfg hg_sum.summable

/-- Lower bound on `exactPEPHypergeom n c` obtained from the $k = 0$ term of ${}_2F_1$:
for all $n : \mathbb{N}$ and $c > 0$,
$$\frac{\sqrt{c / \pi}\, \Gamma\!\left(\frac{n+1}{2}\right)}
{2 (1 + c)^{(n+1)/2}\, \Gamma\!\left(\frac{n+2}{2}\right)} \le
\mathrm{exactPEPHypergeom}(n, c).$$ -/
theorem lowerBound_le_exactPEPHypergeom (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (Real.sqrt (c / Real.pi) * Real.Gamma (((n : ℝ) + 1) / 2)) /
      (2 * (1 + c) ^ (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 2) / 2)) ≤
      exactPEPHypergeom n c := by
  have hc1 : 0 < 1 + c := by linarith
  have ha : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hb : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
  have hab : ((n : ℝ) + 1) / 2 ≤ ((n : ℝ) + 2) / 2 := by linarith
  have hz0 : (0 : ℝ) ≤ 1 / (1 + c) := div_nonneg zero_le_one hc1.le
  have hz1 : 1 / (1 + c) < 1 := by rw [div_lt_one hc1]; linarith
  have h1 := (one_le_ordinaryHypergeometric_one_and_le ha hab hz0 hz1).1
  have hpref_nn : 0 ≤ (Real.sqrt (c / Real.pi) * Real.Gamma (((n : ℝ) + 1) / 2)) /
      (2 * (1 + c) ^ (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 2) / 2)) := by
    have hg1 := Real.Gamma_pos_of_pos ha
    have hg2 := Real.Gamma_pos_of_pos hb
    positivity
  rw [exactPEPHypergeom_def]
  simpa using mul_le_mul_of_nonneg_left h1 hpref_nn

/-- **Tight closed-form upper bound on the hypergeometric PEP** (equation `(142)`):
for all $n : \mathbb{N}$ and $c > 0$,
$$\mathrm{exactPEPHypergeom}(n, c) \le \mathrm{pepTightUpperBound}(n, c).$$ -/
theorem exactPEPHypergeom_le_pepTightUpperBound (n : ℕ) {c : ℝ} (hc : 0 < c) :
    exactPEPHypergeom n c ≤ pepTightUpperBound n c := by
  have hc1 : 0 < 1 + c := by linarith
  have ha : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hb : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
  have hab : ((n : ℝ) + 1) / 2 ≤ ((n : ℝ) + 2) / 2 := by linarith
  have hz0 : (0 : ℝ) ≤ 1 / (1 + c) := div_nonneg zero_le_one hc1.le
  have hz1 : 1 / (1 + c) < 1 := by rw [div_lt_one hc1]; linarith
  have hhyp := (one_le_ordinaryHypergeometric_one_and_le ha hab hz0 hz1).2
  have hhyp_rewrite : 1 + ((((n : ℝ) + 1) / 2) / (((n : ℝ) + 2) / 2)) *
      ((1 / (1 + c)) / (1 - 1 / (1 + c))) = 1 + ((n : ℝ) + 1) / (((n : ℝ) + 2) * c) := by
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hc.ne', hc1.ne', hn2_ne]; ring
  rw [hhyp_rewrite] at hhyp
  have hpref_le : (Real.sqrt (c / Real.pi) * Real.Gamma (((n : ℝ) + 1) / 2)) /
      (2 * (1 + c) ^ (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 2) / 2)) ≤
      (Real.Gamma (((n : ℝ) + 1) / 2) /
        (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
        (1 + c) ^ (-(n : ℝ) / 2) := by
    have hsqrt_le : Real.sqrt c ≤ (1 + c) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    have hrpow_split : (1 + c) ^ (((n : ℝ) + 1) / 2) =
        (1 + c) ^ ((1 : ℝ) / 2) * (1 + c) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add hc1]; congr 1; ring
    rw [Real.sqrt_div hc.le, hrpow_split, neg_div, Real.rpow_neg hc1.le]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hg2_ne : Real.Gamma (((n : ℝ) + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    have hc_half_ne : (1 + c) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc1 _).ne'
    have hc_n_ne : (1 + c) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc1 _).ne'
    have hfac_nn : 0 ≤ (Real.Gamma (((n : ℝ) + 1) / 2) /
        (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
        ((1 + c) ^ ((n : ℝ) / 2))⁻¹ := by
      have hg1 := Real.Gamma_pos_of_pos ha
      have hg2 := Real.Gamma_pos_of_pos hb
      have hpi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    calc (Real.sqrt c / Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) /
          (2 * ((1 + c) ^ ((1 : ℝ) / 2) * (1 + c) ^ ((n : ℝ) / 2)) *
            Real.Gamma (((n : ℝ) + 2) / 2))
        = (Real.Gamma (((n : ℝ) + 1) / 2) /
            (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
            ((1 + c) ^ ((n : ℝ) / 2))⁻¹ * (Real.sqrt c / (1 + c) ^ ((1 : ℝ) / 2)) := by
          field_simp [hpi_ne, hg2_ne, hc_half_ne, hc_n_ne]
      _ ≤ (Real.Gamma (((n : ℝ) + 1) / 2) /
            (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
            ((1 + c) ^ ((n : ℝ) / 2))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (Real.rpow_pos_of_pos hc1 _)).mpr hsqrt_le) hfac_nn
      _ = (Real.Gamma (((n : ℝ) + 1) / 2) /
            (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
            ((1 + c) ^ ((n : ℝ) / 2))⁻¹ := mul_one _
  have hpref_rhs_nn : 0 ≤ (Real.Gamma (((n : ℝ) + 1) / 2) /
      (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
      (1 + c) ^ (-(n : ℝ) / 2) := by
    have hg1 := Real.Gamma_pos_of_pos ha
    have hg2 := Real.Gamma_pos_of_pos hb
    positivity
  have hhyp_nn : 0 ≤ ordinaryHypergeometric (1 : ℝ) (((n : ℝ) + 1) / 2) (((n : ℝ) + 2) / 2)
      (1 / (1 + c)) :=
    zero_le_one.trans (one_le_ordinaryHypergeometric_one_and_le ha hab hz0 hz1).1
  rw [exactPEPHypergeom_def, pepTightUpperBound_def]
  exact mul_le_mul hpref_le hhyp hhyp_nn hpref_rhs_nn

/-- **Tight closed-form upper bound on the exact ensemble PEP** (equation `(142)`):
for all $n \ge 1$ and $\mathsf{snr} > 0$,
$$\mathrm{exactPEPIntegral}(n, \mathsf{snr}) \le
\mathrm{pepTightUpperBound}(n, \mathrm{halfSnr}(\mathsf{snr})).$$ -/
theorem exactPEPIntegral_le_pepTightUpperBound {n : ℕ} (hn : 1 ≤ n) {snr : ℝ} (hsnr : 0 < snr) :
    exactPEPIntegral n snr ≤ pepTightUpperBound n (halfSnr snr) := by
  have hc : 0 < halfSnr snr := by rw [halfSnr_def]; positivity
  rw [exactPEPIntegral_eq_exactPEPHypergeom hn hsnr]
  exact exactPEPHypergeom_le_pepTightUpperBound n hc

end Papers.arxiv_2202_02882

end
