module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00635.Defs
public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import PaperLib.Probability.Moments.Cumulant
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Multivariate $p$-Tempered $\alpha$-Stable Distributions and Univariate Cumulants

Formalization of multivariate $p$-tempered $\alpha$-stable ($\mathrm{TS}^p_\alpha(R, b)$) laws,
Rosiński and Lévy measures, characteristic exponents, convolution and scaling properties, compound
Poisson representation for $\alpha < 0$, one-dimensional cumulant formulas, and $p$-RDTS,
bilateral, and classical ($p = 1$) specializations for `arXiv:2203.00635v1`.

## Main declarations

- `Papers.arxiv_2203_00635.IsRosinskiMeasure.mono`, `IsRosinskiMeasure.integrable_id`,
  `isProbabilityMeasure_normalizedMeasure`: Rosiński measure regimes, monotonicity, moments.
- `Papers.arxiv_2203_00635.integral_rpow_sub_one_mul_exp_neg_rpow`, `tsLevyMeasure_apply`,
  `isLevyMeasure_tsLevyMeasure`, `tsLevyTriplet`, `tsMeasure`, `charFun_tsMeasure`,
  `tsMeasure_conv`, `tsMeasure_eq_dirac_conv_compoundPoissonMeasure`: radial Gamma integral, Lévy
  measure, law, characteristic function, convolution, and compound Poisson factorization.
- `Papers.arxiv_2203_00635.charCumulant`, `charCumulant_eq_cumulant`, `charCumulant_tsMeasure`:
  characteristic-exponent cumulants, classical cumulant bridge, and univariate cumulant formulas.
- `Papers.arxiv_2203_00635.rdtsRosinskiMeasure`, `tsCharExp_rdtsRosinskiMeasure`,
  `bilateralRDTSRosinskiMeasure`, `ctsMeasure`: $p$-RDTS, bilateral RDTS, and CTS ($p = 1$) laws.

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §3 and §4.

## Formalization notes

None in this module; see `Papers/arxiv_2203_00635/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace Topology ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Rosiński measures and normalized probability measures -/

section Rosinski
variable {d : ℕ}

private lemma rosinskiTailIntegrand_zero (r : ℝ) :
    rosinskiTailIntegrand 0 r = Real.log r := by norm_num [rosinskiTailIntegrand_apply]
private lemma rosinskiTailIntegrand_one (r : ℝ) :
    rosinskiTailIntegrand 1 r = r * Real.log r := by norm_num [rosinskiTailIntegrand_apply]
private lemma rosinskiTailIntegrand_of_pos_ne_one {α : ℝ} (h0 : 0 < α) (h1 : α ≠ 1) (r : ℝ) :
    rosinskiTailIntegrand α r = r ^ α := by
  rw [rosinskiTailIntegrand_apply, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr h0.le h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h0.ne' h).elim, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]

/-- Every Rosiński measure is a finite Borel measure. -/
theorem IsRosinskiMeasure.isFiniteMeasure {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) : IsFiniteMeasure R := (isRosinskiMeasure_iff.mp hR).1
/-- Every Rosiński measure assigns zero mass to the origin. -/
theorem IsRosinskiMeasure.measure_singleton_zero {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) : R {0} = 0 := (isRosinskiMeasure_iff.mp hR).2.1
/-- Tail moment finiteness for a Rosiński measure on $\{\|x\| > 2\}$. -/
theorem IsRosinskiMeasure.tail_lintegral_lt_top {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) : ∫⁻ x in {x | 2 < ‖x‖},
      ENNReal.ofReal (rosinskiTailIntegrand α ‖x‖) ∂R < ⊤ := (isRosinskiMeasure_iff.mp hR).2.2

/-- The zero measure on $\mathbb{R}^d$ is a Rosiński measure for every index $\alpha$. -/
theorem isRosinskiMeasure_zero_measure (α : ℝ) :
    IsRosinskiMeasure α (0 : Measure (EuclideanSpace ℝ (Fin d))) :=
  isRosinskiMeasure_iff.mpr ⟨⟨by simp⟩, by simp, by simp⟩

/-- For $\alpha < 0$, $R$ is a Rosiński measure iff $R$ is finite and $R(\{0\}) = 0$. -/
theorem isRosinskiMeasure_iff_of_neg {α : ℝ} (hα : α < 0)
    {R : Measure (EuclideanSpace ℝ (Fin d))} :
    IsRosinskiMeasure α R ↔ IsFiniteMeasure R ∧ R {0} = 0 := by simp [isRosinskiMeasure_iff, hα]

/-- Regime characterization of `IsRosinskiMeasure` at $\alpha = 0$. -/
theorem isRosinskiMeasure_zero_iff {R : Measure (EuclideanSpace ℝ (Fin d))} :
    IsRosinskiMeasure 0 R ↔ IsFiniteMeasure R ∧ R {0} = 0 ∧
      ∫⁻ x in {x | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂R < ⊤ := by simp [isRosinskiMeasure_iff]

/-- Regime characterization of `IsRosinskiMeasure` at $\alpha = 1$. -/
theorem isRosinskiMeasure_one_iff {R : Measure (EuclideanSpace ℝ (Fin d))} :
    IsRosinskiMeasure 1 R ↔ IsFiniteMeasure R ∧ R {0} = 0 ∧
      ∫⁻ x in {x | 2 < ‖x‖}, ENNReal.ofReal (‖x‖ * Real.log ‖x‖) ∂R < ⊤ := by
  simp_rw [isRosinskiMeasure_iff, rosinskiTailIntegrand_one]

/-- Regime characterization of `IsRosinskiMeasure` for $\alpha \in (0, 2) \setminus \{1\}$. -/
theorem isRosinskiMeasure_iff_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2 \ {(1 : ℝ)})
    {R : Measure (EuclideanSpace ℝ (Fin d))} : IsRosinskiMeasure α R ↔
      IsFiniteMeasure R ∧ R {0} = 0 ∧ ∫⁻ x in {x | 2 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ α) ∂R < ⊤ := by
  simp_rw [isRosinskiMeasure_iff, rosinskiTailIntegrand_of_pos_ne_one hα.1.1 hα.2]

private lemma log_le_inv_mul_rpow {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Real.log r ≤ ε⁻¹ * r ^ ε := by
  have h1 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr ε)).trans
    (sub_le_self _ zero_le_one)
  rw [Real.log_rpow hr] at h1; exact (le_inv_mul_iff₀ hε).mpr (by linarith)
private lemma rpow_one_le_inv_log_two_mul {r : ℝ} (hr : 2 < r) :
    r ≤ (Real.log 2)⁻¹ * (r * Real.log r) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc r = (Real.log 2)⁻¹ * (r * Real.log 2) := by field_simp [hlog2.ne']
    _ ≤ (Real.log 2)⁻¹ * (r * Real.log r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.log_le_log zero_lt_two hr.le) (by linarith)) (inv_nonneg.mpr hlog2.le)
private lemma rosinskiTailIntegrand_le_const_mul {α' α : ℝ} (hle : α' ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 2 < r →
      rosinskiTailIntegrand α' r ≤ C * rosinskiTailIntegrand α r := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨1, zero_le_one, fun _ _ ↦ by simp⟩
  by_cases hα'neg : α' < 0
  · exact ⟨0, le_rfl, fun r _ ↦ by simp [hα'neg]⟩
  push Not at hα'neg; have hαpos : 0 < α := lt_of_le_of_lt hα'neg hlt
  rcases eq_or_lt_of_le hα'neg with rfl | hα'pos
  · by_cases hα1 : α = 1
    · refine ⟨1, zero_le_one, fun r hr ↦ ?_⟩
      rw [rosinskiTailIntegrand_zero, hα1, rosinskiTailIntegrand_one, one_mul]
      nlinarith [Real.log_pos (one_lt_two.trans hr)]
    · exact ⟨α⁻¹, inv_nonneg.mpr hαpos.le, fun r hr ↦ by
        rw [rosinskiTailIntegrand_zero, rosinskiTailIntegrand_of_pos_ne_one hαpos hα1]
        exact log_le_inv_mul_rpow (zero_lt_two.trans hr) hαpos⟩
  · by_cases hα'1 : α' = 1
    · have hε : 0 < α - 1 := by linarith
      refine ⟨(α - 1)⁻¹, inv_nonneg.mpr hε.le, fun r hr ↦ ?_⟩
      have hr0 : 0 < r := zero_lt_two.trans hr
      rw [hα'1, rosinskiTailIntegrand_one,
        rosinskiTailIntegrand_of_pos_ne_one hαpos (hα'1 ▸ hlt).ne']
      calc r * Real.log r ≤ r * ((α - 1)⁻¹ * r ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (log_le_inv_mul_rpow hr0 hε) hr0.le
        _ = (α - 1)⁻¹ * (r ^ (1 : ℝ) * r ^ (α - 1)) := by rw [Real.rpow_one]; ring
        _ = (α - 1)⁻¹ * r ^ α := by rw [← Real.rpow_add hr0]; ring_nf
    · by_cases hα1 : α = 1
      · refine ⟨(Real.log 2)⁻¹, inv_nonneg.mpr (Real.log_pos one_lt_two).le, fun r hr ↦ ?_⟩
        rw [rosinskiTailIntegrand_of_pos_ne_one hα'pos hα'1, hα1, rosinskiTailIntegrand_one]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (hα1 ▸ hlt.le)).trans
          (by simpa [Real.rpow_one] using rpow_one_le_inv_log_two_mul hr)
      · exact ⟨1, zero_le_one, fun r hr ↦ by
          rw [rosinskiTailIntegrand_of_pos_ne_one hα'pos hα'1,
            rosinskiTailIntegrand_of_pos_ne_one hαpos hα1, one_mul]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) hlt.le⟩

/-- Monotonicity of `IsRosinskiMeasure` in the stability index $\alpha$. -/
theorem IsRosinskiMeasure.mono {α' α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hle : α' ≤ α) : IsRosinskiMeasure α' R := by
  refine isRosinskiMeasure_iff.mpr ⟨hR.isFiniteMeasure, hR.measure_singleton_zero, ?_⟩
  obtain ⟨C, hC, hbound⟩ := rosinskiTailIntegrand_le_const_mul hle
  have hS : MeasurableSet {x : Euc d | 2 < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  refine lt_of_le_of_lt (b := ENNReal.ofReal C *
      ∫⁻ x in {x | 2 < ‖x‖}, ENNReal.ofReal (rosinskiTailIntegrand α ‖x‖) ∂R) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR.tail_lintegral_lt_top)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  exact setLIntegral_mono' hS fun x hx ↦
    ENNReal.ofReal_mul hC ▸ ENNReal.ofReal_le_ofReal (hbound hx)

/-- Nonnegative scalar multiples of a Rosiński measure are Rosiński measures. -/
theorem IsRosinskiMeasure.smul {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (c : ℝ≥0) : IsRosinskiMeasure α ((c : ℝ≥0∞) • R) := by
  have := hR.isFiniteMeasure
  refine isRosinskiMeasure_iff.mpr ⟨⟨by simp [ENNReal.mul_lt_top, measure_lt_top]⟩,
    by simp [hR.measure_singleton_zero], ?_⟩
  rw [Measure.restrict_smul, lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hR.tail_lintegral_lt_top

/-- Scaling a Rosiński measure by `ENNReal.ofReal c` yields a Rosiński measure. -/
theorem IsRosinskiMeasure.ofReal_smul {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (c : ℝ) : IsRosinskiMeasure α (ENNReal.ofReal c • R) := by
  simpa [ENNReal.ofReal] using hR.smul c.toNNReal

/-- Finite sums of Rosiński measures for index $\alpha$ are Rosiński measures for index $\alpha$. -/
theorem IsRosinskiMeasure.add {α : ℝ} {R₁ R₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hR₁ : IsRosinskiMeasure α R₁) (hR₂ : IsRosinskiMeasure α R₂) :
    IsRosinskiMeasure α (R₁ + R₂) := by
  have := hR₁.isFiniteMeasure; have := hR₂.isFiniteMeasure
  refine isRosinskiMeasure_iff.mpr ⟨inferInstance,
    by simp [hR₁.measure_singleton_zero, hR₂.measure_singleton_zero], ?_⟩
  rw [Measure.restrict_add, lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨hR₁.tail_lintegral_lt_top, hR₂.tail_lintegral_lt_top⟩

/-- For $\alpha \ge 1$, every Rosiński measure $R$ has finite first norm moment. -/
theorem IsRosinskiMeasure.integrable_norm {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hα : 1 ≤ α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) R := by
  have := hR.isFiniteMeasure; have h1 := (isRosinskiMeasure_one_iff.mp (hR.mono hα)).2.2
  set S : Set (Euc d) := {x | 2 < ‖x‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integrableOn_univ, ← compl_union_self S, integrableOn_union]
  refine ⟨IntegrableOn.of_bound (measure_lt_top R _) continuous_norm.aestronglyMeasurable 2
    (by filter_upwards [ae_restrict_mem hS.compl] with x hx using by simpa using not_lt.mp hx),
    continuous_norm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (Real.log 2)⁻¹ *
      ∫⁻ x in S, ENNReal.ofReal (‖x‖ * Real.log ‖x‖) ∂R) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  refine setLIntegral_mono' hS fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg x),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.log_pos one_lt_two).le)]
  exact ENNReal.ofReal_le_ofReal (rpow_one_le_inv_log_two_mul hx)

/-- For $\alpha \ge 1$, `id` on $\mathbb{R}^d$ is integrable under any Rosiński measure $R$. -/
theorem IsRosinskiMeasure.integrable_id {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (hα : 1 ≤ α) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) R :=
  (integrable_norm_iff aestronglyMeasurable_id).mp (hR.integrable_norm hα)

/-- Normalizing any nonzero finite measure on $\mathbb{R}^d$ produces a probability measure. -/
theorem isProbabilityMeasure_normalizedMeasure (R : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure R] (hR : R ≠ 0) : IsProbabilityMeasure (normalizedMeasure R) :=
  ⟨by rw [normalizedMeasure_def, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hR) (measure_ne_top R univ)⟩

end Rosinski

/-! ### Radial Gamma integral, Lévy measure, and $\mathrm{TS}^p_\alpha(R, b)$ law -/

section TemperedStableLaw
variable {d : ℕ}

/-- Radial Gamma integral $\int_0^\infty t^{s - 1} e^{-t^p}\,dt = p^{-1}\Gamma(s / p)$ ($p,s>0$). -/
theorem integral_rpow_sub_one_mul_exp_neg_rpow {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(t ^ p)) = p⁻¹ * Real.Gamma (s / p) := by
  simpa [one_div, sub_add_cancel] using integral_rpow_mul_exp_neg_rpow hp (q := s - 1) (by linarith)

private lemma lintegral_of_pos_integral {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ}
    (hf : ∀ t ∈ S, 0 ≤ f t) {v : ℝ} (hv : 0 < v) (hint : ∫ t in S, f t = v) :
    ∫⁻ t in S, ENNReal.ofReal (f t) = ENNReal.ofReal v := by
  have hi : IntegrableOn f S := by
    by_contra hnot; exact hv.ne' (hint ▸ MeasureTheory.integral_undef hnot)
  rw [← hint, ← ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem hS] with x hx using hf x hx
private lemma lintegral_rpow_sub_one_mul_exp_neg_rpow {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(t ^ p))) =
      ENNReal.ofReal (p⁻¹ * Real.Gamma (s / p)) :=
  lintegral_of_pos_integral measurableSet_Ioi
    (fun _ ht ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
    (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hs hp)))
    (integral_rpow_sub_one_mul_exp_neg_rpow hp hs)
private lemma lintegral_Ioc_rpow {a c : ℝ} (ha : -1 < a) (hc : 0 < c) :
    ∫⁻ t in Ioc (0 : ℝ) c, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (c ^ (a + 1) / (a + 1)) := by
  refine lintegral_of_pos_integral measurableSet_Ioc (fun _ ht ↦ Real.rpow_nonneg ht.1.le _)
    (div_pos (Real.rpow_pos_of_pos hc _) (by linarith)) ?_
  rw [← intervalIntegral.integral_of_le hc.le, integral_rpow (Or.inl ha),
    Real.zero_rpow (by linarith), sub_zero]
private lemma lintegral_Ioi_rpow {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (c ^ (a + 1) / (-a - 1)) := by
  refine lintegral_of_pos_integral measurableSet_Ioi
    (fun _ ht ↦ Real.rpow_nonneg (hc.trans ht).le _)
    (div_pos (Real.rpow_pos_of_pos hc _) (by linarith)) ?_
  rw [integral_Ioi_rpow_of_lt ha hc]
  field_simp [show a + 1 ≠ 0 by linarith, show -a - 1 ≠ 0 by linarith]; ring
private lemma lintegral_Ioc_inv_one {r : ℝ} (hr : 1 < r) :
    ∫⁻ t in Ioc r⁻¹ (1 : ℝ), ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log r) := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  refine lintegral_of_pos_integral measurableSet_Ioc
    (fun _ ht ↦ inv_nonneg.mpr ((inv_pos.mpr hrpos).trans ht.1).le) (Real.log_pos hr) ?_
  rw [← intervalIntegral.integral_of_le (inv_le_one_of_one_le₀ hr.le),
    integral_inv_of_pos (inv_pos.mpr hrpos) zero_lt_one, div_inv_eq_mul, one_mul]
private lemma rpow_mul_inv_rpow {r a b : ℝ} (hr : 0 < r) : r ^ a * (r⁻¹) ^ b = r ^ (a - b) := by
  rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, sub_eq_add_neg]

@[grind =] theorem tsPsi_zero_left (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tsPsi α 0 x = 0 := by simp [tsPsi_apply]
@[grind =] theorem tsPsi_zero_right (α : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    tsPsi α z 0 = 0 := by simp [tsPsi_apply]

/-- Scaling symmetry $\psi_\alpha(a z, x) = \psi_\alpha(z, a x)$ of `tsPsi`. -/
theorem tsPsi_smul (α a : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    tsPsi α (a • z) x = tsPsi α z (a • x) := by
  simp [tsPsi_apply, real_inner_smul_left, real_inner_smul_right]

private lemma measurable_tsRadialWeight (α p : ℝ) :
    Measurable fun t : ℝ ↦ t ^ (-1 - α) * Real.exp (-(t ^ p)) :=
  (measurable_id.pow_const (-1 - α)).mul (measurable_id.pow_const p).neg.exp
private lemma measurable_prod_smul : Measurable fun q : Euc d × ℝ ↦ q.2 • q.1 :=
  (continuous_snd.smul continuous_fst).measurable

/-- The radial tempering measure on $(0, \infty)$ is $\sigma$-finite (hence s-finite). -/
instance instSFiniteTsRadialMeasure (α p : ℝ) : SFinite (tsRadialMeasure α p) := by
  rw [tsRadialMeasure_def]; infer_instance

/-- Nonnegative Lebesgue integral change of variables for `tsLevyMeasure α p R`. -/
theorem lintegral_tsLevyMeasure (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂tsLevyMeasure α p R = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
      f (t • x) * ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p)))) ∂R := by
  rw [tsLevyMeasure_def, lintegral_map hf measurable_prod_smul,
    lintegral_prod (f := fun q ↦ f (q.2 • q.1)) (hf.comp measurable_prod_smul).aemeasurable]
  refine lintegral_congr fun x ↦ ?_; dsimp only
  rw [tsRadialMeasure_def, lintegral_withDensity_eq_lintegral_mul _
    (measurable_tsRadialWeight α p).ennreal_ofReal
    (g := fun t : ℝ ↦ f (t • x)) (hf.comp (continuous_id.smul continuous_const).measurable)]
  simp [Pi.mul_apply, mul_comm]

/-- Polar integral formula for `tsLevyMeasure α p R` on any Borel set $B \subseteq \mathbb{R}^d$. -/
theorem tsLevyMeasure_apply (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    tsLevyMeasure α p R B = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
      B.indicator 1 (t • x) * ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p)))) ∂R := by
  rw [← lintegral_indicator_one hB, lintegral_tsLevyMeasure α p R (measurable_one.indicator hB)]

@[simp] theorem tsLevyMeasure_zero (α p : ℝ) :
    tsLevyMeasure α p (0 : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by simp [tsLevyMeasure_def]

theorem tsLevyMeasure_add (α p : ℝ) (R₁ R₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite R₁] [SFinite R₂] :
    tsLevyMeasure α p (R₁ + R₂) = tsLevyMeasure α p R₁ + tsLevyMeasure α p R₂ := by
  rw [tsLevyMeasure_def, tsLevyMeasure_def, tsLevyMeasure_def, Measure.add_prod,
    Measure.map_add _ _ measurable_prod_smul]

/-- Bochner integral change of variables for `tsLevyMeasure α p R`. -/
theorem integral_tsLevyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) [SFinite R]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Integrable f (tsLevyMeasure α p R)) :
    ∫ y, f y ∂tsLevyMeasure α p R =
      ∫ x, (∫ t in Ioi (0 : ℝ), (t ^ (-1 - α) * Real.exp (-(t ^ p))) • f (t • x)) ∂R := by
  rw [tsLevyMeasure_def] at hf ⊢
  have hprod := (integrable_map_measure hf.aestronglyMeasurable
    measurable_prod_smul.aemeasurable).mp hf
  rw [integral_map measurable_prod_smul.aemeasurable hf.aestronglyMeasurable,
    integral_prod (fun q ↦ f (q.2 • q.1)) hprod]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [tsRadialMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_tsRadialWeight α p).aemeasurable]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)

private def tsMasterDom (α s : ℝ) : ℝ := if α < 1 then min s 1 else min (s ^ 2) s
private lemma continuous_tsMasterDom (α : ℝ) : Continuous (tsMasterDom α) := by
  unfold tsMasterDom; split_ifs
  exacts [continuous_id.min continuous_const, (continuous_id.pow 2).min continuous_id]
private lemma tsMasterDom_nonneg (α : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tsMasterDom α s := by
  unfold tsMasterDom; split_ifs; exacts [le_min hs zero_le_one, le_min (sq_nonneg s) hs]

private lemma inner_masterDom_bound {α p : ℝ} (hα : α < 2) (hp : 0 < p) :
    ∃ C₁ C₂ : ℝ, ∀ ⦃r : ℝ⦄, 2 < r → ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (tsMasterDom α (t * r) * (t ^ (-1 - α) * Real.exp (-(t ^ p)))) ≤
      ENNReal.ofReal C₁ + ENNReal.ofReal C₂ * ENNReal.ofReal (rosinskiTailIntegrand α r) := by
  by_cases hαneg : α < 0
  · refine ⟨p⁻¹ * Real.Gamma ((-α) / p), 0, fun r _ ↦ ?_⟩
    simp only [ENNReal.ofReal_zero, zero_mul, add_zero]
    rw [← lintegral_rpow_sub_one_mul_exp_neg_rpow hp (neg_pos.mpr hαneg)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    simp only [tsMasterDom, hαneg.trans zero_lt_one, ↓reduceIte]
    simpa [show (-α) - 1 = -1 - α by ring] using mul_le_of_le_one_left
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)) (min_le_right _ _)
  push Not at hαneg; set p₀ : ℝ := if α < 1 then 0 else 1; set q : ℝ := p₀ + 1
  have hp₀_le : p₀ ≤ α := by dsimp [p₀]; split_ifs <;> linarith
  have hα_lt_q : α < q := by dsimp [q, p₀]; split_ifs <;> linarith
  have hgp : 0 ≤ p⁻¹ * Real.Gamma (1 / p) :=
    mul_nonneg (inv_nonneg.mpr hp.le) (Real.Gamma_pos_of_pos (div_pos zero_lt_one hp)).le
  set C₁ : ℝ := if α = 0 then 1 + p⁻¹ * Real.Gamma (1 / p) else 0
  set C₂ : ℝ := if α = 0 then 1
    else if α = 1 then (1 + p⁻¹ * Real.Gamma (1 / p)) * (Real.log 2)⁻¹ + 1
    else 1 / (q - α) + 1 / (α - p₀)
  refine ⟨C₁, C₂, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_two.trans hr; have hr1 : 1 < r := one_lt_two.trans hr
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr0
  set g := fun t : ℝ ↦ ENNReal.ofReal (tsMasterDom α (t * r) * (t ^ (-1 - α) * Real.exp (-(t ^ p))))
  have hdom_q : ∀ s ≥ 0, tsMasterDom α s ≤ s ^ q := fun s _ ↦ by
    dsimp [tsMasterDom, q, p₀]; split_ifs
    exacts [by simp [zero_add, Real.rpow_one], by simp [show (1 : ℝ) + 1 = 2 by norm_num]]
  have hdom_p₀ : ∀ s ≥ 0, tsMasterDom α s ≤ s ^ p₀ := fun s _ ↦ by
    dsimp [tsMasterDom, p₀]; split_ifs <;> simp [Real.rpow_one]
  have hcov : Ioi (0 : ℝ) ⊆ Ioc 0 r⁻¹ ∪ Ioi r⁻¹ := fun t ht ↦
    (le_or_gt t r⁻¹).imp (fun h1 ↦ ⟨ht, h1⟩) id
  have IA : ∫⁻ t in Ioc 0 r⁻¹, g t ≤ ENNReal.ofReal (r ^ α / (q - α)) := by
    have heq : ENNReal.ofReal (r ^ α / (q - α)) =
        ENNReal.ofReal (r ^ q) * ∫⁻ t in Ioc 0 r⁻¹, ENNReal.ofReal (t ^ (q - α - 1)) := by
      rw [lintegral_Ioc_rpow (by linarith) hrinv, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le q)]
      congr 1; rw [sub_add_cancel, ← mul_div_assoc, rpow_mul_inv_rpow hr0]; ring_nf
    rw [heq, ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_; have ht0 : 0 < t := ht.1
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le q)]; refine ENNReal.ofReal_le_ofReal ?_
    calc tsMasterDom α (t * r) * (t ^ (-1 - α) * Real.exp (-(t ^ p)))
        ≤ (t * r) ^ q * (t ^ (-1 - α) * 1) := mul_le_mul (hdom_q _ (by positivity))
          (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (Real.rpow_nonneg ht0.le p))) (Real.rpow_nonneg ht0.le _))
          (by positivity) (by positivity)
      _ = r ^ q * (t ^ q * t ^ (-1 - α)) := by rw [Real.mul_rpow ht0.le hr0.le]; ring
      _ = r ^ q * t ^ (q - α - 1) := by rw [← Real.rpow_add ht0]; ring_nf
  have IB_le : ∫⁻ t in Ioi r⁻¹, g t ≤ ENNReal.ofReal (r ^ p₀) *
      ∫⁻ t in Ioi r⁻¹, ENNReal.ofReal (t ^ (p₀ - α - 1) * Real.exp (-(t ^ p))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_; have ht0 : 0 < t := hrinv.trans ht
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le p₀)]; refine ENNReal.ofReal_le_ofReal ?_
    calc tsMasterDom α (t * r) * (t ^ (-1 - α) * Real.exp (-(t ^ p)))
        ≤ (t * r) ^ p₀ * (t ^ (-1 - α) * Real.exp (-(t ^ p))) :=
          mul_le_mul_of_nonneg_right (hdom_p₀ _ (by positivity))
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _))
      _ = r ^ p₀ * ((t ^ p₀ * t ^ (-1 - α)) * Real.exp (-(t ^ p))) := by
          rw [Real.mul_rpow ht0.le hr0.le]; ring
      _ = r ^ p₀ * (t ^ (p₀ - α - 1) * Real.exp (-(t ^ p))) := by rw [← Real.rpow_add ht0]; ring_nf
  rcases eq_or_lt_of_le hp₀_le with hα_eq | hα_gt
  · have hcov2 : Ioi r⁻¹ ⊆ Ioc r⁻¹ 1 ∪ Ioi 1 := fun t ht ↦
      (le_or_gt t 1).imp (fun h1 ↦ ⟨ht, h1⟩) id
    have hlog_ib : ∫⁻ t in Ioi r⁻¹, ENNReal.ofReal (t ^ (-1 : ℝ) * Real.exp (-(t ^ p))) ≤
        ENNReal.ofReal (Real.log r + p⁻¹ * Real.Gamma (1 / p)) := by
      rw [ENNReal.ofReal_add (Real.log_pos hr1).le hgp, ← lintegral_Ioc_inv_one hr1,
        ← lintegral_rpow_sub_one_mul_exp_neg_rpow hp zero_lt_one]
      refine ((lintegral_mono_set hcov2).trans (lintegral_union_le _ _ _)).trans (add_le_add ?_ ?_)
      · refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
        have ht0 : 0 < t := hrinv.trans ht.1; rw [Real.rpow_neg_one]
        exact mul_le_of_le_one_right (inv_nonneg.mpr ht0.le)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg ht0.le p)))
      · refine (setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) ↦
          ENNReal.ofReal_le_ofReal ?_).trans (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num))
          (Real.exp_nonneg _)
    have IB : ∫⁻ t in Ioi r⁻¹, g t ≤
        ENNReal.ofReal (r ^ α * (Real.log r + p⁻¹ * Real.Gamma (1 / p))) := by
      rw [hα_eq, sub_self, zero_sub] at IB_le
      exact IB_le.trans ((mul_le_mul_of_nonneg_left hlog_ib (by positivity)).trans_eq
        (ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le α)).symm)
    have htot := ((lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)).trans
      (add_le_add IA IB)
    rw [show q - α = 1 by dsimp [q]; linarith, div_one] at htot
    by_cases hα1 : α < 1
    · have hα0 : α = 0 := by dsimp [p₀] at hα_eq; split_ifs at hα_eq; linarith
      subst hα0; dsimp [C₁, C₂]
      simp only [↓reduceIte, Real.rpow_zero, one_mul, rosinskiTailIntegrand_zero] at htot ⊢
      refine htot.trans_eq ?_
      rw [ENNReal.ofReal_add (Real.log_pos hr1).le hgp, ENNReal.ofReal_add zero_le_one hgp,
        ENNReal.ofReal_one, one_mul]; ac_rfl
    · have hα_one : α = 1 := by dsimp [p₀] at hα_eq; split_ifs at hα_eq; linarith
      subst hα_one
      have hC₂ : 0 ≤ C₂ := by
        dsimp [C₂]; simp only [one_ne_zero, ↓reduceIte]
        exact add_nonneg (mul_nonneg (add_nonneg zero_le_one hgp)
          (inv_nonneg.mpr (Real.log_pos one_lt_two).le)) zero_le_one
      refine htot.trans ?_; dsimp [C₁]
      rw [ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim, ENNReal.ofReal_zero, zero_add,
        ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (Real.rpow_nonneg hr0.le 1) (add_nonneg (Real.log_pos hr1).le hgp)),
        ← ENNReal.ofReal_mul hC₂, rosinskiTailIntegrand_one]
      refine ENNReal.ofReal_le_ofReal ?_; have hrl := rpow_one_le_inv_log_two_mul hr
      dsimp [C₂]; simp only [one_ne_zero, ↓reduceIte, Real.rpow_one]; nlinarith
  · have hαpos : 0 < α := lt_of_le_of_lt (by dsimp [p₀]; split_ifs <;> norm_num) hα_gt
    have hα_ne1 : α ≠ 1 := by dsimp [p₀] at hα_gt; split_ifs at hα_gt <;> linarith
    have hu : ∫⁻ t in Ioi r⁻¹, ENNReal.ofReal (t ^ (p₀ - α - 1) * Real.exp (-(t ^ p))) ≤
        ENNReal.ofReal ((r⁻¹) ^ (p₀ - α) / (α - p₀)) := by
      have heq := lintegral_Ioi_rpow (a := p₀ - α - 1) (by linarith) hrinv
      rw [sub_add_cancel, show -(p₀ - α - 1) - 1 = α - p₀ by ring] at heq; rw [← heq]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      have ht0 : 0 < t := hrinv.trans ht
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg ht0.le p)))
    have IB : ∫⁻ t in Ioi r⁻¹, g t ≤ ENNReal.ofReal (r ^ α / (α - p₀)) := by
      refine IB_le.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le p₀)]
      congr 1; rw [← mul_div_assoc, rpow_mul_inv_rpow hr0]; ring_nf
    have hC₁ : C₁ = 0 := ite_eq_right_iff.mpr fun h ↦ (hαpos.ne' h).elim
    have hC₂ : C₂ = 1 / (q - α) + 1 / (α - p₀) := by
      dsimp [C₂]; rw [ite_eq_right_iff.mpr fun h ↦ (hαpos.ne' h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hα_ne1 h).elim]
    rw [hC₁, hC₂, ENNReal.ofReal_zero, zero_add, rosinskiTailIntegrand_of_pos_ne_one hαpos hα_ne1]
    refine ((lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)).trans
      ((add_le_add IA IB).trans_eq ?_)
    have hqpos : 0 < q - α := sub_pos.mpr hα_lt_q; have hppos : 0 < α - p₀ := sub_pos.mpr hα_gt
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma integrable_tsMasterDom {α p : ℝ} {R : Measure (Euc d)} (hα : α < 2) (hp : 0 < p)
    (hR : IsRosinskiMeasure α R) :
    Integrable (fun y : Euc d ↦ tsMasterDom α ‖y‖) (tsLevyMeasure α p R) := by
  have := hR.isFiniteMeasure
  have hc : Continuous fun y : Euc d ↦ tsMasterDom α ‖y‖ :=
    (continuous_tsMasterDom α).comp continuous_norm
  refine ⟨hc.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_norm]
  have hnorm : (fun y : Euc d ↦ ENNReal.ofReal ‖tsMasterDom α ‖y‖‖) =
      fun y ↦ ENNReal.ofReal (tsMasterDom α ‖y‖) :=
    funext fun y ↦ by rw [Real.norm_of_nonneg (tsMasterDom_nonneg α (norm_nonneg y))]
  rw [hnorm, lintegral_tsLevyMeasure α p R hc.measurable.ennreal_ofReal]
  set S : Set (Euc d) := {x | 2 < ‖x‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← lintegral_add_compl _ hS]; refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · obtain ⟨C₁, C₂, hb⟩ := inner_masterDom_bound hα hp
    calc ∫⁻ x in S, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (tsMasterDom α ‖t • x‖) *
          ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p)))) ∂R
        ≤ ∫⁻ x in S, (ENNReal.ofReal C₁ +
            ENNReal.ofReal C₂ * ENNReal.ofReal (rosinskiTailIntegrand α ‖x‖)) ∂R :=
          setLIntegral_mono' hS fun x hx ↦ (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            rw [← ENNReal.ofReal_mul (tsMasterDom_nonneg α (norm_nonneg _)), norm_smul,
              Real.norm_of_nonneg ht.le]).le.trans (hb hx)
      _ = (∫⁻ _ in S, ENNReal.ofReal C₁ ∂R) +
            ENNReal.ofReal C₂ * ∫⁻ x in S, ENNReal.ofReal (rosinskiTailIntegrand α ‖x‖) ∂R := by
          rw [lintegral_add_left' measurable_const.aemeasurable,
            lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by simp [ENNReal.mul_lt_top, measure_lt_top],
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR.tail_lintegral_lt_top⟩
  · set q : ℝ := if α < 1 then 1 else 2
    have hqα : 0 < q - α := by dsimp [q]; split_ifs <;> linarith
    set K₀ : ℝ := 4 * (p⁻¹ * Real.Gamma ((q - α) / p))
    refine lt_of_le_of_lt (b := ∫⁻ _ in Sᶜ, ENNReal.ofReal K₀ ∂R) ?_
      (by simp [ENNReal.mul_lt_top, measure_lt_top])
    refine setLIntegral_mono' hS.compl fun x hx ↦ ?_; have hx2 : ‖x‖ ≤ 2 := not_lt.mp hx
    have hval : ENNReal.ofReal K₀ = ENNReal.ofReal 4 * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ ((q - α) - 1) * Real.exp (-(t ^ p))) := by
      rw [lintegral_rpow_sub_one_mul_exp_neg_rpow hp hqα, ← ENNReal.ofReal_mul (by positivity)]
    rw [hval, ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_; change 0 < t at ht
    rw [← ENNReal.ofReal_mul (tsMasterDom_nonneg α (norm_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have hw : 0 ≤ t ^ (-1 - α) * Real.exp (-(t ^ p)) :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
    have hdom : tsMasterDom α ‖t • x‖ ≤ 4 * t ^ q := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]; dsimp [tsMasterDom, q]; split_ifs with h1
      · rw [Real.rpow_one]
        exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hx2 ht.le).trans (by linarith))
      · have hsq : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
        rw [Real.rpow_two]; exact (min_le_left _ _).trans
          (by rw [mul_pow]; nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left hsq (sq_nonneg t)])
    calc tsMasterDom α ‖t • x‖ * (t ^ (-1 - α) * Real.exp (-(t ^ p)))
        ≤ (4 * t ^ q) * (t ^ (-1 - α) * Real.exp (-(t ^ p))) := mul_le_mul_of_nonneg_right hdom hw
      _ = 4 * ((t ^ q * t ^ (-1 - α)) * Real.exp (-(t ^ p))) := by ring
      _ = 4 * (t ^ ((q - α) - 1) * Real.exp (-(t ^ p))) := by rw [← Real.rpow_add ht]; ring_nf

/-- For $\alpha < 2$, $p > 0$, and Rosiński $R$, `tsLevyMeasure α p R` is a Lévy measure. -/
theorem isLevyMeasure_tsLevyMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) :
    IsLevyMeasure (tsLevyMeasure α p R) := by
  have := hR.isFiniteMeasure; refine isLevyMeasure_iff.mpr ⟨?_, ?_⟩
  · rw [tsLevyMeasure_def, Measure.map_apply measurable_prod_smul (measurableSet_singleton 0),
      Measure.prod_apply ((measurableSet_singleton 0).preimage measurable_prod_smul)]
    have hae : ∀ᵐ x ∂R, x ≠ 0 := by rw [ae_iff]; simpa [not_not] using hR.measure_singleton_zero
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left
      ((measurableSet_singleton 0).preimage measurable_prod_smul)).aemeasurable).mpr ?_
    filter_upwards [hae] with x hx
    refine measure_mono_null (t := {0}) (fun t ht ↦ ?_) ?_
    · simp only [mem_preimage, mem_singleton_iff, smul_eq_zero] at ht ⊢; exact ht.resolve_right hx
    · rw [tsRadialMeasure_def, withDensity_apply _ (measurableSet_singleton 0)]; simp
  · have hdom := (integrable_tsMasterDom hα hp hR).2; rw [hasFiniteIntegral_iff_norm] at hdom
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_) hdom
    rw [Real.norm_of_nonneg (tsMasterDom_nonneg α (norm_nonneg y))]; dsimp [tsMasterDom]; split_ifs
    · by_cases hy : ‖y‖ ≤ 1
      exacts [min_le_min (by nlinarith [norm_nonneg y]) le_rfl,
        (min_le_right _ _).trans (le_min (by linarith [not_le.mp hy]) le_rfl)]
    · by_cases hy : ‖y‖ ≤ 1
      exacts [(min_le_left _ _).trans (le_min le_rfl (by nlinarith [norm_nonneg y])),
        min_le_min le_rfl (by linarith [not_le.mp hy])]

private def tsDriftCompensator (α : ℝ) (y : Euc d) : Euc d :=
  (1 / (1 + ‖y‖ ^ 2) - if 1 ≤ α then 1 else 0) • y
private lemma tsPsi_eq_drift_add_lk (α : ℝ) (z y : Euc d) :
    tsPsi α z y = (⟪z, tsDriftCompensator α y⟫_ℝ : ℂ) * Complex.I + levyKhintchineKernel z y := by
  simp only [tsDriftCompensator, real_inner_smul_right, real_inner_comm y z,
    levyKhintchineKernel_def, tsPsi_apply]; split_ifs <;> push_cast <;> ring
private lemma integrable_tsDriftCompensator {α p : ℝ} {R : Measure (Euc d)} (hα : α < 2)
    (hp : 0 < p) (hR : IsRosinskiMeasure α R) :
    Integrable (tsDriftCompensator α) (tsLevyMeasure α p R) := by
  have hcont : Continuous (tsDriftCompensator (d := d) α) :=
    ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun y ↦ (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne').sub continuous_const).smul continuous_id
  refine (integrable_tsMasterDom hα hp hR).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have hden : 0 < 1 + ‖y‖ ^ 2 := by positivity
  by_cases h1 : 1 ≤ α
  · have hsc : 1 / (1 + ‖y‖ ^ 2) - (1 : ℝ) = -(‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := by
      field_simp [hden.ne']; ring
    simp only [tsDriftCompensator, tsMasterDom, h1, not_lt.mpr h1, ↓reduceIte, hsc, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le), le_min_iff]
    refine ⟨?_, mul_le_of_le_one_left (norm_nonneg y) ((div_le_one hden).mpr (by linarith))⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y, sq_nonneg ‖y‖]
  · simp only [tsDriftCompensator, tsMasterDom, h1, not_le.mp h1, ↓reduceIte, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (1 + ‖y‖ ^ 2)), le_min_iff]
    refine ⟨mul_le_of_le_one_left (norm_nonneg y)
      ((div_le_one hden).mpr (by linarith [sq_nonneg ‖y‖])), ?_⟩
    rw [one_div, inv_mul_eq_div, div_le_one hden]; nlinarith [sq_nonneg (‖y‖ - 1)]

/-- Canonical Lévy triplet of $\mathrm{TS}^p_\alpha(R, b)$ on $\mathbb{R}^d$. -/
def tsLevyTriplet (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) : LevyTriplet d := by
  classical
  exact if h : α < 2 ∧ 0 < p ∧ IsRosinskiMeasure α R then
    { drift := b + ∫ y, tsDriftCompensator α y ∂tsLevyMeasure α p R
      cov := 0, cov_posSemidef := Matrix.PosSemidef.zero, levyMeasure := tsLevyMeasure α p R
      isLevyMeasure := isLevyMeasure_tsLevyMeasure h.1 h.2.1 h.2.2 }
  else LevyTriplet.gaussian b 0 Matrix.PosSemidef.zero

@[simp, grind =] theorem tsLevyTriplet_cov (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) : (tsLevyTriplet α p R b).cov = 0 := by
  unfold tsLevyTriplet; split_ifs; exacts [rfl, LevyTriplet.gaussian_cov _ _ _]

theorem tsLevyTriplet_levyMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin d)) :
    (tsLevyTriplet α p R b).levyMeasure = tsLevyMeasure α p R := by
  unfold tsLevyTriplet; split_ifs with h; exacts [rfl, (h ⟨hα, hp, hR⟩).elim]

/-- Integrability of `tsPsi α z` with respect to `tsLevyMeasure α p R`. -/
theorem integrable_tsPsi_tsLevyMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (tsPsi α z) (tsLevyMeasure α p R) := by
  have hD : Integrable (fun y ↦ (⟪z, tsDriftCompensator α y⟫_ℝ : ℂ) * Complex.I)
      (tsLevyMeasure α p R) :=
    (((innerSL ℝ z).integrable_comp (integrable_tsDriftCompensator hα hp hR)).ofReal).mul_const
      Complex.I
  rw [funext (tsPsi_eq_drift_add_lk α z)]
  exact hD.add (integrable_levyKhintchineKernel (isLevyMeasure_tsLevyMeasure hα hp hR) z)

/-- Lévy-measure integral form of the characteristic exponent `tsCharExp α p R b z`. -/
theorem tsCharExp_eq_integral_tsLevyMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b z : EuclideanSpace ℝ (Fin d)) :
    tsCharExp α p R b z = (⟪b, z⟫_ℝ : ℂ) * Complex.I + ∫ y, tsPsi α z y ∂tsLevyMeasure α p R := by
  have := hR.isFiniteMeasure
  rw [tsCharExp_apply, integral_tsLevyMeasure α p R (integrable_tsPsi_tsLevyMeasure hα hp hR z)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_); rw [Complex.real_smul, mul_comm]

/-- The Lévy–Khintchine exponent of `tsLevyTriplet α p R b` coincides with `tsCharExp α p R b`. -/
theorem levyKhintchineExponent_tsLevyTriplet {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b z : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent (tsLevyTriplet α p R b) z = tsCharExp α p R b z := by
  have hK := integrable_levyKhintchineKernel (isLevyMeasure_tsLevyMeasure hα hp hR) z
  have hDc := integrable_tsDriftCompensator hα hp hR
  have hD : Integrable (fun y ↦ (⟪z, tsDriftCompensator α y⟫_ℝ : ℂ) * Complex.I)
      (tsLevyMeasure α p R) := (((innerSL ℝ z).integrable_comp hDc).ofReal).mul_const Complex.I
  have hinner : ⟪∫ y, tsDriftCompensator α y ∂tsLevyMeasure α p R, z⟫_ℝ =
      ∫ y, ⟪z, tsDriftCompensator α y⟫_ℝ ∂tsLevyMeasure α p R :=
    real_inner_comm _ z ▸ ((innerSL ℝ z).integral_comp_comm hDc).symm
  have htr : tsLevyTriplet α p R b =
      { drift := b + ∫ y, tsDriftCompensator α y ∂tsLevyMeasure α p R
        cov := 0, cov_posSemidef := Matrix.PosSemidef.zero, levyMeasure := tsLevyMeasure α p R
        isLevyMeasure := isLevyMeasure_tsLevyMeasure hα hp hR } := by
    unfold tsLevyTriplet; split_ifs with h; exacts [rfl, (h ⟨hα, hp, hR⟩).elim]
  rw [tsCharExp_eq_integral_tsLevyMeasure hα hp hR b z, levyKhintchineExponent_def, htr]
  simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, sub_zero,
    inner_add_left]; simp_rw [hinner, tsPsi_eq_drift_add_lk]
  rw [integral_add hD hK, integral_mul_const, integral_complex_ofReal]; push_cast; ring

/-- Continuity of `tsCharExp α p R b` on $\mathbb{R}^d$. -/
theorem continuous_tsCharExp {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin d)) :
    Continuous (tsCharExp α p R b) :=
  (funext fun z ↦ (levyKhintchineExponent_tsLevyTriplet hα hp hR b z).symm) ▸
    continuous_levyKhintchineExponent _

/-- Probability measure of $\mathrm{TS}^p_\alpha(R, b)$ on $\mathbb{R}^d$. -/
def tsMeasure (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  levyKhintchineSemigroup (tsLevyTriplet α p R b) 1

theorem tsMeasure_def (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) :
    tsMeasure α p R b = levyKhintchineSemigroup (tsLevyTriplet α p R b) 1 := by rfl

instance isProbabilityMeasure_tsMeasure (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (tsMeasure α p R b) := by
  rw [tsMeasure_def]; infer_instance

/-- Every $\mathrm{TS}^p_\alpha(R, b)$ law is a pure-jump infinitely divisible law. -/
theorem isPureJumpInfDiv_tsMeasure (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) : IsPureJumpInfDiv (tsMeasure α p R b) :=
  ⟨tsLevyTriplet α p R b, tsLevyTriplet_cov α p R b, tsMeasure_def α p R b⟩

/-- Every $\mathrm{TS}^p_\alpha(R, b)$ law is infinitely divisible. -/
theorem isInfinitelyDivisible_tsMeasure (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) : IsInfinitelyDivisible (tsMeasure α p R b) :=
  (isPureJumpInfDiv_tsMeasure α p R b).isInfinitelyDivisible

/-- Characteristic function formula for $\mathrm{TS}^p_\alpha(R, b)$. -/
theorem charFun_tsMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b z : EuclideanSpace ℝ (Fin d)) :
    charFun (tsMeasure α p R b) z = Complex.exp (tsCharExp α p R b z) := by
  rw [tsMeasure_def, charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul,
    levyKhintchineExponent_tsLevyTriplet hα hp hR]

/-- Distinguished continuous logarithm of the characteristic function of `tsMeasure α p R b`. -/
theorem logCharFun_tsMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin d)) :
    (isInfinitelyDivisible_tsMeasure α p R b).logCharFun = tsCharExp α p R b :=
  ((isInfinitelyDivisible_tsMeasure α p R b).logCharFun_eq (continuous_tsCharExp hα hp hR b)
    (by simp [tsCharExp_apply]) (charFun_tsMeasure hα hp hR b)).symm

/-- Canonical Lévy measure of `tsMeasure α p R b` via Lévy–Khintchine uniqueness. -/
theorem levyMeasure_ofInfinitelyDivisible_tsMeasure {α p : ℝ}
    {R : Measure (EuclideanSpace ℝ (Fin d))} (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R)
    (b : EuclideanSpace ℝ (Fin d)) :
    (LevyTriplet.ofInfinitelyDivisible (isInfinitelyDivisible_tsMeasure α p R b)).levyMeasure =
      tsLevyMeasure α p R := by
  rw [ofInfinitelyDivisible_eq (isInfinitelyDivisible_tsMeasure α p R b) (tsMeasure_def α p R b),
    tsLevyTriplet_levyMeasure hα hp hR]

@[simp] theorem tsMeasure_zero_measure (α p : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    tsMeasure α p 0 b = Measure.dirac b := by
  classical
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  rw [charFun_dirac, tsMeasure_def, charFun_levyKhintchineSemigroup, NNReal.coe_one,
    Complex.ofReal_one, one_mul]
  by_cases h : α < 2 ∧ 0 < p ∧ IsRosinskiMeasure α (0 : Measure (Euc d))
  · rw [levyKhintchineExponent_tsLevyTriplet h.1 h.2.1 h.2.2]; simp [tsCharExp_apply]
  · unfold tsLevyTriplet; rw [dite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    simp [levyKhintchineExponent_gaussian]

/-- Characteristic function of a scalar multiple $x \mapsto c \cdot x$ under `tsMeasure`. -/
theorem charFun_map_smul_tsMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin d))
    (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    charFun ((tsMeasure α p R b).map (fun x ↦ c • x)) z =
      Complex.exp (tsCharExp α p R b (c • z)) := by
  rw [charFun_map_smul, charFun_tsMeasure hα hp hR]

/-- Scaling of `tsCharExp` at zero shift. -/
theorem tsCharExp_zero_smul (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : tsCharExp α p R 0 (c • z) =
      ∫ x, (∫ t in Ioi (0 : ℝ),
        tsPsi α z ((c * t) • x) * ((t ^ (-1 - α) * Real.exp (-(t ^ p)) : ℝ) : ℂ)) ∂R := by
  simp_rw [tsCharExp_apply, inner_zero_left, Complex.ofReal_zero, zero_mul, zero_add, tsPsi_smul,
    smul_smul]

/-- Additivity of `tsCharExp` in $(R, b)$. -/
theorem tsCharExp_add {α p : ℝ} {R₁ R₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR₁ : IsRosinskiMeasure α R₁) (hR₂ : IsRosinskiMeasure α R₂)
    (b₁ b₂ z : EuclideanSpace ℝ (Fin d)) :
    tsCharExp α p (R₁ + R₂) (b₁ + b₂) z = tsCharExp α p R₁ b₁ z + tsCharExp α p R₂ b₂ z := by
  have := hR₁.isFiniteMeasure; have := hR₂.isFiniteMeasure
  rw [tsCharExp_eq_integral_tsLevyMeasure hα hp (hR₁.add hR₂),
    tsCharExp_eq_integral_tsLevyMeasure hα hp hR₁, tsCharExp_eq_integral_tsLevyMeasure hα hp hR₂,
    tsLevyMeasure_add, inner_add_left,
    integral_add_measure (integrable_tsPsi_tsLevyMeasure hα hp hR₁ z)
      (integrable_tsPsi_tsLevyMeasure hα hp hR₂ z)]; push_cast; ring

/-- Convolution closure of $\mathrm{TS}^p_\alpha(R, b)$ in $(R, b)$. -/
theorem tsMeasure_conv {α p : ℝ} {R₁ R₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hp : 0 < p) (hR₁ : IsRosinskiMeasure α R₁) (hR₂ : IsRosinskiMeasure α R₂)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d)) :
    tsMeasure α p R₁ b₁ ∗ tsMeasure α p R₂ b₂ = tsMeasure α p (R₁ + R₂) (b₁ + b₂) := by
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  rw [charFun_conv, charFun_tsMeasure hα hp hR₁, charFun_tsMeasure hα hp hR₂,
    charFun_tsMeasure hα hp (hR₁.add hR₂), ← Complex.exp_add, tsCharExp_add hα hp hR₁ hR₂]

/-- Total mass of `tsLevyMeasure α p R` when $\alpha < 0$ and $p > 0$. -/
theorem tsLevyMeasure_univ_of_neg {α p : ℝ} (hα : α < 0) (hp : 0 < p)
    (R : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure R] :
    tsLevyMeasure α p R univ = ENNReal.ofReal (p⁻¹ * Real.Gamma ((-α) / p) * R.real univ) := by
  rw [tsLevyMeasure_apply α p R MeasurableSet.univ]; have hs : 0 < -α := neg_pos.mpr hα
  have hinner : ∀ x : Euc d, (∫⁻ t in Ioi (0 : ℝ), (univ : Set (Euc d)).indicator 1 (t • x) *
      ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p)))) =
        ENNReal.ofReal (p⁻¹ * Real.Gamma ((-α) / p)) := fun _ ↦ by
    simpa [show -1 - α = (-α) - 1 by ring] using lintegral_rpow_sub_one_mul_exp_neg_rpow hp hs
  simp_rw [hinner, lintegral_const, measureReal_def]
  rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hp.le)
    (Real.Gamma_pos_of_pos (div_pos hs hp)).le), ENNReal.ofReal_toReal (measure_ne_top R univ)]

/-- Normalized jump law of `tsLevyMeasure α p R` when $\alpha < 0$, $p > 0$, and $R \ne 0$. -/
theorem normalizedMeasure_tsLevyMeasure_of_neg {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 0) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) :
    normalizedMeasure (tsLevyMeasure α p R) =
      ((normalizedMeasure R).prod (ggaMeasure (-α) p 1)).map fun q ↦ q.2 • q.1 := by
  have := hR.isFiniteMeasure; have hs : 0 < -α := neg_pos.mpr hα
  have : IsProbabilityMeasure (normalizedMeasure R) := isProbabilityMeasure_normalizedMeasure R hR0
  have : IsProbabilityMeasure (ggaMeasure (-α) p 1) := ggaMeasure_of_pos hs hp zero_lt_one ▸
    TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure (div_pos hs hp) hp.ne'
      (Real.rpow_pos_of_pos zero_lt_one _)
  have hcpos : 0 < p⁻¹ * Real.Gamma ((-α) / p) :=
    mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hs hp))
  have hrad : tsRadialMeasure α p =
      ENNReal.ofReal (p⁻¹ * Real.Gamma ((-α) / p)) • ggaMeasure (-α) p 1 := by
    rw [ggaMeasure_of_pos hs hp zero_lt_one, Real.one_rpow,
      TauCeti.Probability.generalizedGammaMeasure_eq_withDensity, tsRadialMeasure_def,
      ← withDensity_smul _ (TauCeti.Probability.measurable_generalizedGammaPDF _ _ _),
      ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · rw [indicator_of_mem ht, Pi.smul_apply, smul_eq_mul,
        TauCeti.Probability.generalizedGammaPDF_of_pos (div_pos hs hp) hp.ne' zero_lt_one ht,
        ← ENNReal.ofReal_mul hcpos.le]; congr 1
      rw [abs_of_pos hp, one_mul, div_one, div_mul_cancel₀ _ hp.ne', show -1 - α = -α - 1 by ring]
      have hG : Real.Gamma (-α / p) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hs hp)).ne'
      field_simp [hp.ne']; rw [← neg_div, div_self hG]
    · rw [indicator_of_notMem ht, Pi.smul_apply,
        TauCeti.Probability.generalizedGammaPDF_of_nonpos (not_lt.mp ht), smul_zero]
  have hR_eq : R = R univ • normalizedMeasure R := by
    rw [normalizedMeasure_def, smul_smul, ENNReal.mul_inv_cancel
      (Measure.measure_univ_ne_zero.mpr hR0) (measure_ne_top R univ), one_smul]
  have hprod_smul : (R univ • normalizedMeasure R).prod
      (ENNReal.ofReal (p⁻¹ * Real.Gamma ((-α) / p)) • ggaMeasure (-α) p 1) =
      (ENNReal.ofReal (p⁻¹ * Real.Gamma ((-α) / p)) * R univ) •
        (normalizedMeasure R).prod (ggaMeasure (-α) p 1) := by
    ext s hsm; rw [Measure.prod_apply hsm, smul_apply, smul_eq_mul, Measure.prod_apply hsm]
    simp only [lintegral_smul_measure, smul_apply, smul_eq_mul]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hsm), ← mul_assoc, mul_comm (R univ)]
  have hM_eq : tsLevyMeasure α p R =
      (ENNReal.ofReal (p⁻¹ * Real.Gamma ((-α) / p)) * R univ) •
        ((normalizedMeasure R).prod (ggaMeasure (-α) p 1)).map fun q ↦ q.2 • q.1 := by
    conv_lhs => rw [tsLevyMeasure_def, hR_eq, hrad]
    rw [hprod_smul, Measure.map_smul]; exact measurable_prod_smul.aemeasurable
  rw [normalizedMeasure_def, tsLevyMeasure_univ_of_neg hα hp R, ENNReal.ofReal_mul hcpos.le,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top R univ), hM_eq, smul_smul,
    ENNReal.inv_mul_cancel
      (mul_ne_zero (ENNReal.ofReal_pos.mpr hcpos).ne' (Measure.measure_univ_ne_zero.mpr hR0))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top R univ)).ne, one_smul]

/-- Compound Poisson factorization of $\mathrm{TS}^p_\alpha(R, b)$ for $\alpha < 0$, $p > 0$,
$R \ne 0$. -/
theorem tsMeasure_eq_dirac_conv_compoundPoissonMeasure {α p : ℝ}
    {R : Measure (EuclideanSpace ℝ (Fin d))} (hα : α < 0) (hp : 0 < p)
    (hR : IsRosinskiMeasure α R) (hR0 : R ≠ 0) (b : EuclideanSpace ℝ (Fin d)) :
    tsMeasure α p R b = Measure.dirac b ∗ TauCeti.Probability.compoundPoissonMeasure
      (Real.toNNReal (p⁻¹ * Real.Gamma ((-α) / p) * R.real univ))
      (normalizedMeasure (tsLevyMeasure α p R)) := by
  have := hR.isFiniteMeasure
  have hMfin : IsFiniteMeasure (tsLevyMeasure α p R) :=
    ⟨tsLevyMeasure_univ_of_neg hα hp R ▸ ENNReal.ofReal_lt_top⟩
  have hpos : 0 < p⁻¹ * Real.Gamma ((-α) / p) * R.real univ :=
    mul_pos (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos (neg_pos.mpr hα) hp)))
      (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hR0) (measure_ne_top R univ))
  have hMne : tsLevyMeasure α p R ≠ 0 :=
    Measure.measure_univ_ne_zero.mp (tsLevyMeasure_univ_of_neg hα hp R ▸
      (ENNReal.ofReal_pos.mpr hpos).ne')
  have : IsProbabilityMeasure (normalizedMeasure (tsLevyMeasure α p R)) :=
    isProbabilityMeasure_normalizedMeasure _ hMne
  set r : ℝ≥0 := Real.toNNReal (p⁻¹ * Real.Gamma ((-α) / p) * R.real univ)
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  rw [charFun_tsMeasure (hα.trans zero_lt_two) hp hR, charFun_conv, charFun_dirac,
    TauCeti.Probability.charFun_compoundPoissonMeasure, ← Complex.exp_add]
  congr 1; rw [tsCharExp_eq_integral_tsLevyMeasure (hα.trans zero_lt_two) hp hR]; congr 1
  have hr_coe : (r : ℝ≥0∞) = tsLevyMeasure α p R univ := (tsLevyMeasure_univ_of_neg hα hp R).symm
  have hM_eq : tsLevyMeasure α p R = (r : ℝ≥0∞) • normalizedMeasure (tsLevyMeasure α p R) := by
    rw [normalizedMeasure_def, smul_smul, hr_coe, ENNReal.mul_inv_cancel
      (Measure.measure_univ_ne_zero.mpr hMne) (measure_ne_top _ univ), one_smul]
  conv_lhs => rw [hM_eq]
  rw [integral_smul_measure]; simp only [ENNReal.coe_toReal, Complex.real_smul]; congr 1
  have heq : tsPsi α z = fun y ↦ Complex.exp ((⟪y, z⟫_ℝ : ℂ) * Complex.I) - 1 :=
    funext fun y ↦ by simp [tsPsi_apply, show ¬ 1 ≤ α by linarith, real_inner_comm]
  have hint : Integrable (fun y : Euc d ↦ Complex.exp ((⟪y, z⟫_ℝ : ℂ) * Complex.I))
      (normalizedMeasure (tsLevyMeasure α p R)) := Integrable.of_bound (by fun_prop) 1
    (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [heq, integral_sub hint (integrable_const 1), ← charFun_apply]; simp

end TemperedStableLaw

/-! ### Univariate characteristic-exponent cumulants and $\mathrm{TS}^p_\alpha$ cumulants -/

@[simp] private lemma single_zero_zero :
    EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp [EuclideanSpace.single]
private lemma continuous_single_zero : Continuous (EuclideanSpace.single (0 : Fin 1) : ℝ → Euc 1) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i; simpa [Pi.single_apply] using continuous_id')

/-- Characteristic-exponent cumulant $c_k(\mu) = \mathrm{Re}((-i)^k \partial_u^k(\log \hat\mu)(0))$
of a univariate infinitely divisible law $\mu$ (guarded to $0$ otherwise). -/
def charCumulant (μ : Measure (EuclideanSpace ℝ (Fin 1))) (k : ℕ) : ℝ := by
  classical
  exact if hμ : IsInfinitelyDivisible μ then
    ((-Complex.I) ^ k *
      iteratedDeriv k (fun u : ℝ ↦ hμ.logCharFun (EuclideanSpace.single 0 u)) 0).re
  else 0

theorem charCumulant_of_isInfinitelyDivisible {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsInfinitelyDivisible μ) (k : ℕ) : charCumulant μ k = ((-Complex.I) ^ k *
      iteratedDeriv k (fun u : ℝ ↦ hμ.logCharFun (EuclideanSpace.single 0 u)) 0).re := by
  unfold charCumulant; simp only [hμ, ↓reduceDIte]

theorem charCumulant_of_not_isInfinitelyDivisible {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : ¬ IsInfinitelyDivisible μ) (k : ℕ) : charCumulant μ k = 0 := by
  unfold charCumulant; simp only [hμ, ↓reduceDIte]

@[simp] theorem charCumulant_zero (μ : Measure (EuclideanSpace ℝ (Fin 1))) :
    charCumulant μ 0 = 0 := by
  by_cases hμ : IsInfinitelyDivisible μ
  · simp [charCumulant_of_isInfinitelyDivisible hμ]
  · exact charCumulant_of_not_isInfinitelyDivisible hμ 0

private lemma logCharFun_conv {d : ℕ} {μ₁ μ₂ : Measure (Euc d)} (h₁ : IsInfinitelyDivisible μ₁)
    (h₂ : IsInfinitelyDivisible μ₂) : (h₁.conv h₂).logCharFun = h₁.logCharFun + h₂.logCharFun := by
  have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
  exact ((h₁.conv h₂).logCharFun_eq (h₁.continuous_logCharFun.add h₂.continuous_logCharFun)
    (by simp) fun u ↦ by
      rw [charFun_conv, ← h₁.exp_logCharFun, ← h₂.exp_logCharFun, ← Complex.exp_add]; rfl).symm

/-- Additivity of `charCumulant` under convolution when both log-characteristic functions are
$C^k$ at $0$. -/
theorem charCumulant_conv {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 1))}
    (h₁ : IsInfinitelyDivisible μ₁) (h₂ : IsInfinitelyDivisible μ₂) {k : ℕ}
    (hf₁ : ContDiffAt ℝ k (fun u : ℝ ↦ h₁.logCharFun (EuclideanSpace.single 0 u)) 0)
    (hf₂ : ContDiffAt ℝ k (fun u : ℝ ↦ h₂.logCharFun (EuclideanSpace.single 0 u)) 0) :
    charCumulant (μ₁ ∗ μ₂) k = charCumulant μ₁ k + charCumulant μ₂ k := by
  rw [charCumulant_of_isInfinitelyDivisible (h₁.conv h₂), charCumulant_of_isInfinitelyDivisible h₁,
    charCumulant_of_isInfinitelyDivisible h₂]
  have hsum : (fun u : ℝ ↦ (h₁.conv h₂).logCharFun (EuclideanSpace.single 0 u)) =
      (fun u : ℝ ↦ h₁.logCharFun (EuclideanSpace.single 0 u)) +
        fun u : ℝ ↦ h₂.logCharFun (EuclideanSpace.single 0 u) :=
    funext fun u ↦ by simp [logCharFun_conv h₁ h₂]
  rw [hsum, iteratedDeriv_add hf₁ hf₂, mul_add, Complex.add_re]

/-- Homogeneity of `charCumulant` under scalar multiplication $x \mapsto a \cdot x$. -/
theorem charCumulant_map_smul {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsInfinitelyDivisible μ) (a : ℝ) (k : ℕ) :
    charCumulant (μ.map (fun x ↦ a • x)) k = a ^ k * charCumulant μ k := by
  have := hμ.isProbabilityMeasure; let L : Euc 1 →ₗ[ℝ] Euc 1 := a • LinearMap.id
  have hmap : IsInfinitelyDivisible (μ.map (fun x ↦ a • x)) := hμ.map_linearMap L
  have hlog : hmap.logCharFun = fun z ↦ hμ.logCharFun (a • z) :=
    (hmap.logCharFun_eq (hμ.continuous_logCharFun.comp (continuous_const_smul a)) (by simp)
      fun z ↦ by rw [charFun_map_smul, ← hμ.exp_logCharFun]; rfl).symm
  rw [charCumulant_of_isInfinitelyDivisible hmap, charCumulant_of_isInfinitelyDivisible hμ]
  set g : ℝ → ℂ := fun u ↦ hμ.logCharFun (EuclideanSpace.single 0 u)
  have hfun : (fun u : ℝ ↦ hmap.logCharFun (EuclideanSpace.single 0 u)) = fun u ↦ g (a * u) := by
    ext u; rw [hlog]; dsimp only [g]; congr 1; ext i; fin_cases i; simp [EuclideanSpace.single]
  rw [hfun, TauCeti.iteratedDeriv_comp_mul_left]; dsimp only
  rw [mul_zero, Complex.real_smul, Complex.ofReal_pow,
    show (-Complex.I) ^ k * ((a : ℂ) ^ k * iteratedDeriv k g 0) =
      ((a ^ k : ℝ) : ℂ) * ((-Complex.I) ^ k * iteratedDeriv k g 0) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Shift semi-invariance of `charCumulant` under $x \mapsto y + x$. -/
theorem charCumulant_map_add_left {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsInfinitelyDivisible μ) (y : EuclideanSpace ℝ (Fin 1)) {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffAt ℝ k (fun u : ℝ ↦ hμ.logCharFun (EuclideanSpace.single 0 u)) 0) :
    charCumulant (μ.map (fun x ↦ y + x)) k = (if k = 1 then y 0 else 0) + charCumulant μ k := by
  have := hμ.isProbabilityMeasure
  have hconv_eq : μ.map (fun x ↦ y + x) = tsMeasure 0 1 0 y ∗ μ := Measure.ext_of_charFun <|
    funext fun z ↦ by
      rw [charFun_map_const_add, tsMeasure_zero_measure, charFun_conv, charFun_dirac, mul_comm]
  have hdir := isInfinitelyDivisible_tsMeasure 0 1 0 y
  have hdir_log : hdir.logCharFun = fun z ↦ (⟪y, z⟫_ℝ : ℂ) * Complex.I := by
    rw [logCharFun_tsMeasure zero_lt_two zero_lt_one (isRosinskiMeasure_zero_measure 0)]
    ext z; simp [tsCharExp_apply]
  have hlin : (fun u : ℝ ↦ hdir.logCharFun (EuclideanSpace.single 0 u)) =
      fun u : ℝ ↦ ((y 0 : ℂ) * Complex.I) * (u : ℂ) := by
    ext u; rw [hdir_log]; dsimp only; rw [EuclideanSpace.inner_single_right]; simp; ring
  have hcd : ContDiffAt ℝ k (fun u : ℝ ↦ hdir.logCharFun (EuclideanSpace.single 0 u)) 0 :=
    hlin ▸ (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt
  rw [hconv_eq, charCumulant_conv hdir hμ hcd hf]; congr 1
  rw [charCumulant_of_isInfinitelyDivisible hdir, hlin]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simp only [↓reduceIte, pow_one, iteratedDeriv_one]
    have hd : HasDerivAt (fun u : ℝ ↦ ((y 0 : ℂ) * Complex.I) * (u : ℂ))
        ((y 0 : ℂ) * Complex.I) 0 := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul _
    rw [hd.deriv, show -Complex.I * ((y 0 : ℂ) * Complex.I) = (y 0 : ℂ) by
      linear_combination -(y 0 : ℂ) * Complex.I_sq, Complex.ofReal_re]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [ite_eq_right_iff.mpr (by omega), iteratedDeriv_succ',
      show (deriv fun u : ℝ ↦ ((y 0 : ℂ) * Complex.I) * (u : ℂ)) = fun _ ↦ (y 0 : ℂ) * Complex.I
        from funext fun x ↦ by
          simpa [mul_one] using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul _).deriv,
      iteratedDeriv_succ', deriv_const']; simp

private lemma iteratedDeriv_comp_ofReal_mul {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (c : ℂ) : ∀ (m : ℕ) {t : ℝ}, (t : ℂ) * c ∈ U →
      iteratedDeriv m (fun s : ℝ ↦ F ((s : ℂ) * c)) t = c ^ m * iteratedDeriv m F ((t : ℂ) * c)
  | 0, _, _ => by simp
  | m + 1, t, ht => by
    have hev : iteratedDeriv m (fun s : ℝ ↦ F ((s : ℂ) * c)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ c ^ m * iteratedDeriv m F ((s : ℂ) * c) := by
      filter_upwards [(Complex.continuous_ofReal.mul continuous_const).continuousAt.eventually
        (hU.mem_nhds ht)] with s hs using iteratedDeriv_comp_ofReal_mul hU hF c m hs
    have hFdiff : DifferentiableAt ℂ (iteratedDeriv m F) ((t : ℂ) * c) := by
      rw [iteratedDeriv_eq_iterate]; exact (hF.iterated_deriv m _ ht).differentiableAt
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * c) c t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
    have hcomp : HasDerivAt (fun s : ℝ ↦ c ^ m * iteratedDeriv m F ((s : ℂ) * c))
        (c ^ m * (c * deriv (iteratedDeriv m F) ((t : ℂ) * c))) t := by
      simpa [smul_eq_mul] using (hFdiff.hasDerivAt.scomp t h1).const_mul (c ^ m)
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, ← iteratedDeriv_succ]; ring

/-- Equivalence between `charCumulant` and `ProbabilityTheory.cumulant` when $0$ lies in the
interior of `integrableExpSet X P`. -/
theorem charCumulant_eq_cumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : IsInfinitelyDivisible μ) {X : Ω → ℝ} (hX : HasLaw X (μ.map fun x ↦ x 0) P)
    (hint : 0 ∈ interior (integrableExpSet X P)) (k : ℕ) :
    charCumulant μ k = cumulant X k P := by
  have := hμ.isProbabilityMeasure; set F : ℂ → ℂ := fun z ↦ Complex.log (complexMGF X P z)
  have hF0 : AnalyticAt ℂ F 0 := (analyticAt_complexMGF (by simpa using hint)).clog
    (by rw [← Complex.ofReal_zero, complexMGF_ofReal, mgf_zero, Complex.ofReal_one]
        exact Complex.one_mem_slitPlane)
  set U : Set ℂ := {z | AnalyticAt ℂ F z}; have hU_open : IsOpen U := isOpen_analyticAt ℂ F
  have h0U : (0 : ℂ) ∈ U := hF0; have hF_nhd : AnalyticOnNhd ℂ F U := fun _ hz ↦ hz
  have hreal_ev : (fun t : ℝ ↦ F (t : ℂ)) =ᶠ[𝓝 0] fun t : ℝ ↦ (cgf X P t : ℂ) := by
    filter_upwards [(contDiffAt_mgf_of_mem_interior (k := 0) hint).continuousAt.eventually
      (Ioi_mem_nhds (by rw [mgf_zero]; exact zero_lt_one))] with t ht
    simp [F, complexMGF_ofReal, Complex.ofReal_log ht.le, cgf]
  have hreal_deriv : iteratedDeriv k F 0 = (cumulant X k P : ℂ) := by
    have h1 := iteratedDeriv_comp_ofReal_mul hU_open hF_nhd 1 k (t := 0) (by simpa using h0U)
    simp only [mul_one, one_pow, one_mul, Complex.ofReal_zero] at h1
    rw [← h1, hreal_ev.iteratedDeriv_eq]
    simpa [Function.comp_def, cumulant_def] using Complex.ofRealCLM.iteratedDeriv_comp_left
      (contDiffAt_cgf_of_mem_interior (k := k) hint) le_rfl
  have himag_ev : (fun u : ℝ ↦ hμ.logCharFun (EuclideanSpace.single 0 u)) =ᶠ[𝓝 0]
      fun u : ℝ ↦ F ((u : ℂ) * Complex.I) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ (hμ.logCharFun (EuclideanSpace.single 0 u)).im) 0 :=
      (Complex.continuous_im.comp
        (hμ.continuous_logCharFun.comp continuous_single_zero)).continuousAt
    have hnhds : Ioo (-Real.pi) Real.pi ∈
        𝓝 ((hμ.logCharFun (EuclideanSpace.single 0 (0 : ℝ))).im) := by
      simp only [single_zero_zero, IsInfinitelyDivisible.logCharFun_zero, Complex.zero_im]
      exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
    filter_upwards [hcont.eventually hnhds] with u hu
    have hcf : complexMGF X P ((u : ℂ) * Complex.I) =
        Complex.exp (hμ.logCharFun (EuclideanSpace.single 0 u)) := by
      have hproj : Measurable fun x : Euc 1 ↦ x 0 := (PiLp.continuous_apply 2 _ 0).measurable
      rw [complexMGF_mul_I hX.aemeasurable, hX.map_eq, hμ.exp_logCharFun, charFun_apply,
        charFun_apply, integral_map hproj.aemeasurable (by fun_prop)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [EuclideanSpace.inner_single_right, mul_comm])
    simp only [F, hcf]; exact (Complex.log_exp hu.1 hu.2.le).symm
  rw [charCumulant_of_isInfinitelyDivisible hμ, himag_ev.iteratedDeriv_eq,
    iteratedDeriv_comp_ofReal_mul hU_open hF_nhd Complex.I k (t := 0) (by simpa using h0U),
    Complex.ofReal_zero, zero_mul, hreal_deriv, ← mul_assoc, ← mul_pow,
    show -Complex.I * Complex.I = 1 by linear_combination -Complex.I_sq, one_pow, one_mul,
    Complex.ofReal_re]

private lemma norm_fin_one_eq_abs (y : Euc 1) : ‖y‖ = |y 0| := by
  have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg y, abs_nonneg (y 0)]
private lemma integrable_pow_of_tail {R : Measure (Euc 1)} [IsFiniteMeasure R] {k : ℕ}
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) {j : ℕ} (hj : j ≤ k) :
    Integrable (fun x : Euc 1 ↦ ‖x‖ ^ j) R := by
  set S : Set (Euc 1) := {x | 1 < ‖x‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integrableOn_univ, ← compl_union_self S, integrableOn_union]
  refine ⟨IntegrableOn.of_bound (measure_lt_top R _) (continuous_norm.pow j).aestronglyMeasurable 1
    (by filter_upwards [ae_restrict_mem hS.compl] with x hx
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) j)]
        exact pow_le_one₀ (norm_nonneg x) (not_lt.mp hx)),
    (continuous_norm.pow j).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (setLIntegral_mono' hS fun x hx ↦ ENNReal.ofReal_le_ofReal ?_) htail
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) j)]; exact pow_le_pow_right₀ hx.le hj
private lemma integrable_pow_tsLevyMeasure {α p : ℝ} {R : Measure (Euc 1)} (hp : 0 < p)
    (hR : IsRosinskiMeasure α R) {k j : ℕ}
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) (hj : j ≤ k)
    (hjα : 0 < (j : ℝ) - α) : Integrable (fun y : Euc 1 ↦ ‖y‖ ^ j) (tsLevyMeasure α p R) := by
  have := hR.isFiniteMeasure; have hRj := integrable_pow_of_tail htail hj
  refine ⟨(continuous_norm.pow j).aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_norm]
  have hn : (fun y : Euc 1 ↦ ENNReal.ofReal ‖‖y‖ ^ j‖) = fun y ↦ ENNReal.ofReal (‖y‖ ^ j) :=
    funext fun y ↦ by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) j)]
  rw [hn, lintegral_tsLevyMeasure α p R (by fun_prop)]
  have hinner : ∀ x : Euc 1, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖t • x‖ ^ j) *
      ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p)))) =
      ENNReal.ofReal (p⁻¹ * Real.Gamma (((j : ℝ) - α) / p)) * ENNReal.ofReal (‖x‖ ^ j) := fun x ↦ by
    rw [← lintegral_rpow_sub_one_mul_exp_neg_rpow hp hjα,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_lt_top.ne]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_; change 0 < t at ht
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ht.le j) (pow_nonneg (norm_nonneg x) j)),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))]; congr 1
    have hpow : t ^ j * t ^ (-1 - α) = t ^ (((j : ℝ) - α) - 1) := by
      rw [← Real.rpow_natCast t j, ← Real.rpow_add ht]; ring_nf
    calc (t ^ j * ‖x‖ ^ j) * (t ^ (-1 - α) * Real.exp (-(t ^ p)))
        = ((t ^ j * t ^ (-1 - α)) * Real.exp (-(t ^ p))) * ‖x‖ ^ j := by ring
      _ = (t ^ (((j : ℝ) - α) - 1) * Real.exp (-(t ^ p))) * ‖x‖ ^ j := by rw [hpow]
  simp_rw [hinner]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  have hRfin := hRj.2; rw [hasFiniteIntegral_iff_norm] at hRfin
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)) hRfin)
private lemma integral_coord_pow_tsLevyMeasure {α p : ℝ} {R : Measure (Euc 1)} (hp : 0 < p)
    (hR : IsRosinskiMeasure α R) {k : ℕ}
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) (hkα : 0 < (k : ℝ) - α) :
    ∫ y, (y 0) ^ k ∂tsLevyMeasure α p R =
      p⁻¹ * Real.Gamma (((k : ℝ) - α) / p) * ∫ x, (x 0) ^ k ∂R := by
  have := hR.isFiniteMeasure
  have hint : Integrable (fun y : Euc 1 ↦ (y 0) ^ k) (tsLevyMeasure α p R) :=
    (integrable_pow_tsLevyMeasure hp hR htail le_rfl hkα).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_pow, norm_fin_one_eq_abs])
  rw [integral_tsLevyMeasure α p R hint]
  have hinner : ∀ x : Euc 1, (∫ t in Ioi (0 : ℝ),
      (t ^ (-1 - α) * Real.exp (-(t ^ p))) • ((t • x) 0) ^ k) =
        (p⁻¹ * Real.Gamma (((k : ℝ) - α) / p)) * (x 0) ^ k := fun x ↦ by
    have heq : EqOn (fun t : ℝ ↦ (t ^ (-1 - α) * Real.exp (-(t ^ p))) • ((t • x) 0) ^ k)
        (fun t : ℝ ↦ (t ^ (((k : ℝ) - α) - 1) * Real.exp (-(t ^ p))) * (x 0) ^ k) (Ioi 0) := by
      intro t ht; change 0 < t at ht
      change (t ^ (-1 - α) * Real.exp (-(t ^ p))) * (t * x 0) ^ k = _; rw [mul_pow]
      have hpow : t ^ (-1 - α) * t ^ k = t ^ (((k : ℝ) - α) - 1) := by
        rw [← Real.rpow_natCast t k, ← Real.rpow_add ht]; ring_nf
      calc (t ^ (-1 - α) * Real.exp (-(t ^ p))) * (t ^ k * (x 0) ^ k)
          = ((t ^ (-1 - α) * t ^ k) * Real.exp (-(t ^ p))) * (x 0) ^ k := by ring
        _ = (t ^ (((k : ℝ) - α) - 1) * Real.exp (-(t ^ p))) * (x 0) ^ k := by rw [hpow]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_mul_const,
      integral_rpow_sub_one_mul_exp_neg_rpow hp hkα]
  simp_rw [hinner, integral_const_mul]
private def tsMomDeriv (M : Measure (Euc 1)) (j : ℕ) (u : ℝ) : ℂ :=
  ∫ y, ((y 0 : ℂ) * Complex.I) ^ j * Complex.exp (((y 0 * u : ℝ) : ℂ) * Complex.I) ∂M
private lemma hasDerivAt_cexp_coord (a u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (((a * s : ℝ) : ℂ) * Complex.I))
      (((a : ℂ) * Complex.I) * Complex.exp (((a * u : ℝ) : ℂ) * Complex.I)) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((a * s : ℝ) : ℂ) * Complex.I) ((a : ℂ) * Complex.I) u :=
    ((((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (a : ℂ)).mul_const
      Complex.I).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)).congr_deriv (by simp)
  exact ((Complex.hasDerivAt_exp _).scomp u h1).congr_deriv (by simp [mul_comm])
private lemma norm_tsMomDeriv_integrand (y : Euc 1) (j : ℕ) (u : ℝ) :
    ‖((y 0 : ℂ) * Complex.I) ^ j * Complex.exp (((y 0 * u : ℝ) : ℂ) * Complex.I)‖ = ‖y‖ ^ j := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, norm_fin_one_eq_abs]
private lemma integrable_tsMomDeriv_integrand {M : Measure (Euc 1)} {j : ℕ}
    (hj : Integrable (fun y ↦ ‖y‖ ^ j) M) (u : ℝ) : Integrable (fun y : Euc 1 ↦
      ((y 0 : ℂ) * Complex.I) ^ j * Complex.exp (((y 0 * u : ℝ) : ℂ) * Complex.I)) M :=
  hj.mono' (by fun_prop) (Eventually.of_forall fun y ↦ (norm_tsMomDeriv_integrand y j u).le)
private lemma hasDerivAt_tsMomDeriv {M : Measure (Euc 1)} {j : ℕ}
    (hj : Integrable (fun y ↦ ‖y‖ ^ j) M) (hj1 : Integrable (fun y ↦ ‖y‖ ^ (j + 1)) M) (u₀ : ℝ) :
    HasDerivAt (tsMomDeriv M j) (tsMomDeriv M (j + 1) u₀) u₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall fun u ↦ (integrable_tsMomDeriv_integrand hj u).aestronglyMeasurable)
    (integrable_tsMomDeriv_integrand hj u₀)
    (integrable_tsMomDeriv_integrand hj1 u₀).aestronglyMeasurable
    (Eventually.of_forall fun y u _ ↦ (norm_tsMomDeriv_integrand y (j + 1) u).le) hj1
    (Eventually.of_forall fun y u _ ↦
      ((hasDerivAt_cexp_coord (y 0) u).const_mul (((y 0 : ℂ) * Complex.I) ^ j)).congr_deriv
        (by rw [pow_succ]; ring))).2
private lemma contDiff_and_iteratedDeriv_tsMomDeriv {M : Measure (Euc 1)} (j : ℕ) :
    ∀ (m : ℕ), (∀ i ≤ m, Integrable (fun y ↦ ‖y‖ ^ (j + i)) M) →
      ContDiff ℝ m (tsMomDeriv M j) ∧ iteratedDeriv m (tsMomDeriv M j) = tsMomDeriv M (j + m)
  | 0, hint => ⟨contDiff_zero.mpr <| continuous_of_dominated
      (fun u ↦ (integrable_tsMomDeriv_integrand (by simpa using hint 0 le_rfl)
        u).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun y ↦ (norm_tsMomDeriv_integrand y j u).le)
      (by simpa using hint 0 le_rfl) (Eventually.of_forall fun y ↦ by fun_prop), by simp⟩
  | m + 1, hint => by
    have hd := hasDerivAt_tsMomDeriv (by simpa using hint 0 (Nat.zero_le _))
      (by simpa using hint 1 (Nat.succ_le_succ (Nat.zero_le _)))
    have hder_eq : deriv (tsMomDeriv M j) = tsMomDeriv M (j + 1) := funext fun u ↦ (hd u).deriv
    obtain ⟨hcd, hit⟩ := contDiff_and_iteratedDeriv_tsMomDeriv (j + 1) m fun i hi ↦
      (show j + 1 + i = j + (i + 1) by omega) ▸ hint (i + 1) (Nat.succ_le_succ hi)
    refine ⟨by rw [Nat.cast_succ, contDiff_succ_iff_deriv]; exact ⟨fun u ↦ (hd u).differentiableAt,
      fun h ↦ by simp at h, hder_eq ▸ hcd⟩, ?_⟩
    rw [iteratedDeriv_succ', hder_eq, hit]; congr 1; omega
private lemma norm_cexp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ min (2 * |θ|) 2 := by
  refine le_min ?_
    ((norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
  by_cases hθ : |θ| ≤ 1
  · simpa [Real.norm_eq_abs] using
      Complex.norm_exp_sub_one_le (x := (θ : ℂ) * Complex.I) (by simpa [Real.norm_eq_abs] using hθ)
  · exact (norm_sub_le _ _).trans
      (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; linarith [not_le.mp hθ])
private def tsFirstDeriv (M : Measure (Euc 1)) (u : ℝ) : ℂ :=
  ∫ y, ((y 0 : ℂ) * Complex.I) * (Complex.exp (((y 0 * u : ℝ) : ℂ) * Complex.I) - 1) ∂M
private lemma tsFirstDeriv_integrand_bound (u : ℝ) (y : Euc 1) :
    ‖((y 0 : ℂ) * Complex.I) * (Complex.exp (((y 0 * u : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
      2 * (|u| + 1) * min (‖y‖ ^ 2) ‖y‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    ← norm_fin_one_eq_abs]
  have hb := norm_cexp_mul_I_sub_one_le (y 0 * u); rw [abs_mul, ← norm_fin_one_eq_abs] at hb
  by_cases hy : ‖y‖ ≤ 1
  · rw [min_eq_left (by nlinarith [norm_nonneg y])]
    nlinarith [mul_le_mul_of_nonneg_left (hb.trans (min_le_left _ _)) (norm_nonneg y),
      sq_nonneg ‖y‖, abs_nonneg u]
  · rw [min_eq_right (by nlinarith [not_le.mp hy])]
    nlinarith [hb.trans (min_le_right _ _), norm_nonneg y, abs_nonneg u]
private lemma integrable_tsFirstDeriv_integrand {α p : ℝ} {R : Measure (Euc 1)}
    (h1 : 1 ≤ α) (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (u : ℝ) :
    Integrable (fun y : Euc 1 ↦
      ((y 0 : ℂ) * Complex.I) * (Complex.exp (((y 0 * u : ℝ) : ℂ) * Complex.I) - 1))
      (tsLevyMeasure α p R) := by
  have hdom : Integrable (fun y : Euc 1 ↦ min (‖y‖ ^ 2) ‖y‖) (tsLevyMeasure α p R) := by
    simpa [tsMasterDom, not_lt.mpr h1] using integrable_tsMasterDom hα hp hR
  exact (hdom.const_mul (2 * (|u| + 1))).mono' (by fun_prop)
    (Eventually.of_forall (tsFirstDeriv_integrand_bound u))
private lemma tsFirstDeriv_properties {α p : ℝ} {R : Measure (Euc 1)}
    (h1 : 1 ≤ α) (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) :
    let M := tsLevyMeasure α p R
    (∀ u₀ : ℝ, HasDerivAt (fun u : ℝ ↦ ∫ y, tsPsi α (EuclideanSpace.single 0 u) y ∂M)
      (tsFirstDeriv M u₀) u₀) ∧ Continuous (tsFirstDeriv M) ∧ tsFirstDeriv M 0 = 0 := by
  set M := tsLevyMeasure α p R
  have hdom : Integrable (fun y : Euc 1 ↦ min (‖y‖ ^ 2) ‖y‖) M := by
    simpa [tsMasterDom, not_lt.mpr h1] using integrable_tsMasterDom hα hp hR
  have hball : ∀ u₀ u : ℝ, u ∈ Metric.ball u₀ 1 → ∀ y : Euc 1,
      ‖((y 0 : ℂ) * Complex.I) * (Complex.exp (((y 0 * u : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
        2 * (|u₀| + 2) * min (‖y‖ ^ 2) ‖y‖ := fun u₀ u hu y ↦ by
    have hd : |u - u₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    exact (tsFirstDeriv_integrand_bound u y).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_sub_abs_le_abs_sub u u₀]) (le_min (sq_nonneg _) (norm_nonneg _)))
  refine ⟨fun u₀ ↦ ?_, continuous_iff_continuousAt.mpr fun u₀ ↦ ?_, by simp [tsFirstDeriv]⟩
  · refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u₀ zero_lt_one)
      (Eventually.of_forall fun u ↦ (integrable_tsPsi_tsLevyMeasure hα hp hR
        (EuclideanSpace.single 0 u)).aestronglyMeasurable)
      (integrable_tsPsi_tsLevyMeasure hα hp hR (EuclideanSpace.single 0 u₀))
      (integrable_tsFirstDeriv_integrand h1 hα hp hR u₀).aestronglyMeasurable
      (Eventually.of_forall fun y u hu ↦ hball u₀ u hu y) (hdom.const_mul (2 * (|u₀| + 2)))
      (Eventually.of_forall fun y u _ ↦ ?_)).2
    have hpsi : (fun s : ℝ ↦ tsPsi α (EuclideanSpace.single 0 s) y) =
        ((fun s : ℝ ↦ Complex.exp (((y 0 * s : ℝ) : ℂ) * Complex.I) - 1) -
          fun s : ℝ ↦ ((y 0 : ℂ) * Complex.I) * (s : ℂ)) := by
      ext s; simp only [tsPsi_apply, h1, ↓reduceIte, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real, Pi.sub_apply, mul_comm s (y 0)]; push_cast; ring
    rw [hpsi]
    have hlin : HasDerivAt (fun s : ℝ ↦ ((y 0 : ℂ) * Complex.I) * (s : ℂ))
        ((y 0 : ℂ) * Complex.I) u :=
      ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul _).congr_deriv (by simp)
    exact (((hasDerivAt_cexp_coord (y 0) u).sub_const 1).sub hlin).congr_deriv (by ring)
  · exact continuousAt_of_dominated (Eventually.of_forall fun u ↦
        (integrable_tsFirstDeriv_integrand h1 hα hp hR u).aestronglyMeasurable)
      (eventually_of_mem (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
        Eventually.of_forall fun y ↦ hball u₀ u hu y) (hdom.const_mul (2 * (|u₀| + 2)))
      (Eventually.of_forall fun y ↦ Continuous.continuousAt (by fun_prop))
private lemma hasDerivAt_jump_lt_one {α p : ℝ} {R : Measure (Euc 1)}
    (hα : α < 1) (hp : 0 < p) (hR : IsRosinskiMeasure α R) {k : ℕ} (hk : 1 ≤ k)
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) (u₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ y, tsPsi α (EuclideanSpace.single 0 u) y ∂tsLevyMeasure α p R)
      (tsMomDeriv (tsLevyMeasure α p R) 1 u₀) u₀ := by
  have hm1 := integrable_pow_tsLevyMeasure hp hR htail hk (j := 1) (by push_cast; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall fun u ↦ (integrable_tsPsi_tsLevyMeasure (hα.trans one_lt_two) hp hR
      (EuclideanSpace.single 0 u)).aestronglyMeasurable)
    (integrable_tsPsi_tsLevyMeasure (hα.trans one_lt_two) hp hR (EuclideanSpace.single 0 u₀))
    (integrable_tsMomDeriv_integrand hm1 u₀).aestronglyMeasurable
    (Eventually.of_forall fun y u _ ↦ (norm_tsMomDeriv_integrand y 1 u).le) hm1
    (Eventually.of_forall fun y u _ ↦ ?_)).2
  have hpsi : (fun s : ℝ ↦ tsPsi α (EuclideanSpace.single 0 s) y) =
      fun s : ℝ ↦ Complex.exp (((y 0 * s : ℝ) : ℂ) * Complex.I) - 1 := by
    ext s; simp [tsPsi_apply, not_le.mpr hα, EuclideanSpace.inner_single_left, mul_comm]
  rw [hpsi]; exact ((hasDerivAt_cexp_coord (y 0) u).sub_const 1).congr_deriv (by rw [pow_one])
private lemma hasDerivAt_tsFirstDeriv {α p : ℝ} {R : Measure (Euc 1)}
    (h1 : 1 ≤ α) (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) {k : ℕ} (hk : 2 ≤ k)
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) (u₀ : ℝ) :
    HasDerivAt (tsFirstDeriv (tsLevyMeasure α p R))
      (tsMomDeriv (tsLevyMeasure α p R) 2 u₀) u₀ := by
  have hm2 := integrable_pow_tsLevyMeasure hp hR htail hk (j := 2) (by push_cast; linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall fun u ↦
      (integrable_tsFirstDeriv_integrand h1 hα hp hR u).aestronglyMeasurable)
    (integrable_tsFirstDeriv_integrand h1 hα hp hR u₀)
    (integrable_tsMomDeriv_integrand hm2 u₀).aestronglyMeasurable
    (Eventually.of_forall fun y u _ ↦ (norm_tsMomDeriv_integrand y 2 u).le) hm2
    (Eventually.of_forall fun y u _ ↦
      (((hasDerivAt_cexp_coord (y 0) u).sub_const 1).const_mul
        ((y 0 : ℂ) * Complex.I)).congr_deriv (by rw [sq]; ring))).2
private lemma jump_contDiff_and_deriv {α p : ℝ} {R : Measure (Euc 1)}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) {k : ℕ} (hk : 1 ≤ k)
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    ContDiff ℝ k (fun u : ℝ ↦ ∫ y, tsPsi α (EuclideanSpace.single 0 u) y ∂tsLevyMeasure α p R) ∧
      iteratedDeriv k
          (fun u : ℝ ↦ ∫ y, tsPsi α (EuclideanSpace.single 0 u) y ∂tsLevyMeasure α p R) 0 =
        if k = 1 ∧ 1 ≤ α then 0 else Complex.I ^ k *
          ((p⁻¹ * Real.Gamma (((k : ℝ) - α) / p) * ∫ x, (x 0) ^ k ∂R : ℝ) : ℂ) := by
  set M := tsLevyMeasure α p R
  have hmom_val : ∀ (hkα : 0 < (k : ℝ) - α), tsMomDeriv M k 0 =
      Complex.I ^ k * ((p⁻¹ * Real.Gamma (((k : ℝ) - α) / p) * ∫ x, (x 0) ^ k ∂R : ℝ) : ℂ) := by
    intro hkα; simp only [tsMomDeriv, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, mul_pow]
    have heq : (fun y : Euc 1 ↦ (y 0 : ℂ) ^ k * Complex.I ^ k) =
        fun y ↦ Complex.I ^ k * (((y 0) ^ k : ℝ) : ℂ) := funext fun _ ↦ by push_cast; ring
    rw [heq, integral_const_mul, integral_complex_ofReal,
      integral_coord_pow_tsLevyMeasure hp hR htail hkα]
  by_cases h1 : 1 ≤ α
  · obtain ⟨hd0, hcont1, hz1⟩ := tsFirstDeriv_properties h1 hα hp hR
    have hder0 : deriv (fun u : ℝ ↦ ∫ y, tsPsi α (EuclideanSpace.single 0 u) y ∂M) =
        tsFirstDeriv M := funext fun u ↦ (hd0 u).deriv
    rcases eq_or_lt_of_le hk with rfl | hgt1
    · refine ⟨?_, by rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, h1⟩).elim,
        iteratedDeriv_one, hder0, hz1]⟩
      rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
      exact ⟨fun u ↦ (hd0 u).differentiableAt, fun h ↦ by simp at h,
        hder0 ▸ contDiff_zero.mpr hcont1⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hd1 := hasDerivAt_tsFirstDeriv h1 hα hp hR (by omega) htail
      have hder1 : deriv (tsFirstDeriv M) = tsMomDeriv M 2 := funext fun u ↦ (hd1 u).deriv
      obtain ⟨hcd2, hit2⟩ := contDiff_and_iteratedDeriv_tsMomDeriv (M := M) 2 m fun i hi ↦
        integrable_pow_tsLevyMeasure hp hR htail (by omega) (by push_cast; linarith)
      have hcd1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (tsFirstDeriv M) := by
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        exact ⟨fun u ↦ (hd1 u).differentiableAt, fun h ↦ by simp at h, hder1 ▸ hcd2⟩
      refine ⟨by rw [show m + 2 = (m + 1) + 1 by omega, Nat.cast_succ, contDiff_succ_iff_deriv]
                 exact ⟨fun u ↦ (hd0 u).differentiableAt, fun h ↦ by simp at h, hder0 ▸ hcd1⟩, ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, iteratedDeriv_succ', hder0, iteratedDeriv_succ',
        hder1, congrFun hit2 0, show 2 + m = m + 2 by omega, hmom_val (by push_cast; linarith)]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hd0 := hasDerivAt_jump_lt_one (not_le.mp h1) hp hR (by omega) htail
    have hder0 : deriv (fun u : ℝ ↦ ∫ y, tsPsi α (EuclideanSpace.single 0 u) y ∂M) =
        tsMomDeriv M 1 := funext fun u ↦ (hd0 u).deriv
    obtain ⟨hcd1, hit1⟩ := contDiff_and_iteratedDeriv_tsMomDeriv (M := M) 1 m fun i hi ↦
      integrable_pow_tsLevyMeasure hp hR htail (by omega) (by push_cast; linarith)
    refine ⟨by rw [Nat.cast_succ, contDiff_succ_iff_deriv]
               exact ⟨fun u ↦ (hd0 u).differentiableAt, fun h ↦ by simp at h, hder0 ▸ hcd1⟩, ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (h1 h.2).elim, iteratedDeriv_succ', hder0, congrFun hit1 0,
      show 1 + m = m + 1 by omega, hmom_val (by push_cast; linarith)]

/-- $C^k$ smoothness of `u ↦ tsCharExp α p R b (single 0 u)` under finite $k$-th tail moment. -/
theorem contDiff_tsCharExp_single {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {k : ℕ} (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    ContDiff ℝ k (fun u : ℝ ↦ tsCharExp α p R b (EuclideanSpace.single 0 u)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact contDiff_zero.mpr ((continuous_tsCharExp hα hp hR b).comp continuous_single_zero)
  have hf_eq : (fun u : ℝ ↦ tsCharExp α p R b (EuclideanSpace.single 0 u)) =
      (fun u : ℝ ↦ ((b 0 : ℂ) * Complex.I) * (u : ℂ)) +
        fun u : ℝ ↦ ∫ y, tsPsi α (EuclideanSpace.single 0 u) y ∂tsLevyMeasure α p R := by
    ext u; rw [tsCharExp_eq_integral_tsLevyMeasure hα hp hR, Pi.add_apply,
      EuclideanSpace.inner_single_right]; simp; ring
  exact hf_eq ▸ (contDiff_const.mul Complex.ofRealCLM.contDiff).add
    (jump_contDiff_and_deriv hα hp hR hk htail).1

/-- Smoothness at $0$ of `logCharFun` of univariate `tsMeasure α p R b`. -/
theorem contDiffAt_logCharFun_tsMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {k : ℕ} (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    ContDiffAt ℝ k (fun u : ℝ ↦
      (isInfinitelyDivisible_tsMeasure α p R b).logCharFun (EuclideanSpace.single 0 u)) 0 := by
  rw [logCharFun_tsMeasure hα hp hR b]
  exact (contDiff_tsCharExp_single hα hp hR b htail).contDiffAt

/-- Closed-form $k$-th cumulant of univariate $\mathrm{TS}^p_\alpha(R, b)$ for all $\alpha < 2$. -/
theorem charCumulant_tsMeasure {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {k : ℕ} (hk : 1 ≤ k) (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    charCumulant (tsMeasure α p R b) k =
      (if k = 1 ∧ 1 ≤ α then 0 else p⁻¹ * Real.Gamma (((k : ℝ) - α) / p) * ∫ x, (x 0) ^ k ∂R) +
        if k = 1 then b 0 else 0 := by
  have hb0 : tsMeasure α p R b = (tsMeasure α p R 0).map (fun x ↦ b + x) :=
    Measure.ext_of_charFun <| funext fun z ↦ by
      rw [charFun_map_const_add, charFun_tsMeasure hα hp hR, charFun_tsMeasure hα hp hR,
        ← Complex.exp_add]; congr 1; simp [tsCharExp_apply, add_comm]
  rw [hb0, charCumulant_map_add_left (isInfinitelyDivisible_tsMeasure α p R 0) b hk
    (contDiffAt_logCharFun_tsMeasure hα hp hR 0 htail), add_comm]; congr 1
  rw [charCumulant_of_isInfinitelyDivisible (isInfinitelyDivisible_tsMeasure α p R 0),
    logCharFun_tsMeasure hα hp hR 0]
  have hf0 : (fun u : ℝ ↦ tsCharExp α p R 0 (EuclideanSpace.single 0 u)) =
      fun u : ℝ ↦ ∫ y, tsPsi α (EuclideanSpace.single 0 u) y ∂tsLevyMeasure α p R :=
    funext fun u ↦ by rw [tsCharExp_eq_integral_tsLevyMeasure hα hp hR]; simp
  rw [hf0, (jump_contDiff_and_deriv hα hp hR hk htail).2]; split_ifs
  · simp
  · rw [← mul_assoc, ← mul_pow, show -Complex.I * Complex.I = 1 by linear_combination -Complex.I_sq,
      one_pow, one_mul, Complex.ofReal_re]

/-- Cumulant formula for univariate $\mathrm{TS}^p_\alpha(R, b)$ when $\alpha < 1$. -/
theorem charCumulant_tsMeasure_of_lt_one {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hα : α < 1) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {k : ℕ} (hk : 1 ≤ k) (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    charCumulant (tsMeasure α p R b) k =
      p⁻¹ * Real.Gamma (((k : ℝ) - α) / p) * (∫ x, (x 0) ^ k ∂R) + if k = 1 then b 0 else 0 := by
  rw [charCumulant_tsMeasure (hα.trans one_lt_two) hp hR b hk htail,
    ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hα) h.2).elim]

/-- First cumulant $c_1 = b_0$ of univariate $\mathrm{TS}^p_\alpha(R, b)$ for $1 \le \alpha < 2$. -/
theorem charCumulant_tsMeasure_one_of_one_le {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (h1 : 1 ≤ α) (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R)
    (b : EuclideanSpace ℝ (Fin 1)) : charCumulant (tsMeasure α p R b) 1 = b 0 := by
  have hnorm := (hR.integrable_norm h1).2; rw [hasFiniteIntegral_iff_norm] at hnorm
  have htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ 1) ∂R < ⊤ :=
    (setLIntegral_le_lintegral _ _).trans_lt (lt_of_le_of_lt (lintegral_mono fun x ↦
      ENNReal.ofReal_le_ofReal (by rw [pow_one, Real.norm_of_nonneg (norm_nonneg x)])) hnorm)
  simpa [h1] using charCumulant_tsMeasure hα hp hR b le_rfl htail
/-- Cumulant formula for univariate $\mathrm{TS}^p_\alpha(R, b)$ when $1 \le \alpha < 2$. -/
theorem charCumulant_tsMeasure_of_one_le {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (h1 : 1 ≤ α) (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R)
    (b : EuclideanSpace ℝ (Fin 1)) {k : ℕ} (hk : 1 ≤ k)
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    charCumulant (tsMeasure α p R b) k =
      if k = 1 then b 0 else p⁻¹ * Real.Gamma (((k : ℝ) - α) / p) * ∫ x, (x 0) ^ k ∂R := by
  rw [charCumulant_tsMeasure hα hp hR b hk htail]; by_cases hk1 : k = 1 <;> simp [hk1, h1]
/-- Higher cumulants ($k \ge 2$) of univariate $\mathrm{TS}^p_\alpha(R, b)$ for any $\alpha < 2$. -/
theorem charCumulant_tsMeasure_of_two_le {α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hα : α < 2) (hp : 0 < p) (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {k : ℕ} (hk : 2 ≤ k) (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    charCumulant (tsMeasure α p R b) k =
      p⁻¹ * Real.Gamma (((k : ℝ) - α) / p) * ∫ x, (x 0) ^ k ∂R := by
  rw [charCumulant_tsMeasure hα hp hR b (by omega) htail,
    ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr (by omega), add_zero]

/-! ### Univariate $p$-RDTS, bilateral RDTS, and classical tempered stable ($p = 1$) laws -/

/-- Univariate $p$-RDTS Rosiński measure $R(dx) = c \beta^\alpha \delta_{1/\beta}(dx)$. -/
def rdtsRosinskiMeasure (α c β : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (c * β ^ α) • Measure.dirac (EuclideanSpace.single 0 (1 / β))

theorem rdtsRosinskiMeasure_def (α c β : ℝ) : rdtsRosinskiMeasure α c β =
    ENNReal.ofReal (c * β ^ α) • Measure.dirac (EuclideanSpace.single 0 (1 / β)) := by rfl

private lemma isRosinskiMeasure_dirac_ne_zero {d : ℕ} (α : ℝ) {x₀ : Euc d} (hx₀ : x₀ ≠ 0) :
    IsRosinskiMeasure α (Measure.dirac x₀) :=
  isRosinskiMeasure_iff.mpr ⟨inferInstance, by simp [hx₀],
    lt_of_le_of_lt (lintegral_mono_set (subset_univ _)) (by simp)⟩

/-- For $\beta > 0$, `rdtsRosinskiMeasure α c β` is a Rosiński measure. -/
theorem isRosinskiMeasure_rdtsRosinskiMeasure (α c : ℝ) {β : ℝ} (hβ : 0 < β) :
    IsRosinskiMeasure α (rdtsRosinskiMeasure α c β) := by
  have hx : EuclideanSpace.single (0 : Fin 1) (1 / β) ≠ 0 := fun h ↦
    (one_div_ne_zero hβ.ne') (by simpa [EuclideanSpace.single] using congrArg (fun v ↦ v 0) h)
  exact (isRosinskiMeasure_dirac_ne_zero α hx).ofReal_smul (c * β ^ α)

/-- For $c > 0$ and $\beta > 0$, `rdtsRosinskiMeasure α c β` is nonzero. -/
theorem rdtsRosinskiMeasure_ne_zero {α c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    rdtsRosinskiMeasure α c β ≠ 0 := by
  rw [← Measure.measure_univ_ne_zero, rdtsRosinskiMeasure_def]
  simp [mul_pos hc (Real.rpow_pos_of_pos hβ α)]

/-- Normalizing `rdtsRosinskiMeasure α c β` for $c, \beta > 0$ yields $\delta_{1/\beta}$. -/
theorem normalizedMeasure_rdtsRosinskiMeasure {α c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    normalizedMeasure (rdtsRosinskiMeasure α c β) =
      Measure.dirac (EuclideanSpace.single 0 (1 / β)) := by
  have hpos : 0 < c * β ^ α := mul_pos hc (Real.rpow_pos_of_pos hβ α)
  rw [normalizedMeasure_def, rdtsRosinskiMeasure_def, smul_apply, Measure.dirac_apply_of_mem
    (mem_univ _), smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_lt_top.ne, one_smul]

/-- Change-of-variables formula for `tsCharExp` of a univariate $p$-RDTS Rosiński measure. -/
theorem tsCharExp_rdtsRosinskiMeasure (α p : ℝ) {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (b₀ z : ℝ) :
    tsCharExp α p (rdtsRosinskiMeasure α c β) (EuclideanSpace.single 0 b₀)
        (EuclideanSpace.single 0 z) =
      Complex.I * b₀ * z + c * ∫ t in Ioi (0 : ℝ),
        (Complex.exp (Complex.I * t * z) - 1 - if 1 ≤ α then Complex.I * t * z else 0) *
          ((t ^ (-1 - α) * Real.exp (-((β * t) ^ p)) : ℝ) : ℂ) := by
  have hpos : 0 ≤ c * β ^ α := (mul_pos hc (Real.rpow_pos_of_pos hβ α)).le
  rw [tsCharExp_apply, rdtsRosinskiMeasure_def, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hpos, Complex.real_smul]
  have hd : (⟪EuclideanSpace.single (0 : Fin 1) b₀, EuclideanSpace.single 0 z⟫_ℝ : ℂ) * Complex.I =
      Complex.I * b₀ * z := by
    rw [EuclideanSpace.inner_single_right]; simp [EuclideanSpace.single]; ring
  rw [hd]; congr 1
  set g : ℝ → ℂ := fun s ↦ tsPsi α (EuclideanSpace.single (0 : Fin 1) z)
      (s • EuclideanSpace.single 0 (1 / β)) * ((s ^ (-1 - α) * Real.exp (-(s ^ p)) : ℝ) : ℂ)
  have hsub := integral_comp_mul_left_Ioi' g 0 hβ
  rw [mul_zero, Complex.real_smul] at hsub
  rw [← hsub, ← mul_assoc, ← Complex.ofReal_mul, mul_assoc c, ← Real.rpow_add_one hβ.ne',
    Complex.ofReal_mul, mul_assoc, ← integral_const_mul]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_; change 0 < t at ht
  have hsmul : (β * t) • EuclideanSpace.single (0 : Fin 1) (1 / β) = EuclideanSpace.single 0 t := by
    ext i; fin_cases i; simp [EuclideanSpace.single]; field_simp [hβ.ne']
  have hpsi : tsPsi α (EuclideanSpace.single (0 : Fin 1) z)
      ((β * t) • EuclideanSpace.single 0 (1 / β)) =
      Complex.exp (Complex.I * t * z) - 1 - if 1 ≤ α then Complex.I * t * z else 0 := by
    rw [hsmul, tsPsi_apply, EuclideanSpace.inner_single_right]
    simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, RCLike.conj_to_real]
    rw [show ((t * z : ℝ) : ℂ) * Complex.I = Complex.I * t * z by push_cast; ring]
  have hrad : ((β ^ (α + 1) : ℝ) : ℂ) *
      (((β * t) ^ (-1 - α) * Real.exp (-((β * t) ^ p)) : ℝ) : ℂ) =
      ((t ^ (-1 - α) * Real.exp (-((β * t) ^ p)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [Real.mul_rpow hβ.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hβ,
      show α + 1 + (-1 - α) = 0 by ring, Real.rpow_zero, one_mul]
  dsimp [g]; rw [hpsi]
  linear_combination (Complex.exp (Complex.I * t * z) - 1 -
    if 1 ≤ α then Complex.I * t * z else 0) * hrad

/-- Bilateral univariate $p$-RDTS Rosiński measure
$R(dx) = c_- \beta_-^\alpha \delta_{-1/\beta_-}(dx) + c_+ \beta_+^\alpha \delta_{1/\beta_+}(dx)$. -/
def bilateralRDTSRosinskiMeasure (α cNeg cPos βNeg βPos : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (cNeg * βNeg ^ α) • Measure.dirac (EuclideanSpace.single 0 (-(1 / βNeg))) +
    ENNReal.ofReal (cPos * βPos ^ α) • Measure.dirac (EuclideanSpace.single 0 (1 / βPos))

theorem bilateralRDTSRosinskiMeasure_def (α cNeg cPos βNeg βPos : ℝ) :
    bilateralRDTSRosinskiMeasure α cNeg cPos βNeg βPos =
      ENNReal.ofReal (cNeg * βNeg ^ α) • Measure.dirac (EuclideanSpace.single 0 (-(1 / βNeg))) +
        ENNReal.ofReal (cPos * βPos ^ α) • Measure.dirac (EuclideanSpace.single 0 (1 / βPos)) := by
  rfl

/-- For $\beta_-, \beta_+ > 0$, `bilateralRDTSRosinskiMeasure` is a Rosiński measure. -/
theorem isRosinskiMeasure_bilateralRDTSRosinskiMeasure (α cNeg cPos : ℝ) {βNeg βPos : ℝ}
    (hβNeg : 0 < βNeg) (hβPos : 0 < βPos) :
    IsRosinskiMeasure α (bilateralRDTSRosinskiMeasure α cNeg cPos βNeg βPos) := by
  have hxNeg : EuclideanSpace.single (0 : Fin 1) (-(1 / βNeg)) ≠ 0 := fun h ↦
    (neg_ne_zero.mpr (one_div_ne_zero hβNeg.ne'))
      (by simpa [EuclideanSpace.single] using congrArg (fun v ↦ v 0) h)
  exact ((isRosinskiMeasure_dirac_ne_zero α hxNeg).ofReal_smul _).add
    (isRosinskiMeasure_rdtsRosinskiMeasure α cPos hβPos)

/-- Classical tempered stable ($\mathrm{CTS}_\alpha(R, b) = \mathrm{TS}^1_\alpha(R, b)$) law. -/
def ctsMeasure {d : ℕ} (α : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) := tsMeasure α 1 R b

theorem ctsMeasure_def {d : ℕ} (α : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d)) : ctsMeasure α R b = tsMeasure α 1 R b := by rfl

/-- Characteristic function of a classical tempered stable ($p = 1$) distribution. -/
theorem charFun_ctsMeasure {d : ℕ} {α : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hα : α < 2) (hR : IsRosinskiMeasure α R) (b z : EuclideanSpace ℝ (Fin d)) :
    charFun (ctsMeasure α R b) z = Complex.exp (tsCharExp α 1 R b z) :=
  charFun_tsMeasure hα zero_lt_one hR b z

end Papers.arxiv_2203_00635
