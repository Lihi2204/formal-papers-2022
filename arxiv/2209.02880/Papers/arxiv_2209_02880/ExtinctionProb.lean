module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Sheng Chen, Zong-Ying Wu, Yen-Jia Chen,
   Jann-Long Chern, "Data Forecasts of the Epidemic COVID-19 by Deterministic and Stochastic
   Time-Dependent Models", arXiv:2209.02880 (v1), https://arxiv.org/abs/2209.02880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Large-Population Extinction Probability in the Stochastic SARV Model (`arXiv:2209.02880`)

Formalization of Section 4.3 (*Extinction Probability in a Large Population*) and the numerical
extinction-probability evaluation in Sections 5.3 and 5.5 of Bo-Sheng Chen, Zong-Ying Wu,
Yen-Jia Chen, and Jann-Long Chern, *"Data Forecasts of the Epidemic COVID-19 by Deterministic and
Stochastic Time-Dependent Models"* (`arXiv:2209.02880v1`, CC BY 4.0), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2209_02880.sarvR0` — basic reproduction number
  `R_0^{\mathrm{SARV}} = \lambda (1 - \theta) / \alpha`.
- `Papers.arxiv_2209_02880.sarvOffspringPMF` & `Papers.arxiv_2209_02880.sarvOffspringMeasure` —
  Poisson-exponential geometric offspring distribution `X` (`main.tex:501`) and its derivation
  `integral_exp_poisson_pmf_eq_sarvOffspringPMF`.
- `Papers.arxiv_2209_02880.tendsto_sarvForceOfInfection_atTop` — large-population limit
  `\lambda T (N - a)(1 - \theta) / N \to \lambda T (1 - \theta)` as `N \to \infty` (`main.tex:501`).
- `Papers.arxiv_2209_02880.sarvOffspringPGF` &
  `Papers.arxiv_2209_02880.integral_exp_offspringPGF` — offspring PGF `G(u)` and Laplace
  formula.
- `Papers.arxiv_2209_02880.sarvOffspringPGF_fixedPoint_iff` &
  `Papers.arxiv_2209_02880.isLeast_sarvOffspringPGF_fixedPoint` — characterization of the
  smallest fixed point of `G(u)` on `[0, 1]` as `\min(1, 1 / R_0^{\mathrm{SARV}})`.
- `Papers.arxiv_2209_02880.gwExtinctionProb_sarvOffspringMeasure` &
  `Papers.arxiv_2209_02880.sarvExtinctionProb_eq_gwExtinctionProb` — equivalence with
  `ProbabilityTheory.gwExtinctionProb`.
- `Papers.arxiv_2209_02880.sarvOmegaGen`, `Papers.arxiv_2209_02880.sarvOmegaInfty`,
  `Papers.arxiv_2209_02880.tendsto_sarvOmegaGen_atTop`, &
  `Papers.arxiv_2209_02880.tendsto_sarvOmegaInfty_nhdsWithin_lt` — generation-`g` PGF
  `\Omega_g(z)`, pointwise limit `\Omega_\infty(z)`, and radial limit as `z \to 1^-`.

## Source correspondence

- Section 4 (`R_0^{\mathrm{SARV}}`), Section 4.3 (*Extinction Probability in a Large Population*),
  Section 5.3 (*Distributions With Time-Independent Parameters*: USA parameter values), and
  Section 5.5 (*Results and Discussions*: `R_0^{\mathrm{SARV}}` and extinction probability `u`).
-/

public section

namespace Papers.arxiv_2209_02880

open Filter MeasureTheory Set Topology

/-- Basic reproduction number `R_0^{\mathrm{SARV}} = \lambda (1 - \theta) / \alpha` of the
stochastic SARV epidemic model. -/
noncomputable def sarvR0 (lam alpha theta : ℝ) : ℝ :=
  lam * (1 - theta) / alpha

/-- Definition unfolding lemma for `sarvR0`. -/
theorem sarvR0_def (lam alpha theta : ℝ) :
    sarvR0 lam alpha theta = lam * (1 - theta) / alpha := by
  rw [sarvR0]

/-- Probability mass function `p_k = \mathbb{P}(X = k)` of the Poisson-exponential offspring
distribution in a large population (`main.tex:501`). -/
noncomputable def sarvOffspringPMF (lam alpha theta : ℝ) (k : ℕ) : ℝ :=
  (alpha / (alpha + lam * (1 - theta))) *
    (lam * (1 - theta) / (alpha + lam * (1 - theta))) ^ k

/-- Definition unfolding lemma for `sarvOffspringPMF`. -/
theorem sarvOffspringPMF_def (lam alpha theta : ℝ) (k : ℕ) :
    sarvOffspringPMF lam alpha theta k =
      (alpha / (alpha + lam * (1 - theta))) *
        (lam * (1 - theta) / (alpha + lam * (1 - theta))) ^ k := by
  rw [sarvOffspringPMF]

/-- Offspring probability measure on `\mathbb{N}` with mass `sarvOffspringPMF lam alpha theta k`
at each `k \in \mathbb{N}` (`main.tex:501`). -/
noncomputable def sarvOffspringMeasure (lam alpha theta : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (sarvOffspringPMF lam alpha theta k) • Measure.dirac k

private lemma integral_pow_mul_exp_Ioi {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-c * t)) =
      (Nat.factorial k : ℝ) / c ^ (k + 1) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  induction k with
  | zero =>
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -c⁻¹ * Real.exp (-c * s)) (Real.exp (-c * t)) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      convert hexp.const_mul (-c⁻¹) using 1
      field_simp [hc_ne]
    have htend : Tendsto (fun s : ℝ ↦ -c⁻¹ * Real.exp (-c * s)) atTop (nhds 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ -c * s) atTop atBot := by
        rw [show (fun s : ℝ ↦ -c * s) = fun s ↦ -(c * s) by ext s; ring]
        exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-c⁻¹)
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_exp_mul_Ioi (by linarith) 0) htend
    simp only [pow_zero, one_mul, hint, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg,
      Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, inv_eq_one_div]
  | succ k ih =>
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -c⁻¹ * (s ^ (k + 1) * Real.exp (-c * s)))
          (t ^ (k + 1) * Real.exp (-c * t) -
            ((k + 1 : ℝ) / c) * (t ^ k * Real.exp (-c * t))) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      convert ((hasDerivAt_pow (k + 1) t).mul hexp).const_mul (-c⁻¹) using 1
      push_cast
      field_simp [hc_ne]
      ring
    have htend : Tendsto (fun s : ℝ ↦ -c⁻¹ * (s ^ (k + 1) * Real.exp (-c * s)))
        atTop (nhds 0) := by
      have hscaled := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
        (tendsto_id.const_mul_atTop hc)
      have hrew : (fun s : ℝ ↦ -c⁻¹ * (s ^ (k + 1) * Real.exp (-c * s))) =
          fun s : ℝ ↦ -(c ^ (k + 2))⁻¹ * ((c * s) ^ (k + 1) * Real.exp (-(c * s))) := by
        ext s; rw [mul_pow, show -(c * s) = -c * s by ring]; field_simp [hc_ne]; ring
      rw [hrew]
      simpa using hscaled.const_mul (-(c ^ (k + 2))⁻¹)
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (k + 1) * Real.exp (-c * t)) (Ioi 0) := by
      simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + 1) hc
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-c * t)) (Ioi 0) := by
      simpa [neg_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hc
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h1.sub (h2.const_mul _)) htend
    rw [MeasureTheory.integral_sub h1 (h2.const_mul _),
      MeasureTheory.integral_const_mul, ih] at hint
    simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero, zero_sub, neg_zero] at hint
    have heq : (∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-c * t)) =
        ((k + 1 : ℝ) / c) * ((Nat.factorial k : ℝ) / c ^ (k + 1)) := by linarith
    rw [heq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hc_ne]
    ring

/-- Exact Poisson-exponential mixture integral yielding the geometric offspring PMF
`sarvOffspringPMF` (`main.tex:501`). -/
theorem integral_exp_poisson_pmf_eq_sarvOffspringPMF {lam alpha theta : ℝ}
    (halpha : 0 < alpha) (hlam : 0 ≤ lam) (htheta : theta ≤ 1) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), alpha * Real.exp (-alpha * t) *
      ((lam * (1 - theta) * t) ^ k / (Nat.factorial k : ℝ)) *
      Real.exp (-(lam * (1 - theta)) * t)) =
      sarvOffspringPMF lam alpha theta k := by
  set r : ℝ := lam * (1 - theta)
  set c : ℝ := alpha + r
  have hc : 0 < c := by linarith [mul_nonneg hlam (sub_nonneg.mpr htheta)]
  have hfun : (fun t : ℝ ↦ alpha * Real.exp (-alpha * t) *
      ((r * t) ^ k / (Nat.factorial k : ℝ)) * Real.exp (-r * t)) =
      fun t : ℝ ↦ (alpha * r ^ k / (Nat.factorial k : ℝ)) * (t ^ k * Real.exp (-c * t)) := by
    ext t
    have hexp : Real.exp (-alpha * t) * Real.exp (-r * t) = Real.exp (-c * t) := by
      rw [← Real.exp_add]; congr 1; simp only [c]; ring
    rw [mul_pow, ← hexp]; ring
  rw [hfun, MeasureTheory.integral_const_mul, integral_pow_mul_exp_Ioi hc k,
    sarvOffspringPMF_def]
  have hfact : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [c, r, div_pow]
  field_simp [ne_of_gt hc, hfact]; ring

private lemma sarvOffspringPMF_nonneg {lam alpha theta : ℝ}
    (halpha : 0 < alpha) (hlam : 0 ≤ lam) (htheta : theta ≤ 1) (k : ℕ) :
    0 ≤ sarvOffspringPMF lam alpha theta k := by
  rw [sarvOffspringPMF_def]
  have hr : 0 ≤ lam * (1 - theta) := mul_nonneg hlam (sub_nonneg.mpr htheta)
  have hc : 0 ≤ alpha + lam * (1 - theta) := by linarith
  exact mul_nonneg (div_nonneg (le_of_lt halpha) hc) (pow_nonneg (div_nonneg hr hc) k)

private lemma hasSum_sarvOffspringPMF {lam alpha theta : ℝ}
    (halpha : 0 < alpha) (hlam : 0 ≤ lam) (htheta : theta ≤ 1) :
    HasSum (sarvOffspringPMF lam alpha theta) 1 := by
  set r : ℝ := lam * (1 - theta)
  set c : ℝ := alpha + r
  have hr : 0 ≤ r := mul_nonneg hlam (sub_nonneg.mpr htheta)
  have hc : 0 < c := by linarith
  have hgeom := (hasSum_geometric_of_lt_one (div_nonneg hr (le_of_lt hc))
    ((div_lt_one hc).mpr (by linarith))).mul_left (alpha / c)
  have hsum_one : (alpha / c) * (1 - r / c)⁻¹ = 1 := by
    rw [show (1 - r / c) = alpha / c from by
      simp only [c, r]
      field_simp [ne_of_gt hc]
      ring]
    field_simp [ne_of_gt hc, ne_of_gt halpha]
  rwa [hsum_one] at hgeom

/-- `sarvOffspringMeasure lam alpha theta` is a probability measure on `\mathbb{N}` whenever
`\alpha > 0`, `\lambda \ge 0`, and `\theta \le 1`. -/
theorem isProbabilityMeasure_sarvOffspringMeasure {lam alpha theta : ℝ}
    (halpha : 0 < alpha) (hlam : 0 ≤ lam) (htheta : theta ≤ 1) :
    IsProbabilityMeasure (sarvOffspringMeasure lam alpha theta) := by
  refine ⟨?_⟩
  rw [sarvOffspringMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  have hsum := hasSum_sarvOffspringPMF halpha hlam htheta
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ sarvOffspringPMF_nonneg halpha hlam htheta k) hsum.summable, hsum.tsum_eq]

private lemma sarvOffspringMeasure_real_singleton {lam alpha theta : ℝ}
    (halpha : 0 < alpha) (hlam : 0 ≤ lam) (htheta : theta ≤ 1) (n : ℕ) :
    (sarvOffspringMeasure lam alpha theta).real {n} = sarvOffspringPMF lam alpha theta n := by
  rw [Measure.real_def, sarvOffspringMeasure, Measure.sum_apply _ (MeasurableSet.singleton n)]
  have hsingle : (∑' k : ℕ, (ENNReal.ofReal (sarvOffspringPMF lam alpha theta k) •
      Measure.dirac k) {n}) = ENNReal.ofReal (sarvOffspringPMF lam alpha theta n) := by
    rw [tsum_eq_single n]
    · simp
    · intro k hk
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton n), Ne.symm hk]
  rw [hsingle, ENNReal.toReal_ofReal (sarvOffspringPMF_nonneg halpha hlam htheta n)]

/-- Offspring probability generating function
`G(u) = \alpha / (\alpha + \lambda (1 - \theta)(1 - u))` for a single infectious individual with
exponentially distributed infectious period of rate `\alpha` and Poisson contact rate
`\lambda (1 - \theta)`. -/
noncomputable def sarvOffspringPGF (lam alpha theta u : ℝ) : ℝ :=
  alpha / (alpha + lam * (1 - theta) * (1 - u))

/-- Definition unfolding lemma for `sarvOffspringPGF`. -/
theorem sarvOffspringPGF_def (lam alpha theta u : ℝ) :
    sarvOffspringPGF lam alpha theta u = alpha / (alpha + lam * (1 - theta) * (1 - u)) := by
  rw [sarvOffspringPGF]

/-- The probability generating function of `sarvOffspringMeasure lam alpha theta` equals
`sarvOffspringPGF lam alpha theta u` for all `u \in [0, 1]` (`main.tex:501`). -/
theorem pgf_sarvOffspringMeasure_eq {lam alpha theta u : ℝ}
    (halpha : 0 < alpha) (hlam : 0 ≤ lam) (htheta : theta ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (sarvOffspringMeasure lam alpha theta) u =
      sarvOffspringPGF lam alpha theta u := by
  have : IsProbabilityMeasure (sarvOffspringMeasure lam alpha theta) :=
    isProbabilityMeasure_sarvOffspringMeasure halpha hlam htheta
  rw [TauCeti.Probability.pgf_eq_tsum (sarvOffspringMeasure lam alpha theta)
    (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)]
  simp_rw [sarvOffspringMeasure_real_singleton halpha hlam htheta, sarvOffspringPMF_def]
  set r : ℝ := lam * (1 - theta)
  set c : ℝ := alpha + r
  have hr : 0 ≤ r := mul_nonneg hlam (sub_nonneg.mpr htheta)
  have hc : 0 < c := by linarith
  have hq0 : 0 ≤ r / c := div_nonneg hr (le_of_lt hc)
  have hq1 : r / c < 1 := (div_lt_one hc).mpr (by linarith)
  have hrew : (fun n : ℕ ↦ (alpha / c) * (r / c) ^ n * u ^ n) =
      fun n : ℕ ↦ (alpha / c) * ((r / c) * u) ^ n := by
    ext n; rw [mul_pow, mul_assoc]
  rw [hrew, ((hasSum_geometric_of_lt_one (mul_nonneg hq0 hu.1)
    (lt_of_le_of_lt (mul_le_of_le_one_right hq0 hu.2) hq1)).mul_left (alpha / c)).tsum_eq,
    sarvOffspringPGF_def]
  simp only [c, r]
  field_simp [ne_of_gt hc]
  ring

/-- Large-population convergence of the per-infectious force of infection
`\lambda T (N - a) (1 - \theta) / N \to \lambda T (1 - \theta)` as `N \to \infty`
(`main.tex:501`). -/
theorem tendsto_sarvForceOfInfection_atTop (lam T theta : ℝ) (a : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ lam * T * ((N : ℝ) - (a : ℝ)) * (1 - theta) / (N : ℝ))
      Filter.atTop (nhds (lam * T * (1 - theta))) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ 1 - (a : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ))
  have hmul : Filter.Tendsto
      (fun N : ℕ ↦ lam * T * (1 - theta) * (1 - (a : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (lam * T * (1 - theta))) := by
    simpa only [mul_one] using hinv.const_mul (lam * T * (1 - theta))
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  field_simp [hN_ne]

/-- Moment generating function `\mathbb{E}(e^{tT}) = \alpha / (\alpha - t)` of an
exponentially distributed infectious period `T` with rate `\alpha` for `t < \alpha`
(`main.tex:501`). -/
private lemma integral_exp_mgf {alpha t : ℝ} (ht : t < alpha) :
    (∫ s in Set.Ioi (0 : ℝ), alpha * Real.exp (-alpha * s) * Real.exp (t * s)) =
      alpha / (alpha - t) := by
  set c : ℝ := alpha - t
  have hc_pos : 0 < c := sub_pos.mpr ht
  have hfun : (fun s : ℝ ↦ alpha * Real.exp (-alpha * s) * Real.exp (t * s)) =
      fun s : ℝ ↦ alpha * Real.exp (-c * s) := by
    ext s
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [c]
    ring
  rw [hfun, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (a := -c) (neg_lt_zero.mpr hc_pos) 0,
    mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]

/-- Laplace-transform derivation of `sarvOffspringPGF` from the exponential infectious period
density `\alpha e^{-\alpha t}` on `(0, \infty)`:
`\int_0^\infty \alpha e^{-\alpha t} e^{-\lambda(1-\theta)(1-u) t}\,dt = G(u)`. -/
theorem integral_exp_offspringPGF {lam alpha theta u : ℝ}
    (hpos : 0 < alpha + lam * (1 - theta) * (1 - u)) :
    (∫ t in Ioi (0 : ℝ), alpha * Real.exp (-alpha * t) *
      Real.exp (-(lam * (1 - theta) * (1 - u)) * t)) =
      sarvOffspringPGF lam alpha theta u := by
  set c : ℝ := alpha + lam * (1 - theta) * (1 - u)
  have hc : c ≠ 0 := ne_of_gt hpos
  have hfun : (fun t : ℝ ↦ alpha * Real.exp (-alpha * t) *
      Real.exp (-(lam * (1 - theta) * (1 - u)) * t)) =
      fun t : ℝ ↦ alpha * Real.exp (-c * t) := by
    ext t
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [c]
    ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -c⁻¹ * Real.exp (-c * s)) (Real.exp (-c * t)) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c)).exp
    convert hexp.const_mul (-c⁻¹) using 1
    field_simp [hc]
  have htend : Tendsto (fun s : ℝ ↦ -c⁻¹ * Real.exp (-c * s)) atTop (nhds 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ -c * s) atTop atBot := by
      rw [show (fun s : ℝ ↦ -c * s) = fun s ↦ -(c * s) by ext s; ring]
      exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
    have h2 : Tendsto (fun s : ℝ ↦ Real.exp (-c * s)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (-c⁻¹)
  have hint : (∫ t in Ioi (0 : ℝ), Real.exp (-c * t)) = 0 - (-c⁻¹ * Real.exp (-c * 0)) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_exp_mul_Ioi (by linarith) 0) htend
  rw [hfun, MeasureTheory.integral_const_mul, hint]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg, sarvOffspringPGF_def, c]
  ring

/-- Fixed-point equation `G(u) = u` on `[0, 1]`: for `\alpha > 0`, `\lambda > 0`, and
`\theta < 1`, the fixed points of `sarvOffspringPGF` in `[0, 1]` are `u = 1` and
`u = \alpha / (\lambda (1 - \theta))`. -/
theorem sarvOffspringPGF_fixedPoint_iff {lam alpha theta u : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (htheta : theta < 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    sarvOffspringPGF lam alpha theta u = u ↔
      u = 1 ∨ u = alpha / (lam * (1 - theta)) := by
  have hlt : 0 < lam * (1 - theta) := mul_pos hlam (sub_pos.mpr htheta)
  have hden : 0 < alpha + lam * (1 - theta) * (1 - u) := by
    nlinarith [hu.1, hu.2]
  rw [sarvOffspringPGF_def, div_eq_iff (ne_of_gt hden)]
  have hfac : u * (alpha + lam * (1 - theta) * (1 - u)) - alpha =
      (1 - u) * (lam * (1 - theta) * u - alpha) := by ring
  constructor
  · intro h
    have h0 : (1 - u) * (lam * (1 - theta) * u - alpha) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left
      linarith
    · right
      rw [eq_div_iff (ne_of_gt hlt)]
      linarith
  · rintro (rfl | rfl)
    · ring
    · field_simp [ne_of_gt hlt]
      ring

/-- The extinction probability `u^* = \min(1, 1 / R_0^{\mathrm{SARV}})` is the smallest fixed
point of `sarvOffspringPGF` in `[0, 1]`. -/
theorem isLeast_sarvOffspringPGF_fixedPoint {lam alpha theta : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (htheta : theta < 1) :
    IsLeast {u ∈ Icc (0 : ℝ) 1 | sarvOffspringPGF lam alpha theta u = u}
      (min 1 (1 / sarvR0 lam alpha theta)) := by
  have hlt : 0 < lam * (1 - theta) := mul_pos hlam (sub_pos.mpr htheta)
  have hrec : 1 / sarvR0 lam alpha theta = alpha / (lam * (1 - theta)) := by
    rw [sarvR0_def, one_div_div]
  rw [hrec]
  set q : ℝ := alpha / (lam * (1 - theta))
  have hq_pos : 0 < q := div_pos halpha hlt
  have hmin_mem : min 1 q ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_of_lt hq_pos), min_le_left _ _⟩
  refine ⟨⟨hmin_mem, ?_⟩, ?_⟩
  · rw [sarvOffspringPGF_fixedPoint_iff hlam halpha htheta hmin_mem]
    rcases le_total 1 q with h1q | hq1
    · left
      exact min_eq_left h1q
    · right
      exact min_eq_right hq1
  · rintro u ⟨hu_mem, hu_fix⟩
    rw [sarvOffspringPGF_fixedPoint_iff hlam halpha htheta hu_mem] at hu_fix
    rcases hu_fix with rfl | rfl
    · exact min_le_left 1 q
    · exact min_le_right 1 q

/-- Exact identification of the Galton–Watson extinction probability of `sarvOffspringMeasure`
with `\min(1, 1 / R_0^{\mathrm{SARV}})` (`main.tex:501`). -/
theorem gwExtinctionProb_sarvOffspringMeasure {lam alpha theta : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (htheta : theta < 1) :
    ProbabilityTheory.gwExtinctionProb (sarvOffspringMeasure lam alpha theta) =
      min 1 (1 / sarvR0 lam alpha theta) := by
  have : IsProbabilityMeasure (sarvOffspringMeasure lam alpha theta) :=
    isProbabilityMeasure_sarvOffspringMeasure halpha (le_of_lt hlam) (le_of_lt htheta)
  have hgw := ProbabilityTheory.isLeast_gwExtinctionProb (sarvOffspringMeasure lam alpha theta)
  have hset : {q ∈ Icc (0 : ℝ) 1 |
      TauCeti.Probability.pgf id (sarvOffspringMeasure lam alpha theta) q = q} =
      {u ∈ Icc (0 : ℝ) 1 | sarvOffspringPGF lam alpha theta u = u} := by
    ext q
    simp only [mem_ofPred_eq, and_congr_right_iff]
    exact fun hq ↦ by rw [pgf_sarvOffspringMeasure_eq halpha (le_of_lt hlam) (le_of_lt htheta) hq]
  rw [hset] at hgw
  exact hgw.unique (isLeast_sarvOffspringPGF_fixedPoint hlam halpha htheta)

/-- Exact identification of the large-population SARV extinction probability
`\min(1, 1 / R_0^{\mathrm{SARV}})` with the Galton–Watson branching process extinction
probability `ProbabilityTheory.gwExtinctionProb` of the embedded geometric offspring law. -/
theorem sarvExtinctionProb_eq_gwExtinctionProb {lam alpha theta : ℝ}
    (hlam : 0 < lam) (halpha : 0 < alpha) (htheta : theta < 1) :
    min 1 (1 / sarvR0 lam alpha theta) =
      ProbabilityTheory.gwExtinctionProb
        (ProbabilityTheory.binaryOffspringMeasure
          (alpha / (alpha + lam * (1 - theta))) 0
          (lam * (1 - theta) / (alpha + lam * (1 - theta)))) := by
  have hlt : 0 < lam * (1 - theta) := mul_pos hlam (sub_pos.mpr htheta)
  have hrec : 1 / sarvR0 lam alpha theta = alpha / (lam * (1 - theta)) := by
    rw [sarvR0_def, one_div_div]
  rw [hrec, ProbabilityTheory.min_one_div_eq_gwExtinctionProb_embedded halpha hlt]

/-- Generation-`g` probability generating function
`\Omega_g(z) = \sum_{r=0}^\infty \omega_g(r) z^r` (`main.tex:503`). -/
noncomputable def sarvOmegaGen (ω_gen : ℕ → ℕ → ℝ) (g : ℕ) (z : ℝ) : ℝ :=
  ∑' r : ℕ, ω_gen g r * z ^ r

/-- Definition unfolding lemma for `sarvOmegaGen`. -/
theorem sarvOmegaGen_def (ω_gen : ℕ → ℕ → ℝ) (g : ℕ) (z : ℝ) :
    sarvOmegaGen ω_gen g z = ∑' r : ℕ, ω_gen g r * z ^ r := by
  rw [sarvOmegaGen]

/-- Limit generating function
`\Omega_\infty(z) = \sum_{r=0}^\infty \omega_r z^r + \omega_\infty z^\infty`,
where `z^\infty = 1` if `z = 1` and `z^\infty = 0` otherwise. -/
noncomputable def sarvOmegaInfty (ω : ℕ → ℝ) (ω_infty z : ℝ) : ℝ :=
  (∑' r : ℕ, ω r * z ^ r) + ω_infty * (if z = 1 then 1 else 0)

/-- Definition unfolding lemma for `sarvOmegaInfty`. -/
theorem sarvOmegaInfty_def (ω : ℕ → ℝ) (ω_infty z : ℝ) :
    sarvOmegaInfty ω ω_infty z =
      (∑' r : ℕ, ω r * z ^ r) + ω_infty * (if z = 1 then 1 else 0) := by
  rw [sarvOmegaInfty]

/-- Fatou-type mass bound for pointwise limits of generation-`g` probability distributions: if
`\omega_g` sums to `1` for every `g` and converges pointwise to `\omega`, then `\omega` is summable
with `\sum_{r=0}^\infty \omega_r \le 1` (leaving non-negative escaping mass
`\omega_\infty = 1 - \sum_{r=0}^\infty \omega_r \ge 0`). -/
theorem hasSum_omega_of_tendsto {ω_gen : ℕ → ℕ → ℝ} {ω : ℕ → ℝ}
    (hnonneg : ∀ g r, 0 ≤ ω_gen g r) (hgen_sum : ∀ g, HasSum (ω_gen g) 1)
    (htend : ∀ r, Tendsto (fun g ↦ ω_gen g r) atTop (nhds (ω r))) :
    Summable ω ∧ ∑' r : ℕ, ω r ≤ 1 := by
  have hω_nonneg : ∀ r, 0 ≤ ω r := fun r ↦
    ge_of_tendsto (htend r) (Filter.Eventually.of_forall fun g ↦ hnonneg g r)
  have hfin_le : ∀ s : Finset ℕ, ∑ r ∈ s, ω r ≤ 1 := by
    intro s
    have hsum_tend : Tendsto (fun g ↦ ∑ r ∈ s, ω_gen g r) atTop (nhds (∑ r ∈ s, ω r)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using (htend a).add ih
    refine le_of_tendsto hsum_tend (Filter.Eventually.of_forall fun g ↦ ?_)
    calc
      ∑ r ∈ s, ω_gen g r ≤ ∑' r : ℕ, ω_gen g r :=
        (hgen_sum g).summable.sum_le_tsum s (fun r _ ↦ hnonneg g r)
      _ = 1 := (hgen_sum g).tsum_eq
  have hsumm : Summable ω := summable_of_sum_le hω_nonneg hfin_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le⟩

/-- Pointwise convergence `\lim_{g \to \infty} \Omega_g(z) = \Omega_\infty(z)` for every
`z \in [0, 1]` (`main.tex:503`), without assuming monotonicity or domination by `\omega`. -/
theorem tendsto_sarvOmegaGen_atTop {ω_gen : ℕ → ℕ → ℝ}
    {ω : ℕ → ℝ} {ω_infty : ℝ}
    (hnonneg : ∀ g r, 0 ≤ ω_gen g r) (hgen_sum : ∀ g, HasSum (ω_gen g) 1)
    (htend : ∀ r, Tendsto (fun g ↦ ω_gen g r) atTop (nhds (ω r)))
    (hsum : HasSum ω (1 - ω_infty))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun g ↦ sarvOmegaGen ω_gen g z) atTop
      (nhds (sarvOmegaInfty ω ω_infty z)) := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · have hconst : (fun g ↦ sarvOmegaGen ω_gen g 1) = fun _ ↦ 1 := by
      ext g
      simpa [sarvOmegaGen] using (hgen_sum g).tsum_eq
    have hone : sarvOmegaInfty ω ω_infty 1 = 1 := by
      simp only [sarvOmegaInfty, one_pow, mul_one, ↓reduceIte, hsum.tsum_eq]
      ring
    rw [hconst, hone]
    exact tendsto_const_nhds
  · have hne : z ≠ 1 := ne_of_lt hz1
    have hin : sarvOmegaInfty ω ω_infty z = ∑' r : ℕ, ω r * z ^ r := by
      simp [sarvOmegaInfty, hne]
    rw [hin]
    refine tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hz.1 hz1)
      (fun r ↦ (htend r).mul_const (z ^ r)) (Filter.Eventually.of_forall fun g r ↦ ?_)
    have hz_pow0 : 0 ≤ z ^ r := pow_nonneg hz.1 r
    have hle1 : ω_gen g r ≤ 1 := by
      calc
        ω_gen g r ≤ ∑' k : ℕ, ω_gen g k :=
          (hgen_sum g).summable.le_tsum r (fun k _ ↦ hnonneg g k)
        _ = 1 := (hgen_sum g).tsum_eq
    rw [Real.norm_of_nonneg (mul_nonneg (hnonneg g r) hz_pow0)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hz_pow0

/-- Unconditional escaping-mass witness for `sarvOmegaGen` and `tendsto_sarvOmegaGen_atTop`
(`main.tex:503`): `\omega_g(r) = 2^{-(r+2)} + \frac{1}{2}\mathbf{1}_{r=g}` sums to `1` for every
`g`, strictly exceeds its pointwise limit `\omega_r = 2^{-(r+2)}` at `r = g` (non-dominated),
and leaves escaping mass `\omega_\infty = 1/2 > 0` as `z \to 1^-`. -/
theorem sarvOmegaGen_escapingMass_witness :
    let ω_gen : ℕ → ℕ → ℝ :=
      fun g r ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r + 1) + if r = g then (1 / 2 : ℝ) else 0
    let ω : ℕ → ℝ := fun r ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (r + 1)
    let ω_infty : ℝ := 1 / 2
    (∀ g r, 0 ≤ ω_gen g r) ∧
    (∀ g, HasSum (ω_gen g) 1) ∧
    (∀ g, ω g < ω_gen g g) ∧
    (∀ r, Tendsto (fun g ↦ ω_gen g r) atTop (nhds (ω r))) ∧
    HasSum ω (1 - ω_infty) ∧
    (∀ z ∈ Icc (0 : ℝ) 1,
      Tendsto (fun g ↦ sarvOmegaGen ω_gen g z) atTop (nhds (sarvOmegaInfty ω ω_infty z))) ∧
    Tendsto (sarvOmegaInfty ω ω_infty) (nhdsWithin 1 (Iio 1)) (nhds (1 - ω_infty)) := by
  intro ω_gen ω ω_infty
  have hω_sum : HasSum ω (1 / 2) := by
    have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) * (1 / 2 : ℝ))
    have hval : (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    have hfun : (fun r : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r) = ω := by
      ext r; simp only [ω, pow_succ]; ring
    rwa [hval, hfun] at hgeom
  have hnonneg : ∀ g r, 0 ≤ ω_gen g r := fun g r ↦ by
    dsimp only [ω_gen]
    exact add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
      (by split_ifs <;> norm_num)
  have hgen_sum : ∀ g, HasSum (ω_gen g) 1 := fun g ↦ by
    have hdirac : HasSum (fun r : ℕ ↦ if r = g then (1 / 2 : ℝ) else 0) (1 / 2) :=
      hasSum_ite_eq g (1 / 2 : ℝ)
    simpa only [ω_gen, ω, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hω_sum.add hdirac
  have hlt : ∀ g, ω g < ω_gen g g := fun g ↦ by
    simp [ω_gen, ω]
  have htend : ∀ r, Tendsto (fun g ↦ ω_gen g r) atTop (nhds (ω r)) := fun r ↦ by
    have hev : (fun g ↦ ω_gen g r) =ᶠ[atTop] fun _ ↦ ω r := by
      filter_upwards [Filter.eventually_gt_atTop r] with g hg
      have hne : r ≠ g := ne_of_lt hg
      simp [ω_gen, ω, hne]
    exact tendsto_const_nhds.congr' hev.symm
  have hsum : HasSum ω (1 - ω_infty) := by
    simpa only [ω_infty, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hω_sum
  have hgen_tend : ∀ z ∈ Icc (0 : ℝ) 1,
      Tendsto (fun g ↦ sarvOmegaGen ω_gen g z) atTop (nhds (sarvOmegaInfty ω ω_infty z)) :=
    fun z hz ↦ tendsto_sarvOmegaGen_atTop hnonneg hgen_sum htend hsum hz
  have hrad : Tendsto (sarvOmegaInfty ω ω_infty) (nhdsWithin 1 (Iio 1)) (nhds (1 - ω_infty)) := by
    simpa only [ω_infty, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt hω_sum.tendsto_sum_nat |>.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [sarvOmegaInfty, ne_of_lt hz])
  exact ⟨hnonneg, hgen_sum, hlt, htend, hsum, hgen_tend, hrad⟩

/-- At `z = 1`, `\Omega_\infty(1) = \sum_{r=0}^\infty \omega_r + \omega_\infty = 1`. -/
theorem sarvOmegaInfty_one {ω : ℕ → ℝ} {ω_infty : ℝ}
    (hsum : HasSum ω (1 - ω_infty)) :
    sarvOmegaInfty ω ω_infty 1 = 1 := by
  simp only [sarvOmegaInfty, one_pow, mul_one, ↓reduceIte, hsum.tsum_eq]
  ring

/-- As `z \to 1^-`, `\Omega_\infty(z)` converges to the finite-outbreak probability
`\sum_{r=0}^\infty \omega_r = 1 - \omega_\infty`. -/
theorem tendsto_sarvOmegaInfty_nhdsWithin_lt {ω : ℕ → ℝ} {ω_infty : ℝ}
    (hsum : HasSum ω (1 - ω_infty)) :
    Tendsto (sarvOmegaInfty ω ω_infty) (nhdsWithin 1 (Iio 1)) (nhds (1 - ω_infty)) := by
  have habel : Tendsto (fun z : ℝ ↦ ∑' r : ℕ, ω r * z ^ r) (nhdsWithin 1 (Iio 1))
      (nhds (1 - ω_infty)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hsum.tendsto_sum_nat
  have hev : (fun z : ℝ ↦ ∑' r : ℕ, ω r * z ^ r) =ᶠ[nhdsWithin 1 (Iio 1)]
      sarvOmegaInfty ω ω_infty := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ 1 := ne_of_lt hz
    simp [sarvOmegaInfty, hne]
  exact habel.congr' hev

/-- Numerical evaluation for the USA parameter regime (`\lambda = 1.3304 \times 10^{-3}`,
`\alpha = 4.5077 \times 10^{-4}`, `\theta = 1.2460 \times 10^{-6}`):
`R_0^{\mathrm{SARV}} \in (2.9513, 2.9515)` and the extinction probability
`u^* = 1 / R_0^{\mathrm{SARV}} \in (0.3388, 0.3389)` (`main.tex:595`). -/
theorem usa_sarv_extinction_bounds :
    let lam : ℝ := 1.3304e-3
    let alpha : ℝ := 4.5077e-4
    let theta : ℝ := 1.2460e-6
    2.9513 < sarvR0 lam alpha theta ∧
      sarvR0 lam alpha theta < 2.9515 ∧
      0.3388 < min 1 (1 / sarvR0 lam alpha theta) ∧
      min 1 (1 / sarvR0 lam alpha theta) < 0.3389 := by
  dsimp only
  rw [sarvR0_def]
  norm_num

end Papers.arxiv_2209_02880
