module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.CramerRate
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2201_13126.StationaryBurke
public import Papers.arxiv_2201_13126.TBADressing
public import Papers.arxiv_2201_13126.TransferMatrix
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Probability.LargeDeviations.Cramer
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Large Deviation Function and Full Counting Statistics

Scaled cumulant generating function (SCGF) $F^{(l)}(\lambda)$, Burke full counting statistics,
causal $(Q^R_0, N_t, Q^L_t)$ decoupling, stationary flow equation, Legendre--Fenchel rate function
$G^{(l)}(j)$, Cramér large deviation principle, and the infinite-capacity limit $l = \infty$ for
ball transport in the box-ball system (BBS).

## Main declarations

- `BoxBallSystem.scgf1T`, `BoxBallSystem.scgf1T_eq_log_sub`, `BoxBallSystem.cgf_carrierGeomMeasure`,
  `BoxBallSystem.mgf_infLineTransferred`, `BoxBallSystem.cgf_infLineTransferred`,
  `BoxBallSystem.tendsto_scgf_infLineTransferred`: SCGF $F^{(l)}(\lambda)$ and exact finite-time and
  large-time Burke MGF/CGF identities.
- `BoxBallSystem.cumulant_infLineTransferred`,
  `BoxBallSystem.tendsto_scaledCumulant_infLineTransferred`,
  `BoxBallSystem.analyticAt_scgf1T_and_hasSum_cumulant`: exact $t$-linear cumulants and Taylor
  series $F^{(l)}(\lambda) = \sum_{n=1}^\infty \frac{\lambda^n}{n!}(F^{(l)})^{(n)}(0)$.
- `BoxBallSystem.carrierMeanCurrent`, `BoxBallSystem.windowTransferred_charge_decomposition`,
  `BoxBallSystem.tilted_windowTransferred_eq_shifted_fugacity`,
  `BoxBallSystem.tilted_decoupling_windowTransferred`, `BoxBallSystem.hasDerivAt_scgf1T`,
  `BoxBallSystem.deriv_scgf1T_eq_tilted_ratio`, `BoxBallSystem.deriv_scgf1T_eq_ballCurrent1T`,
  `BoxBallSystem.integral_ballCurrent1T_eq_scgf1T`,
  `BoxBallSystem.integral_ballCurrent1T_div_eq_scgf1T`,
  `BoxBallSystem.iteratedDeriv_two_scgf1T_zero`: charge decomposition, causal decoupling, stationary
  flow equation $(F^{(l)})'(\lambda) = j^{(l)}(z e^\lambda)$, integral formulas, and $c_2$.
- `BoxBallSystem.existsUnique_tiltedLambda1T`, `BoxBallSystem.tiltedLambda1T`,
  `BoxBallSystem.tiltedLambda1T_spec`, `BoxBallSystem.rateFun1T`,
  `BoxBallSystem.rateFun1T_eq_legendre`, `BoxBallSystem.fenchelConjugate_scgf1T_eq_rateFun1T`,
  `BoxBallSystem.rateFun1T_zero`, `BoxBallSystem.rateFun1T_cap`,
  `BoxBallSystem.rateFun1T_deriv_zero_iff`, `BoxBallSystem.rateFun1T_eq_zero_iff`,
  `BoxBallSystem.hasLDP_infLineTransferred`: inverse tilt $\lambda(j)$, Legendre--Fenchel rate
  function $G^{(l)}(j)$, boundary values, unique minimum, and Cramér `HasLDP` for $\frac{1}{t} N_t$.
- `BoxBallSystem.scgfInf1T`, `BoxBallSystem.tendsto_scgf1T_atTop`,
  `BoxBallSystem.hasDerivAt_scgfInf1T`, `BoxBallSystem.bijOn_deriv_scgfInf1T`,
  `BoxBallSystem.rateFunInf1T`, `BoxBallSystem.fenchelConjugate_scgfInf1T_eq_rateFunInf1T`,
  `BoxBallSystem.iteratedDeriv_two_scgfInf1T_zero`, `BoxBallSystem.tendsto_secondCumulantTM_atTop`,
  `BoxBallSystem.tendsto_secondCumulantInf_nhdsLT_one`: $l = \infty$ SCGF $F^{(\infty)}$, rate
  function $G^{(\infty)}$, and $z \to 1^-$ half-filling divergence.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 3.1 (, , --, ,
  , lines 1172--1256): SCGF, cumulant series, charge conservation
  $N_t = Q^L_0 - Q^L_t = Q - Q^R_0 - Q^L_t$, causal decoupling, and stationary flow equation.
- Sec. 3.2 (, , , , lines 1259--1315)
  and Table 1 (, line 303): integral and closed-form formulas for $F^{(l)}$,
  second derivative $c_2$, Table 1 / Figure 8 benchmark, Legendre--Fenchel rate function
  $G^{(l)}(j)$, and Cramér `HasLDP`.
- Sec. 3.3 (, , lines 1317--1346): $l = \infty$ limits
  $F^{(\infty)}(\lambda), G^{(\infty)}(j)$, current range $(0, +\infty)$, and $z \to 1^-$
  divergence.

## Formalization Notes

See `README.md#formalization-notes` for Section 3.2 (lines 1299--1300): $G^{(l)}(j) \ge 0$
reaches its unique global *minimum* (not maximum) $0$ at $j = (F^{(l)})'(0)$, proved in
`rateFun1T_nonneg` and `rateFun1T_deriv_zero_iff` (counterexample in
`Papers.arxiv_2201_13126.TwoTempLDF`).
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability unitInterval
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. SCGF $F^{(l)}(\lambda)$ and Exact Burke CGF / Scaled Cumulants -/

/-- Scaled cumulant generating function $F^{(l)}(\lambda) = \ln Z_l(z e^\lambda) - \ln Z_l(z)$
of ball transport in the capacity-$l$ BBS, written via $Z_l(w) = \sum_{k=0}^l w^k$ to resolve the
removable singularity at $w = 1$ analytically on $\mathbb{R}$. -/
noncomputable def scgf1T (l : ℕ) (z lam : ℝ) : ℝ :=
  Real.log (carrierGeomZ l (z * Real.exp lam)) - Real.log (carrierGeomZ l z)
/-- Definitional equality for `BoxBallSystem.scgf1T`. -/
lemma scgf1T_def (l : ℕ) (z lam : ℝ) :
    scgf1T l z lam = Real.log (carrierGeomZ l (z * Real.exp lam)) - Real.log (carrierGeomZ l z) :=
  by rfl
@[simp, grind =] lemma scgf1T_zero_lam (l : ℕ) (z : ℝ) : scgf1T l z 0 = 0 := by simp [scgf1T_def]
@[simp, grind =] lemma scgf1T_zero_fugacity (l : ℕ) (lam : ℝ) : scgf1T l 0 lam = 0 := by
  simp [scgf1T_def]

private lemma carrierGeomZ_eq_partitionZ (l : ℕ) (w : ℝ) : carrierGeomZ l w = partitionZ l w := by
  rw [carrierGeomZ_def, partitionZ_def]

/-- Closed-form geometric-series formula for $F^{(l)}(\lambda)$ for $z \ne 1$, $z e^\lambda \ne 1$.
-/
theorem scgf1T_eq_log_sub (l : ℕ) {z lam : ℝ} (hz : z ≠ 1) (hze : z * Real.exp lam ≠ 1) :
    scgf1T l z lam = Real.log ((1 - (z * Real.exp lam) ^ (l + 1)) / (1 - z * Real.exp lam)) -
      Real.log ((1 - z ^ (l + 1)) / (1 - z)) := by
  rw [scgf1T_def, carrierGeomZ_eq_partitionZ, carrierGeomZ_eq_partitionZ,
    partitionZ_eq l hze, partitionZ_eq l hz]

/-- Every tilt $\lambda \in \mathbb{R}$ belongs to `integrableExpSet` of the carrier load. -/
@[simp] theorem integrableExpSet_carrierGeomMeasure (l : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    integrableExpSet (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz) = univ :=
  eq_univ_of_forall fun lam ↦ integrable_exp_mul_of_mem_Icc (a := 0) (b := (l : ℝ)) (t := lam)
    (measurable_of_countable _).aemeasurable
    (ae_of_all _ fun k ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)⟩)

/-- CGF of a single stationary carrier load under $\pi_z$ equals `scgf1T l z lam`. -/
theorem cgf_carrierGeomMeasure (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (lam : ℝ) :
    cgf (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz) lam = scgf1T l z lam := by
  have hmgf : mgf (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz) lam =
      carrierGeomZ l (z * Real.exp lam) / carrierGeomZ l z := by
    rw [mgf, integral_fintype Integrable.of_finite]
    have ht (k : Fin (l + 1)) : (carrierGeomMeasure l z hz).real {k} *
        Real.exp (lam * (k.val : ℝ)) = (z * Real.exp lam) ^ k.val / carrierGeomZ l z := by
      rw [Measure.real, carrierGeomMeasure_singleton,
        ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hz _) (carrierGeomZ_pos l hz).le),
        mul_pow, ← Real.exp_nat_mul]; ring
    simp_rw [smul_eq_mul, ht, ← Finset.sum_div, ← carrierGeomZ_def]
  rw [cgf, hmgf, scgf1T_def,
    Real.log_div (carrierGeomZ_pos l (mul_nonneg hz (Real.exp_nonneg lam))).ne'
      (carrierGeomZ_pos l hz).ne']

private lemma iIndepFun_identDistrib_infLineCurrent_real (l : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    let μ := bernoulliHomMeasure ℤ (fugacityToProb z hz)
    let Y : ℕ → (ℤ → Bool) → ℝ := fun s ω ↦ ((infLineCurrent l s ω).val : ℝ)
    iIndepFun Y μ ∧ (∀ s, Measurable (Y s)) ∧
      (∀ s, IdentDistrib (Y s) (fun k : Fin (l + 1) ↦ (k.val : ℝ)) μ
        (carrierGeomMeasure l z hz)) ∧
      (∀ s lam, Integrable (fun ω ↦ Real.exp (lam * Y s ω)) μ) := by
  intro μ Y
  have hburke := iIndepFun_hasLaw_infLineCurrent l z hz
  let f : Fin (l + 1) → ℝ := fun k ↦ (k.val : ℝ)
  have hf : Measurable f := measurable_of_countable f
  have hmeas (s : ℕ) : Measurable (Y s) := hf.comp (measurable_infLineCurrent l s)
  refine ⟨hburke.1.comp (fun _ ↦ f) (fun _ ↦ hf), hmeas, fun s ↦ ⟨(hmeas s).aemeasurable,
    hf.aemeasurable, ?_⟩, fun s lam ↦ ?_⟩
  · rw [show Y s = f ∘ infLineCurrent l s from rfl,
      ← Measure.map_map hf (measurable_infLineCurrent l s), (hburke.2 s).map_eq]
  · exact integrable_exp_mul_of_mem_Icc (a := 0) (b := (l : ℝ)) (t := lam) (hmeas s).aemeasurable
      (ae_of_all _ fun ω ↦
        ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_of_lt_succ (infLineCurrent l s ω).isLt)⟩)

private lemma infLineTransferred_real_eq_sum (l t : ℕ) :
    (fun ω : ℤ → Bool ↦ (infLineTransferred l t ω : ℝ)) =
      ∑ s ∈ Finset.range t, fun ω : ℤ → Bool ↦ ((infLineCurrent l s ω).val : ℝ) := by
  ext ω; rw [infLineTransferred_def, Nat.cast_sum, Finset.sum_apply,
    Fin.sum_univ_eq_sum_range (fun s ↦ ((infLineCurrent l s ω).val : ℝ)) t]

/-- Exact finite-time MGF $\langle e^{\lambda N_t}\rangle_\beta = e^{t F^{(l)}(\lambda)}$ for
$z \ge 0$ and $\lambda \in \mathbb{R}$. -/
theorem mgf_infLineTransferred (l t : ℕ) (z : ℝ) (hz : 0 ≤ z) (lam : ℝ) :
    mgf (fun ω ↦ (infLineTransferred l t ω : ℝ))
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) lam = Real.exp ((t : ℝ) * scgf1T l z lam) := by
  obtain ⟨hind, hmeas, hident, _⟩ := iIndepFun_identDistrib_infLineCurrent_real l z hz
  rw [infLineTransferred_real_eq_sum, hind.mgf_sum hmeas]
  have h1 (s : ℕ) : mgf (fun ω ↦ ((infLineCurrent l s ω).val : ℝ))
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) lam = Real.exp (scgf1T l z lam) := by
    rw [mgf_congr_of_identDistrib _ _ (hident s) lam, ← cgf_carrierGeomMeasure l z hz lam,
      exp_cgf (by simp)]
  simp_rw [h1, Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]

/-- Exact finite-time CGF $\ln \langle e^{\lambda N_t}\rangle_\beta = t F^{(l)}(\lambda)$. -/
theorem cgf_infLineTransferred (l t : ℕ) (z : ℝ) (hz : 0 ≤ z) (lam : ℝ) :
    cgf (fun ω ↦ (infLineTransferred l t ω : ℝ))
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) lam = (t : ℝ) * scgf1T l z lam := by
  rw [cgf, mgf_infLineTransferred, Real.log_exp]

/-- Exact scaled CGF identity $(1 / t) \ln\langle e^{\lambda N_t}\rangle_\beta = F^{(l)}(\lambda)$
for $t \ge 1$, $z \ge 0$, and $\lambda \in \mathbb{R}$. -/
theorem inv_mul_cgf_infLineTransferred (l : ℕ) {t : ℕ} (ht : 1 ≤ t) (z : ℝ) (hz : 0 ≤ z)
    (lam : ℝ) :
    (1 / (t : ℝ)) * cgf (fun ω ↦ (infLineTransferred l t ω : ℝ))
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) lam = scgf1T l z lam := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cgf_infLineTransferred]; field_simp [ht0]

/-- Large-time SCGF limit $\lim_{t \to \infty} \frac{1}{t}\ln\langle e^{\lambda N_t}\rangle_\beta =
F^{(l)}(\lambda)$ for $z \ge 0$ and $\lambda \in \mathbb{R}$. -/
theorem tendsto_scgf_infLineTransferred (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (lam : ℝ) :
    Tendsto (fun t : ℕ ↦ (1 / (t : ℝ)) * cgf (fun ω ↦ (infLineTransferred l t ω : ℝ))
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) lam) atTop (𝓝 (scgf1T l z lam)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ ht ↦
    (inv_mul_cgf_infLineTransferred l ht z hz lam).symm)

/-- Exact $n$-th cumulant $\langle N_t^n \rangle^c_\beta = t \, (F^{(l)})^{(n)}(0)$. -/
theorem cumulant_infLineTransferred (l t : ℕ) (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    cumulant (fun ω ↦ (infLineTransferred l t ω : ℝ)) n
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) = (t : ℝ) * iteratedDeriv n (scgf1T l z) 0 := by
  obtain ⟨hind, _, hident, hint⟩ := iIndepFun_identDistrib_infLineCurrent_real l z hz
  have h0 (s : ℕ) (_ : s ∈ Finset.range t) :
      0 ∈ interior (integrableExpSet (fun ω ↦ ((infLineCurrent l s ω).val : ℝ))
        (bernoulliHomMeasure ℤ (fugacityToProb z hz))) := by
    have huniv : integrableExpSet (fun ω ↦ ((infLineCurrent l s ω).val : ℝ))
        (bernoulliHomMeasure ℤ (fugacityToProb z hz)) = univ := eq_univ_of_forall (hint s)
    simp [huniv]
  rw [infLineTransferred_real_eq_sum, hind.cumulant_sum h0 n]
  have h1 (s : ℕ) : cumulant (fun ω ↦ ((infLineCurrent l s ω).val : ℝ)) n
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) = iteratedDeriv n (scgf1T l z) 0 := by
    rw [cumulant_congr_identDistrib (hident s) n, cumulant_def,
      show cgf (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz) = scgf1T l z from
        funext (cgf_carrierGeomMeasure l z hz)]
  simp_rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Exact scaled cumulant identity $(1 / t)\langle N_t^n\rangle^c_\beta = (F^{(l)})^{(n)}(0)$ for
$t \ge 1$, $z \ge 0$, and $n \in \mathbb{N}$. -/
theorem inv_mul_cumulant_infLineTransferred (l : ℕ) {t : ℕ} (ht : 1 ≤ t) (z : ℝ) (hz : 0 ≤ z)
    (n : ℕ) :
    (1 / (t : ℝ)) * cumulant (fun ω ↦ (infLineTransferred l t ω : ℝ)) n
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) = iteratedDeriv n (scgf1T l z) 0 := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cumulant_infLineTransferred]; field_simp [ht0]

/-- Large-time scaled cumulant limit $\lim_{t \to \infty} \frac{1}{t}\langle N_t^n\rangle^c_\beta =
(F^{(l)})^{(n)}(0)$. -/
theorem tendsto_scaledCumulant_infLineTransferred (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    Tendsto (fun t : ℕ ↦ (1 / (t : ℝ)) * cumulant (fun ω ↦ (infLineTransferred l t ω : ℝ)) n
      (bernoulliHomMeasure ℤ (fugacityToProb z hz))) atTop (𝓝 (iteratedDeriv n (scgf1T l z) 0)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ ht ↦
    (inv_mul_cumulant_infLineTransferred l ht z hz n).symm)

/-- Real analyticity of $F^{(l)}$ on $\mathbb{R}$ and cumulant Taylor expansion
$F^{(l)}(\lambda) = \sum_{n=1}^\infty \frac{\lambda^n}{n!}(F^{(l)})^{(n)}(0)$ around $\lambda = 0$
for $z \ge 0$. -/
theorem analyticAt_scgf1T_and_hasSum_cumulant (l : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∀ lam : ℝ, AnalyticAt ℝ (scgf1T l z) lam) ∧
      ∃ r : ℝ≥0∞, 0 < r ∧ ∀ lam ∈ Metric.eball (0 : ℝ) r,
        HasSum (fun n : ℕ ↦
          lam ^ (n + 1) / ((n + 1).factorial : ℝ) * iteratedDeriv (n + 1) (scgf1T l z) 0)
          (scgf1T l z lam) := by
  have han (lam : ℝ) : AnalyticAt ℝ (scgf1T l z) lam := by
    rw [show scgf1T l z = cgf (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz) from
      funext fun s ↦ (cgf_carrierGeomMeasure l z hz s).symm]
    exact analyticAt_cgf (by simp)
  obtain ⟨r, hr⟩ := (han 0).hasFPowerSeriesAt
  refine ⟨han, r, hr.r_pos, fun lam hlam ↦ ?_⟩
  have hsum := hr.hasSum hlam
  rw [zero_add] at hsum
  have hsum' : HasSum (fun n : ℕ ↦
      lam ^ n / (n.factorial : ℝ) * iteratedDeriv n (scgf1T l z) 0) (scgf1T l z lam) :=
    hsum.congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring
  rw [← hasSum_nat_add_iff' 1] at hsum'
  simpa [Finset.sum_range_one, iteratedDeriv_zero, scgf1T_zero_lam] using hsum'

/-! ### 2. Flow Equation, Causal Decoupling, Second Cumulant, and Integral Formula -/

/-- Exact mean carrier load $\langle j(0)\rangle_w = (\sum_{k=0}^l k w^k) / Z_l(w)$ resolving the
removable singularity of $j^{(l)}(w)$ at $w = 1$. -/
noncomputable def carrierMeanCurrent (l : ℕ) (w : ℝ) : ℝ :=
  (∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val) / carrierGeomZ l w
/-- Definitional equality for `BoxBallSystem.carrierMeanCurrent`. -/
lemma carrierMeanCurrent_def (l : ℕ) (w : ℝ) :
    carrierMeanCurrent l w =
      (∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val) / carrierGeomZ l w := by rfl
@[simp, grind =] lemma carrierMeanCurrent_zero_fugacity (l : ℕ) : carrierMeanCurrent l 0 = 0 := by
  rw [carrierMeanCurrent_def, Fin.sum_univ_succ]; simp

/-- Agreement of `carrierMeanCurrent l w` with `ballCurrent1T l w` for $w \ge 0$, $w \ne 1$. -/
theorem carrierMeanCurrent_eq_ballCurrent1T (l : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≠ 1) :
    carrierMeanCurrent l w = ballCurrent1T l w := by
  rw [ballCurrent1T_def, ← ballCurrentTM_def]
  rcases hw0.eq_or_lt with rfl | hw_pos
  · simp [ballCurrentTM_def]
  · rw [carrierMeanCurrent_def, carrierGeomZ_eq_partitionZ]
    exact sum_mul_piWeight_div_partitionZ l hw_pos hw1

/-- Half-filling value $\langle j(0)\rangle_{w=1} = l / 2$. -/
theorem carrierMeanCurrent_one (l : ℕ) : carrierMeanCurrent l 1 = (l : ℝ) / 2 := by
  rw [carrierMeanCurrent_def, carrierGeomZ_def]
  have hsum : ∑ k : Fin (l + 1), (k.val : ℝ) = (l : ℝ) * ((l : ℝ) + 1) / 2 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; push_cast; ring
  simp only [one_pow, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, hsum]
  field_simp [show (l : ℝ) + 1 ≠ 0 by positivity]

/-- Expectation of the carrier load under `carrierGeomMeasure l w hw`. -/
theorem integral_carrierGeomMeasure_eq_carrierMeanCurrent (l : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    ∫ k : Fin (l + 1), (k.val : ℝ) ∂carrierGeomMeasure l w hw = carrierMeanCurrent l w := by
  rw [integral_fintype Integrable.of_finite, carrierMeanCurrent_def]
  have ht (k : Fin (l + 1)) : (carrierGeomMeasure l w hw).real {k} * (k.val : ℝ) =
      (k.val : ℝ) * w ^ k.val / carrierGeomZ l w := by
    rw [Measure.real, carrierGeomMeasure_singleton,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hw _) (carrierGeomZ_pos l hw).le)]; ring
  simp_rw [smul_eq_mul, ht, ← Finset.sum_div]

/-- Stationary expectation of `infLineCurrent l s` equals `carrierMeanCurrent l w`. -/
theorem integral_infLineCurrent_eq_carrierMeanCurrent (l s : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    ∫ ω, ((infLineCurrent l s ω).val : ℝ) ∂bernoulliHomMeasure ℤ (fugacityToProb w hw) =
      carrierMeanCurrent l w := by
  obtain ⟨_, _, hident, _⟩ := iIndepFun_identDistrib_infLineCurrent_real l w hw
  rw [(hident s).integral_eq, integral_carrierGeomMeasure_eq_carrierMeanCurrent]

/-- Finite-window charge conservation $N_t = Q^L_0 - Q^L_t = Q - Q^R_0 - Q^L_t$ on
$[-R, M - 1]$ for both zero entering boundary carriers and arbitrary boundary carriers `cs`. -/
theorem windowTransferred_charge_decomposition (l t R M : ℕ) (cs : Fin t → Fin (l + 1))
    (ω : ℤ → Bool) :
    (windowTransferred l t R 0 ω : ℤ) =
      (windowLeftCharge R ω : ℤ) - (windowLeftChargeAfter l t R 0 ω : ℤ) ∧
    (windowTransferred l t R 0 ω : ℤ) =
      ((windowLeftCharge R ω + windowRightCharge M ω : ℕ) : ℤ) -
        (windowRightCharge M ω : ℤ) - (windowLeftChargeAfter l t R 0 ω : ℤ) ∧
    (windowTransferred l t R cs ω : ℤ) =
      ((∑ s : Fin t, (cs s).val + windowLeftCharge R ω + windowRightCharge M ω : ℕ) : ℤ) -
        (windowRightCharge M ω : ℤ) - (windowLeftChargeAfter l t R cs ω : ℤ) := by
  have hc := multiPass_charge_conservation l t cs (negWindowWord ω R)
  rw [← windowCarrierLoads_def, ← windowTransferred_def, ← windowLeftOutput_def,
    ← windowLeftChargeAfter_def, ← windowLeftCharge_def] at hc
  refine ⟨windowTransferred_eq_sub l t R ω, ?_, by omega⟩
  rw [windowTransferred_eq_sub l t R ω]; omega

private lemma wordBallCount_ofFn : ∀ {R : ℕ} (u : Fin R → Bool),
    wordBallCount (List.ofFn u) = ∑ j : Fin R, (u j).toNat
  | 0, _ => by simp
  | _ + 1, u => by simp [List.ofFn_succ, wordBallCount_cons, Fin.sum_univ_succ, wordBallCount_ofFn]

private lemma measurePreserving_windowInputTriple (l t R M : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    let p := fugacityToProb w hw
    let ν := carrierGeomMeasurePow l t w hw
    MeasurePreserving
      (fun q : (ℤ → Bool) × (Fin t → Fin (l + 1)) ↦
        (q.2, (fun j : Fin R ↦ q.1 (-(R : ℤ) + j.val), fun k : Fin M ↦ q.1 k.val)))
      ((bernoulliHomMeasure ℤ p).prod ν)
      (ν.prod ((bernoulliHomMeasure (Fin R) p).prod (bernoulliHomMeasure (Fin M) p))) := by
  intro p ν
  let S : Set ℤ := {x : ℤ | x < 0}; let T : Set ℤ := {x : ℤ | 0 ≤ x}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun _ hx1 hx2 ↦
    not_le_of_gt (Set.mem_ofPred.mp hx1) (Set.mem_ofPred.mp hx2)
  have hsplit : MeasurePreserving (fun ω : ℤ → Bool ↦ (S.domRestrict ω, T.domRestrict ω))
      (bernoulliHomMeasure ℤ p)
      ((bernoulliProdMeasure fun _ : S ↦ p).prod (bernoulliProdMeasure fun _ : T ↦ p)) :=
    ⟨(Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _),
      bernoulliHomMeasure_def ℤ p ▸ map_pair_domRestrict_bernoulliProdMeasure (fun _ : ℤ ↦ p) hST⟩
  have mpSub {U : Set ℤ} {n : ℕ} (f : Fin n → U) (hf : Function.Injective f) :
      MeasurePreserving (fun (u : U → Bool) i ↦ u (f i))
        (bernoulliProdMeasure fun _ : U ↦ p) (bernoulliHomMeasure (Fin n) p) :=
    ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _, by
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def, bernoulliProdMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj hf⟩
  have mpL := mpSub (U := S) (fun j : Fin R ↦ ⟨-(R : ℤ) + j.val, by simp [S]⟩)
    fun _ _ h ↦ Fin.ext (by have := Subtype.mk.inj h; omega)
  have mpR := mpSub (U := T) (fun k : Fin M ↦ ⟨k.val, by simp [T]⟩)
    fun _ _ h ↦ Fin.ext (by have := Subtype.mk.inj h; omega)
  exact ((MeasurePreserving.id ν).prod ((mpL.prod mpR).comp hsplit)).comp
    Measure.measurePreserving_swap

private lemma bernoulliHomMeasure_real_singleton_fin (n : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (u : Fin n → Bool) : (bernoulliHomMeasure (Fin n) (fugacityToProb w hw)).real {u} =
      w ^ (∑ i : Fin n, (u i).toNat) / (1 + w) ^ n := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  have h1w : (1 + w) ≠ 0 := by linarith
  have hterm (i : Fin n) : (if u i then (fugacityToProb w hw : ℝ) else
      1 - (fugacityToProb w hw : ℝ)) = w ^ (u i).toNat / (1 + w) := by
    rw [fugacityToProb_coe]; cases u i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, pow_zero]; field_simp [h1w]; ring
    · simp
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_fin]

private lemma windowInputTriple_real_singleton (l t R M : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (x : (Fin t → Fin (l + 1)) × ((Fin R → Bool) × (Fin M → Bool))) :
    ((carrierGeomMeasurePow l t w hw).prod
      ((bernoulliHomMeasure (Fin R) (fugacityToProb w hw)).prod
        (bernoulliHomMeasure (Fin M) (fugacityToProb w hw)))).real {x} =
      w ^ (∑ s : Fin t, (x.1 s).val + ∑ j : Fin R, (x.2.1 j).toNat + ∑ k : Fin M, (x.2.2 k).toNat) /
        (carrierGeomZ l w ^ t * (1 + w) ^ R * (1 + w) ^ M) := by
  rcases x with ⟨cs, u, v⟩; have hZ := carrierGeomZ_pos l hw
  have hν : (carrierGeomMeasurePow l t w hw).real {cs} =
      w ^ (∑ s : Fin t, (cs s).val) / carrierGeomZ l w ^ t := by
    rw [Measure.real_def, carrierGeomMeasurePow_def, Measure.pi_singleton]
    simp_rw [carrierGeomMeasure_singleton]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ div_nonneg (pow_nonneg hw _) hZ.le),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ div_nonneg (pow_nonneg hw _) hZ.le),
      Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_fin]
  simp only [Measure.real_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul]
  change (carrierGeomMeasurePow l t w hw).real {cs} *
    ((bernoulliHomMeasure (Fin R) (fugacityToProb w hw)).real {u} *
      (bernoulliHomMeasure (Fin M) (fugacityToProb w hw)).real {v}) = _
  rw [hν, bernoulliHomMeasure_real_singleton_fin R w hw u,
    bernoulliHomMeasure_real_singleton_fin M w hw v, div_mul_div_comm, div_mul_div_comm,
    ← pow_add, ← pow_add, ← add_assoc, ← mul_assoc]

/-- Finite-window measure-tilting identity converting $e^{\lambda N_t} =
e^{\lambda Q_{\mathrm{tot}}} e^{-\lambda (Q^R_0 + Q^L_t)}$ under fugacity $z \ge 0$ into the
shifted-fugacity expectation at $z e^\lambda$. -/
theorem tilted_windowTransferred_eq_shifted_fugacity (l t R M : ℕ) (z : ℝ) (hz : 0 ≤ z) (lam : ℝ) :
    let hw : 0 ≤ z * Real.exp lam := mul_nonneg hz (Real.exp_nonneg lam)
    let μz := (bernoulliHomMeasure ℤ (fugacityToProb z hz)).prod (carrierGeomMeasurePow l t z hz)
    let μw := (bernoulliHomMeasure ℤ (fugacityToProb (z * Real.exp lam) hw)).prod
      (carrierGeomMeasurePow l t (z * Real.exp lam) hw)
    let E : (ℤ → Bool) × (Fin t → Fin (l + 1)) → ℝ := fun q ↦
      Real.exp (-lam * ((windowRightCharge M q.1 : ℝ) + (windowLeftChargeAfter l t R q.2 q.1 : ℝ)))
    (∫ q, (windowTransferred l t R q.2 q.1 : ℝ) *
        Real.exp (lam * (windowTransferred l t R q.2 q.1 : ℝ)) ∂μz) /
      (∫ q, Real.exp (lam * (windowTransferred l t R q.2 q.1 : ℝ)) ∂μz) =
    (∫ q, (windowTransferred l t R q.2 q.1 : ℝ) * E q ∂μw) / (∫ q, E q ∂μw) := by
  intro hw μz μw E
  let Ψ : (ℤ → Bool) × (Fin t → Fin (l + 1)) →
      (Fin t → Fin (l + 1)) × ((Fin R → Bool) × (Fin M → Bool)) :=
    fun q ↦ (q.2, (fun j : Fin R ↦ q.1 (-(R : ℤ) + j.val), fun k : Fin M ↦ q.1 k.val))
  let Nfin : (Fin t → Fin (l + 1)) × ((Fin R → Bool) × (Fin M → Bool)) → ℝ :=
    fun x ↦ ∑ s : Fin t, (((multiPass l t x.1 (List.ofFn x.2.1)).1 s).val : ℝ)
  let Efin : (Fin t → Fin (l + 1)) × ((Fin R → Bool) × (Fin M → Bool)) → ℝ := fun x ↦
    Real.exp (-lam * ((∑ k : Fin M, (x.2.2 k).toNat : ℕ) +
      (wordBallCount (multiPass l t x.1 (List.ofFn x.2.1)).2 : ℝ)))
  have hN (q) : (windowTransferred l t R q.2 q.1 : ℝ) = Nfin (Ψ q) := by
    simp [Nfin, Ψ, windowTransferred_def, windowCarrierLoads_def, negWindowWord_def]
  have hE (q) : E q = Efin (Ψ q) := by
    simp [E, Efin, Ψ, windowRightCharge_def, windowLeftChargeAfter_def, windowLeftOutput_def,
      negWindowWord_def]
  have mpz := measurePreserving_windowInputTriple l t R M z hz
  have mpw := measurePreserving_windowInputTriple l t R M (z * Real.exp lam) hw
  set τz := (carrierGeomMeasurePow l t z hz).prod
    ((bernoulliHomMeasure (Fin R) (fugacityToProb z hz)).prod
      (bernoulliHomMeasure (Fin M) (fugacityToProb z hz)))
  set τw := (carrierGeomMeasurePow l t (z * Real.exp lam) hw).prod
    ((bernoulliHomMeasure (Fin R) (fugacityToProb (z * Real.exp lam) hw)).prod
      (bernoulliHomMeasure (Fin M) (fugacityToProb (z * Real.exp lam) hw)))
  have hpush_z (G : _ → ℝ) : ∫ q, G (Ψ q) ∂μz = ∫ x, G x ∂τz := by
    rw [← integral_map mpz.measurable.aemeasurable (measurable_of_countable G).aestronglyMeasurable,
      mpz.map_eq]
  have hpush_w (G : _ → ℝ) : ∫ q, G (Ψ q) ∂μw = ∫ x, G x ∂τw := by
    rw [← integral_map mpw.measurable.aemeasurable (measurable_of_countable G).aestronglyMeasurable,
      mpw.map_eq]
  let Zz : ℝ := carrierGeomZ l z ^ t * (1 + z) ^ R * (1 + z) ^ M
  let Zw : ℝ := carrierGeomZ l (z * Real.exp lam) ^ t *
    (1 + z * Real.exp lam) ^ R * (1 + z * Real.exp lam) ^ M
  have hZz : 0 < Zz := mul_pos (mul_pos (pow_pos (carrierGeomZ_pos l hz) t)
    (pow_pos (by linarith) R)) (pow_pos (by linarith) M)
  have hZw : 0 < Zw := mul_pos (mul_pos (pow_pos (carrierGeomZ_pos l hw) t)
    (pow_pos (by linarith) R)) (pow_pos (by linarith) M)
  have hwt (x) : τz.real {x} * Real.exp (lam * Nfin x) = (Zw / Zz) * (τw.real {x} * Efin x) := by
    rw [windowInputTriple_real_singleton l t R M z hz x,
      windowInputTriple_real_singleton l t R M (z * Real.exp lam) hw x]
    change (_ / Zz) * _ = (Zw / Zz) * ((_ / Zw) * _)
    have hc := multiPass_charge_conservation l t x.1 (List.ofFn x.2.1)
    rw [wordBallCount_ofFn] at hc
    set Qtot : ℕ := ∑ s : Fin t, (x.1 s).val + ∑ j : Fin R, (x.2.1 j).toNat +
      ∑ k : Fin M, (x.2.2 k).toNat
    have hexp_eq : (z * Real.exp lam) ^ Qtot * Efin x = z ^ Qtot * Real.exp (lam * Nfin x) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; dsimp only [Nfin]
      have hcast : (Qtot : ℝ) =
          (∑ s : Fin t, ((multiPass l t x.1 (List.ofFn x.2.1)).1 s).val : ℕ) +
          (wordBallCount (multiPass l t x.1 (List.ofFn x.2.1)).2 : ℝ) +
          (∑ k : Fin M, (x.2.2 k).toNat : ℕ) := by exact_mod_cast (by omega : Qtot = _)
      rw [hcast, Nat.cast_sum]; ring
    field_simp [hZz.ne', hZw.ne']; linarith [hexp_eq]
  have h1 : (∫ q, (windowTransferred l t R q.2 q.1 : ℝ) *
      Real.exp (lam * (windowTransferred l t R q.2 q.1 : ℝ)) ∂μz) =
      (Zw / Zz) * ∫ x, Nfin x * Efin x ∂τw := by
    simp_rw [hN]; rw [hpush_z (fun x ↦ Nfin x * Real.exp (lam * Nfin x)),
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [smul_eq_mul]; linear_combination Nfin x * hwt x
  have h2 : (∫ q, Real.exp (lam * (windowTransferred l t R q.2 q.1 : ℝ)) ∂μz) =
      (Zw / Zz) * ∫ x, Efin x ∂τw := by
    simp_rw [hN]; rw [hpush_z (fun x ↦ Real.exp (lam * Nfin x)),
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [smul_eq_mul]; exact hwt x
  have h3 : (∫ q, (windowTransferred l t R q.2 q.1 : ℝ) * E q ∂μw) = ∫ x, Nfin x * Efin x ∂τw := by
    simp_rw [hN, hE]; exact hpush_w (fun x ↦ Nfin x * Efin x)
  have h4 : (∫ q, E q ∂μw) = ∫ x, Efin x ∂τw := by simp_rw [hE]; exact hpush_w Efin
  rw [h1, h2, h3, h4, mul_div_mul_left _ _ (div_pos hZw hZz).ne']

/-- Exact finite-window causal decoupling of $e^{-\lambda (Q^R_0 + Q^L_t)}$ from $N_t$ in the
$(\beta - \lambda)$ stationary state ($z' = z e^\lambda$). -/
theorem tilted_decoupling_windowTransferred (l t R M : ℕ) (z : ℝ) (hz : 0 ≤ z) (lam : ℝ) :
    let hw : 0 ≤ z * Real.exp lam := mul_nonneg hz (Real.exp_nonneg lam)
    let μ := (bernoulliHomMeasure ℤ (fugacityToProb (z * Real.exp lam) hw)).prod
      (carrierGeomMeasurePow l t (z * Real.exp lam) hw)
    let E : (ℤ → Bool) × (Fin t → Fin (l + 1)) → ℝ := fun q ↦
      Real.exp (-lam * ((windowRightCharge M q.1 : ℝ) + (windowLeftChargeAfter l t R q.2 q.1 : ℝ)))
    (∫ q, (windowTransferred l t R q.2 q.1 : ℝ) * E q ∂μ) / (∫ q, E q ∂μ) =
      ∫ q, (windowTransferred l t R q.2 q.1 : ℝ) ∂μ ∧
    ∫ q, (windowTransferred l t R q.2 q.1 : ℝ) ∂μ =
      (t : ℝ) * carrierMeanCurrent l (z * Real.exp lam) := by
  intro hw μ E
  set p := fugacityToProb (z * Real.exp lam) hw
  set ν := carrierGeomMeasurePow l t (z * Real.exp lam) hw
  set βR := bernoulliHomMeasure (Fin R) p; set βM := bernoulliHomMeasure (Fin M) p
  let ev := Equiv.prodAssoc (Fin t → Fin (l + 1)) (Fin R → Bool) (Fin M → Bool)
  have hassoc1 : MeasurePreserving ev.symm (ν.prod (βR.prod βM)) ((ν.prod βR).prod βM) := by
    refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun ⟨⟨a, b⟩, c⟩ ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show ev.symm ⁻¹' {((a, b), c)} = {(a, (b, c))} by ext ⟨_, _, _⟩; simp [ev, and_assoc]]
    simp only [← Set.singleton_prod_singleton, Measure.prod_prod, mul_assoc]
  have hassoc2 : MeasurePreserving ev ((ν.prod βR).prod βM) (ν.prod (βR.prod βM)) := by
    refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun ⟨a, b, c⟩ ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show ev ⁻¹' {(a, (b, c))} = {((a, b), c)} by ext ⟨⟨_, _⟩, _⟩; simp [ev, and_assoc]]
    simp only [← Set.singleton_prod_singleton, Measure.prod_prod, mul_assoc]
  have hpass := hassoc2.comp (((measurePreserving_finWordPass l t R (z * Real.exp lam) hw).prod
    (MeasurePreserving.id βM)).comp
    (hassoc1.comp (measurePreserving_windowInputTriple l t R M (z * Real.exp lam) hw)))
  let Φ : (ℤ → Bool) × (Fin t → Fin (l + 1)) →
      (Fin t → Fin (l + 1)) × ((Fin R → Bool) × (Fin M → Bool)) :=
    fun q ↦ (windowCarrierLoads l t R q.2 q.1,
      (fun j : Fin R ↦ (finWordPass l t R (q.2, fun i ↦ q.1 (-(R : ℤ) + i.val))).2 j,
        fun k : Fin M ↦ q.1 k.val))
  have hΦ : Φ = ev ∘ Prod.map (finWordPass l t R) id ∘ ev.symm ∘
      fun q : (ℤ → Bool) × (Fin t → Fin (l + 1)) ↦
        (q.2, (fun j : Fin R ↦ q.1 (-(R : ℤ) + j.val), fun k : Fin M ↦ q.1 k.val)) := by
    ext q : 1; exact Prod.ext (finWordPass_eq_multiPass l t R q.2 q.1).1.symm rfl
  have hpair : HasLaw Φ (ν.prod (βR.prod βM)) μ := hΦ ▸ hpass.hasLaw
  let g₁ : (Fin t → Fin (l + 1)) → ℝ := fun cs ↦ ∑ s : Fin t, ((cs s).val : ℝ)
  let g₂ : (Fin R → Bool) × (Fin M → Bool) → ℝ := fun uv ↦
    Real.exp (-lam * ((∑ k : Fin M, (uv.2 k).toNat : ℕ) + (wordBallCount (List.ofFn uv.1) : ℝ)))
  have hN_eq (q) : (windowTransferred l t R q.2 q.1 : ℝ) = g₁ (Φ q).1 := by
    simp [windowTransferred_def, g₁, Φ]
  have hE_eq (q) : E q = g₂ (Φ q).2 := by
    dsimp only [E, g₂, Φ]
    rw [windowRightCharge_def, windowLeftChargeAfter_def,
      (finWordPass_eq_multiPass l t R q.2 q.1).2]
  have hnum : ∫ q, (windowTransferred l t R q.2 q.1 : ℝ) * E q ∂μ =
      (∫ cs, g₁ cs ∂ν) * (∫ uv, g₂ uv ∂(βR.prod βM)) := by
    have hfn : (∫ q, (windowTransferred l t R q.2 q.1 : ℝ) * E q ∂μ) =
        ∫ q, g₁ (Φ q).1 * g₂ (Φ q).2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; rw [hN_eq q, hE_eq q])
    rw [hfn, ← integral_map (f := fun p ↦ g₁ p.1 * g₂ p.2) hpair.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, hpair.map_eq, integral_prod_mul]
  have hden : ∫ q, E q ∂μ = ∫ uv, g₂ uv ∂(βR.prod βM) := by
    rw [integral_congr_ae (ae_of_all _ hE_eq), ← integral_map (f := fun p ↦ g₂ p.2)
      hpair.aemeasurable (measurable_of_countable _).aestronglyMeasurable, hpair.map_eq,
      integral_fun_snd, probReal_univ, one_smul]
  have hN_int : ∫ q, (windowTransferred l t R q.2 q.1 : ℝ) ∂μ = ∫ cs, g₁ cs ∂ν := by
    rw [integral_congr_ae (ae_of_all _ hN_eq), ← integral_map (f := fun p ↦ g₁ p.1)
      hpair.aemeasurable (measurable_of_countable _).aestronglyMeasurable, hpair.map_eq,
      integral_fun_fst, probReal_univ, one_smul]
  have hg₂_pos : 0 < ∫ uv, g₂ uv ∂(βR.prod βM) :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) Integrable.of_finite).mpr
      (by rw [show Function.support g₂ = univ from eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne']
          simp)
  refine ⟨by rw [hnum, hden, hN_int, mul_div_cancel_right₀ _ hg₂_pos.ne'], ?_⟩
  rw [hN_int]; dsimp only [g₁]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hcoord (s : Fin t) :
      ∫ cs, ((cs s).val : ℝ) ∂ν = carrierMeanCurrent l (z * Real.exp lam) := by
    have hev : MeasurePreserving (Function.eval s) ν
        (carrierGeomMeasure l (z * Real.exp lam) hw) := by
      dsimp only [ν]; rw [carrierGeomMeasurePow_def]; exact measurePreserving_eval _ s
    rw [← integral_map (f := fun k : Fin (l + 1) ↦ (k.val : ℝ)) hev.measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, hev.map_eq,
      integral_carrierGeomMeasure_eq_carrierMeanCurrent]
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma hasDerivAt_weightedGeomSum (l : ℕ) (a : Fin (l + 1) → ℝ) (z lam : ℝ) :
    HasDerivAt (fun s ↦ ∑ k : Fin (l + 1), a k * (z * Real.exp s) ^ k.val)
      (∑ k : Fin (l + 1), a k * (k.val : ℝ) * (z * Real.exp lam) ^ k.val) lam := by
  have hfn : (fun s ↦ ∑ k : Fin (l + 1), a k * (z * Real.exp s) ^ k.val) =
      fun s ↦ ∑ k : Fin (l + 1), (a k * z ^ k.val) * Real.exp ((k.val : ℝ) * s) := by
    ext s; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]
  rw [hfn]
  refine (HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (l + 1)))) ↦
    (((hasDerivAt_id lam).const_mul (k.val : ℝ)).exp).const_mul (a k * z ^ k.val)).congr_deriv ?_
  exact Finset.sum_congr rfl fun k _ ↦ by rw [id_eq, mul_one, mul_pow, ← Real.exp_nat_mul]; ring

/-- Flow-equation derivative `HasDerivAt (scgf1T l z) (carrierMeanCurrent l (z * Real.exp lam))`. -/
theorem hasDerivAt_scgf1T (l : ℕ) {z : ℝ} (hz : 0 ≤ z) (lam : ℝ) :
    HasDerivAt (scgf1T l z) (carrierMeanCurrent l (z * Real.exp lam)) lam := by
  have hpos := carrierGeomZ_pos l (mul_nonneg hz (Real.exp_nonneg lam))
  have hdZ : HasDerivAt (fun s ↦ carrierGeomZ l (z * Real.exp s))
      (∑ k : Fin (l + 1), (k.val : ℝ) * (z * Real.exp lam) ^ k.val) lam := by
    simpa [carrierGeomZ_def] using hasDerivAt_weightedGeomSum l (fun _ ↦ 1) z lam
  rw [show scgf1T l z = fun s ↦ Real.log (carrierGeomZ l (z * Real.exp s)) -
    Real.log (carrierGeomZ l z) from funext (scgf1T_def l z), carrierMeanCurrent_def]
  exact (hdZ.log hpos.ne').sub_const _

/-- Exact derivative $\frac{d}{d\lambda} F^{(l)}(\lambda) = \langle j(0)\rangle_{\beta - \lambda}$.
-/
theorem deriv_scgf1T_eq_carrierMeanCurrent (l : ℕ) {z : ℝ} (hz : 0 ≤ z) (lam : ℝ) :
    deriv (scgf1T l z) lam = carrierMeanCurrent l (z * Real.exp lam) :=
  (hasDerivAt_scgf1T l hz lam).deriv

/-- Tilted-ratio derivative identity for every horizon $t \ge 1$. -/
theorem deriv_scgf1T_eq_tilted_ratio (l : ℕ) {t : ℕ} (ht : 1 ≤ t) (z : ℝ) (hz : 0 ≤ z)
    (lam : ℝ) :
    let μ := bernoulliHomMeasure ℤ (fugacityToProb z hz)
    deriv (scgf1T l z) lam =
      (1 / (t : ℝ)) *
        ((∫ ω, (infLineTransferred l t ω : ℝ) *
            Real.exp (lam * (infLineTransferred l t ω : ℝ)) ∂μ) /
          (∫ ω, Real.exp (lam * (infLineTransferred l t ω : ℝ)) ∂μ)) := by
  intro μ
  let X : (ℤ → Bool) → ℝ := fun ω ↦ (infLineTransferred l t ω : ℝ)
  have hdom : integrableExpSet X μ = univ := eq_univ_of_forall fun s ↦ by
    change Integrable (fun ω ↦ Real.exp (s * X ω)) μ
    rw [← mgf_pos_iff, mgf_infLineTransferred]; exact Real.exp_pos _
  have hfn : scgf1T l z = fun s ↦ (1 / (t : ℝ)) * cgf X μ s :=
    funext fun s ↦ (inv_mul_cgf_infLineTransferred l ht z hz s).symm
  rw [hfn, deriv_const_mul_field, deriv_cgf (by simp [hdom] : lam ∈ interior _)]; rfl

/-- Large-time tilted-ratio limit
$\lim_{t \to \infty} \frac{1}{t} \frac{\langle N_t e^{\lambda N_t}\rangle_\beta}{\langle e^{\lambda
N_t}\rangle_\beta} = \frac{d}{d\lambda} F^{(l)}(\lambda)$. -/
theorem tendsto_tilted_ratio_infLineTransferred (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (lam : ℝ) :
    let μ := bernoulliHomMeasure ℤ (fugacityToProb z hz)
    Tendsto (fun t : ℕ ↦ (1 / (t : ℝ)) *
      ((∫ ω, (infLineTransferred l t ω : ℝ) *
          Real.exp (lam * (infLineTransferred l t ω : ℝ)) ∂μ) /
        (∫ ω, Real.exp (lam * (infLineTransferred l t ω : ℝ)) ∂μ)))
      atTop (𝓝 (deriv (scgf1T l z) lam)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ ht ↦
    deriv_scgf1T_eq_tilted_ratio l ht z hz lam)

/-- Stationary flow equation: $(F^{(l)})'(\lambda)$ equals the bond-$0$ current expectation in the
$(\beta - \lambda)$-tilted i.i.d. state ($z' = z e^\lambda$). -/
theorem deriv_scgf1T_eq_tilted_current_expectation (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (lam : ℝ) :
    deriv (scgf1T l z) lam =
      ∫ ω, ((infLineCurrent l 0 ω).val : ℝ) ∂bernoulliHomMeasure ℤ
        (fugacityToProb (z * Real.exp lam) (mul_nonneg hz (Real.exp_nonneg lam))) := by
  rw [deriv_scgf1T_eq_carrierMeanCurrent l hz lam, integral_infLineCurrent_eq_carrierMeanCurrent]

/-- Explicit flow equation $\frac{d}{d\lambda} F^{(l)}(\lambda) = j^{(l)}(z e^\lambda)$ whenever
$z \ge 0$ and $z e^\lambda \ne 1$. -/
theorem deriv_scgf1T_eq_ballCurrent1T (l : ℕ) {z lam : ℝ} (hz : 0 ≤ z)
    (hze : z * Real.exp lam ≠ 1) :
    deriv (scgf1T l z) lam = ballCurrent1T l (z * Real.exp lam) := by
  rw [deriv_scgf1T_eq_carrierMeanCurrent l hz lam,
    carrierMeanCurrent_eq_ballCurrent1T l (mul_nonneg hz (Real.exp_nonneg lam)) hze]

/-- Second derivative of $F^{(l)}$ at $\lambda = 0$ recovers $c_2^{(l)}(z)$ for $z \ge 0$,
$z \ne 1$. -/
theorem iteratedDeriv_two_scgf1T_zero (l : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≠ 1) :
    iteratedDeriv 2 (scgf1T l z) 0 = secondCumulantTM l z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rcases hz.eq_or_lt with rfl | hz_pos
  · rw [show scgf1T l 0 = 0 from funext fun _ ↦ scgf1T_zero_fugacity l _]
    simp [secondCumulantTM_def]
  · have hopen : IsOpen {s : ℝ | z * Real.exp s ≠ 1} :=
      isClosed_singleton.isOpen_compl.preimage (continuous_const.mul Real.continuous_exp)
    have hev : deriv (scgf1T l z) =ᶠ[𝓝 0] fun s ↦ ballCurrentTM l (z * Real.exp s) :=
      Filter.Eventually.mono (hopen.mem_nhds (by simpa using hz1)) fun s hs ↦ by
        rw [deriv_scgf1T_eq_ballCurrent1T l hz hs, ballCurrent1T_def, ← ballCurrentTM_def]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have h1zl : 1 - z ^ (l + 1) ≠ 0 := fun h ↦ hz1 ((pow_left_inj₀ hz zero_le_one
      (Nat.succ_ne_zero l)).mp (by simpa using (sub_eq_zero.mp h).symm))
    have hdiff_j : DifferentiableAt ℝ (ballCurrentTM l) z := by
      rw [show ballCurrentTM l = fun x ↦ x / (1 - x) -
        ((l : ℝ) + 1) * x ^ (l + 1) / (1 - x ^ (l + 1)) from funext (ballCurrentTM_def l)]
      exact (differentiableAt_id.div ((differentiableAt_const 1).sub differentiableAt_id) h1z).sub
        (((differentiableAt_id.pow (l + 1)).const_mul _).div
          ((differentiableAt_const 1).sub (differentiableAt_id.pow (l + 1))) h1zl)
    have hd_j : HasDerivAt (ballCurrentTM l) (deriv (ballCurrentTM l) z) (z * Real.exp 0) := by
      simpa using hdiff_j.hasDerivAt
    have hcomp := hd_j.comp (0 : ℝ) ((Real.hasDerivAt_exp 0).const_mul z)
    refine hev.deriv_eq.trans (hcomp.deriv.trans ?_)
    rw [Real.exp_zero, mul_one, mul_comm, mul_deriv_ballCurrentTM l hz_pos hz1]

/-- Exact scaled variance $(1 / t)\langle N_t^2\rangle^c_\beta = c_2^{(l)}(z)$ for $t \ge 1$ and
$z \ge 0$, $z \ne 1$. -/
theorem inv_mul_cumulant_two_infLineTransferred (l : ℕ) {t : ℕ} (ht : 1 ≤ t) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≠ 1) :
    (1 / (t : ℝ)) * cumulant (fun ω ↦ (infLineTransferred l t ω : ℝ)) 2
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) = secondCumulantTM l z := by
  rw [inv_mul_cumulant_infLineTransferred l ht z hz 2, iteratedDeriv_two_scgf1T_zero l hz hz1]

/-- Numerical benchmark at ball density `p = 0.3` (`z = 3 / 7`) and capacity `l = 10`
(Table 1, line 303; Figure 8, lines 1307--1310). -/
theorem table1_fig8_benchmark_ten_three_sevenths :
    (fugacityToProb (3 / 7 : ℝ) (by norm_num) : ℝ) = 3 / 10 ∧
      |ballCurrent1T 10 (3 / 7 : ℝ) - 7490144 / 10000000| < 1 / 10000000 ∧
      |secondCumulantTM 10 (3 / 7 : ℝ) - 13016578 / 10000000| < 1 / 10000000 :=
  ⟨by rw [fugacityToProb_coe]; norm_num, by rw [ballCurrent1T_def, abs_lt]; norm_num,
    by rw [secondCumulantTM_def, abs_lt]; norm_num⟩

private lemma continuousOn_carrierMeanCurrent (l : ℕ) :
    ContinuousOn (carrierMeanCurrent l) (Ici 0) := by
  rw [show carrierMeanCurrent l = fun w ↦
    (∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val) / ∑ k : Fin (l + 1), w ^ k.val from
    funext fun w ↦ by rw [carrierMeanCurrent_def, carrierGeomZ_def]]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦ by
    rw [← carrierGeomZ_def]; exact (carrierGeomZ_pos l hw).ne'

/-- Flow-equation integral formula $\int_0^\lambda j^{(l)}(z e^{\lambda'})\,d\lambda' =
F^{(l)}(\lambda)$ for $z \ge 0$. -/
theorem integral_ballCurrent1T_eq_scgf1T (l : ℕ) {z : ℝ} (hz : 0 ≤ z) (lam : ℝ) :
    ∫ s in (0 : ℝ)..lam, ballCurrent1T l (z * Real.exp s) = scgf1T l z lam := by
  have hcont : Continuous (fun s : ℝ ↦ carrierMeanCurrent l (z * Real.exp s)) :=
    (continuousOn_carrierMeanCurrent l).comp_continuous (continuous_const.mul Real.continuous_exp)
      fun s ↦ mul_nonneg hz (Real.exp_nonneg s)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_scgf1T l hz s)
    (hcont.intervalIntegrable 0 lam)
  rw [scgf1T_zero_lam, sub_zero] at hint; rw [← hint]
  refine intervalIntegral.integral_congr_ae (ae_iff.mpr ?_)
  refine measure_mono_null (t := {-Real.log z}) (fun s hs ↦ ?_) (measure_singleton _)
  push Not at hs; by_contra hne; apply hs.2
  refine (carrierMeanCurrent_eq_ballCurrent1T l (mul_nonneg hz (Real.exp_nonneg s)) ?_).symm
  intro h1; rcases hz.eq_or_lt with rfl | _
  · simp at h1
  · exact hne (by simpa [Real.log_inv] using congrArg Real.log (eq_inv_of_mul_eq_one_right h1))

/-- Fugacity-variable integral formula $\int_z^{z e^\lambda} \frac{dz'}{z'} j^{(l)}(z') =
F^{(l)}(\lambda)$ for $z > 0$. -/
theorem integral_ballCurrent1T_div_eq_scgf1T (l : ℕ) {z : ℝ} (hz : 0 < z) (lam : ℝ) :
    ∫ w in z..(z * Real.exp lam), ballCurrent1T l w / w = scgf1T l z lam := by
  let g : ℝ → ℝ := fun w ↦ Real.log (carrierGeomZ l w) - Real.log (carrierGeomZ l z)
  have huIcc_pos : ∀ w ∈ uIcc z (z * Real.exp lam), 0 < w := fun w hw ↦
    lt_of_lt_of_le (lt_min hz (mul_pos hz (Real.exp_pos lam))) hw.1
  have hderiv : ∀ w ∈ uIcc z (z * Real.exp lam), HasDerivAt g (carrierMeanCurrent l w / w) w :=
    fun w hw ↦ by
      have hw_pos := huIcc_pos w hw
      have hdZ : HasDerivAt (carrierGeomZ l)
          (∑ k : Fin (l + 1), (k.val : ℝ) * w ^ (k.val - 1)) w := by
        rw [show carrierGeomZ l = fun x ↦ ∑ k : Fin (l + 1), x ^ k.val from
          funext (carrierGeomZ_def l)]
        exact HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_pow k.val w
      have hmul : w * ∑ k : Fin (l + 1), (k.val : ℝ) * w ^ (k.val - 1) =
          ∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases eq_or_ne k.val 0 with hk0 | hk0
        · simp [hk0]
        · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
      refine ((hdZ.log (carrierGeomZ_pos l hw_pos.le).ne').sub_const _).congr_deriv ?_
      rw [carrierMeanCurrent_def, div_div, ← hmul]; field_simp [hw_pos.ne']
  have hcont : ContinuousOn (fun w ↦ carrierMeanCurrent l w / w) (uIcc z (z * Real.exp lam)) :=
    ((continuousOn_carrierMeanCurrent l).mono fun w hw ↦ (huIcc_pos w hw).le).div continuousOn_id
      fun w hw ↦ (huIcc_pos w hw).ne'
  rw [show scgf1T l z lam = g (z * Real.exp lam) - g z by simp [g, scgf1T_def],
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  refine intervalIntegral.integral_congr_ae (ae_iff.mpr ?_)
  refine measure_mono_null (t := {1}) (fun w hw ↦ ?_) (measure_singleton 1)
  push Not at hw; by_contra hw1
  exact hw.2 (by rw [carrierMeanCurrent_eq_ballCurrent1T l
    (huIcc_pos w (uIoc_subset_uIcc hw.1)).le hw1])

/-! ### 3. Legendre--Fenchel Rate Function $G^{(l)}(j)$ and Cramér `HasLDP` -/

/-- Strict monotonicity of $\lambda \mapsto \langle j(0)\rangle_{z e^\lambda}$ on $\mathbb{R}$ for
$l \ge 1$ and $z > 0$. -/
theorem strictMono_carrierMeanCurrent_tilted {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz : 0 < z) :
    StrictMono (fun lam : ℝ ↦ carrierMeanCurrent l (z * Real.exp lam)) := by
  refine strictMono_of_deriv_pos fun lam ↦ ?_
  set w := z * Real.exp lam
  set μ := carrierMeanCurrent l w
  have hw_pos : 0 < w := mul_pos hz (Real.exp_pos lam)
  have hZ_pos := carrierGeomZ_pos l hw_pos.le
  have hdZ : HasDerivAt (fun s ↦ carrierGeomZ l (z * Real.exp s))
      (∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val) lam := by
    simpa [carrierGeomZ_def, w] using hasDerivAt_weightedGeomSum l (fun _ ↦ 1) z lam
  have hdM : HasDerivAt (fun s ↦ ∑ k : Fin (l + 1), (k.val : ℝ) * (z * Real.exp s) ^ k.val)
      (∑ k : Fin (l + 1), (k.val : ℝ) ^ 2 * w ^ k.val) lam := by
    simpa [sq, w] using hasDerivAt_weightedGeomSum l (fun k ↦ (k.val : ℝ)) z lam
  have hM_eq : ∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val = μ * carrierGeomZ l w := by
    dsimp only [μ]; rw [carrierMeanCurrent_def, div_mul_cancel₀ _ hZ_pos.ne']
  have hsq : ∑ k : Fin (l + 1), ((k.val : ℝ) - μ) ^ 2 * w ^ k.val =
      (∑ k : Fin (l + 1), (k.val : ℝ) ^ 2 * w ^ k.val) - μ ^ 2 * carrierGeomZ l w := by
    have ht (k : Fin (l + 1)) : ((k.val : ℝ) - μ) ^ 2 * w ^ k.val =
        (k.val : ℝ) ^ 2 * w ^ k.val - 2 * μ * ((k.val : ℝ) * w ^ k.val) + μ ^ 2 * w ^ k.val := by
      ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← carrierGeomZ_def, hM_eq]; ring
  have hdμ : HasDerivAt (fun s ↦ carrierMeanCurrent l (z * Real.exp s))
      ((∑ k : Fin (l + 1), ((k.val : ℝ) - μ) ^ 2 * w ^ k.val) / carrierGeomZ l w) lam := by
    rw [show (fun s ↦ carrierMeanCurrent l (z * Real.exp s)) =
      fun s ↦ (∑ k : Fin (l + 1), (k.val : ℝ) * (z * Real.exp s) ^ k.val) /
        carrierGeomZ l (z * Real.exp s) from funext fun _ ↦ carrierMeanCurrent_def l _]
    refine (hdM.div hdZ hZ_pos.ne').congr_deriv ?_
    change ((∑ k : Fin (l + 1), (k.val : ℝ) ^ 2 * w ^ k.val) * carrierGeomZ l w -
      (∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val) *
        (∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val)) / carrierGeomZ l w ^ 2 = _
    rw [hsq, hM_eq]; field_simp [hZ_pos.ne']
  rw [hdμ.deriv]
  refine div_pos (Finset.sum_pos' (fun k _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hw_pos.le _)) ?_)
    hZ_pos
  by_cases hμ0 : μ = 0
  · refine ⟨Fin.last l, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero ?_) (pow_pos hw_pos l)⟩
    rw [Fin.val_last, hμ0, sub_zero]; exact Nat.cast_ne_zero.mpr (by omega)
  · exact ⟨0, Finset.mem_univ _, by simpa using sq_pos_of_ne_zero hμ0⟩

private lemma carrierGeomZ_eq_pow_mul_sum_inv (l : ℕ) {w : ℝ} (hw : w ≠ 0) :
    carrierGeomZ l w = w ^ l * (1 + ∑ k : Fin l, w⁻¹ ^ (l - k.val)) ∧
    ∑ k : Fin (l + 1), (k.val : ℝ) * w ^ k.val =
      w ^ l * ((l : ℝ) + ∑ k : Fin l, (k.val : ℝ) * w⁻¹ ^ (l - k.val)) := by
  have hpow (k : Fin l) : w ^ k.val = w ^ l * w⁻¹ ^ (l - k.val) := by
    rw [inv_pow, show w ^ l = w ^ k.val * w ^ (l - k.val) by
      rw [← pow_add, Nat.add_sub_cancel' k.isLt.le], mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hw), mul_one]
  refine ⟨?_, ?_⟩
  · rw [carrierGeomZ_def, Fin.sum_univ_castSucc, add_comm, mul_add, mul_one, Finset.mul_sum]
    simp only [Fin.val_last, Fin.val_castSucc]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ hpow k
  · rw [Fin.sum_univ_castSucc, add_comm, mul_add, Finset.mul_sum]
    simp only [Fin.val_last, Fin.val_castSucc, mul_comm (w ^ l) (l : ℝ)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hpow k]; ring

/-- Asymptotic limits $\lim_{\lambda \to -\infty} \langle j(0)\rangle_{z e^\lambda} = 0$ and
$\lim_{\lambda \to +\infty} \langle j(0)\rangle_{z e^\lambda} = l$ for $z > 0$. -/
theorem tendsto_carrierMeanCurrent_tilted_limits (l : ℕ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun lam : ℝ ↦ carrierMeanCurrent l (z * Real.exp lam)) atBot (𝓝 0) ∧
    Tendsto (fun lam : ℝ ↦ carrierMeanCurrent l (z * Real.exp lam)) atTop (𝓝 (l : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hw : Tendsto (fun lam : ℝ ↦ z * Real.exp lam) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.const_mul z
    have hwithin : Tendsto (fun lam : ℝ ↦ z * Real.exp lam) atBot (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hw, Eventually.of_forall fun s ↦ mul_nonneg hz.le (Real.exp_nonneg s)⟩
    have hcomp := ((continuousOn_carrierMeanCurrent l 0 self_mem_Ici).tendsto).comp hwithin
    simpa [Function.comp_def, carrierMeanCurrent_zero_fugacity] using hcomp
  · have hinv : Tendsto (fun lam : ℝ ↦ (z * Real.exp lam)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Tendsto.pos_mul_atTop hz tendsto_const_nhds Real.tendsto_exp_atTop)
    let g : ℝ → ℝ := fun u ↦ ((l : ℝ) + ∑ k : Fin l, (k.val : ℝ) * u ^ (l - k.val)) /
      (1 + ∑ k : Fin l, u ^ (l - k.val))
    have hg0 : g 0 = (l : ℝ) := by simp [g, zero_pow (Nat.sub_ne_zero_of_lt (Fin.isLt _))]
    have hg_cont : ContinuousAt g 0 := ContinuousAt.div (by fun_prop) (by fun_prop)
      (by simp [zero_pow (Nat.sub_ne_zero_of_lt (Fin.isLt _))])
    refine (hg0 ▸ hg_cont.tendsto.comp hinv).congr fun lam ↦ ?_
    obtain ⟨hden, hnum⟩ := carrierGeomZ_eq_pow_mul_sum_inv l (mul_pos hz (Real.exp_pos lam)).ne'
    dsimp only [g, Function.comp_apply]
    rw [carrierMeanCurrent_def, hnum, hden,
      mul_div_mul_left _ _ (pow_ne_zero l (mul_pos hz (Real.exp_pos lam)).ne')]

/-- Bijection of $\lambda \mapsto \langle j(0)\rangle_{z e^\lambda}$ from $\mathbb{R}$ onto $(0, l)$
for $l \ge 1$ and $z > 0$. -/
theorem bijOn_carrierMeanCurrent_tilted {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz : 0 < z) :
    BijOn (fun lam : ℝ ↦ carrierMeanCurrent l (z * Real.exp lam)) univ (Ioo 0 (l : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ carrierMeanCurrent l (z * Real.exp lam)) :=
    (continuousOn_carrierMeanCurrent l).comp_continuous (continuous_const.mul Real.continuous_exp)
      fun s ↦ mul_nonneg hz.le (Real.exp_nonneg s)
  obtain ⟨hbot, htop⟩ := tendsto_carrierMeanCurrent_tilted_limits l hz
  refine ⟨fun lam _ ↦ ?_, (strictMono_carrierMeanCurrent_tilted hl hz).injective.injOn, ?_⟩
  · dsimp only
    set w := z * Real.exp lam
    have hw : 0 < w := mul_pos hz (Real.exp_pos lam)
    have hZ := carrierGeomZ_pos l hw.le
    refine ⟨div_pos (Finset.sum_pos' (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw.le _))
      ⟨⟨1, Nat.succ_lt_succ hl⟩, Finset.mem_univ _, by simpa using hw⟩) hZ, ?_⟩
    rw [carrierMeanCurrent_def, div_lt_iff₀ hZ, carrierGeomZ_def, Finset.mul_sum]
    exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) (pow_nonneg hw.le _))
      ⟨0, Finset.mem_univ 0, by
        simp only [Fin.val_zero, Nat.cast_zero, pow_zero, mul_one]
        exact Nat.cast_pos.mpr hl⟩
  · exact isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp) hcont.continuousOn
      hbot htop

/-- Existence and uniqueness of the saddle-point tilt $\lambda \in \mathbb{R}$ solving
$\langle j(0)\rangle_{z e^\lambda} = j$ for $l \ge 1$, $z > 0$, and $j \in (0, l)$. -/
theorem existsUnique_tiltedLambda1T {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz : 0 < z) {j : ℝ}
    (hj : j ∈ Ioo 0 (l : ℝ)) :
    ∃! lam : ℝ, carrierMeanCurrent l (z * Real.exp lam) = j := by
  obtain ⟨lam, _, hlam⟩ := (bijOn_carrierMeanCurrent_tilted hl hz).surjOn hj
  exact ⟨lam, hlam, fun s hs ↦ (strictMono_carrierMeanCurrent_tilted hl hz).injective
    (hs.trans hlam.symm)⟩

/-- Inverse tilt function $\lambda(j)$ solving $(F^{(l)})'(\lambda(j)) = j$ on $(0, l)$, returning
$0$ outside the domain. -/
noncomputable def tiltedLambda1T (l : ℕ) (z j : ℝ) : ℝ :=
  if h : 1 ≤ l ∧ 0 < z ∧ j ∈ Ioo 0 (l : ℝ) then
    (existsUnique_tiltedLambda1T h.1 h.2.1 h.2.2).choose
  else 0
/-- Definitional equality for `BoxBallSystem.tiltedLambda1T`. -/
lemma tiltedLambda1T_def (l : ℕ) (z j : ℝ) :
    tiltedLambda1T l z j =
      if h : 1 ≤ l ∧ 0 < z ∧ j ∈ Ioo 0 (l : ℝ) then
        (existsUnique_tiltedLambda1T h.1 h.2.1 h.2.2).choose
      else 0 := by rfl

/-- Saddle-point equation $\langle j(0)\rangle_{z e^{\lambda(j)}} = j$, derivative identity
$(F^{(l)})'(\lambda(j)) = j$, and uniqueness for $l \ge 1$, $z > 0$, and $j \in (0, l)$. -/
theorem tiltedLambda1T_spec {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz : 0 < z) {j : ℝ}
    (hj : j ∈ Ioo 0 (l : ℝ)) :
    carrierMeanCurrent l (z * Real.exp (tiltedLambda1T l z j)) = j ∧
      deriv (scgf1T l z) (tiltedLambda1T l z j) = j ∧
      ∀ lam, carrierMeanCurrent l (z * Real.exp lam) = j → lam = tiltedLambda1T l z j := by
  have h1 : carrierMeanCurrent l (z * Real.exp (tiltedLambda1T l z j)) = j := by
    simp only [tiltedLambda1T_def, hl, hz, hj, and_self, ↓reduceDIte]
    exact (existsUnique_tiltedLambda1T hl hz hj).choose_spec.1
  refine ⟨h1, by rw [deriv_scgf1T_eq_carrierMeanCurrent l hz.le, h1], fun lam hlam ↦ ?_⟩
  simp only [tiltedLambda1T_def, hl, hz, hj, and_self, ↓reduceDIte]
  exact (existsUnique_tiltedLambda1T hl hz hj).choose_spec.2 lam hlam

/-- Large-deviation rate function $G^{(l)}(j) = \sup_{\lambda \in \mathbb{R}} (j \lambda -
F^{(l)}(\lambda))$ of the capacity-$l$ BBS. -/
noncomputable def rateFun1T (l : ℕ) (z j : ℝ) : ℝ :=
  ⨆ lam : ℝ, (j * lam - scgf1T l z lam)
/-- Definitional equality for `BoxBallSystem.rateFun1T`. -/
lemma rateFun1T_def (l : ℕ) (z j : ℝ) :
    rateFun1T l z j = ⨆ lam : ℝ, (j * lam - scgf1T l z lam) := by rfl

private lemma legendre_term_le_bound (l : ℕ) {z : ℝ} (hz : 0 < z) {j : ℝ}
    (hj : j ∈ Icc 0 (l : ℝ)) (lam : ℝ) :
    j * lam - scgf1T l z lam ≤ Real.log (carrierGeomZ l z) - j * Real.log z := by
  set w := z * Real.exp lam
  have hw_pos : 0 < w := mul_pos hz (Real.exp_pos lam)
  have h0 : 0 ≤ Real.log (carrierGeomZ l w) := Real.log_nonneg (by
    rw [carrierGeomZ_def]
    simpa using Finset.single_le_sum (fun k _ ↦ pow_nonneg hw_pos.le k.val)
      (Finset.mem_univ (0 : Fin (l + 1))))
  have hL : (l : ℝ) * Real.log w ≤ Real.log (carrierGeomZ l w) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hw_pos l) (by
      rw [carrierGeomZ_def]
      simpa using Finset.single_le_sum (fun k _ ↦ pow_nonneg hw_pos.le k.val)
        (Finset.mem_univ (Fin.last l)))
  have hjw : j * Real.log w ≤ Real.log (carrierGeomZ l w) := by
    rcases le_total (Real.log w) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hj.1 h).trans h0
    · exact (mul_le_mul_of_nonneg_right hj.2 h).trans hL
  have hlogw : Real.log w = Real.log z + lam := by
    dsimp only [w]; rw [Real.log_mul hz.ne' (Real.exp_pos lam).ne', Real.log_exp]
  rw [scgf1T_def]; rw [hlogw] at hjw; linarith

private lemma bddAbove_legendre_range (l : ℕ) {z : ℝ} (hz : 0 < z) {j : ℝ}
    (hj : j ∈ Icc 0 (l : ℝ)) :
    BddAbove (range fun lam : ℝ ↦ j * lam - scgf1T l z lam) :=
  ⟨Real.log (carrierGeomZ l z) - j * Real.log z,
    forall_mem_range.mpr (legendre_term_le_bound l hz hj)⟩

/-- Saddle-point evaluation $G^{(l)}(j) = j \lambda(j) - F^{(l)}(\lambda(j))$ for $l \ge 1$,
$z > 0$, and $j \in (0, l)$. -/
theorem rateFun1T_eq_legendre {l : ℕ} (hl : 1 ≤ l) {z : ℝ} (hz : 0 < z) {j : ℝ}
    (hj : j ∈ Ioo 0 (l : ℝ)) :
    rateFun1T l z j =
      j * tiltedLambda1T l z j - scgf1T l z (tiltedLambda1T l z j) := by
  let lamStar := tiltedLambda1T l z j
  let φ : ℝ → ℝ := fun s ↦ j * s - scgf1T l z s
  have hdφ (s : ℝ) : HasDerivAt φ (j - carrierMeanCurrent l (z * Real.exp s)) s :=
    (((hasDerivAt_id s).const_mul j).congr_deriv (mul_one j)).fun_sub (hasDerivAt_scgf1T l hz.le s)
  have hdiff : Differentiable ℝ φ := fun s ↦ (hdφ s).differentiableAt
  have hspec := (tiltedLambda1T_spec hl hz hj).1
  have hmono := strictMono_carrierMeanCurrent_tilted hl hz
  rw [rateFun1T_def]
  refine le_antisymm (ciSup_le fun lam ↦ ?_)
    (le_ciSup (bddAbove_legendre_range l hz (Ioo_subset_Icc_self hj)) lamStar)
  rcases lt_trichotomy lam lamStar with hlt | rfl | hgt
  · obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope φ hlt hdiff.continuous.continuousOn
      hdiff.differentiableOn
    have hpos : 0 < deriv φ c := by rw [(hdφ c).deriv, sub_pos, ← hspec]; exact hmono hc.2
    have hslope := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp (hcmvt ▸ hpos)
    dsimp only [φ, lamStar] at hslope; linarith
  · exact le_rfl
  · obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope φ hgt hdiff.continuous.continuousOn
      hdiff.differentiableOn
    have hneg : deriv φ c < 0 := by rw [(hdφ c).deriv, sub_neg, ← hspec]; exact hmono hc.1
    have hslope := (div_neg_iff.mp (hcmvt ▸ hneg)).resolve_left
      fun h ↦ not_lt_of_ge h.2.le (sub_pos.mpr hgt)
    dsimp only [φ, lamStar] at hslope; linarith [hslope.1]

/-- Exact agreement of `rateFun1T l z` with `TauCeti.fenchelConjugate` on $[0, l]$ (hence on
$(0, l)$). -/
theorem fenchelConjugate_scgf1T_eq_rateFun1T (l : ℕ) {z : ℝ} (hz : 0 < z) {j : ℝ}
    (hj : j ∈ Icc 0 (l : ℝ)) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun lam ↦ (scgf1T l z lam : EReal)) j =
      (rateFun1T l z j : EReal) := by
  rw [TauCeti.fenchelConjugate_apply, rateFun1T_def]
  let g : ℝ → EReal := fun lam ↦ ((j * lam - scgf1T l z lam : ℝ) : EReal)
  have hterm (lam : ℝ) :
      ((LinearMap.mul ℝ ℝ lam j : EReal) - (scgf1T l z lam : EReal)) = g lam := by
    dsimp only [g]; rw [LinearMap.mul_apply', mul_comm, ← EReal.coe_sub]
  simp_rw [hterm]
  refine le_antisymm (iSup_le fun lam ↦ EReal.coe_le_coe_iff.mpr
    (le_ciSup (bddAbove_legendre_range l hz hj) lam)) (le_of_forall_lt fun w hw ↦ ?_)
  cases w with
  | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup g 0)
  | top => exact (not_top_lt hw).elim
  | coe r =>
    obtain ⟨lam, hlam⟩ := (lt_ciSup_iff (bddAbove_legendre_range l hz hj)).mp
      (EReal.coe_lt_coe_iff.mp hw)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlam) (le_iSup g lam)

/-- Boundary value $G^{(l)}(0) = \ln Z_l(z)$ for all $z > 0$. -/
theorem rateFun1T_zero_eq_log_carrierGeomZ (l : ℕ) {z : ℝ} (hz : 0 < z) :
    rateFun1T l z 0 = Real.log (carrierGeomZ l z) := by
  have hj0 : (0 : ℝ) ∈ Icc 0 (l : ℝ) := ⟨le_rfl, Nat.cast_nonneg l⟩
  rw [rateFun1T_def]
  refine le_antisymm (ciSup_le fun lam ↦ by simpa using legendre_term_le_bound l hz hj0 lam)
    (le_of_forall_lt fun b hb ↦ ?_)
  have hw : Tendsto (fun lam : ℝ ↦ z * Real.exp lam) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul z
  have hcZ : Continuous (carrierGeomZ l) := by
    rw [show carrierGeomZ l = fun x ↦ ∑ k : Fin (l + 1), x ^ k.val from funext (carrierGeomZ_def l)]
    fun_prop
  have hZ0 : carrierGeomZ l 0 = 1 := by rw [carrierGeomZ_def, Fin.sum_univ_succ]; simp
  have hlim : Tendsto (fun lam : ℝ ↦ (0 : ℝ) * lam - scgf1T l z lam) atBot
      (𝓝 (Real.log (carrierGeomZ l z))) := by
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp
      (hZ0 ▸ (hcZ.tendsto 0).comp hw)).sub_const (Real.log (carrierGeomZ l z))
    simpa [scgf1T_def] using hlog.neg
  obtain ⟨lam, hlam⟩ := (hlim.eventually (Ioi_mem_nhds hb)).exists
  exact lt_of_lt_of_le hlam (le_ciSup (bddAbove_legendre_range l hz hj0) lam)

/-- Closed-form boundary value $G^{(l)}(0) = \ln\bigl(\frac{1 - z^{l+1}}{1 - z}\bigr)$ for $z > 0$,
$z \ne 1$. -/
theorem rateFun1T_zero (l : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    rateFun1T l z 0 = Real.log ((1 - z ^ (l + 1)) / (1 - z)) := by
  rw [rateFun1T_zero_eq_log_carrierGeomZ l hz, carrierGeomZ_eq_partitionZ, partitionZ_eq l hz1]

/-- Boundary value $G^{(l)}(l) = G^{(l)}(0) - l \ln z$ for all $z > 0$. -/
theorem rateFun1T_cap (l : ℕ) {z : ℝ} (hz : 0 < z) :
    rateFun1T l z (l : ℝ) = rateFun1T l z 0 - (l : ℝ) * Real.log z := by
  have hjL : (l : ℝ) ∈ Icc 0 (l : ℝ) := ⟨Nat.cast_nonneg l, le_rfl⟩
  rw [rateFun1T_zero_eq_log_carrierGeomZ l hz, rateFun1T_def]
  refine le_antisymm (ciSup_le fun lam ↦ legendre_term_le_bound l hz hjL lam)
    (le_of_forall_lt fun b hb ↦ ?_)
  have hinv : Tendsto (fun lam : ℝ ↦ (z * Real.exp lam)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Tendsto.pos_mul_atTop hz tendsto_const_nhds Real.tendsto_exp_atTop)
  let q : ℝ → ℝ := fun u ↦ 1 + ∑ k : Fin l, u ^ (l - k.val)
  have hrew (lam : ℝ) : (l : ℝ) * lam - scgf1T l z lam =
      Real.log (carrierGeomZ l z) - (l : ℝ) * Real.log z - Real.log (q (z * Real.exp lam)⁻¹) := by
    set w := z * Real.exp lam
    have hw_pos : 0 < w := mul_pos hz (Real.exp_pos lam)
    have hsum_nn : 0 ≤ ∑ k : Fin l, w⁻¹ ^ (l - k.val) :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr hw_pos.le) _
    dsimp only [q]
    rw [scgf1T_def, (carrierGeomZ_eq_pow_mul_sum_inv l hw_pos.ne').1,
      Real.log_mul (pow_pos hw_pos l).ne' (by linarith), Real.log_pow,
      show w = z * Real.exp lam from rfl, Real.log_mul hz.ne' (Real.exp_pos lam).ne', Real.log_exp]
    ring
  have hq0 : q 0 = 1 := by simp [q, zero_pow (Nat.sub_ne_zero_of_lt (Fin.isLt _))]
  have hq_cont : Continuous q := by fun_prop
  have hlog0 : Tendsto (fun lam : ℝ ↦ Real.log (q (z * Real.exp lam)⁻¹)) atTop (𝓝 0) :=
    Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto.comp
      (hq0 ▸ (hq_cont.tendsto 0).comp hinv)
  have hlim : Tendsto (fun lam : ℝ ↦ (l : ℝ) * lam - scgf1T l z lam) atTop
      (𝓝 (Real.log (carrierGeomZ l z) - (l : ℝ) * Real.log z)) :=
    Tendsto.congr (fun lam ↦ (hrew lam).symm) (by simpa using tendsto_const_nhds.sub hlog0)
  obtain ⟨lam, hlam⟩ := (hlim.eventually (Ioi_mem_nhds hb)).exists
  exact lt_of_lt_of_le hlam (le_ciSup (bddAbove_legendre_range l hz hjL) lam)

/-- Convexity of `rateFun1T l z` on $[0, l]$ for $z > 0$. -/
theorem convexOn_rateFun1T (l : ℕ) {z : ℝ} (hz : 0 < z) :
    ConvexOn ℝ (Icc 0 (l : ℝ)) (rateFun1T l z) := by
  refine ⟨convex_Icc 0 (l : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, rateFun1T_def]
  refine ciSup_le fun lam ↦ ?_
  have h1 : x * lam - scgf1T l z lam ≤ rateFun1T l z x :=
    rateFun1T_def l z x ▸ le_ciSup (bddAbove_legendre_range l hz hx) lam
  have h2 : y * lam - scgf1T l z lam ≤ rateFun1T l z y :=
    rateFun1T_def l z y ▸ le_ciSup (bddAbove_legendre_range l hz hy) lam
  have hlin : (a * x + b * y) * lam - scgf1T l z lam =
      a * (x * lam - scgf1T l z lam) + b * (y * lam - scgf1T l z lam) := by
    linear_combination scgf1T l z lam * hab
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Nonnegativity $G^{(l)}(j) \ge 0$ for $z > 0$ and $j \in [0, l]$. -/
theorem rateFun1T_nonneg (l : ℕ) {z : ℝ} (hz : 0 < z) {j : ℝ} (hj : j ∈ Icc 0 (l : ℝ)) :
    0 ≤ rateFun1T l z j := by
  rw [rateFun1T_def]; simpa using le_ciSup (bddAbove_legendre_range l hz hj) (0 : ℝ)

/-- Agreement of the Cramér rate function of $\pi_z$ with `ENNReal.ofReal (rateFun1T l z j)` on
$[0, l]$. -/
theorem cramerRate_carrierGeomMeasure_eq_of_mem_Icc (l : ℕ) {z : ℝ} (hz : 0 < z) {j : ℝ}
    (hj : j ∈ Icc 0 (l : ℝ)) :
    cramerRate (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz.le) j =
      ENNReal.ofReal (rateFun1T l z j) := by
  rw [cramerRate_def, integrableExpSet_carrierGeomMeasure, image_univ]
  have hterm (lam : ℝ) : ENNReal.ofReal (lam * j -
      cgf (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz.le) lam) =
      ENNReal.ofReal (j * lam - scgf1T l z lam) := by rw [cgf_carrierGeomMeasure, mul_comm]
  simp_rw [hterm]
  refine le_antisymm (iSup_le fun lam ↦ ENNReal.ofReal_le_ofReal
    (le_ciSup (bddAbove_legendre_range l hz hj) lam)) (le_of_forall_lt fun b hb ↦ ?_)
  lift b to ℝ≥0 using ne_top_of_lt hb
  have hbR : (b : ℝ) < rateFun1T l z j := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.coe_nonneg).mp
    (by simpa [ENNReal.ofReal_coe_nnreal] using hb)
  obtain ⟨lam, hlam⟩ := (lt_ciSup_iff (bddAbove_legendre_range l hz hj)).mp hbR
  exact lt_of_lt_of_le (by simpa [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.coe_nonneg).mpr hlam)
    (le_iSup (fun s ↦ ENNReal.ofReal (j * s - scgf1T l z s)) lam)

/-- Unique minimum $0$ of $G^{(l)}(j)$ on $[0, l]$ at $j = (F^{(l)})'(0)$ for all $z > 0$. -/
theorem rateFun1T_deriv_zero_iff (l : ℕ) {z : ℝ} (hz : 0 < z) :
    rateFun1T l z (deriv (scgf1T l z) 0) = 0 ∧
      ∀ {j : ℝ}, j ∈ Icc 0 (l : ℝ) → (rateFun1T l z j = 0 ↔ j = deriv (scgf1T l z) 0) := by
  have hd0 : deriv (scgf1T l z) 0 = carrierMeanCurrent l z := by
    rw [deriv_scgf1T_eq_carrierMeanCurrent l hz.le 0, Real.exp_zero, mul_one]
  have h0_mem : 0 ∈ interior (integrableExpSet (fun k : Fin (l + 1) ↦ (k.val : ℝ))
      (carrierGeomMeasure l z hz.le)) := by simp
  have hiff : ∀ {j : ℝ}, j ∈ Icc 0 (l : ℝ) → (rateFun1T l z j = 0 ↔ j = deriv (scgf1T l z) 0) :=
    fun {j} hj ↦ by
      have hcramer := cramerRate_eq_zero_iff h0_mem (x := j)
      rw [cramerRate_carrierGeomMeasure_eq_of_mem_Icc l hz hj, ENNReal.ofReal_eq_zero,
        integral_carrierGeomMeasure_eq_carrierMeanCurrent, ← hd0] at hcramer
      exact ⟨fun h ↦ hcramer.mp h.le,
        fun h ↦ le_antisymm (hcramer.mpr h) (rateFun1T_nonneg l hz hj)⟩
  have hmem : deriv (scgf1T l z) 0 ∈ Icc 0 (l : ℝ) := by
    rw [hd0, carrierMeanCurrent_def]; have hZ := carrierGeomZ_pos l hz.le
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hz.le _)) hZ.le, (div_le_iff₀ hZ).mpr ?_⟩
    rw [carrierGeomZ_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) (pow_nonneg hz.le _)
  exact ⟨(hiff hmem).mpr rfl, hiff⟩

/-- Unique minimum $0$ of $G^{(l)}(j)$ on $[0, l]$ at $j = j^{(l)}(z)$ for $z > 0$, $z \ne 1$. -/
theorem rateFun1T_eq_zero_iff (l : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) {j : ℝ}
    (hj : j ∈ Icc 0 (l : ℝ)) : rateFun1T l z j = 0 ↔ j = ballCurrent1T l z := by
  rw [(rateFun1T_deriv_zero_iff l hz).2 hj, deriv_scgf1T_eq_carrierMeanCurrent l hz.le 0,
    Real.exp_zero, mul_one, carrierMeanCurrent_eq_ballCurrent1T l hz.le hz1]

/-- Good-rate-function property and `cramerRate id` pushforward identity for $\pi_z$. -/
theorem isGoodRateFunction_carrierGeomMeasure (l : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    IsGoodRateFunction (cramerRate (fun k : Fin (l + 1) ↦ (k.val : ℝ))
      (carrierGeomMeasure l z hz)) ∧
    cramerRate id ((carrierGeomMeasure l z hz).map (fun k : Fin (l + 1) ↦ (k.val : ℝ))) =
      cramerRate (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz) :=
  ⟨isGoodRateFunction_cramerRate (by simp),
    cramerRate_id_map (measurable_of_countable _).aemeasurable⟩

/-- **Large deviation principle (`HasLDP`)** for the empirical transferred ball current
$\frac{1}{t} N_t$ under the stationary Bernoulli measure. -/
theorem hasLDP_infLineTransferred (l : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (bernoulliHomMeasure ℤ (fugacityToProb z hz)).map
        (fun ω ↦ ((n + 1 : ℝ))⁻¹ * (infLineTransferred l (n + 1) ω : ℝ)))
      (cramerRate (fun k : Fin (l + 1) ↦ (k.val : ℝ)) (carrierGeomMeasure l z hz)) := by
  obtain ⟨hind, _, hident, hint⟩ := iIndepFun_identDistrib_infLineCurrent_real l z hz
  have hident0 (k : ℕ) : IdentDistrib (fun ω ↦ ((infLineCurrent l k ω).val : ℝ))
      (fun ω ↦ ((infLineCurrent l 0 ω).val : ℝ)) (bernoulliHomMeasure ℤ (fugacityToProb z hz))
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) := (hident k).trans (hident 0).symm
  have hldp := hasLDP_empiricalMean_of_forall_integrable_exp hind hident0 (hint 0)
  rw [(hident 0).cramerRate_eq] at hldp
  convert hldp using 2 with n; congr 1; ext ω
  rw [infLineTransferred_def, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun s ↦ ((infLineCurrent l s ω).val : ℝ)) (n + 1)]

/-! ### 4. Infinite-Capacity Limit $l = \infty$ and $z \to 1^-$ Divergence -/

/-- Infinite-capacity SCGF $F^{(\infty)}(\lambda) = \ln((1 - z) / (1 - z e^\lambda))$. -/
noncomputable def scgfInf1T (z lam : ℝ) : ℝ := Real.log ((1 - z) / (1 - z * Real.exp lam))
/-- Definitional equality for `BoxBallSystem.scgfInf1T`. -/
lemma scgfInf1T_def (z lam : ℝ) : scgfInf1T z lam = Real.log ((1 - z) / (1 - z * Real.exp lam)) :=
  by rfl

/-- Vanishing $F^{(\infty)}(0) = 0$ for $z \ne 1$. -/
theorem scgfInf1T_zero_lam {z : ℝ} (hz : z ≠ 1) : scgfInf1T z 0 = 0 := by
  rw [scgfInf1T_def, Real.exp_zero, mul_one, div_self (sub_ne_zero.mpr hz.symm), Real.log_one]

/-- Infinite-capacity limit $\lim_{l \to \infty} F^{(l)}(\lambda) = F^{(\infty)}(\lambda)$ for
$0 \le z < 1$ and $z e^\lambda < 1$. -/
theorem tendsto_scgf1T_atTop {z lam : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hze : z * Real.exp lam < 1) :
    Tendsto (fun l : ℕ ↦ scgf1T l z lam) atTop (𝓝 (scgfInf1T z lam)) := by
  set w := z * Real.exp lam; have hw0 : 0 ≤ w := mul_nonneg hz0 (Real.exp_nonneg lam)
  have h1z : 0 < 1 - z := sub_pos.mpr hz1; have h1w : 0 < 1 - w := sub_pos.mpr hze
  have hpz := (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 1)
  have hpw := (tendsto_pow_atTop_nhds_zero_of_lt_one hw0 hze).comp (tendsto_add_atTop_nat 1)
  have hratw : Tendsto (fun l : ℕ ↦ (1 - w ^ (l + 1)) / (1 - w)) atTop (𝓝 (1 / (1 - w))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpw).div_const (1 - w)
  have hratz : Tendsto (fun l : ℕ ↦ (1 - z ^ (l + 1)) / (1 - z)) atTop (𝓝 (1 / (1 - z))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpz).div_const (1 - z)
  have hlim1 := (Real.continuousAt_log (one_div_pos.mpr h1w).ne').tendsto.comp hratw
  have hlim2 := (Real.continuousAt_log (one_div_pos.mpr h1z).ne').tendsto.comp hratz
  have hsub : Real.log (1 / (1 - w)) - Real.log (1 / (1 - z)) = scgfInf1T z lam := by
    rw [scgfInf1T_def, one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_div h1z.ne' h1w.ne']; ring
  exact (hsub ▸ hlim1.sub hlim2).congr fun l ↦ (scgf1T_eq_log_sub l hz1.ne hze.ne).symm

/-- Exact derivative $(F^{(\infty)})'(\lambda) = z e^\lambda / (1 - z e^\lambda)$ for $z < 1$ and
$z e^\lambda < 1$. -/
theorem hasDerivAt_scgfInf1T {z lam : ℝ} (hz1 : z < 1) (hze : z * Real.exp lam < 1) :
    HasDerivAt (scgfInf1T z) (z * Real.exp lam / (1 - z * Real.exp lam)) lam := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1; have h1w : 0 < 1 - z * Real.exp lam := sub_pos.mpr hze
  have hopen : IsOpen {s : ℝ | z * Real.exp s < 1} :=
    isOpen_Iio.preimage (continuous_const.mul Real.continuous_exp)
  have hev : scgfInf1T z =ᶠ[𝓝 lam] fun s ↦ Real.log (1 - z) - Real.log (1 - z * Real.exp s) := by
    filter_upwards [hopen.mem_nhds hze] with s hs
    rw [scgfInf1T_def, Real.log_div h1z.ne' (sub_pos.mpr hs).ne']
  have hd : HasDerivAt (fun s ↦ Real.log (1 - z) - Real.log (1 - z * Real.exp s))
      (0 - (0 - z * Real.exp lam) / (1 - z * Real.exp lam)) lam :=
    (hasDerivAt_const lam (Real.log (1 - z))).fun_sub
      (((hasDerivAt_const lam 1).fun_sub ((Real.hasDerivAt_exp lam).const_mul z)).log h1w.ne')
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Derivative limits $\lim_{\lambda \to -\infty} (F^{(\infty)})'(\lambda) = 0$ and
$\lim_{\lambda \to (-\ln z)^-} (F^{(\infty)})'(\lambda) = +\infty$ for $z \in (0, 1)$. -/
theorem tendsto_deriv_scgfInf1T_limits {z : ℝ} (hz : z ∈ Ioo 0 1) :
    Tendsto (fun lam : ℝ ↦ deriv (scgfInf1T z) lam) atBot (𝓝 0) ∧
    Tendsto (fun lam : ℝ ↦ deriv (scgfInf1T z) lam) (𝓝[<] (-Real.log z)) atTop := by
  refine ⟨?_, ?_⟩
  · have hw : Tendsto (fun lam : ℝ ↦ z * Real.exp lam) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.const_mul z
    have hlim : Tendsto (fun lam : ℝ ↦ z * Real.exp lam / (1 - z * Real.exp lam)) atBot (𝓝 0) := by
      simpa [Pi.div_def] using hw.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hw) (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [hw.eventually (Iio_mem_nhds one_pos)] with lam hlam
    exact ((hasDerivAt_scgfInf1T hz.2 hlam).deriv).symm
  · have hw_lt : ∀ lam ∈ Iio (-Real.log z), z * Real.exp lam < 1 := fun lam hlam ↦ by
      have hexp := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlam) hz.1
      rwa [Real.exp_neg, Real.exp_log hz.1, mul_inv_cancel₀ hz.1.ne'] at hexp
    have hnum : Tendsto (fun lam : ℝ ↦ z * Real.exp lam) (𝓝[<] (-Real.log z)) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ z * Real.exp s) := by fun_prop
      have h1 : z * Real.exp (-Real.log z) = 1 := by
        rw [Real.exp_neg, Real.exp_log hz.1, mul_inv_cancel₀ hz.1.ne']
      exact h1 ▸ (hc.tendsto (-Real.log z)).mono_left nhdsWithin_le_nhds
    have h1w : Tendsto (fun lam : ℝ ↦ 1 - z * Real.exp lam) (𝓝[<] (-Real.log z)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnum,
        eventually_nhdsWithin_of_forall fun s hs ↦ sub_pos.mpr (hw_lt s hs)⟩
    have hdiv := Tendsto.pos_mul_atTop one_pos hnum (tendsto_inv_nhdsGT_zero.comp h1w)
    refine hdiv.congr' (eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← div_eq_mul_inv, (hasDerivAt_scgfInf1T hz.2 (hw_lt lam hlam)).deriv]

/-- Bijection of $\lambda \mapsto (F^{(\infty)})'(\lambda)$ from $(-\infty, -\ln z)$ onto
$(0, +\infty)$ for $z \in (0, 1)$, covering the full range of physical ball currents. -/
theorem bijOn_deriv_scgfInf1T {z : ℝ} (hz : z ∈ Ioo 0 1) :
    BijOn (fun lam : ℝ ↦ deriv (scgfInf1T z) lam) (Iio (-Real.log z)) (Ioi 0) := by
  have hw_lt : ∀ lam ∈ Iio (-Real.log z), z * Real.exp lam < 1 := fun lam hlam ↦ by
    have hexp := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlam) hz.1
    rwa [Real.exp_neg, Real.exp_log hz.1, mul_inv_cancel₀ hz.1.ne'] at hexp
  have hval (lam) (hlam : lam ∈ Iio (-Real.log z)) :
      deriv (scgfInf1T z) lam = z * Real.exp lam / (1 - z * Real.exp lam) :=
    (hasDerivAt_scgfInf1T hz.2 (hw_lt lam hlam)).deriv
  refine ⟨fun lam hlam ↦ ?_, fun a ha b hb hab ↦ ?_, fun j hj ↦ ?_⟩
  · dsimp only; rw [hval lam hlam]
    exact div_pos (mul_pos hz.1 (Real.exp_pos lam)) (sub_pos.mpr (hw_lt lam hlam))
  · dsimp only at hab; rw [hval a ha, hval b hb] at hab
    have hwa := sub_pos.mpr (hw_lt a ha); have hwb := sub_pos.mpr (hw_lt b hb)
    rw [div_eq_div_iff hwa.ne' hwb.ne'] at hab
    exact Real.exp_injective (mul_left_cancel₀ hz.1.ne' (by linarith))
  · have h1j : 0 < 1 + j := by linarith [mem_Ioi.mp hj]
    let lamStar := Real.log (j / (z * (1 + j)))
    have hmem : lamStar ∈ Iio (-Real.log z) := by
      simp only [mem_Iio, lamStar]
      rw [← Real.log_inv, Real.log_lt_log_iff (div_pos hj (mul_pos hz.1 h1j)) (inv_pos.mpr hz.1),
        div_lt_iff₀ (mul_pos hz.1 h1j), inv_mul_cancel_left₀ hz.1.ne']; linarith
    refine ⟨lamStar, hmem, ?_⟩
    dsimp only; rw [hval lamStar hmem]
    have hw_eq : z * Real.exp lamStar = j / (1 + j) := by
      dsimp only [lamStar]; rw [Real.exp_log (div_pos hj (mul_pos hz.1 h1j))]
      field_simp [hz.1.ne', h1j.ne']
    rw [hw_eq]; field_simp [h1j.ne']; ring

/-- Infinite-capacity rate function
$G^{(\infty)}(j) = -\ln(1 - z) - j \ln z - (1 + j)\ln(1 + j) + j \ln j$. -/
noncomputable def rateFunInf1T (z j : ℝ) : ℝ :=
  -Real.log (1 - z) - j * Real.log z - (1 + j) * Real.log (1 + j) + j * Real.log j
/-- Definitional equality for `BoxBallSystem.rateFunInf1T`. -/
lemma rateFunInf1T_def (z j : ℝ) :
    rateFunInf1T z j =
      -Real.log (1 - z) - j * Real.log z - (1 + j) * Real.log (1 + j) + j * Real.log j := by rfl

private lemma scgfInf1T_legendre_gap {z j lam : ℝ} (hz : z ∈ Ioo 0 1) (hj : 0 < j)
    (hze : z * Real.exp lam < 1) :
    let w := z * Real.exp lam; let p := j / (1 + j)
    (j * lam - scgfInf1T z lam) - rateFunInf1T z j =
      (1 + j) * (p * Real.log (w / p) + (1 - p) * Real.log ((1 - w) / (1 - p))) := by
  intro w p; have hw_pos : 0 < w := mul_pos hz.1 (Real.exp_pos lam)
  have h1j : 0 < 1 + j := by linarith
  have hp_pos : 0 < p := div_pos hj h1j
  have h1p_eq : 1 - p = 1 / (1 + j) := by dsimp [p]; field_simp [h1j.ne']; ring
  have hp1 : (1 + j) * p = j := by dsimp [p]; field_simp [h1j.ne']
  have hp2 : (1 + j) * (1 - p) = 1 := by rw [h1p_eq]; field_simp [h1j.ne']
  rw [mul_add, ← mul_assoc, hp1, ← mul_assoc, hp2, one_mul, Real.log_div hw_pos.ne' hp_pos.ne',
    Real.log_div (sub_pos.mpr hze).ne' (h1p_eq ▸ div_pos one_pos h1j).ne',
    show Real.log w = Real.log z + lam by
      dsimp [w]; rw [Real.log_mul hz.1.ne' (Real.exp_pos lam).ne', Real.log_exp],
    show Real.log p = Real.log j - Real.log (1 + j) from Real.log_div hj.ne' h1j.ne',
    show Real.log (1 - p) = -Real.log (1 + j) by rw [h1p_eq, one_div, Real.log_inv],
    scgfInf1T_def, Real.log_div (sub_pos.mpr hz.2).ne' (sub_pos.mpr hze).ne', rateFunInf1T_def]
  ring

private lemma legendre_scgfInf1T_le {z j lam : ℝ} (hz : z ∈ Ioo 0 1) (hj : 0 < j)
    (hze : z * Real.exp lam < 1) : j * lam - scgfInf1T z lam ≤ rateFunInf1T z j := by
  have hgap := scgfInf1T_legendre_gap hz hj hze
  set w := z * Real.exp lam; set p := j / (1 + j); have h1j : 0 < 1 + j := by linarith
  have hp_pos : 0 < p := div_pos hj h1j
  have h1p_pos : 0 < 1 - p :=
    (show 1 - p = 1 / (1 + j) by dsimp [p]; field_simp [h1j.ne']; ring) ▸ div_pos one_pos h1j
  have hkl1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hz.1 (Real.exp_pos lam)) hp_pos)) hp_pos.le
  have hkl2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hze) h1p_pos)) h1p_pos.le
  have hcancel : p * (w / p - 1) + (1 - p) * ((1 - w) / (1 - p) - 1) = 0 := by
    field_simp [hp_pos.ne', h1p_pos.ne']; ring
  have hnp := mul_nonpos_of_nonneg_of_nonpos h1j.le (by linarith :
    p * Real.log (w / p) + (1 - p) * Real.log ((1 - w) / (1 - p)) ≤ 0)
  dsimp only at hgap; linarith

private lemma legendre_scgfInf1T_attainment {z j : ℝ} (hz : z ∈ Ioo 0 1) (hj : 0 < j) :
    let lamStar := Real.log (j / (z * (1 + j)))
    z * Real.exp lamStar < 1 ∧ j * lamStar - scgfInf1T z lamStar = rateFunInf1T z j := by
  intro lamStar; have h1j : 0 < 1 + j := by linarith
  have hw_eq : z * Real.exp lamStar = j / (1 + j) := by
    dsimp [lamStar]; rw [Real.exp_log (div_pos hj (mul_pos hz.1 h1j))]
    field_simp [hz.1.ne', h1j.ne']
  have hze : z * Real.exp lamStar < 1 := by rw [hw_eq, div_lt_one h1j]; linarith
  have hgap := scgfInf1T_legendre_gap (lam := lamStar) hz hj hze; dsimp only at hgap
  have h1 : (z * Real.exp lamStar) / (j / (1 + j)) = 1 := by
    rw [hw_eq, div_self (div_pos hj h1j).ne']
  have h2 : (1 - z * Real.exp lamStar) / (1 - j / (1 + j)) = 1 := by
    rw [hw_eq, div_self ((show 1 - j / (1 + j) = 1 / (1 + j) by field_simp [h1j.ne']; ring) ▸
      (div_pos one_pos h1j).ne')]
  simp only [h1, h2, Real.log_one, mul_zero, add_zero] at hgap; exact ⟨hze, by linarith⟩

/-- Legendre--Fenchel duality between $F^{(\infty)}$ (with effective domain
$\{\lambda \mid z e^\lambda < 1\}$) and $G^{(\infty)}(j)$ for $0 < z < 1$ and $j > 0$. -/
theorem fenchelConjugate_scgfInf1T_eq_rateFunInf1T {z j : ℝ} (hz : z ∈ Ioo 0 1) (hj : 0 < j) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun lam ↦ if z * Real.exp lam < 1 then (scgfInf1T z lam : EReal) else ⊤) j =
      (rateFunInf1T z j : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]; refine le_antisymm (iSup_le fun lam ↦ ?_) ?_
  · split_ifs with hze
    · rw [LinearMap.mul_apply', mul_comm, ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (legendre_scgfInf1T_le hz hj hze)
    · simp
  · obtain ⟨hze, heq⟩ := legendre_scgfInf1T_attainment hz hj
    refine le_trans ?_ (le_iSup (fun lam ↦ (LinearMap.mul ℝ ℝ lam j : EReal) -
      if z * Real.exp lam < 1 then (scgfInf1T z lam : EReal) else ⊤)
      (Real.log (j / (z * (1 + j)))))
    simp only [hze, ↓reduceIte, LinearMap.mul_apply', mul_comm, ← EReal.coe_sub, heq]; exact le_rfl

/-- Convexity of `rateFunInf1T z` on $(0, \infty)$ for $0 < z < 1$. -/
theorem convexOn_rateFunInf1T {z : ℝ} (hz : z ∈ Ioo 0 1) :
    ConvexOn ℝ (Ioi 0) (rateFunInf1T z) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hxy : 0 < a * x + b * y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  obtain ⟨hze, heq⟩ := legendre_scgfInf1T_attainment hz hxy
  set lam := Real.log ((a * x + b * y) / (z * (1 + (a * x + b * y))))
  have hlin : (a * x + b * y) * lam - scgfInf1T z lam =
      a * (x * lam - scgfInf1T z lam) + b * (y * lam - scgfInf1T z lam) := by
    linear_combination scgfInf1T z lam * hab
  linarith [heq, mul_le_mul_of_nonneg_left (legendre_scgfInf1T_le hz hx hze) ha,
    mul_le_mul_of_nonneg_left (legendre_scgfInf1T_le hz hy hze) hb]

/-- Nonnegativity $G^{(\infty)}(j) \ge 0$ and unique minimum $0$ on $(0, \infty)$ at
$j = \frac{z}{1 - z}$. -/
theorem rateFunInf1T_eq_zero_iff {z j : ℝ} (hz : z ∈ Ioo 0 1) (hj : 0 < j) :
    0 ≤ rateFunInf1T z j ∧ (rateFunInf1T z j = 0 ↔ j = z / (1 - z)) := by
  have hnn : 0 ≤ rateFunInf1T z j := by
    have h := legendre_scgfInf1T_le (lam := 0) hz hj (by simpa using hz.2)
    rwa [mul_zero, scgfInf1T_zero_lam hz.2.ne, sub_zero] at h
  refine ⟨hnn, ⟨fun h0 ↦ ?_, ?_⟩⟩
  · have hgap := scgfInf1T_legendre_gap (lam := 0) hz hj (by simpa using hz.2); dsimp only at hgap
    rw [Real.exp_zero, mul_one, mul_zero, scgfInf1T_zero_lam hz.2.ne, sub_zero, zero_sub, h0,
      neg_zero] at hgap
    set p := j / (1 + j); have h1j : 0 < 1 + j := by linarith
    have hp_pos : 0 < p := div_pos hj h1j
    have h1p_pos : 0 < 1 - p :=
      (show 1 - p = 1 / (1 + j) by dsimp [p]; field_simp [h1j.ne']; ring) ▸ div_pos one_pos h1j
    have hzp : z / p = 1 := by
      by_contra hne
      have hlt1 := mul_lt_mul_of_pos_left
        (Real.log_lt_sub_one_of_pos (div_pos hz.1 hp_pos) hne) hp_pos
      have hle2 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hz.2) h1p_pos)) h1p_pos.le
      have hcancel : p * (z / p - 1) + (1 - p) * ((1 - z) / (1 - p) - 1) = 0 := by
        field_simp [hp_pos.ne', h1p_pos.ne']; ring
      have hneg := mul_neg_of_pos_of_neg h1j (by linarith :
        p * Real.log (z / p) + (1 - p) * Real.log ((1 - z) / (1 - p)) < 0)
      linarith
    have hpz : p = z := by field_simp [hp_pos.ne'] at hzp; linarith
    dsimp [p] at hpz; rw [div_eq_iff h1j.ne'] at hpz
    rw [eq_div_iff (sub_pos.mpr hz.2).ne']; linarith
  · rintro rfl; have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have h1j_eq : 1 + z / (1 - z) = 1 / (1 - z) := by field_simp [h1z.ne']; ring
    rw [rateFunInf1T_def, h1j_eq, one_div, Real.log_inv, Real.log_div hz.1.ne' h1z.ne']
    field_simp [h1z.ne']; ring

/-- Infinite-capacity second cumulant $(F^{(\infty)})''(0) = \frac{z}{(1 - z)^2}$ for $z < 1$. -/
theorem iteratedDeriv_two_scgfInf1T_zero {z : ℝ} (hz1 : z < 1) :
    iteratedDeriv 2 (scgfInf1T z) 0 = z / (1 - z) ^ 2 := by
  have h1z : 1 - z ≠ 0 := (sub_pos.mpr hz1).ne'
  have hopen : IsOpen {s : ℝ | z * Real.exp s < 1} :=
    isOpen_Iio.preimage (continuous_const.mul Real.continuous_exp)
  have hev : deriv (scgfInf1T z) =ᶠ[𝓝 0] fun s ↦ z * Real.exp s / (1 - z * Real.exp s) := by
    filter_upwards [hopen.mem_nhds (by simpa using hz1)] with s hs
    exact (hasDerivAt_scgfInf1T hz1 hs).deriv
  have hd : HasDerivAt (fun s ↦ z * Real.exp s / (1 - z * Real.exp s))
      (((z * Real.exp 0) * (1 - z * Real.exp 0) -
        (z * Real.exp 0) * (0 - z * Real.exp 0)) / (1 - z * Real.exp 0) ^ 2) 0 :=
    ((Real.hasDerivAt_exp 0).const_mul z).div
      ((hasDerivAt_const (0 : ℝ) 1).fun_sub ((Real.hasDerivAt_exp 0).const_mul z))
      (by simpa using h1z)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv, Real.exp_zero]; ring

/-- Infinite-capacity limit $\lim_{l \to \infty} c_2^{(l)}(z) = \frac{z}{(1 - z)^2}$ for
$0 \le z < 1$. -/
theorem tendsto_secondCumulantTM_atTop {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun l : ℕ ↦ secondCumulantTM l z) atTop (𝓝 (z / (1 - z) ^ 2)) := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz1).comp (tendsto_add_atTop_nat 1)
  have hnp : Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ 2 * z ^ (l + 1)) atTop (𝓝 0) :=
    (((summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).tendsto_atTop_zero).comp
      (tendsto_add_atTop_nat 1)).congr fun l ↦ by simp [Nat.cast_add, Nat.cast_one]
  have hdiv : Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ 2 * z ^ (l + 1) / (1 - z ^ (l + 1)) ^ 2)
      atTop (𝓝 0) := by
    simpa [Pi.div_def] using hnp.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).pow 2)
      (by norm_num)
  exact Tendsto.congr (fun l ↦ (secondCumulantTM_def l z).symm)
    (by simpa using (tendsto_const_nhds (x := z / (1 - z) ^ 2)).sub hdiv)

/-- Half-filling phase-transition singularity as $z \to 1^-$: the upper domain endpoint
$\beta = -\ln z$ shrinks to $0$, while both the $l = \infty$ mean current $z / (1 - z)$ and the
second cumulant $c_2^{(\infty)}(z) = z / (1 - z)^2$ diverge to $+\infty$. -/
theorem tendsto_secondCumulantInf_nhdsLT_one :
    Tendsto (fun z : ℝ ↦ -Real.log z) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun z : ℝ ↦ z / (1 - z)) (𝓝[<] 1) atTop ∧
    Tendsto (fun z : ℝ ↦ z / (1 - z) ^ 2) (𝓝[<] 1) atTop := by
  have hc : Continuous (fun z : ℝ ↦ 1 - z) := by fun_prop
  have h1z : Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz ↦ sub_pos.mpr hz⟩
  have hinv : Tendsto (fun z : ℝ ↦ (1 - z)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp h1z
  have hz1 : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1) :=
    (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds
  refine ⟨by simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hz1).neg, ?_, ?_⟩
  · simpa only [div_eq_mul_inv] using Tendsto.pos_mul_atTop one_pos hz1 hinv
  · have hsq : Tendsto (fun z : ℝ ↦ ((1 - z) ^ 2)⁻¹) (𝓝[<] 1) atTop :=
      (Tendsto.atTop_mul_atTop₀ hinv hinv).congr fun z ↦ by rw [← sq, inv_pow]
    simpa only [div_eq_mul_inv] using Tendsto.pos_mul_atTop one_pos hz1 hsq

end BoxBallSystem

end Papers.arxiv_2201_13126
