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

public import Papers.arxiv_2203_00635.TemperedStable
public import PaperLib.Probability.LevyProcess.OrnsteinUhlenbeckFlow
public import PaperLib.Probability.LevyProcess.OrnsteinUhlenbeckKernel
public import PaperLib.Probability.LevyProcess.LevyOrnsteinUhlenbeck
public import PaperLib.Probability.LevyProcess.StationaryOrnsteinUhlenbeck
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Ornstein–Uhlenbeck Processes, Stationarity Criteria, and Univariate Cumulants

Formalization under standard Lean axioms of Section 4 (L520–549 and L610–618) of
`arXiv:2203.00635v1`:
- `OU`, `TSOU`, and `OUTS` processes on $\mathbb{R}^d$, their integral SDE, and transition laws;
- OUTS stationarity criteria ($\int_{\|x\|>2}\log\|x\|\,M(dx) < \infty$, the power-tail condition
  $\int_{\|x\|>2}\|x\|^\epsilon\,R(dx) < \infty$, and automatic existence for $\alpha \in (0, 2)$);
- one-dimensional cumulant formulas (14) and (15) with the $k = 1, \alpha \in [1, 2)$ exception.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace Topology ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: OU, TSOU, and OUTS Processes (§4 L522–531) -/

/-- A $d$-dimensional Ornstein–Uhlenbeck (`OU`) process $Y_t = e^{-\lambda t} Y_0 +
\int_0^t e^{-\lambda(t - s)}\,dL_s$ with $\lambda > 0$ and BDLP $L$ independent of $Y_0$. -/
structure IsOUProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (lam : ℝ) (Y₀ : Ω → EuclideanSpace ℝ (Fin d))
    (L : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  lam_pos : 0 < lam
  levy : IsLevyProcess P L
  measurable_init : Measurable Y₀
  indep_init : IndepFun Y₀ (fun ω (r : ℝ≥0) ↦ L r ω) P
  process_eq : ∀ t ≥ 0, Y t = levyOUProcess lam Y₀ L t

/-- Strong integral SDE $Y_t = Y_0 - \lambda \int_0^t Y_u\,du + L_t$ satisfied by an OU process. -/
theorem IsOUProcess.integral_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {lam : ℝ} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hOU : IsOUProcess P lam Y₀ L Y)
    (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    Y t ω = Y₀ ω - lam • (∫ u in (0 : ℝ)..t, Y u ω) + L t ω := by
  have h := levyOUProcess_integral_eq (E := EuclideanSpace ℝ (Fin d)) lam Y₀
    (hOU.levy.isCadlag ω) (hOU.levy.zero_apply ω) ht
  have hint : (∫ u in (0 : ℝ)..t, Y u ω) =
      ∫ u in (0 : ℝ)..t, levyOUProcess lam Y₀ L u ω := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht] at hu; exact congrFun (hOU.process_eq u hu.1) ω
  rw [hOU.process_eq t ht, h, hint]

/-- Markov transition law $P \circ Y_{s+t}^{-1} = (P \circ Y_s^{-1}) \mathbin{>>=} P_t$. -/
theorem IsOUProcess.map_add_eq_bind {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {lam : ℝ} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hOU : IsOUProcess P lam Y₀ L Y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.map (Y (s + t)) =
      (P.map (Y s)).bind (levyOUTransitionKernel lam (P.map (L 1)) t) := by
  rw [hOU.process_eq (s + t) (add_nonneg hs ht), hOU.process_eq s hs]
  exact map_levyOUProcess_add_eq_bind hOU.levy hOU.lam_pos hOU.measurable_init
    hOU.indep_init hs ht

/-- Regular conditional distribution of $Y_{s+t}$ given $Y_s$: for all $s, t \ge 0$,
`condDistrib (Y (s + t)) (Y s) P` agrees $(P \circ Y_s^{-1})$-almost everywhere with the
temporally homogeneous Markov transition kernel `levyOUTransitionKernel lam (P.map (L 1)) t`. -/
theorem IsOUProcess.condDistrib_add_ae_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hOU : IsOUProcess P lam Y₀ L Y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    condDistrib (Y (s + t)) (Y s) P =ᵐ[P.map (Y s)]
      levyOUTransitionKernel lam (P.map (L 1)) t := by
  have hYs_meas : Measurable (Y s) := by
    rw [hOU.process_eq s hs]
    exact hOU.levy.measurable_levyOUProcess lam hOU.measurable_init hs
  have hYst_meas : Measurable (Y (s + t)) := by
    rw [hOU.process_eq (s + t) (add_nonneg hs ht)]
    exact hOU.levy.measurable_levyOUProcess lam hOU.measurable_init (add_nonneg hs ht)
  have hZ_meas : Measurable (levyOUInnovation lam L s t) :=
    hOU.levy.measurable_levyOUInnovation lam hs ht
  have hφ_meas : Measurable (fun p : Euc d × Euc d ↦ (p.1, Real.exp (-lam * t) • p.1 + p.2)) := by
    fun_prop
  refine condDistrib_ae_eq_of_measure_eq_compProd hYs_meas.aemeasurable hYst_meas.aemeasurable ?_
  have hpair : (fun ω ↦ (Y s ω, Y (s + t) ω)) =
      (fun p : Euc d × Euc d ↦ (p.1, Real.exp (-lam * t) • p.1 + p.2)) ∘
        fun ω ↦ (Y s ω, levyOUInnovation lam L s t ω) := by
    funext ω
    refine Prod.ext rfl ?_
    simp only [Function.comp_apply]
    rw [congrFun (hOU.process_eq (s + t) (add_nonneg hs ht)) ω,
      congrFun (hOU.process_eq s hs) ω]
    exact levyOUProcess_add lam Y₀ (hOU.levy.isCadlag ω) hs ht
  have hind : IndepFun (Y s) (levyOUInnovation lam L s t) P := by
    rw [hOU.process_eq s hs]
    exact indepFun_levyOUProcess_innovation hOU.levy lam hOU.measurable_init hOU.indep_init hs ht
  have hprod : P.map (fun ω ↦ (Y s ω, levyOUInnovation lam L s t ω)) =
      (P.map (Y s)).prod (levyOUInnovationMeasure lam (P.map (L 1)) t) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hYs_meas.aemeasurable hZ_meas.aemeasurable).mp hind,
      (hasLaw_levyOUInnovation hOU.levy hOU.lam_pos hs ht).map_eq]
  rw [hpair, ← Measure.map_map hφ_meas (hYs_meas.prodMk hZ_meas), hprod]
  have : IsProbabilityMeasure (P.map (Y s)) :=
    (Measure.isProbabilityMeasure_map_iff hYs_meas.aemeasurable).mpr inferInstance
  ext A hA
  rw [Measure.map_apply hφ_meas hA, Measure.prod_apply (hφ_meas hA), Measure.compProd_apply hA]
  refine lintegral_congr fun y ↦ ?_
  rw [levyOUTransitionKernel_apply,
    Measure.map_apply (by fun_prop : Measurable fun w : Euc d ↦ Real.exp (-lam * t) • y + w)
      (hA.preimage measurable_prodMk_left)]
  rfl

/-- Transition law of an OU process when $Y_s$ is deterministic ($P \circ Y_s^{-1} = \delta_y$,
e.g. at $s = 0$ with $Y_0 = y$ a.s.). -/
theorem IsOUProcess.hasLaw_of_init_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {lam : ℝ} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hOU : IsOUProcess P lam Y₀ L Y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {y : EuclideanSpace ℝ (Fin d)}
    (hYs : P.map (Y s) = Measure.dirac y) :
    HasLaw (Y (s + t)) (levyOUTransitionKernel lam (P.map (L 1)) t y) P := by
  refine ⟨?_, ?_⟩
  · rw [hOU.process_eq (s + t) (add_nonneg hs ht)]
    exact (hOU.levy.measurable_levyOUProcess lam hOU.measurable_init
      (add_nonneg hs ht)).aemeasurable
  · rw [hOU.map_add_eq_bind hs ht, hYs, Measure.dirac_bind (Kernel.measurable _)]

/-- A tempered stable OU (`TSOU`) process: an OU process with $\alpha \in [0, 2)$, $p > 0$, and
stationary probability law $\mathrm{TS}^p_\alpha(R, b)$. -/
structure IsTSOUProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (lam α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d))
    (Y₀ : Ω → EuclideanSpace ℝ (Fin d))
    (L : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop extends
  IsOUProcess P lam Y₀ L Y where
  p_pos : 0 < p
  alpha_mem : α ∈ Ico (0 : ℝ) 2
  rosinski : IsRosinskiMeasure α R
  stationary : ∀ t > 0,
    (levyOUTransitionKernel lam (P.map (L 1)) t).Invariant (tsMeasure α p R b)

/-- Characteristic function of the transition kernel $P_t(y, \cdot)$ of a TSOU process. -/
theorem IsTSOUProcess.charFun_transitionKernel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {lam α p : ℝ} {R : Measure (EuclideanSpace ℝ (Fin d))}
    {b : EuclideanSpace ℝ (Fin d)} {Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {L Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hTS : IsTSOUProcess P lam α p R b Y₀ L Y)
    {t : ℝ} (ht : 0 < t) (y z : EuclideanSpace ℝ (Fin d)) :
    charFun (levyOUTransitionKernel lam (P.map (L 1)) t y) z =
      Complex.exp ((⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
        tsCharExp α p R b z - tsCharExp α p R b (Real.exp (-lam * t) • z)) := by
  have hμ := hTS.levy.isInfinitelyDivisible_map zero_le_one
  have hcf := charFun_levyOUTransitionKernel_of_invariant hTS.lam_pos hμ hTS.stationary ht y z
  dsimp only at hcf; rw [hcf, logCharFun_tsMeasure hTS.alpha_mem.2 hTS.p_pos hTS.rosinski b]

/-- An OU process driven by a tempered stable process (`OUTS`) with BDLP law
$\mathrm{TS}^p_\alpha(R, b)$ ($\alpha \in (-\infty, 2)$, $p > 0$). -/
structure IsOUTSProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (lam α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d))
    (Y₀ : Ω → EuclideanSpace ℝ (Fin d))
    (L : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop extends
  IsOUProcess P lam Y₀ L Y where
  p_pos : 0 < p
  alpha_lt_two : α < 2
  rosinski : IsRosinskiMeasure α R
  bdlp_law : P.map (L 1) = tsMeasure α p R b

/-- Scaling of `tsCharExp` under $(R, b) \mapsto (c R, c b)$ for $c \ge 0$. -/
theorem tsCharExp_ofReal_smul {d : ℕ} (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (b z : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c) :
    tsCharExp α p (ENNReal.ofReal c • R) (c • b) z = (c : ℂ) * tsCharExp α p R b z := by
  simp only [tsCharExp_apply, real_inner_smul_left, integral_smul_measure,
    ENNReal.toReal_ofReal hc, Complex.real_smul]; push_cast; ring

/-- Scaling of `tsLevyMeasure` under $R \mapsto c R$ for $c \ge 0$. -/
theorem tsLevyMeasure_ofReal_smul {d : ℕ} (α p : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) :
    tsLevyMeasure α p (ENNReal.ofReal c • R) = ENNReal.ofReal c • tsLevyMeasure α p R := by
  have hmeas : Measurable (fun q : Euc d × ℝ ↦ q.2 • q.1) :=
    (continuous_snd.smul continuous_fst).measurable
  ext s hs
  rw [tsLevyMeasure_def, tsLevyMeasure_def, Measure.map_apply hmeas hs, smul_apply,
    Measure.map_apply hmeas hs, Measure.prod_apply (hs.preimage hmeas),
    Measure.prod_apply (hs.preimage hmeas), lintegral_smul_measure]

/-! ### Section 2: OUTS Stationarity Criterion (§4 L610–618) -/

/-- Exact criterion for an OUTS process with BDLP $\mathrm{TS}^p_\alpha(R, b)$ to admit a
stationary probability distribution: $\int_{\|x\| > 2} \log \|x\|\,M(dx) < \infty$. -/
theorem exists_invariant_outsTransitionKernel_iff {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin d)) :
    (∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
      ∀ t > 0, (levyOUTransitionKernel lam (tsMeasure α p R b) t).Invariant ν) ↔
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | 2 < ‖y‖},
      ENNReal.ofReal (Real.log ‖y‖) ∂(tsLevyMeasure α p R) < ⊤ := by
  rw [exists_invariant_levyOUTransitionKernel_iff_log_moment hlam
      (isInfinitelyDivisible_tsMeasure α p R b),
    levyMeasure_ofInfinitelyDivisible_tsMeasure hα hp hR b]

private lemma lintegral_Ioi_rpow_exp_lt_top {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(t ^ p))) < ⊤ := by
  have hi := integral_rpow_sub_one_mul_exp_neg_rpow hp hs
  have hpos : 0 < p⁻¹ * Real.Gamma (s / p) :=
    mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hs hp))
  have hInt : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(t ^ p))) (Ioi 0) := by
    by_contra hni; exact hpos.ne' (hi ▸ MeasureTheory.integral_undef hni)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun _ ht ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
      (Real.exp_nonneg _))), hi]; exact ENNReal.ofReal_lt_top

private lemma lintegral_Ioi_one_rpow_exp_lt_top {p a : ℝ} (hp : 0 < p) (ha : a ≤ 0) :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(t ^ p))) < ⊤ :=
  lt_of_le_of_lt ((setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (Real.exp_nonneg _))).trans
    (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)))
      (lintegral_Ioi_rpow_exp_lt_top hp zero_lt_one)

private lemma lintegral_Ioi_rpow_tail_bound {α p δ' : ℝ}
    (hδ'_lt_α : δ' < α) {r : ℝ} (hr : 2 < r) :
    (∫⁻ t in Ioi (0 : ℝ),
      ({u : ℝ | 2 < u}.indicator (fun u ↦ ENNReal.ofReal (u ^ δ')) (t * r)) *
        ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p)))) ≤
      ENNReal.ofReal (2 ^ (δ' - α) / (α - δ')) * ENNReal.ofReal (r ^ α) +
        (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ ((δ' - α) - 1) * Real.exp (-(t ^ p)))) *
          ENNReal.ofReal (r ^ δ') := by
  have hr0 : 0 < r := zero_lt_two.trans hr
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := fun t (ht : 0 < t) ↦
    (le_or_gt t 1).elim (fun h1 ↦ Or.inl ⟨ht, h1⟩) Or.inr
  refine ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans (add_le_add ?_ ?_)
  · have h2r0 : 0 < 2 / r := div_pos zero_lt_two hr0
    have h2r1 : 2 / r ≤ 1 := (div_le_one hr0).mpr hr.le
    have hcont : ContinuousOn (fun t : ℝ ↦ r ^ δ' * t ^ (δ' - α - 1)) (uIcc (2 / r) 1) := by
      rw [uIcc_of_le h2r1]
      exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (ne_of_gt (h2r0.trans_le ht.1)))
    have hi : IntegrableOn (fun t : ℝ ↦ r ^ δ' * t ^ (δ' - α - 1)) (Ioc (2 / r) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2r1).mp hcont.intervalIntegrable
    refine le_trans (b := ∫⁻ t in Ioc (2 / r) 1, ENNReal.ofReal (r ^ δ' * t ^ (δ' - α - 1))) ?_ ?_
    · rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht1 : t ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem ht1]
        by_cases htr : 2 < t * r
        · have hmem : t ∈ Ioc (2 / r) 1 := ⟨(div_lt_iff₀ hr0).mpr htr, ht1.2⟩
          rw [indicator_of_mem htr, indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow ht1.1.le hr0.le,
            show t ^ δ' * r ^ δ' * (t ^ (-1 - α) * Real.exp (-(t ^ p))) =
              r ^ δ' * ((t ^ δ' * t ^ (-1 - α)) * Real.exp (-(t ^ p))) by ring,
            ← Real.rpow_add ht1.1, show δ' + (-1 - α) = δ' - α - 1 by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg ht1.1.le _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg ht1.1.le p))))
              (by positivity)
        · rw [indicator_of_notMem htr, zero_mul]; exact bot_le
      · rw [indicator_of_notMem ht1]; exact bot_le
    · have hnot0 : (0 : ℝ) ∉ uIcc (2 / r) 1 := fun h0 ↦ by
        rw [uIcc_of_le h2r1] at h0; linarith [h0.1]
      rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun _ ht ↦
            mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (h2r0.trans ht.1).le _))),
        ← intervalIntegral.integral_of_le h2r1, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, hnot0⟩),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 : ℝ) ^ (δ' - α - 1 + 1) / (δ' - α - 1 + 1) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
      have hrp : r ^ δ' * (r ^ (δ' - α))⁻¹ = r ^ α := by
        rw [← Real.rpow_neg hr0.le, ← Real.rpow_add hr0]; congr 1; ring
      have hden : δ' - α = -(α - δ') := by ring
      have h1' : (1 : ℝ) ^ (-(α - δ')) / -(α - δ') ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
      have hstep1 : r ^ δ' * (((1 : ℝ) ^ (δ' - α - 1 + 1) - (2 / r) ^ (δ' - α - 1 + 1)) /
          (δ' - α - 1 + 1)) ≤ r ^ δ' * ((2 / r) ^ (δ' - α) / (α - δ')) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
        rw [sub_div, show δ' - α - 1 + 1 = δ' - α by ring, hden]; linarith
      refine hstep1.trans_eq ?_; rw [Real.div_rpow zero_le_two hr0.le]
      calc r ^ δ' * (2 ^ (δ' - α) / r ^ (δ' - α) / (α - δ'))
          = 2 ^ (δ' - α) / (α - δ') * (r ^ δ' * (r ^ (δ' - α))⁻¹) := by ring
        _ = 2 ^ (δ' - α) / (α - δ') * r ^ α := by rw [hrp]
  · rw [← lintegral_mul_const' _ _ ENNReal.ofReal_lt_top.ne]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    by_cases htr : 2 < t * r
    · rw [indicator_of_mem htr, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (zero_lt_one.trans ht).le hr0.le,
        show t ^ δ' * r ^ δ' * (t ^ (-1 - α) * Real.exp (-(t ^ p))) =
          (t ^ δ' * t ^ (-1 - α)) * Real.exp (-(t ^ p)) * r ^ δ' by ring,
        ← Real.rpow_add (zero_lt_one.trans ht), show δ' + (-1 - α) = (δ' - α) - 1 by ring]
    · rw [indicator_of_notMem htr, zero_mul]; exact bot_le

/-- Sufficient condition for OUTS stationarity: $\int_{\|x\| > 2} \|x\|^\epsilon\,R(dx) < \infty$
for some $\epsilon > 0$. -/
theorem exists_invariant_outsTransitionKernel_of_rpow_tail {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin d))
    (htail : ∃ ε : ℝ, 0 < ε ∧
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | 2 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ ε) ∂R < ⊤) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
      ∀ t > 0, (levyOUTransitionKernel lam (tsMeasure α p R b) t).Invariant ν := by
  rw [exists_invariant_outsTransitionKernel_iff hlam hα hp hR b]
  have := hR.isFiniteMeasure; obtain ⟨ε, hε, hRε⟩ := htail
  set δ : ℝ := if 0 < α then min ε (α / 2) else min ε (1 / 2)
  have hδ0 : 0 < δ := by dsimp only [δ]; split_ifs with h <;> positivity
  have hδ_le_ε : δ ≤ ε := by dsimp only [δ]; split_ifs <;> exact min_le_left _ _
  set S₂ : Set (Euc d) := {y | 2 < ‖y‖}
  have hS₂ : MeasurableSet S₂ := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hRδ : ∫⁻ x in S₂, ENNReal.ofReal (‖x‖ ^ δ) ∂R < ⊤ :=
    lt_of_le_of_lt (setLIntegral_mono' hS₂ fun x hx ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (one_lt_two.trans hx).le hδ_le_ε)) hRε
  refine lt_of_le_of_lt (b := ENNReal.ofReal δ⁻¹ * ∫⁻ y in S₂, ENNReal.ofReal (‖y‖ ^ δ) ∂
      (tsLevyMeasure α p R)) ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    refine setLIntegral_mono' hS₂ fun y hy ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ0.le)]; refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (zero_lt_two.trans hy) δ)).trans
      (sub_le_self _ zero_le_one)
    rw [Real.log_rpow (zero_lt_two.trans hy)] at h1; exact (le_inv_mul_iff₀ hδ0).mpr (by linarith)
  rw [← lintegral_indicator hS₂,
    lintegral_tsLevyMeasure α p R ((measurable_norm.pow_const δ).ennreal_ofReal.indicator hS₂)]
  by_cases hα_lt : α < δ
  · set I₀ : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ ((δ - α) - 1) * Real.exp (-(t ^ p)))
    have hI₀ : I₀ < ⊤ := lintegral_Ioi_rpow_exp_lt_top hp (sub_pos.mpr hα_lt)
    refine lt_of_le_of_lt (b := I₀ * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ δ) ∂R) ?_ ?_
    · rw [← lintegral_const_mul' _ _ hI₀.ne]; refine lintegral_mono fun x ↦ ?_
      dsimp only [I₀]; rw [← lintegral_mul_const' _ _ ENNReal.ofReal_lt_top.ne]
      refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      by_cases htx : t • x ∈ S₂
      · rw [indicator_of_mem htx, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg x),
          show t ^ δ * ‖x‖ ^ δ * (t ^ (-1 - α) * Real.exp (-(t ^ p))) =
            (t ^ δ * t ^ (-1 - α)) * Real.exp (-(t ^ p)) * ‖x‖ ^ δ by ring,
          ← Real.rpow_add ht, show δ + (-1 - α) = (δ - α) - 1 by ring]
      · rw [indicator_of_notMem htx, zero_mul]; exact bot_le
    · rw [← lintegral_add_compl _ hS₂]
      refine ENNReal.mul_lt_top hI₀ (ENNReal.add_lt_top.mpr ⟨hRδ, ?_⟩)
      exact lt_of_le_of_lt (setLIntegral_mono' hS₂.compl fun x hx ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg x) (not_lt.mp hx) hδ0.le))
        (by simp [ENNReal.mul_lt_top, measure_lt_top])
  · push Not at hα_lt
    have hα0 : 0 < α := hδ0.trans_le hα_lt
    set δ' : ℝ := δ
    have hδ'0 : 0 < δ' := hδ0
    have hδ'_lt_α : δ' < α := by
      dsimp only [δ', δ]; simp only [hα0, ↓reduceIte]
      exact (min_le_right _ _).trans_lt (half_lt_self hα0)
    have htail_α : ∫⁻ x in S₂, ENNReal.ofReal (‖x‖ ^ α) ∂R < ⊤ := by
      by_cases hα1 : α = 1
      · subst hα1
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        refine lt_of_le_of_lt (b := ENNReal.ofReal (Real.log 2)⁻¹ *
            ∫⁻ x in S₂, ENNReal.ofReal (‖x‖ * Real.log ‖x‖) ∂R) ?_
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isRosinskiMeasure_one_iff.mp hR).2.2)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
        refine setLIntegral_mono' hS₂ fun x hx ↦ ?_
        rw [Real.rpow_one, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlog2.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlogx : Real.log 2 ≤ Real.log ‖x‖ := Real.log_le_log zero_lt_two hx.le
        calc ‖x‖ = (Real.log 2)⁻¹ * (‖x‖ * Real.log 2) := by field_simp [hlog2.ne']
          _ ≤ (Real.log 2)⁻¹ * (‖x‖ * Real.log ‖x‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlogx (norm_nonneg x)) (inv_nonneg.mpr hlog2.le)
      · exact ((isRosinskiMeasure_iff_of_mem_Ioo ⟨⟨hα0, hα⟩, hα1⟩).mp hR).2.2
    have hRδ' : ∫⁻ x in S₂, ENNReal.ofReal (‖x‖ ^ δ') ∂R < ⊤ := hRδ
    set I₁ : ℝ≥0∞ := ∫⁻ t in Ioi (1 : ℝ),
      ENNReal.ofReal (t ^ ((δ' - α) - 1) * Real.exp (-(t ^ p)))
    have hI₁ : I₁ < ⊤ := lintegral_Ioi_one_rpow_exp_lt_top hp (by linarith)
    refine lt_of_le_of_lt (b := ∫⁻ x,
        (∫⁻ t in Ioi (0 : ℝ),
          ({u : ℝ | 2 < u}.indicator (fun u ↦ ENNReal.ofReal (u ^ δ')) (t * ‖x‖)) *
          ENNReal.ofReal (t ^ (-1 - α) * Real.exp (-(t ^ p)))) ∂R) ?_ ?_
    · refine lintegral_mono fun x ↦ setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      by_cases htx : t • x ∈ S₂
      · have htr : 2 < t * ‖x‖ := by simpa [S₂, norm_smul, Real.norm_of_nonneg ht.le] using htx
        rw [indicator_of_mem htx, indicator_of_mem htr, norm_smul, Real.norm_of_nonneg ht.le]
      · have htr : ¬ 2 < t * ‖x‖ := by simpa [S₂, norm_smul, Real.norm_of_nonneg ht.le] using htx
        rw [indicator_of_notMem htx, indicator_of_notMem htr, zero_mul]
    rw [← lintegral_add_compl _ hS₂]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · refine lt_of_le_of_lt (setLIntegral_mono' hS₂ fun x hx ↦
          lintegral_Ioi_rpow_tail_bound hδ'_lt_α hx) ?_
      rw [lintegral_add_left (f := fun x : Euc d ↦
            ENNReal.ofReal (2 ^ (δ' - α) / (α - δ')) * ENNReal.ofReal (‖x‖ ^ α))
          ((ENNReal.measurable_ofReal.comp (measurable_norm.pow_const α)).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne, lintegral_const_mul' _ _ hI₁.ne]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail_α,
        ENNReal.mul_lt_top hI₁ hRδ'⟩
    · refine lt_of_le_of_lt (b := ∫⁻ _ in S₂ᶜ, (ENNReal.ofReal (2 ^ δ') * I₁) ∂R) ?_
        (by simp [ENNReal.mul_lt_top, hI₁, measure_lt_top])
      refine setLIntegral_mono' hS₂.compl fun x hx ↦ ?_; have hx2 : ‖x‖ ≤ 2 := not_lt.mp hx
      rw [mul_comm (ENNReal.ofReal (2 ^ δ')), ← lintegral_mul_const' _ _ ENNReal.ofReal_lt_top.ne,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht0 : 0 < t
      · rw [indicator_of_mem ht0]
        by_cases htr : 2 < t * ‖x‖
        · have ht1 : 1 < t := by nlinarith
          have hw_nn : 0 ≤ t ^ ((δ' - α) - 1) * Real.exp (-(t ^ p)) :=
            mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _)
          rw [indicator_of_mem htr, indicator_of_mem ht1, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hw_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow ht0.le (norm_nonneg x),
            show t ^ δ' * ‖x‖ ^ δ' * (t ^ (-1 - α) * Real.exp (-(t ^ p))) =
              ‖x‖ ^ δ' * ((t ^ δ' * t ^ (-1 - α)) * Real.exp (-(t ^ p))) by ring,
            ← Real.rpow_add ht0, show δ' + (-1 - α) = (δ' - α) - 1 by ring, mul_comm _ (2 ^ δ')]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg x) hx2 hδ'0.le) hw_nn
        · rw [indicator_of_notMem htr, zero_mul]; exact bot_le
      · rw [indicator_of_notMem ht0]; exact bot_le

/-- Automatic existence of a stationary law for OUTS processes when $\alpha \in (0, 2)$. -/
theorem exists_invariant_outsTransitionKernel_of_alpha_pos {d : ℕ} {lam α p : ℝ} (hlam : 0 < lam)
    (hα0 : 0 < α) (hα2 : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin d)) :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
      ∀ t > 0, (levyOUTransitionKernel lam (tsMeasure α p R b) t).Invariant ν := by
  refine exists_invariant_outsTransitionKernel_of_rpow_tail hlam hα2 hp hR b ?_
  set ε : ℝ := min (α / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (half_pos hα0) (by norm_num)
  have hε_le_α : ε ≤ α := (min_le_left _ _).trans (half_le_self hα0.le)
  exact ⟨ε, hε0, ((isRosinskiMeasure_iff_of_mem_Ioo ⟨⟨hε0, hε_le_α.trans_lt hα2⟩,
    ((min_le_right _ _).trans_lt (by norm_num)).ne⟩).mp (hR.mono hε_le_α)).2.2⟩

/-! ### Section 3: Univariate Transition Cumulants Eqs. (14)–(15) (§4 L532–549) -/

theorem isInfinitelyDivisible_levyOUTransitionKernel {d : ℕ} (lam t : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    IsInfinitelyDivisible (levyOUTransitionKernel lam μ t y) := by
  have hdir := isInfinitelyDivisible_tsMeasure (d := d) 0 1 0 (Real.exp (-lam * t) • y)
  have hinnov := isInfinitelyDivisible_levyOUInnovationMeasure lam μ t
  have hprob_dir : IsProbabilityMeasure (tsMeasure (d := d) 0 1 0 (Real.exp (-lam * t) • y)) :=
    isProbabilityMeasure_tsMeasure _ _ _ _
  have hprob_in : IsProbabilityMeasure (levyOUInnovationMeasure lam μ t) :=
    isProbabilityMeasure_levyOUInnovationMeasure lam μ t
  have heq : levyOUTransitionKernel lam μ t y =
      tsMeasure 0 1 0 (Real.exp (-lam * t) • y) ∗ levyOUInnovationMeasure lam μ t := by
    refine Measure.ext_of_charFun <| funext fun z ↦ ?_
    rw [levyOUTransitionKernel_apply, charFun_apply,
      integral_map (by fun_prop : Measurable _).aemeasurable
        (by fun_prop : Measurable _).aestronglyMeasurable,
      charFun_conv, charFun_tsMeasure (by norm_num) zero_lt_one (isRosinskiMeasure_zero_measure 0)]
    simp only [tsCharExp_apply, integral_zero_measure, add_zero, real_inner_comm, inner_add_right,
      Complex.ofReal_add, add_mul, Complex.exp_add, charFun_apply, integral_const_mul]
  rw [heq]; exact hdir.conv hinnov

private lemma iteratedDeriv_single_linear (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun u : ℝ ↦ ((c * u : ℝ) : ℂ) * Complex.I) 0 =
      if k = 1 then (c : ℂ) * Complex.I else 0 := by
  have hfun : (fun u : ℝ ↦ ((c * u : ℝ) : ℂ) * Complex.I) =
      fun u : ℝ ↦ ((c : ℂ) * Complex.I) * (u : ℂ) := by ext u; push_cast; ring
  rw [hfun]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simp only [↓reduceIte, iteratedDeriv_one]
    exact (by simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul _ :
      HasDerivAt (fun u : ℝ ↦ ((c : ℂ) * Complex.I) * (u : ℂ)) ((c : ℂ) * Complex.I) 0).deriv
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [ite_eq_right_iff.mpr (by omega), iteratedDeriv_succ',
      show (deriv fun u : ℝ ↦ ((c : ℂ) * Complex.I) * (u : ℂ)) = fun _ ↦ (c : ℂ) * Complex.I
        from funext fun x ↦ by
          simpa [mul_one] using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul _).deriv,
      iteratedDeriv_succ', deriv_const']; simp

private lemma re_iteratedDeriv_linear_term (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((-Complex.I) ^ k *
      (if k = 1 then (c : ℂ) * Complex.I else 0)).re = if k = 1 then c else 0 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simp only [↓reduceIte, pow_one]
    have hII : -Complex.I * ((c : ℂ) * Complex.I) = (c : ℂ) := by
      linear_combination -(c : ℂ) * Complex.I_sq
    rw [hII, Complex.ofReal_re]
  · simp [show k ≠ 1 by omega]

/-- General relation between the $k$-th cumulant $\hat{c}_{k,t}$ of the 1D TSOU transition law
and $c_k$ of its stationary law $\mathrm{TS}^p_\alpha(R, b)$ (L534). -/
theorem charCumulant_tsouTransitionKernel {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hμ : IsInfinitelyDivisible μ)
    (hinv : ∀ s > 0, (levyOUTransitionKernel lam μ s).Invariant (tsMeasure α p R b))
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin 1)) {k : ℕ} (hk : 1 ≤ k)
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    charCumulant (levyOUTransitionKernel lam μ t y) k =
      (if k = 1 then y 0 * Real.exp (-lam * t) else 0) +
        (1 - Real.exp (-(k : ℝ) * lam * t)) * charCumulant (tsMeasure α p R b) k := by
  have hκ_id := isInfinitelyDivisible_levyOUTransitionKernel lam t μ y
  set g : ℝ → ℂ := fun u ↦ tsCharExp α p R b (EuclideanSpace.single 0 u)
  have hg_cd : ContDiff ℝ k g := contDiff_tsCharExp_single hα hp hR b htail
  have hlog_κ : hκ_id.logCharFun = fun z : Euc 1 ↦
      (⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
        tsCharExp α p R b z - tsCharExp α p R b (Real.exp (-lam * t) • z) := by
    refine (hκ_id.logCharFun_eq ?_ ?_ fun z ↦ ?_).symm
    · have hc := continuous_tsCharExp hα hp hR b
      exact (((Complex.continuous_ofReal.comp
        ((innerSL ℝ (Real.exp (-lam * t) • y)).continuous)).mul continuous_const).add hc).sub
        (hc.comp (continuous_const_smul _))
    · simp [tsCharExp_apply]
    · have hcf := charFun_levyOUTransitionKernel_of_invariant hlam hμ hinv ht y z
      dsimp only at hcf; rw [hcf, logCharFun_tsMeasure hα hp hR b]
  let f1 : ℝ → ℂ := fun u ↦ (((y 0 * Real.exp (-lam * t) : ℝ) * u : ℝ) : ℂ) * Complex.I
  let f2 : ℝ → ℂ := fun u ↦ g (Real.exp (-lam * t) * u)
  have h1d : (fun u : ℝ ↦ hκ_id.logCharFun (EuclideanSpace.single 0 u)) = f1 + g - f2 := by
    ext u; rw [hlog_κ]; dsimp only [f1, f2, g, Pi.add_apply, Pi.sub_apply]
    have h2 : Real.exp (-lam * t) • EuclideanSpace.single (0 : Fin 1) u =
        EuclideanSpace.single 0 (Real.exp (-lam * t) * u) := by
      ext i; fin_cases i; simp [EuclideanSpace.single]
    rw [h2]; simp [EuclideanSpace.inner_single_right, mul_comm, mul_assoc]
  have hcd_lin : ContDiffAt ℝ k f1 0 := by
    have hfun : f1 = fun u : ℝ ↦ (((y 0 * Real.exp (-lam * t) : ℝ) : ℂ) * Complex.I) * (u : ℂ) := by
      ext u; dsimp [f1]; push_cast; ring
    rw [hfun]; exact (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt
  have hcd_sc : ContDiffAt ℝ k f2 0 := (hg_cd.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hsub := iteratedDeriv_sub (f := f1 + g) (g := f2) (x := 0)
    (hcd_lin.add hg_cd.contDiffAt) hcd_sc
  have hadd := iteratedDeriv_add (f := f1) (g := g) (x := 0) hcd_lin hg_cd.contDiffAt
  rw [charCumulant_of_isInfinitelyDivisible hκ_id, h1d, hsub, hadd]
  dsimp only [f1, f2]
  rw [TauCeti.iteratedDeriv_comp_mul_left]
  dsimp only
  rw [mul_zero, Complex.real_smul, Complex.ofReal_pow, iteratedDeriv_single_linear _ hk,
    charCumulant_of_isInfinitelyDivisible (isInfinitelyDivisible_tsMeasure α p R b),
    logCharFun_tsMeasure hα hp hR b]
  have hpow_exp : (Real.exp (-lam * t)) ^ k = Real.exp (-(k : ℝ) * lam * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hcomb : (-Complex.I) ^ k *
      (((if k = 1 then ((y 0 * Real.exp (-lam * t) : ℝ) : ℂ) * Complex.I else 0) +
        iteratedDeriv k g 0) - (Real.exp (-lam * t) : ℂ) ^ k * iteratedDeriv k g 0) =
      (-Complex.I) ^ k *
        (if k = 1 then ((y 0 * Real.exp (-lam * t) : ℝ) : ℂ) * Complex.I else 0) +
        (((1 - Real.exp (-(k : ℝ) * lam * t) : ℝ) : ℂ) *
          ((-Complex.I) ^ k * iteratedDeriv k g 0)) := by
    rw [← hpow_exp]; push_cast; ring
  change ((-Complex.I) ^ k * (((if k = 1 then ((y 0 * Real.exp (-lam * t) : ℝ) : ℂ) * Complex.I
      else 0) + iteratedDeriv k g 0) - (Real.exp (-lam * t) : ℂ) ^ k * iteratedDeriv k g 0)).re = _
  rw [hcomb, Complex.add_re, re_iteratedDeriv_linear_term _ hk, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Equation (14) (, L537–540): closed-form $k$-th cumulant of the 1D TSOU
transition distribution for $\alpha < 2$. -/
theorem charCumulant_tsouTransitionKernel_eq {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hμ : IsInfinitelyDivisible μ)
    (hinv : ∀ s > 0, (levyOUTransitionKernel lam μ s).Invariant (tsMeasure α p R b))
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin 1)) {k : ℕ} (hk : 1 ≤ k)
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    charCumulant (levyOUTransitionKernel lam μ t y) k =
      (if k = 1 then y 0 * Real.exp (-lam * t) + (1 - Real.exp (-(k : ℝ) * lam * t)) * b 0
        else 0) +
        if k = 1 ∧ 1 ≤ α then 0 else
          (1 - Real.exp (-(k : ℝ) * lam * t)) * p⁻¹ * Real.Gamma (((k : ℝ) - α) / p) *
            ∫ x, (x 0) ^ k ∂R := by
  rw [charCumulant_tsouTransitionKernel hlam hα hp hR b hμ hinv ht y hk htail,
    charCumulant_tsMeasure hα hp hR b hk htail]
  by_cases hk1 : k = 1 <;> split_ifs <;> simp [hk1] <;> ring

private lemma hasDerivAt_integral_comp_exp {g : ℝ → ℂ} {c : ℝ → ℝ} {lam t : ℝ} (ht : 0 ≤ t)
    (hc : Continuous c) (hg : ContDiff ℝ 1 g) (u₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..t, c s • g (Real.exp (-lam * s) * u))
      (∫ s in (0 : ℝ)..t, (c s * Real.exp (-lam * s)) • deriv g (Real.exp (-lam * s) * u₀)) u₀ := by
  have hcont_f : Continuous fun q : ℝ × ℝ ↦ c q.2 • g (Real.exp (-lam * q.2) * q.1) :=
    (hc.comp continuous_snd).smul (hg.continuous.comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul continuous_fst))
  have hcont_df : Continuous fun q : ℝ × ℝ ↦
      (c q.2 * Real.exp (-lam * q.2)) • deriv g (Real.exp (-lam * q.2) * q.1) :=
    ((hc.comp continuous_snd).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_snd))).smul ((hg.continuous_deriv le_rfl).comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul continuous_fst))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact ((Icc (u₀ - 1) (u₀ + 1)) ×ˢ (Icc (0 : ℝ) t))).exists_bound_of_continuousOn
      hcont_df.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w s ↦ (c s * Real.exp (-lam * s)) • deriv g (Real.exp (-lam * s) * w))
    (Metric.ball_mem_nhds u₀ zero_lt_one)
    (Eventually.of_forall fun w ↦
      (hcont_f.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hcont_f.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t)
    (hcont_df.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun s hs w hw ↦ by
      rw [Set.uIoc_of_le ht] at hs
      simp only [Metric.mem_ball, Real.dist_eq] at hw
      exact hC (w, s) ⟨⟨by linarith [abs_lt.mp hw], by linarith [abs_lt.mp hw]⟩,
        ⟨hs.1.le, hs.2⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ w _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * s) * x) (Real.exp (-lam * s)) w := by
        simpa [mul_one] using (hasDerivAt_id w).const_mul (Real.exp (-lam * s))
      have hd2 : HasDerivAt g (deriv g (Real.exp (-lam * s) * w)) (Real.exp (-lam * s) * w) :=
        (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
      exact ((hd2.scomp w hd1).const_smul (c s)).congr_deriv (smul_smul _ _ _))).2

private lemma contDiff_and_iteratedDeriv_integral_comp_exp {lam t : ℝ} (ht : 0 ≤ t) :
    ∀ (m : ℕ) (c : ℝ → ℝ) (g : ℝ → ℂ), Continuous c → ContDiff ℝ m g →
      ContDiff ℝ m (fun u : ℝ ↦ ∫ s in (0 : ℝ)..t, c s • g (Real.exp (-lam * s) * u)) ∧
      ∀ u₀ : ℝ,
        iteratedDeriv m (fun u : ℝ ↦ ∫ s in (0 : ℝ)..t, c s • g (Real.exp (-lam * s) * u)) u₀ =
          ∫ s in (0 : ℝ)..t,
            (c s * Real.exp (-(m : ℝ) * lam * s)) • iteratedDeriv m g (Real.exp (-lam * s) * u₀)
  | 0, c, g, hc, hg => ⟨contDiff_zero.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u s ↦ c s • g (Real.exp (-lam * s) * u))
        ((hc.comp continuous_snd).smul (hg.continuous.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul continuous_fst)))
        0 t), fun _ ↦ by simp⟩
  | m + 1, c, g, hc, hg => by
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hgm : ContDiff ℝ m (deriv g) := contDiff_succ_iff_deriv.mp hg |>.2.2
    have hc' : Continuous fun s : ℝ ↦ c s * Real.exp (-lam * s) :=
      hc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    obtain ⟨ih_cd, ih_id⟩ := contDiff_and_iteratedDeriv_integral_comp_exp ht m _ _ hc' hgm
    have hderiv : deriv (fun u : ℝ ↦ ∫ s in (0 : ℝ)..t, c s • g (Real.exp (-lam * s) * u)) =
        fun u : ℝ ↦ ∫ s in (0 : ℝ)..t,
          (c s * Real.exp (-lam * s)) • deriv g (Real.exp (-lam * s) * u) :=
      funext fun u ↦ (hasDerivAt_integral_comp_exp ht hc hg1 u).deriv
    refine ⟨?_, fun u₀ ↦ ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      exact ⟨fun u ↦ (hasDerivAt_integral_comp_exp ht hc hg1 u).differentiableAt,
        fun h ↦ by simp at h, by rwa [hderiv]⟩
    · rw [iteratedDeriv_succ', hderiv, ih_id u₀]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← iteratedDeriv_succ', mul_assoc, ← Real.exp_add]
      have hexp : -lam * s + -(m : ℝ) * lam * s = -((m + 1 : ℕ) : ℝ) * lam * s := by
        push_cast; ring
      rw [hexp]

/-- General relation between the $k$-th cumulant $\check{c}_{k,t}$ of the 1D OUTS transition law
and $c_k$ of the BDLP law $\mathrm{TS}^p_\alpha(R, b)$ (L542). -/
theorem charCumulant_outsTransitionKernel {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin 1)) {k : ℕ} (hk : 1 ≤ k)
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    charCumulant (levyOUTransitionKernel lam (tsMeasure α p R b) t y) k =
      (if k = 1 then y 0 * Real.exp (-lam * t) else 0) +
        (1 - Real.exp (-(k : ℝ) * lam * t)) / ((k : ℝ) * lam) *
          charCumulant (tsMeasure α p R b) k := by
  set μ := tsMeasure α p R b
  have hμ := isInfinitelyDivisible_tsMeasure α p R b
  have hκ_id := isInfinitelyDivisible_levyOUTransitionKernel lam t μ y
  set g : ℝ → ℂ := fun u ↦ tsCharExp α p R b (EuclideanSpace.single 0 u)
  have hg_cd : ContDiff ℝ k g := contDiff_tsCharExp_single hα hp hR b htail
  have hlog_κ : hκ_id.logCharFun = fun z : Euc 1 ↦
      (⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
        ∫ s in (0 : ℝ)..t, tsCharExp α p R b (Real.exp (-lam * s) • z) := by
    refine (hκ_id.logCharFun_eq ?_ ?_ fun z ↦ ?_).symm
    · have hc := continuous_tsCharExp hα hp hR b
      have hcont_int : Continuous fun z : Euc 1 ↦
          ∫ s in (0 : ℝ)..t, tsCharExp α p R b (Real.exp (-lam * s) • z) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun z s ↦ tsCharExp α p R b (Real.exp (-lam * s) • z))
          (hc.comp ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).smul
            continuous_fst)) 0 t
      exact ((Complex.continuous_ofReal.comp
        ((innerSL ℝ (Real.exp (-lam * t) • y)).continuous)).mul continuous_const).add hcont_int
    · simp [tsCharExp_apply]
    · rw [charFun_levyOUTransitionKernel hlam hμ ht.le y z, logCharFun_tsMeasure hα hp hR b]
  let f1 : ℝ → ℂ := fun u ↦ (((y 0 * Real.exp (-lam * t) : ℝ) * u : ℝ) : ℂ) * Complex.I
  let f2 : ℝ → ℂ := fun u ↦ ∫ s in (0 : ℝ)..t, (1 : ℝ) • g (Real.exp (-lam * s) * u)
  have h1d : (fun u : ℝ ↦ hκ_id.logCharFun (EuclideanSpace.single 0 u)) = f1 + f2 := by
    ext u; rw [hlog_κ]; dsimp only [f1, f2, g, Pi.add_apply]
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, PiLp.smul_apply,
      smul_eq_mul, one_smul]
    rw [show u * (Real.exp (-lam * t) * y.ofLp 0) = y 0 * Real.exp (-lam * t) * u by ring]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1; ext i; fin_cases i; simp [EuclideanSpace.single]
  have hcd_lin : ContDiffAt ℝ k f1 0 := by
    have hfun : f1 = fun u : ℝ ↦ (((y 0 * Real.exp (-lam * t) : ℝ) : ℂ) * Complex.I) * (u : ℂ) := by
      ext u; dsimp [f1]; push_cast; ring
    rw [hfun]; exact (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt
  obtain ⟨hcd_int, hid_int⟩ :=
    contDiff_and_iteratedDeriv_integral_comp_exp (lam := lam) ht.le k (fun _ ↦ 1) g
      continuous_const hg_cd
  have hk_lam : (k : ℝ) * lam ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlam.ne'
  have hint_exp : ∫ s in (0 : ℝ)..t, Real.exp (-(k : ℝ) * lam * s) =
      (1 - Real.exp (-(k : ℝ) * lam * t)) / ((k : ℝ) * lam) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-(k : ℝ) * lam * x) / ((k : ℝ) * lam))
          (Real.exp (-(k : ℝ) * lam * s)) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(k : ℝ) * lam * x) (-(k : ℝ) * lam) s := by
        simpa [mul_one] using (hasDerivAt_id s).const_mul (-(k : ℝ) * lam)
      convert ((hd1.exp.neg).div_const ((k : ℝ) * lam)) using 1; field_simp [hk_lam]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero]; ring
  rw [charCumulant_of_isInfinitelyDivisible hκ_id, h1d,
    iteratedDeriv_add hcd_lin hcd_int.contDiffAt]
  dsimp only [f1, f2]
  rw [iteratedDeriv_single_linear _ hk, hid_int 0]
  simp only [one_mul, mul_zero]
  rw [intervalIntegral.integral_smul_const, hint_exp,
    charCumulant_of_isInfinitelyDivisible hμ, logCharFun_tsMeasure hα hp hR b]
  simp only [Complex.real_smul]
  change ((-Complex.I) ^ k *
    ((if k = 1 then ((y 0 * Real.exp (-lam * t) : ℝ) : ℂ) * Complex.I else 0) +
      (((1 - Real.exp (-(k : ℝ) * lam * t)) / ((k : ℝ) * lam) : ℝ) : ℂ) *
        iteratedDeriv k g 0)).re = _
  rw [mul_add, Complex.add_re, re_iteratedDeriv_linear_term _ hk,
    mul_left_comm ((-Complex.I) ^ k), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Equation (15) (, L545–548): closed-form $k$-th cumulant of the 1D OUTS
transition distribution for $\alpha < 2$. -/
theorem charCumulant_outsTransitionKernel_eq {lam α p : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) {R : Measure (EuclideanSpace ℝ (Fin 1))}
    (hR : IsRosinskiMeasure α R) (b : EuclideanSpace ℝ (Fin 1))
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin 1)) {k : ℕ} (hk : 1 ≤ k)
    (htail : ∫⁻ x in {x | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ k) ∂R < ⊤) :
    charCumulant (levyOUTransitionKernel lam (tsMeasure α p R b) t y) k =
      (if k = 1 then y 0 * Real.exp (-lam * t) +
          (1 - Real.exp (-(k : ℝ) * lam * t)) / ((k : ℝ) * lam) * b 0 else 0) +
        if k = 1 ∧ 1 ≤ α then 0 else
          (1 - Real.exp (-(k : ℝ) * lam * t)) / ((k : ℝ) * lam * p) *
            Real.Gamma (((k : ℝ) - α) / p) * ∫ x, (x 0) ^ k ∂R := by
  rw [charCumulant_outsTransitionKernel hlam hα hp hR b ht y hk htail,
    charCumulant_tsMeasure hα hp hR b hk htail]
  by_cases hk1 : k = 1
  · subst hk1
    by_cases hα1 : 1 ≤ α
    · simp [hα1]
    · simp only [↓reduceIte, hα1, and_false]; ring
  · simp only [hk1, ↓reduceIte, false_and, zero_add]; ring

end Papers.arxiv_2203_00635
