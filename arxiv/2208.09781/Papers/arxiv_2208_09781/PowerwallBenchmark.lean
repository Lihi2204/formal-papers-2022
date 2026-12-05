module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, Qing Zhao,
"Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering",
arXiv:2208.09781 (v5), https://arxiv.org/abs/2208.09781 (DOI: 10.1109/TSTE.2024.3417249).
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2208_09781.Degradation

/-!
# Section V 24-Hour ToU Tesla Powerwall 2 Intended-Domain Benchmark

This module instantiates the Section V (`num_v7.tex`) 24-hour Time-of-Use (ToU) residential
Tesla Powerwall 2 benchmark of Ahmed S. Alahmed, Lang Tong, and Qing Zhao, *Co-Optimizing
Distributed Energy Resources in Linear Complexity under Net Energy Metering* (`arXiv:2208.09781v5`),
jointly witnessing non-vacuity of the main theorems across `Formulation`, `Bellman`,
`PolicyVerification`, `Prosumer`, and `Degradation`, including canonical stochastic monotonicity
(`ProbabilityTheory.IsStochasticallyMonotoneKernel` from
`PaperLib.Probability.Coupling.MonotoneCoupling`).

## Main declarations

- **Two-device household quadratic utilities and ToU tariffs**: `powerwallAlpha`, `powerwallBeta`,
  `powerwallDBar`, `powerwallUtility`, `powerwallMarginal`, `powerwallMarginalInv`,
  `touRetailPrice`, `touExportPrice`.
- **24-hour Markovian solar PV kernel**: `powerwallSolarKernel`,
  `instIsMarkovKernelPowerwallSolarKernel`, `isStochasticallyMonotoneKernel_powerwallSolarKernel`.
- **Joint intended-domain non-vacuity**: `sectionV_powerwall_intended_domain_nonvacuity`.

## Source correspondence

- `num_v7.tex` (Section V):
  `powerwallUtility`, `touRetailPrice`, `touExportPrice`, `powerwallSolarKernel`,
  `sectionV_powerwall_intended_domain_nonvacuity`.
-/

public section

namespace Papers.arxiv_2208_09781

open MeasureTheory ProbabilityTheory

/-! ### Section V: 24-Hour ToU Tesla Powerwall 2 Intended-Domain Joint Non-Vacuity -/

/-- Quadratic utility intercept parameter $\alpha_k > 0$ for the two residential load classes:
device `0` (HVAC, $\alpha_0 = 1$) and device `1` (household appliances, $\alpha_1 = 4/5$). -/
noncomputable def powerwallAlpha (k : Fin 2) : ℝ := if k = 0 then 1 else 4 / 5

/-- Quadratic utility slope parameter $\beta_k > 0$ for the two residential load classes:
device `0` (HVAC, $\beta_0 = 1/2$) and device `1` (household appliances, $\beta_1 = 1$). -/
noncomputable def powerwallBeta (k : Fin 2) : ℝ := if k = 0 then 1 / 2 else 1

/-- Maximum hourly device consumption $\overline{d}_k = \alpha_k / \beta_k > 0$ (in kW):
$\overline{d}_0 = 2$ kW (HVAC) and $\overline{d}_1 = 4/5$ kW (household appliances). -/
noncomputable def powerwallDBar (k : Fin 2) : ℝ := if k = 0 then 2 else 4 / 5

/-- Multi-stage quadratic saturating concave device utility $U_{tk}(d)$ for the two-device
household. -/
noncomputable def powerwallUtility (_t : Fin 24) (k : Fin 2) (d : ℝ) : ℝ :=
  quadUtility (powerwallAlpha k) (powerwallBeta k) d

/-- Marginal utility $L_{tk}(d) = \alpha_k - \beta_k d$ for the two-device household. -/
noncomputable def powerwallMarginal (_t : Fin 24) (k : Fin 2) (d : ℝ) : ℝ :=
  quadMarginalUtility (powerwallAlpha k) (powerwallBeta k) d

/-- Inverse marginal utility $L_{tk}^{-1}(\pi) = (\alpha_k - \pi) / \beta_k$ for the two-device
household. -/
noncomputable def powerwallMarginalInv (_t : Fin 24) (k : Fin 2) (pi : ℝ) : ℝ :=
  quadMarginalUtilityInv (powerwallAlpha k) (powerwallBeta k) pi

/-- PG&E E-TOU-B summer retail rate $\pi_t^+$ (\$/kWh) over the 24-hour horizon: peak rate
$\pi_{\mathrm{ON}}^+ = 2/5 = 0.40$ on peak hours `16..20` (16:00–21:00) and off-peak rate
$\pi_{\mathrm{OFF}}^+ = 3/10 = 0.30$ otherwise. -/
noncomputable def touRetailPrice (t : Fin 24) : ℝ :=
  if 16 ≤ t.val ∧ t.val ≤ 20 then 2 / 5 else 3 / 10

/-- PG&E NEM X export compensation rate $\pi_t^- = 0.4\, \pi_{\mathrm{OFF}}^+ = 3/25 = 0.12$
(\$/kWh). -/
noncomputable def touExportPrice (_t : Fin 24) : ℝ := 3 / 25

private noncomputable def solarCloudyMap (t : Fin 24) (g : ℝ) : ℝ :=
  let nextHour := (t.val + 1) % 24
  if 8 ≤ nextHour ∧ nextHour ≤ 18 then 2 + (1 / 5) * min (max g 0) (51 / 10) else 0

private noncomputable def solarClearMap (t : Fin 24) (g : ℝ) : ℝ :=
  let nextHour := (t.val + 1) % 24
  if 8 ≤ nextHour ∧ nextHour ≤ 18 then 7 / 2 + (1 / 5) * min (max g 0) (51 / 10) else 0

private lemma measurable_solarCloudyMap (t : Fin 24) : Measurable (solarCloudyMap t) := by
  unfold solarCloudyMap; dsimp only; split_ifs
  · exact measurable_const.add (measurable_const.mul
      ((measurable_id.max measurable_const).min measurable_const))
  · exact measurable_const

private lemma measurable_solarClearMap (t : Fin 24) : Measurable (solarClearMap t) := by
  unfold solarClearMap; dsimp only; split_ifs
  · exact measurable_const.add (measurable_const.mul
      ((measurable_id.max measurable_const).min measurable_const))
  · exact measurable_const

private lemma monotone_solarCloudyMap (t : Fin 24) : Monotone (solarCloudyMap t) := by
  intro g₁ g₂ hg; unfold solarCloudyMap; dsimp only; split_ifs
  · have hm : min (max g₁ 0) (51 / 10) ≤ min (max g₂ 0) (51 / 10) :=
      min_le_min (max_le_max hg le_rfl) le_rfl
    linarith
  · exact le_rfl

private lemma monotone_solarClearMap (t : Fin 24) : Monotone (solarClearMap t) := by
  intro g₁ g₂ hg; unfold solarClearMap; dsimp only; split_ifs
  · have hm : min (max g₁ 0) (51 / 10) ≤ min (max g₂ 0) (51 / 10) :=
      min_le_min (max_le_max hg le_rfl) le_rfl
    linarith
  · exact le_rfl

private lemma solarMaps_mem_Icc (t : Fin 24) (g : ℝ) :
    solarCloudyMap t g ∈ Set.Icc (0 : ℝ) (51 / 10) ∧
      solarClearMap t g ∈ Set.Icc (0 : ℝ) (51 / 10) := by
  have hlo : 0 ≤ min (max g 0) (51 / 10) := le_min (le_max_right g 0) (by norm_num)
  have hhi : min (max g 0) (51 / 10) ≤ 51 / 10 := min_le_right _ _
  constructor
  · unfold solarCloudyMap; dsimp only; split_ifs <;> exact ⟨by linarith, by linarith⟩
  · unfold solarClearMap; dsimp only; split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Stochastic, non-negative, state-dependent Markovian 24-hour solar PV transition kernel
$\kappa_t : \mathcal{K}(\mathbb{R}, \mathbb{R})$ placing equal probability $1/2$ on the cloudy and
clear-sky rooftop PV branches within the 5.1 kW California Solar Initiative capacity. -/
noncomputable def powerwallSolarKernel (t : Fin 24) : Kernel ℝ ℝ where
  toFun g :=
    (2 : ENNReal)⁻¹ • Measure.dirac (solarCloudyMap t g) +
      (2 : ENNReal)⁻¹ • Measure.dirac (solarClearMap t g)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    exact (measurable_const.mul (measurable_one.indicator (measurable_solarCloudyMap t hs))).add
      (measurable_const.mul (measurable_one.indicator (measurable_solarClearMap t hs)))

private lemma powerwallSolarKernel_apply (t : Fin 24) (g : ℝ) :
    powerwallSolarKernel t g =
      (2 : ENNReal)⁻¹ • Measure.dirac (solarCloudyMap t g) +
        (2 : ENNReal)⁻¹ • Measure.dirac (solarClearMap t g) := by rfl

private lemma powerwallSolarKernel_apply_set (t : Fin 24) (g : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (powerwallSolarKernel t g) s =
      (2 : ENNReal)⁻¹ * s.indicator 1 (solarCloudyMap t g) +
        (2 : ENNReal)⁻¹ * s.indicator 1 (solarClearMap t g) := by
  rw [powerwallSolarKernel_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]

/-- Each stage kernel `powerwallSolarKernel t` is a genuine Markov probability kernel. -/
instance instIsMarkovKernelPowerwallSolarKernel (t : Fin 24) :
    IsMarkovKernel (powerwallSolarKernel t) := by
  refine ⟨fun g ↦ ⟨?_⟩⟩
  rw [powerwallSolarKernel_apply_set t g MeasurableSet.univ, Set.indicator_univ]
  simp only [Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma powerwallSolarKernel_nonneg_supp (t : Fin 24) (g : ℝ) :
    (powerwallSolarKernel t g) (Set.Iio 0) = 0 := by
  obtain ⟨hc, hcl⟩ := solarMaps_mem_Icc t g
  rw [powerwallSolarKernel_apply_set t g measurableSet_Iio,
    Set.indicator_of_notMem (not_lt.mpr hc.1), Set.indicator_of_notMem (not_lt.mpr hcl.1),
    mul_zero, add_zero]

private lemma powerwallSolarKernel_capacity_supp (t : Fin 24) (g : ℝ) :
    (powerwallSolarKernel t g) (Set.Icc 0 (51 / 10)) = 1 := by
  obtain ⟨hc, hcl⟩ := solarMaps_mem_Icc t g
  rw [powerwallSolarKernel_apply_set t g measurableSet_Icc, Set.indicator_of_mem hc,
    Set.indicator_of_mem hcl]
  simp only [Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma hasLinearFirstMoment_powerwallSolarKernel :
    HasLinearFirstMoment powerwallSolarKernel := by
  refine hasLinearFirstMoment_of_bounded_support powerwallSolarKernel fun t ↦
    ⟨51 / 10, by norm_num, fun g ↦ ?_⟩
  obtain ⟨hc, hcl⟩ := solarMaps_mem_Icc t g
  have hc' : solarCloudyMap t g ∉ (Set.Icc (-(51 / 10 : ℝ)) (51 / 10))ᶜ :=
    Set.notMem_compl_iff.mpr ⟨by linarith [hc.1], hc.2⟩
  have hcl' : solarClearMap t g ∉ (Set.Icc (-(51 / 10 : ℝ)) (51 / 10))ᶜ :=
    Set.notMem_compl_iff.mpr ⟨by linarith [hcl.1], hcl.2⟩
  rw [powerwallSolarKernel_apply_set t g measurableSet_Icc.compl,
    Set.indicator_of_notMem hc', Set.indicator_of_notMem hcl', mul_zero, add_zero]

/-- Each stage kernel `powerwallSolarKernel t` is stochastically monotone in the canonical sense
`ProbabilityTheory.IsStochasticallyMonotoneKernel`. -/
theorem isStochasticallyMonotoneKernel_powerwallSolarKernel (t : Fin 24) :
    IsStochasticallyMonotoneKernel (powerwallSolarKernel t) := by
  rw [isStochasticallyMonotoneKernel_iff]
  intro g₁ g₂ hg
  rw [powerwallSolarKernel_apply, powerwallSolarKernel_apply]
  exact ((isStochasticallyDominated_dirac_of_le (monotone_solarCloudyMap t hg)).smul _).add
    ((isStochasticallyDominated_dirac_of_le (monotone_solarClearMap t hg)).smul _)

private lemma powerwall_aggInvMarginalUtility_eq {pi : ℝ}
    (hpi : pi ∈ Set.Icc (0 : ℝ) (4 / 5)) (t : Fin 24) :
    aggInvMarginalUtility (powerwallMarginalInv t) powerwallDBar pi = 14 / 5 - 3 * pi := by
  rw [aggInvMarginalUtility_def, Fin.sum_univ_two]
  have h0 : invMarginalUtility (powerwallMarginalInv t) powerwallDBar 0 pi = 2 * (1 - pi) := by
    rw [invMarginalUtility_def]
    dsimp [powerwallMarginalInv, powerwallAlpha, powerwallBeta, powerwallDBar]
    rw [quadMarginalUtilityInv_def, min_eq_left (by linarith [hpi.1]),
      max_eq_right (by linarith [hpi.2])]; ring
  have h1 : invMarginalUtility (powerwallMarginalInv t) powerwallDBar 1 pi = 4 / 5 - pi := by
    rw [invMarginalUtility_def]
    dsimp [powerwallMarginalInv, powerwallAlpha, powerwallBeta, powerwallDBar]
    rw [quadMarginalUtilityInv_def, min_eq_left (by linarith [hpi.1]),
      max_eq_right (by linarith [hpi.2])]; ring
  rw [h0, h1]; ring

private lemma socTrajectory_linear_envelope {T : ℕ} {tau rho s0 eUnder eOver : ℝ}
    {e : Fin T → ℝ} (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (he : ∀ i, -eUnder ≤ e i ∧ e i ≤ eOver) (t : Fin (T + 1)) :
    s0 - (t.val : ℝ) * (eUnder / rho) ≤ socTrajectory T tau rho s0 e t ∧
      socTrajectory T tau rho s0 e t ≤ s0 + (t.val : ℝ) * (tau * eOver) := by
  induction t using Fin.induction with
  | zero => simp [socTrajectory_zero]
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    rw [socTrajectory_castSucc_succ, nextSoC_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hb := socDelta_bounds htau hrho heUnder heOver (he i).1 (he i).2
    rw [neg_div] at hb
    exact ⟨by linarith [ih.1, hb.1], by linarith [ih.2, hb.2]⟩

/-- Joint intended-domain non-vacuity benchmark on a 24-hour ($T = 24$), two-device
($K = 2$: HVAC and household appliances with distinct `quadUtility` parameters), lossy Tesla
Powerwall 2 ($\tau = \rho = 19/20 = 0.95$, $B = 27/2 = 13.5$ kWh, PG&E E-TOU-B rates
$\pi_{\mathrm{ON}}^+ = 2/5$, $\pi_{\mathrm{OFF}}^+ = 3/10$, $\pi^- = 3/25$, and stochastic
Markovian 5.1 kW solar kernel `powerwallSolarKernel`), simultaneously verifying all hypotheses and
conclusions of the multi-stage Bellman and SoC-constrained Bellman marginal value of storage,
storage-consumption complementarity, optimal storage given consumption, passive prosumer
optimality, multi-stage MDP and MCO non-clipping optimality, degradation-adjusted stagewise and
multi-stage MDP optimality, and strict separation of all six decision thresholds across every
hour $t \in \{0, \ldots, 23\}$. -/
theorem sectionV_powerwall_intended_domain_nonvacuity :
    let tau : ℝ := 19 / 20
    let rho : ℝ := 19 / 20
    let B : ℝ := 27 / 2
    let gamma : ℝ := 1 / 5
    let eUnder : ℝ := 1 / 4
    let eOver : ℝ := 1 / 4
    let s0 : ℝ := 27 / 4
    let chi : ℝ := degradationPrice 1350 5000 0 (27 / 2)
    (powerwallAlpha 0 ≠ powerwallAlpha 1 ∧ powerwallBeta 0 ≠ powerwallBeta 1 ∧
      ∀ k : Fin 2, 0 < powerwallAlpha k ∧ 0 < powerwallBeta k ∧ 0 < powerwallDBar k) ∧
    (∀ t k, StrictAnti (powerwallMarginal t k) ∧
      Function.RightInverse (powerwallMarginalInv t k) (powerwallMarginal t k) ∧
      Continuous (powerwallMarginalInv t k) ∧
      ∀ x ∈ Set.Icc 0 (powerwallDBar k),
        HasDerivAt (powerwallUtility t k) (powerwallMarginal t k x) x) ∧
    (HasLinearFirstMoment powerwallSolarKernel ∧
      (∀ t g, (powerwallSolarKernel t g) (Set.Iio 0) = 0) ∧
      (∀ t g, (powerwallSolarKernel t g) (Set.Icc 0 (51 / 10)) = 1) ∧
      (∀ t, IsStochasticallyMonotoneKernel (powerwallSolarKernel t)) ∧
      (powerwallSolarKernel 11 0) {2} = (2 : ENNReal)⁻¹ ∧
      (powerwallSolarKernel 11 0) {7 / 2} = (2 : ENNReal)⁻¹ ∧
      powerwallSolarKernel 11 0 ≠ powerwallSolarKernel 11 2) ∧
    (chi = 1 / 100 ∧ 0 < chi ∧
      (∀ t, SandwichedSalvage (touRetailPrice t) (touExportPrice t) tau rho gamma) ∧
      (∀ t, DegradeSandwichedSalvage (touRetailPrice t) (touExportPrice t) tau rho gamma chi) ∧
      (24 : ℝ) * eUnder / rho < s0 ∧ s0 < B - (24 : ℝ) * tau * eOver ∧
      ∀ (e : Fin 24 → ℝ), (∀ t, -eUnder ≤ e t ∧ e t ≤ eOver) →
        (∀ t : Fin 25, 0 < socTrajectory 24 tau rho s0 e t ∧
          socTrajectory 24 tau rho s0 e t < B) ∧
        (∀ t : Fin 24,
          min eUnder (rho * socTrajectory 24 tau rho s0 e t.castSucc) = eUnder ∧
          min eOver ((B - socTrajectory 24 tau rho s0 e t.castSucc) / tau) = eOver)) ∧
    (∀ t : Fin 24,
      0 < deltaPlus (powerwallMarginalInv t) powerwallDBar (touRetailPrice t) eUnder ∧
      deltaPlus (powerwallMarginalInv t) powerwallDBar (touRetailPrice t) eUnder <
        sigmaPlus (powerwallMarginalInv t) powerwallDBar gamma rho eUnder ∧
      sigmaPlus (powerwallMarginalInv t) powerwallDBar gamma rho eUnder <
        sigmaPlusO (powerwallMarginalInv t) powerwallDBar gamma rho ∧
      sigmaPlusO (powerwallMarginalInv t) powerwallDBar gamma rho <
        sigmaMinusO (powerwallMarginalInv t) powerwallDBar gamma tau ∧
      sigmaMinusO (powerwallMarginalInv t) powerwallDBar gamma tau <
        sigmaMinus (powerwallMarginalInv t) powerwallDBar gamma tau eOver ∧
      sigmaMinus (powerwallMarginalInv t) powerwallDBar gamma tau eOver <
        deltaMinus (powerwallMarginalInv t) powerwallDBar (touExportPrice t) eOver ∧
      deltaPlus (powerwallMarginalInv t) powerwallDBar (touRetailPrice t) eUnder <
        degradeSigmaPlus (powerwallMarginalInv t) powerwallDBar rho gamma chi eUnder ∧
      degradeSigmaPlus (powerwallMarginalInv t) powerwallDBar rho gamma chi eUnder <
        degradeSigmaPlusO (powerwallMarginalInv t) powerwallDBar rho gamma chi ∧
      degradeSigmaPlusO (powerwallMarginalInv t) powerwallDBar rho gamma chi <
        degradeSigmaMinusO (powerwallMarginalInv t) powerwallDBar tau gamma chi ∧
      degradeSigmaMinusO (powerwallMarginalInv t) powerwallDBar tau gamma chi <
        degradeSigmaMinus (powerwallMarginalInv t) powerwallDBar tau gamma chi eOver ∧
      degradeSigmaMinus (powerwallMarginalInv t) powerwallDBar tau gamma chi eOver <
        deltaMinus (powerwallMarginalInv t) powerwallDBar (touExportPrice t) eOver) ∧
    ((∀ t : Fin 25, ∀ s g, HasDerivAt
        (fun s' ↦ bellmanValue powerwallUtility powerwallDBar touRetailPrice touExportPrice
          tau rho gamma eUnder eOver s0 powerwallSolarKernel t s' g) gamma s) ∧
      (∀ g, HasDerivAt
        (fun s' ↦ socConstrainedBellmanValue powerwallUtility powerwallDBar touRetailPrice
          touExportPrice tau rho gamma B eUnder eOver s0 powerwallSolarKernel 0 s' g) gamma s0) ∧
      (∀ t : Fin 25, ∀ s, Monotone
        (fun g ↦ bellmanValue powerwallUtility powerwallDBar touRetailPrice touExportPrice
          tau rho gamma eUnder eOver s0 powerwallSolarKernel t s g)) ∧
      (Monotone
        (fun g ↦ socConstrainedBellmanValue powerwallUtility powerwallDBar touRetailPrice
          touExportPrice tau rho gamma B eUnder eOver s0 powerwallSolarKernel 0 s0 g)) ∧
      (∀ t : Fin 24, ∀ g,
        optStorageControl (powerwallMarginalInv t) powerwallDBar tau rho gamma eUnder eOver g *
          optNetConsumption (powerwallMarginalInv t) powerwallDBar (touRetailPrice t)
            (touExportPrice t) eUnder eOver g ≤ 0) ∧
      (∀ (t : Fin 24) (dHat : Fin 2 → ℝ) (g : ℝ), ∀ e ∈ Set.Icc (-eUnder) eOver,
        |netConsumption dHat (passiveOptStorageControl (totalConsumption dHat) eUnder eOver g) g| ≤
            |netConsumption dHat e g| ∧
          stageCooptObjective (powerwallUtility t) (touRetailPrice t) (touExportPrice t)
              tau rho gamma dHat e g ≤
            stageCooptObjective (powerwallUtility t) (touRetailPrice t) (touExportPrice t)
              tau rho gamma dHat
              (passiveOptStorageControl (totalConsumption dHat) eUnder eOver g) g) ∧
      (∀ t : Fin 24, ∀ g ≥ 0, ∀ d ∈ consumptionSet powerwallDBar, ∀ e ∈ Set.Icc (-eUnder) eOver,
        stageCooptObjective (powerwallUtility t) (touRetailPrice t) (touExportPrice t)
            tau rho gamma d e g ≤
          stageCooptObjective (powerwallUtility t) (touRetailPrice t) (touExportPrice t)
            tau rho gamma
            (optDeviceConsumption (powerwallMarginalInv t) powerwallDBar
              (touRetailPrice t) (touExportPrice t) tau rho gamma eUnder eOver g)
            (optStorageControl (powerwallMarginalInv t) powerwallDBar
              tau rho gamma eUnder eOver g) g ∧
        stageDegradeObjective (powerwallUtility t) (touRetailPrice t) (touExportPrice t)
            tau rho gamma chi d e g ≤
          stageDegradeObjective (powerwallUtility t) (touRetailPrice t) (touExportPrice t)
            tau rho gamma chi
            (degradeOptDeviceConsumption (powerwallMarginalInv t) powerwallDBar
              (touRetailPrice t) (touExportPrice t) tau rho gamma chi eUnder eOver g)
            (degradeOptStorageControl (powerwallMarginalInv t) powerwallDBar
              tau rho gamma chi eUnder eOver g) g) ∧
      (∀ g₀ ≥ 0,
        policyValue powerwallUtility touRetailPrice touExportPrice tau rho gamma s0
            powerwallSolarKernel
            (fun i _ g' ↦ optCooptPolicy powerwallMarginalInv powerwallDBar touRetailPrice
              touExportPrice tau rho gamma eUnder eOver i g') 0 s0 g₀ =
          socConstrainedBellmanValue powerwallUtility powerwallDBar touRetailPrice touExportPrice
            tau rho gamma B eUnder eOver s0 powerwallSolarKernel 0 s0 g₀ ∧
        degradePolicyValue powerwallUtility touRetailPrice touExportPrice tau rho gamma chi s0
            powerwallSolarKernel
            (fun i _ g' ↦ degradeOptPolicy powerwallMarginalInv powerwallDBar touRetailPrice
              touExportPrice tau rho gamma chi eUnder eOver i g') 0 s0 g₀ =
          degradeBellmanValue powerwallUtility powerwallDBar touRetailPrice touExportPrice
            tau rho gamma chi eUnder eOver s0 powerwallSolarKernel 0 s0 g₀)) := by
  intro tau rho B gamma eUnder eOver s0 chi
  have hDevParams : powerwallAlpha 0 ≠ powerwallAlpha 1 ∧ powerwallBeta 0 ≠ powerwallBeta 1 ∧
      ∀ k : Fin 2, 0 < powerwallAlpha k ∧ 0 < powerwallBeta k ∧ 0 < powerwallDBar k := by
    refine ⟨by norm_num [powerwallAlpha], by norm_num [powerwallBeta], fun k ↦ ?_⟩
    fin_cases k <;> norm_num [powerwallAlpha, powerwallBeta, powerwallDBar]
  have hdBar_nn : ∀ k : Fin 2, 0 ≤ powerwallDBar k := fun k ↦ le_of_lt (hDevParams.2.2 k).2.2
  have hDevReg : ∀ t k, StrictAnti (powerwallMarginal t k) ∧
      Function.RightInverse (powerwallMarginalInv t k) (powerwallMarginal t k) ∧
      Continuous (powerwallMarginalInv t k) ∧
      ∀ x ∈ Set.Icc 0 (powerwallDBar k),
        HasDerivAt (powerwallUtility t k) (powerwallMarginal t k x) x := by
    intro t k
    have hb : 0 < powerwallBeta k := (hDevParams.2.2 k).2.1
    have hsat : powerwallDBar k ≤ powerwallAlpha k / powerwallBeta k := by
      fin_cases k <;> norm_num [powerwallDBar, powerwallAlpha, powerwallBeta]
    exact ⟨strictAnti_quadMarginalUtility (powerwallAlpha k) hb,
      rightInverse_quadMarginalUtilityInv (powerwallAlpha k) (ne_of_gt hb),
      continuous_quadMarginalUtilityInv (powerwallAlpha k) (powerwallBeta k),
      fun x hx ↦ hasDerivAt_quadUtility hb hsat hx⟩
  have hAntiInv : ∀ t k, Antitone (powerwallMarginalInv t k) := fun t k ↦
    antitone_quadMarginalUtilityInv (powerwallAlpha k) (hDevParams.2.2 k).2.1
  have hU_cont : ∀ t k, ContinuousOn (powerwallUtility t k) (Set.Icc 0 (powerwallDBar k)) :=
    fun t k x hx ↦ ((hDevReg t k).2.2.2 x hx).continuousAt.continuousWithinAt
  have hMom := hasLinearFirstMoment_powerwallSolarKernel
  have hchi_eq : chi = 1 / 100 := by dsimp [chi]; rw [degradationPrice_def]; norm_num
  have hRetailBounds : ∀ t : Fin 24, 3 / 10 ≤ touRetailPrice t ∧ touRetailPrice t ≤ 2 / 5 := by
    intro t; dsimp [touRetailPrice]; split_ifs <;> norm_num
  have hSalv : ∀ t, SandwichedSalvage (touRetailPrice t) (touExportPrice t) tau rho gamma := by
    intro t; rw [sandwichedSalvage_def]; have hr := (hRetailBounds t).1
    dsimp [touExportPrice, tau, rho, gamma]; exact ⟨by linarith, by linarith⟩
  have hSalvIff : ∀ t, touExportPrice t ≤ tau * gamma ∧ gamma / rho ≤ touRetailPrice t := fun t ↦
    (sandwichedSalvage_iff (by norm_num [tau]) (by norm_num [rho])).mp (hSalv t)
  have hDegSalv : ∀ t,
      DegradeSandwichedSalvage (touRetailPrice t) (touExportPrice t) tau rho gamma chi := by
    intro t; rw [degradeSandwichedSalvage_def, hchi_eq]; have hr := (hRetailBounds t).1
    dsimp [touExportPrice, tau, rho, gamma]; exact ⟨by linarith, by norm_num, by linarith⟩
  have hNoon0 : solarCloudyMap 11 0 = 2 ∧ solarClearMap 11 0 = 7 / 2 := by
    norm_num [solarCloudyMap, solarClearMap]
  have hNoon2 : solarCloudyMap 11 2 = 12 / 5 ∧ solarClearMap 11 2 = 39 / 10 := by
    norm_num [solarCloudyMap, solarClearMap]
  have hK11_2 : (powerwallSolarKernel 11 0) {2} = (2 : ENNReal)⁻¹ := by
    rw [powerwallSolarKernel_apply_set 11 0 (measurableSet_singleton 2), hNoon0.1, hNoon0.2,
      Set.indicator_of_mem (Set.mem_singleton 2), Set.indicator_of_notMem (by norm_num),
      Pi.one_apply, mul_one, mul_zero, add_zero]
  have hK11_72 : (powerwallSolarKernel 11 0) {7 / 2} = (2 : ENNReal)⁻¹ := by
    rw [powerwallSolarKernel_apply_set 11 0 (measurableSet_singleton (7 / 2)), hNoon0.1, hNoon0.2,
      Set.indicator_of_notMem (by norm_num), Set.indicator_of_mem (Set.mem_singleton (7 / 2)),
      Pi.one_apply, mul_one, mul_zero, zero_add]
  have hK_dep : powerwallSolarKernel 11 0 ≠ powerwallSolarKernel 11 2 := by
    intro heq
    have hval := congrArg (fun μ : Measure ℝ ↦ μ {2}) heq
    have hzero : (powerwallSolarKernel 11 2) {2} = 0 := by
      rw [powerwallSolarKernel_apply_set 11 2 (measurableSet_singleton 2), hNoon2.1, hNoon2.2,
        Set.indicator_of_notMem (by norm_num), Set.indicator_of_notMem (by norm_num),
        mul_zero, add_zero]
    rw [hK11_2, hzero] at hval
    exact absurd hval (by norm_num)
  refine ⟨hDevParams, hDevReg,
    ⟨hMom, powerwallSolarKernel_nonneg_supp, powerwallSolarKernel_capacity_supp,
      isStochasticallyMonotoneKernel_powerwallSolarKernel, hK11_2, hK11_72, hK_dep⟩,
    ⟨hchi_eq, by rw [hchi_eq]; norm_num, hSalv, hDegSalv,
      by norm_num [eUnder, rho, s0], by norm_num [eOver, tau, B, s0], fun e he ↦ ?_⟩,
    fun t ↦ ?_, ?_⟩
  · refine ⟨socTrajectory_mem_Ioo_of_nsl_sufficient (by norm_num [tau]) (by norm_num [rho])
      (by norm_num [eUnder]) (by norm_num [eOver]) (by norm_num [eUnder, rho, s0])
      (by norm_num [eOver, tau, B, s0]) he, fun t ↦ ?_⟩
    have hEnv := socTrajectory_linear_envelope (T := 24) (tau := tau) (rho := rho) (s0 := s0)
      (eUnder := eUnder) (eOver := eOver) (by norm_num [tau]) (by norm_num [rho])
      (by norm_num [eUnder]) (by norm_num [eOver]) he t.castSucc
    rw [Fin.val_castSucc] at hEnv
    have ht_le : (t.val : ℝ) ≤ 23 := by exact_mod_cast (by omega : t.val ≤ 23)
    have hs_lo : eUnder ≤ rho * socTrajectory 24 tau rho s0 e t.castSucc := by
      dsimp [tau, rho, eUnder, eOver, s0] at hEnv ⊢; linarith [hEnv.1, ht_le]
    have hs_hi : eOver ≤ (B - socTrajectory 24 tau rho s0 e t.castSucc) / tau := by
      rw [le_div_iff₀ (by norm_num [tau])]
      dsimp [tau, rho, eUnder, eOver, s0, B] at hEnv ⊢; linarith [hEnv.2, ht_le]
    exact ⟨min_eq_left hs_lo, min_eq_left hs_hi⟩
  · have hr := hRetailBounds t
    have hf_plus := powerwall_aggInvMarginalUtility_eq ⟨by linarith [hr.1], by linarith [hr.2]⟩ t
    have hf_minus := powerwall_aggInvMarginalUtility_eq (pi := touExportPrice t)
      ⟨by norm_num [touExportPrice], by norm_num [touExportPrice]⟩ t
    have hf_gr := powerwall_aggInvMarginalUtility_eq (pi := gamma / rho)
      ⟨by norm_num [gamma, rho], by norm_num [gamma, rho]⟩ t
    have hf_tg := powerwall_aggInvMarginalUtility_eq (pi := tau * gamma)
      ⟨by norm_num [tau, gamma], by norm_num [tau, gamma]⟩ t
    have hf_dgr := powerwall_aggInvMarginalUtility_eq (pi := gamma / rho + chi)
      ⟨by rw [hchi_eq]; norm_num [gamma, rho], by rw [hchi_eq]; norm_num [gamma, rho]⟩ t
    have hf_dtg := powerwall_aggInvMarginalUtility_eq (pi := gamma * tau - chi)
      ⟨by rw [hchi_eq]; norm_num [tau, gamma], by rw [hchi_eq]; norm_num [tau, gamma]⟩ t
    rw [deltaPlus_def, sigmaPlus_def, sigmaPlusO_def, sigmaMinusO_def, sigmaMinus_def,
      deltaMinus_def, degradeSigmaPlus_def, degradeSigmaPlusO_def, degradeSigmaMinusO_def,
      degradeSigmaMinus_def, hf_plus, hf_minus, hf_gr, hf_tg, hf_dgr, hf_dtg, hchi_eq]
    dsimp [touExportPrice, tau, rho, gamma, eUnder, eOver]
    rw [max_eq_left (by linarith [hr.2]), max_eq_left (by norm_num), max_eq_left (by norm_num)]
    exact ⟨by linarith [hr.2], by linarith [hr.1], by norm_num, by norm_num, by norm_num,
      by norm_num, by linarith [hr.1], by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨fun t s g ↦ prop_MVoS_hasDerivAt hMom hdBar_nn (by norm_num [eUnder])
        (by norm_num [eOver]) hU_cont t s g,
      fun g ↦ socConstrainedBellmanValue_prop_MVoS_hasDerivAt hMom hdBar_nn (by norm_num [tau])
        (by norm_num [rho]) (by norm_num [eUnder]) (by norm_num [eOver]) hU_cont 0
        (by norm_num [eUnder, rho, s0]) (by norm_num [eOver, tau, B, s0]) g,
      fun t s ↦ bellmanValue_monotone_gen hMom hdBar_nn (by norm_num [eUnder])
        (by norm_num [eOver]) hU_cont (fun _ ↦ by norm_num [touExportPrice])
        (fun i ↦ by linarith [(hRetailBounds i).1, show touExportPrice i = 3 / 25 from rfl])
        isStochasticallyMonotoneKernel_powerwallSolarKernel t s,
      socConstrainedBellmanValue_monotone_gen_of_nsl hMom hdBar_nn (by norm_num [tau])
        (by norm_num [rho]) (by norm_num [eUnder]) (by norm_num [eOver]) hU_cont
        (fun _ ↦ by norm_num [touExportPrice])
        (fun i ↦ by linarith [(hRetailBounds i).1, show touExportPrice i = 3 / 25 from rfl])
        isStochasticallyMonotoneKernel_powerwallSolarKernel 0
        (by norm_num [eUnder, rho, s0]) (by norm_num [eOver, tau, B, s0]),
      fun t g ↦ prop_complementarity_netConsumption powerwallDBar (hAntiInv t)
        (by norm_num [eUnder]) (by norm_num [eOver]) (hSalvIff t).1
        (by norm_num [tau, rho, gamma]) (hSalvIff t).2 g,
      fun t dHat g _ he ↦ ⟨prop_PassivePros_minimizes_abs_netConsumption dHat
          (by norm_num [eUnder]) (by norm_num [eOver]) g he,
        prop_PassivePros_maximizes_stageCooptObjective (powerwallUtility t) dHat
          (by norm_num [tau]) (by norm_num [tau]) (by norm_num [rho]) (by norm_num [rho])
          (by norm_num [gamma]) (by norm_num [eUnder]) (by norm_num [eOver])
          (hSalvIff t).1 (hSalvIff t).2 g he⟩,
      fun t g hg d hd e he ↦ ⟨thm_OptSD_maximizes_stageCooptObjective hdBar_nn
          (fun k ↦ (hDevReg t k).2.2.2) (fun k ↦ (hDevReg t k).1.antitone)
          (fun k ↦ (hDevReg t k).2.1) (fun k ↦ (hDevReg t k).2.2.1)
          (by norm_num [eUnder]) (by norm_num [eOver]) (hSalvIff t).1
          (by norm_num [tau, rho, gamma]) (hSalvIff t).2 hg hd he,
        thm_Degrade_maximizes_stageDegradeObjective hdBar_nn
          (fun k ↦ (hDevReg t k).2.2.2) (fun k ↦ (hDevReg t k).1.antitone)
          (fun k ↦ (hDevReg t k).2.1) (fun k ↦ (hDevReg t k).2.2.1)
          (by norm_num [eUnder]) (by norm_num [eOver]) (hDegSalv t) hg hd he⟩,
      fun g₀ hg₀ ↦ ⟨thm_OptSD_policyValue_eq_socConstrainedBellmanValue hMom
          powerwallSolarKernel_nonneg_supp hdBar_nn (by norm_num [tau]) (by norm_num [tau])
          (by norm_num [rho]) (by norm_num [rho]) (by norm_num [gamma]) (by norm_num [eUnder])
          (by norm_num [eOver]) (fun t k ↦ (hDevReg t k).2.2.2)
          (fun t k ↦ (hDevReg t k).1.antitone) (fun t k ↦ (hDevReg t k).2.1)
          (fun t k ↦ (hDevReg t k).2.2.1) hSalv 0
          (by norm_num [eUnder, rho, s0]) (by norm_num [eOver, tau, B, s0]) hg₀,
        thm_Degrade_policyValue_eq_degradeBellmanValue hMom
          powerwallSolarKernel_nonneg_supp hdBar_nn (by norm_num [eUnder]) (by norm_num [eOver])
          (fun t k ↦ (hDevReg t k).2.2.2) (fun t k ↦ (hDevReg t k).1.antitone)
          (fun t k ↦ (hDevReg t k).2.1) (fun t k ↦ (hDevReg t k).2.2.1) hDegSalv 0 s0 hg₀⟩⟩

end Papers.arxiv_2208_09781

end
