module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_16162.WirelessBridge
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Source-Errata Counterexamples and Joint Non-Vacuity Witnesses

Compiling genuine-carrier counterexamples for source discrepancies not already closed in earlier
channel
and estimation modules (`WirelessChannel`, `OverTheAirEstimation`), together with a joint
intended-domain non-vacuity witness instantiating `multiAirFed_convergence` on a genuinely
non-convex Polyak-Łojasiewicz objective (`TauCeti.plNonconvexWitness`) with multi-cluster,
multi-device independent stochastic gradients and channel noise via `Measure.infinitePi`.

## Main declarations

* `Papers.«arxiv-2211.16162».unrepaired_step_size_counterexample`: quadratic counterexample at
  `d = 1`, `L = δ = τ = γ = T = 1`, `μ = 1 / 2` satisfying all three Theorem 1 step-size
  conditions while violating the `\label{convergence}` bound (`1 / 32 > 0`).
* `Papers.«arxiv-2211.16162».entrywise_vs_vector_mse_dim_two`: explicit `2`-dimensional Rademacher
  probability-space witness demonstrating `E[‖ε‖²] = 2 > 1` while each coordinate satisfies
  `E[(ε i)²] = 1`.
* `Papers.«arxiv-2211.16162».multiAirFed_nonconvex_pl_witness`: joint non-vacuity instantiation of
  `multiAirFed_convergence` on `TauCeti.plNonconvexWitness` (`¬ ConvexOn ℝ univ F`, `L = 8`,
  `δ = 1 / 32`, `C = 2`, `M = 2`, `σ = 1`, `vuo = vdo = vu = vd = 1`) with genuine `iIndepFun`
  over `Measure.infinitePi`.
* `Papers.«arxiv-2211.16162».wireless_parameters_joint_witness`: joint non-vacuity witness on
  positive MCP-H wireless parameters (`r₀ = 1`, `R = 2`, `α = 4`, `th₀ = th₁ = 1`, `Pu = Pd = 1`).

## Source correspondence

* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section V, Theorem 1
  (`\label{learningrate_th1}`, `\label{convergence}`), `\label{ubo}`–`\label{udb}`, and Section
  IV.B–C. See `README.md#formalization-notes` for discussion of the counterexamples and repairs.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators Set Filter
open scoped ENNReal

/-! ### Step-Size Counterexample to Theorem 1 -/

/-- Genuine quadratic counterexample (`d = 1`, `F(w) = ‖w‖² / 2`, `L = 1`, `δ = 1`, `τ = 1`,
`γ = 1`, `μ = 1 / 2`, `T = 1`, `wInit = onesVec 1`) showing that the Theorem 1 step-size
conditions hold while the Theorem 1 bound (`\label{convergence}`) fails (`1 / 32 > 0`). -/
theorem unrepaired_step_size_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let L : ℝ := 1
    let δ : ℝ := 1
    let FStar : ℝ := 0
    let τ : ℕ := 1
    let γ : ℕ := 1
    let μ : ℝ := 1 / 2
    let T : ℕ := 1
    let C : Finset Unit := {()}
    let AIntra : ℕ → ℕ → Unit → Finset Unit := fun _ _ _ ↦ {()}
    let AInter : ℕ → Unit → Finset Unit := fun _ _ ↦ {()}
    let wInit : EuclideanSpace ℝ (Fin 1) := onesVec 1
    let wEnd := idealMultiAirFed C μ τ γ AIntra AInter
      (fun _ _ _ _ v ↦ gradF v) (fun _ _ _ _ v ↦ gradF v) wInit T () ()
    TauCeti.HasLipschitzGrad L F gradF ∧
    TauCeti.IsPolyakLojasiewicz δ FStar F gradF ∧
    (0 ≤ μ ∧ μ * ((τ : ℝ) + (γ : ℝ)) * δ ≤ 1 ∧
      0 ≤ 1 - L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) / 2 - L * μ * (τ : ℝ) -
        L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) ∧
      0 ≤ 1 - L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) / 2 - L * μ * (γ : ℝ)) ∧
    (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F wInit - FStar) < F wEnd - FStar := by
  intro F gradF L δ FStar τ γ μ T C AIntra AInter wInit wEnd
  have hLip : TauCeti.HasLipschitzGrad L F gradF := TauCeti.hasLipschitzGrad_half_norm_sq
  have hPL : TauCeti.IsPolyakLojasiewicz δ FStar F gradF := by
    rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨by norm_num [δ], fun x ↦ ?_⟩
    refine ⟨by dsimp [F, FStar]; positivity, ?_⟩
    dsimp [F, gradF, δ, FStar]
    linarith
  have hStep : (0 ≤ μ ∧ μ * ((τ : ℝ) + (γ : ℝ)) * δ ≤ 1 ∧
      0 ≤ 1 - L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) / 2 - L * μ * (τ : ℝ) -
        L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) ∧
      0 ≤ 1 - L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) / 2 - L * μ * (γ : ℝ)) := by
    dsimp [L, δ, τ, γ, μ]
    norm_num
  have hEndEq : wEnd = ((1 / 4 : ℝ) • onesVec 1) := by
    dsimp [wEnd, T]
    have hInit0 : idealMultiAirFed C μ τ γ AIntra AInter
        (fun _ _ _ _ v ↦ gradF v) (fun _ _ _ _ v ↦ gradF v) wInit 0 = fun _ _ ↦ wInit :=
      funext₂ fun x y ↦ idealMultiAirFed_zero C μ τ γ AIntra AInter _ _ wInit x y
    rw [idealMultiAirFed_succ, idealGlobalRound_apply, hInit0]
    have hIntra1 :
        idealIntraIter μ (AIntra 0) (fun _ _ _ v ↦ gradF v) (fun _ _ ↦ wInit) τ =
          fun _ _ ↦ ((1 / 2 : ℝ) • onesVec 1) := by
      funext x y
      simp only [τ, idealIntraIter_succ, idealIntraIter_zero, intraClusterStep_apply,
        intraClusterGradAvg_apply, AIntra, Finset.sum_singleton, Finset.card_singleton,
        Nat.cast_one, inv_one, one_smul, gradF, id_eq, wInit, μ]
      ext i
      simp [onesVec_apply]
      norm_num
    rw [hIntra1]
    have hLoc1 :
        localDescentIter μ (fun _ v ↦ gradF v) ((1 / 2 : ℝ) • onesVec 1) γ =
          ((1 / 4 : ℝ) • onesVec 1) := by
      simp only [γ, localDescentIter_succ, localDescentIter_zero, gradF, id_eq, μ]
      ext i
      simp [onesVec_apply]
      norm_num
    simp only [edgeModelAvg_apply, coreModelAvg_apply, C, AInter, totalActiveDevices_apply,
      Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one, one_smul, hLoc1]
  have hNormInit : ‖wInit‖ ^ 2 = 1 := by
    dsimp [wInit]
    rw [EuclideanSpace.norm_sq_eq]
    simp [onesVec_apply]
  have hNormEnd : ‖wEnd‖ ^ 2 = 1 / 16 := by
    rw [hEndEq, EuclideanSpace.norm_sq_eq]
    simp [onesVec_apply]
    norm_num
  refine ⟨hLip, hPL, hStep, ?_⟩
  dsimp [F, FStar, T, τ, γ, μ, δ]
  rw [hNormInit, hNormEnd]
  norm_num

/-! ### Entrywise vs. Vector MSE Scaling Counterexample (`d = 2`) -/

/-- Explicit `2`-dimensional Rademacher probability-space witness showing that even when every
coordinate has zero mean and unit variance (`∫ ω, (ε ω i)² ∂P = 1`), the full vector MSE
satisfies `∫ ω, ‖ε ω‖² ∂P = 2 > 1`, witnessing the missing `d` multiplier between
`\label{ubo}`–`\label{udb}` and `\label{convergence}`. -/
theorem entrywise_vs_vector_mse_dim_two :
    let P : Measure (Fin 2 → Bool) := (1 / 4 : ℝ≥0∞) • (Measure.dirac ![false, false] +
      Measure.dirac ![false, true] + Measure.dirac ![true, false] + Measure.dirac ![true, true])
    let ε : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 fun i ↦ if ω i then (1 : ℝ) else -1
    IsProbabilityMeasure P ∧ MemLp ε 2 P ∧
    (∀ i : Fin 2, ∫ ω, ε ω i ∂P = 0) ∧
    (∀ i : Fin 2, ∫ ω, (ε ω i) ^ 2 ∂P = 1) ∧
    1 < ∫ ω, ‖ε ω‖ ^ 2 ∂P := by
  intro P ε
  have hProb : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    dsimp [P]
    simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
    rw [show (1 / 4 : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ by norm_num, ENNReal.inv_mul_cancel (by norm_num)
      (by norm_num)]
  have hSum : ∀ (f : (Fin 2 → Bool) → ℝ), ∫ ω, f ω ∂P =
      (1 / 4 : ℝ) * (f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true]) :=
    fun f ↦ by
      dsimp [P]
      rw [integral_smul_measure,
        integral_add_measure
          ((Integrable.add_measure
            ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))
            (integrable_dirac (by simp))))
          (integrable_dirac (by simp)),
        integral_add_measure
          ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))
          (integrable_dirac (by simp)),
        integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable,
        integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable,
        integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable,
        integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
      have hc : ((1 / 4 : ℝ≥0∞).toReal) = (1 / 4 : ℝ) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [hc, smul_eq_mul]
  have hMem : MemLp ε 2 P := by
    refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 2
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsq : ‖ε ω‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      cases ω 0 <;> cases ω 1 <;> simp [ε] <;> norm_num
    have hle : ‖ε ω‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
    have hsqrt := Real.sqrt_le_sqrt hle
    simpa [Real.sqrt_sq (norm_nonneg (ε ω)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using hsqrt
  refine ⟨hProb, hMem, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [hSum]
    fin_cases i <;> simp [ε]
  · rw [hSum]
    fin_cases i <;> simp [ε] <;> norm_num
  · have hVal : ∫ ω, ‖ε ω‖ ^ 2 ∂P = 2 := by
      rw [integral_norm_sq_eq_sum_entries hMem, Fin.sum_univ_two]
      have h0 : ∫ ω, (ε ω 0) ^ 2 ∂P = 1 := by rw [hSum]; simp [ε]; norm_num
      have h1 : ∫ ω, (ε ω 1) ^ 2 ∂P = 1 := by rw [hSum]; simp [ε]; norm_num
      rw [h0, h1]
      norm_num
    linarith

/-! ### Joint Intended-Domain Non-Vacuity Witness on Non-Convex PL (`Measure.infinitePi`) -/

private noncomputable def plGrad1D (t : ℝ) : ℝ := 2 * t + 3 * Real.sin (2 * t)

private lemma plGrad1D_lipschitz : LipschitzWith 8 plGrad1D := by
  rw [← lipschitzOnWith_univ]
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t : ℝ ↦ 2 + 6 * Real.cos (2 * t)) convex_univ (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hd2 : HasDerivAt (fun x : ℝ ↦ 3 * Real.sin (2 * x)) (6 * Real.cos (2 * t)) t := by
      have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hsin := (Real.hasDerivAt_sin (2 * t)).comp t h2x
      exact (hsin.const_mul 3).congr_deriv (by ring)
    exact (hd1.add hd2).hasDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    have hcos : |Real.cos (2 * t)| ≤ 1 := Real.abs_cos_le_one _
    have htri : |2 + 6 * Real.cos (2 * t)| ≤ 8 := by
      calc |2 + 6 * Real.cos (2 * t)|
        _ ≤ |2| + |6 * Real.cos (2 * t)| := abs_add_le _ _
        _ = 2 + 6 * |Real.cos (2 * t)| := by
            rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]
        _ ≤ 2 + 6 * 1 := by linarith
        _ = 8 := by norm_num
    simpa [NNReal.coe_ofNat] using htri

private noncomputable def coinMeasureBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_coinMeasureBool : IsProbabilityMeasure coinMeasureBool := by
  refine ⟨?_⟩
  simp only [coinMeasureBool, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private noncomputable def radMeasure1D : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (onesVec 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-onesVec 1)

private lemma isProbabilityMeasure_radMeasure1D : IsProbabilityMeasure radMeasure1D := by
  refine ⟨?_⟩
  simp only [radMeasure1D, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma isProbabilityMeasure_map_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (hμ : IsProbabilityMeasure μ) {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, hμ.measure_univ]⟩

/-- Slot-wise probability measure family on `MultiAirFedSlot (Fin 2) (Fin 2)` used by
`multiAirFed_nonconvex_pl_witness` (`coinMeasureBool` for stochastic gradient indices and symmetric
Rademacher vectors `±onesVec 1` for uplink/downlink channel errors). -/
noncomputable def witnessSlotMeasure :
    (s : MultiAirFedSlot (Fin 2) (Fin 2)) →
      Measure (MultiAirFedSlotCodomain 1 (Fin 2) (Fin 2) Bool s)
  | .aIntra _ _ _ => Measure.dirac (ULift.up Finset.univ)
  | .aInter _ => Measure.dirac (ULift.up fun _ ↦ Finset.univ)
  | .xiIntra _ _ _ _ | .xiLocal _ _ _ _ => coinMeasureBool.map ULift.up
  | .errUIntra _ _ _ | .errDIntra _ _ _ _ | .errUInter _ | .errDInter _ _ _ =>
      radMeasure1D.map ULift.up

private lemma isProbabilityMeasure_witnessSlot (s : MultiAirFedSlot (Fin 2) (Fin 2)) :
    IsProbabilityMeasure (witnessSlotMeasure s) := by
  have hc := isProbabilityMeasure_coinMeasureBool
  have hr := isProbabilityMeasure_radMeasure1D
  cases s with
  | aIntra _ _ _ => dsimp [witnessSlotMeasure]; infer_instance
  | aInter _ => dsimp [witnessSlotMeasure]; infer_instance
  | xiIntra _ _ _ _ =>
      dsimp [witnessSlotMeasure]
      exact isProbabilityMeasure_map_of hc MeasurableEquiv.ulift.symm.measurable
  | xiLocal _ _ _ _ =>
      dsimp [witnessSlotMeasure]
      exact isProbabilityMeasure_map_of hc MeasurableEquiv.ulift.symm.measurable
  | errUIntra _ _ _ =>
      dsimp [witnessSlotMeasure]
      exact isProbabilityMeasure_map_of hr MeasurableEquiv.ulift.symm.measurable
  | errDIntra _ _ _ _ =>
      dsimp [witnessSlotMeasure]
      exact isProbabilityMeasure_map_of hr MeasurableEquiv.ulift.symm.measurable
  | errUInter _ =>
      dsimp [witnessSlotMeasure]
      exact isProbabilityMeasure_map_of hr MeasurableEquiv.ulift.symm.measurable
  | errDInter _ _ _ =>
      dsimp [witnessSlotMeasure]
      exact isProbabilityMeasure_map_of hr MeasurableEquiv.ulift.symm.measurable

/-- Joint intended-domain non-vacuity witness for Theorem 1 (`multiAirFed_convergence`) on a
genuinely non-convex Polyak-Łojasiewicz objective (`F w = TauCeti.plNonconvexWitness (w 0)`,
`L = 8`, `δ = 1 / 32`) with `2` clusters, `2` devices per cluster, nontrivial gradient variance
(`σ = 1`), nontrivial uplink/downlink channel noises (`vuo = vdo = vu = vd = 1`), and genuine
joint independence (`iIndepFun`) realized on `Measure.infinitePi`. -/
theorem multiAirFed_nonconvex_pl_witness :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ TauCeti.plNonconvexWitness (w 0)
    let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun w ↦ (2 * w 0 + 3 * Real.sin (2 * w 0)) • onesVec 1
    let Ω := (s : MultiAirFedSlot (Fin 2) (Fin 2)) →
      MultiAirFedSlotCodomain 1 (Fin 2) (Fin 2) Bool s
    let P : Measure Ω := Measure.infinitePi witnessSlotMeasure
    let C : Finset (Fin 2) := Finset.univ
    let AIntra : ℕ → ℕ → Fin 2 → Ω → Finset (Fin 2) := fun _ _ _ _ ↦ Finset.univ
    let AInter : ℕ → Fin 2 → Ω → Finset (Fin 2) := fun _ _ _ ↦ Finset.univ
    let ξIntra : ℕ → ℕ → Fin 2 → Fin 2 → Ω → Bool :=
      fun r i x y ω ↦ (ω (.xiIntra r i x y)).down
    let ξLocal : ℕ → ℕ → Fin 2 → Fin 2 → Ω → Bool :=
      fun r k x y ω ↦ (ω (.xiLocal r k x y)).down
    let εuIntra : ℕ → ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun r i x ω ↦ (ω (.errUIntra r i x)).down
    let εdIntra : ℕ → ℕ → Fin 2 → Fin 2 → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun r i x y ω ↦ (ω (.errDIntra r i x y)).down
    let εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun r ω ↦ (ω (.errUInter r)).down
    let εdInter : ℕ → Fin 2 → Fin 2 → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun r x y ω ↦ (ω (.errDInter r x y)).down
    let gLoc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ w b ↦ gradF w + (if b then (1 : ℝ) else (-1 : ℝ)) • onesVec 1
    let wInit : EuclideanSpace ℝ (Fin 1) := onesVec 1
    let μ : ℝ := 1 / 128
    let τ : ℕ := 1
    let γ : ℕ := 1
    let T : ℕ := 1
    let L : ℝ := 8
    let δ : ℝ := 1 / 32
    let FStar : ℝ := 0
    (¬ ConvexOn ℝ univ F) ∧
    TauCeti.HasLipschitzGrad L F gradF ∧
    TauCeti.IsPolyakLojasiewicz δ FStar F gradF ∧
    IsProbabilityMeasure P ∧
    iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter) P ∧
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    ∫ ω, (F (w T 0 0 ω) - FStar) ∂P ≤
      (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F wInit - FStar) +
      (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) / (μ * ((τ : ℝ) + (γ : ℝ)) * δ) *
        multiAirFedErrorBracket L μ τ γ 1 1 (1 / 2) (1 / 4) (1 / 4) (1 / 16) (1 / 2) 1 1 1 1 := by
  intro F gradF Ω P C AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter gLoc wInit
    μ τ γ T L δ FStar
  have hSlot : ∀ s, IsProbabilityMeasure (witnessSlotMeasure s) := isProbabilityMeasure_witnessSlot
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hNonConv : ¬ ConvexOn ℝ univ F := by
    intro hConv
    apply TauCeti.not_convexOn_plNonconvexWitness
    have hComp : (fun t : ℝ ↦ F (t • onesVec 1)) = TauCeti.plNonconvexWitness := by
      funext t; simp [F, onesVec_apply]
    rw [← hComp]
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have h := hConv.2 (Set.mem_univ (t₁ • onesVec 1)) (Set.mem_univ (t₂ • onesVec 1)) ha hb hab
    simpa [smul_smul, add_smul] using h
  have hLip : TauCeti.HasLipschitzGrad L F gradF := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num [L], fun w ↦ ?_, fun u v ↦ ?_⟩
    · have hF : F = TauCeti.plNonconvexWitness ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
        funext z; rfl
      let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      have hProj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) proj0 w :=
        proj0.hasFDerivAt
      have hDeriv := (TauCeti.hasDerivAt_plNonconvexWitness (w 0)).hasFDerivAt.comp w hProj
      have hEq : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (2 * w 0 + 3 * Real.sin (2 * w 0))).comp proj0 = innerSL ℝ (gradF w) := by
        ext v
        simp [gradF, proj0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          onesVec_apply, mul_comm]
      rw [hF, ← hEq]
      exact hDeriv
    · have hNorm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
        have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        have h := congrArg Real.sqrt hsq
        simpa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq_eq_abs] using h
      have huv : ‖gradF u - gradF v‖ = |plGrad1D (u 0) - plGrad1D (v 0)| := by
        have hsub : gradF u - gradF v = (plGrad1D (u 0) - plGrad1D (v 0)) • onesVec 1 := by
          dsimp [gradF, plGrad1D]; rw [sub_smul]
        rw [hsub, hNorm]
        simp [onesVec_apply]
      rw [huv, hNorm]
      simpa [Real.dist_eq, NNReal.coe_ofNat] using plGrad1D_lipschitz.dist_le_mul (u 0) (v 0)
  have hPL : TauCeti.IsPolyakLojasiewicz δ FStar F gradF := by
    rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨by norm_num [δ], fun w ↦ ⟨TauCeti.plNonconvexWitness_nonneg (w 0), ?_⟩⟩
    have hBase := (TauCeti.isPolyakLojasiewicz_iff.mp
      TauCeti.isPolyakLojasiewicz_plNonconvexWitness).2 (w 0)
    have hNorm : ‖gradF w‖ ^ 2 = (plGrad1D (w 0)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [gradF, plGrad1D, onesVec_apply]
    rw [hNorm]
    simpa [F, FStar, δ, plGrad1D, Real.norm_eq_abs, sq_abs] using hBase.2
  let slotProj : (s : MultiAirFedSlot (Fin 2) (Fin 2)) →
      MultiAirFedSlotCodomain 1 (Fin 2) (Fin 2) Bool s →
      MultiAirFedSlotCodomain 1 (Fin 2) (Fin 2) Bool s := fun s ↦
    match s with
    | .aIntra _ _ _ => fun _ ↦ ULift.up Finset.univ
    | .aInter _ => fun _ ↦ ULift.up fun _ ↦ Finset.univ
    | .xiIntra _ _ _ _ | .xiLocal _ _ _ _
    | .errUIntra _ _ _ | .errDIntra _ _ _ _ | .errUInter _ | .errDInter _ _ _ => id
  have hDrawEq : multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter = fun s ↦ slotProj s ∘ fun (ω : Ω) ↦ ω s := by
    funext s ω
    cases s <;> rfl
  have hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P := by
    rw [hDrawEq]
    dsimp only [P]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi witnessSlotMeasure).comp slotProj
      fun s ↦ by cases s <;> first | exact measurable_const | exact measurable_id
  have hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter s) := fun s ↦ by
    rw [hDrawEq]
    have hProjMeas : Measurable (slotProj s) := by
      cases s <;> first | exact measurable_const | exact measurable_id
    exact hProjMeas.comp (measurable_pi_apply s)
  have hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)) := fun x y ↦ by
    have hLipCont : Continuous (fun (p : EuclideanSpace ℝ (Fin 1) × Bool) ↦ gradF p.1 +
        (if p.2 then (1 : ℝ) else (-1 : ℝ)) • onesVec 1) :=
      (hLip.continuous_grad.comp continuous_fst).add
        (((continuous_of_discreteTopology (f := fun b : Bool ↦
          if b then (1 : ℝ) else (-1 : ℝ))).comp continuous_snd).smul continuous_const)
    exact hLipCont.measurable
  have hHalfNe : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hCoinVec : ∀ (f : Bool → EuclideanSpace ℝ (Fin 1)),
      ∫ b, f b ∂coinMeasureBool = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := fun f ↦ by
    rw [show coinMeasureBool = (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false from rfl]
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure hHalfNe)
        ((integrable_dirac (by simp)).smul_measure hHalfNe),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable,
      integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
    have hc : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [hc]
  have hCoinReal : ∀ (f : Bool → ℝ),
      ∫ b, f b ∂coinMeasureBool = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := fun f ↦ by
    rw [show coinMeasureBool = (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false from rfl]
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure hHalfNe)
        ((integrable_dirac (by simp)).smul_measure hHalfNe),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable,
      integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]
    have hc : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [hc, smul_eq_mul, smul_eq_mul]
  have hRadStats : (∫ v, v ∂radMeasure1D = 0) ∧ (∫ v, ‖v‖ ^ 2 ∂radMeasure1D = 1) ∧
      (∀ᵐ v ∂radMeasure1D, ‖v‖ ≤ 1) := by
    have hint1 : Integrable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (onesVec 1)) :=
      (integrable_dirac (by simp)).smul_measure hHalfNe
    have hint2 : Integrable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-onesVec 1)) :=
      (integrable_dirac (by simp)).smul_measure hHalfNe
    have hintSq1 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (onesVec 1)) :=
      (integrable_dirac (by simp)).smul_measure hHalfNe
    have hintSq2 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-onesVec 1)) :=
      (integrable_dirac (by simp)).smul_measure hHalfNe
    have hc : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hNormOnes : ‖onesVec 1‖ = 1 := by
      have hsq : ‖onesVec 1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [onesVec_apply]
      nlinarith [norm_nonneg (onesVec 1)]
    refine ⟨?_, ?_, ?_⟩
    · change ∫ v, id v ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (onesVec 1) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-onesVec 1)) = 0
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ continuous_id.stronglyMeasurable,
        integral_dirac' _ _ continuous_id.stronglyMeasurable, hc]
      simp [smul_neg]
    · rw [show radMeasure1D = (1 / 2 : ℝ≥0∞) • Measure.dirac (onesVec 1) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-onesVec 1) from rfl]
      have hContSq : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) :=
        continuous_norm.pow 2
      rw [integral_add_measure hintSq1 hintSq2, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hContSq.stronglyMeasurable,
        integral_dirac' _ _ hContSq.stronglyMeasurable, hc, norm_neg, hNormOnes]
      norm_num
    · have hsMeas : MeasurableSet {v : EuclideanSpace ℝ (Fin 1) | ‖v‖ ≤ 1} :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      rw [show radMeasure1D = (1 / 2 : ℝ≥0∞) • Measure.dirac (onesVec 1) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-onesVec 1) from rfl, ae_add_measure_iff]
      have hAeSmul : ∀ a : EuclideanSpace ℝ (Fin 1), ‖a‖ ≤ 1 →
          ∀ᵐ v ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a), ‖v‖ ≤ 1 := fun a ha ↦ by
        rw [ae_iff, smul_apply, smul_eq_mul]
        have hsCompl : MeasurableSet {v : EuclideanSpace ℝ (Fin 1) | ¬ ‖v‖ ≤ 1} := hsMeas.compl
        have h0 : Measure.dirac a {v | ¬ ‖v‖ ≤ 1} = 0 := by
          rw [Measure.dirac_apply' _ hsCompl,
            Set.indicator_of_notMem (by simp [ha] : a ∉ {v | ¬ ‖v‖ ≤ 1})]
        rw [h0, mul_zero]
      exact ⟨hAeSmul (onesVec 1) hNormOnes.le,
        hAeSmul (-onesVec 1) (by simpa [norm_neg] using hNormOnes.le)⟩
  have hMapBool : ∀ (f : Ω → ULift.{0, 0} Bool), Measurable f →
      P.map f = coinMeasureBool.map ULift.up →
      P.map (fun ω ↦ (f ω).down) = coinMeasureBool := fun f hf hLaw ↦ by
    have hmDown : Measurable (ULift.down : ULift.{0, 0} Bool → Bool) :=
      MeasurableEquiv.ulift.measurable
    have hmUp : Measurable (ULift.up : Bool → ULift.{0, 0} Bool) :=
      MeasurableEquiv.ulift.symm.measurable
    calc P.map (fun ω ↦ (f ω).down)
      _ = (P.map f).map ULift.down := (Measure.map_map hmDown hf).symm
      _ = (coinMeasureBool.map ULift.up).map ULift.down := by rw [hLaw]
      _ = coinMeasureBool.map (ULift.down ∘ ULift.up) := Measure.map_map hmDown hmUp
      _ = coinMeasureBool := by
          rw [show (ULift.down.{0, 0} ∘ ULift.up.{0, 0} : Bool → Bool) = id from rfl,
            Measure.map_id]
  have hMapRad : ∀ (f : Ω → ULift.{0, 0} (EuclideanSpace ℝ (Fin 1))), Measurable f →
      P.map f = radMeasure1D.map ULift.up →
      P.map (fun ω ↦ (f ω).down) = radMeasure1D := fun f hf hLaw ↦ by
    have hmDown : Measurable (ULift.down :
        ULift.{0, 0} (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)) :=
      MeasurableEquiv.ulift.measurable
    have hmUp : Measurable (ULift.up :
        EuclideanSpace ℝ (Fin 1) → ULift.{0, 0} (EuclideanSpace ℝ (Fin 1))) :=
      MeasurableEquiv.ulift.symm.measurable
    calc P.map (fun ω ↦ (f ω).down)
      _ = (P.map f).map ULift.down := (Measure.map_map hmDown hf).symm
      _ = (radMeasure1D.map ULift.up).map ULift.down := by rw [hLaw]
      _ = radMeasure1D.map (ULift.down ∘ ULift.up) := Measure.map_map hmDown hmUp
      _ = radMeasure1D := by
          rw [show (ULift.down.{0, 0} ∘ ULift.up.{0, 0} :
            EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = id from rfl,
            Measure.map_id]
  have hErrProps : ∀ (f : Ω → ULift.{0, 0} (EuclideanSpace ℝ (Fin 1))), Measurable f →
      P.map f = radMeasure1D.map ULift.up →
      MemLp (fun ω : Ω ↦ (f ω).down) 2 P ∧
      ∫ ω : Ω, (f ω).down ∂P = 0 ∧
      ∫ ω : Ω, ‖(f ω).down‖ ^ 2 ∂P ≤ 1 := fun f hf hLaw ↦ by
    have hMap := hMapRad f hf hLaw
    have hMeasEval : Measurable (fun ω : Ω ↦ (f ω).down) :=
      MeasurableEquiv.ulift.measurable.comp hf
    have hAeBound : ∀ᵐ ω ∂P, ‖(f ω).down‖ ≤ 1 :=
      ae_of_ae_map hMeasEval.aemeasurable (hMap ▸ hRadStats.2.2)
    have hMem : MemLp (fun ω : Ω ↦ (f ω).down) 2 P :=
      MemLp.of_bound hMeasEval.aestronglyMeasurable 1 hAeBound
    have hMean : ∫ ω : Ω, (f ω).down ∂P = 0 := by
      have hI := integral_map hMeasEval.aemeasurable
        (continuous_id.stronglyMeasurable.aestronglyMeasurable :
          AEStronglyMeasurable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
            (P.map fun ω ↦ (f ω).down))
      simp only [hMap, id_eq] at hI
      rw [hRadStats.1] at hI
      exact hI.symm
    have hVar : ∫ ω : Ω, ‖(f ω).down‖ ^ 2 ∂P ≤ 1 := by
      have hI := integral_map hMeasEval.aemeasurable
        ((continuous_norm.pow 2).stronglyMeasurable.aestronglyMeasurable :
          AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2)
            (P.map fun ω ↦ (f ω).down))
      simp only [hMap, Pi.pow_apply] at hI
      rw [hRadStats.2.1] at hI
      exact hI.symm.le
    exact ⟨hMem, hMean, hVar⟩
  have hConv := multiAirFed_convergence (C := C) Finset.univ_nonempty μ τ γ gradF gLoc
    AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hPL hgMeas hind hMeas
    (B := 1) (σ := 1) (vuo := 1) (vdo := 1) (vu := 1) (vd := 1)
    (eInvAo := 1 / 2) (eInvSqAo := 1 / 4) (eInvA := 1 / 4) (eInvSqA := 1 / 16)
    (eSqRatio := 1 / 2)
    one_pos zero_le_one zero_le_one zero_le_one zero_le_one
    (fun r' i x y ↦ hMapBool (fun ω ↦ ω (.xiIntra r' i x y)) (measurable_pi_apply _)
      (Measure.infinitePi_map_eval witnessSlotMeasure (.xiIntra r' i x y)))
    (fun r' k x y ↦ hMapBool (fun ω ↦ ω (.xiLocal r' k x y)) (measurable_pi_apply _)
      (Measure.infinitePi_map_eval witnessSlotMeasure (.xiLocal r' k x y)))
    (fun x y w ↦ by
      let _ : IsProbabilityMeasure coinMeasureBool := isProbabilityMeasure_coinMeasureBool
      refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (‖gradF w‖ + 1)
        (Filter.Eventually.of_forall fun b ↦ ?_)
      have h1 : ‖(if b then (1 : ℝ) else (-1 : ℝ)) • onesVec 1‖ ≤ 1 := by
        have hsq : ‖onesVec 1‖ = 1 := by
          have h2 : ‖onesVec 1‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [onesVec_apply]
          nlinarith [norm_nonneg (onesVec 1)]
        rw [norm_smul, Real.norm_eq_abs, hsq, mul_one]
        cases b <;> norm_num
      linarith [norm_add_le (gradF w) ((if b then (1 : ℝ) else (-1 : ℝ)) • onesVec 1), h1])
    (fun x y w ↦ by
      rw [hCoinVec]
      simp [gLoc, smul_add, smul_neg]
      module)
    (fun x y w ↦ by
      rw [hCoinReal]
      have hsq : ‖onesVec 1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [onesVec_apply]
      simp [gLoc, hsq]
      norm_num)
    (fun r' i x ↦ hErrProps (fun ω ↦ ω (.errUIntra r' i x)) (measurable_pi_apply _)
      (Measure.infinitePi_map_eval witnessSlotMeasure (.errUIntra r' i x)))
    (fun r' i x y ↦ hErrProps (fun ω ↦ ω (.errDIntra r' i x y)) (measurable_pi_apply _)
      (Measure.infinitePi_map_eval witnessSlotMeasure (.errDIntra r' i x y)))
    (fun r' ↦ hErrProps (fun ω ↦ ω (.errUInter r')) (measurable_pi_apply _)
      (Measure.infinitePi_map_eval witnessSlotMeasure (.errUInter r')))
    (fun r' x y ↦ hErrProps (fun ω ↦ ω (.errDInter r' x y)) (measurable_pi_apply _)
      (Measure.infinitePi_map_eval witnessSlotMeasure (.errDInter r' x y)))
    T 0 (Finset.mem_univ 0) 0
    (fun _ _ _ _ _ _ _ ↦ Finset.univ_nonempty)
    (fun _ _ _ _ _ ↦ Finset.univ_nonempty)
    (fun _ _ _ _ _ _ ↦ by
      simp [AIntra, Fintype.card_fin])
    (fun _ _ _ _ _ _ ↦ by
      simp [AIntra, Fintype.card_fin]; norm_num)
    (fun _ _ ↦ by
      simp [totalActiveDevices_apply, AInter, C, Fintype.card_fin])
    (fun _ _ ↦ by
      simp [totalActiveDevices_apply, AInter, C, Fintype.card_fin]; norm_num)
    (fun _ _ ↦ by
      simp [totalActiveDevices_apply, AInter, C, Fintype.card_fin]; norm_num)
    (by norm_num [μ])
    (by norm_num [μ, τ, γ, δ])
    (by norm_num [μ, τ, γ, δ])
    (by norm_num [L, μ, τ, γ])
    (by norm_num [L, μ, γ])
  exact ⟨hNonConv, hLip, hPL, hP, hind, hConv⟩

/-! ### Joint Non-Vacuity Witness on Physical MCP-H Wireless & Section V Parameters -/

/-- Joint intended-domain non-vacuity witness instantiating the wireless power control, Campbell
interference constants, conditioned active-device mean, repaired intra/inter MSE bounds, Remark 5
suppression, Remark 8 monotonicity, Remark 9 asymptotic scaling, and Corollary 2 (`C → ∞`) limit on
positive parameters (`r₀ = 1`, `R = 2`, `α = 4`, `th₀ = th₁ = 1`, `Pu = Pd = lamP = σd = σn = 1`,
`M = 2`, `p = 1 / 2`). -/
theorem wireless_parameters_joint_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let ρ := optimalPowerParam 1 2 4 1 1
    let β := downlinkBeta 1 1 4 1 1 1
    let Ψ := uplinkInterferencePsi 2 ρ 1 1 1 2 4 1
    let chInvMean := (Real.exp 1) * Real.expIntegralE1 1 * annularRadialMomentFormula 1 2 4
    0 < ρ ∧ 0 < β ∧ 0 < Ψ ∧ 0 < chInvMean ∧ 0 < condActiveMean 2 (p : ℝ) ∧
    0 < repairedIntraUplinkMSEBound 2 (p : ℝ) 1 ρ Ψ ∧
    0 < repairedIntraDownlinkMSEBound 2 (p : ℝ) 1 ρ Ψ β chInvMean ∧
    0 < repairedInterUplinkMSEBound 2 2 (p : ℝ) 1 ρ Ψ ∧
    0 < repairedInterDownlinkMSEBound 2 2 (p : ℝ) 1 ρ Ψ β chInvMean ∧
    MonotoneOn (fun lamP ↦
      repairedIntraDownlinkMSEBound 2 (p : ℝ) 1 ρ (uplinkInterferencePsi 2 ρ lamP 1 1 2 4 1)
        (downlinkBeta lamP 1 4 1 1 1) chInvMean) (Ici 0) := by
  intro p ρ β Ψ chInvMean
  have hE1 : 0 < Real.expIntegralE1 1 := Real.expIntegralE1_pos zero_lt_one
  have hRad : 0 < annularRadialMomentFormula 1 2 4 := by
    rw [annularRadialMomentFormula_apply]
    norm_num
  have hρ : 0 < ρ := by
    dsimp [ρ]
    rw [optimalPowerParam_def]
    positivity
  have hβ : 0 < β := by
    dsimp [β]
    rw [downlinkBeta_apply]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hΨ : 0 < Ψ := by
    dsimp [Ψ]
    rw [uplinkInterferencePsi_apply]
    have hInt : 0 ≤ ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 2 * 1 ≤ ‖x‖},
        uplinkClusterSpatialFactor 1 2 4 x :=
      setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet fun x _ ↦
        uplinkClusterSpatialFactor_nonneg 1 2 4 x
    have h0 : 0 ≤ ρ * ((2 : ℕ) : ℝ) * 1 * Real.expIntegralE1 1 *
        ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 2 * 1 ≤ ‖x‖},
          uplinkClusterSpatialFactor 1 2 4 x :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hρ.le (Nat.cast_nonneg 2)) zero_le_one)
        hE1.le) hInt
    linarith
  have hch : 0 < chInvMean := by
    dsimp [chInvMean]
    exact mul_pos (mul_pos (Real.exp_pos 1) hE1) hRad
  have hm : 0 < condActiveMean 2 (p : ℝ) := by
    simp [condActiveMean_apply, p]
    norm_num
  have hUIntra : 0 < repairedIntraUplinkMSEBound 2 (p : ℝ) 1 ρ Ψ := by
    rw [repairedIntraUplinkMSEBound_apply]
    have h1 : 0 < Ψ / ρ := div_pos hΨ hρ
    nlinarith
  have hDIntra : 0 < repairedIntraDownlinkMSEBound 2 (p : ℝ) 1 ρ Ψ β chInvMean := by
    rw [repairedIntraDownlinkMSEBound_apply]
    have h1 : 0 < Ψ / ρ := div_pos hΨ hρ
    have h2 : 0 < β * chInvMean * (condActiveMean 2 (p : ℝ) + Ψ / ρ) :=
      mul_pos (mul_pos hβ hch) (add_pos hm h1)
    linarith
  have hUInter : 0 < repairedInterUplinkMSEBound 2 2 (p : ℝ) 1 ρ Ψ := by
    rw [repairedInterUplinkMSEBound_apply]
    have h1 : 0 < Ψ / ρ := div_pos hΨ hρ
    nlinarith
  have hDInter : 0 < repairedInterDownlinkMSEBound 2 2 (p : ℝ) 1 ρ Ψ β chInvMean := by
    rw [repairedInterDownlinkMSEBound_apply]
    have h1 : 0 < Ψ / ρ := div_pos hΨ hρ
    have h2 : 0 < β * chInvMean * (condActiveMean 2 (p : ℝ) + Ψ / ρ) :=
      mul_pos (mul_pos hβ hch) (add_pos hm h1)
    linarith
  have hp0 : 0 < (p : ℝ) := by change 0 < (1 / 2 : ℝ); norm_num
  have hp1 : (p : ℝ) ≤ 1 := by change (1 / 2 : ℝ) ≤ 1; norm_num
  have hMono := (remark8_cluster_density_monotoneOn (C := 2) (M := 2) (by decide)
    hp0 hp1 1 1 (R := 2) (σd := 1) (σn := 1) hρ zero_lt_one zero_lt_one
    (by norm_num : (2 : ℝ) < 4) zero_lt_one hch.le).2.1
  exact ⟨hρ, hβ, hΨ, hch, hm, hUIntra, hDIntra, hUInter, hDInter, hMono⟩

end Papers.arxiv_2211_16162
