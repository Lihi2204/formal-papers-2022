module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenwu Zhang, Hancheng Lu, Zhuojia Gu,
   "Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
   Backhaul", arXiv:2201.01037 (v1), https://arxiv.org/abs/2201.01037. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01037.SystemModel

/-!
# Blockage Channel and Sectorial Beamforming Model

This module formalizes the blockage path-loss model and directional sectorial antenna gain
distribution of Section II-D of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and
Optimization of Cache-Enabled mmWave HetNets with Integrated Access and Backhaul*
(`arXiv:2201.01037v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».losProb`, `Papers.«arxiv-2201.01037».nlosProb`,
  `Papers.«arxiv-2201.01037».linkStateProb`, `Papers.«arxiv-2201.01037».linkStateMeasure`,
  `Papers.«arxiv-2201.01037».linkStateKernel`: distance-dependent LOS/NLOS blockage probabilities
  and the associated Markov kernel on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.«arxiv-2201.01037».pathLossGain`, `Papers.«arxiv-2201.01037».antennaElementGain`,
  `Papers.«arxiv-2201.01037».beamGainValue`, `Papers.«arxiv-2201.01037».beamGainProb`,
  `Papers.«arxiv-2201.01037».beamGainMeasure`,
  `Papers.«arxiv-2201.01037».boresightUniformPairMeasure_real_beamGainValue`: blockage-sensitive
  path-loss law, sectorial transceiver gain pattern, and exact derivation of the composite beam-gain
  probability distribution from independent uniform off-boresight angles on `[0, 2π)²`.

## Source correspondence

* Section II-D (`Alter_APT1211revise.tex:459-496`, `\label{LOSModel}`): LOS/NLOS path-loss model,
  sectorial transceiver antenna gain pattern, and composite link-gain probability distribution.

-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Blockage Path-Loss and Markov Link-State Kernel -/

/-- Line-of-sight probability `P_L(r) = exp(-β * r)` at distance `r` under blockage parameter
`β`. -/
noncomputable def losProb (β r : ℝ) : ℝ :=
  Real.exp (-β * r)

theorem losProb_def (β r : ℝ) : losProb β r = Real.exp (-β * r) := by rfl

@[simp]
theorem losProb_apply (β r : ℝ) : losProb β r = Real.exp (-β * r) := by rfl

/-- Non-line-of-sight probability `P_NL(r) = 1 - P_L(r) = 1 - exp(-β * r)`. -/
noncomputable def nlosProb (β r : ℝ) : ℝ :=
  1 - losProb β r

theorem nlosProb_def (β r : ℝ) : nlosProb β r = 1 - losProb β r := by rfl

@[simp]
theorem nlosProb_apply (β r : ℝ) : nlosProb β r = 1 - Real.exp (-β * r) := by rfl

/-- Link-state probability `P_k(r)` indexed by `k : LinkState`. -/
noncomputable def linkStateProb (β : ℝ) (k : LinkState) (r : ℝ) : ℝ :=
  match k with
  | .los => losProb β r
  | .nlos => nlosProb β r

theorem linkStateProb_def (β : ℝ) (k : LinkState) (r : ℝ) :
    linkStateProb β k r =
      match k with
      | .los => losProb β r
      | .nlos => nlosProb β r := by rfl

@[simp]
theorem linkStateProb_los (β r : ℝ) : linkStateProb β .los r = Real.exp (-β * r) := by rfl

@[simp]
theorem linkStateProb_nlos (β r : ℝ) : linkStateProb β .nlos r = 1 - Real.exp (-β * r) := by rfl

theorem linkStateProb_los_add_nlos (β r : ℝ) :
    linkStateProb β .los r + linkStateProb β .nlos r = 1 := by
  simp

theorem linkStateProb_nonneg {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (k : LinkState) :
    0 ≤ linkStateProb β k r := by
  cases k with
  | los => exact (Real.exp_pos _).le
  | nlos =>
    simp only [linkStateProb_nlos, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem linkStateProb_le_one {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (k : LinkState) :
    linkStateProb β k r ≤ 1 := by
  cases k with
  | los =>
    simp only [linkStateProb_los]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  | nlos =>
    simp only [linkStateProb_nlos]
    linarith [Real.exp_pos (-β * r)]

theorem measurable_linkStateProb (β : ℝ) (k : LinkState) :
    Measurable (linkStateProb β k) := by
  cases k
  · change Measurable (fun r : ℝ ↦ Real.exp (-β * r))
    fun_prop
  · change Measurable (fun r : ℝ ↦ 1 - Real.exp (-β * r))
    fun_prop

/-- Discrete probability distribution on `LinkState` at distance `r` with blockage parameter
`β`. -/
noncomputable def linkStateMeasure (β r : ℝ) : Measure LinkState :=
  ENNReal.ofReal (losProb β r) • Measure.dirac .los +
    ENNReal.ofReal (nlosProb β r) • Measure.dirac .nlos

theorem linkStateMeasure_def (β r : ℝ) :
    linkStateMeasure β r =
      ENNReal.ofReal (losProb β r) • Measure.dirac .los +
        ENNReal.ofReal (nlosProb β r) • Measure.dirac .nlos := by rfl

@[simp]
theorem linkStateMeasure_singleton (β r : ℝ) (k : LinkState) :
    linkStateMeasure β r {k} = ENNReal.ofReal (linkStateProb β k r) := by
  cases k <;> simp [linkStateMeasure_def]

theorem lintegral_linkStateMeasure (β r : ℝ) (f : LinkState → ℝ≥0∞) :
    (∫⁻ k, f k ∂linkStateMeasure β r) =
      ENNReal.ofReal (losProb β r) * f .los + ENNReal.ofReal (nlosProb β r) * f .nlos := by
  rw [linkStateMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ Measurable.of_discrete, lintegral_dirac' _ Measurable.of_discrete,
    smul_eq_mul, smul_eq_mul]

/-- When `0 ≤ β` and `0 ≤ r`, `linkStateMeasure β r` is a probability measure on `LinkState`. -/
theorem isProbabilityMeasure_linkStateMeasure {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    IsProbabilityMeasure (linkStateMeasure β r) := by
  refine ⟨?_⟩
  have h1 : linkStateMeasure β r univ = ∫⁻ _k, 1 ∂linkStateMeasure β r := by simp
  have hlos0 : 0 ≤ losProb β r := (Real.exp_pos _).le
  have hnlos0 : 0 ≤ nlosProb β r := by
    simp only [nlosProb_apply, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  rw [h1, lintegral_linkStateMeasure, mul_one, mul_one, ← ENNReal.ofReal_add hlos0 hnlos0]
  simp [losProb_apply, nlosProb_apply]

/-- Spatial-to-link-state kernel `x ↦ linkStateMeasure β ‖x‖` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def linkStateKernel (β : ℝ) : Kernel (EuclideanSpace ℝ (Fin 2)) LinkState where
  toFun x := linkStateMeasure β ‖x‖
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s _ ↦ ?_)
    have hexpr :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ linkStateMeasure β ‖x‖ s) =
          fun x ↦ ENNReal.ofReal (losProb β ‖x‖) * (Measure.dirac LinkState.los s) +
            ENNReal.ofReal (nlosProb β ‖x‖) * (Measure.dirac LinkState.nlos s) := by
      ext x
      simp [linkStateMeasure_def]
    rw [hexpr]
    have hlos : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ losProb β ‖x‖ :=
      (measurable_linkStateProb β .los).comp measurable_norm
    have hnlos : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ nlosProb β ‖x‖ :=
      (measurable_linkStateProb β .nlos).comp measurable_norm
    exact (hlos.ennreal_ofReal.mul_const _).add (hnlos.ennreal_ofReal.mul_const _)

@[simp]
theorem linkStateKernel_apply (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linkStateKernel β x = linkStateMeasure β ‖x‖ := by rfl

/-- Annular truncation of `linkStateKernel β` on `{x | n ≤ ‖x‖ ∧ ‖x‖ < n + 1}` used to witness
`IsSFiniteKernel (linkStateKernel β)` for arbitrary `β : ℝ`. -/
private noncomputable def linkStateAnnulusKernel (β : ℝ) (n : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin 2)) LinkState where
  toFun := {x : EuclideanSpace ℝ (Fin 2) | (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n + 1 : ℝ)}.piecewise
    (fun x ↦ linkStateMeasure β ‖x‖) (fun _ ↦ 0)
  measurable' := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n + 1 : ℝ)} :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    exact Measurable.piecewise hset (linkStateKernel β).measurable measurable_const

private theorem linkStateAnnulusKernel_apply (β : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    linkStateAnnulusKernel β n x =
      if (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n + 1 : ℝ) then linkStateMeasure β ‖x‖ else 0 := by
  rfl

private instance instIsFiniteKernelLinkStateAnnulus (β : ℝ) (n : ℕ) :
    IsFiniteKernel (linkStateAnnulusKernel β n) := by
  refine ⟨ENNReal.ofReal (Real.exp (|β| * (n + 1 : ℝ)) + 1), ENNReal.ofReal_lt_top, fun x ↦ ?_⟩
  rw [linkStateAnnulusKernel_apply]
  split_ifs with hx
  · have h1 : linkStateMeasure β ‖x‖ univ = ∫⁻ _k, 1 ∂linkStateMeasure β ‖x‖ := by simp
    rw [h1, lintegral_linkStateMeasure, mul_one, mul_one]
    have hlos : losProb β ‖x‖ ≤ Real.exp (|β| * (n + 1 : ℝ)) := by
      simp only [losProb_apply, Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_right (neg_le_abs β) (norm_nonneg x)).trans
        (mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg β))
    have hnlos : nlosProb β ‖x‖ ≤ 1 := by
      simp only [nlosProb_apply]
      linarith [Real.exp_pos (-β * ‖x‖)]
    calc
      ENNReal.ofReal (losProb β ‖x‖) + ENNReal.ofReal (nlosProb β ‖x‖)
          ≤ ENNReal.ofReal (Real.exp (|β| * (n + 1 : ℝ))) + ENNReal.ofReal 1 :=
            add_le_add (ENNReal.ofReal_le_ofReal hlos) (ENNReal.ofReal_le_ofReal hnlos)
      _ = ENNReal.ofReal (Real.exp (|β| * (n + 1 : ℝ)) + 1) := by
            rw [← ENNReal.ofReal_add (Real.exp_nonneg _) zero_le_one]
  · simp

/-- `IsSFiniteKernel` instance for `linkStateKernel`. -/
instance instIsSFiniteKernelLinkState (β : ℝ) : IsSFiniteKernel (linkStateKernel β) := by
  refine ⟨⟨linkStateAnnulusKernel β, inferInstance, ?_⟩⟩
  ext x s
  rw [Kernel.sum_apply, Measure.sum_apply_of_countable]
  have huniq : ∀ n : ℕ, n ≠ ⌊‖x‖⌋₊ → (linkStateAnnulusKernel β n x) s = 0 := by
    intro n hn
    rw [linkStateAnnulusKernel_apply]
    split_ifs with h
    · exact False.elim (hn (Nat.floor_eq_iff (norm_nonneg x) |>.mpr h).symm)
    · simp
  rw [tsum_eq_single ⌊‖x‖⌋₊ huniq, linkStateKernel_apply, linkStateAnnulusKernel_apply]
  have hmem : (⌊‖x‖⌋₊ : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (⌊‖x‖⌋₊ + 1 : ℝ) :=
    ⟨Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one ‖x‖⟩
  simp [hmem]

/-- For `0 ≤ β`, `linkStateKernel β` is a Markov kernel (`P_L(‖x‖) + P_NL(‖x‖) = 1` with
nonnegative weights). -/
theorem isMarkovKernel_linkStateKernel {β : ℝ} (hβ : 0 ≤ β) :
    IsMarkovKernel (linkStateKernel β) :=
  ⟨fun x ↦ isProbabilityMeasure_linkStateMeasure hβ (norm_nonneg x)⟩

/-- Distance-dependent path-loss attenuation `L_k(r) = A_k * r ^ (-α_k)` for link state `k`. -/
noncomputable def pathLossGain (A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) : ℝ :=
  match k with
  | .los => A_L * r ^ (-α_L)
  | .nlos => A_NL * r ^ (-α_NL)

theorem pathLossGain_def (A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) :
    pathLossGain A_L α_L A_NL α_NL k r =
      match k with
      | .los => A_L * r ^ (-α_L)
      | .nlos => A_NL * r ^ (-α_NL) := by rfl

@[simp]
theorem pathLossGain_los (A_L α_L A_NL α_NL r : ℝ) :
    pathLossGain A_L α_L A_NL α_NL .los r = A_L * r ^ (-α_L) := by rfl

@[simp]
theorem pathLossGain_nlos (A_L α_L A_NL α_NL r : ℝ) :
    pathLossGain A_L α_L A_NL α_NL .nlos r = A_NL * r ^ (-α_NL) := by rfl

theorem pathLossGain_pos {A_L α_L A_NL α_NL r : ℝ}
    (hAL : 0 < A_L) (hANL : 0 < A_NL) (hr : 0 < r) (k : LinkState) :
    0 < pathLossGain A_L α_L A_NL α_NL k r := by
  cases k <;> simp only [pathLossGain_los, pathLossGain_nlos] <;>
    exact mul_pos ‹_› (Real.rpow_pos_of_pos hr _)

/-! ### Sectorial Antenna Pattern and Beam-Gain Distribution -/

/-- Sectorial transceiver antenna gain pattern `G_q(φ)` equal to mainlobe gain `M` when `|φ| ≤ θ`
and sidelobe gain `m` otherwise. -/
noncomputable def antennaElementGain (M m θ : ℝ) (_q : AntennaEnd) (φ : ℝ) : ℝ :=
  if |φ| ≤ θ then M else m

theorem antennaElementGain_def (M m θ : ℝ) (q : AntennaEnd) (φ : ℝ) :
    antennaElementGain M m θ q φ = if |φ| ≤ θ then M else m := by rfl

@[simp]
theorem antennaElementGain_apply (M m θ : ℝ) (q : AntennaEnd) (φ : ℝ) :
    antennaElementGain M m θ q φ = if |φ| ≤ θ then M else m := by rfl

/-- End-to-end antenna gain value (`M * M`, `M * m`, or `m * m`) associated with a
`BeamGainPair`. -/
def beamGainValue (M m : ℝ) (g : BeamGainPair) : ℝ :=
  match g with
  | .mainMain => M * M
  | .mainSide => M * m
  | .sideSide => m * m

theorem beamGainValue_def (M m : ℝ) (g : BeamGainPair) :
    beamGainValue M m g =
      match g with
      | .mainMain => M * M
      | .mainSide => M * m
      | .sideSide => m * m := by rfl

@[simp]
theorem beamGainValue_mainMain (M m : ℝ) : beamGainValue M m .mainMain = M * M := by rfl

@[simp]
theorem beamGainValue_mainSide (M m : ℝ) : beamGainValue M m .mainSide = M * m := by rfl

@[simp]
theorem beamGainValue_sideSide (M m : ℝ) : beamGainValue M m .sideSide = m * m := by rfl

theorem beamGainValue_pos {M m : ℝ} (hM : 0 < M) (hm : 0 < m) (g : BeamGainPair) :
    0 < beamGainValue M m g := by
  cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide, beamGainValue_sideSide] <;>
    positivity

/-- Probability mass of each `BeamGainPair` outcome (`θ²/(4π²)`, `θ(2π - θ)/(2π²)`,
`(2π - θ)²/(4π²)`) for mainlobe beamwidth `θ ∈ [0, 2π]`. -/
noncomputable def beamGainProb (θ : ℝ) (g : BeamGainPair) : ℝ :=
  match g with
  | .mainMain => θ ^ 2 / (4 * π ^ 2)
  | .mainSide => θ * (2 * π - θ) / (2 * π ^ 2)
  | .sideSide => (2 * π - θ) ^ 2 / (4 * π ^ 2)

theorem beamGainProb_def (θ : ℝ) (g : BeamGainPair) :
    beamGainProb θ g =
      match g with
      | .mainMain => θ ^ 2 / (4 * π ^ 2)
      | .mainSide => θ * (2 * π - θ) / (2 * π ^ 2)
      | .sideSide => (2 * π - θ) ^ 2 / (4 * π ^ 2) := by rfl

@[simp]
theorem beamGainProb_mainMain (θ : ℝ) : beamGainProb θ .mainMain = θ ^ 2 / (4 * π ^ 2) := by rfl

@[simp]
theorem beamGainProb_mainSide (θ : ℝ) :
    beamGainProb θ .mainSide = θ * (2 * π - θ) / (2 * π ^ 2) := by rfl

@[simp]
theorem beamGainProb_sideSide (θ : ℝ) :
    beamGainProb θ .sideSide = (2 * π - θ) ^ 2 / (4 * π ^ 2) := by rfl

theorem beamGainProb_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) (g : BeamGainPair) :
    0 ≤ beamGainProb θ g := by
  have hπ : 0 < π := Real.pi_pos
  cases g <;> simp only [beamGainProb_mainMain, beamGainProb_mainSide, beamGainProb_sideSide] <;>
    positivity

@[simp]
theorem sum_beamGainProb (θ : ℝ) :
    (∑ g : BeamGainPair, beamGainProb θ g) = 1 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hlist : (Finset.univ : Finset BeamGainPair) = {.mainMain, .mainSide, .sideSide} := rfl
  rw [hlist]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, beamGainProb_mainMain, beamGainProb_mainSide,
    beamGainProb_sideSide, or_self]
  field_simp [hπ]
  ring

/-- Discrete measure on `BeamGainPair` weighted by `beamGainProb θ`. -/
noncomputable def beamGainMeasure (θ : ℝ) : Measure BeamGainPair :=
  ENNReal.ofReal (beamGainProb θ .mainMain) • Measure.dirac .mainMain +
    ENNReal.ofReal (beamGainProb θ .mainSide) • Measure.dirac .mainSide +
    ENNReal.ofReal (beamGainProb θ .sideSide) • Measure.dirac .sideSide

theorem beamGainMeasure_def (θ : ℝ) :
    beamGainMeasure θ =
      ENNReal.ofReal (beamGainProb θ .mainMain) • Measure.dirac .mainMain +
        ENNReal.ofReal (beamGainProb θ .mainSide) • Measure.dirac .mainSide +
        ENNReal.ofReal (beamGainProb θ .sideSide) • Measure.dirac .sideSide := by rfl

@[simp]
theorem beamGainMeasure_singleton (θ : ℝ) (g : BeamGainPair) :
    beamGainMeasure θ {g} = ENNReal.ofReal (beamGainProb θ g) := by
  cases g <;> simp [beamGainMeasure_def]

theorem lintegral_beamGainMeasure (θ : ℝ) (f : BeamGainPair → ℝ≥0∞) :
    (∫⁻ g, f g ∂beamGainMeasure θ) =
      ∑ g : BeamGainPair, ENNReal.ofReal (beamGainProb θ g) * f g := by
  have hlist : (Finset.univ : Finset BeamGainPair) = {.mainMain, .mainSide, .sideSide} := rfl
  rw [beamGainMeasure_def, hlist]
  simp only [lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul, Finset.mem_insert,
    Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, or_self]
  ac_rfl

/-- `IsFiniteMeasure` instance for `beamGainMeasure`. -/
instance instIsFiniteMeasureBeamGain (θ : ℝ) : IsFiniteMeasure (beamGainMeasure θ) := by
  refine ⟨?_⟩
  have h1 : beamGainMeasure θ univ = ∫⁻ _g, 1 ∂beamGainMeasure θ := by simp
  rw [h1, lintegral_beamGainMeasure]
  exact ENNReal.sum_lt_top.mpr (fun _ _ ↦ by simp)

/-- When `θ ∈ [0, 2π]`, `beamGainMeasure θ` is a probability measure on `BeamGainPair`. -/
theorem isProbabilityMeasure_beamGainMeasure {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) :
    IsProbabilityMeasure (beamGainMeasure θ) := by
  refine ⟨?_⟩
  have h1 : beamGainMeasure θ univ = ∫⁻ _g, 1 ∂beamGainMeasure θ := by simp
  rw [h1, lintegral_beamGainMeasure]
  simp only [mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ beamGainProb_nonneg hθ0 hθ2π g),
    sum_beamGainProb, ENNReal.ofReal_one]

/-- Uniform probability measure on `[0, 2π)` modeling a random off-boresight angle `φ ∈ [0, 2π)`. -/
noncomputable def boresightUniformMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure ℝ).restrict (Ico 0 (2 * π))

theorem boresightUniformMeasure_def :
    boresightUniformMeasure =
      ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure ℝ).restrict (Ico 0 (2 * π)) := by rfl

/-- Product uniform probability measure on `[0, 2π) × [0, 2π)` for independent transmit and receive
off-boresight angles `(φ_T, φ_R)`. -/
noncomputable def boresightUniformPairMeasure : Measure (ℝ × ℝ) :=
  boresightUniformMeasure.prod boresightUniformMeasure

theorem boresightUniformPairMeasure_def :
    boresightUniformPairMeasure =
      boresightUniformMeasure.prod boresightUniformMeasure := by rfl

private theorem boresightUniformMeasure_mainlobe {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) :
    boresightUniformMeasure {φ : ℝ | |φ| ≤ θ} = ENNReal.ofReal (θ / (2 * π)) := by
  have hπ : 0 < 2 * π := by positivity
  simp only [boresightUniformMeasure_def, smul_apply, Measure.restrict_apply',
    measurableSet_Ico, smul_eq_mul]
  have hset : {φ : ℝ | |φ| ≤ θ} ∩ Ico 0 (2 * π) = Ico 0 θ ∪ (if θ = 2 * π then ∅ else {θ}) := by
    ext φ
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ico, mem_union]
    constructor
    · rintro ⟨habs, h0, hlt⟩
      rw [abs_of_nonneg h0] at habs
      rcases lt_or_eq_of_le habs with hltθ | rfl
      · exact Or.inl ⟨h0, hltθ⟩
      · right
        have hne : φ ≠ 2 * π := ne_of_lt hlt
        simp [hne]
    · rintro (⟨h0, hltθ⟩ | hsing)
      · exact ⟨by rw [abs_of_nonneg h0]; exact hltθ.le, h0, lt_of_lt_of_le hltθ hθ2π⟩
      · split_ifs at hsing with heq
        · exact False.elim hsing
        · rw [mem_singleton_iff] at hsing
          subst hsing
          exact ⟨by rw [abs_of_nonneg hθ0], hθ0, lt_of_le_of_ne hθ2π heq⟩
  have hvol : (volume : Measure ℝ) ({φ : ℝ | |φ| ≤ θ} ∩ Ico 0 (2 * π)) = ENNReal.ofReal θ := by
    rw [hset]
    split_ifs with heq
    · simp [Real.volume_Ico]
    · have hdisj : Disjoint (Ico 0 θ) {θ} := by
        rw [Set.disjoint_singleton_right]
        simp
      rw [measure_union hdisj (measurableSet_singleton θ), Real.volume_Ico, sub_zero,
        Real.volume_singleton, add_zero]
  rw [hvol, ← ENNReal.ofReal_mul (inv_nonneg.mpr hπ.le), inv_mul_eq_div]

private theorem boresightUniformMeasure_sidelobe {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π) :
    boresightUniformMeasure {φ : ℝ | ¬ |φ| ≤ θ} = ENNReal.ofReal ((2 * π - θ) / (2 * π)) := by
  have hπ : 0 < 2 * π := by positivity
  have huniv : boresightUniformMeasure univ = 1 := by
    simp only [boresightUniformMeasure_def, smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ico, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hπ.le),
      inv_mul_cancel₀ hπ.ne', ENNReal.ofReal_one]
  have hmeas : MeasurableSet {φ : ℝ | |φ| ≤ θ} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hcompl : {φ : ℝ | ¬ |φ| ≤ θ} = {φ : ℝ | |φ| ≤ θ}ᶜ := rfl
  rw [hcompl, measure_compl hmeas (by rw [boresightUniformMeasure_mainlobe hθ0 hθ2π]; simp),
    huniv, boresightUniformMeasure_mainlobe hθ0 hθ2π, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (div_nonneg hθ0 hπ.le)]
  congr 1
  field_simp [hπ.ne']

/-- `IsProbabilityMeasure` instance for `boresightUniformMeasure`. -/
instance instIsProbabilityMeasureBoresightUniform :
    IsProbabilityMeasure boresightUniformMeasure := by
  refine ⟨?_⟩
  have hπ : 0 < 2 * π := by positivity
  simp only [boresightUniformMeasure_def, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hπ.le),
    inv_mul_cancel₀ hπ.ne', ENNReal.ofReal_one]

/-- `IsProbabilityMeasure` instance for `boresightUniformPairMeasure`. -/
instance instIsProbabilityMeasureBoresightUniformPair :
    IsProbabilityMeasure boresightUniformPairMeasure := by
  unfold boresightUniformPairMeasure
  infer_instance

/-- Under independent uniform off-boresight angles `(φ_T, φ_R)` on `[0, 2π) × [0, 2π)` with
`0 < m < M` and `θ ∈ [0, 2π]`, the composite link antenna gain `G_T(φ_T) * G_R(φ_R)` takes each
value `beamGainValue M m g` with exact probability `beamGainProb θ g`. -/
theorem boresightUniformPairMeasure_real_beamGainValue
    {M m θ : ℝ} (hm : 0 < m) (hMm : m < M) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (g : BeamGainPair) :
    boresightUniformPairMeasure.real
        {p : ℝ × ℝ |
          antennaElementGain M m θ .tx p.1 * antennaElementGain M m θ .rx p.2 =
            beamGainValue M m g} =
      beamGainProb θ g := by
  have hπ : 0 < 2 * π := by positivity
  have hM0 : 0 < M := hm.trans hMm
  have hmeasL : MeasurableSet {φ : ℝ | |φ| ≤ θ} :=
    measurableSet_le continuous_abs.measurable measurable_const
  cases g with
  | mainMain =>
    have hset :
        {p : ℝ × ℝ |
            antennaElementGain M m θ .tx p.1 * antennaElementGain M m θ .rx p.2 = M * M} =
          {φ : ℝ | |φ| ≤ θ} ×ˢ {φ : ℝ | |φ| ≤ θ} := by
      ext ⟨φ₁, φ₂⟩
      simp only [Set.mem_ofPred_eq, antennaElementGain_apply, mem_prod]
      by_cases h₁ : |φ₁| ≤ θ <;> by_cases h₂ : |φ₂| ≤ θ <;>
        simp only [h₁, h₂, ↓reduceIte, and_true, and_false, iff_false]
      · intro h; nlinarith
      · intro h; nlinarith
      · intro h; nlinarith
    rw [measureReal_def, beamGainValue_mainMain, hset, boresightUniformPairMeasure_def,
      Measure.prod_prod, boresightUniformMeasure_mainlobe hθ0 hθ2π,
      ← ENNReal.ofReal_mul (div_nonneg hθ0 hπ.le),
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hθ0 hπ.le) (div_nonneg hθ0 hπ.le)),
      beamGainProb_mainMain]
    field_simp [Real.pi_ne_zero]
    ring
  | mainSide =>
    have hset :
        {p : ℝ × ℝ |
            antennaElementGain M m θ .tx p.1 * antennaElementGain M m θ .rx p.2 = M * m} =
          ({φ : ℝ | |φ| ≤ θ} ×ˢ {φ : ℝ | ¬ |φ| ≤ θ}) ∪
            ({φ : ℝ | ¬ |φ| ≤ θ} ×ˢ {φ : ℝ | |φ| ≤ θ}) := by
      ext ⟨φ₁, φ₂⟩
      simp only [Set.mem_ofPred_eq, antennaElementGain_apply, mem_union, mem_prod]
      by_cases h₁ : |φ₁| ≤ θ <;> by_cases h₂ : |φ₂| ≤ θ <;>
        simp only [h₁, h₂, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true,
          and_false, or_false, false_or, iff_true, iff_false]
      · intro h; nlinarith
      · ring
      · intro h; nlinarith
    have hdisj :
        Disjoint ({φ : ℝ | |φ| ≤ θ} ×ˢ {φ : ℝ | ¬ |φ| ≤ θ})
          ({φ : ℝ | ¬ |φ| ≤ θ} ×ˢ {φ : ℝ | |φ| ≤ θ}) := by
      rw [Set.disjoint_left]
      rintro ⟨φ₁, φ₂⟩ ⟨h₁, _⟩ ⟨h₁', _⟩
      exact h₁' h₁
    rw [measureReal_def, beamGainValue_mainSide, hset,
      measure_union hdisj (hmeasL.compl.prod hmeasL), boresightUniformPairMeasure_def,
      Measure.prod_prod, Measure.prod_prod, boresightUniformMeasure_mainlobe hθ0 hθ2π,
      boresightUniformMeasure_sidelobe hθ0 hθ2π]
    have hsub : 0 ≤ (2 * π - θ) / (2 * π) := div_nonneg (sub_nonneg.mpr hθ2π) hπ.le
    have hdiv0 : 0 ≤ θ / (2 * π) := div_nonneg hθ0 hπ.le
    rw [← ENNReal.ofReal_mul hdiv0, ← ENNReal.ofReal_mul hsub,
      ← ENNReal.ofReal_add (mul_nonneg hdiv0 hsub) (mul_nonneg hsub hdiv0),
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hdiv0 hsub) (mul_nonneg hsub hdiv0)),
      beamGainProb_mainSide]
    field_simp [Real.pi_ne_zero]
    ring
  | sideSide =>
    have hset :
        {p : ℝ × ℝ |
            antennaElementGain M m θ .tx p.1 * antennaElementGain M m θ .rx p.2 = m * m} =
          {φ : ℝ | ¬ |φ| ≤ θ} ×ˢ {φ : ℝ | ¬ |φ| ≤ θ} := by
      ext ⟨φ₁, φ₂⟩
      simp only [Set.mem_ofPred_eq, antennaElementGain_apply, mem_prod]
      by_cases h₁ : |φ₁| ≤ θ <;> by_cases h₂ : |φ₂| ≤ θ <;>
        simp only [h₁, h₂, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true,
          and_false, iff_false]
      · intro h; nlinarith
      · intro h; nlinarith
      · intro h; nlinarith
    have hsub : 0 ≤ (2 * π - θ) / (2 * π) := div_nonneg (sub_nonneg.mpr hθ2π) hπ.le
    rw [measureReal_def, beamGainValue_sideSide, hset, boresightUniformPairMeasure_def,
      Measure.prod_prod, boresightUniformMeasure_sidelobe hθ0 hθ2π,
      ← ENNReal.ofReal_mul hsub, ENNReal.toReal_ofReal (mul_nonneg hsub hsub),
      beamGainProb_sideSide]
    field_simp [Real.pi_ne_zero]
    ring

end Papers.arxiv_2201_01037
