module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Timothy McNamara,
   Amritanshu Pandey, Larry Pileggi, "Actionable Three-Phase Infeasibility Optimization with
   Varying Slack Sources", arXiv:2212.03024, https://arxiv.org/abs/2212.03024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03024.ReactiveEquivalence
public import Papers.arxiv_2212_03024.Optimality

/-!
# Concrete Three-Phase Stressed Feeder Benchmark and Capacitor Restoration

Concrete non-degenerate two-bus, three-phase inductive distribution feeder benchmark under utility
operational voltage limits `[0.95, 1.05]` p.u., verifying joint non-vacuity of the TPIA
feasibility, equivalence, global existence, and LICQ regularity theorems, as well as shunt-capacitor
power-flow restoration, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_03024.stressedTwoBusNetwork`: two-bus, three-phase inductive feeder with
  series susceptance `2` p.u. per phase and heavy reactive load `0.6` p.u. per phase at bus `1`.
- `Papers.arxiv_2212_03024.utilityVoltageBounds`: uniform `[0.95, 1.05]` p.u. utility voltage
  magnitude bounds across all buses and phases.
- `Papers.arxiv_2212_03024.flatUnitVoltage`: flat `1.0 + 0i` p.u. three-phase voltage profile.
- `Papers.arxiv_2212_03024.capacitorRestoreSusceptance`,
  `Papers.arxiv_2212_03024.capacitorRestoreSlackAdmittance`,
  `Papers.arxiv_2212_03024.capacitorRestoreSlackPower`,
  `Papers.arxiv_2212_03024.capacitorRestoreSlackCurrent`: shunt-capacitor and equivalent
  slack injections at bus `1`.
- `Papers.arxiv_2212_03024.not_exists_isBoundedPowerFlowSolution_stressedTwoBusNetwork`: proof
  that the stressed feeder admits no AC power-flow solution within `[0.95, 1.05]` p.u.
- `Papers.arxiv_2212_03024.isBoundedTpiaBFeasible_stressedTwoBusNetwork`,
  `Papers.arxiv_2212_03024.satisfiesSusceptanceBounds_capacitorRestoreSusceptance`,
  `Papers.arxiv_2212_03024.isSusceptanceBoundedTpiaBFeasible_stressedTwoBusNetwork`,
  `Papers.arxiv_2212_03024.isBoundedTpiaGBFeasible_stressedTwoBusNetwork`,
  `Papers.arxiv_2212_03024.isBoundedTpiaQFeasible_stressedTwoBusNetwork`,
  `Papers.arxiv_2212_03024.isBoundedTpiaPQFeasible_stressedTwoBusNetwork`,
  `Papers.arxiv_2212_03024.isBoundedTpiaIFeasible_stressedTwoBusNetwork`,
  `Papers.arxiv_2212_03024.tpiaINLP_hasLICQ_stressedTwoBusNetwork`,
  `Papers.arxiv_2212_03024.exists_globalMin_stressedTwoBusNetwork`: joint non-vacuity of bounded
  and susceptance-rated TPIA feasibility, LICQ, and global minimum existence on the stressed feeder.
- `Papers.arxiv_2212_03024.le_sInf_boundedTpiaPQObj_stressedTwoBusNetwork`: analytical strictly
  positive lower bound `(12 / 25) * α` on the optimal TPIA objective value.
- `Papers.arxiv_2212_03024.isBoundedPowerFlowSolution_withCapacitorUpgrade_stressedTwoBusNetwork`:
  proof that installing the TPIA-B shunt capacitors restores a zero-slack `[0.95, 1.05]` p.u. AC
  power-flow solution.
- `Papers.arxiv_2212_03024.exists_primal_dual_step_damping_stressedTwoBusNetwork`: concrete
  instantiation of joint primal-dual diode-inspired step-size damping at `flatUnitVoltage`.

## Source correspondence

Corresponds to `conference_101719.tex` (`arXiv:2212.03024`):
- Section II-B: joint primal-dual step-size damping at `flatUnitVoltage`
  (`exists_primal_dual_step_damping_stressedTwoBusNetwork`).
- Section V-B (`Reactive Power Compensation Use-Case`): utility `[0.95, 1.05]` p.u. operational
  voltage bounds, infeasibility without reactive compensation, susceptance-rated TPIA-B reactive
  compensation sizing (`satisfiesSusceptanceBounds_capacitorRestoreSusceptance`,
  `isSusceptanceBoundedTpiaBFeasible_stressedTwoBusNetwork`), and zero-slack power-flow restoration
  after installing shunt capacitors.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_03024

/-! ### Concrete two-bus three-phase stressed feeder and utility bounds -/

/-- Two-bus, three-phase lossless inductive distribution feeder (`n = 2`) with series branch
susceptance `2` p.u. per phase (`B_{00} = B_{11} = -2`, `B_{01} = B_{10} = 2`), zero active load,
and heavy reactive load `Q = 3 / 5` p.u. per phase at bus `1`. -/
noncomputable def stressedTwoBusNetwork : ThreePhaseNetwork 2 :=
  ThreePhaseNetwork.ofPerPhase
    0
    (Matrix.of fun i j ↦ if i = j then (-2 : ℝ) else 2)
    0
    (fun m _ ↦ if m = 1 then (3 / 5 : ℝ) else 0)

/-- Explicit unfolding of `stressedTwoBusNetwork`. -/
lemma stressedTwoBusNetwork_def :
    stressedTwoBusNetwork =
      ThreePhaseNetwork.ofPerPhase
        0
        (Matrix.of fun i j ↦ if i = j then (-2 : ℝ) else 2)
        0
        (fun m _ ↦ if m = 1 then (3 / 5 : ℝ) else 0) := rfl

/-- Standard utility operational voltage magnitude bounds `[0.95, 1.05]` p.u. across `2` buses and
all three electrical phases. -/
noncomputable def utilityVoltageBounds : VoltageBounds 2 :=
  uniformVoltageBounds 2 (95 / 100) (105 / 100)

/-- Explicit unfolding of `utilityVoltageBounds`. -/
lemma utilityVoltageBounds_def :
    utilityVoltageBounds = uniformVoltageBounds 2 (95 / 100) (105 / 100) := rfl

/-- Flat `1.0 + 0i` p.u. three-phase voltage profile across `2` buses. -/
def flatUnitVoltage : RectangularVoltage 2 :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ 0⟩

/-- Explicit unfolding of `flatUnitVoltage`. -/
lemma flatUnitVoltage_def :
    flatUnitVoltage = ⟨fun _ _ ↦ 1, fun _ _ ↦ 0⟩ := rfl

@[simp] lemma flatUnitVoltage_re (m : Fin 2) (φ : Phase) : flatUnitVoltage.re m φ = 1 := rfl
@[simp] lemma flatUnitVoltage_im (m : Fin 2) (φ : Phase) : flatUnitVoltage.im m φ = 0 := rfl

@[simp] lemma voltageMagSq_flatUnitVoltage (m : Fin 2) (φ : Phase) :
    voltageMagSq flatUnitVoltage m φ = 1 := by
  simp [voltageMagSq_def]

/-- `flatUnitVoltage` is nonvanishing at every bus and phase. -/
theorem isNonvanishingVoltage_flatUnitVoltage : IsNonvanishingVoltage flatUnitVoltage := by
  intro m φ
  simp

/-- `flatUnitVoltage` strictly satisfies the `[0.95, 1.05]` p.u. utility voltage bounds. -/
theorem strictlySatisfiesVoltageBounds_flatUnitVoltage :
    StrictlySatisfiesVoltageBounds utilityVoltageBounds flatUnitVoltage := by
  intro m φ
  rw [utilityVoltageBounds_def]
  simp only [uniformVoltageBounds_vLower, uniformVoltageBounds_vUpper,
    voltageMagSq_flatUnitVoltage]
  constructor <;> norm_num

/-- `flatUnitVoltage` satisfies the `[0.95, 1.05]` p.u. utility voltage bounds. -/
theorem satisfiesVoltageBounds_flatUnitVoltage :
    SatisfiesVoltageBounds utilityVoltageBounds flatUnitVoltage :=
  strictlySatisfiesVoltageBounds_flatUnitVoltage.satisfiesVoltageBounds

/-- Shunt capacitor susceptance profile installing `3 / 5` p.u. capacitive susceptance on every
phase at bus `1` and `0` at bus `0`. -/
noncomputable def capacitorRestoreSusceptance : Fin 2 → Phase → ℝ :=
  fun m _ ↦ if m = 1 then (3 / 5 : ℝ) else 0

/-- Purely capacitive `SlackAdmittance 2` profile for `capacitorRestoreSusceptance`. -/
noncomputable def capacitorRestoreSlackAdmittance : SlackAdmittance 2 :=
  SlackAdmittance.ofSusceptance capacitorRestoreSusceptance

/-- Purely reactive `SlackPower 2` profile injecting `3 / 5` p.u. reactive power at bus `1`. -/
noncomputable def capacitorRestoreSlackPower : SlackPower 2 :=
  SlackPower.ofReactive capacitorRestoreSusceptance

/-- Equivalent rectangular `SlackCurrent 2` profile injecting `-3 / 5` p.u. imaginary current at
bus `1`. -/
noncomputable def capacitorRestoreSlackCurrent : SlackCurrent 2 :=
  ⟨fun _ _ ↦ 0, fun m _ ↦ if m = 1 then (-3 / 5 : ℝ) else 0⟩

/-! ### KCL evaluation and power-flow infeasibility on the stressed feeder -/

private lemma kclMismatchRe_stressedTwoBusNetwork (V : RectangularVoltage 2) (φ : Phase) :
    kclMismatchRe stressedTwoBusNetwork V 1 φ =
      2 * (V.im 1 φ - V.im 0 φ) + (3 / 5) * V.im 1 φ / voltageMagSq V 1 φ := by
  rw [stressedTwoBusNetwork_def, kclMismatchRe_ofPerPhase, nlCurrentRe_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.zero_apply, Matrix.of_apply,
    Pi.zero_apply, zero_mul, ↓reduceIte, one_ne_zero, zero_add]
  ring

private lemma kclMismatchIm_stressedTwoBusNetwork (V : RectangularVoltage 2) (φ : Phase) :
    kclMismatchIm stressedTwoBusNetwork V 1 φ =
      2 * (V.re 0 φ - V.re 1 φ) - (3 / 5) * V.re 1 φ / voltageMagSq V 1 φ := by
  rw [stressedTwoBusNetwork_def, kclMismatchIm_ofPerPhase, nlCurrentIm_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.zero_apply, Matrix.of_apply,
    Pi.zero_apply, zero_mul, ↓reduceIte, one_ne_zero, add_zero]
  ring

private lemma kclMismatchRe_stressedTwoBusNetwork_zero (V : RectangularVoltage 2) (φ : Phase) :
    kclMismatchRe stressedTwoBusNetwork V 0 φ = 2 * (V.im 0 φ - V.im 1 φ) := by
  rw [stressedTwoBusNetwork_def, kclMismatchRe_ofPerPhase, nlCurrentRe_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.zero_apply, Matrix.of_apply,
    Pi.zero_apply, zero_mul, ↓reduceIte, zero_ne_one, add_zero, zero_div]
  ring

private lemma kclMismatchIm_stressedTwoBusNetwork_zero (V : RectangularVoltage 2) (φ : Phase) :
    kclMismatchIm stressedTwoBusNetwork V 0 φ = 2 * (V.re 1 φ - V.re 0 φ) := by
  rw [stressedTwoBusNetwork_def, kclMismatchIm_ofPerPhase, nlCurrentIm_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.zero_apply, Matrix.of_apply,
    Pi.zero_apply, zero_mul, ↓reduceIte, zero_ne_one, add_zero, sub_zero, zero_div]
  ring

private lemma bus1_reactive_balance_of_tpiaPQ {V : RectangularVoltage 2} {s : SlackPower 2}
    (hFeas : IsBoundedTpiaPQFeasible stressedTwoBusNetwork utilityVoltageBounds V s)
    (φ : Phase) :
    (95 / 100 : ℝ) ^ 2 + (3 / 5 - s.qSlack 1 φ) ≤ (105 / 100 : ℝ) ^ 2 := by
  obtain ⟨hBounds, hV, hKCL⟩ := hFeas
  have hV1 : 0 < voltageMagSq V 1 φ := hV 1 φ
  have hne : voltageMagSq V 1 φ ≠ 0 := hV1.ne'
  obtain ⟨hRe, hIm⟩ := hKCL 1 φ
  rw [kclMismatchRe_stressedTwoBusNetwork, tpiaPQCurrentRe_def, nlCurrentRe_def,
    sub_eq_zero] at hRe
  rw [kclMismatchIm_stressedTwoBusNetwork, tpiaPQCurrentIm_def, nlCurrentIm_def,
    sub_eq_zero] at hIm
  have hRe' : 2 * (V.im 1 φ - V.im 0 φ) * voltageMagSq V 1 φ + (3 / 5) * V.im 1 φ =
      s.pSlack 1 φ * V.re 1 φ + s.qSlack 1 φ * V.im 1 φ := by
    have hmul := congrArg (· * voltageMagSq V 1 φ) hRe
    rw [add_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at hmul
    exact hmul
  have hIm' : 2 * (V.re 0 φ - V.re 1 φ) * voltageMagSq V 1 φ - (3 / 5) * V.re 1 φ =
      s.pSlack 1 φ * V.im 1 φ - s.qSlack 1 φ * V.re 1 φ := by
    have hmul := congrArg (· * voltageMagSq V 1 φ) hIm
    rw [sub_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at hmul
    exact hmul
  have hComb :
      (2 * (voltageMagSq V 1 φ - (V.re 0 φ * V.re 1 φ + V.im 0 φ * V.im 1 φ)) +
        (3 / 5 - s.qSlack 1 φ)) * voltageMagSq V 1 φ = 0 := by
    calc
      (2 * (voltageMagSq V 1 φ - (V.re 0 φ * V.re 1 φ + V.im 0 φ * V.im 1 φ)) +
          (3 / 5 - s.qSlack 1 φ)) * voltageMagSq V 1 φ
        = (2 * ((V.re 1 φ) ^ 2 + (V.im 1 φ) ^ 2 -
            (V.re 0 φ * V.re 1 φ + V.im 0 φ * V.im 1 φ)) +
            (3 / 5 - s.qSlack 1 φ)) * ((V.re 1 φ) ^ 2 + (V.im 1 φ) ^ 2) := by
          rw [voltageMagSq_def]
      _ = (2 * (V.im 1 φ - V.im 0 φ) * ((V.re 1 φ) ^ 2 + (V.im 1 φ) ^ 2) +
            (3 / 5) * V.im 1 φ) * V.im 1 φ -
          (2 * (V.re 0 φ - V.re 1 φ) * ((V.re 1 φ) ^ 2 + (V.im 1 φ) ^ 2) -
            (3 / 5) * V.re 1 φ) * V.re 1 φ -
          ((s.pSlack 1 φ * V.re 1 φ + s.qSlack 1 φ * V.im 1 φ) * V.im 1 φ -
            (s.pSlack 1 φ * V.im 1 φ - s.qSlack 1 φ * V.re 1 φ) * V.re 1 φ) := by
          ring
      _ = (2 * (V.im 1 φ - V.im 0 φ) * voltageMagSq V 1 φ + (3 / 5) * V.im 1 φ) * V.im 1 φ -
          (2 * (V.re 0 φ - V.re 1 φ) * voltageMagSq V 1 φ - (3 / 5) * V.re 1 φ) * V.re 1 φ -
          ((s.pSlack 1 φ * V.re 1 φ + s.qSlack 1 φ * V.im 1 φ) * V.im 1 φ -
            (s.pSlack 1 φ * V.im 1 φ - s.qSlack 1 φ * V.re 1 φ) * V.re 1 φ) := by
          rw [voltageMagSq_def]
      _ = 0 := by rw [hRe', hIm']; ring
  have hBal :
      2 * (voltageMagSq V 1 φ - (V.re 0 φ * V.re 1 φ + V.im 0 φ * V.im 1 φ)) +
        (3 / 5 - s.qSlack 1 φ) = 0 :=
    (mul_eq_zero.mp hComb).resolve_right hne
  have hCS :
      2 * (V.re 0 φ * V.re 1 φ + V.im 0 φ * V.im 1 φ) ≤
        voltageMagSq V 0 φ + voltageMagSq V 1 φ := by
    have hsq : 0 ≤ (V.re 0 φ - V.re 1 φ) ^ 2 + (V.im 0 φ - V.im 1 φ) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [voltageMagSq_def, voltageMagSq_def]
    linarith
  have hLo1 : (95 / 100 : ℝ) ^ 2 ≤ voltageMagSq V 1 φ := by
    simpa [utilityVoltageBounds_def] using (hBounds 1 φ).1
  have hHi0 : voltageMagSq V 0 φ ≤ (105 / 100 : ℝ) ^ 2 := by
    simpa [utilityVoltageBounds_def] using (hBounds 0 φ).2
  linarith

/-- Without reactive power compensation, `stressedTwoBusNetwork` admits no AC power-flow solution
satisfying the `[0.95, 1.05]` p.u. operational voltage magnitude limits. -/
theorem not_exists_isBoundedPowerFlowSolution_stressedTwoBusNetwork :
    ¬ ∃ V : RectangularVoltage 2,
      IsBoundedPowerFlowSolution stressedTwoBusNetwork utilityVoltageBounds V := by
  rintro ⟨V, hPF⟩
  have hPQ : IsBoundedTpiaPQFeasible stressedTwoBusNetwork utilityVoltageBounds V 0 := by
    rw [isBoundedTpiaPQFeasible_iff_isBoundedPowerFlowSolution_withPowerUpgrade,
      ThreePhaseNetwork.withPowerUpgrade_zero]
    exact hPF
  have hIneq := bus1_reactive_balance_of_tpiaPQ hPQ phaseA
  simp only [SlackPower.zero_qSlack, Pi.zero_apply, sub_zero] at hIneq
  norm_num at hIneq

/-! ### Joint non-vacuity of TPIA formulations, LICQ, and global existence -/

/-- `(flatUnitVoltage, capacitorRestoreSusceptance)` is a voltage-bounded TPIA-B feasible
solution on `stressedTwoBusNetwork` under `utilityVoltageBounds`. -/
theorem isBoundedTpiaBFeasible_stressedTwoBusNetwork :
    IsBoundedTpiaBFeasible stressedTwoBusNetwork utilityVoltageBounds
      flatUnitVoltage capacitorRestoreSusceptance := by
  refine ⟨satisfiesVoltageBounds_flatUnitVoltage, isNonvanishingVoltage_flatUnitVoltage, ?_⟩
  intro m φ
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [kclMismatchRe_stressedTwoBusNetwork_zero, kclMismatchIm_stressedTwoBusNetwork_zero,
      tpiaGBCurrentRe_def, tpiaGBCurrentIm_def]
    simp [capacitorRestoreSusceptance]
  · rw [kclMismatchRe_stressedTwoBusNetwork, kclMismatchIm_stressedTwoBusNetwork,
      tpiaGBCurrentRe_def, tpiaGBCurrentIm_def]
    simp only [flatUnitVoltage_re, flatUnitVoltage_im, voltageMagSq_flatUnitVoltage,
      SlackAdmittance.ofSusceptance_gSlack, SlackAdmittance.ofSusceptance_bSlack,
      capacitorRestoreSusceptance, Pi.zero_apply, ↓reduceIte, sub_self, mul_zero, zero_add,
      div_one, neg_zero, mul_one]
    constructor <;> norm_num

/-- `capacitorRestoreSusceptance` lies within the uniform `[0, 1]` p.u. shunt susceptance rating
bounds across all buses and phases. -/
theorem satisfiesSusceptanceBounds_capacitorRestoreSusceptance :
    SatisfiesSusceptanceBounds (uniformSusceptanceBounds 2 0 1) capacitorRestoreSusceptance := by
  intro m φ
  simp only [uniformSusceptanceBounds_bLower, uniformSusceptanceBounds_bUpper,
    capacitorRestoreSusceptance]
  split_ifs <;> constructor <;> norm_num

/-- `(flatUnitVoltage, capacitorRestoreSusceptance)` is a susceptance-rated voltage-bounded
TPIA-B feasible solution on `stressedTwoBusNetwork` under `utilityVoltageBounds` and
`uniformSusceptanceBounds 2 0 1`. -/
theorem isSusceptanceBoundedTpiaBFeasible_stressedTwoBusNetwork :
    IsSusceptanceBoundedTpiaBFeasible stressedTwoBusNetwork utilityVoltageBounds
      (uniformSusceptanceBounds 2 0 1) flatUnitVoltage capacitorRestoreSusceptance :=
  ⟨isBoundedTpiaBFeasible_stressedTwoBusNetwork,
    satisfiesSusceptanceBounds_capacitorRestoreSusceptance⟩

/-- `(flatUnitVoltage, capacitorRestoreSlackAdmittance)` is a voltage-bounded TPIA-GB feasible
solution on `stressedTwoBusNetwork`. -/
theorem isBoundedTpiaGBFeasible_stressedTwoBusNetwork :
    IsBoundedTpiaGBFeasible stressedTwoBusNetwork utilityVoltageBounds
      flatUnitVoltage capacitorRestoreSlackAdmittance :=
  isBoundedTpiaBFeasible_stressedTwoBusNetwork

/-- `(flatUnitVoltage, capacitorRestoreSusceptance)` is a voltage-bounded TPIA-Q feasible
solution on `stressedTwoBusNetwork`. -/
theorem isBoundedTpiaQFeasible_stressedTwoBusNetwork :
    IsBoundedTpiaQFeasible stressedTwoBusNetwork utilityVoltageBounds
      flatUnitVoltage capacitorRestoreSusceptance := by
  have h := (isBoundedTpiaPQFeasible_slackAdmittanceEquivPower_iff
    stressedTwoBusNetwork utilityVoltageBounds flatUnitVoltage
    isNonvanishingVoltage_flatUnitVoltage capacitorRestoreSlackAdmittance).mpr
    isBoundedTpiaGBFeasible_stressedTwoBusNetwork
  have hEq : slackAdmittanceEquivPower flatUnitVoltage isNonvanishingVoltage_flatUnitVoltage
      capacitorRestoreSlackAdmittance = capacitorRestoreSlackPower := by
    ext m φ <;> simp [capacitorRestoreSlackAdmittance, capacitorRestoreSlackPower,
      capacitorRestoreSusceptance]
  rwa [hEq] at h

/-- `(flatUnitVoltage, capacitorRestoreSlackPower)` is a voltage-bounded TPIA-PQ feasible
solution on `stressedTwoBusNetwork`. -/
theorem isBoundedTpiaPQFeasible_stressedTwoBusNetwork :
    IsBoundedTpiaPQFeasible stressedTwoBusNetwork utilityVoltageBounds
      flatUnitVoltage capacitorRestoreSlackPower :=
  isBoundedTpiaQFeasible_stressedTwoBusNetwork

/-- `(flatUnitVoltage, capacitorRestoreSlackCurrent)` is a voltage-bounded TPIA-I feasible
solution on `stressedTwoBusNetwork`. -/
theorem isBoundedTpiaIFeasible_stressedTwoBusNetwork :
    IsBoundedTpiaIFeasible stressedTwoBusNetwork utilityVoltageBounds
      flatUnitVoltage capacitorRestoreSlackCurrent := by
  have h := (isBoundedTpiaIFeasible_slackPowerEquivCurrent_iff
    stressedTwoBusNetwork utilityVoltageBounds flatUnitVoltage
    isNonvanishingVoltage_flatUnitVoltage capacitorRestoreSlackPower).mpr
    isBoundedTpiaPQFeasible_stressedTwoBusNetwork
  have hEq : slackPowerEquivCurrent flatUnitVoltage isNonvanishingVoltage_flatUnitVoltage
      capacitorRestoreSlackPower = capacitorRestoreSlackCurrent := by
    ext m φ
    · simp [capacitorRestoreSlackPower, capacitorRestoreSlackCurrent, tpiaPQCurrentRe_def,
        nlCurrentRe_def]
    · simp only [slackPowerEquivCurrent_iIm, tpiaPQCurrentIm_def, nlCurrentIm_def,
        capacitorRestoreSlackPower, SlackPower.ofReactive_pSlack, SlackPower.ofReactive_qSlack,
        capacitorRestoreSusceptance, Pi.zero_apply, flatUnitVoltage_im, mul_zero,
        flatUnitVoltage_re, mul_one, zero_sub, voltageMagSq_flatUnitVoltage, div_one,
        capacitorRestoreSlackCurrent]
      split_ifs <;> norm_num
  rwa [hEq] at h

/-- Joint instantiation of `tpiaINLP.IsFeasible` and `tpiaINLP.HasLICQ` at the concrete feasible
point `(flatUnitVoltage, capacitorRestoreSlackCurrent)` on `stressedTwoBusNetwork`. -/
theorem tpiaINLP_hasLICQ_stressedTwoBusNetwork (α : ℝ) :
    let x := (RectangularVoltage.equivEuclidean 2 flatUnitVoltage,
      SlackCurrent.equivEuclidean 2 capacitorRestoreSlackCurrent)
    (tpiaINLP stressedTwoBusNetwork utilityVoltageBounds α).IsFeasible x ∧
      (tpiaINLP stressedTwoBusNetwork utilityVoltageBounds α).HasLICQ x := by
  intro x
  have hFeas : (tpiaINLP stressedTwoBusNetwork utilityVoltageBounds α).IsFeasible x := by
    rw [tpiaINLP_isFeasible_iff]
    · simpa [x] using isBoundedTpiaIFeasible_stressedTwoBusNetwork
    · intro m φ
      simp only [utilityVoltageBounds_def, uniformVoltageBounds_vLower]
      norm_num
  refine ⟨hFeas,
    tpiaINLP_hasLICQ_of_isFeasible stressedTwoBusNetwork (bounds := utilityVoltageBounds)
      ?_ α hFeas⟩
  intro m φ
  simp only [utilityVoltageBounds_def, uniformVoltageBounds_vLower, uniformVoltageBounds_vUpper]
  constructor <;> norm_num

/-- Joint instantiation of global minimizer existence across TPIA-I, TPIA-PQ, and TPIA-GB on the
non-degenerate stressed three-phase feeder `stressedTwoBusNetwork`. -/
theorem exists_globalMin_stressedTwoBusNetwork (α : ℝ) :
    (∃ p ∈ boundedTpiaIFeasibleSet stressedTwoBusNetwork utilityVoltageBounds,
      IsMinOn (fun q ↦ tpiaIObj α q.1 q.2)
        (boundedTpiaIFeasibleSet stressedTwoBusNetwork utilityVoltageBounds) p) ∧
    (∃ p ∈ boundedTpiaPQFeasibleSet stressedTwoBusNetwork utilityVoltageBounds,
      IsMinOn (fun q ↦ tpiaPQObj α q.2)
        (boundedTpiaPQFeasibleSet stressedTwoBusNetwork utilityVoltageBounds) p) ∧
    (∃ p ∈ boundedTpiaGBFeasibleSet stressedTwoBusNetwork utilityVoltageBounds,
      IsMinOn (fun q ↦ tpiaGBObj α q.1 q.2)
        (boundedTpiaGBFeasibleSet stressedTwoBusNetwork utilityVoltageBounds) p) := by
  have hLower : ∀ m φ, 0 < utilityVoltageBounds.vLower m φ := by
    intro m φ
    simp only [utilityVoltageBounds_def, uniformVoltageBounds_vLower]
    norm_num
  have hNeI : (boundedTpiaIFeasibleSet stressedTwoBusNetwork utilityVoltageBounds).Nonempty :=
    ⟨(flatUnitVoltage, capacitorRestoreSlackCurrent),
      isBoundedTpiaIFeasible_stressedTwoBusNetwork⟩
  have hNePQ : (boundedTpiaPQFeasibleSet stressedTwoBusNetwork utilityVoltageBounds).Nonempty :=
    ⟨(flatUnitVoltage, capacitorRestoreSlackPower),
      isBoundedTpiaPQFeasible_stressedTwoBusNetwork⟩
  have hNeGB : (boundedTpiaGBFeasibleSet stressedTwoBusNetwork utilityVoltageBounds).Nonempty :=
    ⟨(flatUnitVoltage, capacitorRestoreSlackAdmittance),
      isBoundedTpiaGBFeasible_stressedTwoBusNetwork⟩
  exact ⟨exists_globalMin_boundedTpiaI stressedTwoBusNetwork (bounds := utilityVoltageBounds)
      hLower α hNeI,
    exists_globalMin_boundedTpiaPQ stressedTwoBusNetwork (bounds := utilityVoltageBounds)
      hLower α hNePQ,
    exists_globalMin_boundedTpiaGB stressedTwoBusNetwork (bounds := utilityVoltageBounds)
      hLower α hNeGB⟩

/-! ### Strictly positive optimal TPIA cost lower bound and capacitor restoration -/

/-- Every voltage-bounded TPIA-PQ feasible slack profile on `stressedTwoBusNetwork` must inject at
least `2 / 5` p.u. reactive power on each phase at bus `1`, yielding a strictly positive lower
bound `(12 / 25) * α` on the optimal TPIA-PQ (and hence TPIA-I and TPIA-GB) objective value for
`0 < α`. -/
theorem le_sInf_boundedTpiaPQObj_stressedTwoBusNetwork {α : ℝ} (hα : 0 < α) :
    (12 / 25 : ℝ) * α ≤
      sInf ((fun p : RectangularVoltage 2 × SlackPower 2 ↦ tpiaPQObj α p.2) ''
        boundedTpiaPQFeasibleSet stressedTwoBusNetwork utilityVoltageBounds) ∧
    0 < sInf ((fun p : RectangularVoltage 2 × SlackPower 2 ↦ tpiaPQObj α p.2) ''
        boundedTpiaPQFeasibleSet stressedTwoBusNetwork utilityVoltageBounds) := by
  have hNe : (boundedTpiaPQFeasibleSet stressedTwoBusNetwork utilityVoltageBounds).Nonempty :=
    ⟨(flatUnitVoltage, capacitorRestoreSlackPower),
      isBoundedTpiaPQFeasible_stressedTwoBusNetwork⟩
  have hLB : (12 / 25 : ℝ) * α ≤
      sInf ((fun p : RectangularVoltage 2 × SlackPower 2 ↦ tpiaPQObj α p.2) ''
        boundedTpiaPQFeasibleSet stressedTwoBusNetwork utilityVoltageBounds) := by
    refine le_csInf (hNe.image _) ?_
    rintro _ ⟨⟨V, s⟩, hFeas, rfl⟩
    dsimp only
    rw [mem_boundedTpiaPQFeasibleSet_iff] at hFeas
    have hq : ∀ φ : Phase, (2 / 5 : ℝ) ≤ s.qSlack 1 φ := fun φ ↦ by
      have hIneq := bus1_reactive_balance_of_tpiaPQ hFeas φ
      linarith
    have hPhase : ∀ φ : Phase, (4 / 25 : ℝ) ≤ tpiaPQCostSummand s 1 φ := fun φ ↦ by
      have hqφ := hq φ
      have hsq : (2 / 5 : ℝ) ^ 2 ≤ (s.qSlack 1 φ) ^ 2 :=
        (sq_le_sq₀ (by norm_num) (by linarith)).mpr hqφ
      rw [tpiaPQCostSummand_def]
      have hp0 : 0 ≤ (s.pSlack 1 φ) ^ 2 := sq_nonneg _
      linarith
    have hSum1 : (12 / 25 : ℝ) ≤ ∑ φ : Phase, tpiaPQCostSummand s 1 φ := by
      rw [sum_phase_eq]
      have hA := hPhase phaseA
      have hB := hPhase phaseB
      have hC := hPhase phaseC
      linarith
    have hSumAll : (12 / 25 : ℝ) ≤ ∑ m : Fin 2, ∑ φ : Phase, tpiaPQCostSummand s m φ := by
      rw [Fin.sum_univ_two]
      have hSum0 : 0 ≤ ∑ φ : Phase, tpiaPQCostSummand s 0 φ :=
        Finset.sum_nonneg fun φ _ ↦ tpiaPQCostSummand_nonneg s 0 φ
      linarith
    rw [tpiaPQObj_def, tpiaTotalObj_eq_mul_sum]
    nlinarith
  exact ⟨hLB, lt_of_lt_of_le (by positivity) hLB⟩

/-- Installing the TPIA-B shunt capacitor susceptances `capacitorRestoreSusceptance` into
`stressedTwoBusNetwork` restores a zero-slack AC power-flow solution `flatUnitVoltage` within
`[0.95, 1.05]` p.u. operational voltage limits (`Section V-B`). -/
theorem isBoundedPowerFlowSolution_withCapacitorUpgrade_stressedTwoBusNetwork (α : ℝ) :
    IsTpiaBFeasible (stressedTwoBusNetwork.withCapacitorUpgrade capacitorRestoreSusceptance)
      flatUnitVoltage 0 ∧
    SatisfiesVoltageBounds utilityVoltageBounds flatUnitVoltage ∧
    IsBoundedPowerFlowSolution
      (stressedTwoBusNetwork.withCapacitorUpgrade capacitorRestoreSusceptance)
      utilityVoltageBounds flatUnitVoltage ∧
    tpiaBObj α flatUnitVoltage 0 = 0 := by
  have hCap := isTpiaBFeasible_zero_withCapacitorUpgrade_of_isBoundedTpiaBFeasible
    isBoundedTpiaBFeasible_stressedTwoBusNetwork
  exact ⟨hCap.1, hCap.2.1, ⟨hCap.2.1, hCap.2.2.1⟩, hCap.2.2.2 α⟩

/-- Joint primal-dual diode-inspired step-size damping instantiated at `flatUnitVoltage` and unit
inequality dual multipliers on `stressedTwoBusNetwork` under `utilityVoltageBounds`. -/
theorem exists_primal_dual_step_damping_stressedTwoBusNetwork
    (ΔV : RectangularVoltage 2) (Δlam : ((Fin 2 × Phase) × Fin 2) → ℝ) :
    ∃ tMax : ℝ, 0 < tMax ∧
      ∀ t ∈ Set.Icc (0 : ℝ) tMax,
        StrictlySatisfiesVoltageBounds utilityVoltageBounds (flatUnitVoltage + t • ΔV) ∧
          SatisfiesVoltageBounds utilityVoltageBounds (flatUnitVoltage + t • ΔV) ∧
          ∀ j, 0 < (1 : ℝ) + t * Δlam j :=
  exists_primal_dual_step_damping utilityVoltageBounds
    strictlySatisfiesVoltageBounds_flatUnitVoltage ΔV (fun _ ↦ zero_lt_one) Δlam

end Papers.arxiv_2212_03024
