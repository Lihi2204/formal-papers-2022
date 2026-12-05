module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven H. Low,
   "A Three-phase Power Flow Model and Balanced Network Analysis",
   arXiv:2207.12519 (v1), https://arxiv.org/abs/2207.12519.
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_12519.DevicesAndLines

/-!
# General Three-Phase Network Analysis (`arXiv:2207.12519v1`, Section 3)

This module formalizes the general three-phase analysis problem of Steven H. Low's
*A Three-phase Power Flow Model and Balanced Network Analysis* (`arXiv:2207.12519v1`, Section 3):

- **Bus classification (`BusKind`)**: partitions the bus set `N` into six disjoint subsets
  $N_v^Y, N_v^\Delta, N_c^Y, N_c^\Delta, N_i^Y, N_i^\Delta$, with grouped subtypes
  `VoltageBus` ($N_v$), `CurrentBus` ($N_c$), `ImpedanceBus` ($N_i$), `NonVoltageBus` ($N_{-v}$),
  `NonCurrentBus` ($N_{-c}$), `YBus` ($N^Y$), and `DeltaBus` ($N^\Delta$).
- **Device specifications and external models (Table IV)**: `ThreePhaseDeviceSpec` specifies
  voltage sources (`E^Y, γ` or `E^Δ, γ, β`), current sources (`J^Y, γ` or `J^Δ`), and impedances
  (`y^Y, γ` or `y^Δ, β`) at each bus, and `ThreePhaseAnalysisProblem` pairs them with a
  `ThreePhaseNetwork N`.
- **Network equation and analysis procedure (Steps 1–3)**: `IsThreePhaseSolution` encodes
  Step 1 (`I = Y V` together with the external models at every bus), `blockY_mulVec_eq` exhibits
  the block-partitioned equation `(I_v, I_c, I_i) = Y (V_v, V_c, V_i)` (`eq:I=YV.1`), and Steps 2
  and 3 recover all internal variables `(V^{Y/Δ}, I^{Y/Δ}, s^{Y/Δ})` and `(γ_j, β_j)` from
  `(V, I)`, proving consistency with the internal device models and conversion rules.
- **Remark 5 (`remark:DeviceSpec`)**: neutral voltage `γ_j` for grounded (`γ_j = -z^n (1 ⬝ᵥ I_j)`),
  directly grounded (`z^n = 0 ⇒ γ_j = 0`), and ungrounded balanced-internal (`1 ⬝ᵥ V_j^Y = 0`)
  $Y$-configured devices, together with the identity
  `(1 / 3) * (1 ⬝ᵥ V_j) = (1 / 3) * (1 ⬝ᵥ V_j^Y) + V_j^n` and the equivalence
  `γ_j = (1 / 3) * (1 ⬝ᵥ V_j) ↔ 1 ⬝ᵥ V_j^Y = 0`.

## Main declarations

- `BusKind`, `BusKind.isVoltage`, `BusKind.isCurrent`, `BusKind.isImpedance`, `BusKind.isY`,
  `BusKind.isDelta`: six-way bus classification matching Table IV (`table:devices`).
- `ThreePhaseDeviceSpec`, `ThreePhaseAnalysisProblem`, `IsThreePhaseSolution`, `blockAdmittance`:
  specifications, external models, and block-partitioned `I = Y V` (`eq:I=YV.1`).
- `recoverYInternal`, `recoverDeltaInternal`, `step2_yInternal_conversion`,
  `step2_yInternal_voltageSource`, `step2_yInternal_currentSource`, `step2_yInternal_impedance`,
  `step3_deltaInternal_conversion`, `step3_deltaInternal_voltageSource`,
  `step3_deltaInternal_currentSource`, `step3_deltaInternal_impedance_iff`,
  `step2_yPower_printed_counterexample`:
  Steps 2–3 internal variable recovery and counterexample to the printed Step 2 $s_j^Y$ formula.
- `yZeroSeqVoltage_eq`, `yNeutral_eq_zeroSeq_iff`, `yGroundedNeutral_eq`,
  `yDirectlyGroundedNeutral_eq_zero`, `yUngroundedBalancedNeutral_eq`:
  Remark 5 (`remark:DeviceSpec`).
- `unbalancedThreeBusNetwork`, `unbalancedThreeBusProblem`, `unbalancedThreeBusProblem_witness`:
  concrete non-degenerate unbalanced 3-bus network witness.

## Source correspondence

- `3PhaseAnalysis.tex`:
  - Section 3.1 (`lines 13–115`, Table IV `table:devices`): `BusKind`, `ThreePhaseDeviceSpec`.
  - Section 3.2 (`\label{sec:3pAnalysis; subsec:Problem}`, lines 118–185, `eq:I=YV.1`):
    `ThreePhaseAnalysisProblem`, `IsThreePhaseSolution`, `blockAdmittance`,
    `threePhaseNetworkEq_block_iff`, `recoverYInternal`, `recoverDeltaInternal`,
    `step2_yInternal_conversion`, `step3_deltaInternal_conversion`.
  - Remark 5 (`\label{...remark:DeviceSpec}`, lines 186–226):
    `yGroundedNeutral_eq`, `yDirectlyGroundedNeutral_eq_zero`, `yUngroundedBalancedNeutral_eq`,
    `yZeroSeqVoltage_eq`, `yNeutral_eq_zeroSeq_iff`.

## Formalization Notes

In `3PhaseAnalysis.tex:165` (`arXiv:2207.12519v1`), Step 2 writes
$s_j^Y = \mathrm{diag}(V_j I_j^{\sf H})$ for a $Y$-configured device. Because
$V_j^Y = V_j - \gamma_j \mathbf{1}$ and $I_j^Y = -I_j$, the internal power is
$s_j^Y = \mathrm{diag}(V_j^Y (I_j^Y)^{\sf H}) = -\mathrm{diag}((V_j - \gamma_j \mathbf{1})
I_j^{\sf H})$, which differs in sign even when $\gamma_j = 0$ and also shifts by
$\gamma_j \overline{I_j}$ when $\gamma_j \neq 0$. The sharp formula is proved in
`step2_yInternal_conversion`, and `step2_yPower_printed_counterexample` refutes the printed
expression.
-/

@[expose] public section

namespace Papers.arxiv_2207_12519

open Complex Matrix
open scoped BigOperators

/-! ### 1. Six-way bus partition (Table IV) -/

/-- Classification of a bus by device type (voltage source, current source, impedance) and
internal connection configuration ($Y$ or $\Delta$). -/
inductive BusKind : Type where
  /-- Bus with a $Y$-configured ideal voltage source ($N_v^Y$). -/
  | voltageY
  /-- Bus with a $\Delta$-configured ideal voltage source ($N_v^\Delta$). -/
  | voltageDelta
  /-- Bus with a $Y$-configured ideal current source ($N_c^Y$). -/
  | currentY
  /-- Bus with a $\Delta$-configured ideal current source ($N_c^\Delta$). -/
  | currentDelta
  /-- Bus with a $Y$-configured impedance ($N_i^Y$). -/
  | impedanceY
  /-- Bus with a $\Delta$-configured impedance ($N_i^\Delta$). -/
  | impedanceDelta
  deriving DecidableEq, Repr

/-- Whether a bus hosts an ideal voltage source ($N_v := N_v^Y \cup N_v^\Delta$). -/
def BusKind.isVoltage : BusKind → Bool
  | .voltageY | .voltageDelta => true
  | _ => false

/-- Whether a bus hosts an ideal current source ($N_c := N_c^Y \cup N_c^\Delta$). -/
def BusKind.isCurrent : BusKind → Bool
  | .currentY | .currentDelta => true
  | _ => false

/-- Whether a bus hosts an impedance ($N_i := N_i^Y \cup N_i^\Delta$). -/
def BusKind.isImpedance : BusKind → Bool
  | .impedanceY | .impedanceDelta => true
  | _ => false

/-- Whether a bus hosts a $Y$-configured device ($N^Y := N_v^Y \cup N_c^Y \cup N_i^Y$). -/
def BusKind.isY : BusKind → Bool
  | .voltageY | .currentY | .impedanceY => true
  | _ => false

/-- Whether a bus hosts a $\Delta$-configured device
($N^\Delta := N_v^\Delta \cup N_c^\Delta \cup N_i^\Delta$). -/
def BusKind.isDelta : BusKind → Bool
  | .voltageDelta | .currentDelta | .impedanceDelta => true
  | _ => false

@[simp, grind =]
theorem BusKind.isVoltage_voltageY : BusKind.voltageY.isVoltage = true := rfl
@[simp, grind =]
theorem BusKind.isVoltage_voltageDelta : BusKind.voltageDelta.isVoltage = true := rfl
@[simp, grind =]
theorem BusKind.isVoltage_currentY : BusKind.currentY.isVoltage = false := rfl
@[simp, grind =]
theorem BusKind.isVoltage_currentDelta : BusKind.currentDelta.isVoltage = false := rfl
@[simp, grind =]
theorem BusKind.isVoltage_impedanceY : BusKind.impedanceY.isVoltage = false := rfl
@[simp, grind =]
theorem BusKind.isVoltage_impedanceDelta : BusKind.impedanceDelta.isVoltage = false := rfl

@[simp, grind =]
theorem BusKind.isCurrent_voltageY : BusKind.voltageY.isCurrent = false := rfl
@[simp, grind =]
theorem BusKind.isCurrent_voltageDelta : BusKind.voltageDelta.isCurrent = false := rfl
@[simp, grind =]
theorem BusKind.isCurrent_currentY : BusKind.currentY.isCurrent = true := rfl
@[simp, grind =]
theorem BusKind.isCurrent_currentDelta : BusKind.currentDelta.isCurrent = true := rfl
@[simp, grind =]
theorem BusKind.isCurrent_impedanceY : BusKind.impedanceY.isCurrent = false := rfl
@[simp, grind =]
theorem BusKind.isCurrent_impedanceDelta : BusKind.impedanceDelta.isCurrent = false := rfl

@[simp, grind =]
theorem BusKind.isImpedance_voltageY : BusKind.voltageY.isImpedance = false := rfl
@[simp, grind =]
theorem BusKind.isImpedance_voltageDelta : BusKind.voltageDelta.isImpedance = false := rfl
@[simp, grind =]
theorem BusKind.isImpedance_currentY : BusKind.currentY.isImpedance = false := rfl
@[simp, grind =]
theorem BusKind.isImpedance_currentDelta : BusKind.currentDelta.isImpedance = false := rfl
@[simp, grind =]
theorem BusKind.isImpedance_impedanceY : BusKind.impedanceY.isImpedance = true := rfl
@[simp, grind =]
theorem BusKind.isImpedance_impedanceDelta : BusKind.impedanceDelta.isImpedance = true := rfl

@[simp, grind =]
theorem BusKind.isY_voltageY : BusKind.voltageY.isY = true := rfl
@[simp, grind =]
theorem BusKind.isY_voltageDelta : BusKind.voltageDelta.isY = false := rfl
@[simp, grind =]
theorem BusKind.isY_currentY : BusKind.currentY.isY = true := rfl
@[simp, grind =]
theorem BusKind.isY_currentDelta : BusKind.currentDelta.isY = false := rfl
@[simp, grind =]
theorem BusKind.isY_impedanceY : BusKind.impedanceY.isY = true := rfl
@[simp, grind =]
theorem BusKind.isY_impedanceDelta : BusKind.impedanceDelta.isY = false := rfl

@[simp, grind =]
theorem BusKind.isDelta_eq_not_isY (k : BusKind) : k.isDelta = !k.isY := by
  cases k <;> rfl

/-- Every bus belongs to exactly one of the three device-type groups ($N_v$, $N_c$, $N_i$). -/
theorem BusKind.trichotomy (k : BusKind) :
    (k.isVoltage = true ∧ k.isCurrent = false ∧ k.isImpedance = false) ∨
      (k.isVoltage = false ∧ k.isCurrent = true ∧ k.isImpedance = false) ∨
      (k.isVoltage = false ∧ k.isCurrent = false ∧ k.isImpedance = true) := by
  cases k <;> simp

/-! ### 2. Device specifications and external models -/

/-- Specification of a single three-phase device at a bus (matching the blue specification column
of the general three-phase analysis problem). For an impedance bus, `adm` stores the internal
admittance matrix $y^{Y/\Delta} = (z^{Y/\Delta})^{-1}$. -/
inductive ThreePhaseDeviceSpec : Type where
  /-- $Y$-configured voltage source specified by `(E^Y, γ)` with `γ = V^n`. -/
  | voltageY (EY : Fin 3 → ℂ) (γ : ℂ)
  /-- $\Delta$-configured voltage source specified by `(E^Δ, γ, β)` with `1 ⬝ᵥ E^Δ = 0`. -/
  | voltageDelta (ED : Fin 3 → ℂ) (γ β : ℂ) (hED : onesThree ⬝ᵥ ED = 0)
  /-- $Y$-configured current source specified by `(J^Y, γ)` with `γ = V^n`. -/
  | currentY (JY : Fin 3 → ℂ) (γ : ℂ)
  /-- $\Delta$-configured current source specified by `J^Δ`. -/
  | currentDelta (JD : Fin 3 → ℂ)
  /-- $Y$-configured impedance specified by `(y^Y, γ)` where `y^Y = (z^Y)⁻¹` and `γ = V^n`. -/
  | impedanceY (yY : Matrix (Fin 3) (Fin 3) ℂ) (γ : ℂ)
  /-- $\Delta$-configured impedance specified by `(y^Δ, β)` where `y^Δ = (z^Δ)⁻¹`. -/
  | impedanceDelta (yD : Matrix (Fin 3) (Fin 3) ℂ) (β : ℂ)

/-- Underlying six-way bus kind of a `ThreePhaseDeviceSpec`. -/
def ThreePhaseDeviceSpec.kind : ThreePhaseDeviceSpec → BusKind
  | .voltageY .. => .voltageY
  | .voltageDelta .. => .voltageDelta
  | .currentY .. => .currentY
  | .currentDelta .. => .currentDelta
  | .impedanceY .. => .impedanceY
  | .impedanceDelta .. => .impedanceDelta

@[simp, grind =]
theorem ThreePhaseDeviceSpec.kind_voltageY (EY : Fin 3 → ℂ) (γ : ℂ) :
    (ThreePhaseDeviceSpec.voltageY EY γ).kind = .voltageY := rfl
@[simp, grind =]
theorem ThreePhaseDeviceSpec.kind_voltageDelta (ED : Fin 3 → ℂ) (γ β : ℂ)
    (hED : onesThree ⬝ᵥ ED = 0) :
    (ThreePhaseDeviceSpec.voltageDelta ED γ β hED).kind = .voltageDelta := rfl
@[simp, grind =]
theorem ThreePhaseDeviceSpec.kind_currentY (JY : Fin 3 → ℂ) (γ : ℂ) :
    (ThreePhaseDeviceSpec.currentY JY γ).kind = .currentY := rfl
@[simp, grind =]
theorem ThreePhaseDeviceSpec.kind_currentDelta (JD : Fin 3 → ℂ) :
    (ThreePhaseDeviceSpec.currentDelta JD).kind = .currentDelta := rfl
@[simp, grind =]
theorem ThreePhaseDeviceSpec.kind_impedanceY (yY : Matrix (Fin 3) (Fin 3) ℂ) (γ : ℂ) :
    (ThreePhaseDeviceSpec.impedanceY yY γ).kind = .impedanceY := rfl
@[simp, grind =]
theorem ThreePhaseDeviceSpec.kind_impedanceDelta (yD : Matrix (Fin 3) (Fin 3) ℂ) (β : ℂ) :
    (ThreePhaseDeviceSpec.impedanceDelta yD β).kind = .impedanceDelta := rfl

/-- External voltage-current relation imposed by a `ThreePhaseDeviceSpec` on terminal `(V, I)`. -/
def ThreePhaseDeviceSpec.ExternalVI (spec : ThreePhaseDeviceSpec) (V I : Fin 3 → ℂ) : Prop :=
  match spec with
  | .voltageY EY γ => V = EY + γ • onesThree
  | .voltageDelta ED γ _ _ => V = gammaPinv *ᵥ ED + γ • onesThree
  | .currentY JY _ => I = -JY
  | .currentDelta JD => I = -(gammaMatT *ᵥ JD)
  | .impedanceY yY γ => I = -(yY *ᵥ (V - γ • onesThree))
  | .impedanceDelta yD _ => I = -(deltaAdmittance yD *ᵥ V)

@[simp, grind =]
theorem ThreePhaseDeviceSpec.externalVI_voltageY (EY : Fin 3 → ℂ) (γ : ℂ) (V I : Fin 3 → ℂ) :
    (ThreePhaseDeviceSpec.voltageY EY γ).ExternalVI V I ↔ V = EY + γ • onesThree := Iff.rfl

@[simp, grind =]
theorem ThreePhaseDeviceSpec.externalVI_voltageDelta (ED : Fin 3 → ℂ) (γ β : ℂ)
    (hED : onesThree ⬝ᵥ ED = 0) (V I : Fin 3 → ℂ) :
    (ThreePhaseDeviceSpec.voltageDelta ED γ β hED).ExternalVI V I ↔
      V = gammaPinv *ᵥ ED + γ • onesThree := Iff.rfl

@[simp, grind =]
theorem ThreePhaseDeviceSpec.externalVI_currentY (JY : Fin 3 → ℂ) (γ : ℂ) (V I : Fin 3 → ℂ) :
    (ThreePhaseDeviceSpec.currentY JY γ).ExternalVI V I ↔ I = -JY := Iff.rfl

@[simp, grind =]
theorem ThreePhaseDeviceSpec.externalVI_currentDelta (JD : Fin 3 → ℂ) (V I : Fin 3 → ℂ) :
    (ThreePhaseDeviceSpec.currentDelta JD).ExternalVI V I ↔ I = -(gammaMatT *ᵥ JD) := Iff.rfl

@[simp, grind =]
theorem ThreePhaseDeviceSpec.externalVI_impedanceY (yY : Matrix (Fin 3) (Fin 3) ℂ) (γ : ℂ)
    (V I : Fin 3 → ℂ) :
    (ThreePhaseDeviceSpec.impedanceY yY γ).ExternalVI V I ↔
      I = -(yY *ᵥ (V - γ • onesThree)) := Iff.rfl

@[simp, grind =]
theorem ThreePhaseDeviceSpec.externalVI_impedanceDelta (yD : Matrix (Fin 3) (Fin 3) ℂ) (β : ℂ)
    (V I : Fin 3 → ℂ) :
    (ThreePhaseDeviceSpec.impedanceDelta yD β).ExternalVI V I ↔
      I = -(deltaAdmittance yD *ᵥ V) := Iff.rfl

/-- Full external model `(V, I, s)` of a `ThreePhaseDeviceSpec`, connecting `ExternalVI` with the
three-phase external device predicates. -/
def ThreePhaseDeviceSpec.ExternalModel (spec : ThreePhaseDeviceSpec)
    (terminal : ThreePhaseTriple) : Prop :=
  match spec with
  | .voltageY EY γ => YVoltageSourceExternal EY γ terminal
  | .voltageDelta ED γ _ _ => DeltaVoltageSourceExternal ED γ terminal
  | .currentY JY _ => YCurrentSourceExternal JY terminal
  | .currentDelta JD => DeltaCurrentSourceExternal JD terminal
  | .impedanceY yY γ => YImpedanceExternal yY γ terminal
  | .impedanceDelta yD _ => DeltaImpedanceExternal yD terminal

/-- For every device specification, the full external model is equivalent to `ExternalVI` together
with terminal power consistency `s = diag (V Iᴴ)` and, for a $\Delta$-configured voltage source,
the zero-sequence current constraint `1 ⬝ᵥ I = 0`. -/
theorem ThreePhaseDeviceSpec.externalModel_iff_externalVI (spec : ThreePhaseDeviceSpec)
    (terminal : ThreePhaseTriple) :
    spec.ExternalModel terminal ↔
      spec.ExternalVI terminal.voltage terminal.current ∧
        (spec.kind = .voltageDelta → onesThree ⬝ᵥ terminal.current = 0) ∧
        terminal.IsPowerConsistent := by
  cases spec with
  | voltageY EY γ =>
    constructor
    · rintro ⟨hV, hs⟩
      refine ⟨hV, (fun h ↦ by cases h), ?_⟩
      rw [ThreePhaseTriple.isPowerConsistent_iff, hs, hV]
      ext p
      simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        onesThree_apply, mul_one, add_mul, Pi.star_apply]
    · rintro ⟨hV, _, hs⟩
      refine ⟨hV, ?_⟩
      rw [hs, hV]
      ext p
      simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        onesThree_apply, mul_one, add_mul, Pi.star_apply]
  | voltageDelta ED γ β hED =>
    constructor
    · rintro ⟨_, hV, hkcl, hs⟩
      refine ⟨hV, fun _ ↦ hkcl, ?_⟩
      rw [ThreePhaseTriple.isPowerConsistent_iff, hs, hV]
      ext p
      simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        onesThree_apply, mul_one, add_mul, Pi.star_apply]
    · rintro ⟨hV, hkcl, hs⟩
      refine ⟨hED, hV, hkcl rfl, ?_⟩
      rw [hs, hV]
      ext p
      simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        onesThree_apply, mul_one, add_mul, Pi.star_apply]
  | currentY JY γ =>
    constructor
    · rintro ⟨hI, hs⟩
      refine ⟨hI, (fun h ↦ by cases h), ?_⟩
      rw [ThreePhaseTriple.isPowerConsistent_iff, hs, hI]
      ext p
      simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg]
    · rintro ⟨hI, _, hs⟩
      refine ⟨hI, ?_⟩
      rw [hs, hI]
      ext p
      simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg]
  | currentDelta JD =>
    constructor
    · rintro ⟨hI, hs⟩
      refine ⟨hI, (fun h ↦ by cases h), ?_⟩
      rw [ThreePhaseTriple.isPowerConsistent_iff, hs, hI]
      have hlin := threePhasePower_linear (1 : Matrix (Fin 3) (Fin 3) ℂ) gammaMatT
        terminal.voltage JD
      rw [Matrix.one_mulVec, Matrix.one_mul, conjTranspose_gammaMatT] at hlin
      ext p
      have hp := congr_fun hlin p
      simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg] at hp ⊢
      rw [hp]
    · rintro ⟨hI, _, hs⟩
      refine ⟨hI, ?_⟩
      rw [hs, hI]
      have hlin := threePhasePower_linear (1 : Matrix (Fin 3) (Fin 3) ℂ) gammaMatT
        terminal.voltage JD
      rw [Matrix.one_mulVec, Matrix.one_mul, conjTranspose_gammaMatT] at hlin
      ext p
      have hp := congr_fun hlin p
      simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg] at hp ⊢
      rw [hp]
  | impedanceY yY γ =>
    constructor
    · rintro ⟨hI, hs⟩
      refine ⟨hI, (fun h ↦ by cases h), ?_⟩
      rw [ThreePhaseTriple.isPowerConsistent_iff, hs, hI]
      ext p
      simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg]
    · rintro ⟨hI, _, hs⟩
      refine ⟨hI, ?_⟩
      rw [hs, hI]
      ext p
      simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg]
  | impedanceDelta yD β =>
    constructor
    · rintro ⟨hI, _, hs⟩
      refine ⟨hI, (fun h ↦ by cases h), ?_⟩
      rw [ThreePhaseTriple.isPowerConsistent_iff, hs, hI]
      have hlin := threePhasePower_linear (1 : Matrix (Fin 3) (Fin 3) ℂ) (deltaAdmittance yD)
        terminal.voltage terminal.voltage
      rw [Matrix.one_mulVec, Matrix.one_mul] at hlin
      ext p
      have hp := congr_fun hlin p
      simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg] at hp ⊢
      rw [hp]
    · rintro ⟨hI, _, hs⟩
      have hkcl : onesThree ⬝ᵥ terminal.current = 0 := by
        rw [hI, dotProduct_neg, deltaAdmittance_def, ← mulVec_mulVec, ← mulVec_mulVec,
          onesThree_dotProduct_gammaMatT_mulVec, neg_zero]
      refine ⟨hI, hkcl, ?_⟩
      rw [hs, hI]
      have hlin := threePhasePower_linear (1 : Matrix (Fin 3) (Fin 3) ℂ) (deltaAdmittance yD)
        terminal.voltage terminal.voltage
      rw [Matrix.one_mulVec, Matrix.one_mul] at hlin
      ext p
      have hp := congr_fun hlin p
      simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg] at hp ⊢
      rw [hp]

/-! ### 3. Three-phase analysis problem and block network equation (`eq:I=YV.1`) -/

/-- A general three-phase network analysis problem on bus set `N`: a `ThreePhaseNetwork N`
together with a `ThreePhaseDeviceSpec` at each bus. -/
structure ThreePhaseAnalysisProblem (N : Type*) where
  /-- Underlying three-phase network of buses and lines. -/
  network : ThreePhaseNetwork N
  /-- Device specification at each bus `j ∈ N`. -/
  device : N → ThreePhaseDeviceSpec

/-- The `j`-th three-phase slice `(V_j : Fin 3 → ℂ)` of a network vector `V : N × Fin 3 → ℂ`. -/
def busSlice {N : Type*} (V : N × Fin 3 → ℂ) (j : N) : Fin 3 → ℂ :=
  fun p ↦ V (j, p)

@[simp, grind =]
theorem busSlice_apply {N : Type*} (V : N × Fin 3 → ℂ) (j : N) (p : Fin 3) :
    busSlice V j p = V (j, p) := rfl

/-- Step 1 solution condition for a `ThreePhaseAnalysisProblem`: `(V, I)` satisfies the nodal
admittance equation `I = Y V` and the external model at every bus `j ∈ N`. -/
def IsThreePhaseSolution {N : Type*} [Fintype N] [DecidableEq N]
    (prob : ThreePhaseAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (V I : N × Fin 3 → ℂ) : Prop :=
  I = admittanceMatrix prob.network *ᵥ V ∧
    ∀ j : N, (prob.device j).ExternalVI (busSlice V j) (busSlice I j)

@[simp, grind =]
theorem isThreePhaseSolution_iff {N : Type*} [Fintype N] [DecidableEq N]
    (prob : ThreePhaseAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (V I : N × Fin 3 → ℂ) :
    IsThreePhaseSolution prob V I ↔
      I = admittanceMatrix prob.network *ᵥ V ∧
        ∀ j : N, (prob.device j).ExternalVI (busSlice V j) (busSlice I j) := Iff.rfl

/-- Restrict a three-phase vector `V : N × Fin 3 → ℂ` to a subset predicate `P : N → Prop`. -/
def restrictThreePhase {N : Type*} (P : N → Prop) (V : N × Fin 3 → ℂ) :
    {j : N // P j} × Fin 3 → ℂ :=
  fun jp ↦ V (jp.1.val, jp.2)

@[simp, grind =]
theorem restrictThreePhase_apply {N : Type*} (P : N → Prop) (V : N × Fin 3 → ℂ)
    (j : {j : N // P j}) (p : Fin 3) :
    restrictThreePhase P V (j, p) = V (j.val, p) := rfl

/-- Block submatrix `Y_{PQ}` of `admittanceMatrix net` with row buses in `P` and column buses
in `Q`. -/
def blockAdmittance {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj] (P Q : N → Prop) :
    Matrix ({j : N // P j} × Fin 3) ({k : N // Q k} × Fin 3) ℂ :=
  Matrix.of fun jp kq ↦ admittanceMatrix net (jp.1.val, jp.2) (kq.1.val, kq.2)

@[simp, grind =]
theorem blockAdmittance_apply {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj] (P Q : N → Prop)
    (j : {j : N // P j}) (p : Fin 3) (k : {k : N // Q k}) (q : Fin 3) :
    blockAdmittance net P Q (j, p) (k, q) = admittanceMatrix net (j.val, p) (k.val, q) := rfl

/-- Block-partitioned three-phase network equation: partitioning buses into voltage sources
($N_v$), current sources ($N_c$), and impedances ($N_i$) decomposes `I = Y V` into the
$3 \times 3$ block system `(I_v, I_c, I_i) = Y (V_v, V_c, V_i)`. -/
theorem threePhaseNetworkEq_block_iff {N : Type*} [Fintype N] [DecidableEq N]
    (prob : ThreePhaseAnalysisProblem N) [DecidableRel prob.network.graph.Adj]
    (V I : N × Fin 3 → ℂ) :
    let Pv : N → Prop := fun j ↦ (prob.device j).kind.isVoltage = true
    let Pc : N → Prop := fun j ↦ (prob.device j).kind.isCurrent = true
    let Pimp : N → Prop := fun j ↦ (prob.device j).kind.isImpedance = true
    I = admittanceMatrix prob.network *ᵥ V ↔
      (restrictThreePhase Pv I =
          blockAdmittance prob.network Pv Pv *ᵥ restrictThreePhase Pv V +
            blockAdmittance prob.network Pv Pc *ᵥ restrictThreePhase Pc V +
            blockAdmittance prob.network Pv Pimp *ᵥ restrictThreePhase Pimp V) ∧
      (restrictThreePhase Pc I =
          blockAdmittance prob.network Pc Pv *ᵥ restrictThreePhase Pv V +
            blockAdmittance prob.network Pc Pc *ᵥ restrictThreePhase Pc V +
            blockAdmittance prob.network Pc Pimp *ᵥ restrictThreePhase Pimp V) ∧
      (restrictThreePhase Pimp I =
          blockAdmittance prob.network Pimp Pv *ᵥ restrictThreePhase Pv V +
            blockAdmittance prob.network Pimp Pc *ᵥ restrictThreePhase Pc V +
            blockAdmittance prob.network Pimp Pimp *ᵥ restrictThreePhase Pimp V) := by
  classical
  intro Pv Pc Pimp
  have hrow : ∀ (P : N → Prop) (jp : {j : N // P j} × Fin 3),
      (blockAdmittance prob.network P Pv *ᵥ restrictThreePhase Pv V +
          blockAdmittance prob.network P Pc *ᵥ restrictThreePhase Pc V +
          blockAdmittance prob.network P Pimp *ᵥ restrictThreePhase Pimp V) jp =
        (admittanceMatrix prob.network *ᵥ V) (jp.1.val, jp.2) := by
    intro P ⟨⟨j, hj⟩, p⟩
    simp only [Pi.add_apply, mulVec, dotProduct, blockAdmittance, Matrix.of_apply,
      restrictThreePhase, Fintype.sum_prod_type]
    have hsub : ∀ (Q : N → Prop) [DecidablePred Q] (f : N → ℂ),
        ∑ k : {k : N // Q k}, f k.val = ∑ k : N, if Q k then f k else 0 := by
      intro Q _ f
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter Q) (fun _ ↦ by simp) f).symm
    have hsplit : ∀ f : N → ℂ,
        (∑ k : {k : N // Pv k}, f k.val) + (∑ k : {k : N // Pc k}, f k.val) +
            (∑ k : {k : N // Pimp k}, f k.val) =
          ∑ k : N, f k := by
      intro f
      rw [hsub Pv f, hsub Pc f, hsub Pimp f, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases (prob.device k).kind.trichotomy with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        simp [Pv, Pc, Pimp, h1, h2, h3]
    exact hsplit (fun k ↦ ∑ q : Fin 3, admittanceMatrix prob.network (j, p) (k, q) * V (k, q))
  constructor
  · intro hIY
    refine ⟨?_, ?_, ?_⟩ <;> (ext jp; rw [hrow]; exact congr_fun hIY (jp.1.val, jp.2))
  · rintro ⟨hv, hc, hi⟩
    ext ⟨j, p⟩
    rcases (prob.device j).kind.trichotomy with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · have := congr_fun hv (⟨j, h1⟩, p)
      rwa [hrow Pv (⟨j, h1⟩, p)] at this
    · have := congr_fun hc (⟨j, h2⟩, p)
      rwa [hrow Pc (⟨j, h2⟩, p)] at this
    · have := congr_fun hi (⟨j, h3⟩, p)
      rwa [hrow Pimp (⟨j, h3⟩, p)] at this

/-! ### 4. Steps 2 and 3: recovery of internal variables from terminal `(V, I)` -/

/-- Step 2 recovery of internal variables `(V_j^Y, I_j^Y, s_j^Y)` for a $Y$-configured device from
terminal `(V_j, I_j)` and neutral voltage `γ_j = V_j^n`:
`V_j^Y = V_j - γ_j • 1`, `I_j^Y = -I_j`, `s_j^Y = -threePhasePower (V_j - γ_j • 1) I_j`. -/
def recoverYInternal (γ : ℂ) (V I : Fin 3 → ℂ) : ThreePhaseTriple :=
  ⟨V - γ • onesThree, -I, -threePhasePower (V - γ • onesThree) I⟩

@[simp, grind =]
theorem recoverYInternal_voltage (γ : ℂ) (V I : Fin 3 → ℂ) :
    (recoverYInternal γ V I).voltage = V - γ • onesThree := rfl

@[simp, grind =]
theorem recoverYInternal_current (γ : ℂ) (V I : Fin 3 → ℂ) :
    (recoverYInternal γ V I).current = -I := rfl

@[simp, grind =]
theorem recoverYInternal_power (γ : ℂ) (V I : Fin 3 → ℂ) :
    (recoverYInternal γ V I).power = -threePhasePower (V - γ • onesThree) I := rfl

/-- Step 2 verification: `recoverYInternal γ V I` is power-consistent and satisfies the exact
$Y$-configuration conversion rule with terminal triple `⟨V, I, threePhasePower V I⟩`. -/
theorem step2_yInternal_conversion (γ : ℂ) (V I : Fin 3 → ℂ) :
    (recoverYInternal γ V I).IsPowerConsistent ∧
      YConversionHolds γ (recoverYInternal γ V I) ⟨V, I, threePhasePower V I⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ThreePhaseTriple.isPowerConsistent_iff]
    ext p
    simp only [recoverYInternal_voltage, recoverYInternal_current, recoverYInternal_power,
      Pi.neg_apply, threePhasePower_apply, star_neg, mul_neg]
  · simp
  · simp
  · ext p
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply, mul_one,
      threePhasePower_apply, Pi.sub_apply, star_neg, mul_neg, Pi.star_apply,
      recoverYInternal_current, recoverYInternal_power]
    ring

/-- Step 2 internal model consistency for a $Y$-configured ideal voltage source `(E^Y, γ)`. -/
theorem step2_yInternal_voltageSource (EY : Fin 3 → ℂ) (γ : ℂ) {V I : Fin 3 → ℂ}
    (hV : (ThreePhaseDeviceSpec.voltageY EY γ).ExternalVI V I) :
    IsVoltageSourceInternal EY (recoverYInternal γ V I) := by
  refine ⟨?_, (step2_yInternal_conversion γ V I).1⟩
  rw [ThreePhaseDeviceSpec.externalVI_voltageY] at hV
  rw [recoverYInternal_voltage, hV, add_sub_cancel_right]

/-- Step 2 internal model consistency for a $Y$-configured ideal current source `(J^Y, γ)`. -/
theorem step2_yInternal_currentSource (JY : Fin 3 → ℂ) (γ : ℂ) {V I : Fin 3 → ℂ}
    (hI : (ThreePhaseDeviceSpec.currentY JY γ).ExternalVI V I) :
    IsCurrentSourceInternal JY (recoverYInternal γ V I) := by
  refine ⟨?_, (step2_yInternal_conversion γ V I).1⟩
  rw [ThreePhaseDeviceSpec.externalVI_currentY] at hI
  rw [recoverYInternal_current, hI, neg_neg]

/-- Step 2 internal model consistency for a $Y$-configured impedance `(z^Y, γ)` with
`IsUnit z^Y` and admittance `y^Y = (z^Y)⁻¹`. -/
theorem step2_yInternal_impedance {zY : Matrix (Fin 3) (Fin 3) ℂ} (hz : IsUnit zY) (γ : ℂ)
    {V I : Fin 3 → ℂ} (hZ : (ThreePhaseDeviceSpec.impedanceY zY⁻¹ γ).ExternalVI V I) :
    IsImpedanceInternal zY (recoverYInternal γ V I) := by
  refine ⟨?_, (step2_yInternal_conversion γ V I).1⟩
  rw [ThreePhaseDeviceSpec.externalVI_impedanceY] at hZ
  have hdet : IsUnit zY.det := (Matrix.isUnit_iff_isUnit_det zY).mp hz
  rw [recoverYInternal_voltage, recoverYInternal_current, hZ, neg_neg, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Counterexample refuting the printed Step 2 formula `s_j^Y = diag (V_j I_jᴴ)`:
for a directly grounded (`γ = 0`) $Y$-configured device with balanced terminal voltage `V = α_+`
and terminal current `I = α_+`, internal variables `V^Y = α_+` and `I^Y = -α_+` give internal
power `s^Y = diag (V^Y (I^Y)ᴴ) = -1 ≠ +1 = diag (V Iᴴ)`. -/
theorem step2_yPower_printed_counterexample :
    let γ : ℂ := 0
    let V : Fin 3 → ℂ := alphaPos
    let I : Fin 3 → ℂ := alphaPos
    let internal : ThreePhaseTriple := recoverYInternal γ V I
    YConversionHolds γ internal ⟨V, I, threePhasePower V I⟩ ∧
      internal.IsPowerConsistent ∧
      internal.power = -threePhasePower (V - γ • onesThree) I ∧
      internal.power ≠ threePhasePower V I := by
  intro γ V I internal
  have ⟨hcons, hconv⟩ := step2_yInternal_conversion γ V I
  refine ⟨hconv, hcons, rfl, ?_⟩
  intro hBad
  have h0 : internal.power 0 = threePhasePower V I 0 := congr_fun hBad 0
  simp only [internal, recoverYInternal, γ, V, I, zero_smul, sub_zero, Pi.neg_apply,
    threePhasePower_apply, alphaPos_zero, star_one, mul_one] at h0
  norm_num at h0

/-- Step 3 recovery of internal variables `(V_j^Δ, I_j^Δ, s_j^Δ)` for a $\Delta$-configured device
from terminal `(V_j, I_j)` and zero-sequence loop current `β_j`:
`V_j^Δ = Γ V_j`, `I_j^Δ = -Γᵀ† I_j + β_j • 1`, `s_j^Δ = diag (V_j^Δ (I_j^Δ)ᴴ)`. -/
noncomputable def recoverDeltaInternal (β : ℂ) (V I : Fin 3 → ℂ) : ThreePhaseTriple :=
  let VD := gammaMat *ᵥ V
  let ID := -(gammaTPinv *ᵥ I) + β • onesThree
  ⟨VD, ID, threePhasePower VD ID⟩

@[simp, grind =]
theorem recoverDeltaInternal_voltage (β : ℂ) (V I : Fin 3 → ℂ) :
    (recoverDeltaInternal β V I).voltage = gammaMat *ᵥ V := rfl

@[simp, grind =]
theorem recoverDeltaInternal_current (β : ℂ) (V I : Fin 3 → ℂ) :
    (recoverDeltaInternal β V I).current = -(gammaTPinv *ᵥ I) + β • onesThree := rfl

@[simp, grind =]
theorem recoverDeltaInternal_power (β : ℂ) (V I : Fin 3 → ℂ) :
    (recoverDeltaInternal β V I).power =
      threePhasePower (gammaMat *ᵥ V) (-(gammaTPinv *ᵥ I) + β • onesThree) := rfl

/-- Step 3 verification: whenever `1 ⬝ᵥ I = 0`, `recoverDeltaInternal β V I` satisfies the
$\Delta$-configuration conversion rule with terminal triple `⟨V, I, threePhasePower V I⟩` and has
zero-sequence current `(1 / 3) * (1 ⬝ᵥ I^Δ) = β` and zero-sequence terminal voltage
`γ = (1 / 3) * (1 ⬝ᵥ V)`. -/
theorem step3_deltaInternal_conversion (β : ℂ) {V I : Fin 3 → ℂ} (hkcl : onesThree ⬝ᵥ I = 0) :
    DeltaConversionHolds (recoverDeltaInternal β V I) ⟨V, I, threePhasePower V I⟩ ∧
      (1 / 3 : ℂ) * (onesThree ⬝ᵥ (recoverDeltaInternal β V I).current) = β := by
  have hIeq : -(gammaMatT *ᵥ (recoverDeltaInternal β V I).current) = I := by
    simp only [recoverDeltaInternal_current]
    rw [mulVec_add, mulVec_neg, mulVec_smul, gammaMatT_mulVec_ones, smul_zero, add_zero, neg_neg,
      mulVec_mulVec, gammaTPinv_eq_third_mul, Matrix.mul_smul,
      third_mul_gammaMatT_mul_gammaMat, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul, hkcl, zero_smul, smul_zero, sub_zero]
  refine ⟨⟨rfl, hIeq.symm, rfl, rfl⟩, ?_⟩
  have hID : (recoverDeltaInternal β V I).current =
      (1 / 3 : ℂ) • (gammaMat *ᵥ (-I)) + β • onesThree := by
    simp only [recoverDeltaInternal_current]
    rw [gammaTPinv_eq_third_mul, smul_mulVec, mulVec_neg, smul_neg]
  exact zeroSeq_of_gammaMatT_mulVec_eq hID

/-- Step 3 internal model consistency for a $\Delta$-configured ideal voltage source `(E^Δ, γ, β)`.
Also verifies that `γ = (1 / 3) * (1 ⬝ᵥ V)`. -/
theorem step3_deltaInternal_voltageSource {ED : Fin 3 → ℂ} (γ β : ℂ)
    (hED : onesThree ⬝ᵥ ED = 0) {V I : Fin 3 → ℂ}
    (hV : (ThreePhaseDeviceSpec.voltageDelta ED γ β hED).ExternalVI V I) :
    IsVoltageSourceInternal ED (recoverDeltaInternal β V I) ∧
      (1 / 3 : ℂ) * (onesThree ⬝ᵥ V) = γ := by
  rw [ThreePhaseDeviceSpec.externalVI_voltageDelta] at hV
  have hVD : (recoverDeltaInternal β V I).voltage = ED := by
    rw [recoverDeltaInternal_voltage, hV, mulVec_add, mulVec_smul, gammaMat_mulVec_ones, smul_zero,
      add_zero, mulVec_mulVec, gammaMat_mul_gammaPinv, sub_mulVec, one_mulVec, smul_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, hED, zero_smul, smul_zero, sub_zero]
  have hgam : (1 / 3 : ℂ) * (onesThree ⬝ᵥ V) = γ := by
    rw [hV, dotProduct_add, gammaPinv_eq_third_mul_transpose, smul_mulVec, dotProduct_smul,
      dotProduct_mulVec, onesThree_vecMul_gammaMatT, zero_dotProduct, smul_zero, zero_add,
      dotProduct_smul, onesThree_dotProduct_onesThree, smul_eq_mul]
    ring
  exact ⟨⟨hVD, rfl⟩, hgam⟩

/-- Step 3 internal model consistency for a $\Delta$-configured ideal current source `J^Δ`: taking
`β = (1 / 3) * (1 ⬝ᵥ J^Δ)` recovers `I^Δ = J^Δ`. -/
theorem step3_deltaInternal_currentSource (JD : Fin 3 → ℂ) {V I : Fin 3 → ℂ}
    (hI : (ThreePhaseDeviceSpec.currentDelta JD).ExternalVI V I) :
    let β : ℂ := (1 / 3 : ℂ) * (onesThree ⬝ᵥ JD)
    IsCurrentSourceInternal JD (recoverDeltaInternal β V I) := by
  intro β
  rw [ThreePhaseDeviceSpec.externalVI_currentDelta] at hI
  refine ⟨?_, rfl⟩
  rw [recoverDeltaInternal_current, hI, mulVec_neg, neg_neg, mulVec_mulVec,
    gammaTPinv_eq_third_mul, Matrix.smul_mul, third_mul_gammaMat_mul_gammaMatT, sub_mulVec,
    one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  ext p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply, mul_one, β]
  ring

/-- Step 3 internal model consistency for a $\Delta$-configured impedance `z^Δ` (`IsUnit z^Δ`):
`recoverDeltaInternal β V I` satisfies `V^Δ = z^Δ I^Δ` if and only if
`β = (1 / 3) * (1 ⬝ᵥ ((z^Δ)⁻¹ *ᵥ Γ V))` (which vanishes for balanced impedances). -/
theorem step3_deltaInternal_impedance_iff {zD : Matrix (Fin 3) (Fin 3) ℂ} (hz : IsUnit zD)
    (β₀ β : ℂ) {V I : Fin 3 → ℂ}
    (hZ : (ThreePhaseDeviceSpec.impedanceDelta zD⁻¹ β₀).ExternalVI V I) :
    IsImpedanceInternal zD (recoverDeltaInternal β V I) ↔
      β = (1 / 3 : ℂ) * (onesThree ⬝ᵥ (zD⁻¹ *ᵥ (gammaMat *ᵥ V))) := by
  rw [ThreePhaseDeviceSpec.externalVI_impedanceDelta] at hZ
  have hdet : IsUnit zD.det := (Matrix.isUnit_iff_isUnit_det zD).mp hz
  have hID_eq : (recoverDeltaInternal β V I).current =
      zD⁻¹ *ᵥ (gammaMat *ᵥ V) +
        (β - (1 / 3 : ℂ) * (onesThree ⬝ᵥ (zD⁻¹ *ᵥ (gammaMat *ᵥ V)))) • onesThree := by
    rw [recoverDeltaInternal_current, hZ, mulVec_neg, neg_neg, deltaAdmittance_def,
      ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, gammaTPinv_eq_third_mul, Matrix.smul_mul,
      third_mul_gammaMat_mul_gammaMatT, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul]
    ext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply, mul_one]
    ring
  rw [isImpedanceInternal_iff]
  refine ⟨fun ⟨hV, _⟩ ↦ ?_, fun hβ ↦ ⟨?_, rfl⟩⟩
  · have hsol : (recoverDeltaInternal β V I).current = zD⁻¹ *ᵥ (gammaMat *ᵥ V) := by
      calc
        (recoverDeltaInternal β V I).current
          = (zD⁻¹ * zD) *ᵥ (recoverDeltaInternal β V I).current := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = zD⁻¹ *ᵥ (zD *ᵥ (recoverDeltaInternal β V I).current) := by rw [← mulVec_mulVec]
        _ = zD⁻¹ *ᵥ (gammaMat *ᵥ V) := by rw [← hV, recoverDeltaInternal_voltage]
    have hzero :
        (β - (1 / 3 : ℂ) * (onesThree ⬝ᵥ (zD⁻¹ *ᵥ (gammaMat *ᵥ V)))) • onesThree = 0 := by
      have h0 := congrArg (fun x ↦ x - zD⁻¹ *ᵥ (gammaMat *ᵥ V)) (hID_eq.symm.trans hsol)
      simpa only [add_sub_cancel_left, sub_self] using h0
    have h0 := congr_fun hzero 0
    simp only [Pi.smul_apply, smul_eq_mul, onesThree_apply, mul_one, Pi.zero_apply] at h0
    exact sub_eq_zero.mp h0
  · rw [recoverDeltaInternal_voltage, hID_eq, hβ, sub_self, zero_smul, add_zero, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ### 5. Neutral voltage and zero-sequence voltage (`remark:DeviceSpec`) -/

/-- Relationship between terminal zero-sequence voltage and internal zero-sequence voltage for a
$Y$-configured device: `(1 / 3) * (1 ⬝ᵥ V) = (1 / 3) * (1 ⬝ᵥ V^Y) + V^n`. -/
theorem yZeroSeqVoltage_eq (γ : ℂ) {internal terminal : ThreePhaseTriple}
    (hconv : YConversionHolds γ internal terminal) :
    (1 / 3 : ℂ) * (onesThree ⬝ᵥ terminal.voltage) =
      (1 / 3 : ℂ) * (onesThree ⬝ᵥ internal.voltage) + γ := by
  rcases hconv with ⟨hV, _, _⟩
  rw [hV, dotProduct_add, dotProduct_smul, onesThree_dotProduct_onesThree, smul_eq_mul]
  ring

/-- For a $Y$-configured device, the neutral voltage `γ = V^n` equals the terminal zero-sequence
voltage `(1 / 3) * (1 ⬝ᵥ V)` if and only if the internal voltage has zero zero-sequence component
(`1 ⬝ᵥ V^Y = 0`). -/
theorem yNeutral_eq_zeroSeq_iff (γ : ℂ) {internal terminal : ThreePhaseTriple}
    (hconv : YConversionHolds γ internal terminal) :
    γ = (1 / 3 : ℂ) * (onesThree ⬝ᵥ terminal.voltage) ↔
      onesThree ⬝ᵥ internal.voltage = 0 := by
  rw [yZeroSeqVoltage_eq γ hconv]
  constructor
  · intro h
    have h0 : (1 / 3 : ℂ) * (onesThree ⬝ᵥ internal.voltage) = 0 := by linear_combination -h
    linear_combination 3 * h0
  · intro h
    rw [h, mul_zero, zero_add]

/-- Grounded $Y$-configured device: if the neutral is grounded through earthing impedance `z^n`
(`V^n = z^n * I^n` with neutral current `I^n = 1 ⬝ᵥ I^Y` by KCL), then `γ = -z^n * (1 ⬝ᵥ I)`. -/
theorem yGroundedNeutral_eq {zn γ : ℂ} {internal terminal : ThreePhaseTriple}
    (hconv : YConversionHolds γ internal terminal)
    (hground : γ = zn * (onesThree ⬝ᵥ internal.current)) :
    γ = -zn * (onesThree ⬝ᵥ terminal.current) := by
  rcases hconv with ⟨_, hI, _⟩
  rw [hground, hI, dotProduct_neg]
  ring

/-- Directly grounded $Y$-configured device (`z^n = 0`): `γ = 0`. -/
theorem yDirectlyGroundedNeutral_eq_zero {γ : ℂ} {internalCurrent : Fin 3 → ℂ}
    (hground : γ = (0 : ℂ) * (onesThree ⬝ᵥ internalCurrent)) :
    γ = 0 := by
  rw [hground, zero_mul]

/-- Ungrounded $Y$-configured device with balanced internal voltage (`1 ⬝ᵥ V^Y = 0`):
`γ = (1 / 3) * (1 ⬝ᵥ V)`. -/
theorem yUngroundedBalancedNeutral_eq {γ : ℂ} {internal terminal : ThreePhaseTriple}
    (hconv : YConversionHolds γ internal terminal)
    (hbal : onesThree ⬝ᵥ internal.voltage = 0) :
    γ = (1 / 3 : ℂ) * (onesThree ⬝ᵥ terminal.voltage) :=
  (yNeutral_eq_zeroSeq_iff γ hconv).mpr hbal

/-! ### 6. Concrete unbalanced three-bus three-phase network witness -/

/-- Three-bus path graph `0 - 1 - 2` used for concrete unbalanced three-phase examples. -/
def threeBusPathGraph : SimpleGraph (Fin 3) where
  Adj j k := (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Decidability of adjacency in `threeBusPathGraph`. -/
instance instDecidableRelThreeBusPathGraph : DecidableRel threeBusPathGraph.Adj := fun j k ↦
  inferInstanceAs (Decidable ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) ∨
    (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)))

/-- Non-degenerate unbalanced 3-bus three-phase network on `Fin 3` (`0 - 1 - 2`) with asymmetric
phase admittances `diag (1, 1, 2)` on line `(0, 1)` and `diag (1, 2, 3)` on line `(1, 2)`. -/
def unbalancedThreeBusNetwork : ThreePhaseNetwork (Fin 3) where
  graph := threeBusPathGraph
  seriesAdm j k :=
    if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then Matrix.diagonal ![1, 1, 2]
    else if (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) then Matrix.diagonal ![1, 2, 3]
    else 0
  shuntAdm _ _ := 0
  seriesAdm_symm j k _ := by
    fin_cases j <;> fin_cases k <;> simp

/-- Decidability of adjacency in `unbalancedThreeBusNetwork`. -/
instance instDecidableRelUnbalancedThreeBusNetwork :
    DecidableRel unbalancedThreeBusNetwork.graph.Adj :=
  inferInstanceAs (DecidableRel threeBusPathGraph.Adj)

/-- KVL check `1 ⬝ᵥ ![8, -6, -2] = 0` for the concrete $\Delta$ source voltage. -/
theorem unbalancedDeltaVolt_kvl : onesThree ⬝ᵥ (![8, -6, -2] : Fin 3 → ℂ) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, onesThree_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- Non-degenerate unbalanced 3-bus three-phase analysis problem with a $\Delta$-voltage source at
bus `0`, an ungrounded $Y$-current source (`γ = 2`) at bus `1`, and an unbalanced $Y$-impedance
(`diag (2, 4, 6)`, `γ = 1`) at bus `2`. -/
noncomputable def unbalancedThreeBusProblem : ThreePhaseAnalysisProblem (Fin 3) where
  network := unbalancedThreeBusNetwork
  device
    | 0 => .voltageDelta ![8, -6, -2] (11 / 3) 2 unbalancedDeltaVolt_kvl
    | 1 => .currentY ![1, -9, -4] 2
    | 2 => .impedanceY (Matrix.diagonal ![2, 4, 6]) 1

/-- Decidability of adjacency in `unbalancedThreeBusProblem`. -/
instance instDecidableRelUnbalancedThreeBusProblem :
    DecidableRel unbalancedThreeBusProblem.network.graph.Adj :=
  inferInstanceAs (DecidableRel threeBusPathGraph.Adj)

/-- Non-vacuity and faithfulness sanity check: `unbalancedThreeBusProblem` admits a concrete
unbalanced solution `(V, I)` satisfying `IsThreePhaseSolution`, full `ExternalModel` (including
`1 ⬝ᵥ I_0 = 0`) at all three buses, and exact Step 2–3 internal variable recovery. -/
theorem unbalancedThreeBusProblem_witness :
    let V : Fin 3 × Fin 3 → ℂ := fun (j, p) ↦
      match j with
      | 0 => ![7, -1, 5] p
      | 1 => ![4, 4, 4] p
      | 2 => ![2, 2, 2] p
    let I : Fin 3 × Fin 3 → ℂ := fun (j, p) ↦
      match j with
      | 0 => ![3, -5, 2] p
      | 1 => ![-1, 9, 4] p
      | 2 => ![-2, -4, -6] p
    IsThreePhaseSolution unbalancedThreeBusProblem V I ∧
      (∀ j : Fin 3, (unbalancedThreeBusProblem.device j).ExternalModel
        ⟨busSlice V j, busSlice I j, threePhasePower (busSlice V j) (busSlice I j)⟩) ∧
      IsVoltageSourceInternal ![8, -6, -2]
        (recoverDeltaInternal 2 (busSlice V 0) (busSlice I 0)) ∧
      IsCurrentSourceInternal ![1, -9, -4]
        (recoverYInternal 2 (busSlice V 1) (busSlice I 1)) ∧
      IsImpedanceInternal (Matrix.diagonal ![1 / 2, 1 / 4, 1 / 6])
        (recoverYInternal 1 (busSlice V 2) (busSlice I 2)) := by
  intro V I
  have hIY : I = admittanceMatrix unbalancedThreeBusProblem.network *ᵥ V := by
    ext ⟨j, p⟩
    have h := congr_fun (nodalCurrent_eq_admittanceMatrix_mulVec
      unbalancedThreeBusNetwork V j) p
    change (admittanceMatrix unbalancedThreeBusProblem.network *ᵥ V) (j, p) = _ at h
    rw [h]
    fin_cases j <;> fin_cases p <;>
      simp [I, V, unbalancedThreeBusNetwork, threeBusPathGraph, Fin.sum_univ_three,
        mulVec, dotProduct] <;>
      norm_num
  have hE0 : (unbalancedThreeBusProblem.device 0).ExternalVI (busSlice V 0) (busSlice I 0) := by
    rw [unbalancedThreeBusProblem, ThreePhaseDeviceSpec.externalVI_voltageDelta]
    rw [gammaPinv_eq_third_mul_transpose, smul_mulVec]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply, mul_one, busSlice_apply,
      V]
    rw [gammaMatT_eq]
    fin_cases p <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hE1 : (unbalancedThreeBusProblem.device 1).ExternalVI (busSlice V 1) (busSlice I 1) := by
    rw [unbalancedThreeBusProblem, ThreePhaseDeviceSpec.externalVI_currentY]
    ext p
    fin_cases p <;> simp [busSlice_apply, I]
  have hE2 : (unbalancedThreeBusProblem.device 2).ExternalVI (busSlice V 2) (busSlice I 2) := by
    rw [unbalancedThreeBusProblem, ThreePhaseDeviceSpec.externalVI_impedanceY]
    ext p
    fin_cases p <;>
      simp [busSlice_apply, V, I, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        onesThree_apply] <;>
      norm_num
  have hExtVI : ∀ j : Fin 3,
      (unbalancedThreeBusProblem.device j).ExternalVI (busSlice V j) (busSlice I j) := by
    intro j
    fin_cases j
    · exact hE0
    · exact hE1
    · exact hE2
  have hkcl0 : onesThree ⬝ᵥ busSlice I 0 = 0 := by
    simp only [dotProduct, busSlice_apply, I, Fin.sum_univ_three, onesThree_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hMod : ∀ j : Fin 3, (unbalancedThreeBusProblem.device j).ExternalModel
      ⟨busSlice V j, busSlice I j, threePhasePower (busSlice V j) (busSlice I j)⟩ := by
    intro j
    rw [ThreePhaseDeviceSpec.externalModel_iff_externalVI]
    refine ⟨hExtVI j, fun hkind ↦ ?_, rfl⟩
    fin_cases j
    · exact hkcl0
    · simp [unbalancedThreeBusProblem] at hkind
    · simp [unbalancedThreeBusProblem] at hkind
  have hmulInv : Matrix.diagonal ![(1 / 2 : ℂ), 1 / 4, 1 / 6] *
      Matrix.diagonal ![2, 4, 6] = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  have hdiagInv : (Matrix.diagonal ![(1 / 2 : ℂ), 1 / 4, 1 / 6])⁻¹ =
      Matrix.diagonal ![2, 4, 6] :=
    Matrix.inv_eq_right_inv hmulInv
  have hz2 : IsUnit (Matrix.diagonal ![(1 / 2 : ℂ), 1 / 4, 1 / 6]) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_three]
  have hE2' : (ThreePhaseDeviceSpec.impedanceY (Matrix.diagonal ![(1 / 2 : ℂ), 1 / 4, 1 / 6])⁻¹
      1).ExternalVI (busSlice V 2) (busSlice I 2) := by
    rw [hdiagInv]
    exact hE2
  refine ⟨⟨hIY, hExtVI⟩, hMod,
    (step3_deltaInternal_voltageSource (11 / 3) 2 unbalancedDeltaVolt_kvl hE0).1,
    step2_yInternal_currentSource ![1, -9, -4] 2 hE1,
    step2_yInternal_impedance hz2 1 hE2'⟩

end Papers.arxiv_2207_12519
