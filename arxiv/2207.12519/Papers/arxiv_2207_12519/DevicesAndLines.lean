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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2207_12519.ConversionMatrix

/-!
# Three-Phase Devices, Lines, and Network Equations (`arXiv:2207.12519v1`, Sections 2.2–2.5)

This module formalizes the device, line, and network models of Steven H. Low's
*A Three-phase Power Flow Model and Balanced Network Analysis* (`arXiv:2207.12519v1`):

- **Device power operator**: `threePhasePower V I := diag (V ⊗ₖ Iᴴ) = V * star I`.
- **Internal models & conversion rules** (`sec:3pBFM; subsec:InternalModels`): $Y$ and $\Delta$
  internal-to-terminal maps (`YConversionHolds`, `DeltaConversionHolds`), Remarks 1–2
  (total terminal and internal power identities), and the sharp conjugate correction in Eq. (4e)
  (`eq:l2landterminal.s1b`, plus a standing-assumption-compliant counterexample to the
  unconjugated $\beta V^\Delta$ term).
- **External device models** (`sec:3pBFM; subsec:ExternalModels`): $Y$ and $\Delta$ external
  models for ideal voltage sources, current sources, power sources, and impedances (Tables II–III),
  equivalences with internal models, Remark 4 ($\Delta$–$Y$ transformation for voltage/current
  sources, general and balanced cases), and `deltaAdmittance` $Y^\Delta = \Gamma^{\sf T} y^\Delta
  \Gamma$ (Laplacian form when $y^\Delta$ is diagonal, symmetric when $y^\Delta$ is symmetric).
- **Three-phase line and network models** (`subsec:3pLine`, `subsec:NetworkModel`): line
  sending-end currents and powers `(I_jk, S_jk)`, `ThreePhaseLine`, `ThreePhaseNetwork` on a
  `SimpleGraph`, and the nodal `admittanceMatrix` $Y$ with current balance `I = Y V` (`eq:I=YV.2`).

## Main declarations

- `threePhasePower`, `conjVec`, `ThreePhaseTriple`: canonical three-phase power pairing
  `V * star I` and terminal/internal vector triple `(V, I, s)`.
- `IsVoltageSourceInternal`, `IsCurrentSourceInternal`, `IsPowerSourceInternal`,
  `IsImpedanceInternal`: internal models.
- `YConversionHolds`, `DeltaConversionHolds`, `yTotalPower_eq`, `yTotalPower_eq_of_ungrounded`,
  `deltaTotalTerminalPower_eq`, `deltaTotalInternalPower_eq`, `deltaTerminalPower_of_internal`,
  `deltaInternalPower_of_terminal`, `deltaInternalPower_eq_4e_counterexample`:
  conversion rules (Eq. (3)–(4e)) and Remarks 1–2.
- `YVoltageSourceExternal`, `YCurrentSourceExternal`, `YPowerSourceExternal`,
  `YImpedanceExternal`: Table II (`table:IdealDevicesY`) external models.
- `deltaAdmittance`, `deltaAdmittance_diag`, `DeltaVoltageSourceExternal`,
  `DeltaCurrentSourceExternal`, `DeltaPowerSourceExternal`, `DeltaImpedanceExternal`:
  Table III (`table:IdealDevicesD`) external models.
- `deltaVoltageSource_yEquivalent`, `deltaVoltageSource_yEquivalent_balanced`,
  `deltaCurrentSource_yEquivalent`, `deltaCurrentSource_yEquivalent_balanced`,
  `deltaCurrentSource_yEquivalent_sign_counterexample`:
  Remark 4 ($\Delta$–$Y$ transformation) and sign-discrepancy counterexample.
- `ThreePhaseLine`, `ThreePhaseNetwork`, `lineSendingCurrent`, `lineSendingPowerMatrix`,
  `lineSendingPower`, `admittanceMatrix`, `nodalCurrent_eq_admittanceMatrix_mulVec`:
  three-phase line and network equations (`eq:defYjk`, `eq:I=YV.2`).

## Source correspondence

- `3PhaseBIM.tex`:
  - Section 2.2 (`\label{sec:3pBFM; subsec:InternalModels}`, lines 173–502)
  - Section 2.3 (`\label{sec:3pBFM; subsec:ExternalModels}`, lines 503–703)
  - Section 2.4 (`\label{part: NetworkModels; ch:UnbalancedNk; sec:ComponentModels; subsec:3pLine}`,
    lines 708–773)
  - Section 2.5 (`\label{sec:3pBFM; subsec:NetworkModel}`, lines 775–841)

## Formalization Notes

1. In `3PhaseBIM.tex:447` (`eq:l2landterminal.s1b`,
   compiled Eq. (4e), `arXiv:2207.12519v1`),
   $s^\Delta = -\mathrm{diag}(\Gamma(V I^{\sf H})\Gamma^\dag) + \beta V^\Delta$ omits the complex
   conjugate on $\beta$; the exact identity proved in `deltaInternalPower_of_terminal` has
   `star β • V^\Delta`, and `deltaInternalPower_eq_4e_counterexample` refutes the unconjugated term.
2. In `3PhaseBIM.tex:695,699` (`remark:DYtransformation.1`,
   `arXiv:2207.12519v1`), the $Y$ equivalent of a $\Delta$-configured current source $J^\Delta$
   is written with an extra minus sign ($J^Y = -\Gamma^{\sf T} J^\Delta$), which produces terminal
   current $I = -J^Y = +\Gamma^{\sf T} J^\Delta$ rather than $-\Gamma^{\sf T} J^\Delta$; the exact
   equivalent matching Table II is `JY := gammaMatT *ᵥ JD` (`deltaCurrentSource_yEquivalent`), and
   `deltaCurrentSource_yEquivalent_sign_counterexample` refutes the negated formula.
3. Note also `3PhaseBIM.tex:613–619` displays the closed-form Laplacian entries of $Y^\Delta$ for a
   diagonal `y^\Delta` (`deltaAdmittance_diag`), whereas the general formula
   $Y^\Delta = \Gamma^{\sf T} y^\Delta \Gamma$ holds for arbitrary $3 \times 3$ matrices
   (`deltaAdmittance`).
-/

@[expose] public section

namespace Papers.arxiv_2207_12519

open Complex Matrix
open scoped BigOperators

/-! ### 1. Componentwise conjugate and three-phase power -/

/-- Componentwise complex conjugate $\overline{x} \in \mathbb{C}^n$ of a complex vector. -/
def conjVec {ι : Type*} (x : ι → ℂ) : ι → ℂ := star x

@[simp, grind =]
theorem conjVec_apply {ι : Type*} (x : ι → ℂ) (p : ι) : conjVec x p = star (x p) := rfl

@[simp, grind =]
theorem conjVec_conjVec {ι : Type*} (x : ι → ℂ) : conjVec (conjVec x) = x := star_star x

/-- Three-phase power vector $\mathrm{diag}(V I^{\sf H}) \in \mathbb{C}^n$, whose $p$-th entry is
`V p * star (I p)`. -/
def threePhasePower {ι : Type*} (V I : ι → ℂ) : ι → ℂ := fun p ↦ V p * star (I p)

theorem threePhasePower_def {ι : Type*} (V I : ι → ℂ) :
    threePhasePower V I = fun p ↦ V p * star (I p) := rfl

@[simp, grind =]
theorem threePhasePower_apply {ι : Type*} (V I : ι → ℂ) (p : ι) :
    threePhasePower V I p = V p * star (I p) := rfl

/-- Diagonal matrix representation: `threePhasePower V I = diag (vecMulVec V (star I))`. -/
theorem threePhasePower_eq_diag_vecMulVec {ι : Type*} (V I : ι → ℂ) :
    threePhasePower V I = Matrix.diag (Matrix.vecMulVec V (star I)) := rfl

/-- Total three-phase power equals the dot product `V ⬝ᵥ star I`. -/
theorem onesThree_dotProduct_threePhasePower (V I : Fin 3 → ℂ) :
    onesThree ⬝ᵥ threePhasePower V I = V ⬝ᵥ star I := by
  simp only [dotProduct, Fin.sum_univ_three, onesThree_apply, threePhasePower_apply, one_mul,
    Pi.star_apply]

/-- Linear transformation law for `diag (A (V Iᴴ) B)` when `V' = A V` and `I' = Bᴴ I`. -/
theorem threePhasePower_linear {m n : Type*} [Fintype m] (A B : Matrix n m ℂ)
    (V I : m → ℂ) :
    threePhasePower (A *ᵥ V) (B *ᵥ I) =
      Matrix.diag (A * Matrix.vecMulVec V (star I) * Bᴴ) := by
  ext p
  simp only [threePhasePower_apply, Matrix.diag_apply, Matrix.mul_apply, mulVec, dotProduct,
    vecMulVec_apply, conjTranspose_apply, star_sum, star_mul', Pi.star_apply]
  calc
    (∑ k : m, A p k * V k) * ∑ l : m, star (B p l) * star (I l)
      = ∑ k : m, ∑ l : m, (A p k * (V k * star (I l))) * star (B p l) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : m, (∑ k : m, A p k * (V k * star (I l))) * star (B p l) := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]

/-- Auxiliary `threePhasePower` sum identity with `h` factored on the left. -/
theorem dotProduct_threePhasePower_eq_star_mulVec (V I h : Fin 3 → ℂ) :
    h ⬝ᵥ threePhasePower V I = (h * V) ⬝ᵥ star I := by
  simp only [dotProduct, Pi.mul_apply, threePhasePower_apply, mul_assoc, Pi.star_apply]

/-! ### 2. Internal device models and conversion rules (`sec:3pBFM; subsec:InternalModels`) -/

/-- A three-phase `(V, I, s)` triple (either internal or terminal variables). -/
@[ext]
structure ThreePhaseTriple where
  /-- Three-phase voltage vector `V ∈ ℂ³`. -/
  voltage : Fin 3 → ℂ
  /-- Three-phase current vector `I ∈ ℂ³`. -/
  current : Fin 3 → ℂ
  /-- Three-phase complex power vector `s ∈ ℂ³`. -/
  power : Fin 3 → ℂ

/-- Power-consistency relation `s = diag (V Iᴴ)` on a `ThreePhaseTriple`. -/
def ThreePhaseTriple.IsPowerConsistent (x : ThreePhaseTriple) : Prop :=
  x.power = threePhasePower x.voltage x.current

@[simp, grind =]
theorem ThreePhaseTriple.isPowerConsistent_iff (x : ThreePhaseTriple) :
    x.IsPowerConsistent ↔ x.power = threePhasePower x.voltage x.current := Iff.rfl

/-- Internal model of an ideal voltage source: `V^{Y/Δ} = E` and `s^{Y/Δ} = diag (V Iᴴ)`. -/
def IsVoltageSourceInternal (E : Fin 3 → ℂ) (x : ThreePhaseTriple) : Prop :=
  x.voltage = E ∧ x.IsPowerConsistent

theorem isVoltageSourceInternal_iff (E : Fin 3 → ℂ) (x : ThreePhaseTriple) :
    IsVoltageSourceInternal E x ↔ x.voltage = E ∧ x.IsPowerConsistent := Iff.rfl

/-- Internal model of an ideal current source: `I^{Y/Δ} = J` and `s^{Y/Δ} = diag (V Iᴴ)`. -/
def IsCurrentSourceInternal (J : Fin 3 → ℂ) (x : ThreePhaseTriple) : Prop :=
  x.current = J ∧ x.IsPowerConsistent

theorem isCurrentSourceInternal_iff (J : Fin 3 → ℂ) (x : ThreePhaseTriple) :
    IsCurrentSourceInternal J x ↔ x.current = J ∧ x.IsPowerConsistent := Iff.rfl

/-- Internal model of an ideal power source: `s^{Y/Δ} = σ` and `s^{Y/Δ} = diag (V Iᴴ)`. -/
def IsPowerSourceInternal (σ : Fin 3 → ℂ) (x : ThreePhaseTriple) : Prop :=
  x.power = σ ∧ x.IsPowerConsistent

theorem isPowerSourceInternal_iff (σ : Fin 3 → ℂ) (x : ThreePhaseTriple) :
    IsPowerSourceInternal σ x ↔ x.power = σ ∧ x.IsPowerConsistent := Iff.rfl

/-- Internal model of an impedance `z : Matrix (Fin 3) (Fin 3) ℂ`:
`V^{Y/Δ} = z I^{Y/Δ}` and `s^{Y/Δ} = diag (V Iᴴ)`. -/
def IsImpedanceInternal (z : Matrix (Fin 3) (Fin 3) ℂ) (x : ThreePhaseTriple) : Prop :=
  x.voltage = z *ᵥ x.current ∧ x.IsPowerConsistent

theorem isImpedanceInternal_iff (z : Matrix (Fin 3) (Fin 3) ℂ) (x : ThreePhaseTriple) :
    IsImpedanceInternal z x ↔ x.voltage = z *ᵥ x.current ∧ x.IsPowerConsistent := Iff.rfl

/-- $Y$-configuration conversion rule:
`V = V^Y + γ • 1`, `I = -I^Y`, `s = -(s^Y + γ • star I^Y)`. -/
def YConversionHolds (γ : ℂ) (internal terminal : ThreePhaseTriple) : Prop :=
  terminal.voltage = internal.voltage + γ • onesThree ∧
    terminal.current = -internal.current ∧
    terminal.power = -(internal.power + γ • star internal.current)

@[simp, grind =]
theorem yConversionHolds_iff (γ : ℂ) (internal terminal : ThreePhaseTriple) :
    YConversionHolds γ internal terminal ↔
      terminal.voltage = internal.voltage + γ • onesThree ∧
        terminal.current = -internal.current ∧
        terminal.power = -(internal.power + γ • star internal.current) := Iff.rfl

/-- Inverse $Y$-configuration conversion: recovering internal `(V^Y, I^Y, s^Y)` from
terminal `(V, I)` when `s^Y = diag (V^Y (I^Y)ᴴ)`. -/
theorem yInternal_of_terminal {γ : ℂ} {internal terminal : ThreePhaseTriple}
    (hconv : YConversionHolds γ internal terminal) (hint : internal.IsPowerConsistent) :
    internal.voltage = terminal.voltage - γ • onesThree ∧
      internal.current = -terminal.current ∧
      internal.power = -threePhasePower (terminal.voltage - γ • onesThree) terminal.current := by
  rcases hconv with ⟨hV, hI, _⟩
  have hV' : internal.voltage = terminal.voltage - γ • onesThree := eq_sub_of_add_eq hV.symm
  have hI' : internal.current = -terminal.current := (neg_eq_iff_eq_neg.mpr hI).symm
  refine ⟨hV', hI', ?_⟩
  rw [hint, hV', hI']
  ext p
  simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg]

/-- Forward $Y$-conversion automatically preserves terminal power consistency
`s = diag (V Iᴴ)` when `s^Y = diag (V^Y (I^Y)ᴴ)`. -/
theorem yTerminal_isPowerConsistent {γ : ℂ} {internal terminal : ThreePhaseTriple}
    (hconv : YConversionHolds γ internal terminal) (hint : internal.IsPowerConsistent) :
    terminal.IsPowerConsistent := by
  rcases hconv with ⟨hV, hI, hs⟩
  rw [ThreePhaseTriple.IsPowerConsistent, hs, hV, hI, hint]
  ext p
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply,
    mul_one, threePhasePower_apply, star_neg, mul_neg, neg_add_rev, add_mul, Pi.star_apply]

/-- Total terminal power of a $Y$-configured device is
`1 ⬝ᵥ s = -(1 ⬝ᵥ s^Y) - γ * (1 ⬝ᵥ star I^Y)`. -/
theorem yTotalPower_eq {γ : ℂ} {internal terminal : ThreePhaseTriple}
    (hconv : YConversionHolds γ internal terminal) :
    onesThree ⬝ᵥ terminal.power =
      -(onesThree ⬝ᵥ internal.power) - γ * (onesThree ⬝ᵥ star internal.current) := by
  rcases hconv with ⟨_, _, hs⟩
  rw [hs, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Total terminal power of an ungrounded $Y$-configured device: when `1 ⬝ᵥ I^Y = 0` by KCL,
`1 ⬝ᵥ s = -(1 ⬝ᵥ s^Y)`. -/
theorem yTotalPower_eq_of_ungrounded {γ : ℂ} {internal terminal : ThreePhaseTriple}
    (hconv : YConversionHolds γ internal terminal) (hkcl : onesThree ⬝ᵥ internal.current = 0) :
    onesThree ⬝ᵥ terminal.power = -(onesThree ⬝ᵥ internal.power) := by
  have hstar : onesThree ⬝ᵥ star internal.current = 0 := by
    have hconj := congrArg star hkcl
    simpa only [star_zero, dotProduct, star_sum, star_mul', onesThree_apply, star_one, one_mul,
      Pi.star_apply] using hconj
  rw [yTotalPower_eq hconv, hstar, mul_zero, sub_zero]

/-- $\Delta$-configuration conversion rule:
`V^Δ = Γ V`, `I = -Γᵀ I^Δ`, together with power consistency `s = diag (V Iᴴ)` and
`s^Δ = diag (V^Δ (I^Δ)ᴴ)`. -/
def DeltaConversionHolds (internal terminal : ThreePhaseTriple) : Prop :=
  internal.voltage = gammaMat *ᵥ terminal.voltage ∧
    terminal.current = -(gammaMatT *ᵥ internal.current) ∧
    internal.IsPowerConsistent ∧ terminal.IsPowerConsistent

@[simp, grind =]
theorem deltaConversionHolds_iff (internal terminal : ThreePhaseTriple) :
    DeltaConversionHolds internal terminal ↔
      internal.voltage = gammaMat *ᵥ terminal.voltage ∧
        terminal.current = -(gammaMatT *ᵥ internal.current) ∧
        internal.IsPowerConsistent ∧ terminal.IsPowerConsistent := Iff.rfl

/-- In a $\Delta$-configured device, KVL `1 ⬝ᵥ V^Δ = 0` and KCL `1 ⬝ᵥ I = 0` hold
automatically. -/
theorem delta_kvl_kcl {internal terminal : ThreePhaseTriple}
    (hconv : DeltaConversionHolds internal terminal) :
    onesThree ⬝ᵥ internal.voltage = 0 ∧ onesThree ⬝ᵥ terminal.current = 0 := by
  rcases hconv with ⟨hV, hI, _, _⟩
  refine ⟨?_, ?_⟩
  · rw [hV, onesThree_dotProduct_gammaMat_mulVec]
  · rw [hI, dotProduct_neg, onesThree_dotProduct_gammaMatT_mulVec, neg_zero]

/-- Forward $\Delta$-to-terminal power conversion: given internal `(V^Δ, I^Δ)` with
`1 ⬝ᵥ V^Δ = 0`, any terminal `(V, I)` satisfying `Γ V = V^Δ` and `I = -Γᵀ I^Δ` has
`γ := (1/3) * (1 ⬝ᵥ V)` and `s = -diag(Γ^\dag (V^Δ (I^Δ)ᴴ) Γ) + γ • star I`. -/
theorem deltaTerminalPower_of_internal (VD ID V I : Fin 3 → ℂ)
    (hV : gammaMat *ᵥ V = VD) (hI : I = -(gammaMatT *ᵥ ID)) :
    let γ : ℂ := (1 / 3 : ℂ) * (onesThree ⬝ᵥ V)
    onesThree ⬝ᵥ VD = 0 ∧
      threePhasePower V I =
        -Matrix.diag (gammaPinv * Matrix.vecMulVec VD (star ID) * gammaMat) + γ • star I := by
  intro γ
  have ⟨hVD, hsol⟩ := (gammaMat_mulVec_eq_iff VD V).mp hV
  obtain ⟨γ', hVsol⟩ := hsol
  have hγ : γ' = γ := (zeroSeq_of_gammaMat_mulVec_eq hVsol).symm
  subst hγ
  refine ⟨hVD, ?_⟩
  have hVsplit : V = gammaPinv *ᵥ VD + γ • onesThree := by
    rw [hVsol, gammaPinv_eq_third_mul_transpose, smul_mulVec]
  have hL1 :
      threePhasePower (gammaPinv *ᵥ VD) (-(gammaMatT *ᵥ ID)) =
        -Matrix.diag (gammaPinv * Matrix.vecMulVec VD (star ID) * gammaMat) := by
    have hdiag :
        threePhasePower (gammaPinv *ᵥ VD) (gammaMatT *ᵥ ID) =
          Matrix.diag (gammaPinv * Matrix.vecMulVec VD (star ID) * gammaMat) := by
      have hG := threePhasePower_linear gammaPinv gammaMatT VD ID
      rwa [conjTranspose_gammaMatT] at hG
    ext p
    have hp := congr_fun hdiag p
    simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg] at hp ⊢
    rw [← hp]
  rw [hI]
  ext p
  have hp1 := congr_fun hL1 p
  have hpV := congr_fun hVsplit p
  simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply,
    mul_one, Pi.neg_apply, star_neg, mul_neg, Pi.star_apply] at hp1 hpV ⊢
  rw [hpV, add_mul]
  calc
    -((gammaPinv *ᵥ VD) p * star ((gammaMatT *ᵥ ID) p) + γ * star ((gammaMatT *ᵥ ID) p))
      = -((gammaPinv *ᵥ VD) p * star ((gammaMatT *ᵥ ID) p)) +
          -(γ * star ((gammaMatT *ᵥ ID) p)) := by ring
    _ = -(Matrix.diag (gammaPinv * Matrix.vecMulVec VD (star ID) * gammaMat) p) +
          -(γ * star ((gammaMatT *ᵥ ID) p)) := by rw [hp1]

/-- Total terminal power of a $\Delta$-configured device is independent of the zero-sequence
voltage `γ` and loop current `β`. -/
theorem deltaTotalTerminalPower_eq {internal terminal : ThreePhaseTriple}
    (hconv : DeltaConversionHolds internal terminal) :
    onesThree ⬝ᵥ terminal.power =
      -(onesThree ⬝ᵥ Matrix.diag
        (gammaPinv * Matrix.vecMulVec internal.voltage (star internal.current) * gammaMat)) := by
  have hkcl : onesThree ⬝ᵥ terminal.current = 0 := (delta_kvl_kcl hconv).2
  rcases hconv with ⟨hV, hI, _, hsT⟩
  obtain ⟨_, hs⟩ := deltaTerminalPower_of_internal internal.voltage internal.current
    terminal.voltage terminal.current hV.symm hI
  rw [hsT, hs, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have hstar : onesThree ⬝ᵥ star terminal.current = 0 := by
    have hconj := congrArg star hkcl
    simpa only [star_zero, dotProduct, star_sum, star_mul', onesThree_apply, star_one, one_mul,
      Pi.star_apply] using hconj
  rw [hstar, mul_zero, add_zero]

/-- Converse terminal-to-$\Delta$ power conversion: given terminal `(V, I)` with `1 ⬝ᵥ I = 0`,
any internal `(V^Δ, I^Δ)` satisfying `V^Δ = Γ V` and `-Γᵀ I^Δ = I` has
`β := (1/3) * (1 ⬝ᵥ I^Δ)` and `s^Δ = -diag(Γ (V Iᴴ) Γ^\dag) + (star β) • V^Δ`. -/
theorem deltaInternalPower_of_terminal (V I VD ID : Fin 3 → ℂ)
    (hV : VD = gammaMat *ᵥ V) (hI : -(gammaMatT *ᵥ ID) = I) :
    let β : ℂ := (1 / 3 : ℂ) * (onesThree ⬝ᵥ ID)
    onesThree ⬝ᵥ I = 0 ∧
      threePhasePower VD ID =
        -Matrix.diag (gammaMat * Matrix.vecMulVec V (star I) * gammaPinv) + star β • VD := by
  intro β
  have hGI : gammaMatT *ᵥ ID = -I := neg_eq_iff_eq_neg.mp hI
  have ⟨hIneg, hsol⟩ := (gammaMatT_mulVec_eq_iff (-I) ID).mp hGI
  obtain ⟨β', hIDsol⟩ := hsol
  have hIzero : onesThree ⬝ᵥ I = 0 := by
    rw [dotProduct_neg, neg_eq_zero] at hIneg
    exact hIneg
  have hβ : β' = β := (zeroSeq_of_gammaMatT_mulVec_eq hIDsol).symm
  subst hβ
  refine ⟨hIzero, ?_⟩
  have hIDsplit : ID = -(gammaTPinv *ᵥ I) + β • onesThree := by
    rw [hIDsol, gammaTPinv_eq_third_mul, mulVec_neg, smul_neg, smul_mulVec]
  have hGpinvH : gammaTPinvᴴ = gammaPinv := by
    rw [gammaTPinv_eq_third_mul, gammaPinv_eq_third_mul_transpose, conjTranspose_smul,
      conjTranspose_gammaMat]
    congr 1
    simp
  have hL1 :
      threePhasePower (gammaMat *ᵥ V) (-(gammaTPinv *ᵥ I)) =
        -Matrix.diag (gammaMat * Matrix.vecMulVec V (star I) * gammaPinv) := by
    have hdiag := threePhasePower_linear gammaMat gammaTPinv V I
    rw [hGpinvH] at hdiag
    ext p
    have hp := congr_fun hdiag p
    simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg] at hp ⊢
    rw [← hp]
  rw [hV, hIDsplit]
  ext p
  have hp1 := congr_fun hL1 p
  simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply,
    mul_one, Pi.neg_apply, star_add, mul_add] at hp1 ⊢
  simp only [star_neg, mul_neg] at hp1
  have hneg1 : -((gammaMat *ᵥ V) p * star ((gammaTPinv *ᵥ I) p)) =
      -(Matrix.diag (gammaMat * Matrix.vecMulVec V (star I) * gammaPinv) p) := hp1
  calc
    (gammaMat *ᵥ V) p * star (-(gammaTPinv *ᵥ I) p) + (gammaMat *ᵥ V) p * star β
      = -((gammaMat *ᵥ V) p * star ((gammaTPinv *ᵥ I) p)) + star β * (gammaMat *ᵥ V) p := by
          rw [star_neg, mul_neg, mul_comm ((gammaMat *ᵥ V) p) (star β)]
    _ = -(Matrix.diag (gammaMat * Matrix.vecMulVec V (star I) * gammaPinv) p) +
          star β * (gammaMat *ᵥ V) p := by rw [hneg1]

/-- Counterexample showing that the loop-current term in internal $\Delta$ power conversion
requires `(star β) • V^Δ` rather than `β • V^Δ`: for balanced `V = α_+`, `I = 0` (`1 ⬝ᵥ I = 0`),
`V^Δ = Γ V = (1 - α) α_+`, and purely imaginary loop flow `ID = Complex.I • 1` (`β = i`),
`s^Δ = V^Δ * star ID = -i • V^Δ ≠ +i • V^Δ`. -/
theorem deltaInternalPower_eq_4e_counterexample :
    let V : Fin 3 → ℂ := alphaPos
    let I : Fin 3 → ℂ := 0
    let VD : Fin 3 → ℂ := gammaMat *ᵥ V
    let ID : Fin 3 → ℂ := Complex.I • onesThree
    let β : ℂ := (1 / 3 : ℂ) * (onesThree ⬝ᵥ ID)
    onesThree ⬝ᵥ I = 0 ∧
      VD = gammaMat *ᵥ V ∧
      -(gammaMatT *ᵥ ID) = I ∧
      β = Complex.I ∧
      threePhasePower VD ID =
        -Matrix.diag (gammaMat * Matrix.vecMulVec V (star I) * gammaPinv) + star β • VD ∧
      threePhasePower VD ID ≠
        -Matrix.diag (gammaMat * Matrix.vecMulVec V (star I) * gammaPinv) + β • VD := by
  intro V I VD ID β
  have hI : -(gammaMatT *ᵥ ID) = I := by
    simp [ID, mulVec_smul, gammaMatT_mulVec_ones, I]
  have hβ : β = Complex.I := by
    simp only [β, ID, dotProduct_smul, onesThree_dotProduct_onesThree, smul_eq_mul]
    ring
  have hI0 : onesThree ⬝ᵥ I = 0 := by simp [I]
  have hExact := (deltaInternalPower_of_terminal V I VD ID rfl hI).2
  refine ⟨hI0, rfl, hI, hβ, hExact, ?_⟩
  intro hBad
  have hdiff : star β • VD = β • VD := by
    have h0 := hExact.symm.trans hBad
    exact add_left_cancel h0
  have h0 : (star β • VD) 0 = (β • VD) 0 := congr_fun hdiff 0
  have hVD0 : VD 0 = 1 - alpha := by
    change (gammaMat *ᵥ alphaPos) 0 = 1 - alpha
    rw [gammaMat_mulVec_alphaPos, Pi.smul_apply, alphaPos_zero, smul_eq_mul, mul_one]
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hβ, Complex.star_def,
    Complex.conj_I, hVD0] at h0
  have hI0 : (2 : ℂ) * Complex.I * (1 - alpha) = 0 := by linear_combination -h0
  rcases mul_eq_zero.mp hI0 with h2I | h1a
  · have hIeq0 : Complex.I = 0 := by linear_combination (1 / 2 : ℂ) * h2I
    exact Complex.I_ne_zero hIeq0
  · exact one_sub_alpha_ne_zero h1a

/-- Total internal power `1 ⬝ᵥ s^Δ` of a $\Delta$-configured device is independent of the
circulating loop current `β` because `1 ⬝ᵥ V^Δ = 0`. -/
theorem deltaTotalInternalPower_eq {internal terminal : ThreePhaseTriple}
    (hconv : DeltaConversionHolds internal terminal) :
    onesThree ⬝ᵥ internal.power =
      -(onesThree ⬝ᵥ Matrix.diag
        (gammaMat * Matrix.vecMulVec terminal.voltage
          (star terminal.current) * gammaPinv)) := by
  have hkvl : onesThree ⬝ᵥ internal.voltage = 0 := (delta_kvl_kcl hconv).1
  rcases hconv with ⟨hV, hI, hsI, _⟩
  obtain ⟨_, hs⟩ := deltaInternalPower_of_terminal terminal.voltage terminal.current
    internal.voltage internal.current hV hI.symm
  rw [hsI, hs, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, hkvl, mul_zero,
    add_zero]

/-! ### 3. External device models (Tables II and III, `sec:3pBFM; subsec:ExternalModels`) -/

/-- External model of a $Y$-configured ideal voltage source `(E^Y, γ)`. -/
def YVoltageSourceExternal (EY : Fin 3 → ℂ) (γ : ℂ) (terminal : ThreePhaseTriple) : Prop :=
  terminal.voltage = EY + γ • onesThree ∧
    terminal.power = threePhasePower EY terminal.current + γ • star terminal.current

/-- External model of a $Y$-configured ideal current source `J^Y`. -/
def YCurrentSourceExternal (JY : Fin 3 → ℂ) (terminal : ThreePhaseTriple) : Prop :=
  terminal.current = -JY ∧
    terminal.power = -threePhasePower terminal.voltage JY

/-- External model of a $Y$-configured ideal power source `(σ^Y, γ)`. -/
def YPowerSourceExternal (σY : Fin 3 → ℂ) (γ : ℂ) (terminal : ThreePhaseTriple) : Prop :=
  star terminal.current * (terminal.voltage - γ • onesThree) = -σY ∧
    terminal.power = -σY + γ • star terminal.current

/-- External model of a $Y$-configured impedance with admittance `y^Y := (z^Y)⁻¹` and
neutral voltage `γ`. -/
def YImpedanceExternal (yY : Matrix (Fin 3) (Fin 3) ℂ) (γ : ℂ)
    (terminal : ThreePhaseTriple) : Prop :=
  terminal.current = -(yY *ᵥ (terminal.voltage - γ • onesThree)) ∧
    terminal.power = -threePhasePower terminal.voltage (yY *ᵥ (terminal.voltage - γ • onesThree))

/-- Derivation of the $Y$-configured voltage source external model from its internal model and
conversion rule. -/
theorem yVoltageSource_internal_to_external (EY : Fin 3 → ℂ) (γ : ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsVoltageSourceInternal EY internal) (hconv : YConversionHolds γ internal terminal) :
    YVoltageSourceExternal EY γ terminal := by
  rcases hint with ⟨hE, hs⟩
  have hcons := yTerminal_isPowerConsistent hconv hs
  rcases hconv with ⟨hV, _, _⟩
  refine ⟨by rwa [hE] at hV, ?_⟩
  rw [hcons, hV, hE]
  ext p
  simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply,
    mul_one, add_mul, Pi.star_apply]

/-- Derivation of the $Y$-configured current source external model from its internal model and
conversion rule. -/
theorem yCurrentSource_internal_to_external (JY : Fin 3 → ℂ) (γ : ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsCurrentSourceInternal JY internal) (hconv : YConversionHolds γ internal terminal) :
    YCurrentSourceExternal JY terminal := by
  rcases hint with ⟨hJ, hs⟩
  have hcons := yTerminal_isPowerConsistent hconv hs
  rcases hconv with ⟨_, hI, _⟩
  have hIJ : terminal.current = -JY := by rwa [hJ] at hI
  refine ⟨hIJ, ?_⟩
  rw [hcons, hIJ]
  ext p
  simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg]

/-- Derivation of the $Y$-configured impedance external model (`IsUnit z^Y`, `y^Y = (z^Y)⁻¹`)
from its internal model and conversion rule. -/
theorem yImpedance_internal_to_external {zY : Matrix (Fin 3) (Fin 3) ℂ} (hz : IsUnit zY) (γ : ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsImpedanceInternal zY internal) (hconv : YConversionHolds γ internal terminal) :
    YImpedanceExternal zY⁻¹ γ terminal := by
  rcases hint with ⟨hZ, hs⟩
  have hcons := yTerminal_isPowerConsistent hconv hs
  rcases hconv with ⟨hV, hI, _⟩
  have hdet : IsUnit zY.det := (Matrix.isUnit_iff_isUnit_det zY).mp hz
  have hIY : internal.current = zY⁻¹ *ᵥ (terminal.voltage - γ • onesThree) := by
    have hVsub : terminal.voltage - γ • onesThree = zY *ᵥ internal.current := by
      rw [hV, add_sub_cancel_right, hZ]
    calc
      internal.current = (zY⁻¹ * zY) *ᵥ internal.current := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = zY⁻¹ *ᵥ (zY *ᵥ internal.current) := by rw [← Matrix.mulVec_mulVec]
      _ = zY⁻¹ *ᵥ (terminal.voltage - γ • onesThree) := by rw [← hVsub]
  have hIT : terminal.current = -(zY⁻¹ *ᵥ (terminal.voltage - γ • onesThree)) := by
    rw [hI, hIY]
  refine ⟨hIT, ?_⟩
  rw [hcons, hIT]
  ext p
  simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg]

/-- Derivation of the $Y$-configured power source external model from its internal model and
conversion rule. -/
theorem yPowerSource_internal_to_external (σY : Fin 3 → ℂ) (γ : ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsPowerSourceInternal σY internal) (hconv : YConversionHolds γ internal terminal) :
    YPowerSourceExternal σY γ terminal := by
  rcases hint with ⟨hsig, hs⟩
  rcases hconv with ⟨hV, hI, hsT⟩
  have hVI : terminal.voltage - γ • onesThree = internal.voltage :=
    (eq_sub_of_add_eq hV.symm).symm
  have hIY : internal.current = -terminal.current :=
    (neg_eq_iff_eq_neg.mpr hI).symm
  refine ⟨?_, ?_⟩
  · ext p
    have hpow := congr_fun (hsig.symm.trans hs) p
    have hVp := congr_fun hVI p
    have hIp := congr_fun hI p
    simp only [Pi.mul_apply, Pi.star_apply, Pi.neg_apply] at hIp ⊢
    simp only [threePhasePower_apply] at hpow
    rw [hVp, hIp, star_neg, neg_mul, mul_comm, ← hpow]
  · rw [hsT, hsig, hIY]
    ext p
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_neg,
      mul_neg]
    ring

/-- Voltage-form external relation of a $Y$-configured impedance:
when `IsUnit z^Y`, `YImpedanceExternal z^Y⁻¹ γ terminal` gives `V = -z^Y I + γ • 1`. -/
theorem yImpedanceExternal_voltage_eq {zY : Matrix (Fin 3) (Fin 3) ℂ} (hz : IsUnit zY) (γ : ℂ)
    {terminal : ThreePhaseTriple} (hext : YImpedanceExternal zY⁻¹ γ terminal) :
    terminal.voltage = -(zY *ᵥ terminal.current) + γ • onesThree := by
  have hdet : IsUnit zY.det := (Matrix.isUnit_iff_isUnit_det zY).mp hz
  have hVsub : terminal.voltage - γ • onesThree = -(zY *ᵥ terminal.current) := by
    calc
      terminal.voltage - γ • onesThree
        = (zY * zY⁻¹) *ᵥ (terminal.voltage - γ • onesThree) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      _ = zY *ᵥ (zY⁻¹ *ᵥ (terminal.voltage - γ • onesThree)) := by rw [← Matrix.mulVec_mulVec]
      _ = zY *ᵥ (-terminal.current) := by rw [hext.1, neg_neg]
      _ = -(zY *ᵥ terminal.current) := mulVec_neg _ _
  exact eq_add_of_sub_eq hVsub

/-- $\Delta$-configuration effective admittance matrix
$Y^\Delta := \Gamma^{\sf T} y^\Delta \Gamma$. -/
def deltaAdmittance (yD : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  gammaMatT * yD * gammaMat

theorem deltaAdmittance_def (yD : Matrix (Fin 3) (Fin 3) ℂ) :
    deltaAdmittance yD = gammaMatT * yD * gammaMat := rfl

/-- `deltaAdmittance yD *ᵥ onesThree = 0`. -/
@[simp, grind =]
theorem deltaAdmittance_mulVec_ones (yD : Matrix (Fin 3) (Fin 3) ℂ) :
    deltaAdmittance yD *ᵥ onesThree = 0 := by
  rw [deltaAdmittance_def, ← mulVec_mulVec, ← mulVec_mulVec, gammaMat_mulVec_ones, mulVec_zero,
    mulVec_zero]

/-- `onesThree ᵥ* deltaAdmittance yD = 0`. -/
@[simp, grind =]
theorem onesThree_vecMul_deltaAdmittance (yD : Matrix (Fin 3) (Fin 3) ℂ) :
    onesThree ᵥ* deltaAdmittance yD = 0 := by
  rw [deltaAdmittance_def, ← vecMul_vecMul, ← vecMul_vecMul, onesThree_vecMul_gammaMatT,
    zero_vecMul, zero_vecMul]

/-- If `yD` is symmetric, then `deltaAdmittance yD` is complex symmetric (`(Y^Δ)ᵀ = Y^Δ`). -/
theorem deltaAdmittance_isSymm {yD : Matrix (Fin 3) (Fin 3) ℂ} (hy : yD.IsSymm) :
    (deltaAdmittance yD).IsSymm := by
  rw [Matrix.IsSymm, deltaAdmittance_def, transpose_mul, transpose_mul, gammaMatT_def,
    transpose_transpose, hy.eq, Matrix.mul_assoc]

/-- Explicit Laplacian formula for `deltaAdmittance (diagonal ![yab, ybc, yca])` when the
internal admittance matrix `y^Δ` is diagonal. -/
theorem deltaAdmittance_diag (yab ybc yca : ℂ) :
    deltaAdmittance (Matrix.diagonal ![yab, ybc, yca]) =
      Matrix.of
        ![![yca + yab, -yab, -yca], ![-yab, yab + ybc, -ybc], ![-yca, -ybc, ybc + yca]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deltaAdmittance_def, gammaMat_def, gammaMatT_eq, Matrix.mul_apply,
      Fin.sum_univ_three, vecMul_eq_sum]
  ring

/-- External model of a $\Delta$-configured ideal voltage source `(E^Δ, γ)`. -/
def DeltaVoltageSourceExternal (ED : Fin 3 → ℂ) (γ : ℂ) (terminal : ThreePhaseTriple) : Prop :=
  onesThree ⬝ᵥ ED = 0 ∧
    terminal.voltage = gammaPinv *ᵥ ED + γ • onesThree ∧
    onesThree ⬝ᵥ terminal.current = 0 ∧
    terminal.power = threePhasePower (gammaPinv *ᵥ ED) terminal.current + γ • star terminal.current

/-- External model of a $\Delta$-configured ideal current source `J^Δ`. -/
def DeltaCurrentSourceExternal (JD : Fin 3 → ℂ) (terminal : ThreePhaseTriple) : Prop :=
  terminal.current = -(gammaMatT *ᵥ JD) ∧
    terminal.power = -Matrix.diag (Matrix.vecMulVec terminal.voltage (star JD) * gammaMat)

/-- External model of a $\Delta$-configured ideal power source `σ^Δ`. -/
def DeltaPowerSourceExternal (σD : Fin 3 → ℂ) (internal terminal : ThreePhaseTriple) : Prop :=
  σD = threePhasePower (gammaMat *ᵥ terminal.voltage) internal.current

/-- External model of a $\Delta$-configured impedance with admittance `y^Δ := (z^Δ)⁻¹`. -/
def DeltaImpedanceExternal (yD : Matrix (Fin 3) (Fin 3) ℂ) (terminal : ThreePhaseTriple) : Prop :=
  terminal.current = -(deltaAdmittance yD *ᵥ terminal.voltage) ∧
    onesThree ⬝ᵥ terminal.current = 0 ∧
    terminal.power = -Matrix.diag
      (Matrix.vecMulVec terminal.voltage (star terminal.voltage) * (deltaAdmittance yD)ᴴ)

/-- Derivation of the $\Delta$-configured voltage source external model from its internal model
and conversion rule. -/
theorem deltaVoltageSource_internal_to_external (ED : Fin 3 → ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsVoltageSourceInternal ED internal) (hconv : DeltaConversionHolds internal terminal) :
    DeltaVoltageSourceExternal ED ((1 / 3 : ℂ) * (onesThree ⬝ᵥ terminal.voltage)) terminal := by
  have hkcl := (delta_kvl_kcl hconv).2
  rcases hint with ⟨hE, _⟩
  rcases hconv with ⟨hV, _, _, hsT⟩
  have hGE : gammaMat *ᵥ terminal.voltage = ED := by rw [← hV, hE]
  have ⟨hED, ⟨γ', hsol⟩⟩ := (gammaMat_mulVec_eq_iff ED terminal.voltage).mp hGE
  have hγ : γ' = (1 / 3 : ℂ) * (onesThree ⬝ᵥ terminal.voltage) :=
    (zeroSeq_of_gammaMat_mulVec_eq hsol).symm
  have hVexpr : terminal.voltage =
      gammaPinv *ᵥ ED + ((1 / 3 : ℂ) * (onesThree ⬝ᵥ terminal.voltage)) • onesThree := by
    calc
      terminal.voltage = (1 / 3 : ℂ) • (gammaMatT *ᵥ ED) + γ' • onesThree := hsol
      _ = gammaPinv *ᵥ ED + ((1 / 3 : ℂ) * (onesThree ⬝ᵥ terminal.voltage)) • onesThree := by
          rw [hγ, gammaPinv_eq_third_mul_transpose, smul_mulVec]
  refine ⟨hED, hVexpr, hkcl, ?_⟩
  rw [hsT]
  nth_rw 1 [hVexpr]
  ext p
  simp only [threePhasePower_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesThree_apply,
    mul_one, add_mul, Pi.star_apply]

/-- Derivation of the $\Delta$-configured current source external model from its internal model
and conversion rule. -/
theorem deltaCurrentSource_internal_to_external (JD : Fin 3 → ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsCurrentSourceInternal JD internal) (hconv : DeltaConversionHolds internal terminal) :
    DeltaCurrentSourceExternal JD terminal := by
  rcases hint with ⟨hJ, _⟩
  rcases hconv with ⟨_, hI, _, hsT⟩
  have hIJ : terminal.current = -(gammaMatT *ᵥ JD) := by rwa [hJ] at hI
  refine ⟨hIJ, ?_⟩
  rw [hsT, hIJ]
  have hlin := threePhasePower_linear (1 : Matrix (Fin 3) (Fin 3) ℂ) gammaMatT terminal.voltage JD
  rw [Matrix.one_mulVec, Matrix.one_mul, conjTranspose_gammaMatT] at hlin
  ext p
  have hp := congr_fun hlin p
  simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg] at hp ⊢
  rw [hp]

/-- Derivation of the $\Delta$-configured impedance external model (`IsUnit z^Δ`, `y^Δ = (z^Δ)⁻¹`)
from its internal model and conversion rule. -/
theorem deltaImpedance_internal_to_external {zD : Matrix (Fin 3) (Fin 3) ℂ} (hz : IsUnit zD)
    {internal terminal : ThreePhaseTriple}
    (hint : IsImpedanceInternal zD internal) (hconv : DeltaConversionHolds internal terminal) :
    DeltaImpedanceExternal zD⁻¹ terminal := by
  rcases hint with ⟨hZ, _⟩
  have hkcl := (delta_kvl_kcl hconv).2
  rcases hconv with ⟨hV, hI, _, hsT⟩
  have hdet : IsUnit zD.det := (Matrix.isUnit_iff_isUnit_det zD).mp hz
  have hID : internal.current = zD⁻¹ *ᵥ (gammaMat *ᵥ terminal.voltage) := by
    calc
      internal.current = (zD⁻¹ * zD) *ᵥ internal.current := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = zD⁻¹ *ᵥ (zD *ᵥ internal.current) := by rw [← Matrix.mulVec_mulVec]
      _ = zD⁻¹ *ᵥ internal.voltage := by rw [← hZ]
      _ = zD⁻¹ *ᵥ (gammaMat *ᵥ terminal.voltage) := by rw [hV]
  have hIT : terminal.current = -(deltaAdmittance zD⁻¹ *ᵥ terminal.voltage) := by
    rw [hI, hID, mulVec_mulVec, mulVec_mulVec, deltaAdmittance_def, Matrix.mul_assoc]
  refine ⟨hIT, hkcl, ?_⟩
  rw [hsT, hIT]
  have hlin := threePhasePower_linear (1 : Matrix (Fin 3) (Fin 3) ℂ) (deltaAdmittance zD⁻¹)
    terminal.voltage terminal.voltage
  rw [Matrix.one_mulVec, Matrix.one_mul] at hlin
  ext p
  have hp := congr_fun hlin p
  simp only [threePhasePower_apply, Pi.neg_apply, star_neg, mul_neg] at hp ⊢
  rw [hp]

/-- Derivation of the $\Delta$-configured power source external model from its internal model and
conversion rule. -/
theorem deltaPowerSource_internal_to_external (σD : Fin 3 → ℂ)
    {internal terminal : ThreePhaseTriple}
    (hint : IsPowerSourceInternal σD internal) (hconv : DeltaConversionHolds internal terminal) :
    DeltaPowerSourceExternal σD internal terminal := by
  rcases hint with ⟨hsig, hs⟩
  rcases hconv with ⟨hV, _, _, _⟩
  rw [DeltaPowerSourceExternal, ← hsig, hs, hV]

/-- $\Delta$–$Y$ transformation for a voltage source: a $\Delta$-configured ideal voltage
source `(E^Δ, γ)` has the exact $Y$ equivalent `E^Y := (1/3) • Γᵀ E^Δ` and `V^n := γ`. -/
theorem deltaVoltageSource_yEquivalent {ED : Fin 3 → ℂ} {γ : ℂ} {terminal : ThreePhaseTriple}
    (hD : DeltaVoltageSourceExternal ED γ terminal) :
    let EY : Fin 3 → ℂ := (1 / 3 : ℂ) • (gammaMatT *ᵥ ED)
    YVoltageSourceExternal EY γ terminal := by
  intro EY
  rcases hD with ⟨_, hV, _, hs⟩
  have hEY : EY = gammaPinv *ᵥ ED := by
    rw [gammaPinv_eq_third_mul_transpose, smul_mulVec]
  exact ⟨by rwa [← hEY] at hV, by rwa [← hEY] at hs⟩

/-- Balanced $\Delta$–$Y$ voltage source transformation: if `E^Δ = λ • α₊`, then
`Γ^\dag E^Δ = (1 - α²) / 3 • E^Δ = (√3 * exp (i π / 6))⁻¹ • E^Δ`. -/
theorem deltaVoltageSource_yEquivalent_balanced (lam : ℂ) :
    gammaPinv *ᵥ (lam • alphaPos) =
      ((Real.sqrt 3 : ℂ) * Complex.exp ((Real.pi / 6 : ℝ) * Complex.I))⁻¹ • (lam • alphaPos) := by
  rw [gammaPinv_eq_third_mul_transpose, smul_mulVec, mulVec_smul, gammaMatT_mulVec_alphaPos,
    ← third_one_sub_alpha_sq_eq_inv_sqrt_three_mul_exp, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- $\Delta$–$Y$ transformation for a current source: a $\Delta$-configured ideal current source
`J^Δ` has the exact $Y$ equivalent `J^Y := Γᵀ J^Δ` (giving `I = -J^Y = -Γᵀ J^Δ`). -/
theorem deltaCurrentSource_yEquivalent {JD : Fin 3 → ℂ} {terminal : ThreePhaseTriple}
    (hD : DeltaCurrentSourceExternal JD terminal) :
    let JY : Fin 3 → ℂ := gammaMatT *ᵥ JD
    YCurrentSourceExternal JY terminal := by
  intro JY
  rcases hD with ⟨hI, hs⟩
  refine ⟨hI, ?_⟩
  rw [hs]
  have hlin := threePhasePower_linear (1 : Matrix (Fin 3) (Fin 3) ℂ) gammaMatT terminal.voltage JD
  rw [Matrix.one_mulVec, Matrix.one_mul, conjTranspose_gammaMatT] at hlin
  rw [← hlin]

/-- Balanced $\Delta$–$Y$ current source transformation: if `J^Δ = μ • α₊`, then
`Γᵀ J^Δ = (1 - α²) • J^Δ = (√3 * exp (-i π / 6)) • J^Δ`. -/
theorem deltaCurrentSource_yEquivalent_balanced (mu : ℂ) :
    gammaMatT *ᵥ (mu • alphaPos) =
      ((Real.sqrt 3 : ℂ) * Complex.exp (-(Real.pi / 6 : ℝ) * Complex.I)) • (mu • alphaPos) := by
  rw [mulVec_smul, gammaMatT_mulVec_alphaPos_polar, smul_comm]

/-- Counterexample showing that taking `J^Y = -Γᵀ J^Δ` (with a minus sign) fails to give the
$Y$ equivalent of a $\Delta$-configured current source `J^Δ`: for the balanced current source
`J^Δ = α₊` with `V = α₊` and `I = -Γᵀ J^Δ`, `DeltaCurrentSourceExternal J^Δ terminal` holds while
`YCurrentSourceExternal (-(Γᵀ *ᵥ J^Δ)) terminal` fails. -/
theorem deltaCurrentSource_yEquivalent_sign_counterexample :
    let JD : Fin 3 → ℂ := alphaPos
    let terminal : ThreePhaseTriple :=
      ⟨alphaPos, -(gammaMatT *ᵥ JD),
        -Matrix.diag (Matrix.vecMulVec alphaPos (star JD) * gammaMat)⟩
    DeltaCurrentSourceExternal JD terminal ∧
      YCurrentSourceExternal (gammaMatT *ᵥ JD) terminal ∧
      ¬YCurrentSourceExternal (-(gammaMatT *ᵥ JD)) terminal := by
  intro JD terminal
  have hD : DeltaCurrentSourceExternal JD terminal := ⟨rfl, rfl⟩
  refine ⟨hD, deltaCurrentSource_yEquivalent hD, ?_⟩
  intro hBad
  have hcur : -(gammaMatT *ᵥ alphaPos) = -(-(gammaMatT *ᵥ alphaPos)) := hBad.1
  rw [neg_neg] at hcur
  have h0 : (-(gammaMatT *ᵥ alphaPos)) 0 = (gammaMatT *ᵥ alphaPos) 0 := congr_fun hcur 0
  rw [gammaMatT_mulVec_alphaPos, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, alphaPos_zero,
    mul_one] at h0
  have hzero : (2 : ℂ) * (1 - alpha ^ 2) = 0 := by linear_combination -h0
  have h1a : 1 - alpha ^ 2 = 0 := by linear_combination (1 / 2 : ℂ) * hzero
  exact one_sub_alpha_sq_ne_zero h1a

/-! ### 4. Three-phase lines and network model (`subsec:3pLine`, `subsec:NetworkModel`) -/

/-- Oriented three-phase line parameters `(y^s_{jk}, y^m_{jk}, y^m_{kj})` between two buses. -/
@[ext]
structure ThreePhaseLine where
  /-- Series admittance matrix `y^s_{jk} ∈ ℂ^{3 × 3}`. -/
  series : Matrix (Fin 3) (Fin 3) ℂ
  /-- Sending-end shunt admittance matrix `y^m_{jk} ∈ ℂ^{3 × 3}`. -/
  shuntFst : Matrix (Fin 3) (Fin 3) ℂ
  /-- Receiving-end shunt admittance matrix `y^m_{kj} ∈ ℂ^{3 × 3}`. -/
  shuntSnd : Matrix (Fin 3) (Fin 3) ℂ

/-- A three-phase power network on a bus index type `N` with undirected adjacency
`graph : SimpleGraph N` and $3 \times 3$ line parameter assignment on ordered pairs `(j, k)`. -/
@[ext]
structure ThreePhaseNetwork (N : Type*) where
  /-- Underlying undirected network graph of buses and lines. -/
  graph : SimpleGraph N
  /-- Series admittance matrix `y^s_{jk} ∈ ℂ^{3 × 3}` on line `(j, k)`. -/
  seriesAdm : N → N → Matrix (Fin 3) (Fin 3) ℂ
  /-- Sending-end shunt admittance matrix `y^m_{jk} ∈ ℂ^{3 × 3}` on line `(j, k)`. -/
  shuntAdm : N → N → Matrix (Fin 3) (Fin 3) ℂ
  /-- Symmetry of series admittance along an undirected line: `y^s_{jk} = y^s_{kj}`. -/
  seriesAdm_symm : ∀ j k, graph.Adj j k → seriesAdm j k = seriesAdm k j

/-- Sending-end current on line `(j, k)`: `I_{jk} = y^s_{jk} (V_j - V_k) + y^m_{jk} V_j`. -/
def lineSendingCurrent (ys ym : Matrix (Fin 3) (Fin 3) ℂ) (Vj Vk : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ys *ᵥ (Vj - Vk) + ym *ᵥ Vj

@[simp, grind =]
theorem lineSendingCurrent_apply (ys ym : Matrix (Fin 3) (Fin 3) ℂ) (Vj Vk : Fin 3 → ℂ) :
    lineSendingCurrent ys ym Vj Vk = ys *ᵥ (Vj - Vk) + ym *ᵥ Vj := rfl

/-- Sending-end power matrix `S_{jk} := V_j I_{jk}^{\sf H}`. -/
def lineSendingPowerMatrix (ys ym : Matrix (Fin 3) (Fin 3) ℂ) (Vj Vk : Fin 3 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.vecMulVec Vj (star (lineSendingCurrent ys ym Vj Vk))

@[simp, grind =]
theorem lineSendingPowerMatrix_apply (ys ym : Matrix (Fin 3) (Fin 3) ℂ) (Vj Vk : Fin 3 → ℂ)
    (p q : Fin 3) :
    lineSendingPowerMatrix ys ym Vj Vk p q = Vj p * star (lineSendingCurrent ys ym Vj Vk q) := rfl

/-- Sending-end three-phase line power vector `diag (S_{jk})`. -/
def lineSendingPower (ys ym : Matrix (Fin 3) (Fin 3) ℂ) (Vj Vk : Fin 3 → ℂ) : Fin 3 → ℂ :=
  Matrix.diag (lineSendingPowerMatrix ys ym Vj Vk)

@[simp, grind =]
theorem lineSendingPower_apply (ys ym : Matrix (Fin 3) (Fin 3) ℂ) (Vj Vk : Fin 3 → ℂ)
    (p : Fin 3) :
    lineSendingPower ys ym Vj Vk p = Vj p * star (lineSendingCurrent ys ym Vj Vk p) := rfl

theorem lineSendingPower_eq_threePhasePower (ys ym : Matrix (Fin 3) (Fin 3) ℂ)
    (Vj Vk : Fin 3 → ℂ) :
    lineSendingPower ys ym Vj Vk = threePhasePower Vj (lineSendingCurrent ys ym Vj Vk) := rfl

/-- Extract the oriented `ThreePhaseLine` from `net` between buses `j` and `k`. -/
def ThreePhaseNetwork.line {N : Type*} (net : ThreePhaseNetwork N) (j k : N) : ThreePhaseLine :=
  ⟨net.seriesAdm j k, net.shuntAdm j k, net.shuntAdm k j⟩

/-- Sending-end current `I_{jk}` on a `ThreePhaseLine`. -/
def ThreePhaseLine.sendingCurrentFst (line : ThreePhaseLine) (Vj Vk : Fin 3 → ℂ) : Fin 3 → ℂ :=
  lineSendingCurrent line.series line.shuntFst Vj Vk

/-- Receiving-end (reverse sending-end) current `I_{kj}` on a `ThreePhaseLine`. -/
def ThreePhaseLine.sendingCurrentSnd (line : ThreePhaseLine) (Vj Vk : Fin 3 → ℂ) : Fin 3 → ℂ :=
  lineSendingCurrent line.series line.shuntSnd Vk Vj

/-- Sending-end three-phase power `diag (S_{jk})` on a `ThreePhaseLine`. -/
def ThreePhaseLine.sendingPowerFst (line : ThreePhaseLine) (Vj Vk : Fin 3 → ℂ) : Fin 3 → ℂ :=
  lineSendingPower line.series line.shuntFst Vj Vk

/-- Reverse sending-end three-phase power `diag (S_{kj})` on a `ThreePhaseLine`. -/
def ThreePhaseLine.sendingPowerSnd (line : ThreePhaseLine) (Vj Vk : Fin 3 → ℂ) : Fin 3 → ℂ :=
  lineSendingPower line.series line.shuntSnd Vk Vj

/-- Definitional formula for `(net.line j k).sendingCurrentFst Vj Vk`. -/
@[simp, grind =]
theorem ThreePhaseNetwork.line_sendingCurrentFst {N : Type*} (net : ThreePhaseNetwork N)
    (j k : N) (Vj Vk : Fin 3 → ℂ) :
    (net.line j k).sendingCurrentFst Vj Vk =
      lineSendingCurrent (net.seriesAdm j k) (net.shuntAdm j k) Vj Vk := rfl

/-- Reverse sending-end current `(net.line j k).sendingCurrentSnd Vj Vk` equals `I_{kj}` along
edge `(k, j)`. -/
theorem ThreePhaseNetwork.line_sendingCurrentSnd {N : Type*} (net : ThreePhaseNetwork N)
    (j k : N) (Vj Vk : Fin 3 → ℂ) (hadj : net.graph.Adj j k) :
    (net.line j k).sendingCurrentSnd Vj Vk =
      lineSendingCurrent (net.seriesAdm k j) (net.shuntAdm k j) Vk Vj := by
  simp only [ThreePhaseLine.sendingCurrentSnd, ThreePhaseNetwork.line,
    net.seriesAdm_symm j k hadj]

/-- Definitional formula for `(net.line j k).sendingPowerFst Vj Vk`. -/
theorem ThreePhaseNetwork.line_sendingPowerFst {N : Type*} (net : ThreePhaseNetwork N)
    (j k : N) (Vj Vk : Fin 3 → ℂ) :
    (net.line j k).sendingPowerFst Vj Vk =
      lineSendingPower (net.seriesAdm j k) (net.shuntAdm j k) Vj Vk := rfl

/-- Reverse sending-end power `(net.line j k).sendingPowerSnd Vj Vk` equals `diag (S_{kj})`
along edge `(k, j)`. -/
theorem ThreePhaseNetwork.line_sendingPowerSnd {N : Type*} (net : ThreePhaseNetwork N)
    (j k : N) (Vj Vk : Fin 3 → ℂ) (hadj : net.graph.Adj j k) :
    (net.line j k).sendingPowerSnd Vj Vk =
      lineSendingPower (net.seriesAdm k j) (net.shuntAdm k j) Vk Vj := by
  simp only [ThreePhaseLine.sendingPowerSnd, ThreePhaseNetwork.line,
    net.seriesAdm_symm j k hadj]

/-- Nodal $3 \times 3$ block admittance matrix $Y$:
diagonal blocks `Y_{jj} = ∑_{l ∼ j} (y^s_{jl} + y^m_{jl})`,
off-diagonal adjacent blocks `Y_{jk} = -y^s_{jk}` (`j ∼ k`), and `0` otherwise. -/
def admittanceBlock {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj] (j k : N) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  if j = k then
    ∑ l : N, if net.graph.Adj j l then net.seriesAdm j l + net.shuntAdm j l else 0
  else if net.graph.Adj j k then
    -net.seriesAdm j k
  else 0

theorem admittanceBlock_def {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj] (j k : N) :
    admittanceBlock net j k =
      if j = k then
        ∑ l : N, if net.graph.Adj j l then net.seriesAdm j l + net.shuntAdm j l else 0
      else if net.graph.Adj j k then
        -net.seriesAdm j k
      else 0 := rfl

/-- Full $3|N| \times 3|N|$ three-phase nodal admittance matrix
`Y : Matrix (N × Fin 3) (N × Fin 3) ℂ`. -/
def admittanceMatrix {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj] :
    Matrix (N × Fin 3) (N × Fin 3) ℂ :=
  Matrix.of fun jp kq ↦ admittanceBlock net jp.1 kq.1 jp.2 kq.2

theorem admittanceMatrix_apply {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj] (j k : N) (p q : Fin 3) :
    admittanceMatrix net (j, p) (k, q) = admittanceBlock net j k p q := rfl

/-- Nodal current injection `I_j = ∑_{k ∼ j} I_{jk}` equals the block row
`((Y *ᵥ V) (j, ·))` of `admittanceMatrix net *ᵥ V`. -/
theorem nodalCurrent_eq_admittanceMatrix_mulVec {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj]
    (V : N × Fin 3 → ℂ) (j : N) :
    (fun p : Fin 3 ↦ (admittanceMatrix net *ᵥ V) (j, p)) =
      ∑ k : N, if net.graph.Adj j k then
        lineSendingCurrent (net.seriesAdm j k) (net.shuntAdm j k)
          (fun p ↦ V (j, p)) (fun p ↦ V (k, p))
      else 0 := by
  classical
  ext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, admittanceMatrix_apply,
    admittanceBlock, Finset.sum_apply, lineSendingCurrent_apply]
  have hsum :
      ∑ k : N, ∑ q : Fin 3,
        (if j = k then
          ∑ l : N, if net.graph.Adj j l then net.seriesAdm j l + net.shuntAdm j l else 0
        else if net.graph.Adj j k then -net.seriesAdm j k else 0) p q * V (k, q) =
      (∑ q : Fin 3,
        (∑ l : N, if net.graph.Adj j l then net.seriesAdm j l + net.shuntAdm j l else 0) p q *
          V (j, q)) +
      ∑ k ∈ Finset.univ.erase j,
        if net.graph.Adj j k then ∑ q : Fin 3, (-net.seriesAdm j k) p q * V (k, q) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp only [↓reduceIte]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp only [ite_eq_right hjk]
      split_ifs <;> simp
  rw [hsum]
  have hdiag :
      ∑ q : Fin 3,
        (∑ l : N, if net.graph.Adj j l then net.seriesAdm j l + net.shuntAdm j l else 0) p q *
          V (j, q) =
      ∑ k : N, if net.graph.Adj j k then
        ((net.seriesAdm j k + net.shuntAdm j k) *ᵥ (fun q ↦ V (j, q))) p
      else 0 := by
    simp only [Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hadj
    · simp only [Matrix.add_apply, mulVec, dotProduct]
    · simp
  have hoff :
      ∑ k ∈ Finset.univ.erase j,
        (if net.graph.Adj j k then ∑ q : Fin 3, (-net.seriesAdm j k) p q * V (k, q) else 0) =
      ∑ k : N, if net.graph.Adj j k then -(net.seriesAdm j k *ᵥ (fun q ↦ V (k, q))) p else 0 := by
    have hirr : ¬net.graph.Adj j j := net.graph.loopless.irrefl j
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
    simp only [hirr, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [mulVec, dotProduct]
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hadj
  · simp only [Pi.add_apply, mulVec_sub, add_mulVec, Pi.sub_apply]
    ring
  · simp

/-- Nodal power balance equation `s_j = ∑_{k ∼ j} diag(S_{jk})` when `I = Y V`
(`subsec:NetworkModel`). -/
theorem nodalPower_eq_sum_lineSendingPower {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj]
    (V : N × Fin 3 → ℂ) (j : N) :
    threePhasePower (fun p ↦ V (j, p)) (fun p ↦ (admittanceMatrix net *ᵥ V) (j, p)) =
      ∑ k : N, if net.graph.Adj j k then
        lineSendingPower (net.seriesAdm j k) (net.shuntAdm j k)
          (fun p ↦ V (j, p)) (fun p ↦ V (k, p))
      else 0 := by
  rw [nodalCurrent_eq_admittanceMatrix_mulVec]
  ext p
  simp only [threePhasePower_apply, lineSendingPower_eq_threePhasePower, Finset.sum_apply,
    star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [threePhasePower_apply]

/-- Symmetry criterion for `admittanceMatrix net` (`Yᵀ = Y`): when every line has symmetric series
and shunt admittance matrices, `admittanceMatrix net` is complex symmetric. -/
theorem admittanceMatrix_isSymm {N : Type*} [Fintype N] [DecidableEq N]
    (net : ThreePhaseNetwork N) [DecidableRel net.graph.Adj]
    (hs : ∀ j k, net.graph.Adj j k → (net.seriesAdm j k).IsSymm)
    (hm : ∀ j k, net.graph.Adj j k → (net.shuntAdm j k).IsSymm) :
    (admittanceMatrix net).IsSymm := by
  ext ⟨j, p⟩ ⟨k, q⟩
  simp only [transpose_apply, admittanceMatrix_apply, admittanceBlock]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hadj
    · have hs1 := (hs j l hadj).apply q p
      have hm1 := (hm j l hadj).apply q p
      simp only [Matrix.add_apply]
      rw [hs1, hm1]
    · rfl
  · have hkj : k ≠ j := Ne.symm hjk
    rw [ite_eq_right hjk, ite_eq_right hkj]
    have hadj_iff : net.graph.Adj j k ↔ net.graph.Adj k j := net.graph.adj_comm j k
    by_cases hadj : net.graph.Adj j k
    · have hadj' : net.graph.Adj k j := hadj_iff.mp hadj
      rw [ite_eq_left hadj, ite_eq_left hadj']
      simp only [Matrix.neg_apply]
      have hsymm := net.seriesAdm_symm j k hadj
      have hmat := (hs j k hadj).apply q p
      rw [← hsymm]
      exact congrArg Neg.neg hmat.symm
    · have hadj' : ¬net.graph.Adj k j := fun h ↦ hadj (hadj_iff.mpr h)
      rw [ite_eq_right hadj, ite_eq_right hadj']
      simp only [Matrix.zero_apply]

end Papers.arxiv_2207_12519
