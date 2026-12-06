module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shin Nishio, Nicolò Lo Piparo, Michael
   Hanks, William John Munro, Kae Nemoto, "Resource Reduction in Multiplexed High-Dimensional
   Quantum Reed-Solomon Codes", arXiv:2206.03712 (v1), https://arxiv.org/abs/2206.03712, DOI:
   https://doi.org/10.1103/PhysRevA.107.032620. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates

/-!
# Quantum Multiplexing Decomposition of Multi-Controlled Gates

Formalization of the quantum multiplexing decomposition of multi-controlled-$X$ gates from
Nishio, Lo Piparo, Hanks, Munro, and Nemoto (*Resource Reduction in Multiplexed High-Dimensional
Quantum Reed-Solomon Codes*, `arXiv:2206.03712v1`, Section 3, Figure 4, Appendix A, and
Appendix C):

1. **Optical Switch ($\mathrm{OS}$) and Multiplexed Architecture**: register indices `tbIdx`,
   `railIdx`, `tgtIdx`, `carryAuxIdx`; optical switch unitaries `opticalSwitchOp` and
   `posOpticalSwitchOp`; `MuxGate extra k` (`MultiplexedGate k`, `MuxCarryGate k`),
   `multiplexedGateUnitary`, `multiplexedCircuitUnitary`, and gate counters `muxCountOS`,
   `muxCountCX`, `muxCountToffoli`, and `muxTotalDecomposedCX`.
2. **Inductive Multiplexed $\mathrm{C}_k X$ and Pattern-Matched $\mathrm{C}_k X$**:
   `multiplexedCkXCircuit` and `multiplexedPatternCkXCircuit` decompose any $k$-controlled $X$
   gate into `2 * (k - 1)` optical switches and `1` active-rail $\mathrm{CX}$ gate for $k \ge 1$
   (`multiplexedCkXCircuit_counts`, `multiplexedPatternCkXCircuit_counts`), with full unitary
   correctness (`multiplexedCkXCircuit_ket`, `multiplexedPatternCkXCircuit_ket`), bypass-rail
   identity invariance (`muxBypassInvariant`), and operator-level intertwining with
   `QuantumInformation.ckxOp k` via `muxEmbed k` (`multiplexedCkXCircuit_eq_ckxOp`).
3. **Two-Photon Toffoli and Multiplexed $\mathrm{C}_{k+1} X$ Across Data and Carry**:
   `multiplexedTwoPhotonToffoli` on `QubitSpace 4` (`2` optical switches, `1` $\mathrm{CX}$ gate;
   `multiplexedTwoPhotonToffoli_counts`, `multiplexedTwoPhotonToffoli_ket`,
   `multiplexedTwoPhotonToffoli_eq_toffoliOp`), `multiplexedCk1XCircuit` on
   `QubitSpace (2 * k + 2)` (`2 * (k - 1)` optical switches, `1` Toffoli = `6` decomposed
   $\mathrm{CX}$ gates; `multiplexedCk1X_counts`, `multiplexedCk1X_ket`,
   `muxCarryBypassInvariant`), and $d = 5, 7$ modulo-adder Check-If witnesses.

## Source correspondence

- `main.tex`: Section 3, Figure 4, Appendix C (Figure 11), and Appendix A (Figures 7–8).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03712

open scoped BigOperators

section OpticalSwitchArchitecture

/-- Time-bin qubit index `j < k` in the `(2 * k + 1 + extra)`-qubit multiplexed register. -/
def tbIdxAt (extra k : ℕ) (j : Fin k) : Fin (2 * k + 1 + extra) := ⟨j.val, by omega⟩

/-- Spatial propagation-rail qubit index `r < k` (`0` = external entry rail, `r ≥ 1` = internal
switch bypass rails) in the `(2 * k + 1 + extra)`-qubit multiplexed register. -/
def railIdxAt (extra k : ℕ) (r : Fin k) : Fin (2 * k + 1 + extra) := ⟨k + r.val, by omega⟩

/-- Auxiliary photon qubit index `i < extra` in the `(2 * k + 1 + extra)`-qubit register. -/
def auxIdxAt (extra k : ℕ) (i : Fin extra) : Fin (2 * k + 1 + extra) :=
  ⟨2 * k + i.val, by omega⟩

/-- Target qubit index in the `(2 * k + 1 + extra)`-qubit multiplexed register. -/
def tgtIdxAt (extra k : ℕ) : Fin (2 * k + 1 + extra) := ⟨2 * k + extra, by omega⟩

/-- Time-bin qubit index `j < k` of Photon 1 in `QubitSpace (2 * k + 1)`. -/
abbrev tbIdx (k : ℕ) : Fin k → Fin (2 * k + 1) := tbIdxAt 0 k

/-- Spatial propagation-rail qubit index `r < k` of Photon 1 in `QubitSpace (2 * k + 1)`. -/
abbrev railIdx (k : ℕ) : Fin k → Fin (2 * k + 1) := railIdxAt 0 k

/-- Target qubit index on Photon 2 in `QubitSpace (2 * k + 1)`. -/
abbrev tgtIdx (k : ℕ) : Fin (2 * k + 1) := tgtIdxAt 0 k

/-- Auxiliary carry qubit index in `QubitSpace (2 * k + 2)`. -/
abbrev carryAuxIdx (k : ℕ) : Fin (2 * k + 2) := auxIdxAt 1 k 0

lemma railIdxAt_inj (extra k : ℕ) : Function.Injective (railIdxAt extra k) := fun r s hrs ↦
  Fin.ext (by have h := congrArg Fin.val hrs; simp [railIdxAt] at h; omega)

lemma tbIdxAt_ne_railIdxAt (extra k : ℕ) (j r : Fin k) :
    tbIdxAt extra k j ≠ railIdxAt extra k r := fun h ↦ by
  have hv := congrArg Fin.val h; simp [tbIdxAt, railIdxAt] at hv; omega

lemma tbIdxAt_ne_tgtIdxAt (extra k : ℕ) (j : Fin k) : tbIdxAt extra k j ≠ tgtIdxAt extra k :=
  fun h ↦ by have hv := congrArg Fin.val h; simp [tbIdxAt, tgtIdxAt] at hv; omega

lemma railIdxAt_ne_tgtIdxAt (extra k : ℕ) (r : Fin k) : railIdxAt extra k r ≠ tgtIdxAt extra k :=
  fun h ↦ by have hv := congrArg Fin.val h; simp [railIdxAt, tgtIdxAt] at hv; omega

lemma auxIdxAt_ne_tgtIdxAt (extra k : ℕ) (i : Fin extra) :
    auxIdxAt extra k i ≠ tgtIdxAt extra k := fun h ↦ by
  have hv := congrArg Fin.val h; simp [auxIdxAt, tgtIdxAt] at hv; omega

lemma tgtIdxAt_notMem_railIdxAt (extra k : ℕ) :
    tgtIdxAt extra k ∉ (Finset.univ.image (railIdxAt extra k) :
      Finset (Fin (2 * k + 1 + extra))) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun r hr ↦ railIdxAt_ne_tgtIdxAt extra k r hr

lemma tgtIdxAt_notMem_insert_railIdxAt (extra k : ℕ) (c : Fin k) :
    tgtIdxAt extra k ∉ insert (tbIdxAt extra k c) (Finset.univ.image (railIdxAt extra k)) := by
  simp only [Finset.mem_insert, not_or]
  exact ⟨(tbIdxAt_ne_tgtIdxAt extra k c).symm, tgtIdxAt_notMem_railIdxAt extra k⟩

lemma tgtIdxAt_notMem_pair (extra k : ℕ) (c₁ c₂ : Fin k) :
    tgtIdxAt extra k ∉ ({tbIdxAt extra k c₁, tbIdxAt extra k c₂} :
      Finset (Fin (2 * k + 1 + extra))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨(tbIdxAt_ne_tgtIdxAt extra k c₁).symm, (tbIdxAt_ne_tgtIdxAt extra k c₂).symm⟩

lemma tgtIdxAt_notMem_carryPair (extra k : ℕ) (c : Fin k) (i : Fin extra) :
    tgtIdxAt extra k ∉ ({tbIdxAt extra k c, auxIdxAt extra k i} :
      Finset (Fin (2 * k + 1 + extra))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨(tbIdxAt_ne_tgtIdxAt extra k c).symm, (auxIdxAt_ne_tgtIdxAt extra k i).symm⟩

/-- Optical switch unitary operator on `QubitSpace (2 * k + 1)` routing spatial rail `railIdx k j`
between `false` (active rail) and `true` (bypass rail) when time-bin `tbIdx k j` is `false`. -/
noncomputable def opticalSwitchOp (k : ℕ) (j : Fin k) :
    QuantumInformation.QubitSpace (2 * k + 1) ≃ₗᵢ[ℂ]
      QuantumInformation.QubitSpace (2 * k + 1) :=
  QuantumInformation.zeroCnotOp (tbIdxAt_ne_railIdxAt 0 k j j)

lemma opticalSwitchOp_def (k : ℕ) (j : Fin k) :
    opticalSwitchOp k j = QuantumInformation.zeroCnotOp (tbIdxAt_ne_railIdxAt 0 k j j) := by rfl

@[simp, grind =] lemma opticalSwitchOp_ket (k : ℕ) (j : Fin k) (z : Fin (2 * k + 1) → Bool) :
    opticalSwitchOp k j (QuantumInformation.ket z) = QuantumInformation.ket
      (if !z (tbIdx k j) then Function.update z (railIdx k j) (!z (railIdx k j)) else z) := by
  rw [opticalSwitchOp_def, QuantumInformation.zeroCnotOp_ket, QuantumInformation.bitFlip_apply]

@[simp] lemma opticalSwitchOp_comp_self (k : ℕ) (j : Fin k) :
    (opticalSwitchOp k j).trans (opticalSwitchOp k j) =
      LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace (2 * k + 1)) := by
  rw [opticalSwitchOp_def, QuantumInformation.zeroCnotOp_comp_self]

/-- Complemented positive-control optical switch unitary operator on `QubitSpace (2 * k + 1)`
routing spatial rail `railIdx k j` when time-bin `tbIdx k j` is `true` (for $0$-controls). -/
noncomputable def posOpticalSwitchOp (k : ℕ) (j : Fin k) :
    QuantumInformation.QubitSpace (2 * k + 1) ≃ₗᵢ[ℂ]
      QuantumInformation.QubitSpace (2 * k + 1) :=
  QuantumInformation.cnotOp (tbIdxAt_ne_railIdxAt 0 k j j)

lemma posOpticalSwitchOp_def (k : ℕ) (j : Fin k) :
    posOpticalSwitchOp k j = QuantumInformation.cnotOp (tbIdxAt_ne_railIdxAt 0 k j j) := by rfl

@[simp, grind =] lemma posOpticalSwitchOp_ket (k : ℕ) (j : Fin k) (z : Fin (2 * k + 1) → Bool) :
    posOpticalSwitchOp k j (QuantumInformation.ket z) = QuantumInformation.ket
      (if z (tbIdx k j) then Function.update z (railIdx k j) (!z (railIdx k j)) else z) := by
  rw [posOpticalSwitchOp_def, QuantumInformation.cnotOp_ket, QuantumInformation.bitFlip_apply]

@[simp] lemma posOpticalSwitchOp_comp_self (k : ℕ) (j : Fin k) :
    (posOpticalSwitchOp k j).trans (posOpticalSwitchOp k j) =
      LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace (2 * k + 1)) := by
  rw [posOpticalSwitchOp_def, QuantumInformation.cnotOp_comp_self]

/-- Physical optical components in a multiplexed quantum circuit with $k$ time-bin modes on
Photon 1, `extra` auxiliary photon qubits, and $1$ target qubit. -/
inductive MuxGate (extra k : ℕ) : Type
  | os (j : Fin k) : MuxGate extra k
  | posOs (j : Fin k) : MuxGate extra k
  | activeRailCX (c : Fin k) : MuxGate extra k
  | activeRailZeroCX (c : Fin k) : MuxGate extra k
  | activeRailToffoli (c₁ c₂ : Fin k) : MuxGate extra k
  | activeRailCarryToffoli (c : Fin k) (i : Fin extra) : MuxGate extra k
  | activeRailCarryZeroToffoli (c : Fin k) (i : Fin extra) : MuxGate extra k

/-- Two-photon multiplexed gate set (`extra = 0`, `QubitSpace (2 * k + 1)`). -/
abbrev MultiplexedGate (k : ℕ) : Type := MuxGate 0 k

/-- Data-and-carry multiplexed gate set (`extra = 1`, `QubitSpace (2 * k + 2)`). -/
abbrev MuxCarryGate (k : ℕ) : Type := MuxGate 1 k

/-- Boolean predicate testing whether Photon 1 is on the active computation rail (`false`). -/
def activeRailCond {extra k : ℕ} (z : Fin (2 * k + 1 + extra) → Bool) : Bool :=
  decide (∀ r : Fin k, z (railIdxAt extra k r) = false)

@[simp, grind =] lemma activeRailCond_eq_true {extra k : ℕ}
    (z : Fin (2 * k + 1 + extra) → Bool) :
    activeRailCond z = true ↔ ∀ r : Fin k, z (railIdxAt extra k r) = false := by
  simp [activeRailCond]

/-- Hilbert-space unitary operator on `QubitSpace (2 * k + 1 + extra)` for `MuxGate extra k`. -/
noncomputable def multiplexedGateUnitary {extra k : ℕ} :
    MuxGate extra k →
      (QuantumInformation.QubitSpace (2 * k + 1 + extra) ≃ₗᵢ[ℂ]
        QuantumInformation.QubitSpace (2 * k + 1 + extra))
  | .os j => QuantumInformation.zeroCnotOp (tbIdxAt_ne_railIdxAt extra k j j)
  | .posOs j => QuantumInformation.cnotOp (tbIdxAt_ne_railIdxAt extra k j j)
  | .activeRailCX c =>
    QuantumInformation.multiControlledX (pos := {tbIdxAt extra k c})
      (neg := Finset.univ.image (railIdxAt extra k)) (target := tgtIdxAt extra k)
      (Finset.notMem_singleton.mpr (tbIdxAt_ne_tgtIdxAt extra k c).symm)
      (tgtIdxAt_notMem_railIdxAt extra k)
  | .activeRailZeroCX c =>
    QuantumInformation.multiControlledX (pos := ∅)
      (neg := insert (tbIdxAt extra k c) (Finset.univ.image (railIdxAt extra k)))
      (target := tgtIdxAt extra k)
      (Finset.notMem_empty (tgtIdxAt extra k)) (tgtIdxAt_notMem_insert_railIdxAt extra k c)
  | .activeRailToffoli c₁ c₂ =>
    QuantumInformation.multiControlledX (pos := {tbIdxAt extra k c₁, tbIdxAt extra k c₂})
      (neg := Finset.univ.image (railIdxAt extra k)) (target := tgtIdxAt extra k)
      (tgtIdxAt_notMem_pair extra k c₁ c₂) (tgtIdxAt_notMem_railIdxAt extra k)
  | .activeRailCarryToffoli c i =>
    QuantumInformation.multiControlledX (pos := {tbIdxAt extra k c, auxIdxAt extra k i})
      (neg := Finset.univ.image (railIdxAt extra k)) (target := tgtIdxAt extra k)
      (tgtIdxAt_notMem_carryPair extra k c i) (tgtIdxAt_notMem_railIdxAt extra k)
  | .activeRailCarryZeroToffoli c i =>
    QuantumInformation.multiControlledX (pos := {auxIdxAt extra k i})
      (neg := insert (tbIdxAt extra k c) (Finset.univ.image (railIdxAt extra k)))
      (target := tgtIdxAt extra k)
      (Finset.notMem_singleton.mpr (auxIdxAt_ne_tgtIdxAt extra k i).symm)
      (tgtIdxAt_notMem_insert_railIdxAt extra k c)

/-- Classical bitstring permutation on `Fin (2 * k + 1 + extra) → Bool` for `MuxGate extra k`. -/
def multiplexedGateEquiv {extra k : ℕ} :
    MuxGate extra k → Equiv.Perm (Fin (2 * k + 1 + extra) → Bool)
  | .os j => QuantumInformation.ctrlFlipEquiv (Finset.notMem_empty (railIdxAt extra k j))
      (Finset.notMem_singleton.mpr (tbIdxAt_ne_railIdxAt extra k j j).symm)
  | .posOs j => QuantumInformation.ctrlFlipEquiv
      (Finset.notMem_singleton.mpr (tbIdxAt_ne_railIdxAt extra k j j).symm)
      (Finset.notMem_empty (railIdxAt extra k j))
  | .activeRailCX c => QuantumInformation.ctrlFlipEquiv
      (Finset.notMem_singleton.mpr (tbIdxAt_ne_tgtIdxAt extra k c).symm)
      (tgtIdxAt_notMem_railIdxAt extra k)
  | .activeRailZeroCX c => QuantumInformation.ctrlFlipEquiv (Finset.notMem_empty (tgtIdxAt extra k))
      (tgtIdxAt_notMem_insert_railIdxAt extra k c)
  | .activeRailToffoli c₁ c₂ => QuantumInformation.ctrlFlipEquiv
      (tgtIdxAt_notMem_pair extra k c₁ c₂) (tgtIdxAt_notMem_railIdxAt extra k)
  | .activeRailCarryToffoli c i => QuantumInformation.ctrlFlipEquiv
      (tgtIdxAt_notMem_carryPair extra k c i) (tgtIdxAt_notMem_railIdxAt extra k)
  | .activeRailCarryZeroToffoli c i => QuantumInformation.ctrlFlipEquiv
      (Finset.notMem_singleton.mpr (auxIdxAt_ne_tgtIdxAt extra k i).symm)
      (tgtIdxAt_notMem_insert_railIdxAt extra k c)

@[simp, grind =] lemma multiplexedGateUnitary_ket {extra k : ℕ} (g : MuxGate extra k)
    (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateUnitary g (QuantumInformation.ket z) =
      QuantumInformation.ket (multiplexedGateEquiv g z) := by
  cases g
  · simp [multiplexedGateUnitary, multiplexedGateEquiv, QuantumInformation.zeroCnotOp_def]
  · simp [multiplexedGateUnitary, multiplexedGateEquiv, QuantumInformation.cnotOp_def]
  all_goals simp [multiplexedGateUnitary, multiplexedGateEquiv]

@[simp, grind =] lemma multiplexedGateEquiv_os {extra k : ℕ} (j : Fin k)
    (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateEquiv (.os j) z =
      if !z (tbIdxAt extra k j) then
        Function.update z (railIdxAt extra k j) (!z (railIdxAt extra k j)) else z := by
  rw [multiplexedGateEquiv, QuantumInformation.ctrlFlipEquiv_apply,
    QuantumInformation.bitFlip_apply]
  cases hz : z (tbIdxAt extra k j) <;> simp [QuantumInformation.ctrlCond_def, hz]

@[simp, grind =] lemma multiplexedGateEquiv_posOs {extra k : ℕ} (j : Fin k)
    (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateEquiv (.posOs j) z =
      if z (tbIdxAt extra k j) then
        Function.update z (railIdxAt extra k j) (!z (railIdxAt extra k j)) else z := by
  rw [multiplexedGateEquiv, QuantumInformation.ctrlFlipEquiv_apply,
    QuantumInformation.bitFlip_apply]
  cases hz : z (tbIdxAt extra k j) <;> simp [QuantumInformation.ctrlCond_def, hz]

@[simp, grind =] lemma multiplexedGateEquiv_activeRailCX {extra k : ℕ} (c : Fin k)
    (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateEquiv (.activeRailCX c) z =
      if activeRailCond z && z (tbIdxAt extra k c) then
        Function.update z (tgtIdxAt extra k) (!z (tgtIdxAt extra k)) else z := by
  rw [multiplexedGateEquiv, QuantumInformation.ctrlFlipEquiv_apply,
    QuantumInformation.bitFlip_apply, QuantumInformation.ctrlCond_def, activeRailCond]
  cases ha : decide (∀ r : Fin k, z (railIdxAt extra k r) = false) <;>
    cases hc : z (tbIdxAt extra k c) <;> simp_all

@[simp, grind =] lemma multiplexedGateEquiv_activeRailZeroCX {extra k : ℕ} (c : Fin k)
    (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateEquiv (.activeRailZeroCX c) z =
      if activeRailCond z && !z (tbIdxAt extra k c) then
        Function.update z (tgtIdxAt extra k) (!z (tgtIdxAt extra k)) else z := by
  rw [multiplexedGateEquiv, QuantumInformation.ctrlFlipEquiv_apply,
    QuantumInformation.bitFlip_apply, QuantumInformation.ctrlCond_def, activeRailCond]
  cases ha : decide (∀ r : Fin k, z (railIdxAt extra k r) = false) <;>
    cases hc : z (tbIdxAt extra k c) <;> simp_all

@[simp, grind =] lemma multiplexedGateEquiv_activeRailCarryToffoli {extra k : ℕ} (c : Fin k)
    (i : Fin extra) (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateEquiv (.activeRailCarryToffoli c i) z =
      if activeRailCond z && z (tbIdxAt extra k c) && z (auxIdxAt extra k i) then
        Function.update z (tgtIdxAt extra k) (!z (tgtIdxAt extra k)) else z := by
  rw [multiplexedGateEquiv, QuantumInformation.ctrlFlipEquiv_apply,
    QuantumInformation.bitFlip_apply, QuantumInformation.ctrlCond_def, activeRailCond]
  cases ha : decide (∀ r : Fin k, z (railIdxAt extra k r) = false) <;>
    cases hc : z (tbIdxAt extra k c) <;> cases hi : z (auxIdxAt extra k i) <;> simp_all

@[simp, grind =] lemma multiplexedGateEquiv_activeRailCarryZeroToffoli {extra k : ℕ} (c : Fin k)
    (i : Fin extra) (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateEquiv (.activeRailCarryZeroToffoli c i) z =
      if activeRailCond z && !z (tbIdxAt extra k c) && z (auxIdxAt extra k i) then
        Function.update z (tgtIdxAt extra k) (!z (tgtIdxAt extra k)) else z := by
  rw [multiplexedGateEquiv, QuantumInformation.ctrlFlipEquiv_apply,
    QuantumInformation.bitFlip_apply, QuantumInformation.ctrlCond_def, activeRailCond]
  cases ha : decide (∀ r : Fin k, z (railIdxAt extra k r) = false) <;>
    cases hc : z (tbIdxAt extra k c) <;> cases hi : z (auxIdxAt extra k i) <;> simp_all

/-- Left-to-right unitary composition of a multiplexed optical circuit `List (MuxGate extra k)`. -/
noncomputable def multiplexedCircuitUnitary {extra k : ℕ} :
    List (MuxGate extra k) →
      (QuantumInformation.QubitSpace (2 * k + 1 + extra) ≃ₗᵢ[ℂ]
        QuantumInformation.QubitSpace (2 * k + 1 + extra))
  | [] => LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace (2 * k + 1 + extra))
  | g :: gs => (multiplexedGateUnitary g).trans (multiplexedCircuitUnitary gs)

/-- Classical bitstring permutation induced by left-to-right execution of
`List (MuxGate extra k)`. -/
def multiplexedCircuitEquiv {extra k : ℕ} :
    List (MuxGate extra k) → Equiv.Perm (Fin (2 * k + 1 + extra) → Bool)
  | [] => Equiv.refl (Fin (2 * k + 1 + extra) → Bool)
  | g :: gs => (multiplexedGateEquiv g).trans (multiplexedCircuitEquiv gs)

@[simp] lemma multiplexedCircuitUnitary_nil (extra k : ℕ) :
    multiplexedCircuitUnitary ([] : List (MuxGate extra k)) =
      LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace (2 * k + 1 + extra)) := by rfl
@[simp] lemma multiplexedCircuitUnitary_cons {extra k : ℕ} (g : MuxGate extra k)
    (gs : List (MuxGate extra k)) : multiplexedCircuitUnitary (g :: gs) =
      (multiplexedGateUnitary g).trans (multiplexedCircuitUnitary gs) := by rfl
@[simp] lemma multiplexedCircuitUnitary_append {extra k : ℕ} (gs₁ gs₂ : List (MuxGate extra k)) :
    multiplexedCircuitUnitary (gs₁ ++ gs₂) =
      (multiplexedCircuitUnitary gs₁).trans (multiplexedCircuitUnitary gs₂) := by
  induction gs₁ with | nil => ext ψ; simp | cons g gs₁ ih => simp [ih]; rfl

@[simp] lemma multiplexedCircuitEquiv_nil (extra k : ℕ) :
    multiplexedCircuitEquiv ([] : List (MuxGate extra k)) =
      Equiv.refl (Fin (2 * k + 1 + extra) → Bool) := by rfl
@[simp] lemma multiplexedCircuitEquiv_cons {extra k : ℕ} (g : MuxGate extra k)
    (gs : List (MuxGate extra k)) : multiplexedCircuitEquiv (g :: gs) =
      (multiplexedGateEquiv g).trans (multiplexedCircuitEquiv gs) := by rfl
@[simp] lemma multiplexedCircuitEquiv_append {extra k : ℕ} (gs₁ gs₂ : List (MuxGate extra k)) :
    multiplexedCircuitEquiv (gs₁ ++ gs₂) =
      (multiplexedCircuitEquiv gs₁).trans (multiplexedCircuitEquiv gs₂) := by
  induction gs₁ with | nil => ext z; simp | cons g gs₁ ih => simp [ih]; rfl

@[simp, grind =] lemma multiplexedCircuitUnitary_ket {extra k : ℕ} (gs : List (MuxGate extra k))
    (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedCircuitUnitary gs (QuantumInformation.ket z) =
      QuantumInformation.ket (multiplexedCircuitEquiv gs z) := by
  induction gs generalizing z with | nil => simp | cons g gs ih => simp [ih]

/-- Optical-switch cost of a single `MuxGate extra k`. -/
def muxGateOSCost {extra k : ℕ} : MuxGate extra k → ℕ | .os _ => 1 | .posOs _ => 1 | _ => 0

/-- Active-rail $\mathrm{CX}$ cost of a single `MuxGate extra k`. -/
def muxGateCXCost {extra k : ℕ} : MuxGate extra k → ℕ
  | .activeRailCX _ => 1 | .activeRailZeroCX _ => 1 | _ => 0

/-- Active-rail Toffoli cost of a single `MuxGate extra k`. -/
def muxGateToffoliCost {extra k : ℕ} : MuxGate extra k → ℕ
  | .activeRailToffoli _ _ => 1 | .activeRailCarryToffoli _ _ => 1
  | .activeRailCarryZeroToffoli _ _ => 1 | _ => 0

/-- Number of optical switches ($\mathrm{OS}$ and $0$-controlled $\mathrm{OS}$) in a circuit. -/
def muxCountOS {extra k : ℕ} : List (MuxGate extra k) → ℕ
  | [] => 0 | g :: gs => muxGateOSCost g + muxCountOS gs

/-- Number of active-rail $\mathrm{CX}$ gates (positive and $0$-controlled) in a circuit. -/
def muxCountCX {extra k : ℕ} : List (MuxGate extra k) → ℕ
  | [] => 0 | g :: gs => muxGateCXCost g + muxCountCX gs

/-- Number of active-rail Toffoli ($\mathrm{C}_2 X$) gates in a multiplexed circuit. -/
def muxCountToffoli {extra k : ℕ} : List (MuxGate extra k) → ℕ
  | [] => 0 | g :: gs => muxGateToffoliCost g + muxCountToffoli gs

/-- Total decomposed $\mathrm{CX}$ cost $6 \cdot \#\mathrm{C}_2 X + \#\mathrm{CX}$ of a multiplexed
circuit (optical switches use only passive routing and consume $0$ $\mathrm{CX}$ gates). -/
@[expose] def muxTotalDecomposedCX {extra k : ℕ} (gs : List (MuxGate extra k)) : ℕ :=
  6 * muxCountToffoli gs + muxCountCX gs

@[simp] lemma muxCountOS_nil (extra k : ℕ) : muxCountOS ([] : List (MuxGate extra k)) = 0 := by rfl
@[simp] lemma muxCountOS_cons {extra k : ℕ} (g : MuxGate extra k) (gs : List (MuxGate extra k)) :
    muxCountOS (g :: gs) = muxGateOSCost g + muxCountOS gs := by rfl
@[simp] lemma muxCountOS_append {extra k : ℕ} (gs₁ gs₂ : List (MuxGate extra k)) :
    muxCountOS (gs₁ ++ gs₂) = muxCountOS gs₁ + muxCountOS gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => simp [ih, Nat.add_assoc]

@[simp] lemma muxCountCX_nil (extra k : ℕ) : muxCountCX ([] : List (MuxGate extra k)) = 0 := by rfl
@[simp] lemma muxCountCX_cons {extra k : ℕ} (g : MuxGate extra k) (gs : List (MuxGate extra k)) :
    muxCountCX (g :: gs) = muxGateCXCost g + muxCountCX gs := by rfl
@[simp] lemma muxCountCX_append {extra k : ℕ} (gs₁ gs₂ : List (MuxGate extra k)) :
    muxCountCX (gs₁ ++ gs₂) = muxCountCX gs₁ + muxCountCX gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => simp [ih, Nat.add_assoc]

@[simp] lemma muxCountToffoli_nil (extra k : ℕ) :
    muxCountToffoli ([] : List (MuxGate extra k)) = 0 := by rfl
@[simp] lemma muxCountToffoli_cons {extra k : ℕ} (g : MuxGate extra k)
    (gs : List (MuxGate extra k)) :
    muxCountToffoli (g :: gs) = muxGateToffoliCost g + muxCountToffoli gs := by rfl
@[simp] lemma muxCountToffoli_append {extra k : ℕ} (gs₁ gs₂ : List (MuxGate extra k)) :
    muxCountToffoli (gs₁ ++ gs₂) = muxCountToffoli gs₁ + muxCountToffoli gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => simp [ih, Nat.add_assoc]

end OpticalSwitchArchitecture

section InductiveMultiplexedDecomposition

/-- Unified computational basis bitstring on `2 * k + 1 + extra` qubits with time-bins `x`,
external entry rail value `rail0` (`false` = active rail, `true` = external bypass rail), internal
switch rails `r ≥ 1` equal to `false`, auxiliary qubits `aux`, and target bit `y`. -/
def muxGenState (extra k : ℕ) (x : Fin k → Bool) (rail0 : Bool)
    (aux : Fin extra → Bool) (y : Bool) (q : Fin (2 * k + 1 + extra)) : Bool :=
  if h1 : q.val < k then x ⟨q.val, h1⟩
  else if h2 : q.val < 2 * k then decide (q.val = k) && rail0
  else if h3 : q.val < 2 * k + extra then aux ⟨q.val - 2 * k, by omega⟩
  else y

/-- Initial basis bitstring on `2 * k + 1` qubits with time-bins `x`, active rail `false`, and
Photon 2 target bit `y`. -/
abbrev muxInitState (k : ℕ) (x : Fin k → Bool) (y : Bool) : Fin (2 * k + 1) → Bool :=
  muxGenState 0 k x false (fun i : Fin 0 ↦ False.elim (Nat.not_lt_zero i.val i.isLt)) y

/-- Bypass-rail basis bitstring on `2 * k + 1` qubits where Photon 1 enters on the external bypass
rail (`railIdx k 0 = true`). -/
abbrev muxBypassState (k : ℕ) (x : Fin k → Bool) (y : Bool) : Fin (2 * k + 1) → Bool :=
  muxGenState 0 k x true (fun i : Fin 0 ↦ False.elim (Nat.not_lt_zero i.val i.isLt)) y

/-- Initial basis bitstring on `2 * k + 2` qubits with Data Photon time-bins `x`, active rail
`false`, auxiliary carry bit `carry`, and Check-If target bit `y`. -/
abbrev muxCarryInitState (k : ℕ) (x : Fin k → Bool) (carry y : Bool) :
    Fin (2 * k + 2) → Bool :=
  muxGenState 1 k x false (fun _ ↦ carry) y

/-- Bypass-rail basis bitstring on `2 * k + 2` qubits where the Data Photon enters on the external
bypass rail (`railIdxAt 1 k 0 = true`). -/
abbrev muxCarryBypassState (k : ℕ) (x : Fin k → Bool) (carry y : Bool) :
    Fin (2 * k + 2) → Bool :=
  muxGenState 1 k x true (fun _ ↦ carry) y

@[simp] lemma muxGenState_tbIdx (extra k : ℕ) (x : Fin k → Bool) (rail0 : Bool)
    (aux : Fin extra → Bool) (y : Bool) (j : Fin k) :
    muxGenState extra k x rail0 aux y (tbIdxAt extra k j) = x j := by
  simp [muxGenState, tbIdxAt, j.isLt]

@[simp] lemma muxGenState_railIdx (extra k : ℕ) (x : Fin k → Bool) (rail0 : Bool)
    (aux : Fin extra → Bool) (y : Bool) (r : Fin k) :
    muxGenState extra k x rail0 aux y (railIdxAt extra k r) = (decide (r.val = 0) && rail0) := by
  have hrlt := r.isLt
  have h1 : ¬ (k + r.val < k) := by omega
  have h2 : k + r.val < 2 * k := by omega
  simp [muxGenState, railIdxAt, h1, h2]

@[simp] lemma muxGenState_auxIdx (extra k : ℕ) (x : Fin k → Bool) (rail0 : Bool)
    (aux : Fin extra → Bool) (y : Bool) (i : Fin extra) :
    muxGenState extra k x rail0 aux y (auxIdxAt extra k i) = aux i := by
  have hilt := i.isLt
  have h1 : ¬ (2 * k + i.val < k) := by omega
  have h2 : ¬ (2 * k + i.val < 2 * k) := by omega
  have h3 : 2 * k + i.val < 2 * k + extra := by omega
  simp [muxGenState, auxIdxAt, h1, h2, h3]

@[simp] lemma muxGenState_tgtIdx (extra k : ℕ) (x : Fin k → Bool) (rail0 : Bool)
    (aux : Fin extra → Bool) (y : Bool) :
    muxGenState extra k x rail0 aux y (tgtIdxAt extra k) = y := by
  have h1 : ¬ (2 * k + extra < k) := by omega
  have h2 : ¬ (2 * k + extra < 2 * k) := by omega
  simp [muxGenState, tgtIdxAt, h1, h2]

private lemma muxGenState_eq_of_ne_tgtIdx {extra k : ℕ} (x : Fin k → Bool) (rail0 : Bool)
    (aux : Fin extra → Bool) (y₁ y₂ : Bool) {q : Fin (2 * k + 1 + extra)}
    (hq : q ≠ tgtIdxAt extra k) :
    muxGenState extra k x rail0 aux y₁ q = muxGenState extra k x rail0 aux y₂ q := by
  have hqlt := q.isLt
  have hval : q.val ≠ 2 * k + extra := fun hv ↦ hq (Fin.ext hv)
  by_cases h1 : q.val < k
  · simp [muxGenState, h1]
  · by_cases h2 : q.val < 2 * k
    · simp [muxGenState, h1, h2]
    · have h3 : q.val < 2 * k + extra := by omega
      simp [muxGenState, h1, h2, h3]

/-- Lifts a `MuxGate extra k` into `MuxGate extra n` for any `k ≤ n`. -/
def liftMuxGateTo {extra : ℕ} (k n : ℕ) (h : k ≤ n) : MuxGate extra k → MuxGate extra n
  | .os j => .os (Fin.castLE h j)
  | .posOs j => .posOs (Fin.castLE h j)
  | .activeRailCX c => .activeRailCX (Fin.castLE h c)
  | .activeRailZeroCX c => .activeRailZeroCX (Fin.castLE h c)
  | .activeRailToffoli c₁ c₂ => .activeRailToffoli (Fin.castLE h c₁) (Fin.castLE h c₂)
  | .activeRailCarryToffoli c i => .activeRailCarryToffoli (Fin.castLE h c) i
  | .activeRailCarryZeroToffoli c i => .activeRailCarryZeroToffoli (Fin.castLE h c) i

/-- Lifts a `List (MuxGate extra k)` circuit into `List (MuxGate extra n)` for `k ≤ n`. -/
def liftMuxCircuitTo {extra : ℕ} (k n : ℕ) (h : k ≤ n) (gs : List (MuxGate extra k)) :
    List (MuxGate extra n) := gs.map (liftMuxGateTo k n h)

/-- Lifts a `MuxGate extra k` into `MuxGate extra (k + 1)`. -/
abbrev liftMuxGate {extra k : ℕ} : MuxGate extra k → MuxGate extra (k + 1) :=
  liftMuxGateTo k (k + 1) (Nat.le_succ k)

/-- Lifts a multiplexed circuit on $k$ time-bins into a multiplexed circuit on $k + 1$ time-bins.
-/
abbrev liftMuxCircuit {extra k : ℕ} : List (MuxGate extra k) → List (MuxGate extra (k + 1)) :=
  liftMuxCircuitTo k (k + 1) (Nat.le_succ k)

@[simp] lemma muxCountOS_liftMuxCircuit {extra k : ℕ} (gs : List (MuxGate extra k)) :
    muxCountOS (liftMuxCircuit gs) = muxCountOS gs := by
  induction gs with | nil => rfl | cons g gs ih =>
    change muxGateOSCost (liftMuxGate g) + muxCountOS (liftMuxCircuit gs) =
      muxGateOSCost g + muxCountOS gs; rw [ih]; cases g <;> rfl

@[simp] lemma muxCountCX_liftMuxCircuit {extra k : ℕ} (gs : List (MuxGate extra k)) :
    muxCountCX (liftMuxCircuit gs) = muxCountCX gs := by
  induction gs with | nil => rfl | cons g gs ih =>
    change muxGateCXCost (liftMuxGate g) + muxCountCX (liftMuxCircuit gs) =
      muxGateCXCost g + muxCountCX gs; rw [ih]; cases g <;> rfl

@[simp] lemma muxCountToffoli_liftMuxCircuit {extra k : ℕ} (gs : List (MuxGate extra k)) :
    muxCountToffoli (liftMuxCircuit gs) = muxCountToffoli gs := by
  induction gs with | nil => rfl | cons g gs ih =>
    change muxGateToffoliCost (liftMuxGate g) + muxCountToffoli (liftMuxCircuit gs) =
      muxGateToffoliCost g + muxCountToffoli gs; rw [ih]; cases g <;> rfl

/-- Switch gate helper (`os` for `true`-control, `posOs` for `false`-control). -/
def muxSwitchGate {extra : ℕ} (k : ℕ) (j : Fin k) (b : Bool) : MuxGate extra k :=
  if b then .os j else .posOs j

/-- Active-rail CX base gate helper. -/
def muxCXBaseGate (k : ℕ) (c : Fin k) (b : Bool) : MultiplexedGate k :=
  if b then .activeRailCX c else .activeRailZeroCX c

/-- Active-rail carry Toffoli base gate helper. -/
def muxCarryBaseGate (k : ℕ) (c : Fin k) (b : Bool) : MuxCarryGate k :=
  if b then .activeRailCarryToffoli c 0 else .activeRailCarryZeroToffoli c 0

private lemma multiplexedGateEquiv_muxSwitchGate {extra : ℕ} (k : ℕ) (j : Fin k) (b : Bool)
    (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateEquiv (muxSwitchGate k j b) z =
      if z (tbIdxAt extra k j) == b then z
      else Function.update z (railIdxAt extra k j) (!z (railIdxAt extra k j)) := by
  cases b <;> simp [muxSwitchGate] <;> cases z (tbIdxAt extra k j) <;> rfl

private lemma multiplexedGateEquiv_muxSwitchGate_involutive {extra : ℕ} (k : ℕ) (j : Fin k)
    (b : Bool) (z : Fin (2 * k + 1 + extra) → Bool) :
    multiplexedGateEquiv (muxSwitchGate k j b)
      (multiplexedGateEquiv (muxSwitchGate k j b) z) = z := by
  by_cases h : (z (tbIdxAt extra k j) == b) = true
  · have h1 : multiplexedGateEquiv (muxSwitchGate k j b) z = z := by
      rw [multiplexedGateEquiv_muxSwitchGate, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    rw [h1, h1]
  · have htb : Function.update z (railIdxAt extra k j) (!z (railIdxAt extra k j))
        (tbIdxAt extra k j) = z (tbIdxAt extra k j) :=
      Function.update_of_ne (tbIdxAt_ne_railIdxAt extra k j j) _ z
    have h1 : multiplexedGateEquiv (muxSwitchGate k j b) z =
        Function.update z (railIdxAt extra k j) (!z (railIdxAt extra k j)) := by
      rw [multiplexedGateEquiv_muxSwitchGate, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    rw [h1, multiplexedGateEquiv_muxSwitchGate, htb, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    ext q; by_cases hq : q = railIdxAt extra k j
    · subst hq; simp
    · simp [Function.update_of_ne hq]

/-- Generic inductive multiplexed circuit builder parameterized by `extra` and base gate `base`. -/
def muxGenCkXCircuit (extra : ℕ) (base : (k : ℕ) → Fin k → Bool → MuxGate extra k) :
    (k : ℕ) → (Fin k → Bool) → List (MuxGate extra k)
  | 0, _ => []
  | 1, pat => [base 1 0 (pat 0)]
  | m + 2, pat =>
    let sw := muxSwitchGate (m + 2) (Fin.last (m + 1)) (pat (Fin.last (m + 1)))
    [sw] ++ liftMuxCircuit (muxGenCkXCircuit extra base (m + 1) (fun j ↦ pat j.castSucc)) ++
      [sw]

/-- Inductive multiplexed decomposition of a $k$-controlled $X$ gate ($\mathrm{C}_k X$) with
arbitrary $0$- and $1$-controls specified by `pat : Fin k → Bool`. -/
def multiplexedPatternCkXCircuit : (k : ℕ) → (Fin k → Bool) → List (MultiplexedGate k) :=
  muxGenCkXCircuit 0 muxCXBaseGate

/-- Inductive multiplexed decomposition of the standard positive-controlled $\mathrm{C}_k X$ gate
for $k \ge 1$, constructed from `2 * (k - 1)` optical switches and `1` active-rail $\mathrm{CX}$
gate. -/
def multiplexedCkXCircuit : (k : ℕ) → List (MultiplexedGate k)
  | 0 => []
  | 1 => [.activeRailCX 0]
  | m + 2 =>
    [.os (Fin.last (m + 1))] ++ liftMuxCircuit (multiplexedCkXCircuit (m + 1)) ++
      [.os (Fin.last (m + 1))]

/-- Inductive multiplexed decomposition of $\mathrm{C}_{k+1} X$ across a $k$-time-bin Data Photon
(matching pattern `pat : Fin k → Bool`) and an Auxiliary Carry Photon (`carryAuxIdx k`),
constructed from `2 * (k - 1)` optical switches and `1` active-rail Toffoli gate (`6`
$\mathrm{CX}$ gates). -/
def multiplexedCk1XCircuit : (k : ℕ) → (Fin k → Bool) → List (MuxCarryGate k) :=
  muxGenCkXCircuit 1 muxCarryBaseGate

/-- `multiplexedPatternCkXCircuit k (fun _ ↦ true)` coincides with `multiplexedCkXCircuit k`. -/
lemma multiplexedPatternCkXCircuit_all_true (k : ℕ) :
    multiplexedPatternCkXCircuit k (fun _ ↦ true) = multiplexedCkXCircuit k := by
  induction k with | zero => rfl | succ n ih =>
    cases n with | zero => rfl | succ m =>
      change [muxSwitchGate (m + 2) (Fin.last (m + 1)) true] ++
          liftMuxCircuit (multiplexedPatternCkXCircuit (m + 1) (fun _ ↦ true)) ++
          [muxSwitchGate (m + 2) (Fin.last (m + 1)) true] =
        [.os (Fin.last (m + 1))] ++ liftMuxCircuit (multiplexedCkXCircuit (m + 1)) ++
          [.os (Fin.last (m + 1))]
      rw [ih]; rfl

private lemma muxGenCkXCircuit_counts (extra : ℕ)
    (base : (k : ℕ) → Fin k → Bool → MuxGate extra k)
    (hbase : ∀ b : Bool, muxGateOSCost (base 1 0 b) = 0 ∧
      muxGateCXCost (base 1 0 b) = muxGateCXCost (base 1 0 true) ∧
      muxGateToffoliCost (base 1 0 b) = muxGateToffoliCost (base 1 0 true))
    (k : ℕ) (hk : 1 ≤ k) (pat : Fin k → Bool) :
    muxCountOS (muxGenCkXCircuit extra base k pat) = 2 * (k - 1) ∧
      muxCountCX (muxGenCkXCircuit extra base k pat) = muxGateCXCost (base 1 0 true) ∧
      muxCountToffoli (muxGenCkXCircuit extra base k pat) =
        muxGateToffoliCost (base 1 0 true) := by
  induction k with | zero => omega | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨hOS, hCX, hTof⟩ := hbase (pat 0)
      simp only [muxGenCkXCircuit, muxCountOS_cons, muxCountOS_nil, muxCountCX_cons,
        muxCountCX_nil, muxCountToffoli_cons, muxCountToffoli_nil, hOS, hCX, hTof, add_zero,
        and_self]
    | succ m =>
      obtain ⟨ihOS, ihCX, ihTof⟩ := ih (Nat.succ_pos m) (fun j ↦ pat j.castSucc)
      simp only [muxGenCkXCircuit, muxCountOS_append, muxCountCX_append, muxCountToffoli_append,
        muxCountOS_cons, muxCountOS_nil, muxCountCX_cons, muxCountCX_nil, muxCountToffoli_cons,
        muxCountToffoli_nil, muxCountOS_liftMuxCircuit, muxCountCX_liftMuxCircuit,
        muxCountToffoli_liftMuxCircuit, ihOS, ihCX, ihTof]
      cases pat (Fin.last (m + 1)) <;>
        simp [muxSwitchGate, muxGateOSCost, muxGateCXCost, muxGateToffoliCost] <;> omega

/-- Exact gate counts of `multiplexedPatternCkXCircuit k pat` for all $k \ge 1$: `1`
active-rail $\mathrm{CX}$ gate, `0` Toffoli gates, and `2 * (k - 1)` optical switches. -/
theorem multiplexedPatternCkXCircuit_counts (k : ℕ) (hk : 1 ≤ k) (pat : Fin k → Bool) :
    muxCountCX (multiplexedPatternCkXCircuit k pat) = 1 ∧
      muxCountToffoli (multiplexedPatternCkXCircuit k pat) = 0 ∧
      muxCountOS (multiplexedPatternCkXCircuit k pat) = 2 * (k - 1) := by
  have hb : ∀ b : Bool, muxGateOSCost (muxCXBaseGate 1 0 b) = 0 ∧
      muxGateCXCost (muxCXBaseGate 1 0 b) = muxGateCXCost (muxCXBaseGate 1 0 true) ∧
      muxGateToffoliCost (muxCXBaseGate 1 0 b) = muxGateToffoliCost (muxCXBaseGate 1 0 true) := by
    intro b; cases b <;> simp [muxCXBaseGate, muxGateOSCost, muxGateCXCost, muxGateToffoliCost]
  obtain ⟨hOS, hCX, hTof⟩ := muxGenCkXCircuit_counts 0 muxCXBaseGate hb k hk pat
  exact ⟨hCX.trans rfl, hTof.trans rfl, hOS⟩

/-- Exact gate counts of `multiplexedCkXCircuit k` for all $k \ge 1$: `1` $\mathrm{CX}$ gate,
`0` Toffoli gates, and `2 * (k - 1)` optical switches. -/
theorem multiplexedCkXCircuit_counts (k : ℕ) (hk : 1 ≤ k) :
    muxCountCX (multiplexedCkXCircuit k) = 1 ∧
      muxCountToffoli (multiplexedCkXCircuit k) = 0 ∧
      muxCountOS (multiplexedCkXCircuit k) = 2 * (k - 1) := by
  rw [← multiplexedPatternCkXCircuit_all_true k]
  exact multiplexedPatternCkXCircuit_counts k hk (fun _ ↦ true)

/-- Total decomposed $\mathrm{CX}$ cost of `multiplexedCkXCircuit k` equals `1` for all
$k \ge 1$. -/
theorem multiplexedCkXCircuit_decomposedCX (k : ℕ) (hk : 1 ≤ k) :
    muxTotalDecomposedCX (multiplexedCkXCircuit k) = 1 := by
  obtain ⟨hCX, hTof, _⟩ := multiplexedCkXCircuit_counts k hk
  simp [muxTotalDecomposedCX, hCX, hTof]

/-- Exact gate counts of `multiplexedCk1XCircuit k pat` for all $k \ge 1$: `1` active-rail Toffoli
gate, `0` standalone $\mathrm{CX}$ gates, `2 * (k - 1)` optical switches, and `6` total decomposed
$\mathrm{CX}$ gates. -/
theorem multiplexedCk1X_counts (k : ℕ) (hk : 1 ≤ k) (pat : Fin k → Bool) :
    muxCountToffoli (multiplexedCk1XCircuit k pat) = 1 ∧
      muxCountCX (multiplexedCk1XCircuit k pat) = 0 ∧
      muxCountOS (multiplexedCk1XCircuit k pat) = 2 * (k - 1) ∧
      muxTotalDecomposedCX (multiplexedCk1XCircuit k pat) = 6 := by
  have hb : ∀ b : Bool, muxGateOSCost (muxCarryBaseGate 1 0 b) = 0 ∧
      muxGateCXCost (muxCarryBaseGate 1 0 b) = muxGateCXCost (muxCarryBaseGate 1 0 true) ∧
      muxGateToffoliCost (muxCarryBaseGate 1 0 b) =
        muxGateToffoliCost (muxCarryBaseGate 1 0 true) := by
    intro b; cases b <;> simp [muxCarryBaseGate, muxGateOSCost, muxGateCXCost, muxGateToffoliCost]
  obtain ⟨hOS, hCX, hTof⟩ := muxGenCkXCircuit_counts 1 muxCarryBaseGate hb k hk pat
  have h1 : muxCountToffoli (multiplexedCk1XCircuit k pat) = 1 := hTof.trans rfl
  have h2 : muxCountCX (multiplexedCk1XCircuit k pat) = 0 := hCX.trans rfl
  exact ⟨h1, h2, hOS, by simp [muxTotalDecomposedCX, h1, h2]⟩

private lemma liftMuxCircuitTo_succ {extra : ℕ}
    (base : (k : ℕ) → Fin k → Bool → MuxGate extra k)
    (m n : ℕ) (h : m + 2 ≤ n) (pat : Fin (m + 2) → Bool) :
    liftMuxCircuitTo (m + 2) n h (muxGenCkXCircuit extra base (m + 2) pat) =
      [muxSwitchGate n ⟨m + 1, by omega⟩ (pat (Fin.last (m + 1)))] ++
        liftMuxCircuitTo (m + 1) n (by omega)
          (muxGenCkXCircuit extra base (m + 1) (fun j ↦ pat j.castSucc)) ++
        [muxSwitchGate n ⟨m + 1, by omega⟩ (pat (Fin.last (m + 1)))] := by
  simp only [muxGenCkXCircuit, liftMuxCircuitTo, List.map_append, List.map_cons,
    List.map_nil, List.map_map]
  congr 1
  · congr 1
    · cases pat (Fin.last (m + 1)) <;> rfl
    · refine List.map_congr_left fun g _ ↦ ?_; cases g <;> rfl
  · cases pat (Fin.last (m + 1)) <;> rfl

private lemma activeRailCond_eq_false_of_rail_true {extra k : ℕ}
    {z : Fin (2 * k + 1 + extra) → Bool} (r : Fin k) (hr : z (railIdxAt extra k r) = true) :
    activeRailCond z = false := by
  by_contra h
  have ht : activeRailCond z = true := Bool.eq_true_of_not_eq_false h
  rw [activeRailCond_eq_true] at ht
  have hfalse := ht r; rw [hr] at hfalse; contradiction

private lemma liftMuxCircuitTo_self {extra k : ℕ} (gs : List (MuxGate extra k)) :
    liftMuxCircuitTo k k le_rfl gs = gs := by
  induction gs with | nil => rfl | cons g gs ih =>
    have hg : liftMuxGateTo k k le_rfl g = g := by cases g <;> rfl
    change liftMuxGateTo k k le_rfl g :: liftMuxCircuitTo k k le_rfl gs = g :: gs; rw [hg, ih]

private lemma muxGenCkXCircuit_liftTo_spec (extra : ℕ)
    (base : (k : ℕ) → Fin k → Bool → MuxGate extra k)
    (extraCond : (n : ℕ) → (Fin (2 * n + 1 + extra) → Bool) → Bool)
    (hbase_lift : ∀ (n : ℕ) (hn : 1 ≤ n) (b : Bool),
      liftMuxGateTo 1 n hn (base 1 0 b) = base n ⟨0, hn⟩ b)
    (hbase_eval : ∀ (n : ℕ) (c : Fin n) (b : Bool) (z : Fin (2 * n + 1 + extra) → Bool),
      multiplexedGateEquiv (base n c b) z =
        if activeRailCond z && ((z (tbIdxAt extra n c) == b) && extraCond n z) then
          Function.update z (tgtIdxAt extra n) (!z (tgtIdxAt extra n)) else z) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hkn : k ≤ n) (pat : Fin k → Bool)
      (z : Fin (2 * n + 1 + extra) → Bool),
      ((z (railIdxAt extra n ⟨0, by omega⟩) = true ∨
        ∃ s : Fin n, k ≤ s.val ∧ z (railIdxAt extra n s) = true) →
        multiplexedCircuitEquiv
          (liftMuxCircuitTo k n hkn (muxGenCkXCircuit extra base k pat)) z = z) ∧
      ((∀ r : Fin n, z (railIdxAt extra n r) = false) →
        multiplexedCircuitEquiv
          (liftMuxCircuitTo k n hkn (muxGenCkXCircuit extra base k pat)) z =
          Function.update z (tgtIdxAt extra n) (xor (z (tgtIdxAt extra n))
            (decide (∀ j : Fin k, z (tbIdxAt extra n (Fin.castLE hkn j)) = pat j) &&
              extraCond n z))) := by
  intro k hk; induction k with | zero => omega | succ n ih =>
    intro N hkn pat z; cases n with
    | zero =>
      have hcirc : liftMuxCircuitTo 1 N hkn (muxGenCkXCircuit extra base 1 pat) =
          [base N ⟨0, hkn⟩ (pat 0)] := by
        simp [muxGenCkXCircuit, liftMuxCircuitTo, hbase_lift N hkn (pat 0)]
      rw [hcirc]; constructor
      · intro hby
        have hact : activeRailCond z = false := by
          rcases hby with h0 | ⟨s, _, hs⟩
          · exact activeRailCond_eq_false_of_rail_true ⟨0, hkn⟩ h0
          · exact activeRailCond_eq_false_of_rail_true s hs
        simp [hbase_eval, hact]
      · intro hact
        have hact' : activeRailCond z = true := (activeRailCond_eq_true z).mpr hact
        simp only [multiplexedCircuitEquiv_cons, multiplexedCircuitEquiv_nil, Equiv.trans_refl,
          hbase_eval, hact', Bool.true_and]
        have hall1 : (∀ j : Fin 1, z (tbIdxAt extra N (Fin.castLE hkn j)) = pat j) ↔
            (z (tbIdxAt extra N ⟨0, hkn⟩) = pat 0) := by rw [Fin.forall_fin_one]; rfl
        simp only [hall1]
        cases z (tbIdxAt extra N ⟨0, hkn⟩) <;> cases pat 0 <;> cases extraCond N z <;> simp
    | succ m =>
      let sw : MuxGate extra N := muxSwitchGate N ⟨m + 1, by omega⟩ (pat (Fin.last (m + 1)))
      let inner := liftMuxCircuitTo (m + 1) N (by omega)
        (muxGenCkXCircuit extra base (m + 1) (fun j ↦ pat j.castSucc))
      have hsplit : liftMuxCircuitTo (m + 2) N hkn (muxGenCkXCircuit extra base (m + 2) pat) =
          [sw] ++ inner ++ [sw] := liftMuxCircuitTo_succ base m N hkn pat
      let z₁ := multiplexedGateEquiv sw z
      have hz₁_rail_ne : ∀ r : Fin N, r.val ≠ m + 1 →
          z₁ (railIdxAt extra N r) = z (railIdxAt extra N r) := by
        intro r hr; dsimp only [z₁, sw]; rw [multiplexedGateEquiv_muxSwitchGate]; split_ifs
        · rfl
        · exact Function.update_of_ne
            (fun heq ↦ hr (congrArg Fin.val (railIdxAt_inj extra N heq))) _ z
      have hih := ih (Nat.succ_pos m) N (by omega) (fun j ↦ pat j.castSucc) z₁
      constructor
      · intro hby
        have hby₁ : z₁ (railIdxAt extra N ⟨0, by omega⟩) = true ∨
            ∃ s : Fin N, m + 1 ≤ s.val ∧ z₁ (railIdxAt extra N s) = true := by
          rcases hby with h0 | ⟨s, hs_le, hs⟩
          · exact Or.inl ((hz₁_rail_ne ⟨0, by omega⟩ (by simp)).trans h0)
          · exact Or.inr ⟨s, by omega, (hz₁_rail_ne s (by omega)).trans hs⟩
        rw [hsplit, multiplexedCircuitEquiv_append, multiplexedCircuitEquiv_append]
        simp only [multiplexedCircuitEquiv_cons, multiplexedCircuitEquiv_nil, Equiv.coe_trans,
          Equiv.coe_refl, Function.comp_apply]
        change multiplexedGateEquiv sw (multiplexedCircuitEquiv inner z₁) = z
        rw [hih.1 hby₁]; exact multiplexedGateEquiv_muxSwitchGate_involutive _ _ _ z
      · intro hact
        rw [hsplit, multiplexedCircuitEquiv_append, multiplexedCircuitEquiv_append]
        simp only [multiplexedCircuitEquiv_cons, multiplexedCircuitEquiv_nil, Equiv.coe_trans,
          Equiv.coe_refl, Function.comp_apply]
        change multiplexedGateEquiv sw (multiplexedCircuitEquiv inner z₁) = _
        by_cases hlast : z (tbIdxAt extra N ⟨m + 1, by omega⟩) = pat (Fin.last (m + 1))
        · have hz₁_eq : z₁ = z := by
            dsimp only [z₁, sw]
            rw [multiplexedGateEquiv_muxSwitchGate,
              ite_eq_left_iff.mpr (fun h ↦ absurd (beq_iff_eq.mpr hlast) h)]
          have hinner_res : multiplexedCircuitEquiv inner z₁ =
              Function.update z (tgtIdxAt extra N) (xor (z (tgtIdxAt extra N))
                (decide (∀ j : Fin (m + 1),
                  z (tbIdxAt extra N (Fin.castLE (by omega) j)) = pat j.castSucc) &&
                  extraCond N z)) := by
            have h := hih.2 (hz₁_eq ▸ hact); simpa only [inner, hz₁_eq] using h
          rw [hinner_res]; dsimp only [sw]
          rw [multiplexedGateEquiv_muxSwitchGate,
            Function.update_of_ne (tbIdxAt_ne_tgtIdxAt extra N _),
            ite_eq_left_iff.mpr (fun h ↦ absurd (beq_iff_eq.mpr hlast) h)]
          congr 3
          have hall : (∀ j : Fin (m + 2), z (tbIdxAt extra N (Fin.castLE hkn j)) = pat j) ↔
              (∀ j : Fin (m + 1),
                z (tbIdxAt extra N (Fin.castLE (by omega) j)) = pat j.castSucc) := by
            rw [Fin.forall_fin_succ']
            refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by simpa [Fin.castLE] using hlast⟩⟩
          simp [hall]
        · have hz₁_flip : z₁ = Function.update z (railIdxAt extra N ⟨m + 1, by omega⟩)
              (!z (railIdxAt extra N ⟨m + 1, by omega⟩)) := by
            dsimp only [z₁, sw]
            rw [multiplexedGateEquiv_muxSwitchGate,
              ite_eq_right_iff.mpr (fun hb ↦ absurd (beq_iff_eq.mp hb) hlast)]
          have hz₁_rail_true : z₁ (railIdxAt extra N ⟨m + 1, by omega⟩) = true := by
            rw [hz₁_flip, Function.update_self, hact ⟨m + 1, by omega⟩]; rfl
          have hinner : multiplexedCircuitEquiv inner z₁ = z₁ :=
            hih.1 (Or.inr ⟨⟨m + 1, by omega⟩, le_rfl, hz₁_rail_true⟩)
          rw [hinner, multiplexedGateEquiv_muxSwitchGate_involutive]
          have hall_false :
              decide (∀ j : Fin (m + 2), z (tbIdxAt extra N (Fin.castLE hkn j)) = pat j) =
                false := by
            rw [decide_eq_false_iff_not]; intro hall; apply hlast
            simpa [Fin.castLE] using hall (Fin.last (m + 1))
          simp [hall_false]

private lemma muxCXBaseGate_lift (n : ℕ) (hn : 1 ≤ n) (b : Bool) :
    liftMuxGateTo 1 n hn (muxCXBaseGate 1 0 b) = muxCXBaseGate n ⟨0, hn⟩ b := by cases b <;> rfl

private lemma muxCXBaseGate_eval (n : ℕ) (c : Fin n) (b : Bool)
    (z : Fin (2 * n + 1 + 0) → Bool) :
    multiplexedGateEquiv (muxCXBaseGate n c b) z =
      if activeRailCond z && ((z (tbIdxAt 0 n c) == b) && (fun _ _ ↦ true) n z) then
        Function.update z (tgtIdxAt 0 n) (!z (tgtIdxAt 0 n)) else z := by
  cases b <;> cases hz : z (tbIdxAt 0 n c) <;> simp [muxCXBaseGate, hz]

private lemma muxCarryBaseGate_lift (n : ℕ) (hn : 1 ≤ n) (b : Bool) :
    liftMuxGateTo 1 n hn (muxCarryBaseGate 1 0 b) = muxCarryBaseGate n ⟨0, hn⟩ b := by
  cases b <;> rfl

private lemma muxCarryBaseGate_eval (n : ℕ) (c : Fin n) (b : Bool)
    (z : Fin (2 * n + 1 + 1) → Bool) :
    multiplexedGateEquiv (muxCarryBaseGate n c b) z =
      if activeRailCond z && ((z (tbIdxAt 1 n c) == b) && z (auxIdxAt 1 n 0)) then
        Function.update z (tgtIdxAt 1 n) (!z (tgtIdxAt 1 n)) else z := by
  cases b <;> cases hz : z (tbIdxAt 1 n c) <;> simp [muxCarryBaseGate, hz]

/-- **Unitary Correctness of Pattern-Matched Multiplexed $\mathrm{C}_k X$**: for every $k \ge 1$,
every target pattern `pat : Fin k → Bool`, every time-bin configuration `x : Fin k → Bool`, and
every target bit `y : Bool`, executing `multiplexedPatternCkXCircuit k pat` on the active spatial
rail flips `tgtIdx k` if and only if `x = pat`. -/
theorem multiplexedPatternCkXCircuit_ket (k : ℕ) (hk : 1 ≤ k) (pat x : Fin k → Bool) (y : Bool) :
    multiplexedCircuitUnitary (multiplexedPatternCkXCircuit k pat)
        (QuantumInformation.ket (muxInitState k x y)) =
      QuantumInformation.ket (muxInitState k x (xor y (decide (x = pat)))) := by
  rw [multiplexedCircuitUnitary_ket]; congr 1
  have hspec := (muxGenCkXCircuit_liftTo_spec 0 muxCXBaseGate (fun _ _ ↦ true)
    muxCXBaseGate_lift muxCXBaseGate_eval k hk k le_rfl pat (muxInitState k x y)).2 (by simp)
  change multiplexedCircuitEquiv
      (liftMuxCircuitTo k k le_rfl (multiplexedPatternCkXCircuit k pat))
      (muxInitState k x y) = _ at hspec
  rw [liftMuxCircuitTo_self] at hspec; rw [hspec]; ext q
  by_cases hq : q = tgtIdx k
  · subst hq; simp [funext_iff]
  · rw [Function.update_of_ne hq]
    exact muxGenState_eq_of_ne_tgtIdx x false
      (fun i : Fin 0 ↦ False.elim (Nat.not_lt_zero i.val i.isLt)) _ _ hq

/-- **Unitary Correctness of Inductive Multiplexed $\mathrm{C}_k X$**: for every $k \ge 1$,
every time-bin bitstring `x : Fin k → Bool`, and every target bit `y : Bool`, executing
`multiplexedCkXCircuit k` on the active spatial rail flips `tgtIdx k` if and only if all $k$
time-bin qubits equal `true`. -/
theorem multiplexedCkXCircuit_ket (k : ℕ) (hk : 1 ≤ k) (x : Fin k → Bool) (y : Bool) :
    multiplexedCircuitUnitary (multiplexedCkXCircuit k)
        (QuantumInformation.ket (muxInitState k x y)) =
      QuantumInformation.ket (muxInitState k x (xor y (decide (∀ j : Fin k, x j = true)))) := by
  rw [← multiplexedPatternCkXCircuit_all_true k]
  simpa [funext_iff] using multiplexedPatternCkXCircuit_ket k hk (fun _ ↦ true) x y

/-- **Bypass-Rail Invariance (`muxBypassInvariant`)**: when Photon 1 enters on the external bypass
rail (`railIdx k 0 = true`), `multiplexedCircuitUnitary (multiplexedCkXCircuit k)` acts as the
exact identity on the computational basis state. -/
theorem muxBypassInvariant (k : ℕ) (hk : 1 ≤ k) (x : Fin k → Bool) (y : Bool) :
    multiplexedCircuitUnitary (multiplexedCkXCircuit k)
        (QuantumInformation.ket (muxBypassState k x y)) =
      QuantumInformation.ket (muxBypassState k x y) := by
  rw [← multiplexedPatternCkXCircuit_all_true k, multiplexedCircuitUnitary_ket]; congr 1
  have hspec := (muxGenCkXCircuit_liftTo_spec 0 muxCXBaseGate (fun _ _ ↦ true)
    muxCXBaseGate_lift muxCXBaseGate_eval k hk k le_rfl (fun _ ↦ true)
    (muxBypassState k x y)).1 (Or.inl (by simp))
  change multiplexedCircuitEquiv
      (liftMuxCircuitTo k k le_rfl (multiplexedPatternCkXCircuit k (fun _ ↦ true)))
      (muxBypassState k x y) = _ at hspec
  rwa [liftMuxCircuitTo_self] at hspec

/-- **Unitary Correctness of Multiplexed $\mathrm{C}_{k+1} X$ Across Data and Carry Photons**:
for every $k \ge 1$, every pattern `pat : Fin k → Bool`, every Data Photon time-bin configuration
`x : Fin k → Bool`, every auxiliary carry bit `carry : Bool`, and every Check-If target bit
`y : Bool`, executing `multiplexedCk1XCircuit k pat` on the active rail flips `tgtIdxAt 1 k` if
and only if `x = pat` and `carry = true`. -/
theorem multiplexedCk1X_ket (k : ℕ) (hk : 1 ≤ k) (pat x : Fin k → Bool) (carry y : Bool) :
    multiplexedCircuitUnitary (multiplexedCk1XCircuit k pat)
        (QuantumInformation.ket (muxCarryInitState k x carry y)) =
      QuantumInformation.ket
        (muxCarryInitState k x carry (xor y (decide (x = pat) && carry))) := by
  rw [multiplexedCircuitUnitary_ket]; congr 1
  have hspec := (muxGenCkXCircuit_liftTo_spec 1 muxCarryBaseGate
    (fun n z ↦ z (auxIdxAt 1 n 0)) muxCarryBaseGate_lift muxCarryBaseGate_eval
    k hk k le_rfl pat (muxCarryInitState k x carry y)).2 (by simp)
  change multiplexedCircuitEquiv
      (liftMuxCircuitTo k k le_rfl (multiplexedCk1XCircuit k pat))
      (muxCarryInitState k x carry y) = _ at hspec
  rw [liftMuxCircuitTo_self] at hspec; rw [hspec]; ext q
  by_cases hq : q = tgtIdxAt 1 k
  · subst hq; simp [funext_iff]
  · rw [Function.update_of_ne hq]; exact muxGenState_eq_of_ne_tgtIdx x false (fun _ ↦ carry) _ _ hq

/-- **Bypass-Rail Invariance for Multiplexed $\mathrm{C}_{k+1} X$**: when the Data Photon enters on
the external bypass rail (`railIdxAt 1 k 0 = true`), `multiplexedCircuitUnitary
(multiplexedCk1XCircuit k pat)` acts as the exact identity. -/
theorem muxCarryBypassInvariant (k : ℕ) (hk : 1 ≤ k) (pat x : Fin k → Bool) (carry y : Bool) :
    multiplexedCircuitUnitary (multiplexedCk1XCircuit k pat)
        (QuantumInformation.ket (muxCarryBypassState k x carry y)) =
      QuantumInformation.ket (muxCarryBypassState k x carry y) := by
  rw [multiplexedCircuitUnitary_ket]; congr 1
  have hspec := (muxGenCkXCircuit_liftTo_spec 1 muxCarryBaseGate
    (fun n z ↦ z (auxIdxAt 1 n 0)) muxCarryBaseGate_lift muxCarryBaseGate_eval
    k hk k le_rfl pat (muxCarryBypassState k x carry y)).1 (Or.inl (by simp))
  change multiplexedCircuitEquiv
      (liftMuxCircuitTo k k le_rfl (multiplexedCk1XCircuit k pat))
      (muxCarryBypassState k x carry y) = _ at hspec
  rwa [liftMuxCircuitTo_self] at hspec

/-- Maps a `(k + 1)`-qubit computational basis bitstring into the `(2 * k + 1)`-qubit
multiplexed register initialized on the active spatial rail. -/
def muxStateMap (k : ℕ) (u : Fin (k + 1) → Bool) : Fin (2 * k + 1) → Bool :=
  muxInitState k (fun j ↦ u j.castSucc) (u (Fin.last k))

/-- Projects a `(2 * k + 1)`-qubit bitstring onto its `(k + 1)` logical qubits. -/
def muxProjFromInit (k : ℕ) (q : Fin (2 * k + 1) → Bool) : Fin (k + 1) → Bool :=
  fun i ↦ if h : i.val < k then q (tbIdx k ⟨i.val, h⟩) else q (tgtIdx k)

/-- Tests whether all `k` spatial propagation-rail qubits of a `(2 * k + 1)`-qubit bitstring
are initialized to `false`. -/
def muxIsInitRail (k : ℕ) (q : Fin (2 * k + 1) → Bool) : Bool :=
  decide (∀ r : Fin k, q (railIdx k r) = false)

private lemma muxProjFromInit_muxStateMap (k : ℕ) (u : Fin (k + 1) → Bool) :
    muxProjFromInit k (muxStateMap k u) = u := by
  ext i; by_cases hi : i.val < k
  · have hii : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
    simp [muxProjFromInit, muxStateMap, hi, hii]
  · have hilt := i.isLt
    have hilast : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
    subst hilast; simp [muxProjFromInit, muxStateMap]

private lemma muxIsInitRail_muxStateMap (k : ℕ) (u : Fin (k + 1) → Bool) :
    muxIsInitRail k (muxStateMap k u) = true := by simp [muxIsInitRail, muxStateMap]

private lemma muxStateMap_muxProjFromInit (k : ℕ) (q : Fin (2 * k + 1) → Bool)
    (hq : muxIsInitRail k q = true) : muxStateMap k (muxProjFromInit k q) = q := by
  simp only [muxIsInitRail, decide_eq_true_eq] at hq; ext i
  by_cases h1 : i.val < k
  · rw [show i = tbIdx k ⟨i.val, h1⟩ from Fin.ext rfl]; simp [muxStateMap, muxProjFromInit]
  · by_cases h2 : i.val < 2 * k
    · rw [show i = railIdx k ⟨i.val - k, by omega⟩ from Fin.ext (by simp [railIdxAt]; omega)]
      simp [muxStateMap, hq]
    · rw [show i = tgtIdx k from Fin.ext (by simp [tgtIdxAt]; omega)]
      simp [muxStateMap, muxProjFromInit]

lemma muxEmbed_norm (k : ℕ) (ψ : QuantumInformation.QubitSpace (k + 1)) :
    ‖WithLp.toLp 2 (fun q : Fin (2 * k + 1) → Bool ↦
      if muxIsInitRail k q then ψ.ofLp (muxProjFromInit k q) else 0)‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [PiLp.norm_sq_eq_of_L2]
  have hsum :
      (∑ q : Fin (2 * k + 1) → Bool,
        ‖if muxIsInitRail k q then ψ.ofLp (muxProjFromInit k q) else 0‖ ^ 2) =
      ∑ q ∈ Finset.univ.filter (fun q ↦ muxIsInitRail k q = true),
        ‖ψ.ofLp (muxProjFromInit k q)‖ ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    cases muxIsInitRail k q <;> simp
  rw [hsum]; symm; refine Finset.sum_nbij (muxStateMap k) ?_ ?_ ?_ ?_
  · intro u _; simp [muxIsInitRail_muxStateMap]
  · intro u₁ _ u₂ _ hu
    have h := congrArg (muxProjFromInit k) hu
    rwa [muxProjFromInit_muxStateMap, muxProjFromInit_muxStateMap] at h
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨muxProjFromInit k q, Finset.mem_univ _, muxStateMap_muxProjFromInit k q hq⟩
  · intro u _; rw [muxProjFromInit_muxStateMap]

/-- Ancilla-inserting linear isometry embedding `QubitSpace (k + 1)` into `QubitSpace (2 * k + 1)`
by initializing the $k$ spatial propagation-rail qubits of Photon 1 in $|0\rangle^{\otimes k}$
(the active computation rail). -/
noncomputable def muxEmbed (k : ℕ) :
    QuantumInformation.QubitSpace (k + 1) →ₗᵢ[ℂ]
      QuantumInformation.QubitSpace (2 * k + 1) where
  toFun ψ := WithLp.toLp 2 fun q ↦
    if muxIsInitRail k q then ψ.ofLp (muxProjFromInit k q) else 0
  map_add' ψ φ := by
    ext q
    change (if muxIsInitRail k q then (ψ + φ).ofLp (muxProjFromInit k q) else 0) =
      (if muxIsInitRail k q then ψ.ofLp (muxProjFromInit k q) else 0) +
      (if muxIsInitRail k q then φ.ofLp (muxProjFromInit k q) else 0)
    split_ifs <;> simp
  map_smul' c ψ := by
    ext q
    change (if muxIsInitRail k q then (c • ψ).ofLp (muxProjFromInit k q) else 0) =
      c * (if muxIsInitRail k q then ψ.ofLp (muxProjFromInit k q) else 0)
    split_ifs <;> simp
  norm_map' := muxEmbed_norm k

/-- Action of `muxEmbed k` on a computational basis ket $|u\rangle$. -/
@[simp, grind =] lemma muxEmbed_ket (k : ℕ) (u : Fin (k + 1) → Bool) :
    muxEmbed k (QuantumInformation.ket u) = QuantumInformation.ket (muxStateMap k u) := by
  ext q
  change (if muxIsInitRail k q then (QuantumInformation.ket u).ofLp (muxProjFromInit k q) else 0) =
    (QuantumInformation.ket (muxStateMap k u)).ofLp q
  simp only [QuantumInformation.ket_apply]
  cases h1 : muxIsInitRail k q
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with h2
    · subst h2; exact absurd (muxIsInitRail_muxStateMap k u) (by simp [h1])
    · rfl
  · simp only [↓reduceIte]; split_ifs with h2 h3 h4
    · rfl
    · subst h2; exact absurd (muxStateMap_muxProjFromInit k q h1).symm h3
    · subst h4; exact absurd (muxProjFromInit_muxStateMap k u) h2
    · rfl

/-- **Operator-Level Equivalence with `QuantumInformation.ckxOp k`**: for every $k \ge 1$ and every
quantum state $\psi \in \mathrm{QubitSpace}(k + 1)$ (including arbitrary superpositions),
`multiplexedCircuitUnitary (multiplexedCkXCircuit k)` intertwines with `QuantumInformation.ckxOp k`
via `muxEmbed k`. -/
theorem multiplexedCkXCircuit_eq_ckxOp (k : ℕ) (hk : 1 ≤ k)
    (ψ : QuantumInformation.QubitSpace (k + 1)) :
    multiplexedCircuitUnitary (multiplexedCkXCircuit k) (muxEmbed k ψ) =
      muxEmbed k (QuantumInformation.ckxOp k ψ) := by
  have hket : ∀ u : Fin (k + 1) → Bool,
      multiplexedCircuitUnitary (multiplexedCkXCircuit k) (muxEmbed k (QuantumInformation.ket u)) =
        muxEmbed k (QuantumInformation.ckxOp k (QuantumInformation.ket u)) := by
    intro u; rw [muxEmbed_ket, QuantumInformation.ckxOp_ket]
    have hckx := multiplexedCkXCircuit_ket k hk (fun j ↦ u j.castSucc) (u (Fin.last k))
    change multiplexedCircuitUnitary (multiplexedCkXCircuit k)
        (QuantumInformation.ket (muxStateMap k u)) =
      QuantumInformation.ket (muxInitState k (fun j ↦ u j.castSucc)
        (xor (u (Fin.last k)) (decide (∀ i : Fin k, u i.castSucc = true)))) at hckx
    rw [hckx]; split_ifs with h
    · rw [muxEmbed_ket]; congr 1; ext q
      by_cases hq : q = tgtIdx k
      · subst hq; simp [muxStateMap, QuantumInformation.bitFlip_same, h]
      · simp only [muxStateMap]
        by_cases h1 : q.val < k
        · rw [show q = tbIdx k ⟨q.val, h1⟩ from Fin.ext rfl]
          simp [QuantumInformation.bitFlip_ne u (Fin.castSucc_lt_last _).ne]
        · by_cases h2 : q.val < 2 * k
          · rw [show q = railIdx k ⟨q.val - k, by omega⟩ from Fin.ext (by simp [railIdxAt]; omega)]
            simp
          · exact absurd (Fin.ext (by simp [tgtIdxAt]; omega)) hq
    · rw [muxEmbed_ket]; simp [muxStateMap, h]
  have hdecomp : ψ = ∑ u : Fin (k + 1) → Bool, ψ.ofLp u • QuantumInformation.ket u := by
    ext u; simp [QuantumInformation.ket_apply]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [map_sum, map_smul, hket]

end InductiveMultiplexedDecomposition

section Figure4aTwoPhotonToffoli

/-- Photon 1 polarization control qubit index (`0`) in the $4$-qubit two-photon Toffoli system. -/
def p1PolIdx : Fin 4 := 0
/-- Photon 2 polarization control qubit index (`1`, split by the optical switch) in the $4$-qubit
two-photon Toffoli system. -/
def p2PolIdx : Fin 4 := 1
/-- Photon 2 spatial rail qubit index (`2`, `false` = active rail, `true` = bypass rail). -/
def p2RailIdx : Fin 4 := 2
/-- Photon 2 time-bin target qubit index (`3`) in the $4$-qubit two-photon Toffoli system. -/
def p2TbIdx : Fin 4 := 3

/-- Elementary gate operations in the two-photon multiplexed Toffoli decomposition on
`QubitSpace 4`. -/
inductive TwoPhotonMuxGate : Type | os : TwoPhotonMuxGate | activeCX : TwoPhotonMuxGate

/-- Unitary operator on `QubitSpace 4` associated with a `TwoPhotonMuxGate`. -/
noncomputable def twoPhotonMuxGateUnitary :
    TwoPhotonMuxGate → (QuantumInformation.QubitSpace 4 ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace 4)
  | .os => QuantumInformation.zeroCnotOp (by decide : p2PolIdx ≠ p2RailIdx)
  | .activeCX =>
    QuantumInformation.multiControlledX (pos := {p1PolIdx}) (neg := {p2RailIdx})
      (target := p2TbIdx) (by decide) (by decide)

/-- Left-to-right unitary composition of a `List TwoPhotonMuxGate` circuit on `QubitSpace 4`. -/
noncomputable def twoPhotonMuxCircuitUnitary :
    List TwoPhotonMuxGate →
      (QuantumInformation.QubitSpace 4 ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace 4)
  | [] => LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace 4)
  | g :: gs => (twoPhotonMuxGateUnitary g).trans (twoPhotonMuxCircuitUnitary gs)

/-- Number of optical switches in a two-photon multiplexed Toffoli circuit. -/
def twoPhotonMuxCountOS : List TwoPhotonMuxGate → ℕ
  | [] => 0 | .os :: gs => twoPhotonMuxCountOS gs + 1 | .activeCX :: gs => twoPhotonMuxCountOS gs

/-- Number of active-rail $\mathrm{CX}$ gates in a two-photon multiplexed Toffoli circuit. -/
def twoPhotonMuxCountCX : List TwoPhotonMuxGate → ℕ
  | [] => 0 | .os :: gs => twoPhotonMuxCountCX gs | .activeCX :: gs => twoPhotonMuxCountCX gs + 1

/-- Two-photon multiplexed Toffoli decomposition (`OS - CX - OS`) implementing $\mathrm{C}_2 X$
using `2` optical switches and `1` $\mathrm{CX}$ gate. -/
def multiplexedTwoPhotonToffoli : List TwoPhotonMuxGate := [.os, .activeCX, .os]

/-- Initial $4$-qubit computational basis bitstring for the two-photon multiplexed Toffoli gate. -/
def twoPhotonInitState (c₁ c₂ y : Bool) : Fin 4 → Bool := ![c₁, c₂, false, y]

/-- Exact gate counts of `multiplexedTwoPhotonToffoli`: `2` optical switches and `1` $\mathrm{CX}$
gate. -/
theorem multiplexedTwoPhotonToffoli_counts :
    twoPhotonMuxCountOS multiplexedTwoPhotonToffoli = 2 ∧
      twoPhotonMuxCountCX multiplexedTwoPhotonToffoli = 1 := by decide

/-- **Unitary Correctness of the Two-Photon Multiplexed Toffoli Decomposition**: for all
`c₁, c₂, y : Bool`, `multiplexedTwoPhotonToffoli` flips Photon 2 time-bin target `y` if and only
if `c₁ && c₂ = true` while restoring Photon 2 to the active rail. -/
theorem multiplexedTwoPhotonToffoli_ket (c₁ c₂ y : Bool) :
    twoPhotonMuxCircuitUnitary multiplexedTwoPhotonToffoli
        (QuantumInformation.ket (twoPhotonInitState c₁ c₂ y)) =
      QuantumInformation.ket (twoPhotonInitState c₁ c₂ (xor y (c₁ && c₂))) := by
  simp only [multiplexedTwoPhotonToffoli, twoPhotonMuxCircuitUnitary,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq,
    twoPhotonMuxGateUnitary, QuantumInformation.zeroCnotOp_ket,
    QuantumInformation.multiControlledX_ket, QuantumInformation.ctrlFlipEquiv_apply,
    QuantumInformation.ctrlCond_def, QuantumInformation.bitFlip_apply]
  apply congrArg QuantumInformation.ket; ext q
  rcases q with ⟨q, hq⟩; interval_cases q <;> cases c₁ <;> cases c₂ <;> cases y <;> rfl

/-- `multiplexedTwoPhotonToffoli` agrees with `QuantumInformation.toffoliOp` on all computational
basis states with Photon 2 initialized on the active spatial rail. -/
theorem multiplexedTwoPhotonToffoli_eq_toffoliOp (c₁ c₂ y : Bool) :
    twoPhotonMuxCircuitUnitary multiplexedTwoPhotonToffoli
        (QuantumInformation.ket (twoPhotonInitState c₁ c₂ y)) =
      QuantumInformation.toffoliOp (by decide : p1PolIdx ≠ p2TbIdx)
        (by decide : p2PolIdx ≠ p2TbIdx)
        (QuantumInformation.ket (twoPhotonInitState c₁ c₂ y)) := by
  rw [multiplexedTwoPhotonToffoli_ket, QuantumInformation.toffoliOp_ket]
  apply congrArg QuantumInformation.ket; ext q
  rcases q with ⟨q, hq⟩; interval_cases q <;> cases c₁ <;> cases c₂ <;> cases y <;> rfl

/-- Two-time-bin multiplexed Toffoli realization (`k = 2`, Photon 1 with two time-bin controls
and Photon 2 with polarization target): `multiplexedCkXCircuit 2` uses `2` optical switches,
`1` $\mathrm{CX}$ gate, and `0` Toffoli gates (`1` total decomposed $\mathrm{CX}$), intertwines
with `QuantumInformation.ckxOp 2` on all states in `QubitSpace 3`, flips the target on
$|11\rangle$, and fixes the target on $|10\rangle$. -/
theorem multiplexedTwoTimebinToffoli_witness :
    muxCountOS (multiplexedCkXCircuit 2) = 2 ∧
      muxCountCX (multiplexedCkXCircuit 2) = 1 ∧
      muxCountToffoli (multiplexedCkXCircuit 2) = 0 ∧
      muxTotalDecomposedCX (multiplexedCkXCircuit 2) = 1 ∧
      (∀ ψ : QuantumInformation.QubitSpace 3,
        multiplexedCircuitUnitary (multiplexedCkXCircuit 2) (muxEmbed 2 ψ) =
          muxEmbed 2 (QuantumInformation.ckxOp 2 ψ)) ∧
      multiplexedCircuitUnitary (multiplexedCkXCircuit 2)
          (QuantumInformation.ket (muxInitState 2 ![true, true] false)) =
        QuantumInformation.ket (muxInitState 2 ![true, true] true) ∧
      multiplexedCircuitUnitary (multiplexedCkXCircuit 2)
          (QuantumInformation.ket (muxInitState 2 ![true, false] false)) =
        QuantumInformation.ket (muxInitState 2 ![true, false] false) := by
  obtain ⟨hCX, hTof, hOS⟩ := multiplexedCkXCircuit_counts 2 (by decide)
  refine ⟨hOS, hCX, hTof, multiplexedCkXCircuit_decomposedCX 2 (by decide),
    fun ψ ↦ multiplexedCkXCircuit_eq_ckxOp 2 (by decide) ψ, ?_, ?_⟩
  · rw [multiplexedCkXCircuit_ket 2 (by decide) ![true, true] false]
    have hall : ∀ j : Fin 2, (![true, true] : Fin 2 → Bool) j = true := by decide
    simp [hall]
  · rw [multiplexedCkXCircuit_ket 2 (by decide) ![true, false] false]
    have hnot : ¬ ∀ j : Fin 2, (![true, false] : Fin 2 → Bool) j = true := by decide
    simp [hnot]

end Figure4aTwoPhotonToffoli

section ModuloAdderWitnesses

/-- Concrete $d = 5$ ($k = 3$ time-bin qubits) modulo-adder Check-If gate for sum $5 = 101_2$:
uses `4` optical switches and `1` $\mathrm{CX}$ gate (`1` total decomposed $\mathrm{CX}$), flipping
the Check-If target on $|101\rangle$ and fixing $|100\rangle$. -/
theorem qrs_mod5_checkIf_five_witness :
    let pat : Fin 3 → Bool := ![true, false, true]
    muxCountOS (multiplexedPatternCkXCircuit 3 pat) = 4 ∧
      muxCountCX (multiplexedPatternCkXCircuit 3 pat) = 1 ∧
      muxTotalDecomposedCX (multiplexedPatternCkXCircuit 3 pat) = 1 ∧
      multiplexedCircuitUnitary (multiplexedPatternCkXCircuit 3 pat)
          (QuantumInformation.ket (muxInitState 3 ![true, false, true] false)) =
        QuantumInformation.ket (muxInitState 3 ![true, false, true] true) ∧
      multiplexedCircuitUnitary (multiplexedPatternCkXCircuit 3 pat)
          (QuantumInformation.ket (muxInitState 3 ![true, false, false] false)) =
        QuantumInformation.ket (muxInitState 3 ![true, false, false] false) := by
  intro pat
  obtain ⟨hCX, hTof, hOS⟩ := multiplexedPatternCkXCircuit_counts 3 (by decide) pat
  refine ⟨hOS, hCX, by simp [muxTotalDecomposedCX, hCX, hTof], ?_, ?_⟩
  · rw [multiplexedPatternCkXCircuit_ket 3 (by decide) pat ![true, false, true] false]; congr 1
  · rw [multiplexedPatternCkXCircuit_ket 3 (by decide) pat ![true, false, false] false]
    have hne : (![true, false, false] : Fin 3 → Bool) ≠ pat := by decide
    simp [hne]

/-- Concrete $d = 7$ ($k = 3$ time-bin qubits plus $\mathrm{Carry}_8$) modulo-adder Check-If
$\mathrm{C}_4 X$ gate for sum $9 = 1001_2$ (data `001` with `carry = true`): uses `4` optical
switches and `1` Toffoli gate (`6` total decomposed $\mathrm{CX}$ gates vs `48` in standard
non-multiplexed decomposition), flipping the Check-If target when both data equals `001` and
$\mathrm{Carry}_8 = 1$. -/
theorem qrs_mod7_checkIf_nine_witness :
    let pat : Fin 3 → Bool := ![true, false, false]
    muxCountOS (multiplexedCk1XCircuit 3 pat) = 4 ∧
      muxCountToffoli (multiplexedCk1XCircuit 3 pat) = 1 ∧
      muxTotalDecomposedCX (multiplexedCk1XCircuit 3 pat) = 6 ∧
      multiplexedCircuitUnitary (multiplexedCk1XCircuit 3 pat)
          (QuantumInformation.ket (muxCarryInitState 3 ![true, false, false] true false)) =
        QuantumInformation.ket (muxCarryInitState 3 ![true, false, false] true true) ∧
      multiplexedCircuitUnitary (multiplexedCk1XCircuit 3 pat)
          (QuantumInformation.ket (muxCarryInitState 3 ![true, false, false] false false)) =
        QuantumInformation.ket (muxCarryInitState 3 ![true, false, false] false false) := by
  intro pat
  obtain ⟨hTof, _, hOS, hDec⟩ := multiplexedCk1X_counts 3 (by decide) pat
  refine ⟨hOS, hTof, hDec, ?_, ?_⟩
  · rw [multiplexedCk1X_ket 3 (by decide) pat ![true, false, false] true false]; congr 1
  · rw [multiplexedCk1X_ket 3 (by decide) pat ![true, false, false] false false]; congr 1

end ModuloAdderWitnesses

end Papers.arxiv_2206_03712
