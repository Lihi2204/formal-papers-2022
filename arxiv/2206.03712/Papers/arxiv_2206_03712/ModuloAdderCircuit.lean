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
# Appendix A (Circuit Construction): Register Layout and Qubit Modulo Adder

This module defines the qubit register indices, three-stage quantum circuit construction
(`modRCACircuit`, `modCheckIfCircuit`, `modConversionCircuit`, `moduloAdderCircuit`), and
initial/output basis bitstring encodings (`moduloAdderInit`, `moduloAdderOut`) for the $k$-qubit
modulo-$d$ adder from Section 2 and Appendix A of Nishio, Lo Piparo, Hanks, Munro, and Nemoto
(`arXiv:2206.03712v1`).

## Main declarations

* `Papers.arxiv_2206_03712.checkIfQubitCount`,
  `Papers.arxiv_2206_03712.checkIfQubitCount_def`,
  `Papers.arxiv_2206_03712.checkIfQubitCount_of_le`,
  `Papers.arxiv_2206_03712.checkIfQubitCount_of_gt`, `Papers.arxiv_2206_03712.nQubits`,
  `Papers.arxiv_2206_03712.nQubits_def`, `Papers.arxiv_2206_03712.nQubits_of_le`,
  `Papers.arxiv_2206_03712.nQubits_of_gt`, `Papers.arxiv_2206_03712.modA`,
  `Papers.arxiv_2206_03712.modA_def`, `Papers.arxiv_2206_03712.modB`,
  `Papers.arxiv_2206_03712.modB_def`, `Papers.arxiv_2206_03712.modCarry`,
  `Papers.arxiv_2206_03712.modCarry_def`, `Papers.arxiv_2206_03712.modCheckIf`,
  `Papers.arxiv_2206_03712.modCheckIf_def`, `Papers.arxiv_2206_03712.modA_inj`,
  `Papers.arxiv_2206_03712.modB_inj`, `Papers.arxiv_2206_03712.modCarry_inj`,
  `Papers.arxiv_2206_03712.modCheckIf_inj`, `Papers.arxiv_2206_03712.modA_ne_modB`,
  `Papers.arxiv_2206_03712.modA_ne_modCarry`, `Papers.arxiv_2206_03712.modA_ne_modCheckIf`,
  `Papers.arxiv_2206_03712.modB_ne_modCarry`, `Papers.arxiv_2206_03712.modB_ne_modCheckIf`,
  `Papers.arxiv_2206_03712.modCarry_ne_modCheckIf`.
* `Papers.arxiv_2206_03712.embedGate`, `Papers.arxiv_2206_03712.embedGate_def`,
  `Papers.arxiv_2206_03712.modRCACircuit`, `Papers.arxiv_2206_03712.modRCACircuit_def`,
  `Papers.arxiv_2206_03712.checkIfLow_lt`, `Papers.arxiv_2206_03712.checkIfHigh_lt`,
  `Papers.arxiv_2206_03712.checkIfLowGate`, `Papers.arxiv_2206_03712.checkIfLowGate_def`,
  `Papers.arxiv_2206_03712.checkIfHighGate`, `Papers.arxiv_2206_03712.checkIfHighGate_def`,
  `Papers.arxiv_2206_03712.modCheckIfLowList`,
  `Papers.arxiv_2206_03712.modCheckIfLowList_def`,
  `Papers.arxiv_2206_03712.modCheckIfHighList`,
  `Papers.arxiv_2206_03712.modCheckIfHighList_def`,
  `Papers.arxiv_2206_03712.modCheckIfCircuit`,
  `Papers.arxiv_2206_03712.modCheckIfCircuit_def`, `Papers.arxiv_2206_03712.convFlag_lt`,
  `Papers.arxiv_2206_03712.convFlagQubit`, `Papers.arxiv_2206_03712.convFlagQubit_def`,
  `Papers.arxiv_2206_03712.convFlagQubit_ne_modB`,
  `Papers.arxiv_2206_03712.convGatesForIndex`,
  `Papers.arxiv_2206_03712.convGatesForIndex_def`,
  `Papers.arxiv_2206_03712.modConversionCircuit`,
  `Papers.arxiv_2206_03712.modConversionCircuit_def`,
  `Papers.arxiv_2206_03712.moduloAdderCircuit`,
  `Papers.arxiv_2206_03712.moduloAdderCircuit_def`,
  `Papers.arxiv_2206_03712.moduloAdderInit`, `Papers.arxiv_2206_03712.moduloAdderInit_def`,
  `Papers.arxiv_2206_03712.moduloAdderInit_modA`,
  `Papers.arxiv_2206_03712.moduloAdderInit_modB`,
  `Papers.arxiv_2206_03712.moduloAdderInit_modCarry`,
  `Papers.arxiv_2206_03712.moduloAdderInit_modCheckIf`,
  `Papers.arxiv_2206_03712.moduloAdderOut`, `Papers.arxiv_2206_03712.moduloAdderOut_def`,
  `Papers.arxiv_2206_03712.moduloAdderOut_modA`,
  `Papers.arxiv_2206_03712.moduloAdderOut_modB`,
  `Papers.arxiv_2206_03712.moduloAdderOut_modCarry`,
  `Papers.arxiv_2206_03712.moduloAdderOut_modCheckIf`.

## Source correspondence

* `arXiv:2206.03712v1`, Section 2, Appendix A, Figure 6, Figure 7, and Figure 8.

## Formalization Notes

* In Section 2 (`arXiv:2206.03712v1`, line 120), the check-if register is stated to require
  $d - 2$ auxiliary qubits in general. When $2(d - 1) \le 2^k$ (such as $d = 5, k = 3$ in
  Figure 7), the highest carry qubit $\mathrm{Carry}_{2^k}$ flags $2^k$ directly and $d - 2$
  check-if qubits suffice; when $2(d - 1) > 2^k$ (such as $d = 7, k = 3$, where $\mathrm{Carry}_8$
  is $1$ across all sums $8, \dots, 12$ and cannot isolate $8$ without corrupting $9, \dots, 12$),
  all $d - 1$ overflow residues $\{d, \dots, 2(d - 1)\}$ require dedicated check-if qubits.
-/

public section

namespace Papers.arxiv_2206_03712

section ModuloAdderDefinitions

/-- Number of auxiliary check-if qubits: $d - 2$ if $2(d - 1) \le 2^k$, else $d - 1$. -/
@[expose] def checkIfQubitCount (d k : ℕ) : ℕ :=
  if 2 * (d - 1) ≤ 2 ^ k then d - 2 else d - 1

/-- Definitional expansion of `checkIfQubitCount`. -/
theorem checkIfQubitCount_def (d k : ℕ) :
    checkIfQubitCount d k = if 2 * (d - 1) ≤ 2 ^ k then d - 2 else d - 1 := (rfl)

/-- When $2(d - 1) \le 2^k$, `checkIfQubitCount d k = d - 2`. -/
@[simp] theorem checkIfQubitCount_of_le {d k : ℕ} (h : 2 * (d - 1) ≤ 2 ^ k) :
    checkIfQubitCount d k = d - 2 := by rw [checkIfQubitCount_def]; split_ifs; rfl

/-- When $2^k < 2(d - 1)$, `checkIfQubitCount d k = d - 1`. -/
@[simp] theorem checkIfQubitCount_of_gt {d k : ℕ} (h : 2 ^ k < 2 * (d - 1)) :
    checkIfQubitCount d k = d - 1 := by
  rw [checkIfQubitCount_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)

/-- Total number of qubits in the $k$-qubit modulo-$d$ adder circuit. -/
@[expose] def nQubits (d k : ℕ) : ℕ := 3 * k + checkIfQubitCount d k

/-- Definitional expansion of `nQubits`. -/
theorem nQubits_def (d k : ℕ) : nQubits d k = 3 * k + checkIfQubitCount d k := (rfl)

/-- When $2(d - 1) \le 2^k$, `nQubits d k = 3 * k + (d - 2)`. -/
@[simp] theorem nQubits_of_le {d k : ℕ} (h : 2 * (d - 1) ≤ 2 ^ k) :
    nQubits d k = 3 * k + (d - 2) := by rw [nQubits_def, checkIfQubitCount_of_le h]

/-- When $2^k < 2(d - 1)$, `nQubits d k = 3 * k + (d - 1)`. -/
@[simp] theorem nQubits_of_gt {d k : ℕ} (h : 2 ^ k < 2 * (d - 1)) :
    nQubits d k = 3 * k + (d - 1) := by rw [nQubits_def, checkIfQubitCount_of_gt h]

/-- Qubit index $A_j = j$ for input register $A$. -/
@[expose] def modA (d k : ℕ) (j : Fin k) : Fin (nQubits d k) :=
  ⟨j.1, by rw [nQubits_def]; omega⟩

/-- Definitional expansion of `modA`. -/
theorem modA_def (d k : ℕ) (j : Fin k) : modA d k j = ⟨j.1, by rw [nQubits_def]; omega⟩ := (rfl)

/-- Qubit index $B_j = k + j$ for input/output register $B$. -/
@[expose] def modB (d k : ℕ) (j : Fin k) : Fin (nQubits d k) :=
  ⟨k + j.1, by rw [nQubits_def]; omega⟩

/-- Definitional expansion of `modB`. -/
theorem modB_def (d k : ℕ) (j : Fin k) :
    modB d k j = ⟨k + j.1, by rw [nQubits_def]; omega⟩ := (rfl)

/-- Qubit index $\mathrm{Carry}_{j+1} = 2k + j$ for carry register. -/
@[expose] def modCarry (d k : ℕ) (j : Fin k) : Fin (nQubits d k) :=
  ⟨2 * k + j.1, by rw [nQubits_def]; omega⟩

/-- Definitional expansion of `modCarry`. -/
theorem modCarry_def (d k : ℕ) (j : Fin k) :
    modCarry d k j = ⟨2 * k + j.1, by rw [nQubits_def]; omega⟩ := (rfl)

/-- Qubit index $\mathrm{Check\ if}_{d+m} = 3k + m$ for check-if register. -/
@[expose] def modCheckIf (d k : ℕ) (m : Fin (checkIfQubitCount d k)) : Fin (nQubits d k) :=
  ⟨3 * k + m.1, by rw [nQubits_def]; omega⟩

/-- Definitional expansion of `modCheckIf`. -/
theorem modCheckIf_def (d k : ℕ) (m : Fin (checkIfQubitCount d k)) :
    modCheckIf d k m = ⟨3 * k + m.1, by rw [nQubits_def]; omega⟩ := (rfl)

/-- Injectivity of `modA d k`. -/
theorem modA_inj (d k : ℕ) : Function.Injective (modA d k) := fun _ _ h ↦
  Fin.ext (by simpa [modA_def] using congrArg Fin.val h)

/-- Injectivity of `modB d k`. -/
theorem modB_inj (d k : ℕ) : Function.Injective (modB d k) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [modB_def] at hv; omega)

/-- Injectivity of `modCarry d k`. -/
theorem modCarry_inj (d k : ℕ) : Function.Injective (modCarry d k) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [modCarry_def] at hv; omega)

/-- Injectivity of `modCheckIf d k`. -/
theorem modCheckIf_inj (d k : ℕ) : Function.Injective (modCheckIf d k) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [modCheckIf_def] at hv; omega)

/-- Disjointness of registers $A$ and $B$. -/
theorem modA_ne_modB (d k : ℕ) (j₁ j₂ : Fin k) : modA d k j₁ ≠ modB d k j₂ := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [modA_def, modB_def] at hv; omega

/-- Disjointness of registers $A$ and $\mathrm{Carry}$. -/
theorem modA_ne_modCarry (d k : ℕ) (j₁ j₂ : Fin k) : modA d k j₁ ≠ modCarry d k j₂ := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [modA_def, modCarry_def] at hv; omega

/-- Disjointness of registers $A$ and $\mathrm{Check\ if}$. -/
theorem modA_ne_modCheckIf (d k : ℕ) (j : Fin k) (m : Fin (checkIfQubitCount d k)) :
    modA d k j ≠ modCheckIf d k m := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [modA_def, modCheckIf_def] at hv; omega

/-- Disjointness of registers $B$ and $\mathrm{Carry}$. -/
theorem modB_ne_modCarry (d k : ℕ) (j₁ j₂ : Fin k) : modB d k j₁ ≠ modCarry d k j₂ := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [modB_def, modCarry_def] at hv; omega

/-- Disjointness of registers $B$ and $\mathrm{Check\ if}$. -/
theorem modB_ne_modCheckIf (d k : ℕ) (j : Fin k) (m : Fin (checkIfQubitCount d k)) :
    modB d k j ≠ modCheckIf d k m := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [modB_def, modCheckIf_def] at hv; omega

/-- Disjointness of registers $\mathrm{Carry}$ and $\mathrm{Check\ if}$. -/
theorem modCarry_ne_modCheckIf (d k : ℕ) (j : Fin k) (m : Fin (checkIfQubitCount d k)) :
    modCarry d k j ≠ modCheckIf d k m := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [modCarry_def, modCheckIf_def] at hv; omega

/-- Embed an $n$-qubit quantum gate operation into an $m$-qubit register ($n \le m$). -/
@[expose] def embedGate {n m : ℕ} (hnm : n ≤ m) :
    QuantumInformation.QuantumGateOp n → QuantumInformation.QuantumGateOp m
  | .cx c t h =>
      .cx (Fin.castLEEmb hnm c) (Fin.castLEEmb hnm t) ((Fin.castLEEmb hnm).injective.ne h)
  | .zeroCx c t h =>
      .zeroCx (Fin.castLEEmb hnm c) (Fin.castLEEmb hnm t) ((Fin.castLEEmb hnm).injective.ne h)
  | .toffoli c₁ c₂ t h₁ h₂ =>
      .toffoli (Fin.castLEEmb hnm c₁) (Fin.castLEEmb hnm c₂) (Fin.castLEEmb hnm t)
        ((Fin.castLEEmb hnm).injective.ne h₁) ((Fin.castLEEmb hnm).injective.ne h₂)
  | .mcx pos neg t hp hn =>
      .mcx (pos.map (Fin.castLEEmb hnm)) (neg.map (Fin.castLEEmb hnm)) (Fin.castLEEmb hnm t)
        (by simpa using hp) (by simpa using hn)

/-- Definitional expansion of `embedGate`. -/
theorem embedGate_def {n m : ℕ} (hnm : n ≤ m) (g : QuantumInformation.QuantumGateOp n) :
    embedGate hnm g =
      match g with
      | .cx c t h =>
          .cx (Fin.castLEEmb hnm c) (Fin.castLEEmb hnm t) ((Fin.castLEEmb hnm).injective.ne h)
      | .zeroCx c t h =>
          .zeroCx (Fin.castLEEmb hnm c) (Fin.castLEEmb hnm t)
            ((Fin.castLEEmb hnm).injective.ne h)
      | .toffoli c₁ c₂ t h₁ h₂ =>
          .toffoli (Fin.castLEEmb hnm c₁) (Fin.castLEEmb hnm c₂) (Fin.castLEEmb hnm t)
            ((Fin.castLEEmb hnm).injective.ne h₁) ((Fin.castLEEmb hnm).injective.ne h₂)
      | .mcx pos neg t hp hn =>
          .mcx (pos.map (Fin.castLEEmb hnm)) (neg.map (Fin.castLEEmb hnm)) (Fin.castLEEmb hnm t)
            (by simpa using hp) (by simpa using hn) := by cases g <;> rfl

/-- Stage 1 of the modulo-$d$ adder: `rcaCircuit k` embedded into `Fin (nQubits d k)`. -/
def modRCACircuit (d k : ℕ) : List (QuantumInformation.QuantumGateOp (nQubits d k)) :=
  (QuantumInformation.rcaCircuit k).map (embedGate (by rw [nQubits_def]; omega))

/-- Definitional expansion of `modRCACircuit`. -/
theorem modRCACircuit_def (d k : ℕ) :
    modRCACircuit d k =
      (QuantumInformation.rcaCircuit k).map (embedGate (by rw [nQubits_def]; omega)) := (rfl)

/-- Index bound for low-range check-if gates. -/
theorem checkIfLow_lt (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (t : Fin (min (2 ^ k) (2 * d - 1) - d)) : t.1 < checkIfQubitCount d k := by
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hd1' : 1 ≤ d := by omega
  have ht : t.1 < min (2 ^ k) (2 * d - 1) - d := t.isLt
  have hmin1 : min (2 ^ k) (2 * d - 1) ≤ 2 ^ k := Nat.min_le_left _ _
  have hmin2 : min (2 ^ k) (2 * d - 1) ≤ 2 * d - 1 := Nat.min_le_right _ _
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ']
  rw [checkIfQubitCount_def]; split_ifs <;> omega

/-- Index bound for high-range check-if gates. -/
theorem checkIfHigh_lt (d k : ℕ) (hgt : 2 ^ k < 2 * (d - 1))
    (t : Fin (2 * (d - 1) + 1 - 2 ^ k)) : (2 ^ k + t.1) - d < checkIfQubitCount d k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have ht : t.1 < 2 * (d - 1) + 1 - 2 ^ k := t.isLt
  rw [checkIfQubitCount_of_gt hgt]
  set P := 2 ^ k
  omega

/-- Single $\mathrm{C}_k X$ check-if gate comparing register $B$ against sum $i = d + m$. -/
@[expose] def checkIfLowGate (d k i : ℕ) (hlt : i - d < checkIfQubitCount d k) :
    QuantumInformation.QuantumGateOp (nQubits d k) :=
  .mcx ((Finset.univ.filter fun j : Fin k ↦ i.testBit j.1 = true).image (modB d k))
    ((Finset.univ.filter fun j : Fin k ↦ i.testBit j.1 = false).image (modB d k))
    (modCheckIf d k ⟨i - d, hlt⟩)
    (by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j _; exact modB_ne_modCheckIf d k j _)
    (by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j _; exact modB_ne_modCheckIf d k j _)

/-- Definitional expansion of `checkIfLowGate`. -/
theorem checkIfLowGate_def (d k i : ℕ) (hlt : i - d < checkIfQubitCount d k) :
    checkIfLowGate d k i hlt =
      .mcx ((Finset.univ.filter fun j : Fin k ↦ i.testBit j.1 = true).image (modB d k))
        ((Finset.univ.filter fun j : Fin k ↦ i.testBit j.1 = false).image (modB d k))
        (modCheckIf d k ⟨i - d, hlt⟩)
        (by
          simp only [Finset.mem_image, not_exists, not_and]
          intro j _; exact modB_ne_modCheckIf d k j _)
        (by
          simp only [Finset.mem_image, not_exists, not_and]
          intro j _; exact modB_ne_modCheckIf d k j _) := (rfl)

/-- Single $\mathrm{C}_{k+1} X$ check-if gate comparing register $B$ and top carry against
$i \ge 2^k$. -/
@[expose] def checkIfHighGate (d k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (hlt : i - d < checkIfQubitCount d k) :
    QuantumInformation.QuantumGateOp (nQubits d k) :=
  .mcx (insert (modCarry d k ⟨k - 1, Nat.sub_lt hk (by decide)⟩)
      ((Finset.univ.filter fun j : Fin k ↦ (i % 2 ^ k).testBit j.1 = true).image (modB d k)))
    ((Finset.univ.filter fun j : Fin k ↦ (i % 2 ^ k).testBit j.1 = false).image (modB d k))
    (modCheckIf d k ⟨i - d, hlt⟩)
    (by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨(modCarry_ne_modCheckIf d k _ _).symm, fun j _ ↦ modB_ne_modCheckIf d k j _⟩)
    (by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j _; exact modB_ne_modCheckIf d k j _)

/-- Definitional expansion of `checkIfHighGate`. -/
theorem checkIfHighGate_def (d k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hlt : i - d < checkIfQubitCount d k) :
    checkIfHighGate d k hk i hlt =
      .mcx (insert (modCarry d k ⟨k - 1, Nat.sub_lt hk (by decide)⟩)
          ((Finset.univ.filter fun j : Fin k ↦ (i % 2 ^ k).testBit j.1 = true).image (modB d k)))
        ((Finset.univ.filter fun j : Fin k ↦ (i % 2 ^ k).testBit j.1 = false).image (modB d k))
        (modCheckIf d k ⟨i - d, hlt⟩)
        (by
          simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
          exact ⟨(modCarry_ne_modCheckIf d k _ _).symm, fun j _ ↦ modB_ne_modCheckIf d k j _⟩)
        (by
          simp only [Finset.mem_image, not_exists, not_and]
          intro j _; exact modB_ne_modCheckIf d k j _) := (rfl)

/-- Low-range $\mathrm{C}_k X$ check-if gates for sums $i \in [d, \min(2^k - 1, 2d - 2)]$. -/
@[expose] def modCheckIfLowList (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d) :
    List (QuantumInformation.QuantumGateOp (nQubits d k)) :=
  (List.finRange (min (2 ^ k) (2 * d - 1) - d)).map fun t : Fin _ ↦
    checkIfLowGate d k (d + t.1)
      (by simpa only [Nat.add_sub_cancel_left] using checkIfLow_lt d k hk hd1 t)

/-- Definitional expansion of `modCheckIfLowList`. -/
theorem modCheckIfLowList_def (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d) :
    modCheckIfLowList d k hk hd1 =
      (List.finRange (min (2 ^ k) (2 * d - 1) - d)).map fun t : Fin _ ↦
        checkIfLowGate d k (d + t.1)
          (by simpa only [Nat.add_sub_cancel_left] using checkIfLow_lt d k hk hd1 t) := (rfl)

/-- High-range $\mathrm{C}_{k+1} X$ check-if gates for sums $i \in [2^k, 2(d - 1)]$. -/
@[expose] def modCheckIfHighList (d k : ℕ) (hk : 1 ≤ k) :
    List (QuantumInformation.QuantumGateOp (nQubits d k)) :=
  if hgt : 2 ^ k < 2 * (d - 1) then
    (List.finRange (2 * (d - 1) + 1 - 2 ^ k)).map fun t : Fin _ ↦
      checkIfHighGate d k hk (2 ^ k + t.1) (checkIfHigh_lt d k hgt t)
  else []

/-- Definitional expansion of `modCheckIfHighList`. -/
theorem modCheckIfHighList_def (d k : ℕ) (hk : 1 ≤ k) :
    modCheckIfHighList d k hk =
      if hgt : 2 ^ k < 2 * (d - 1) then
        (List.finRange (2 * (d - 1) + 1 - 2 ^ k)).map fun t : Fin _ ↦
          checkIfHighGate d k hk (2 ^ k + t.1) (checkIfHigh_lt d k hgt t)
      else [] := (rfl)

/-- Stage 2 of the modulo-$d$ adder: multi-controlled-$X$ check-if comparison gates. -/
@[expose] def modCheckIfCircuit (d k : ℕ) :
    List (QuantumInformation.QuantumGateOp (nQubits d k)) :=
  if h : 1 ≤ k ∧ 2 ^ (k - 1) < d then
    modCheckIfLowList d k h.1 h.2 ++ modCheckIfHighList d k h.1
  else []

/-- Definitional expansion of `modCheckIfCircuit` under $1 \le k$ and $2^{k-1} < d$. -/
theorem modCheckIfCircuit_def (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d) :
    modCheckIfCircuit d k = modCheckIfLowList d k hk hd1 ++ modCheckIfHighList d k hk := by
  rw [modCheckIfCircuit]; exact dite_eq_left ⟨hk, hd1⟩

/-- Index bound for Stage 3 conversion flag qubits. -/
theorem convFlag_lt (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (t : Fin (2 * (d - 1) + 1 - d)) (hne : ¬ (2 * (d - 1) = 2 ^ k ∧ d + t.1 = 2 ^ k)) :
    t.1 < checkIfQubitCount d k := by
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; have hd1' : 1 ≤ d := by omega
  have ht : t.1 < 2 * (d - 1) + 1 - d := t.isLt
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ']
  rw [checkIfQubitCount_def, h2]
  split_ifs with hle
  · have heq : 2 * (d - 1) = 2 * 2 ^ (k - 1) := by omega
    have hne' : d + t.1 ≠ 2 * 2 ^ (k - 1) :=
      fun e ↦ hne ⟨heq.trans h2.symm, e.trans h2.symm⟩
    omega
  · omega

/-- Flag qubit controlling the Stage 3 modular conversion gates for sum $i = d + t$. -/
def convFlagQubit (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (t : Fin (2 * (d - 1) + 1 - d)) : Fin (nQubits d k) :=
  if h : 2 * (d - 1) = 2 ^ k ∧ d + t.1 = 2 ^ k then
    modCarry d k ⟨k - 1, Nat.sub_lt hk (by decide)⟩
  else modCheckIf d k ⟨t.1, convFlag_lt d k hk hd1 t h⟩

/-- Definitional expansion of `convFlagQubit`. -/
theorem convFlagQubit_def (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (t : Fin (2 * (d - 1) + 1 - d)) :
    convFlagQubit d k hk hd1 t =
      if h : 2 * (d - 1) = 2 ^ k ∧ d + t.1 = 2 ^ k then
        modCarry d k ⟨k - 1, Nat.sub_lt hk (by decide)⟩
      else modCheckIf d k ⟨t.1, convFlag_lt d k hk hd1 t h⟩ := (rfl)

/-- Every Stage 3 conversion flag qubit is distinct from register $B$. -/
theorem convFlagQubit_ne_modB (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (t : Fin (2 * (d - 1) + 1 - d)) (j : Fin k) :
    convFlagQubit d k hk hd1 t ≠ modB d k j := by
  rw [convFlagQubit_def]; split_ifs
  · exact (modB_ne_modCarry d k j _).symm
  · exact (modB_ne_modCheckIf d k j _).symm

/-- Stage 3 $\mathrm{CX}$ conversion gate list for sum index $i = d + t$. -/
def convGatesForIndex (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (t : Fin (2 * (d - 1) + 1 - d)) :
    List (QuantumInformation.QuantumGateOp (nQubits d k)) :=
  let i := d + t.1; let flag := convFlagQubit d k hk hd1 t
  ((List.finRange k).filter fun j : Fin k ↦
    decide ((i % 2 ^ k).testBit j.1 ≠ (i % d).testBit j.1)).map
    fun j : Fin k ↦ .cx flag (modB d k j) (convFlagQubit_ne_modB d k hk hd1 t j)

/-- Definitional expansion of `convGatesForIndex`. -/
theorem convGatesForIndex_def (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (t : Fin (2 * (d - 1) + 1 - d)) :
    convGatesForIndex d k hk hd1 t =
      ((List.finRange k).filter fun j : Fin k ↦
        decide (((d + t.1) % 2 ^ k).testBit j.1 ≠ ((d + t.1) % d).testBit j.1)).map
        fun j : Fin k ↦
          .cx (convFlagQubit d k hk hd1 t) (modB d k j) (convFlagQubit_ne_modB d k hk hd1 t j) :=
  (rfl)

/-- Stage 3 of the modulo-$d$ adder: controlled-NOT conversion gates transforming register $B$
from $(a + b) \bmod 2^k$ to $(a + b) \bmod d$ for $i \in [d, 2(d - 1)]$. -/
def modConversionCircuit (d k : ℕ) : List (QuantumInformation.QuantumGateOp (nQubits d k)) :=
  if h : 1 ≤ k ∧ 2 ^ (k - 1) < d then
    (List.finRange (2 * (d - 1) + 1 - d)).flatMap (convGatesForIndex d k h.1 h.2)
  else []

/-- Definitional expansion of `modConversionCircuit` under $1 \le k$ and $2^{k-1} < d$. -/
theorem modConversionCircuit_def (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d) :
    modConversionCircuit d k =
      (List.finRange (2 * (d - 1) + 1 - d)).flatMap (convGatesForIndex d k hk hd1) := by
  rw [modConversionCircuit]; exact dite_eq_left ⟨hk, hd1⟩

/-- Full $k$-qubit modulo-$d$ adder quantum circuit composing `modRCACircuit`, `modCheckIfCircuit`,
and `modConversionCircuit`. -/
def moduloAdderCircuit (d k : ℕ) : List (QuantumInformation.QuantumGateOp (nQubits d k)) :=
  modRCACircuit d k ++ modCheckIfCircuit d k ++ modConversionCircuit d k

/-- Definitional expansion of `moduloAdderCircuit`. -/
theorem moduloAdderCircuit_def (d k : ℕ) :
    moduloAdderCircuit d k =
      modRCACircuit d k ++ modCheckIfCircuit d k ++ modConversionCircuit d k := (rfl)

/-- Initial computational basis bitstring of `moduloAdderCircuit d k` on $a, b \in \mathbb{N}$. -/
def moduloAdderInit (d k a b : ℕ) (q : Fin (nQubits d k)) : Bool :=
  if q.1 < k then a.testBit q.1 else if q.1 < 2 * k then b.testBit (q.1 - k) else false

/-- Definitional expansion of `moduloAdderInit`. -/
theorem moduloAdderInit_def (d k a b : ℕ) (q : Fin (nQubits d k)) :
    moduloAdderInit d k a b q =
      if q.1 < k then a.testBit q.1
      else if q.1 < 2 * k then b.testBit (q.1 - k) else false := (rfl)

/-- Evaluation of `moduloAdderInit` on register $A$. -/
@[simp] theorem moduloAdderInit_modA (d k a b : ℕ) (j : Fin k) :
    moduloAdderInit d k a b (modA d k j) = a.testBit j.1 := by
  simp [moduloAdderInit_def, modA_def, j.isLt]

/-- Evaluation of `moduloAdderInit` on register $B$. -/
@[simp] theorem moduloAdderInit_modB (d k a b : ℕ) (j : Fin k) :
    moduloAdderInit d k a b (modB d k j) = b.testBit j.1 := by
  have hj := j.isLt
  simp [moduloAdderInit_def, modB_def, show ¬ (k + j.1 < k) by omega, show k + j.1 < 2 * k by omega]

/-- Evaluation of `moduloAdderInit` on register $\mathrm{Carry}$. -/
@[simp] theorem moduloAdderInit_modCarry (d k a b : ℕ) (j : Fin k) :
    moduloAdderInit d k a b (modCarry d k j) = false := by
  have hj := j.isLt
  simp [moduloAdderInit_def, modCarry_def,
    show ¬ (2 * k + j.1 < k) by omega, show ¬ (2 * k + j.1 < 2 * k) by omega]

/-- Evaluation of `moduloAdderInit` on register $\mathrm{Check\ if}$. -/
@[simp] theorem moduloAdderInit_modCheckIf (d k a b : ℕ) (m : Fin (checkIfQubitCount d k)) :
    moduloAdderInit d k a b (modCheckIf d k m) = false := by
  simp [moduloAdderInit_def, modCheckIf_def,
    show ¬ (3 * k + m.1 < k) by omega, show ¬ (3 * k + m.1 < 2 * k) by omega]

/-- Output computational basis bitstring of `moduloAdderCircuit d k` on $a, b \in \mathbb{N}$. -/
def moduloAdderOut (d k a b : ℕ) (q : Fin (nQubits d k)) : Bool :=
  if q.1 < k then a.testBit q.1
  else if q.1 < 2 * k then ((a + b) % d).testBit (q.1 - k)
  else if q.1 < 3 * k then
    decide (2 ^ (q.1 - 2 * k + 1) ≤ a % 2 ^ (q.1 - 2 * k + 1) + b % 2 ^ (q.1 - 2 * k + 1))
  else decide (a + b = d + (q.1 - 3 * k))

/-- Definitional expansion of `moduloAdderOut`. -/
theorem moduloAdderOut_def (d k a b : ℕ) (q : Fin (nQubits d k)) :
    moduloAdderOut d k a b q =
      if q.1 < k then a.testBit q.1
      else if q.1 < 2 * k then ((a + b) % d).testBit (q.1 - k)
      else if q.1 < 3 * k then
        decide (2 ^ (q.1 - 2 * k + 1) ≤ a % 2 ^ (q.1 - 2 * k + 1) + b % 2 ^ (q.1 - 2 * k + 1))
      else decide (a + b = d + (q.1 - 3 * k)) := (rfl)

/-- Evaluation of `moduloAdderOut` on register $A$. -/
@[simp] theorem moduloAdderOut_modA (d k a b : ℕ) (j : Fin k) :
    moduloAdderOut d k a b (modA d k j) = a.testBit j.1 := by
  simp [moduloAdderOut_def, modA_def, j.isLt]

/-- Evaluation of `moduloAdderOut` on register $B$. -/
@[simp] theorem moduloAdderOut_modB (d k a b : ℕ) (j : Fin k) :
    moduloAdderOut d k a b (modB d k j) = ((a + b) % d).testBit j.1 := by
  have hj := j.isLt
  simp [moduloAdderOut_def, modB_def, show ¬ (k + j.1 < k) by omega, show k + j.1 < 2 * k by omega]

/-- Evaluation of `moduloAdderOut` on register $\mathrm{Carry}$. -/
@[simp] theorem moduloAdderOut_modCarry (d k a b : ℕ) (j : Fin k) :
    moduloAdderOut d k a b (modCarry d k j) =
      decide (2 ^ (j.1 + 1) ≤ a % 2 ^ (j.1 + 1) + b % 2 ^ (j.1 + 1)) := by
  have hj := j.isLt
  simp [moduloAdderOut_def, modCarry_def, show ¬ (2 * k + j.1 < k) by omega,
    show ¬ (2 * k + j.1 < 2 * k) by omega, show 2 * k + j.1 < 3 * k by omega]

/-- Evaluation of `moduloAdderOut` on register $\mathrm{Check\ if}$. -/
@[simp] theorem moduloAdderOut_modCheckIf (d k a b : ℕ) (m : Fin (checkIfQubitCount d k)) :
    moduloAdderOut d k a b (modCheckIf d k m) = decide (a + b = d + m.1) := by
  simp [moduloAdderOut_def, modCheckIf_def, show ¬ (3 * k + m.1 < k) by omega,
    show ¬ (3 * k + m.1 < 2 * k) by omega, show ¬ (3 * k + m.1 < 3 * k) by omega]

end ModuloAdderDefinitions

end Papers.arxiv_2206_03712
