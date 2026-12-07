# Formalization of `arXiv:2207.05309`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Filipe Chagas Ferraz, *Quantum Algorithm based on Quantum Fourier Transform for Register-by-Constant Addition* (`arXiv:2207.05309`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Quantum Algorithm based on Quantum Fourier Transform for Register-by-Constant Addition*
- **Author(s)**: Filipe Chagas Ferraz
- **Copyright**: Copyright © 2022 Filipe Chagas Ferraz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.05309 (`arXiv:2207.05309v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper presents a QFT-based quantum register-by-constant addition algorithm that maps an $N$-qubit big-endian register $|a\rangle$ to $|a + c \pmod{2^N}\rangle$ for any integer constant $c \in \mathbb{Z}$ using $U_+(c) = U_{\mathrm{QFT}}^\dagger \, U_{\phi(+)}(c) \, U_{\mathrm{QFT}}$, where $U_{\phi(+)}(c)$ consists of $N$ single-qubit phase gates $R_z(c\pi / 2^{N-t})$ between QFT and IQFT instead of the $N(N+1)/2$ two-qubit controlled-$R_l$ gates and second operand register required by Draper's register-by-register adder, and also presents the alternative representation of Draper's register-by-register adder using $N$ controlled-$U_{\phi(+)}(2^{j-1})$ gates applied in the Fourier basis (controlled by $a_j$ for $j = 1, \dots, N$).

All declarations live inside `namespace Papers.arxiv_2207_05309` and build directly on canonical `Mathlib` and `CslibFrontier` carriers:

- `Cslib.Quantum.qft` (`CslibFrontier.Foundations.Quantum.Fourier`) for $U_{\mathrm{QFT}}$ over `ZMod (2 ^ N)` (recalled 1:1 as `qftRegister`).
- `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, and `Cslib.Quantum.measure` (`CslibFrontier.Foundations.Quantum.Measurement`) for computational basis states and projective measurements.
- `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, and `Cslib.Quantum.unitaryEquiv` (`CslibFrontier.Computability.Circuit.Quantum.Basic`) for the $N$-qubit quantum circuit model.
- `Cslib.Quantum.Gate.controlled` (`CslibFrontier.Computability.Circuit.Quantum.PhaseGates`) and `Cslib.Quantum.onSecond` (`CslibFrontier.Foundations.Quantum.Register`) for Draper's two-register controlled-$R_l$ circuit.
- `Cslib.BitString.equivFin` (`CslibFrontier.Foundations.Data.BitString.Basic`) and `ZMod.finEquiv` (`Mathlib.Data.ZMod.Basic`) for the big-endian register encoding.
- `Matrix.kronecker` (`Mathlib.LinearAlgebra.Matrix.Kronecker`) and `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`) for the inductive tensor product and $O(N^2)$ operation complexity.

## Modules

- [`Papers/arxiv_2207_05309/Defs.lean`](Papers/arxiv_2207_05309/Defs.lean): `qftOmega` ($\omega = e^{2\pi i / 2^N}$) and $2^N$-periodicity, single-qubit gates `rzMatrix`/`rzGate` ($R_z(\theta)$) and `rGate` ($R_l$), big-endian register equivalences `boolProdFinEquiv`/`bigEndianEquiv`/`bigEndianZModEquiv`/`bigEndianAdd`, QFT operators `qftRegister`/`qftQubits`, and Fourier states `fourierState` ($|\phi(x)\rangle$).
- [`Papers/arxiv_2207_05309/KroneckerEquiv.lean`](Papers/arxiv_2207_05309/KroneckerEquiv.lean): inductive Kronecker product `kroneckerFin`/`kroneckerRz`, diagonal matrix `fourierAddDiag`, Algorithm 1's $N$-gate circuit `fourierAdderCircuit`, and the Section 4.2 inductive proof of their exact equivalence.
- [`Papers/arxiv_2207_05309/AdderCorrectness.lean`](Papers/arxiv_2207_05309/AdderCorrectness.lean): register-by-constant adder correctness on `ZMod (2 ^ N)` and `Qubits N` (basis states, superpositions, measurements, and group laws), Draper's register-by-register adder and its $N(N+1)/2$ controlled-$R_l$ circuit, the Section 5 alternative representation via $N$ controlled-$U_{\phi(+)}(2^{j-1})$ gates in the Fourier basis, gate-count and $O(N^2)$ complexity bounds, and concrete non-degenerate witnesses.

## Paper Correspondence (`main.tex`)

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2207_05309` |
| :--- | :--- |
| Sec. 2, Eq. (1) (L76–78): Draper mapping $\lvert a, b\rangle \mapsto \lvert a, b+a \pmod{2^N}\rangle$ | `draperAdderZMod`, `unitaryEquiv_draperAdderZMod_ket`, `draperAdder`, `unitaryEquiv_draperAdder_ket` |
| Sec. 2, Eq. (2) (L83–95): Draper linearity on tensor superpositions | `unitaryEquiv_draperAdderZMod_tensor_superposition`, `unitaryEquiv_draperAdder_tensor_superposition` |
| Sec. 2, Eq. (3) & L105 (L105–112): $R_l$ gate & $N(N+1)/2$ controlled-$R_l$ ops | `rGate`, `rGate_apply`, `draperControlledPhaseCircuit`, `draperControlledPhaseCircuit_length`, `draperControlledPhaseCircuit_arity` |
| Sec. 3, L131: big-endian register $\lvert a_N,\dots,a_1\rangle$, $a = \sum_{k=1}^N 2^{k-1} a_k$ | `bigEndianEquiv`, `val_bigEndianEquiv_eq_sum`, `bigEndianZModEquiv`, `bigEndianAdd` |
| Sec. 3, Algorithm 1 (`alg:reg-by-const-adder`, L133–145) & Eq. (4) (L150–156) | `fourierAdderCircuit`, `regByConstAdder`, `regByConstAdderZMod` |
| Sec. 3, Eq. (5) (`eq:uphiplus1`, L161–175) & Eq. (6) (L177–183): $U_{\phi(+)}(c)$ & $R_z(\theta)$ | `rzMatrix`, `rzGate`, `kroneckerFin`, `kroneckerRz` |
| Sec. 3, Eq. (7) (L188–195): superposition action of $U_+(c)$ | `unitaryEquiv_regByConstAdderZMod_superposition`, `unitaryEquiv_regByConstAdder_superposition` |
| Sec. 3, L198–200: $T(N) = N^2 + 2N = O(N^2)$ and $N$ vs. $N(N+1)/2$ gates | `qftGateCount`, `regByConstTotalGateCount`, `regByConstTotalGateCount_eq`, `regByConstTotalGateCount_isBigO`, `fourierAdderCircuit_length`, `fourierAdderCircuit_length_le_draper`, `fourierAdderCircuit_length_lt_draper` |
| Sec. 4, Eqs. (8)–(11) (`eq:state1`–`eq:iqftop`, L207–261): $\lvert a\rangle$, $U_{\mathrm{QFT}}$, $\lvert \phi(a)\rangle$, $U_{\mathrm{QFT}}^\dagger$ | `qftOmega`, `qftRegister`, `qftRegister_apply_eq_qftOmega`, `fourierState`, `unitaryEquiv_qftRegister_ket`, `unitaryEquiv_qftRegister_inv_fourierState_val` |
| Sec. 4, Eqs. (12)–(14) (`eq:iqftop2`, `eq:uphiplus2`, L269–312): diagonal $U_{\phi(+)}(c)$ & non-overflowing addition | `fourierAddDiag`, `fourierAddDiag_apply`, `unitaryEquiv_fourierAddDiag_fourierState`, `unitaryEquiv_regByConstAdderZMod_ket_of_lt` |
| Sec. 4.1, Eq. (15) (`eq:iqftopmod`) & Eq. (16) (L314–336): periodicity & modular addition | `qftOmega_zpow_add_mul_two_pow`, `qftOmega_zpow_emod`, `fourierState_emod`, `unitaryEquiv_qftRegister_inv_fourierState`, `unitaryEquiv_regByConstAdderZMod_ket`, `unitaryEquiv_regByConstAdderZMod_ket_nat`, `unitaryEquiv_regByConstAdder_ket` |
| Sec. 4.2, `eq:prop`, `eq:step1`–`eq:step3` (L338–520): equivalence of Eqs. (5) and (13) | `rzMatrix_phase_eq_qftOmega`, `kroneckerRz_one`, `kroneckerRz_two`, `kroneckerRz_succ_step`, `kroneckerRz_eq_diagonal`, `kroneckerRz_int_eq_fourierAddDiag`, `fourierAdderCircuit_matrix_eq_kroneckerRz`, `fourierAdderCircuit_matrix_eq_fourierAddDiag` |
| Sec. 5 (revised arXiv manuscript): Draper's adder via $N$ controlled-$U_{\phi(+)}(2^{j-1})$ gates in the Fourier basis | `controlledGate`, `fourierAddGate`, `placedControlledUPhi`, `draperControlledUPhiCircuit`, `draperControlledUPhiCircuit_length`, `draperControlledUPhiCircuit_arity`, `draperControlledUPhiCircuit_matrix_eq_draperControlledPhaseCircuit`, `draperAdderViaUPhi`, `draperAdderViaUPhi_eq_draperAdder`, `unitaryEquiv_draperAdderViaUPhi_ket`, `unitaryEquiv_draperAdderViaUPhi_tensor_superposition`, `controlledUPhiZMod`, `unitaryEquiv_controlledUPhiZMod_fourierState`, `prod_controlledUPhiZMod_eq_draperPhaseZMod` |
| Non-degenerate witnesses | `witness_regByConstAdder_wraparound`, `witness_regByConstAdder_negative`, `witness_draperAdder_wraparound`, `witness_draperAdderViaUPhi` |

## Formalization Notes

- In `main.tex` Section 2, Eq. (2) (lines 81–93), the coefficient on $\lvert y_k\rangle$ is written $\beta_j$ rather than $\beta_k$; the formalized tensor-superposition theorems (`unitaryEquiv_draperAdderZMod_tensor_superposition`, `unitaryEquiv_draperAdder_tensor_superposition`, and `unitaryEquiv_draperAdderViaUPhi_tensor_superposition`) use $\beta_k$ for the $k$-th summand of the second register.
- The Section 5 representation of Draper's adder via $N$ controlled-$U_{\phi(+)}(2^{j-1})$ gates applied in the Fourier basis (controlled by $a_j$ for $j = 1, \dots, N$) is formalized in `Papers/arxiv_2207_05309/AdderCorrectness.lean` (`draperControlledUPhiCircuit`, `draperAdderViaUPhi`, and `controlledUPhiZMod`) and proved equal to `draperAdder`. The locally staged `.source/main.tex` covers Sections 1–4 through line 524, while the later arXiv revision adds Section 5.

## Verification

Verified with:

```bash
lake build
lake exe module-system Papers.arxiv_2207_05309.Defs Papers.arxiv_2207_05309.KroneckerEquiv Papers.arxiv_2207_05309.AdderCorrectness
lake exe axioms --module Papers.arxiv_2207_05309.AdderCorrectness
lake exe runLinter --no-build Papers.arxiv_2207_05309.Defs Papers.arxiv_2207_05309.KroneckerEquiv Papers.arxiv_2207_05309.AdderCorrectness
```
