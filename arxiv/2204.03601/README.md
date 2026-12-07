# Formalization of *Entanglement entropy and negativity in the Ising model with defects* (`arXiv:2204.03601v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Entanglement entropy and negativity in the Ising model with defects*
- **Author(s)**: David Rogerson, Frank Pollmann, Ananda Roy
- **Copyright**: Copyright © 2022 David Rogerson, Frank Pollmann, Ananda Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03601 (`arXiv:2204.03601v3`); DOI: https://doi.org/10.1007/JHEP06(2022)165; JHEP 06 (2022) 165
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes the analytical definitions, algebraic identities, symmetries, spectral/entropy reductions, special-function properties, conformal scaling asymptotics, and Matrix Product State (MPS) compression theorems of `arXiv:2204.03601v3` inside `namespace Papers.arxiv_2204_03601`, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or unproven conjectures.

- **Exact finite-dimensional spin-1/2 and fermionic operator algebra**: proved directly on `Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ` and `Matrix.IsHermitian` / `Matrix.gibbsDensity` / `Matrix.vonNeumannEntropy` together with the bipartite `partialTransposeRight`, `negativity`, and `logNegativity` operators inside `namespace Papers.arxiv_2204_03601`.
- **Conformal scaling and special-function analysis**: Casimir ground-state energy amplitudes, the Klich–Roy zero-mode contribution $\Delta S(x)$, the Eisler–Peschel effective central charge $c_{\mathrm{eff}}(s)$, chord-length asymptotics, and thermodynamic limits are formalized on `ℝ` and `ℂ` via `TauCeti.Polylog.polylog` and Mathlib integration/differentiation libraries. Cited external CFT/free-fermion derivations (such as the $1/L$ ground-state energy expansion in Eq. (2.2) and the conformal scaling ansätze in Eqs. (3.1)–(3.4) and (4.1)–(4.2)) are formalized as standalone scaling definitions with proved identities, special-function properties, and limits rather than derived as $L \to \infty$ lattice ground-state limits from the spin Hamiltonians.
- **Matrix Product State compression**: canonical forms, inductive chain contractions, boundary isometries, tripartite compression of reduced density matrices and partial transposes, empty-gap Rényi-1/2 reduction, and an explicit six-qubit entangled MPS witness are proved without approximation.
- **Empirical / numerical DMRG boundary**: numerical DMRG calculations and empirical curve fits appearing in plots (`22-02-11_*.tikz`, `22-02-14_*.tikz`, `22-02-17_*.tikz`) are outside the scope of exact formal proof and are not modeled numerically.
- **Minor preprint typos**: three minor typographical/normalization discrepancies in Eqs. (2.6), (2.7), and (3.8) of `arXiv:2204.03601v3` are documented with verified counterexample witnesses and corrected statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Key Contents |
| :--- | :--- | :--- |
| [`PauliAndMajorana.lean`](Papers/arxiv_2204_03601/PauliAndMajorana.lean) | Sec. 2 (Eqs. (2.1), (2.4)–(2.8)), App. A | Single-qubit `pauliX`/`pauliY`/`pauliZ`, multi-qubit `tensorSite`, `IsMajoranaFamily`, canonical $2^m \times 2^m$ Jordan–Wigner `majoranaMatrix` |
| [`PartialTranspose.lean`](Papers/arxiv_2204_03601/PartialTranspose.lean) | Background (Secs. 1, 4, App. A) | Upstream recall of `PaperLib.Matrix.partialTransposeRight`/`partialTransposeLeft`, linear equivalences, trace, Kronecker bimodule, hermiticity, and partial-trace identities |
| [`BipartiteNegativity.lean`](Papers/arxiv_2204_03601/BipartiteNegativity.lean) | Background (Secs. 1, 4, App. A) | Isometric trace-norm invariance, `negativity`, `logNegativity`, `renyiEntropy`, `renyiHalfEntropy`, Peres–Horodecki PPT criterion, local isometric invariance, pure-state Rényi-1/2 identity, two-qubit witnesses |
| [`SpinChain.lean`](Papers/arxiv_2204_03601/SpinChain.lean) | Sec. 2, Eqs. (2.1), (2.4), prose below Eq. (2.3) | Spin-1/2 Pauli operators, `tfimOpen`, `energyDefectHamiltonian`, `dualityDefectHamiltonian`, $\mathbb{Z}_2$ `parityOp`, `halfChainSpinFlip` duality $b_\epsilon \leftrightarrow -b_\epsilon$, Gibbs free energy and entropy invariance |
| [`ChainFactorization.lean`](Papers/arxiv_2204_03601/ChainFactorization.lean) | Sec. 2 (below Eq. (2.1)), Footnote 2 | Decoupled subchain equivalence `siteSplitEquiv`/`spinSplitEquiv` at $b_\epsilon = 0$, Gibbs tensor factorization, `xRot2`/`xRotSite` unitary equivalence to `dualityDefectHamiltonianOA`, `zRot2`/`zRotSite` identities |
| [`MajoranaZeroModes.lean`](Papers/arxiv_2204_03601/MajoranaZeroModes.lean) | Sec. 2, Eqs. (2.5)–(2.8), Fig. 2 | Jordan–Wigner Majorana operators `jwGamma`, quadratic spin–Majorana identities, fermionic defect Hamiltonians, `localizedZeroMode`, `delocalizedZeroMode`, Clifford/commutation relations, Eq. (2.6)/(2.7) typo witnesses |
| [`DiracZeroMode.lean`](Papers/arxiv_2204_03601/DiracZeroMode.lean) | Sec. 2, Eqs. (2.7)–(2.8), Fig. 2 | Normalized complex `diracZeroMode`, canonical anticommutation relations (`diracZeroMode_car`), parity-eigenspace isomorphism `dualityDefectParityEigenspaceEquiv`, $L = 2$ non-degenerate zero-mode witness |
| [`ScalingAndCentralCharge.lean`](Papers/arxiv_2204_03601/ScalingAndCentralCharge.lean) | Secs. 2–4, Eqs. (2.2)–(2.3), Footnote 1, Eqs. (3.1), (3.6)–(3.9) | `casimirF`, `openCasimirAmplitude`, `periodicCasimirAmplitude` (Kramers–Wannier symmetry), `klichRoyDeltaS` (integrability, exact evaluations, quadratic bound/limit), `ceff` (continuity, strict convexity, strict monotonicity, range $[0, 1/2]$), `chordLength`, Eq. (3.8) factor-of-3 witness |
| [`EntanglementScaling.lean`](Papers/arxiv_2204_03601/EntanglementScaling.lean) | Secs. 1–4, Eqs. (3.1)–(3.9), (4.1)–(4.2) | Pure-state left/right entropy equality, Rényi-1/2 reduction, `bipartiteAcrossBond` eigenstate/general-state and Gibbs negativity/entropy symmetries, conformal block/symmetric/interface scaling laws, `continuous_klichRoyDeltaS`, thermodynamic limits |
| [`MatrixProductStates.lean`](Papers/arxiv_2204_03601/MatrixProductStates.lean) | App. A | `IsLeftCanonical`/`IsRightCanonical`/`IsSchmidtCanonical`, `mpsChainProd` contraction theorems, `mpsLeftIsometry`/`mpsRightIsometry`, tripartite compression (`compressedReducedDensity`, `compressedPartialTranspose`), empty-gap reduction, six-qubit witness |

## Building

Run from the repository root:

```bash
lake build
```

## Formalization Notes

This section records typographical, normalization, and convention details identified during formalization of David Rogerson, Frank Pollmann, and Ananda Roy, *"Entanglement entropy and negativity in the Ising model with defects"* (`arXiv:2204.03601v3`, JHEP 06 (2022) 165). Each discrepancy entry cites the compiled source in `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`), provides an exact Lean counterexample witness on the paper's spin-1/2 or real carriers, and states the corresponding corrected expression verified in this formalization.

### 1. Overall $1/2$ Prefactor and Repeated Index in Eq. (2.6)

- **Source location**: `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`), Section 2, Eq. (2.6) (unlabelled display equation on lines 133–135):
  $$H_\sigma^f = \frac{i}{2}\sum_{\substack{i=1\\i\neq j}}^{L-1}\gamma_{2i}\gamma_{2i+1} + \frac{i}{2}\sum_{\substack{i=1\\i\neq j+1}}^{L}\gamma_{2j-1}\gamma_{2j} + \frac{ib_\sigma}{2}\gamma_{2j}\gamma_{2j+2}.$$
- **Discrepancy**:
  1. The printed formula carries an overall factor of $1/2$ compared to the spin Hamiltonian $H_\sigma$ in Eq. (2.4) (`dualityDefectHamiltonian`), whereas under the Jordan–Wigner conventions in Eq. (2.5) (lines 129–131) one has $-\sigma_i^z = i \gamma_{2i-1}\gamma_{2i}$, $-\sigma_i^x \sigma_{i+1}^x = i \gamma_{2i}\gamma_{2i+1}$, and $-\sigma_j^x \sigma_{j+1}^y = i \gamma_{2j}\gamma_{2j+2}$ without a factor of $1/2$ (cf. Eq. (2.7), whose commutation relations $[\gamma_{2j+1}, H_\sigma^f] = 0$ hold for any nonzero overall scale, while matching the energy spectrum and gap of Eq. (2.4) requires omitting the $1/2$).
  2. The transverse-field sum in Eq. (2.6) prints the fixed defect index $j$ inside $\sum_{i \neq j+1}^L \gamma_{2j-1}\gamma_{2j}$ in place of the summation index $i$ ($\sum_{i \neq j+1}^L \gamma_{2i-1}\gamma_{2i}$).
- **Lean counterexample witnesses** (`Papers.arxiv_2204_03601` in [`MajoranaZeroModes.lean`](Papers/arxiv_2204_03601/MajoranaZeroModes.lean)):
  - `dualityDefectHamiltonian_ne_dualityDefectMajoranaHalf`: for $L = 2$, $j = 0$, $b_\sigma = 0$, the spin Hamiltonian `dualityDefectHamiltonian 2 j 0` does not equal the $1/2$-scaled fermionic expression `dualityDefectMajoranaHalf 2 j 0` (which equals $\frac{1}{2} H_\sigma$).
  - `dualityDefectMajoranaLiteral_three_not_commute`: for $L = 3$, $j = 0$, $b_\sigma = 1$, repeating the defect index $j$ in the transverse-field sum (`dualityDefectMajoranaLiteral 3 j 1`) produces an operator that fails to commute with the delocalized zero mode `delocalizedZeroMode 3 j 1`.
- **Corrected statement**: `dualityDefectMajorana` omits the overall factor $1/2$ and sums $\gamma_{2i-1}\gamma_{2i}$ over $i \neq j + 1$, matching Eq. (2.4) identically (`dualityDefectHamiltonian_eq_dualityDefectMajorana`) and commuting with both `localizedZeroMode` and `delocalizedZeroMode` (`commute_localizedZeroMode_dualityDefectHamiltonian`, `commute_delocalizedZeroMode_dualityDefectHamiltonian`).

### 2. Repeated Index in the $\mathbb{Z}_2$ Parity Charge of Eq. (2.7)

- **Source location**: `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`), Section 2, Eq. (2.7) (lines 137–140):
  $$[\gamma_{2j+1}, H_\sigma^f] = 0, \quad \{\gamma_{2j+1}, Q\} = 0, \quad Q = \prod_{i=1}^L (-i \gamma_{2j-1}\gamma_{2j}).$$
- **Discrepancy**: Eq. (2.7) prints the fixed defect index $j$ inside the product over $i = 1, \dots, L$ instead of the running site index $i$. Since $-i\gamma_{2j-1}\gamma_{2j} = \sigma_j^z$, an even chain length $L$ makes the literal product $Q_{\mathrm{lit}} = (\sigma_j^z)^L = I$, which commutes rather than anticommutes with the localized Majorana zero mode $\gamma_{2j+1}$.
- **Lean counterexample witness** (`Papers.arxiv_2204_03601` in [`MajoranaZeroModes.lean`](Papers/arxiv_2204_03601/MajoranaZeroModes.lean)):
  - `jwParityChargeLiteral_two_commutes`: for $L = 2$ and $j = 0$, `jwParityChargeLiteral 2 j = 1` and fails to anticommute with `localizedZeroMode 2 j`.
- **Corrected statement**: Replacing $j$ with $i$ in the product gives `jwParityCharge`, which equals the global spin-flip parity operator `parityOp` (`jwParityCharge_eq_parityOp`) and anticommutes with all Jordan–Wigner Majorana operators (`jwGamma_anticomm_jwParityCharge`) as well as both zero modes (`localizedZeroMode_anticomm_jwParityCharge`, `delocalizedZeroMode_anticomm_jwParityCharge`).

### 3. Missing Overall Factor of $3$ in Eq. (3.8)

- **Source location**: `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`), Section 3.2.2, Eq. (3.8) (lines 229–232, with defining text on line 233):
  $$c_{\mathrm{eff}}(s) = \frac{s}{6} - \frac{1}{6} - \frac{1}{\pi^2}\Big[(s+1)\ln(s+1)\ln s + (s-1)\mathrm{Li}_2(1-s) + (s+1)\mathrm{Li}_2(-s)\Big].$$
- **Discrepancy**: Compared with the Eisler–Peschel / Brehm–Brunner interface effective central charge for the Ising chain (which ranges from $0$ at $s = 0$ to the Ising central charge $c = 1/2$ at full transmission $s = 1$, as confirmed by the paper's text on lines 233 and 267 and the plot in `22-02-17_sigmas.tikz`), Eq. (3.8) omits an overall factor of $3$. Evaluating the literal expression at $s = 1$ yields $1/6$ instead of $1/2$ ($(1/6 - 1/6) - (2 \cdot (-\pi^2/12))/\pi^2 = 1/6$).
- **Lean counterexample witnesses** (`Papers.arxiv_2204_03601` in [`ScalingAndCentralCharge.lean`](Papers/arxiv_2204_03601/ScalingAndCentralCharge.lean)):
  - `ceffLiteral_one_eq`: `ceffLiteral 1 = 1 / 6`.
  - `ceffLiteral_one_ne_half`: `ceffLiteral 1 ≠ 1 / 2`.
- **Corrected statement**: `ceff s = 3 * ceffLiteral s` satisfies `ceff_zero : ceff 0 = 0`, `ceff_one : ceff 1 = 1 / 2`, strict monotonicity and strict convexity on $[0, 1]$, and exact range $[0, 1/2]$ (`ceff_mem_Icc`).

### 4. Local Unitary Rotation in Footnote 2 (`xRotSite` and `dualityDefectHamiltonianOA`)

- **Source location**: `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`), Section 2, Eq. (2.4) and Footnote 2 (lines 124–128).
- **Convention note**: In the paper's spin basis ($-\sigma_i^x\sigma_{i+1}^x$ couplings and $-\sigma_i^z$ transverse field), conjugating site $j+1$ by the local $\pi/2$ $x$-rotation $U_{x,j+1} = \exp(-i\frac{\pi}{4}\sigma_{j+1}^x)$ (`xRotSite L (bondRight j)`) leaves $\sigma_{j+1}^x$—and hence all bulk bonds $-\sigma_i^x\sigma_{i+1}^x$ for $i \neq j$—unchanged, while mapping $\sigma_{j+1}^y \mapsto \sigma_{j+1}^z$. This transforms `dualityDefectHamiltonian` into `dualityDefectHamiltonianOA` (`xRotSite_conj_dualityDefectHamiltonian`), carrying the defect bond $-b_\sigma \sigma_j^x \sigma_{j+1}^z$ and missing transverse field on site $j+1$, which matches the Oshikawa–Affleck duality defect Hamiltonian up to a global spin-axis convention. For comparison, `ChainFactorization.lean` also retains the local $\pi/2$ $z$-rotation `zRotSite`, whose conjugation maps $\sigma_{j+1}^y \mapsto \sigma_{j+1}^x$ while mutating any adjacent $(j+1, j+2)$ bond to $+\sigma_{j+1}^y \sigma_{j+2}^x$ (`zRotSite_conj_dualityDefectHamiltonian`).

### 5. Spin-Chain Entanglement Symmetries and Finite-Block MPS Compression

- **Source location**: `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`), Sections 2–4, and `Appendix.tex` (lines 1–68).
- **Scope note**:
  - The unitary defect-bond entanglement symmetries across bond $j$ in [`EntanglementScaling.lean`](Papers/arxiv_2204_03601/EntanglementScaling.lean) are proved both for arbitrary spin-chain states and Hamiltonian eigenstates (`energyDefectHamiltonian_neg_mulVec_halfChainSpinFlip`, `dualityDefectHamiltonianOA_mulVec_xRotSite`, `logNegativity_bipartiteAcrossBond_halfChainSpinFlip_conj`, `vonNeumannEntropy_leftHalf_bipartiteAcrossBond_halfChainSpinFlip_conj`, `logNegativity_bipartiteAcrossBond_xRotSite_conj`, `vonNeumannEntropy_leftHalf_bipartiteAcrossBond_xRotSite_conj`, covering zero-temperature ground states) and for finite-temperature Gibbs density matrices.
  - The lossless MPS transfer-matrix compression in [`MatrixProductStates.lean`](Papers/arxiv_2204_03601/MatrixProductStates.lean) is formalized for arbitrary finite outer-block dimensions (`ιL`, `ιR`, instantiated on finite blocks via `mpsLeftIsometry` and `mpsRightIsometry`), yielding $\chi_1 \chi_2 \times \chi_1 \chi_2$ bond-compressed reduced density and partial-transpose operators independent of the outer block sizes (`Appendix.tex:43–68`).

