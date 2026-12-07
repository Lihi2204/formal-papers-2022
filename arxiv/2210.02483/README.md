# No Invariant Perfect Qubit Codes (`arXiv:2210.02483v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *No invariant perfect qubit codes*
- **Author(s)**: Refik Mansuroglu, Hanno Sahlmann
- **Copyright**: Copyright © 2022 Refik Mansuroglu, Hanno Sahlmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02483 (`arXiv:2210.02483v2`); DOI: https://doi.org/10.1007/JHEP02(2023)062; JHEP 02 (2023) 62
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of Refik Mansuroglu and Hanno Sahlmann, *"No invariant perfect qubit codes"* (`arXiv:2210.02483v2`, JHEP 02 (2023) 62).

All definitions, propositions, lemmas, theorems, corollaries, examples, and both independent 4-valent no-go proofs in the compiled source (`arXiv:2210.02483`) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems or open-conjecture hypotheses.

Two minor arithmetic/combinatorial discrepancies in non-blocking auxiliary material (the illustrative pair count in Remark B.7 and rows 2 and 5 of the evaluated matrix product in eq. (E.22)) are formally verified and documented in `## Formalization Notes` below; neither affects any lemma, theorem, or corollary in the paper.

## Formalization Notes

1. **Admissible Five-Valent Spin-1 Bridge Pairs (`Chapters/master_eq.tex:32-43`, Remark B.7, `arXiv:2210.02483v2`)**:
   Illustrating how the Master Equation generalizes to higher odd valence, Remark B.7 (, eq. (B.20)) considers a 5-valent invariant tensor with all five external spins equal to `j = 1`, listing intermediate spin pairs `(j, k) ∈ {(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}` and stating that there are seven bridge coefficients. At the central trivalent vertex coupling spin `j`, external leg `1`, and spin `k`, the `SU(2)` Clebsch–Gordan selection rule (`|j - k| ≤ 1 ≤ j + k`) excludes `(j, k) = (0, 2)` just as it excludes `(2, 0)`, leaving **six** admissible bridge-state pairs `{(0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}`, matching the dimension `∫_{SU(2)} χ₁(g)⁵ dg = 6` of the `SU(2)`-invariant subspace of `(spin 1)^{⊗ 5}`. In [`BridgeStates.lean`](Papers/arxiv_2210_02483/BridgeStates.lean), `Papers.arxiv_2210_02483.not_mem_fiveValentSpinOnePairs_zero_two` proves `(0, 2) ∉ fiveValentSpinOnePairs`, `Papers.arxiv_2210_02483.fiveValentSpinOnePairs_eq` and `Papers.arxiv_2210_02483.card_fiveValentSpinOnePairs` establish the exact 6-element enumeration, and `Papers.arxiv_2210_02483.integral_character_symPower_two_pow_five` confirms `∫ g : SU2, ((symPower 2).character g) ^ 5 ∂haarProb SU2 = 6` on `TauCeti.SU2`. Remark B.7 is purely illustrative and has no downstream impact.

2. **Second Six-Valent Repartition Matrix Product (`Chapters/no_6v.tex:97-149`, eq. (E.22), `arXiv:2210.02483v2`)**:
   In the ordered 5-state six-qubit bridge basis `((1, 3/2, 1), (1, 1/2, 1), (1, 1/2, 0), (0, 1/2, 1), (0, 1/2, 0))` (1-based Rows 1–5 corresponding to 0-based `Fin 5` indices `0..4` under `sixBridgeEquiv`), Appendix E displays the evaluated matrix product `S * P* * S` (RHS at lines 134–148) with Row 2 (index `1`) as `(4/9, -1/6, -1, 0, 0)` and Row 5 (index `4`) as `(0, 0, 0, -3/4, -1/2)` (matching Rows 2 and 5 of `S * P*` before right-multiplying by `S`), whereas the true matrix product `S * P* * S` has Row 2 equal to `(4/9, 5/6, -1/3, 0, 0)` and Row 5 equal to `(0, 0, 0, 3/4, 1/2)`. Rows 1, 3, and 4 (indices `0`, `2`, and `3`) match identically; in particular, Row 4 is `(0, 0, 0, -1/2, 1)` in both. In [`NoSixValent.lean`](Papers/arxiv_2210_02483/NoSixValent.lean), `Papers.arxiv_2210_02483.repartMatrix_swap25_sixBridge`, `Papers.arxiv_2210_02483.repartMatrix_swap35_sixBridge`, and `Papers.arxiv_2210_02483.repartMatrix_swap23_sixBridge` compute the exact matrices, and `Papers.arxiv_2210_02483.noSixValent_second_repart_matrix_ne_paperRHS` verifies the discrepancy at entries `(1, 1)` (`5/6 ≠ -1/6`) and `(4, 3)` (`3/4 ≠ -3/4`) while confirming exact agreement across Row 4. The final contradiction (`0 = c̃̃_{(0, 1/2, 1)} = c_{(0, 1/2, 0)}`, forcing `λ = 0`) uses only Row 4, so Theorem 5.1 (`theo:no_6v`) and Corollary 5.2 hold without modification.

## Mathematical Content & Upstream Foundation

The formalization builds directly on canonical `SU(2)` representation theory from `TauCeti` (`TauCeti.SU2`, symmetric powers `symPower`, irreducibility, Schur's lemma, and Haar integration) and `PaperLib.RepresentationTheory.SU2` (`FrobeniusSchur`, `ClebschGordan`, `RotationDescent`), together with a paper-independent quantum information prerequisite added alongside this work:

- **`PaperLib.InformationTheory.QuantumEntropy.ScottBound`**: formalizes multipartite subsystem marginals (`Matrix.subsetMarginal`), single-site conditional-expectation projections (`Matrix.siteTraceProj`), Rains shadow positivity (`Matrix.rainsShadow_nonneg`), and **Scott's even-valence bound** (`Matrix.scottBound_even` and `Matrix.scottBound_even_of_isPerfectTensor`: `n ≤ 2 * (d ^ 2 - 1)` for uniform local dimension `d ≥ 2`), verified with qubit Bell (`d = 2, n = 2`) and qutrit MDS (`d = 3, n = 4`) non-vacuity witnesses.

Inside `Papers/arxiv_2210_02483/` (all declarations in `namespace Papers.arxiv_2210_02483`), the main results proved are:

- **Spin-label constraints (Section 3)**: `SU(2)`-equivariant bipartition operators map irreducible spin-`j` sectors to spin-`j` sectors with uniform squared scale `|μ_j|² = λ(A)` (`intertwinerOfTensor_eq_smul_on_irreducible`); all spins are equal in even valence (`spin_eq_of_even_valence`); odd-valence spins obey `∑_{i < k} j_i ≤ ∑_{i ≥ k} j_i` when sorted descending (`exists_sorted_spins_le_of_odd_valence`, `sorted_sum_spin_le_iff`); every qubit invariant tensor has even valence (`even_of_isInvariantTensor_qubits`), and every even-valence invariant perfect tensor with at least one qubit leg has all qubit legs (`all_qubits_of_even_valence_exists_qubit`).
- **4-valent no-go theorem (Theorem 3.5, Proofs I & II)**: formalized both via irreducible spin-`1`/spin-`0` decomposition and complex-plane phase walks (`NoFourValentIrred.lean`: `eq_zero_of_isInvariantPerfectTensor_four_stdSpinHalf`, `eq_zero_of_isInvariantPerfectTensor_four_qubits_irred`) and independently via 4-qubit bridge-state repartitions `P*` and `P_{3,4} P* P_{3,4}` (`NoFourValent.lean`: `eq_zero_of_isInvariantPerfectTensor_four_proofII`, `eq_zero_of_isInvariantPerfectTensor_four_proofII_irred`).
- **Penrose binor calculus, bridge states & Master Equation (Section 4 & Appendix B–C)**: symmetrizer projectors, Clebsch–Gordan projector resolution, spin coupling paths `SpinPath` (`j₁ = 1/2`) and generalized paths `SpinPathFrom` for arbitrary starting spins `j₁, k₁ ∈ ℕ/2`, loop-state operators `thetaLoopOp` (`thetaLoopOp_same`, `thetaLoopOp_eq_zero_of_ne_init`, `thetaLoopOp_eq_zero_of_ne_end`), generalized theta networks `thetaValFrom`/`thetaNetworkFrom` (`thetaValFrom_eq_prod_mul`, `thetaNetworkFrom_eq_ite`, specialized to `thetaVal`/`thetaNetwork` via `spinPathEquivSpinPathFrom`), orthonormal bridge-state basis completeness (`sum_bridgeCoeff_smul_bridgeKetOfEquiv`), identity resolution (`sum_balanced_bridgeOp_eq_one`), the Master Equation (`isPerfectTensor_iff_master_equation`), trivial/involution/cross-bridge repartitions, and Algorithm 4.6 (`SatisfiesAlgIPT`, `IsInvariantPerfectTensor.satisfiesAlgIPT`).
- **6-valent no-go theorem (Theorem 5.1 & Appendix E)**: full solution and polar parameterization of the 6-qubit Master Equation (`exists_six_master_polar_params`), exact matrices for `P* = Equiv.swap 2 5`, `S = Equiv.swap 3 5`, and `S P* S = Equiv.swap 2 3`, and proof that no nontrivial 6-valent `SU(2)`-invariant perfect qubit tensor exists (`eq_zero_of_isInvariantPerfectTensor_six_stdSpinHalf`, `eq_zero_of_isInvariantPerfectTensor_six_qubits_irred`).
- **Main no-go corollary & sharpness witnesses (Corollary 5.2, Section 4 & Example 3.4)**:
  - `no_invariant_perfect_qubit_code` / `eq_zero_of_isInvariantPerfectTensor_qubits`: for every `n > 0` with `n ≠ 2`, every `SU(2)`-invariant perfect qubit tensor vanishes identically (even across arbitrary continuous unitary site representations equivalent to spin `1/2`), whereas for `n = 2` any such tensor is uniquely a scalar multiple of the 2-qubit singlet `twoSpinSinglet` (`exists_eq_smul_twoSpinSinglet_of_isInvariantTensor`, `exists_nonzero_isInvariantPerfectTensor_two`).
  - `exists_nonzero_isInvariantPerfectTensor_fin_three`: nonzero 3-valent `SU(2)`-invariant perfect tensor on spins `(1/2, 1/2, 1)`.
  - `isPerfectTensor_wheelFiveQubitState` & `not_isInvariantTensor_wheelFiveQubitState`: the 6-qubit 5-wheel graph state (HaPPY/AME(6,2) construction) is a genuine nonzero perfect qubit tensor that fails `SU(2)` invariance.

## Module Structure

- [`Papers/arxiv_2210_02483.lean`](Papers/arxiv_2210_02483/) — root umbrella exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2210_02483/Defs.lean) — `leviCivita`, `stdSpinHalf`, `tensorAction`, `IsInvariantTensor`, `bipartitionOp`, `orderedBipartitionOp`, `permuteTensor`, `IsPerfectTensor`, `IsInvariantPerfectTensor`.
- [`Intertwiner.lean`](Papers/arxiv_2210_02483/Intertwiner.lean) — unitary `SU(2)`-invariant bilinear forms, `intertwinerOfTensor`, and `siteTransport` model independence.
- [`Limitations.lean`](Papers/arxiv_2210_02483/Limitations.lean) — Schur sector decomposition, even/odd spin bounds (`prop:irred_perfect`, `prop:even_n`, `prop:odd_n`), Example 3.4, and 3-valent perfectness.
- [`BinorCalculus.lean`](Papers/arxiv_2210_02483/BinorCalculus.lean) — wire permutations, symmetrizers `symProj`, binor contractions, `SpinPath`, `stepMap`, and `thetaVal`/`thetaNetwork` (`j₁ = 1/2`).
- [`ThetaLoops.lean`](Papers/arxiv_2210_02483/ThetaLoops.lean) — generalized spin paths `SpinPathFrom`, `stepMapFrom`, `rightPartialTraceMat` / `iterRightPartialTrace`, `thetaLoopOp` (`eq:loopstate`), and `thetaValFrom` / `thetaNetworkFrom` (`cor:theta`, `def:theta`) for arbitrary starting spins `j₁, k₁ ∈ ℕ/2`, plus the `d₀ = 1` specialization bridge.
- [`BridgeStates.lean`](Papers/arxiv_2210_02483/BridgeStates.lean) — bridge basis `bridgeKet`, orthogonality and completeness, `prop:1_dec`, `theo:master`, `cor:max_coeff`, and Remark B.7.
- [`NoFourValentIrred.lean`](Papers/arxiv_2210_02483/NoFourValentIrred.lean) — Proof I of Theorem 3.5 (`theo:no_4v_I`).
- [`Repartitions.lean`](Papers/arxiv_2210_02483/Repartitions.lean) — Appendix C repartition lemmas (`prop:trvial_I`, `prop:trvial_II`, `prop:involution`, `prop:non_triv_repart`), `repartMatrix`, and Algorithm 4.6 (`SatisfiesAlgIPT`).
- [`NoFourValent.lean`](Papers/arxiv_2210_02483/NoFourValent.lean) — Proof II of Theorem 3.5 via bridge-state repartitions (structurally independent of `NoFourValentIrred.lean`).
- [`NoSixValent.lean`](Papers/arxiv_2210_02483/NoSixValent.lean) — Theorem 5.1 (`theo:no_6v`) and Appendix E calculation.
- [`NoQubitCodes.lean`](Papers/arxiv_2210_02483/NoQubitCodes.lean) — Corollary 5.2 (`no_invariant_perfect_qubit_code`), 2-qubit singlet characterization, 3-valent witness, and 6-qubit wheel state.

## Verification

To build and verify the formalization under scoped project checks:

```bash
lake build PaperLib.InformationTheory.QuantumEntropy.ScottBound
lake exe runLinter --no-build PaperLib.InformationTheory.QuantumEntropy.ScottBound
lake env .lake/build/bin/module-system 'Papers.arxiv_2210_02483' PaperLib.InformationTheory.QuantumEntropy.ScottBound
```
