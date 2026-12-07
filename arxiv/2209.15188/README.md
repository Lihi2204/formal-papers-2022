# Quantum Advantage Through the Magic Pentagram Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, and Soojoon Lee,
> *Quantum advantage through the magic pentagram problem*,
> `arXiv:2209.15188v1` (published in *Quantum Information Processing*, DOI `10.1007/s11128-022-03684-6`).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms. Every compiled result of the paper — Propositions 2, 4, 5, and 13, Remarks 6 and 9, Definitions 7 and 12, Theorems 8 and 10, Lemma 14, and Appendices B–F — holds literally and unconditionally; for Proposition 1 (the classical bound on distinct hyperedges), we prove both the counterexample showing that unconstrained asymmetric classical strategies achieve value `1` (`20/20`) and the sharp classical value repairs (`18/20` for symmetric strategies, `19/20` for the hyperedge–vertex game, and `23/25` for the full `5 × 5` hyperedge–hyperedge game, which directly drives Lemma 14 and Theorem 10).

## Source & Attribution

- **Title**: *Quantum advantage through the magic pentagram problem*
- **Author(s)**: Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, Soojoon Lee
- **Copyright**: Copyright © 2022 Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, Soojoon Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15188 (`arXiv:2209.15188v1`); DOI: https://doi.org/10.1007/s11128-022-03684-6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Module Overview

The package lives in `namespace Papers.arxiv_2209_15188`, exported via `Papers/arxiv_2209_15188.lean`, and builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers (`Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate`, `Cslib.Quantum.Qubit`, `Cslib.Quantum.NonlocalGame`, `Cslib.Circuits.Circuit`, `Cslib.Circuits.Program`, `Cslib.Probability.PMF`, `CslibFrontier.Computability.Circuit.Quantum.GateMatrix`, and `CslibFrontier.Probability.PMF.Event`):

1. **`Papers/arxiv_2209_15188/MagicPentagramGame.lean`**:
   Pentagram hypergraph combinatorics (`edgeSign`, `complete4`, `otherEdge`, `orderFun`, `paramSign`), the distinct-hyperedge games (`magicPentagramGame`, `generalizedMagicPentagramGame`), refutation of the literal `19/20` classical bound for asymmetric strategies (`magicPentagramGame_value_eq_one`, `generalizedMagicPentagramGame_value_eq_one`, `not_magicPentagramGame_value_eq_nineteen_div_twenty`), the symmetric-strategy bound `18/20` (`symmetric_magicPentagramGame_winProb_le`, `symmetric_magicPentagramGame_winProb_eq`), sharp classical value `19/20` for the hyperedge–vertex game (`vertexEdgeMagicPentagramGame_value_eq`), sharp classical value `23/25` for the full `5 × 5` game (`fullMagicPentagramGame_value_eq`), and the factorized generalized `23/25` bound (`card_fullGeneralizedAccepts_factorized_le`).
2. **`Papers/arxiv_2209_15188/Observables.lean`**:
   3-bit edge encodings (`encodeEdge`, `isAncillaBits`, `allOnes3`), 3-qubit Pauli observables `pentagramObservable`, commuting and hyperedge-product identities (`pentagramObservable_commute`, `pentagramObservable_hyperedge_prod`), constant-depth basis-change circuits `circuitU` and unitaries `unitaryU` (`unitaryU_conj_pauliZ3`, `unitaryU_conj_pauliZ_prod`), and generalized Bell states `|Φ_{α,β}⟩` (`bellParam`, `bellParam3`, Appendices C & D identities).
3. **`Papers/arxiv_2209_15188/QuantumStrategy.lean`**:
   Post-circuit state `gmpgFinalState`, POVM quantum strategy `generalizedQuantumStrategy` / `magicPentagramQuantumStrategy`, **Proposition 2** (`prop_MPGquantum`, `prop_MPGquantum_full`), **Proposition 4** (`prop_quantum_strategy`, `prop_quantum_strategy_full`), the 6-qubit generalized magic pentagram circuit `gmpgCircuit`, and **Proposition 5** (`prop_gMPG`).
4. **`Papers/arxiv_2209_15188/MagicPentagramProblem.lean`**:
   The `6n`-qubit register layout (`qubitIdx`, `qubitEquiv`, `mppSplit`, `mppJoin`, `mppBlockEmb`, `mppSwapEmb`), `LayeredQuantumCircuit` parallel-depth abstraction, the 6-qubit swapping gate `circuitV` (Eq. (1)) and its 7-layer realization `layersV`, the `6n`-qubit circuit `mppCircuit` (`𝒞^{MPP}`) and its 14-layer, two-qubit-gate `QNC⁰` realization `mppLayeredCircuit` (`depth = 14`, `MaxArityLe 2`, `size ≤ 78n`, `mppLayeredCircuit_matrix_eq`), **Definition 7** (`IsMPPSolution`, `mppSuccessProbOn`), and **Theorem 8** (`thm_mpp_in_QNC0`).
5. **`Papers/arxiv_2209_15188/EntanglementSwapping.lean`**:
   Instance slices `S_{k, l}` (`instanceInput`, `instanceSlice`), full instance subset `S = ⋃_{k < l} S_{k, l}` (`orderedBlockPairs`, `instanceSet`), contiguous parity range `xorRange`, exact 1-qubit and 3-qubit entanglement-swapping amplitude reduction across the chain of Bell measurements between blocks `k` and `l`, and **Remarks 6 & 9** (`isMPPSolution_implies_fullGeneralizedAccepts`).
6. **`Papers/arxiv_2209_15188/ClassicalLowerBound.lean`**:
   **Definition 12** (`IsCorrelated`, `lightcone`, `lightconeSet`, `backwardLightcone`), backward-lightcone bound `≤ B^D` for arbitrary bounded-fan-in `Cslib.Circuits.Circuit`s (`card_backwardLightcone_le_pow`), uniform distribution `uniformInstancePMF` over `S`, **Proposition 13** (`prop_lem1`), **Lemma 14** (`lemma_lem2_joint_sharp` with sharp `23/25`, `lemma_lem2` with `19/20`), **Theorem 10** (`thm_MPP_NC0_exp`, `thm_MPP_NC0`, `thm_MPP_NC0_of_pointwise`), the `QNC⁰` vs. `NC⁰` separation corollary (`thm_MPP_not_in_NC0`), and joint non-vacuity witness (`mpp_nonvacuity_witness`).

## Correspondence with Source Paper (`arXiv:2209.15188v1`)

The paper uses a single shared theorem-like counter across all theorems, lemmas, propositions, definitions, and remarks (Propositions 1–2, Remark 3, Propositions 4–5, Remark 6, Definition 7, Theorem 8, Remark 9, Theorem 10, Remark 11, Definition 12, Proposition 13, and Lemma 14).

| Paper item (`arXiv:2209.15188v1`) | Lean declaration(s) | Status / Notes |
| :--- | :--- | :--- |
| Sec. 1.1: Magic pentagram game | `magicPentagramGame`, `edgeSign`, `orderFun`, `complete4` | Exact 20-pair distinct-hyperedge `NonlocalGame` |
| Proposition 1 (Sec. 1.1, App. A: classical bound) | `magicPentagramGame_value_eq_one`, `not_magicPentagramGame_value_eq_nineteen_div_twenty`, `symmetric_magicPentagramGame_winProb_eq`, `vertexEdgeMagicPentagramGame_value_eq`, `fullMagicPentagramGame_value_eq` | Literal distinct-hyperedge `19/20` claim refuted (`= 1`); symmetric (`18/20`), hyperedge–vertex (`19/20`), and full `5 × 5` (`23/25`) repairs proved (see Formalization Notes) |
| Proposition 2 (Sec. 1.1, App. B: quantum strategy) | `prop_MPGquantum`, `prop_MPGquantum_full`, `pentagramObservable_commute`, `pentagramObservable_hyperedge_prod` | Faithful (`winProb = 1` on `|Φ⟩^{⊗ 3}`) |
| Sec. 2: Generalized magic pentagram game & `ℒ_{x,y}` | `paramSign`, `generalizedMagicPentagramGame`, `fullGeneralizedMagicPentagramGame` | Faithful (`paramSign_zero_four` matches `ℒ_{0,4} = β_1 α_2 α_3`) |
| Remark 3 (Sec. 2: generalized game bounds) | `generalizedMagicPentagramGame_value_eq_one`, `card_fullGeneralizedAccepts_factorized_le`, `prop_quantum_strategy` | Refuted on distinct pairs (`= 1`); sharp `23/25 < 19/20` on full `5 × 5` game (even with factorized parameters) |
| Proposition 4 (Sec. 2, App. C: generalized quantum strategy) | `prop_quantum_strategy`, `prop_quantum_strategy_full`, `bellParam_eq_comp_basis`, `bellParam_eq_x_basis`, `pauliZ_kron_pauliZ_bellParam`, `pauliX_kron_pauliX_bellParam` | Faithful (`winProb = 1` for all `(α, β)`) |
| Proposition 5 (Sec. 2, App. D: generalized quantum circuit) | `gmpgCircuit`, `bellParam_eq_cnot_hadamard`, `unitaryU_conj_pauliZ3`, `unitaryU_conj_pauliZ_prod`, `prop_gMPG` | Faithful (exact agreement of `gmpgCircuit` and POVM strategy) |
| Sec. 3: `𝒞^{MPP}` and `V(y, x)` (Eq. (1)) | `circuitV`, `layersV`, `mppCircuit`, `mppLayeredCircuit`, `mppLayeredCircuit_matrix_eq` | Faithful (`depth = 14`, `arity ≤ 2`, `size ≤ 78n`) |
| Remark 6 (Sec. 3) & Remark 9 (Sec. 4): entanglement swapping | `instanceInput`, `instanceSlice`, `instanceSet`, `xorRange`, `isMPPSolution_implies_fullGeneralizedAccepts` | Faithful (exact entanglement-swapping reduction on `S_{k, l}`) |
| Definition 7 (Sec. 3: Magic pentagram problem) | `IsMPPSolution`, `mppSuccessProbOn` | Faithful |
| Theorem 8 (Sec. 3: `MPP ∈ QNC⁰`) | `thm_mpp_in_QNC0` | Faithful (`depth = 14`, `arity ≤ 2`, success probability `= 1`) |
| Definition 12 (App. E: correlated bits & lightcones) | `IsCorrelated`, `lightcone`, `lightconeSet`, `backwardLightcone`, `card_backwardLightcone_le_pow` | Faithful on `Cslib.Circuits.Circuit` |
| Proposition 13 (App. E: disjoint-lightcone event `E`) | `DisjointLightconePair`, `goodEvent`, `prop_lem1` | Faithful (`Pr[E] ≥ 1 - (216/n) B^{2D}`) |
| Lemma 14 (App. E: conditional bound given `E`) | `card_slice_solve_le_of_disjointLightconePair`, `lemma_lem2_joint_sharp`, `lemma_lem2` | Faithful (sharp `23/25` bound implying `≤ 19/20`) |
| Theorem 10 (Sec. 4, Eq. (2), App. F: `MPP ∉ NC⁰`) | `det_mpp_solve_prob_le`, `probCircuitSuccessProb_le`, `thm_MPP_NC0_exp`, `thm_MPP_NC0`, `thm_MPP_NC0_of_pointwise`, `thm_MPP_not_in_NC0` | Faithful (`D ≥ (1/2) log_B ((n/216)(p - 19/20))` and `MPP ∉ NC⁰`) |

## Formalization Notes

1. **Proposition 1 (Sec. 1.1, App. A) and Remark 3 (Sec. 2)**:
   In Section 1.1, the referee sends Alice and Bob two *distinct* hyperedges `x ≠ y ∈ {0, 1, 2, 3, 4}`, and Proposition 1 states that the maximal classical winning probability is `19/20`, invoking a vertex-assignment parity argument in Appendix A. Because Appendix A assumes a single assignment `z_{v_j}` per vertex shared by both players (i.e., symmetric strategies `f = g`), two subtleties arise under the literal distinct-hyperedge rule:
   - *Unconstrained asymmetric strategies*: When Alice and Bob may use distinct response maps `f, g : Fin 5 → Fin 4 → Bool`, they can win **all 20 distinct hyperedge pairs** with probability `1`. Explicitly, using the off-diagonal sign table assigning `-1` to `(0, 1)`, `(0, 4)`, `(4, 1)` and `+1` elsewhere (`alicePerfectDistinctStrategy`, `bobPerfectDistinctStrategy`), every row `x` and every column `y` has product `e(x) = (-1)^{δ_{x, 4}}`, while Alice outputs row `x` and Bob outputs column `y`. This is formalized in `Papers.arxiv_2209_15188.magicPentagramGame_value_eq_one`, `Papers.arxiv_2209_15188.generalizedMagicPentagramGame_value_eq_one`, and `Papers.arxiv_2209_15188.not_magicPentagramGame_value_eq_nineteen_div_twenty`.
   - *Symmetric strategies (`f = g`)*: Under the symmetry assumption of Appendix A, any disagreement on an unordered pair `{x, y}` causes both `(x, y)` and `(y, x)` to fail, so the maximal classical winning probability on the 20 distinct pairs is `18/20 = 9/10` (`Papers.arxiv_2209_15188.symmetric_magicPentagramGame_winProb_le`, `Papers.arxiv_2209_15188.symmetric_magicPentagramGame_winProb_eq`).
   - *Sharp repairs and unconditional validity of downstream results*: Both standard non-asymmetric variants restore the strict classical obstruction:
     1. In the hyperedge–vertex magic pentagram game of Kalev and Miller (`KM17`), where one player receives a hyperedge `x ∈ {0..4}` and the other receives an incident vertex `v ∈ x` (20 incident pairs), the exact classical value is `19/20` (`Papers.arxiv_2209_15188.vertexEdgeMagicPentagramGame_value_eq`).
     2. In the full `5 × 5` hyperedge–hyperedge game that also includes diagonal pairs `x = y` (requiring `z = w` on all 4 vertices), the exact classical value is `23/25 < 19/20` (`Papers.arxiv_2209_15188.fullMagicPentagramGame_value_eq`), and the same `23/25` upper bound holds for arbitrary factorized generalized parameters `α_s = α_A(x)_s α_B(y)_s`, `β_s = β_A(x)_s β_B(y)_s` (`Papers.arxiv_2209_15188.card_fullGeneralizedAccepts_factorized_le`).

     Crucially, because the magic pentagram problem's instance slices `S_{k, l}` (Sec. 4) range uniformly over all `5 × 5 = 25` pairs `(x_k, y_l)` *including* `x_k = y_l`, **Lemma 14 (App. E) and Theorem 10 (Sec. 4) hold literally and unconditionally** as stated (via the sharper `23/25 ≤ 19/20` bound).

2. **Subscript typo in Remark 9 (Sec. 4)**:
   In Remark 9 (Sec. 4), the source prints `z = (z_k^1, z_k^2, z_k^3, z_k^1 z_k^2 z_k^2 e(x_k))` with `z_k^2` repeated instead of `z_k^3`; the intended parity completion `z_k^4 = z_k^1 z_k^2 z_k^3 e(x_k)` is given in Appendix D and formalized by `complete4`.

3. **Explicit canonical realization of figure tables (Figures 1–4)**:
   The source text specifies the pentagram vertex ordering `o_s(t)`, 3-qubit Pauli observables `O_{s, t}`, character table `ℒ_{x, y}(α, β)`, and basis-change circuits `U(x)` primarily through Figures 1(a)–(c), 2(a)–(b), and 3(a)–(b) together with explicit worked checks (`o_0(j) = j`, `ℒ_{0, 4}(α, β) = β_1 α_2 α_3`, mutual commutation on every hyperedge, hyperedge product `e(s) · I`, and `U(x)` diagonalization). The formalization encodes an explicit canonical 10-observable Mermin pentagram (`pentagramPauli`, `orderFun`, `paramSign`, `circuitU`) that satisfies every equation and diagram property in the paper and is verified directly by the Lean kernel.
