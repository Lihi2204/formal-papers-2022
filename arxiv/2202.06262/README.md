# Locating Charging Stations: Connected, Capacitated and Prize-Collecting (`arXiv:2202.06262`)

Lean 4 formalization of Rajni Dabas and Neelima Gupta, *"Locating Charging Stations: Connected, Capacitated and Prize- Collecting"* (`arXiv:2202.06262`).

## Overview

The paper develops black-box combining and reduction frameworks for metric facility location variants that simultaneously enforce **connectivity** (opened facilities must be spanned by a Steiner tree), **capacities** (each opened facility $i$ serves at most $u_i$ clients), **cardinality bounds** (at most $k$ facilities opened), and **prize-collecting penalties** (each client $j$ is either served by an opened facility or incurs penalty $p_j$).

Every compiled theorem, lemma, and algorithmic construction in `main.tex` is formalized in Lean 4 over an arbitrary finite pseudometric space `[PseudoMetricSpace V] [Fintype V]`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Module Structure

- [`Papers/arxiv_2202_06262.lean`](Papers/arxiv_2202_06262/): Umbrella export module for `Papers.arxiv_2202_06262`.
- [`Papers/arxiv_2202_06262/Steiner.lean`](Papers/arxiv_2202_06262/Steiner.lean): Steiner trees on `SimpleGraph.Subgraph`, leaf attachment preserving connectivity and acyclicity (`attachLeaves`), additive (`steinerSumCost`) and bottleneck (`steinerMaxCost`) tree costs, and cut crossing (`exists_cut_edge_of_isSteinerTree`).
- [`Papers/arxiv_2202_06262/Defs.lean`](Papers/arxiv_2202_06262/Defs.lean): Instance and solution structures (`FLInstance`, `CFLInstance`, `CkFLInstance`, `CkMInstance`, `KCenterInstance`, `PFLInstance`, `CPFLInstance`, `CPkFLInstance`, `CPkMInstance`; `FLSolution`, `ConFLSolution`, `PFLSolution`, `ConPFLSolution`), exact and bicriteria feasibility predicates (`γ_u, γ_k`), costs, `optCostOf`, and bridges to `CslibFrontier` (`Cslib.Algorithms.Lean.KCenter` and `Cslib.GameTheory.FacilityLocationInstance`).
- [`Papers/arxiv_2202_06262/ConCapCombine.lean`](Papers/arxiv_2202_06262/ConCapCombine.lean): Section 2, Algorithm 1 (`combineConCap`), Theorem 1 (`thm_ConCFL`, `thm_ConCkFL`, `thm_ConCkFL_of_ConkFL`, `thm_ConCkM`, `thm_ConCkM_of_ConkM`), Theorem 2 (`thm_ConCkC`, `thm_ConCkC_maxObj`), and the summed-edge sharpness counterexample (`counterexample_ConCkC_sumEdgeCost`).
- [`Papers/arxiv_2202_06262/ConCapPrize.lean`](Papers/arxiv_2202_06262/ConCapPrize.lean): Section 3, prize-collecting combining construction (`combineConCapPrize`), and Theorem 3 (`thm_ConCPFL`, `thm_ConCPkFL`, `thm_ConCPkM`).
- [`Papers/arxiv_2202_06262/ConPFLLP.lean`](Papers/arxiv_2202_06262/ConPFLLP.lean): Section 4, rooted LP relaxations (`ConPFLLPSol`, `ConFLLPSol`), integral-to-LP embedding (`ConPFLSolution.toLPSol_isFeasible`), unconditional LP optimum attainment via compactness (`exists_optimal_conPFLLP`), penalty thresholding (`thresholdPenaltyClients`), Lemma 1 (`lemma_fs_confl`), empty-maximum sharpness witness (`counterexample_empty_max_w_prime`), and Theorem 4 (`thm_ConPFL`).
- [`Papers/arxiv_2202_06262/CPFLReduction.lean`](Papers/arxiv_2202_06262/CPFLReduction.lean): Section 5, collocated dummy-facility pseudometric space (`DummyLoc`), reduced `CFL` instance (`CPFLInstance.toCFLInstance`), terminating swap normalization (`exists_aligned_cflSol`), Theorem 5 (`thm_CPFL`), and the end-to-end `ConCPFL` composition corollary (`corollary_ConCPFL_of_ConFL_CFL`).
- [`Papers/arxiv_2202_06262/Witnesses.lean`](Papers/arxiv_2202_06262/Witnesses.lean): Concrete non-degenerate intended-domain joint-hypothesis witnesses on a 4-point Euclidean line metric for Theorems 1–5 and Lemma 1, plus exact verification of the numerical approximation ratios in Tables 1 and 2 (`table_factor_identities`).

## Theorem & Statement Inventory

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2202_06262.*`) | Module | Notes |
| --- | --- | --- | --- |
| Algorithm 1 (, L639–661) | `combineConCap`, `combineConCap_isSteinerTree`, `combineConCap_cost_le` | `ConCapCombine.lean` | Combines `ConFL`/`ConkFL`/`ConkM`/`ConkC` and capacitated solutions via pendant leaf attachment |
| Theorem 1 (, L450–453, L664–713) | `thm_ConCFL`, `thm_ConCkFL`, `thm_ConCkFL_of_ConkFL`, `thm_ConCkM`, `thm_ConCkM_of_ConkM` | `ConCapCombine.lean` | Factor `α + 2β`; preserves capacity (`γ_u`) and cardinality (`γ_k`) violations |
| Theorem 2 (, L455–459, L713) | `thm_ConCkC`, `thm_ConCkC_maxObj` | `ConCapCombine.lean` | Factor `2α + β` under bottleneck connectivity (`radius + max_{e ∈ T} c(e)`); `α + β` under `max(radius, max_{e ∈ T} c(e))` |
| Theorem 3 (, L461–464, L719–741) | `thm_ConCPFL`, `thm_ConCPkFL`, `thm_ConCPkM` | `ConCapPrize.lean` | Factor `α + 2β`; preserves capacity (`γ_u`) and cardinality (`γ_k`) violations |
| Section 4 LP1/LP2 (`\label{{ConPFL}}`, `\label{{ConFL}}`, L749–778) | `ConPFLLPSol`, `ConPFLLPSol.IsFeasible`, `ConFLLPSol`, `ConFLLPSol.IsFeasible`, `exists_optimal_conPFLLP` | `ConPFLLP.lean` | Cut-based rooted LP relaxations with compactness optimum attainment |
| Lemma 1 (, L787–805) | `lemma_fs_confl`, `roundedConFLLPSol` | `ConPFLLP.lean` | Factor-`2` feasible LP2 solution on surviving clients `𝒞 \ 𝒞_p` |
| Theorem 4 (, L466–469, L809–810) | `thm_ConPFL` | `ConPFLLP.lean` | Factor `2α` for `ConPFL` from any LP-based `α`-approximation (`1 ≤ α`) for rooted `ConFL` |
| Theorem 5 (, L471–474, L812–825) | `thm_CPFL` | `CPFLReduction.lean` | Factor-preserving `β`-approximation for `CPFL` from `CFL` via collocated dummy facilities and swap normalization |
| Section 3 / Table 2 composition (L731, L551–552) | `corollary_ConCPFL_of_ConFL_CFL` | `CPFLReduction.lean` | End-to-end `(2α + 2β)`-approximation for `ConCPFL` (`α = 10.66, β = 5 ↦ 31.32`) |
| Tables 1 & 2 factor arithmetic (L483–585) | `table_factor_identities` | `Witnesses.lean` | Verifies `9.19`, `13.19`, `18`, `24`, `21.32`, `31.32` |
| Upstream `CslibFrontier` bridges | `centerDist_le_serviceRadius`, `cslibRadius_le_serviceRadius`, `toCslibFacilityLocation`, `toCslibFacilityLocation_isMetric` | `Defs.lean` | Bridges to `Cslib.Algorithms.Lean.KCenter` and `Cslib.GameTheory.FacilityLocationInstance` |
| Non-vacuity witnesses | `witness_thm_ConCFL`, `witness_thm_ConCkC`, `witness_thm_ConCPFL`, `witness_lemma_fs_confl`, `witness_thm_ConPFL`, `witness_thm_CPFL` | `Witnesses.lean` | Concrete non-degenerate intended-domain witnesses on 4-point `LineLoc` |

## Formalization Notes

1. **Connectivity objective in Theorem 2 (, `main.tex:455-459`, `713`)**:
   The source paper states Theorem 2 without writing an explicit formula for the `ConkC`/`ConCkC` objective, describing only a low-cost tree connecting opened facilities and claiming factor `2α + β`. Under the bottleneck connectivity objective `serviceRadius + steinerMaxCost` (`kCenterBottleneckCost`), the combining construction yields the claimed `(2α + β)` guarantee (`thm_ConCkC`, and `α + β` under the pure min-max objective `max(serviceRadius, steinerMaxCost)` in `thm_ConCkC_maxObj`). By contrast, under the summed Steiner-tree edge cost `serviceRadius + steinerSumCost` (`kCenterSumCost`), attaching `k` leaves adds up to `k` edges of length `≤ r_α + r_β`, so the combining construction cannot satisfy `(2α + β)` in general: `Papers.arxiv_2202_06262.counterexample_ConCkC_sumEdgeCost` exhibits an 8-point star pseudometric (`k = 4`, `α = β = 1`, exact `ConCkC` optimum `1`) where the combined solution has summed-edge cost `4 > 3 = (2 · 1 + 1) · 1`.

2. **Section 4 LP1/LP2 notation, Lemma 1, and Theorem 4 (, `main.tex:749-810`)**:
   - **Facility opening cost term**: Lines 750, 771, 804, and 810 of `main.tex` write `\sum_{i \in \mathcal{F}} w_i y_i` (where `y_i` is unbound), whereas the statement of Lemma 1 (line 789) writes `\sum_{i \in \mathcal{F}} f_i w^*_i`. The formalization uses `I.openCost i * ρ.w i` throughout LP1 and LP2.
   - **Edge variable scaling in Lemma 1 proof**: Line 794 writes `y'_e = \max\{1, 2 y^*_e\}`, whereas the cost bound at lines 801 and 804 uses `y'_e \le 2 y^*_e` and `y'_e \le 1`. The formalization uses `min 1 (2 * ρ.y e)`.
   - **Facility opening scaling in Lemma 1 proof**: Line 794 defines `w'_i = \min\{1, w^*_i \cdot \max_{j \in \mathcal{C}\setminus\mathcal{C}' : x^*_{ij} > 0} (x'_{ij}/x^*_{ij})\}` and asserts `w'_v = w^*_v = 1` at line 799. If the guessed root `v` serves no surviving client (`x^*_{vj} = 0` for all `j ∈ 𝒞 \ 𝒞'`), the index set of the maximum is empty; interpreting an empty maximum as `0` yields `w'_v = 0 ≠ 1`, violating Constraint (8). This boundary case is witnessed by `Papers.arxiv_2202_06262.counterexample_empty_max_w_prime`. Setting `w'_i = min 1 (2 * ρ.w i)` (`roundedConFLLPSol`) preserves `w'_v = 1`, all constraints (6)–(10), and the factor-`2` cost bound of Lemma 1 unconditionally.
   - **Cut constraints and empty-facility optimum**: Cut constraints in LP1/LP2 are formulated over all `S ⊆ V` with `v ∉ S` and undirected edges of `K_V` (`cutEdges S`), accommodating Steiner trees with vertices in `V \ ℱ` and specializing identically to `main.tex:755` when `V = ℱ`. In `thm_ConPFL`, we include the trivial all-penalty solution `allPenaltyConPFLSol` alongside the guessed-root candidates `v ∈ ℱ` (under the standard approximation hypothesis `1 ≤ α`) so that instances whose optimal solution opens no facilities are covered unconditionally.

3. **Algorithm 1 bound typo (`main.tex:658`)**:
   Line 658 states `Cost(AS_concfl) \le \alpha Cost(AS_confl) + 2\beta Cost(AS_cfl)`, whereas line 709 states the intended inequality `Cost(AS_concfl) \le Cost(AS_confl) + 2 Cost(AS_cfl) \le \alpha Cost(O_confl) + 2\beta Cost(O_cfl)`. Both intermediate and final inequalities are proved in `combineConCap_cost_le` and `thm_ConCFL`.

4. **Real-valued pseudometric carrier & algorithmic complexity scope**:
   Instances are formalized over `[PseudoMetricSpace V] [Fintype V]` so that `DummyLoc V` (Section 5 collocated dummy facilities with `dist j i_j = 0` and `j ≠ i_j`) is a genuine `CFLInstance` without quotienting away distinct facilities. Because the source paper uses real-valued metrics without specifying a Turing-machine bit encoding, this formalization proves the constructive combinatorial and LP reductions, feasibility, violation preservation, compactness attainment of LP optima, finite termination of swap normalization, and exact approximation ratios; Turing-machine / ellipsoid polynomial-time bit complexity is outside this real-valued model.

5. **Source archive figures**:
   The six figure files referenced by `main.tex` (`Figures/f2.pdf`, `Figures/f3.pdf`, `Figures/f4.png`, `Figures/f5.png`, `Figures/f8.pdf`, `Figures/f9.pdf`) are absent from the staged arXiv source archive; all mathematical definitions, statements, and proofs are self-contained in `main.tex`.

## Source & Attribution

- **Title**: *Locating Charging Stations: Connected, Capacitated and Prize- Collecting*
- **Author(s)**: Rajni Dabas, Neelima Gupta
- **Copyright**: \Copyright{Rajni Dabas and Neelima Gupta}
- **Source**: https://arxiv.org/abs/2202.06262 (`arXiv:2202.06262`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
