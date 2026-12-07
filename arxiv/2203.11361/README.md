# Complexity of Limit Cycles with Block-Sequential Update Schedules in Conjunctive Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Julio Aracena, Florian Bridoux, Luis Gómez, and Lilian Salinas, *Complexity of limit cycles with block-sequential update schedules in conjunctive networks* (`arXiv:2203.11361v1`).

Every compiled definition, remark, lemma, proposition, theorem, and corollary in `main.tex` is formalized in `namespace Papers.arxiv_2203_11361` on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers (`SimpleGraph`-style `Digraph`, `Cslib.Complexity.DigraphInstance`, `Cslib.Complexity.encDigraph`, `Cslib.Logic.PL.CNF`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.Complexity.InP`, `Cslib.Complexity.InNP`, `Cslib.Complexity.NPComplete`), with zero `sorry`s and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Complexity of limit cycles with block-sequential update schedules in conjunctive networks*
- **Author(s)**: Julio Aracena, Florian Bridoux, Luis Gómez, Lilian Salinas
- **Copyright**: Copyright © 2022 Julio Aracena, Florian Bridoux, Luis Gómez, Lilian Salinas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.11361v1 (`arXiv:2203.11361v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2203_11361.lean` — Top-level umbrella exporting all modules of the formalization.
- `Papers/arxiv_2203_11361/Defs.lean` — Digraphs, conjunctive networks, block-sequential and sequential update schedules, limit cycles `Φ_k(f)`, update digraphs, parallel digraphs, and problem languages (`PLCE`, `BLCE`, `SLCE`, `k-PLCE`, `k-BLCE`, `k-SLCE`, `PLCE_stronglyConnected`).
- `Papers/arxiv_2203_11361/DigraphTheory.lean` — SCC cyclicity, `k`-partite equivalence (Lemma 2), and update-digraph characterizations (Lemma 21).
- `Papers/arxiv_2203_11361/ParallelDynamics.lean` — Orbit-cycle propagation (Proposition 6), non-trivial SCC properties (Proposition 7), and local-period divisibility (Lemma 10).
- `Papers/arxiv_2203_11361/ParallelLimits.lean` — Parallel limit-cycle existence (Lemma 3), prime and Landau bounds (Corollaries 11 and 12), prime-power characterization (Proposition 16), and coprime-period propagation (Proposition 14).
- `Papers/arxiv_2203_11361/BlockSequential.lean` — Effective arcs (Lemma 5), parallel digraph equivalence (Lemma 17), `k`-labelings (Propositions 18, 19, and 20), and conjunctive/disjunctive symmetry (Proposition 4).
- `Papers/arxiv_2203_11361/ScheduleTheorems.lean` — Implication theorem (Theorem 22), Figure `figure:BLCEnoSLCE` sharpness witness (`example_BLCEnoSLCE`), and cyclic schedule rotation (Lemma 25, Corollary 26).
- `Papers/arxiv_2203_11361/PolyTimeDigraph.lean` — Polynomial-time `encDigraph` accessors/constructors, Boolean matrix algebra, repeated squaring (Lemma 9), reachability, Bellman–Ford shortest paths, and SCC cyclicity (Lemma 1).
- `Papers/arxiv_2203_11361/ComplexityMembership.lean` — P membership (Theorem 8, Proposition 16), polynomial-time update-digraph and membership tests (Lemmas 21 and 13), and NP membership (Lemma 24).
- `Papers/arxiv_2203_11361/PLCEConstruction.lean` & `Papers/arxiv_2203_11361/PLCEHardness.lean` — Polynomial-time prime enumeration, 3-SAT reduction, and NP-completeness of `PLCE` (Theorem 15).
- `Papers/arxiv_2203_11361/BLCEConstruction.lean`, `Papers/arxiv_2203_11361/BLCEBackward.lean`, & `Papers/arxiv_2203_11361/BLCEHardness.lean` — Unified `D^{ψ, k}` construction, NP-hardness (Lemmas 27 and 28), and NP-completeness of `BLCE`, `SLCE`, `k-BLCE`, and `k-SLCE` (Theorem 23).

## Formalization Notes

- **Sequential update-digraph characterization (Lemma 21, `lem:car`, `main.tex:1089`, `arXiv:2203.11361v1`):** The second half of Lemma 21 states that a labeled digraph `D_lab` is a sequential update digraph if and only if its reversed digraph `D_lab^R` is acyclic. For any sequential schedule `s`, every self-loop `(v, v)` satisfies `s.block v ≤ s.block v` and is therefore positively labeled (`⊕`), creating a length-1 cycle in `D_lab^R`; conversely, a loopless `D` avoids such 1-vertex cycles. On a general digraph with a negatively labeled (`⊖`) self-loop, however, `D_lab^R` still has a self-loop while a positively labeled self-loop produces a length-1 cycle in `D_lab^R` even for a valid sequential schedule. This boundary case is witnessed under standard Lean axioms by `Papers.arxiv_2203_11361.counterexample_car_sequential_loop` (a 1-vertex digraph with a self-loop and sequential schedule where `D_lab^R` is not acyclic). We formalize both the exact general equivalence `Papers.arxiv_2203_11361.lemma_car_sequentialUpdateDigraph_general` (requiring `∀ v, D.Adj v v → lab v v = true` and acyclicity of non-loop edges in `D_lab^R`) and the loopless equivalence `Papers.arxiv_2203_11361.lemma_car_sequentialUpdateDigraph` matching the intended setting of Section 4.
- **Proof-internal details reconciled during formalization:**
  - In Theorem 15 (`thm:SLCE-NP`, `main.tex:889–894`), the forward witness `xState` in `PLCEHardness.lean` reconciles the `0`/`1` propagation convention for conjunctive networks: selected variable cycles (`σ i = b`) are all-`1` fixed points (so their outgoing arcs do not inject `0`s into satisfied clause-literal cycles), the opposite variable cycles (`σ i ≠ b`) and satisfied clause-literal cycles propagate a single `1` in a background of `0`s (achieving periods `p_i` and `p_{n+j}`), and unsatisfied clause-literal cycles are all-`0` fixed points.
  - In Lemma 28 (`lem:k-BLCE_hard`, `main.tex:1389–1390`), the text lists `(c_{j,p}, ℓ_{j,p})` and `(c_{j,p}, x_i)` / `(c_{j,p}, \bar{x}_i)` among the subdivided arcs, whereas Figure `figure:reduction_k` (`fig/reduction_3.tex`) and the potential analysis subdivide the outgoing arcs of each literal vertex `(ℓ_{j,p}, c_{j,p+1})` and `(ℓ_{j,p}, xOut)`. The formalization follows `fig/reduction_3.tex` and proves both directions of Lemma 28 for all `k ≥ 2`.
  - In Lemmas 27 and 28 (`lem:NP_hard_2` / `lem:k-BLCE_hard`), isolating `{a_k}` as a singleton first block is justified directly from `exists_blockSchedule_scc_of_no_forbidden` (collapsing the schedule blocks to the SCCs of `D_lab^R`) combined with `cor_perm_first_block`.
  - In Proposition 16 (`prop:power_of_prime`, `main.tex:980`), the forward construction propagates the `0`-state from the chosen non-trivial SCC of cyclicity divisible by `p^r` across all downstream vertices and initializes upstream vertices to `1`, yielding an exact period-`p^r` limit cycle via orbit stabilization.

## Coverage of Compiled Results

| Source result (`main.tex:line`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`lem:poly_cicli`, `main.tex:276`) | `lemma_poly_cicli` | `PolyTimeDigraph.lean` |
| Remark 1 (`main.tex:300`) | `remark_kLabeling_exists` | `BlockSequential.lean` |
| Remark 2 (`main.tex:419`) | `conjunctiveFun_all_true` | `ParallelDynamics.lean` |
| Lemma 2 (`lem:partite`, `main.tex:428`) | `lemma_partite` | `DigraphTheory.lean` |
| Lemma 3 (`lem:plce`, `main.tex:433`) | `lemma_plce`, `lemma_plce_unique_ntscc` | `ParallelLimits.lean` |
| Proposition 4 (`LCEORsym`, `main.tex:443`) | `prop_LCEORsym` | `BlockSequential.lean` |
| Lemma 5 (`lem:effectivearcs`, `main.tex:466`) | `lemma_effectivearcs` | `BlockSequential.lean` |
| Proposition 6 (`prop:cycle_in_orbit`, `main.tex:509`) | `prop_cycle_in_orbit` | `ParallelDynamics.lean` |
| Proposition 7 (`prop:ntscc`, `main.tex:538`) | `prop_ntscc_en0`..`prop_ntscc_en9` | `ParallelDynamics.lean` |
| Theorem 8 (`thm:PLCE_s_P`, `main.tex:630`) | `thm_PLCE_s_P` | `ComplexityMembership.lean` |
| Lemma 9 (`lem:f^k(x)=x`, `main.tex:640`) | `lemma_fk_eq_x_polyTime` | `PolyTimeDigraph.lean` |
| Lemma 10 (`lem:local_period`, `main.tex:669`) | `lemma_local_period` | `ParallelDynamics.lean` |
| Corollary 11 (`cor:prime`, `main.tex:684`) | `cor_prime` | `ParallelLimits.lean` |
| Corollary 12 (`cor:landau`, `main.tex:701`) | `cor_landau` | `ParallelLimits.lean` |
| Lemma 13 (`lem:xinPhiK`, `main.tex:730`) | `lemma_xinPhiK_polyTime` | `ComplexityMembership.lean` |
| Proposition 14 (`prop:primes`, `main.tex:827`) | `prop_primes` | `ParallelLimits.lean` |
| Theorem 15 (`thm:SLCE-NP`, `main.tex:854`) | `thm_PLCE_NPComplete` | `PLCEHardness.lean` |
| Proposition 16 (`prop:power_of_prime`, `main.tex:980`) | `prop_power_of_prime`, `prop_power_of_prime_mem_P` | `ParallelLimits.lean`, `ComplexityMembership.lean` |
| Lemma 17 (`lem:parallel`, `main.tex:1002`) | `lemma_parallel` | `BlockSequential.lean` |
| Proposition 18 (`lem:cyclesGlab`, `main.tex:1007`) | `prop_cyclesGlab` | `BlockSequential.lean` |
| Proposition 19 (`prop:klab`, `main.tex:1029`) | `prop_klab` | `BlockSequential.lean` |
| Proposition 20 (`prop:solution`, `main.tex:1054`) | `prop_solution` | `BlockSequential.lean` |
| Lemma 21 (`lem:car`, `main.tex:1089`) | `lemma_car_updateDigraph`, `lemma_car_sequentialUpdateDigraph`, `lemma_car_sequentialUpdateDigraph_general`, `counterexample_car_sequential_loop`, `lemma_car_polyTime` | `DigraphTheory.lean`, `ComplexityMembership.lean` |
| Theorem 22 (`thm:impl`, `main.tex:1095`) | `thm_impl` | `ScheduleTheorems.lean` |
| Figure `figure:BLCEnoSLCE` (`main.tex:1119`) | `digraphBLCEnoSLCE`, `example_BLCEnoSLCE` | `ScheduleTheorems.lean` |
| Theorem 23 (`thm:NP_c`, `main.tex:1127`) | `thm_NP_c` | `BLCEHardness.lean` |
| Lemma 24 (`lem:NP`, `main.tex:1134`) | `lemma_NP` | `ComplexityMembership.lean` |
| Lemma 25 (`lem:perm`, `main.tex:1170`) | `lemma_perm` | `ScheduleTheorems.lean` |
| Corollary 26 (`main.tex:1176`) | `cor_perm_first_block` | `ScheduleTheorems.lean` |
| Lemma 27 (`lem:NP_hard_2`, `main.tex:1187`) | `lemma_NP_hard_2` | `BLCEHardness.lean` |
| Lemma 28 (`lem:k-BLCE_hard`, `main.tex:1378`) | `lemma_k_BLCE_hard` | `BLCEHardness.lean` |
