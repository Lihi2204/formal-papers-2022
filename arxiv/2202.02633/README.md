# Hollow Symmetric Matrices Described by Graphs (`arXiv:2202.02633v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Inverse eigenvalue and related problems for hollow matrices described by graphs* (`arXiv:2202.02633v2`), covering all compiled definitions, constructions, lemmas, propositions, theorems, corollaries, examples, observations, and remarks in `main.tex` (lines 1–1024; post-`\end{document}` draft material at lines 1025–1096 is excluded).

## Source & Attribution

- **Title**: *Inverse eigenvalue and related problems for hollow matrices described by graphs*
- **Author(s)**: F. Scott Dahlgren, Zachary Gershkoff, Leslie Hogben, Sara Motlaghian, Derek Young
- **Copyright**: Copyright © 2022 F. Scott Dahlgren, Zachary Gershkoff, Leslie Hogben, Sara Motlaghian, Derek Young (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02633 (`arXiv:2202.02633v2`); DOI: https://doi.org/10.13001/ela.2022.6941; Electronic Journal of Linear Algebra. 38 (2022) 661-679
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace isolation**: All declarations reside strictly in `namespace Papers.arxiv_2202_02633`.
- **Canonical carriers**: Built directly over `SimpleGraph`, `Matrix`, `Matrix.IsHermitian.eigenvaluesInc`, `Matrix.Interlaces`, `SimpleGraph.symmPattern`, `SimpleGraph.minRank`, `SimpleGraph.join`, `SimpleGraph.corona`, `SimpleGraph.wheelGraph`, `SimpleGraph.hypercubeGraph`, `SimpleGraph.completeBipartiteGraph`, `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.diamondGraph`, `SimpleGraph.pawGraph`, `SimpleGraph.spiderGraph`, `Matrix.IsUpperHessenberg`, symmetric tridiagonal spectral simplicity, and symmetric Perron–Frobenius theory.
- **Source discrepancies & repairs**: Four statement discrepancies in `arXiv:2202.02633v2` (Proposition 2.1, Proposition 2.9, Corollary 2.16, and the `[AG15]` citation in Section 4.1) are accompanied by explicit counterexample disproofs under standard Lean axioms and proved in their repaired forms, alongside minor typographical/proof-repair notes for Example 2.2, Proposition 4.11, Proposition 4.12, and Proposition 4.13. See [Formalization Notes](#formalization-notes) for details.

## Module Map

| Module | Paper Coverage (`main.tex` lines) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2202.02633.lean` | Root export | Publicly imports all 14 leaf modules |
| [`Spectrum.lean`](Papers/arxiv_2202_02633/Spectrum.lean) | §1 (L196–231, Eq. 1) | `IsHollow`, `symmSpectrum`, `eigenvalueMultiplicity`, `distinctEigenvalueCount`, `distinctEigenvalues`, `orderedMultiplicityList`, trace constraint |
| [`Defs.lean`](Papers/arxiv_2202_02633/Defs.lean) | §1–3 (L190–231, 288–290, 504–532) | `hollowSymmPattern`, `minHollowRank`, `maxHollowNullity`, `maxHollowRank`, `maxHollowMultiplicity`, `maxPosSemidefNullity`, `minDistinctEigenvalues`, `minHollowDistinctEigenvalues`, `orderedMultiplicityLists`, `hollowOrderedMultiplicityLists`, `IsHollowSpectrallyArbitrary`, `IsBipartiteSpectrallyArbitrary`, `IsPotentiallyHollowOrthogonal` |
| [`BasicResults.lean`](Papers/arxiv_2202_02633/BasicResults.lean) | §2–2.1 (L265–379), §4.1 (L667–669) | Repaired Props 2.1 & 2.9 (+ $K_4$ counterexamples), Ex 2.2, Rem 2.3, Lem 2.4, Obs 2.5, Props 2.6–2.8, Cor 2.10, Lem 2.11, Cors 2.12–2.13, Rem 4.5 (`MM₀(K_n) = n - 1`) |
| [`DominatingVertex.lean`](Papers/arxiv_2202_02633/DominatingVertex.lean) | §2.2 (L383–407) | `matrixGraph`, Lem 2.14, Lem 2.15, repaired Cor 2.16 (+ $\overline{K_3}$ counterexample), `exists_orthogonal_dotProduct_ne_zero`, `exists_orthogonal_pair_all_ne_zero` |
| [`GeneralizedCycles.lean`](Papers/arxiv_2202_02633/GeneralizedCycles.lean) | §1 (L234–258), §2.3 (L413–438) | `IsGeneralizedCycle`, Harary minor formula (Eq. 2), Thm 1.1 (`MR₀`), Ex 1.2 ($G \circ K_1$), Lem 2.17, Prop 2.18, Cor 2.19 |
| [`Bipartite.lean`](Papers/arxiv_2202_02633/Bipartite.lean) | §3 (L442–553) | Rem 3.1, Thm 3.2 (origin-symmetric spectrum), Cors 3.3–3.4, Prop 3.5, Rem 3.6, Cor 3.7, Rem 3.8, Prop 3.9, Cor 3.10 |
| [`BigraphPattern.lean`](Papers/arxiv_2202_02633/BigraphPattern.lean) | §3 (L554–612) | `matrixPattern`, `qualitativeClass`, `IsPotentiallyOrthogonalPattern`, `bigraphPattern`, Thm 3.11, Ex 3.12 ($K_2 \sqcup K_1$), Cor 3.13, Ex 3.14 ($S(2,1,1)$), Thm 3.15 (`[JMN08]` upper Hessenberg superpatterns) |
| [`JacobiPaths.lean`](Papers/arxiv_2202_02633/JacobiPaths.lean) | §2.3 (L418), §4.1 Paths (L624–640) | Zero-diagonal Jacobi spectra, normalizing numbers, repaired `[AG15]` Thm (+ $2\times 2$ counterexample), Cor 4.2 (HIEP-$G$ for $P_n$), $M(P_n) = MM_0(P_n) = 1$, $q_0(P_n) = n$ |
| [`CompleteBipartite.lean`](Papers/arxiv_2202_02633/CompleteBipartite.lean) | §4.1 Complete Bipartite & $K_4$ (L647–681) | Thm 4.3 (HIEP-$G$ for $K_{m,n}$), Cor 4.4 ($q_0$ and $q$ for $K_{m,n}$), bipartite spectral arbitrariness of $K_{m,n}$, Prop 4.6 (`[2, 2] ∉ m₀(K₄)`) |
| [`NonnegHollow.lean`](Papers/arxiv_2202_02633/NonnegHollow.lean) | §4.1 Complete/Split/Tripartite (L691–742) | Thm 4.7 (`[JM12]`), Cors 4.8–4.9, Prop 4.10, squared-difference matrix $T_n$ ($\mathrm{mr}_0(K_n) = 3$), Prop 4.11 ($K_{r,r,r}$) |
| [`Hypercubes.lean`](Papers/arxiv_2202_02633/Hypercubes.lean) | §4.1 Hypercubes (L746–750) | $q_0(Q_d) = q(Q_d) = 2$ ($d \ge 1$), $\mathrm{MR}_0(Q_d) = 2^d$, and $(2^k, \dots, 2^k) \in \mathbf{m}_0(Q_d)$ |
| [`Cycles.lean`](Papers/arxiv_2202_02633/Cycles.lean) | §4.1 Cycles (L754–761) | $\mathrm{mr}_0(C_n)$, $\mathrm{M}_0(C_n)$, flipped adjacency matrix $F_n$, $q_0(C_n) = q(C_n) = \lceil n/2 \rceil$, $\mathrm{MM}_0(C_n) = \mathrm{M}(C_n) = 2$, odd-cycle non-arbitrariness |
| [`Wheels.lean`](Papers/arxiv_2202_02633/Wheels.lean) | §4.1 Wheels (L764–840) | Prop 4.12 ($\mathrm{M}_0(W_n)$ for even $n \ge 4$ and odd $n \ge 7$), Prop 4.13 ($W_5$ invariants and $q(W_5) = 2 < q_0(W_5)$), Prop 4.14 (exact 10-element $\mathbf{m}_0(W_5)$) |
| [`SmallGraphs.lean`](Papers/arxiv_2202_02633/SmallGraphs.lean) | §4.2 (L843–940) | Obs 4.15 ($K_1, K_2, P_3$), Prop 4.16 ($K_3$), Obs 4.17 ($K_{1,3}, C_4, P_4$), Rem 4.18 ($4K_1$, $K_2 \sqcup 2K_1$, $P_3 \sqcup K_1$, $K_3 \sqcup K_1$), Props 4.19–4.21 ($K_4$, $K_4 - e$, paw) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2202_02633'
lake exe axioms --module 'Papers.arxiv_2202_02633'
```

## Formalization Notes

This document records statement discrepancies, explicit counterexamples, and minor typographical or proof-argument adjustments encountered while formalizing `main.tex` (`arXiv:2202.02633v2`). All counterexamples and repaired theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2202_02633`.

### Statement Discrepancies Repaired (with Counterexamples)

1. **Proposition 2.1 (label `q02specarb`, `main.tex:273–277`, `arXiv:2202.02633v2`)**
   - **Discrepancy**: The statement reads *"If $(m_1, m_2)$ is an ordered multiplicity list of $G$, then $(m_1, m_2)$ is hollow spectrally arbitrary"*, using $\mathbf{m}(G)$ rather than the hollow ordered multiplicity list $\mathbf{m}_0(G)$, whereas the proof selects $A' \in \mathcal{S}_0(G)$.
   - **Counterexample**: For $G = K_4$ (`⊤ : SimpleGraph (Fin 4)`), which satisfies the standing hypothesis $n \ge 2$, the non-hollow matrix
     $$H = \begin{bmatrix} 1 & 1 & 1 & -1 \\ 1 & 1 & -1 & 1 \\ 1 & -1 & -1 & -1 \\ -1 & 1 & -1 & -1 \end{bmatrix} \in \mathcal{S}(K_4)$$
     has spectrum $\{-2^{(2)}, 2^{(2)}\}$ so $(2, 2) \in \mathbf{m}(K_4)$, yet $(2, 2) \notin \mathbf{m}_0(K_4)$ and hence $(2, 2)$ is not hollow spectrally arbitrary for $K_4$.
   - **Lean declarations**: Disproof `Papers.arxiv_2202_02633.prop_2_1_counterexample_completeGraph_four` (and `not_mem_hollowOrderedMultiplicityLists_top_fin_four_two_two`); repaired statement `Papers.arxiv_2202_02633.isHollowSpectrallyArbitrary_of_length_two` (in `BasicResults.lean`).

2. **Proposition 2.9 (label `q02delv`, `main.tex:330–335`, `arXiv:2202.02633v2`)**
   - **Discrepancy**: The statement again says *"has the ordered multiplicity list $(r, n - r)$"* ($\mathbf{m}(G)$) instead of hollow ordered multiplicity list ($\mathbf{m}_0(G)$), and also writes $v \in V(G - v)$ where $v \in V(G)$ is intended.
   - **Counterexample**: On $G = K_4$ ($n = 4 \ge 4$, $r = 2$), $(2, 2) \in \mathbf{m}(K_4)$, yet for every $B \in \mathcal{S}_0(K_4 - v) = \mathcal{S}_0(K_3)$, $0 \notin \mathrm{spec}(B)$, so no $B \in \mathcal{S}_0(K_3)$ can realize $\{-1, -\frac{4 - 2\cdot 2}{2}, 1\} = \{-1, 0, 1\}$.
   - **Lean declarations**: Disproof `Papers.arxiv_2202_02633.prop_2_9_counterexample_completeGraph_four`; repaired statement `Papers.arxiv_2202_02633.exists_mem_hollowSymmPattern_induce_ne_symmSpectrum` (in `BasicResults.lean`).

3. **Corollary 2.16 (label `c:domvtx`, `main.tex:403–404`, `arXiv:2202.02633v2`)**
   - **Discrepancy**: The corollary omits the hypothesis $G \ne \overline{K_n}$ (`G ≠ ⊥`; cf. Lemma 2.15's no-isolated-vertices assumption), even though its proof applies Lemma 2.15.
   - **Counterexample**: On $G = \overline{K_3}$ (`⊥ : SimpleGraph (Fin 3)`), $A = 0 \in \mathcal{S}_0(\overline{K_3})$ attains $\mathrm{MM}_0(\overline{K_3}) = \mathrm{mult}_A(\mu_1(A)) = 3$ at $\mu_1(0) = 0$, whereas every matrix in $\mathcal{S}_0(\overline{K_3} \vee K_1) = \mathcal{S}_0(K_{3,1})$ has rank at most $2$ and therefore $\mathrm{MM}_0(\overline{K_3} \vee K_1) = 2 \ne 3 + 1 = 4$.
   - **Lean declarations**: Disproof `Papers.arxiv_2202_02633.bot_fin3_counterexample_maxHollowMultiplicity_join_top`; repaired statement `Papers.arxiv_2202_02633.maxHollowMultiplicity_join_top_eq_add_one` (in `DominatingVertex.lean`).

4. **Theorem `[AG15]` (`main.tex:630–637`, `arXiv:2202.02633v2`)**
   - **Discrepancy**: The quoted theorem statement reads *"symmetric tridiagonal matrix with positive sub- and superdiagonal entries"*, omitting the zero-diagonal (hollow) condition, which conflicts with the symmetric-spectrum conclusion $\lambda_k = -\lambda_{n+1-k}$ in condition (i).
   - **Counterexample**: For $n = 2$, the symmetric tridiagonal matrix $J = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$ has positive off-diagonal entry $1 > 0$, yet $\mathrm{spec}(J) = \{0, 2\}$ is not symmetric about $0$.
   - **Lean declarations**: Disproof `Papers.arxiv_2202_02633.ag15_unrepaired_counterexample`; repaired zero-diagonal characterizations `Papers.arxiv_2202_02633.ag15_paired_iff` and `Papers.arxiv_2202_02633.ag15_theorem` (in `JacobiPaths.lean`).

### Typographical and Proof-Argument Notes

5. **Example 2.2 (label `q0-Kn`, `main.tex:281`, `arXiv:2202.02633v2`)**
   - **Note**: Writes `$(n-1, a)$` as a typographical slip for `$(n-1, 1)$`; formalized in `Papers.arxiv_2202_02633.pred_one_mem_hollowOrderedMultiplicityLists_top` and `Papers.arxiv_2202_02633.isHollowSpectrallyArbitrary_top_pred_one` (`BasicResults.lean`).

6. **Proposition 4.11 (`main.tex:726`, `arXiv:2202.02633v2`)**
   - **Note**: States the hypothesis as `$k \ge 1$` while the conclusion uses `$r$` (`(r, 2r), (2r, r) \in \mathbf{m}_0(K_{r,r,r})` and `q_0(K_{r,r,r}) = 2`); formalized with `r ≥ 1` in `Papers.arxiv_2202_02633.mem_hollowOrderedMultiplicityLists_completeEquipartiteGraph_three` and `Papers.arxiv_2202_02633.minHollowDistinctEigenvalues_completeEquipartiteGraph_three` (`NonnegHollow.lean`).

7. **Proposition 4.12 (label `wheel`, `main.tex:778`) & Proposition 4.13 (`main.tex:802`, `arXiv:2202.02633v2`)**
   - **Note on Proposition 4.12**: The theorem statement ($\mathrm{M}_0(W_n) = 3$ for odd $n \ge 7$) is true as stated, but the proof's construction using $A(C_{n-1})$ yields rank $n - 1$ rather than $n - 3$ when $n \equiv 3 \pmod 4$ ($4 \nmid (n - 1)$). The formalization (`Papers.arxiv_2202_02633.wheelGraph_maxHollowNullity_of_odd` in `Wheels.lean`) handles $4 \nmid (n - 1)$ by applying Lemma 2.14 (`exists_mulVec_dotProduct_eq_zero_join_top`) to the flipped adjacency matrix `flippedCycleAdj (n - 1)` at $\lambda = 2\cos(\pi / (n - 1))$ (`exists_flippedCycleAdj_eigenvector_cos_pi_div_all_ne_zero`, `two_le_eigenvalueMultiplicity_zero_flippedCycleAdj`).
   - **Note on Proposition 4.13 (`main.tex:802`)**: The proof cites `Theorem 3.1` (source label `obs:bp_odd_zero`, Remark 3.1 on even rank and vanishing odd principal minors) where Theorem 3.2 (source label `t:bip-spec-sym`, spectral symmetry of bipartite hollow matrices) is intended.
