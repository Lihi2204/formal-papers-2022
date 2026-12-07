# The Inflation Hierarchy and the Polarization Hierarchy Are Complete for the Quantum Bilocal Scenario (`arXiv:2212.11299v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laurens T. Ligthart and David Gross,
*The inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal
scenario* (`bilocal_arxiv_v2.tex`, `arXiv:2212.11299v2`,
*J. Math. Phys.* 64, 072202 (2023), DOI: `10.1063/5.0143792`).

## Source & Attribution

- **Title**: *The inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal scenario*
- **Author(s)**: Laurens T. Ligthart, David Gross
- **Copyright**: Copyright © 2023 the author(s) (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11299 (`arXiv:2212.11299v2`); DOI: https://doi.org/10.1063/5.0143792; *J. Math. Phys.* 64, 072202 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization, companion `README.md`, and `formalization.yaml` are an AI-generated mathematical adaptation from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Item Mapping

All declarations in `Papers/arxiv_2212_11299/` live inside `namespace Papers.arxiv_2212_11299` and are re-exported by `Papers/arxiv_2212_11299.lean`. Every compiled numbered definition, lemma, theorem, corollary, equation, and remark in `bilocal_arxiv_v2.tex` is mapped 1-to-1 below:

| Paper Item (`bilocal_arxiv_v2.tex`) | Lean 4 Declaration(s) | Module |
|---|---|---|
| Def. 1 (`def:bipartite tp`, L247–268) | `IsBipartiteTensorRealization`, `IsBipartiteTensorCorrelation` | `Defs.lean` |
| Def. 2 (`def:bipartite commuting`, L272–293) | `IsBipartiteCommutingSpatialCorrelation` | `Defs.lean` |
| Def. 3 (`def:bipartite commuting algebraic`, L302–324) | `IsBipartiteCommutingAlgebraicCorrelation`, `isBipartiteCommutingSpatialCorrelation_iff_algebraic` | `Defs.lean` |
| Def. 4 (`def:tensor`, Fig. 1 `fig:bilocal_scenario`, L330–367) | `threePartyTensorOp`, `IsBilocalTensorRealization`, `IsBilocalTensorCorrelation` | `Defs.lean` |
| Two-qubit entanglement swapping (`zukowski1993swapping`, L112, L343–367) | `twoQubitSwappingDist`, `isFiniteDimBilocalTensorCorrelation_twoQubitSwappingDist`, `twoQubitSwappingDist_zero_zero_zero`, `twoQubitSwappingDist_zero_zero_one` | `EntanglementSwapping.lean`, `FiniteEquivalences.lean` |
| Def. 5 (`def:commuting`, Eq. `eqn:covert`, L371–403) | `IsBilocalCommutingNormRealization`/`Correlation` (literal norm closure), `IsBilocalCommutingRealization`/`Correlation` (sharp GNS-WOT closure) | `Defs.lean` |
| Cor. 6 (`cor:reduced`, Eq. `eqn:overt`, L431–459) | `IsBilocalReducedCorrelation`, `isBilocalCommutingCorrelation_iff_reduced` | `Defs.lean`, `ModelEquivalences.lean` |
| Cor. 7 (`cor:mixed`, L475–509) | `IsBilocalMixedCorrelation`, `isBilocalCommutingCorrelation_iff_mixed`, `isBilocalReducedCorrelation_iff_mixed` | `Defs.lean`, `ModelEquivalences.lean` |
| Cor. 8 (`cor:renou-xu`, L519–546) | `IsBilocalRenouXuCorrelation`, `isBilocalCommutingCorrelation_iff_renouXu`, `isBilocalReducedCorrelation_iff_renouXu` | `Defs.lean`, `ModelEquivalences.lean` |
| Cor. 9 (`cor:finite`, L555–567) | `IsFiniteDimBilocal*`, `HasFiniteDimACBilocal*`, `corollary_9_tfae`, pairwise `iff`s, `AllFiniteDimBilocalModels` | `Defs.lean`, `TsirelsonFinite.lean`, `FiniteEquivalences.lean` |
| Thm. 10 (`thm:fact to biloc`, Eq. `eqn:factorization`, L580–610) | `factorizationToBilocal`, `reduced_to_gnsMixed_of_algebras`, `reduced_to_gnsMixed_witness` | `FactorizationToBilocal.lean`, `ModelEquivalences.lean` |
| Lemma 11 (`lem:tensor embedding`, Eqs. `eqn:isometric omegas`–`eqn:intertwiner`, L619–626) | `factorizationGNSIsometry`, `factorizationGNSIsometry_tmul_gnsVector`, `factorizationGNSIsometry_intertwines` | `FactorizationToBilocal.lean` |
| Lemma 12 (L652–658) | `conj_gns_mem_commutant_tensor`, `VonNeumannAlgebra.commutant_tensor` | `FactorizationToBilocal.lean`, `Commutation.lean` |
| Fig. 2 Steps 1–3 (`fig:implications`, L724–817) | `IsBilocal*.to_reduced`, `.to_mixed`, `.to_commuting`, `.to_renouXu`; Step-3 obstruction `stepThree_normClosure_obstruction` | `ModelEquivalences.lean`, `StepThreeObstruction.lean` |
| Lemma 13 (`lem:tsirelson finite`, L824–835) | `tsirelson_finite_embedding_fin`, `tsirelson_finite_embedding`, `not_exists_reversed_conj_tsirelson_finite` | `TsirelsonFinite.lean`, `CommutingSplit.lean` |
| GNS finite-dimensional weakening remark (L879–881) | `finiteDimensional_gns_left_right_of_hilbertTensor`, `finiteDimensional_gns_left_right_of_finiteDimensional_gnsAC`, `finiteDimBilocalModels_of_*` | `TsirelsonFinite.lean`, `FiniteEquivalences.lean` |
| Sec. IV.A universal $C^*$-algebra $\mathcal{D}$ & Eq. (4) (`eq:bilocal_opt`, L890–923) | `UniversalBilocalCStar`, `liftUniversalBilocal`, `IsFactorizedUniversalState`, `bilocalObjective`, `bilocalOptVal`, `bilocalOptVal_eq_zero_iff_isBilocal*` | `UniversalAlgebra.lean`, `EqBilocalOpt.lean` |
| Thm. 14 (`thm:finetti maximale`, Eq. `eqn:de finetti rep`, L1013–1024) | `exists_unique_deFinetti_measure`, `bilocal_maxTensor_quantum_deFinetti` | `MaximalTensor/DeFinetti.lean`, `PolarizationHierarchy.lean` |
| Sec. IV.B operators $y_0, y_{ac}$, Eq. (7) & Thm. 15 (`thm:convergence`, L968–1093) | `objectiveElem`, `factorizationElem`, `hermitianFactorizationElem`, `saAliceWord`, `saCharlieWord`, `IsPolarizationFeasibleState`, `polarizationOptVal_tendsto_bilocalOptVal`, `IsSAPolarizationFeasibleState`, `saPolarizationOptVal_tendsto_bilocalOptVal` | `UniversalAlgebra.lean`, `PolarizationHierarchy.lean` |
| Fig. 3, Eq. (11) & Thm. 16 (`thm:convergence_inflation`, L1099–1155) | `IsInflationFeasibleState`, `inflationOptVal`, `blockSwapPerm`, `inflationOptVal_le_bilocalOptVal`, `inflationOptVal_tendsto_bilocalOptVal` | `InflationHierarchy.lean` |
| Sec. IV.C full two-index quantum inflation completeness (L957–959, L1157–1160) | `FullInflationCStar`, `fullPermAut`, `IsFullInflationFeasibleState`, `fullInflationOptVal`, `inflationOptVal_le_fullInflationOptVal`, `polarizationOptVal_le_fullInflationOptVal`, `saPolarizationOptVal_le_fullInflationOptVal`, `fullInflationOptVal_le_bilocalOptVal`, `fullInflationOptVal_tendsto_bilocalOptVal` | `FullInflation.lean`, `HierarchyCompleteness.lean` |

## Reusable `PaperLib` Infrastructure

Paper-independent operator-algebra foundations upstreamed to `PaperLib/` (with 1-to-1 TeX outlines under `PaperLib/`):
- `PaperLib/Analysis/CStarAlgebra/MaximalTensor/{Basic,Infinite,DeFinetti}.lean`: arbitrary-arity maximal $C^*$-tensor products, inductive limits, symmetric product states, and the maximal-tensor quantum de Finetti theorem (Theorem 14).
- `PaperLib/Analysis/VonNeumannAlgebra/TensorProduct/{Basic,ModularResolvent,Lyapunov,Commutation}.lean`: spatial von Neumann tensor products and Tomita–Takesaki commutation theorem $(M_1 \bar\otimes M_2)' = M_1' \bar\otimes M_2'$ (`VonNeumannAlgebra.commutant_tensor`).
- `PaperLib/Analysis/VonNeumannAlgebra/CommutingSplit.lean`: finite-dimensional Scholz–Werner / Tsirelson spatial decomposition (`exists_commuting_starSubalgebra_tensor_embedding`) and reversed-adjoint counterexample on $\mathbb{C}^3$.

## Formalization Notes

During formalization of `bilocal_arxiv_v2.tex` (`arXiv:2212.11299v2`), three technical points in the source proofs required sharpening or repair to establish full mathematical precision in Lean 4:

1. **Step 3 norm-closure vs. GNS-WOT closure in Definition 5 (`bilocal_arxiv_v2.tex:388`, `:797–798`, `:806–816`):**
   Definition 5 defines $\mathcal{B} := \mathcal{B}_A \cdot \mathcal{B}_C$ as the $C^*$-subalgebra generated by $\mathcal{B}_A$ and $\mathcal{B}_C$ (closure in operator norm). In Step 3 (and Cor. 7 $\Rightarrow$ Def. 5), the mixed model places Bob's POVM elements $\{B_{\beta|y}\}_\beta$ in the von Neumann tensor product $\mathcal{B}_A \bar\otimes \mathcal{B}_C$ (weak-operator closure). On infinite-dimensional Hilbert spaces, $\mathcal{B}_A \bar\otimes \mathcal{B}_C$ strictly contains the norm-closed $C^*$-algebra generated by $\mathcal{B}_A \otimes \mathbb{1}$ and $\mathbb{1} \otimes \mathcal{B}_C$: `StepThreeObstruction.stepThree_normClosure_obstruction` proves that on $\mathcal{H} = \ell^2(\mathbb{N}) \otimes \ell^2(\mathbb{N})$, the diagonal projection $P_{\mathrm{eq}} = \sum_{n=0}^\infty |e_n \otimes e_n\rangle\langle e_n \otimes e_n|$ defines a valid POVM in $B(\ell^2) \bar\otimes B(\ell^2)$ that is bounded away in norm from the algebraic tensor product (`StepThreeObstruction.P_eq_not_mem_normClosure_adjoin`). Accordingly, `Defs.lean` separates the literal norm-closed model `IsBilocalCommutingNormCorrelation` from the GNS-WOT closure model `IsBilocalCommutingCorrelation` (where $\mathcal{B}$ contains $\mathcal{B}_A \cup \mathcal{B}_C$ and all $B_{\beta|y}$ map into $\mathrm{adjoin}(\pi_{\mathcal{D}}(\mathcal{B}_A \cup \mathcal{B}_C))$ in the GNS representation). All models still imply the reduced model, `ModelEquivalences.lean` establishes the full equivalence cycle for `IsBilocalCommutingCorrelation`, and `FiniteEquivalences.lean` (`corollary_9_tfae`) proves equivalence of both `IsFiniteDimBilocalCommutingNormCorrelation` and `IsFiniteDimBilocalCommutingCorrelation` with all other models in finite dimensions.

2. **Operator-direction typo in Lemma 13 (`bilocal_arxiv_v2.tex:832–833`, `lem:tsirelson finite`, and proof lines `860–875`):**
   Lemma 13 states that for an isometric embedding $W_{\mathcal{F}\mathcal{G}} : \mathcal{H} \to \mathcal{H}_{\mathcal{F}} \otimes \mathcal{H}_{\mathcal{G}}$ of commuting finite-dimensional $C^*$-algebras $\mathcal{F}, \mathcal{G} \subset B(\mathcal{H})$, $W_{\mathcal{F}\mathcal{G}} \mathcal{F} W_{\mathcal{F}\mathcal{G}}^* \subset B(\mathcal{H}_{\mathcal{F}}) \otimes \mathbb{1}$ (and similarly for $\mathcal{G}$). When $W_{\mathcal{F}\mathcal{G}}$ is strictly isometric rather than unitary, $W_{\mathcal{F}\mathcal{G}} \mathbb{1}_{\mathcal{H}} W_{\mathcal{F}\mathcal{G}}^* = W_{\mathcal{F}\mathcal{G}} W_{\mathcal{F}\mathcal{G}}^*$ is a proper projection of rank $\dim \mathcal{H}$, so it cannot take the form $f' \otimes \mathbb{1}_{\mathcal{H}_{\mathcal{G}}}$ whenever $1 < \dim \mathcal{H}_{\mathcal{G}}$ and $\dim \mathcal{H} \nmid$ the product dimension cleanly—for instance on $\mathbb{C}^3$ with diagonal commuting algebras $\mathcal{F} = \mathcal{G} = \mathbb{C}^3$. We prove both the counterexample (`TsirelsonFinite.not_exists_reversed_conj_tsirelson_finite` and `VonNeumannAlgebra.not_exists_reversed_conj_tensor_embedding_fin_three` on `diagThreeStarSubalgebra`) and the corrected isometric intertwining formulation (`TsirelsonFinite.tsirelson_finite_embedding`, giving $W f = (f' \otimes \mathbb{1}) W$ and $W^*(f' \otimes \mathbb{1})W = f$, and $W \sigma W^*$ for density operators), which completes the proof of Corollary 9 in `FiniteEquivalences.lean`.

3. **Non-positivity of raw non-self-adjoint polarization elements $y_{ac}$ (`bilocal_arxiv_v2.tex:992–995`, `:1041`, `:1072`):**
   In Section IV.B, the polarization operator $y_{ac} := a^{(1)} c^{(1)} a^{(2)} c^{(2)} - 2 a^{(1)} c^{(1)} a^{(2)} c^{(3)} + a^{(1)} c^{(2)} a^{(3)} c^{(4)}$ satisfies $\Pi_\sigma^4(y_{ac}) = (\sigma(ac) - \sigma(a)\sigma(c))^2$. Because general words $a \in \mathcal{A}$ and $c \in \mathcal{C}$ in POVM generators need not be self-adjoint, $\sigma(ac) - \sigma(a)\sigma(c)$ need not be real: `UniversalAlgebra.exists_factorizationElem_productState_re_neg` constructs a two-qubit word witness where $\Pi_\sigma^4(y_{ac}) = -1/64 < 0$, and `PolarizationHierarchy.exists_symmetricState_factorizationElem_eq_zero_not_ae` constructs a symmetric state $\omega$ with $\omega(y_{ac}) = 0$ whose de Finetti measure concentrates on non-factorizing states. We formalize two clean, complete fixes:
   - `PolarizationHierarchy.polarizationOptVal`: replacing $y_{ac}$ by the manifestly positive Hermitian symmetrization `hermitianFactorizationElem` $y_{ac}^{\mathrm{sa}} := \frac{1}{2}(d_{01}^* d_{23} + d_{23}^* d_{01})$, for which $\Pi_\sigma^4(y_{ac}^{\mathrm{sa}}) = \|\sigma(ac) - \sigma(a)\sigma(c)\|^2 \ge 0$;
   - `PolarizationHierarchy.saPolarizationOptVal`: keeping the literal quadratic polarization `factorizationElem` $y_{ac}$ while restricting words to the self-adjoint spanning bases `saAliceWord` and `saCharlieWord` ($\frac{1}{2}(w + w^*)$ and $\frac{-i}{2}(w - w^*)$).
   Both hierarchies are proved monotonically nondecreasing, bounded above by $f^*$, below single- and two-index inflation, and asymptotically complete ($f^\infty = f^*$).
