# Formalization of *A new operator extension of strong subadditivity of quantum entropy*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Ting-Chun Lin, Isaac H. Kim, and Min-Hsiu Hsieh, *A new operator extension of strong
subadditivity of quantum entropy*, `arXiv:2211.13372v3`, *Letters in Mathematical Physics* **113**,
68 (2023), DOI: `10.1007/s11005-023-01688-6`.

## Formalization Notes

Two minor proof/notation adjustments were noted relative to `main_arxiv3.tex`
(`arXiv:2211.13372v3`) during formalization.

1. **Rank-deficiency of the unperturbed purification marginal $\rho_{CD}$ in the proof of Corollary 1**
   (`main_arxiv3.tex`, `arXiv:2211.13372v3`, proof of Corollary 1, Eq. (17)):
   - *Source text*: Given $\rho_{ABC} \in \mathcal{S}(\mathcal{H}_A \otimes \mathcal{H}_B \otimes
     \mathcal{H}_C)_{++}$ and a purification $|\rho\rangle_{ABCD}$, the proof invokes Theorem 1
     (whose hypotheses require both input marginals to be strictly positive definite) on $\rho_{BC}$
     and $\rho_{CD}$ to write
     $\log \rho_{BC} - \log \rho_B + \log \rho_{CD} - \log \rho_D \leq 0$ (Eq. (17)).
   - *Adjustment*: Whenever $\dim \mathcal{H}_C \geq 2$, any purification $|\rho\rangle_{ABCD}$
     of a full-rank state $\rho_{ABC}$ requires $\dim \mathcal{H}_D \geq \dim(\mathcal{H}_A \otimes
     \mathcal{H}_B \otimes \mathcal{H}_C)$, whereas $\mathrm{rank}(\rho_{CD}) \leq
     \dim(\mathcal{H}_A \otimes \mathcal{H}_B) < \dim(\mathcal{H}_C \otimes \mathcal{H}_D)$, so
     $\rho_{CD}$ is necessarily singular (not in $\mathcal{S}(\mathcal{H}_C \otimes
     \mathcal{H}_D)_{++}$), and $\log \rho_{CD}$ is undefined unless restricted to its support.
   - *Formalization check & resolution*:
     - `Papers.arxiv_2211_13372.purification_marginalCD_not_posDef` proves $\neg \mathrm{PosDef}(\rho_{CD})$
       under all standing assumptions for any `2 ≤ Fintype.card C` and any finite purifying space
       `D`.
     - `Papers.arxiv_2211_13372.purification_marginalCD_not_posDef_fin_two` and
       `Papers.arxiv_2211_13372.exists_purification_fin_two_marginalCD_not_posDef` exhibit an
       explicit three-qubit counterexample (`Fin 2`) with strictly positive definite $\rho_{ABC}$
       whose purification marginal $\rho_{CD}$ is not positive definite.
     - Corollary 1 (`Papers.arxiv_2211_13372.operator_extension_ssa`) itself holds unchanged and
       is proved rigorously by applying Theorem 1 to the full-rank depolarized regularization
       $\sigma_\varepsilon = (1 - \varepsilon)\rho_{CD} + \varepsilon (\dim \mathcal{H}_{CD})^{-1}
       I_{CD}$ and taking the limit $\varepsilon \to 0^+$ along $\mathcal{N}_>(0)$.

2. **Factor order in the inline definition of the relative modular operator**
   (`main_arxiv3.tex`, `arXiv:2211.13372v3`, Section 3, inline definition before Eq. (21)):
   - *Source text*: The inline sentence defines $\Delta_{\Psi|\Phi;\mathcal{A}} =
     S_{\Psi|\Phi;\mathcal{A}} S_{\Psi|\Phi;\mathcal{A}}^\dagger$, whereas Eq. (24) states
     $\Delta_{\Psi|\Phi;\mathcal{A}_2} = \rho_{AB}^{-1} \otimes \sigma_{CD}$ and
     $\Delta_{\Psi|\Phi;\mathcal{A}_1} = \rho_A^{-1} \otimes \sigma_{BCD}$.
   - *Adjustment*: Under the standard Araki–Tomita–Takesaki convention $\Delta_{\Psi|\Phi;\mathcal{A}}
     = S_{\Psi|\Phi;\mathcal{A}}^\dagger S_{\Psi|\Phi;\mathcal{A}}$, one obtains $\rho_A^{-1}
     \otimes \sigma_{BCD}$ and $\rho_{AB}^{-1} \otimes \sigma_{CD}$, whereas the reversed product
     $S_{\Psi|\Phi;\mathcal{A}} S_{\Psi|\Phi;\mathcal{A}}^\dagger$ in general differs from
     $\rho_A^{-1} \otimes \sigma_{BCD}$ (replacing $\rho_A^{-1} \otimes \sigma_{BCD}$ by its
     anti-unitarily conjugated counterpart on the $\Phi$ side).
   - *Formalization check & resolution*:
     - `Papers.arxiv_2211_13372.relativeModularOperator` defines $\Delta_{\Psi|\Phi;\mathcal{A}} =
       S_{\Psi|\Phi;\mathcal{A}}^\dagger S_{\Psi|\Phi;\mathcal{A}}$, under which
       `relativeModularOperator_subalgebraBCD_eq` and `relativeModularOperator_subalgebraCD_eq`
       recover Eq. (24).
     - `Papers.arxiv_2211_13372.antilinearSelfCompAdjoint_ne_inv_kronecker_witness` constructs unit
       purifications `Ψ, Φ` on $\mathbb{C}^2 \otimes \mathbb{C}^1 \otimes \mathbb{C}^1 \otimes
       \mathbb{C}^2$ of strictly positive definite marginals satisfying all Section 3 hypotheses
       (including common cyclic/separating `Ψ` for $\mathcal{A}_1 = \mathcal{A}_2$) where
       $S^\dagger S = \rho_A^{-1} \otimes \sigma_{BCD}$ while $S S^\dagger \neq \rho_A^{-1}
       \otimes \sigma_{BCD}$.

## Source & Attribution

- **Title**: *A new operator extension of strong subadditivity of quantum entropy*
- **Author(s)**: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu Hsieh
- **Copyright**: Copyright © 2023 Ting-Chun Lin, Isaac H. Kim, Min-Hsiu Hsieh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13372 (`arXiv:2211.13372v3`); DOI: https://doi.org/10.1007/s11005-023-01688-6; Lett. Math. Phys., 113, 68 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, constructions, lemmas,
propositions, theorems, corollaries, examples, and Section 3 AQFT comparison arguments in
`main_arxiv3.tex` (`arXiv:2211.13372v3`) using canonical shared
matrix, continuous functional calculus, von Neumann entropy, partial-trace, and von Neumann
algebra carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Key marginal operator inequality (`KeyLemma.lean`)**: Accardi–Cecchini coarse-graining
  operator and its Stinespring dilations, diagrammatic straightening and three-isometry
  tensor-network contraction bound, and Lemma 1
  (`Papers.arxiv_2211_13372.key_marginal_inequality`:
  $\rho_A^{-1} \otimes \sigma_{BC} \le \rho_{AB}^{-1} \otimes \sigma_C$).
- **Operator extensions of weak monotonicity and Rényi generalization
  (`OperatorWeakMonotonicity.lean`)**: Theorem 1
  (`Papers.arxiv_2211_13372.operator_weak_monotonicity_two_state`), single-state operator weak
  monotonicity (`Papers.arxiv_2211_13372.operator_weak_monotonicity`), scalar weak monotonicity
  (`Papers.arxiv_2211_13372.weak_monotonicity`) extended from strictly positive definite states
  to all density matrices by depolarizing regularization, Theorem 2
  (`Papers.arxiv_2211_13372.renyi_operator_weak_monotonicity` for $\alpha \in [0, 1]$), and
  concrete two-qubit witnesses (`eprPair_vonNeumannEntropy_sub_partialTraceLeft_neg`,
  `not_cfc_log_sub_partialTraceRight_nonpos_fin_two`).
- **Strong subadditivity and purification duality (`StrongSubadditivity.lean`)**: bipartite
  pure-state functional-calculus mirror identity
  (`Papers.arxiv_2211_13372.one_kronecker_cfc_mulVec_eq_cfc_kronecker_one_mulVec`),
  Lieb–Ruskai strong subadditivity (`Papers.arxiv_2211_13372.strong_subadditivity`), and the
  two-way purification duality with weak monotonicity
  (`Papers.arxiv_2211_13372.purification_weak_monotonicity_strong_subadditivity_duality`,
  `Papers.arxiv_2211_13372.weak_monotonicity_of_strong_subadditivity`).
- **Operator extension of strong subadditivity (`OperatorExtensionSSA.lean`)**: four-party
  pure-state logarithm mirror identities, Corollary 1
  (`Papers.arxiv_2211_13372.operator_extension_ssa`), tested trace inequalities
  (`re_trace_mul_operator_extension_ssa_nonneg`, `trace_mul_operator_extension_ssa_nonneg`), and
  rank-deficiency of unperturbed purification `CD`-marginals when $\dim \mathcal{H}_C \ge 2$
  (`purification_marginalCD_not_posDef`, `purification_marginalCD_not_posDef_fin_two`).
- **Section 3 AQFT comparison (`RelativeModular.lean`, `SubsystemAlgebras.lean`,
  `AQFTComparison.lean`)**: general complex Hilbert-space pre-Tomita operator, graph closability
  (`eq_zero_of_zero_mem_relativeTomitaGraph`), bounded relative modular resolvent monotonicity
  (`relativeModularResolvent_mono`), finite-dimensional `relativeModularOperator` and resolvent
  bridge, four-party subsystem von Neumann algebras (`subalgebraBCD`, `subalgebraCD`), the
  $\dim \mathcal{H}_B \ge 2$ no-go theorem
  (`not_exists_isCyclic_isSeparating_both_of_two_le_card_B`), explicit formulas
  $\Delta_{\Psi|\Phi;\mathcal{A}_1} = \rho_A^{-1} \otimes \sigma_{BCD}$ and
  $\Delta_{\Psi|\Phi;\mathcal{A}_2} = \rho_{AB}^{-1} \otimes \sigma_{CD}$, conditional
  partial-trace recovery over $D$, and the factor-order witness
  (`antilinearSelfCompAdjoint_ne_inv_kronecker_witness`).

All results are formally proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero additional axioms. In Section 3,
general Hilbert-space Tomita–Takesaki relative modular resolvent monotonicity
$(1 + \Delta_{\Psi|\Phi; M_2})^{-1} \le (1 + \Delta_{\Psi|\Phi; M_1})^{-1}$ and Araki graph
closability are formalized on arbitrary complex Hilbert spaces (`RelativeModular.lean`), while
the explicit tensor-product evaluation $\Delta_{\Psi|\Phi;\mathcal{A}_i}$, partial-trace recovery
over $D$, and $\dim \mathcal{H}_B \ge 2$ no-go theorem are proved directly on finite-dimensional
matrix and `EuclideanSpace` carriers (`SubsystemAlgebras.lean`, `AQFTComparison.lean`). (The closing
remark in Section 3 noting that Minkowski-space QFT vacuum states satisfy the Reeh–Schlieder
property is background physical context cited from external literature.)

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2211_13372.lean](Papers/arxiv_2211_13372/) | Top-level library re-export |
| [Basic.lean](Papers/arxiv_2211_13372/Basic.lean) | `IsStrictDensityMatrix`, `kronAssocLeft`, tripartite marginals, partial-trace duality, functional calculus helpers |
| [KeyLemma.lean](Papers/arxiv_2211_13372/KeyLemma.lean) | Accardi–Cecchini Stinespring dilations, tensor-network contraction, and Lemma 1 (`key_marginal_inequality`) |
| [OperatorWeakMonotonicity.lean](Papers/arxiv_2211_13372/OperatorWeakMonotonicity.lean) | Theorem 1, single-state & scalar weak monotonicity, Theorem 2 (Rényi), and two-qubit witnesses |
| [StrongSubadditivity.lean](Papers/arxiv_2211_13372/StrongSubadditivity.lean) | Pure-state mirror identity, strong subadditivity, and purification duality |
| [OperatorExtensionSSA.lean](Papers/arxiv_2211_13372/OperatorExtensionSSA.lean) | Four-party log mirror identities, Corollary 1 (`operator_extension_ssa`), and `CD`-marginal rank-deficiency |
| [RelativeModular.lean](Papers/arxiv_2211_13372/RelativeModular.lean) | General relative Tomita graph, Araki closability, resolvent monotonicity, and finite-dimensional $\Delta$ |
| [SubsystemAlgebras.lean](Papers/arxiv_2211_13372/SubsystemAlgebras.lean) | `rightFactorVonNeumannAlgebra`, `subalgebraBCD`, `subalgebraCD`, unitary transport, and $\dim \mathcal{H}_B = 1$ obstruction |
| [AQFTComparison.lean](Papers/arxiv_2211_13372/AQFTComparison.lean) | Explicit $\Delta_{\Psi|\Phi;\mathcal{A}_i}$ formulas, partial-trace recovery over $D$, and factor-order witness |
