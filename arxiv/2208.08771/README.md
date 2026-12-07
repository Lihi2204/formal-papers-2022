# Quasi-Newton Primal–Dual Interior Point Complexity (`arXiv:2208.08771`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacek Gondzio and Francisco N. C. Sobral, *"Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point algorithms for linear programming"* (`arXiv:2208.08771v2`), built on canonical shared interior-point carriers in `PaperLib.Optimization.InteriorPoint.StandardFormQP` and `PaperLib.Optimization.InteriorPoint.InfeasibleComplexity`.

## Source & Attribution

- **Title**: *Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point algorithms for linear programming*
- **Author(s)**: Jacek Gondzio, Francisco N. C. Sobral
- **Copyright**: Copyright © 2022 Jacek Gondzio, Francisco N. C. Sobral (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.08771 (`arXiv:2208.08771v2`); arXiv math.OC (2022) (staged LaTeX source: `gs2.tex`, arXiv v1 submitted 2022-08-18; ERGO technical report header dated September 9, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

- Every declaration resides inside `namespace Papers.arxiv_2208_08771` and is proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- All compiled definitions, assumptions, lemmas, theorems, corollaries, and polynomial iteration-complexity bounds (`O(n)` in `𝒩₂(θ)`, `O(n³)` in `𝒩_s(γ)`, and `O(n⁵)` in infeasible `𝒩_s(γ, β)`), together with concrete `Fin 2` and `Fin 3` joint non-vacuity witnesses, are formalized.
- Two local typographical discrepancies in the source preprint (`gs2.tex:2504-2505` and `gs2.tex:3251-3254`) are formally refuted by constructive counterexamples under standard Lean axioms and repaired with full downstream complexity proofs; see `## Formalization Notes` below and [`InfeasibleErratum.lean`](Papers/arxiv_2208_08771/InfeasibleErratum.lean).
- Section 5 (Concluding remarks, `gs2.tex:3631-3912`) consists solely of concluding discussion and open questions (`QP`, `ℓ > 1`), and the two `figure1.eps` graphics at `gs2.tex:86, 90` are author ORCID icons rather than mathematical diagrams.

## Formalization Notes

This section records two local discrepancies identified between the compiled LaTeX source (`gs2.tex`, `arXiv:2208.08771v2`, submitted 2022-08-18; ERGO technical report header dated September 9, 2022) of Jacek Gondzio and Francisco N. C. Sobral, *"Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point algorithms for linear programming"*, and what holds mathematically under the paper's standing assumptions. Both items are local, repairable discrepancies whose sharp corrected statements and full downstream complexity bounds are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Index Shift in the Complementarity Bounds of Theorem 3 (`gs2.tex:3251-3254`, `arXiv:2208.08771v2`)**:
   - **Compiled source**: In Theorem 3 (`gs2.tex:3227-3256`), lines `3251-3254` print the intermediate Newton complementarity products on the left-hand side of the lower and upper complementarity inequalities:
     `[x^k + ᾱ_k Δx^k]_i [z^k + ᾱ_k Δz^k]_i ≥ γ μ(ᾱ)` and `[x^k + ᾱ_k Δx^k]_i [z^k + ᾱ_k Δz^k]_i ≤ γ⁻¹ μ(ᾱ)`,
     where `μ(ᾱ) = μ_{k+2}` is the average complementarity after the quasi-Newton step.
   - **Disproof of literal upper inequality**: Under all standing and local hypotheses of Theorems 3 and 4, the intermediate Newton iterate `(x^{k+1}, z^{k+1})` can satisfy `x^{k+1}_i z^{k+1}_i > γ⁻¹ μ_{k+2}` because the subsequent quasi-Newton step decreases `μ_{k+2}` strictly below `μ_{k+1}`. This is formally disproved under standard Lean axioms in `Papers.arxiv_2208_08771.refutes_literal_infeasible_upper_comp_bound` (`Papers/arxiv_2208_08771/InfeasibleErratum.lean`) using an explicit `Fin 1 × Fin 3` linear program (`A = [[1, 0, 0]]`, `b = [1]`, `c = [0, 1, 1]`).
   - **Repair & downstream proofs**: Both the prose preceding lines `3251-3254` (*"then the iterate after the quasi-Newton step satisfies"*) and the proof itself (`gs2.tex:3415-3490`) establish these inequalities for the post-quasi-Newton iterate `[x^{k+1} + ᾱ Δx^{k+1}]_i [z^{k+1} + ᾱ Δz^{k+1}]_i = x^{k+2}_i z^{k+2}_i`. `Papers.arxiv_2208_08771.infeasible_qn_step_inequalities` (`Papers/arxiv_2208_08771/InfeasibleComplexity.lean`) proves the repaired inequalities for `xk2 i * zk2 i`, and all downstream results—`Papers.arxiv_2208_08771.infeasible_qn_sufficient_decrease` (Theorem 4), `Papers.arxiv_2208_08771.infeasible_O_n5_complexity`, and the joint `Fin 3` witness `Papers.arxiv_2208_08771.exists_infeasible_nonvacuity_fin_three`—are formalized in full.

2. **Missing `(1 - σ_k)` Factor in the Feasible `𝒩_s(γ)` Contraction Rate (`gs2.tex:2504-2505`, `arXiv:2208.08771v2`)**:
   - **Compiled source**: Following Theorem 2 in Subsection 3.2 (`gs2.tex:2504-2505`), the complexity derivation substitutes `ᾱ_k ≥ (1 - γ) l / (2 n³)` and writes
     `μ_{k+1} = (1 - ᾱ_k (1 - σ_k)) μ_k ≤ (1 - (1 - γ) l / (2 n³)) μ_k` for even `k`,
     omitting the factor `(1 - σ_k)` from the contraction term on the right-hand side.
   - **Disproof of literal inequality**: Whenever `σ_{min} > 0` and `σ_k ∈ [σ_{min}, σ_{max}]`, we have `1 - σ_k < 1` and `μ_{k+1} = (1 - ᾱ_k (1 - σ_k)) μ_k > (1 - ᾱ_k) μ_k` at `ᾱ_k = (1 - γ) l / (2 n³)`. This is formally disproved under standard Lean axioms in `Papers.arxiv_2208_08771.refutes_literal_ns_contraction_without_sigma` (`Papers/arxiv_2208_08771/InfeasibleErratum.lean`), instantiated via the `Fin 2` linear-programming trace `Papers.arxiv_2208_08771.exists_feasibleNs_nonvacuity_fin_two`.
   - **Repair & downstream proofs**: Retaining the lower bound `1 - σ_{max} ≤ 1 - σ_k` (since `σ_k ≤ σ_{max} < 1` gives `1 - ᾱ_k (1 - σ_k) ≤ 1 - ᾱ_k (1 - σ_{max})`) yields the sharp two-step contraction factor `1 - (1 - σ_{max}) (1 - γ) l / (2 n³)`, from which the `O(n³)` worst-case iteration complexity bound `2 ⌈(2 (κ + 1) |log ν| / ((1 - σ_{max})(1 - γ) l)) n³⌉` follows in `Papers.arxiv_2208_08771.feasibleNs_O_n3_complexity` (`Papers/arxiv_2208_08771/FeasibleNs.lean`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2208_08771.lean`](Papers/arxiv_2208_08771/) | Root export umbrella importing all nine modules below |
| [`Defs.lean`](Papers/arxiv_2208_08771/Defs.lean) | Block KKT system (`kktMap`, `kktJacobian`, `IsNewtonStep`), Broyden "bad" updates (`broydenBadStep`, `broydenBadChain`, `broydenGamma`), Algorithm 1 (`IsQNStep`, `IsAlgo1Step`, `IsAlgo1Trace`, `IsNewtonQNPair`), neighborhoods (`InFeasibleSet`, `InN2Nbhd`, `InNsNbhd`, `InInfeasibleNsNbhd`), `InfSufficientDecrease` |
| [`Background.lean`](Papers/arxiv_2208_08771/Background.lean) | Jacobian invertibility (`isUnit_kktJacobian`), Broyden chain representation (`broydenBadChain_kktJacobian_mulVec`, Lemma 1), complementarity expansions (`newtonStep_comp_prod`, `qnStep_single_prod`, `qnStep_dotProduct_eq`), Lemma 2 (`secantY_vecNorm_ge`), Wright (1997) Lemmas 5.3, 5.4, 5.10 |
| [`FeasibleN2.lean`](Papers/arxiv_2208_08771/FeasibleN2.lean) | Section 3 orthogonality (Lemma 3, Corollary 1), Lemma 4, and Subsection 3.1 `𝒩₂(θ)` bounds (Lemmas 5–7, Theorem 1) |
| [`FeasibleN2Complexity.lean`](Papers/arxiv_2208_08771/FeasibleN2Complexity.lean) | Wright `𝒩₂(0.4)` parameter admissibility, Newton preservation, `O(n)` complexity (`feasibleN2_O_n_complexity`), and `Fin 2` non-vacuity witness (`exists_feasibleN2_nonvacuity_fin_two`) |
| [`FeasibleNs.lean`](Papers/arxiv_2208_08771/FeasibleNs.lean) | Subsection 3.2 `𝒩_s(γ)` bounds (Lemmas 8–9, Theorem 2), repaired `O(n³)` complexity (`feasibleNs_O_n3_complexity`), and `Fin 2` non-vacuity witness (`exists_feasibleNs_nonvacuity_fin_two`) |
| [`InfeasibleBounds.lean`](Papers/arxiv_2208_08771/InfeasibleBounds.lean) | Section 4 ray equations, Wright (1997) Lemmas 6.4 and 6.6, Newton `𝒩_s(γ, β)` sufficient decrease (Lemma 10), and quasi-Newton bounds (Lemmas 11–13, Corollary 2) |
| [`InfeasibleComplexity.lean`](Papers/arxiv_2208_08771/InfeasibleComplexity.lean) | Constants (`infeasibleKappa`, `infeasibleC5`, `infeasibleGammaLowerBound`), repaired Theorem 3 (`infeasible_qn_step_inequalities`), Theorem 4 (`infeasible_qn_sufficient_decrease`), and `O(n⁵)` complexity (`infeasible_O_n5_complexity`) |
| [`InfeasibleNonVacuity.lean`](Papers/arxiv_2208_08771/InfeasibleNonVacuity.lean) | Concrete `Fin 3` infeasible linear-programming witness (`exists_infeasible_nonvacuity_fin_three`) jointly satisfying Theorem 4 and `infeasible_O_n5_complexity` |
| [`InfeasibleErratum.lean`](Papers/arxiv_2208_08771/InfeasibleErratum.lean) | Constructive standard-Lean-axioms disproofs (`refutes_literal_infeasible_upper_comp_bound`, `refutes_literal_ns_contraction_without_sigma`) |

## Source Correspondence

| Source item (`gs2.tex`) | Lean declaration(s) in `Papers.arxiv_2208_08771` |
| :--- | :--- |
| §1–§2 KKT system, Jacobian, Newton system, Broyden "bad" updates, secant vectors, quasi-Newton system, Algorithm 1 | `kktMap`, `kktJacobian`, `IsNewtonStep`, `broydenBadStep`, `broydenBadChain`, `secantS`, `secantY`, `IsQNStep`, `IsAlgo1Step`, `IsAlgo1Trace`, `IsNewtonQNPair` (`Defs.lean`) |
| Lemma 1 (`gs2.tex:452-472`) | `broydenBadChain_kktJacobian_mulVec`, `IsQNStep.kktJacobian_prev_mulVec` (`Background.lean`) |
| Lemma 2 (`gs2.tex:802-842`) | `secantY_vecNorm_ge` (`Background.lean`) |
| Assumption 1 (`gs2.tex:854-858`) | `InFeasibleSet` (`Defs.lean`) |
| Lemma 3, Corollary 1 (`gs2.tex:865-912`) | `IsNewtonStep.dotProduct_eq_zero`, `IsQNStep.dotProduct_eq_zero`, `IsNewtonQNPair.ortho_all` (`FeasibleN2.lean`) |
| Lemma 4 (`gs2.tex:918-944`) | `IsNewtonQNPair.compMeasure_feasible` (`FeasibleN2.lean`) |
| §3.1 Assumption 2, Lemmas 5–7, Theorem 1 (`gs2.tex:1100-1903`) | `InN2Nbhd`, `n2_gamma1_le`, `feasible_combined_direction_identity`, `n2_combined_comp_norm_le`, `n2_qn_nbhd_preservation` (`Defs.lean`, `FeasibleN2.lean`) |
| §3.1 `O(n)` complexity (`gs2.tex:1905-1925`) | `feasibleN2_O_n_complexity`, `exists_feasibleN2_nonvacuity_fin_two` (`FeasibleN2Complexity.lean`) |
| §3.2 Assumption 3, Lemmas 8–9, Theorem 2 (`gs2.tex:1958-2493`) | `InNsNbhd`, `ns_gamma1_le`, `ns_combined_comp_norm_le`, `ns_qn_comp_ratio_bounds`, `ns_qn_nbhd_preservation` (`Defs.lean`, `FeasibleNs.lean`) |
| §3.2 `O(n³)` complexity (`gs2.tex:2495-2509`) | `refutes_literal_ns_contraction_without_sigma` (`InfeasibleErratum.lean`), `feasibleNs_O_n3_complexity`, `exists_feasibleNs_nonvacuity_fin_two` (`FeasibleNs.lean`) |
| §4 Infeasible neighborhood, sufficient decrease, starting point, Wright Lemmas 6.4 & 6.6, Lemma 10 (`gs2.tex:2552-2703`) | `InInfeasibleNsNbhd`, `InfSufficientDecrease`, `infeasibleStartComp`, `infeasible_xz_l1_bound`, `infeasible_newton_scaled_dir_bound`, `infeasible_newton_sufficient_decrease` (`Defs.lean`, `InfeasibleBounds.lean`) |
| §4 Lemmas 11–13, Corollary 2 (`gs2.tex:2772-3219`) | `infeasible_gamma1_le`, `infeasible_rdx_norm_le`, `infeasible_combined_scaled_dir_le`, `infeasible_combined_scaled_dir_cor` (`InfeasibleBounds.lean`) |
| §4 Theorem 3 (`gs2.tex:3227-3505`) | `refutes_literal_infeasible_upper_comp_bound` (`InfeasibleErratum.lean`), `infeasible_qn_step_inequalities` (`InfeasibleComplexity.lean`) |
| §4 Theorem 4, `O(n⁵)` complexity (`gs2.tex:3512-3599`) | `infeasible_qn_sufficient_decrease`, `infeasible_O_n5_complexity` (`InfeasibleComplexity.lean`), `exists_infeasible_nonvacuity_fin_three` (`InfeasibleNonVacuity.lean`) |
