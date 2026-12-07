# Limit Case of Hardy–Littlewood–Sobolev Inequality for Martingales

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Dmitry Yarcev, *Limit case of Hardy-Littlewood-Sobolev inequality for martingales* (`arXiv:2212.12080v1`).

## Source & Attribution

- **Title**: *Limit case of Hardy-Littlewood-Sobolev inequality for martingales*
- **Author(s)**: Dmitry Yarcev
- **Copyright**: Copyright © 2022 Dmitry Yarcev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12080 (`arXiv:2212.12080v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2212_12080` and are exported by `Papers/arxiv_2212_12080.lean`:

- [`NumericalInequality.lean`](Papers/arxiv_2212_12080/NumericalInequality.lean) — Section 7 (Lemma 7.1 and Lemma 7.2, equations (7.1)–(7.2)) and Theorem 2.3 (equations (2.4)–(2.8)): the non-singularity lemma (`non_singular_rpow_gap`), component bounds (`sum_rpow_le_gap`, `sum_mul_rpow_le_gap`), and the four-sequence numerical inequality (`numerical_inequality`).
- [`RieszPotential.lean`](Papers/arxiv_2212_12080/RieszPotential.lean) — Sections 2–4: atomic subalgebras and filtrations (`IsAtomicSubalgebra`, `IsAtomicFiltration`), averaging and atom-measure multiplication operators (`condExpOp`, `atomMulOp`), the martingale Riesz potential (`rieszPotentialPartial`, `rieszPotential`, equation (2.1)), the formally conjugate Riesz potential (`conjRieszPotentialPartial`, `conjRieszPotential`, equation (3.1)), Lemma 3.1, formal conjugacy (`integral_rieszPotentialPartial_mul_eq`), Section 4 truncation identities (`martingale_conjRieszPotentialPartial`), and the martingale Hardy and $\mathrm{BMO}$ spaces (`martingaleMaxENN`, `h1Norm`, `MemH1`, `bmoSeminorm`, `MemBMO`).
- [`SingleStepModel.lean`](Papers/arxiv_2212_12080/SingleStepModel.lean) — Sections 5–6 and Section 8 (equations (8.3)–(8.4)): conditional subspaces (`condMeasure`, `condFiltration`), single-step atom fragments (`stepProb`, `stepFragX`, `stepFragY`, `stepFragA`), verification of equations (2.4)–(2.7) including Lemma 6.1 (`stepFragX_non_singularity`) and Lemma 6.2 (`stepFragA_holder_bound`), shift identity (`conjRieszPotentialPartial_sub_first_ae_eq`), and three-summand single-step $L^p$ induction estimates (`setIntegral_tailSummandsAbs_rpow_le`, `setIntegral_add_rpow_le_three_summands`).
- [`ConjugateContinuity.lean`](Papers/arxiv_2212_12080/ConjugateContinuity.lean) — Section 3 (Theorem 3.1, equation (3.2)), Section 4, and Section 8 (equation (8.2)): inductive $L^p$ estimate for truncated conjugate Riesz potentials (`conjRieszPotentialPartial_rpow_integral_le`), Theorem 3.1 establishing $L^p$ and almost-everywhere convergence and $H_1 \to L^p$ continuity of $I'_\alpha$ (`conjRieszPotentialLimit`, `conjRieszPotential_continuous_H1_to_Lp`), and the $L^p \to L^p$ corollary via Doob's $L^p$ maximal inequality (`conjRieszPotential_eLpNorm_le_of_memLp`).
- [`H1BMODuality.lean`](Papers/arxiv_2212_12080/H1BMODuality.lean) — Section 2 and Section 8: $H_1$–$\mathrm{BMO}$ duality bound (`bmoSeminorm_le_of_h1_pairing`) proved via atom-localized truncations and Doob's $L^2$ maximal inequality.
- [`MainTheorems.lean`](Papers/arxiv_2212_12080/MainTheorems.lean) — Section 2 (Theorem 2.2, equation (2.3)) and Section 8: $L^r$ convergence of the Riesz potential partial sums (`rieszPotentialLimit`) and Theorem 2.2 (`rieszPotential_continuous_Lp_to_BMO`), proving $\mathrm{BMO}$ convergence and $\|I_\alpha[F]\|_{\mathrm{BMO}} \leq C(r) \|F\|_{L^r}$ for $\alpha = 1 / r$ and $1 < r < \infty$.
- [`Counterexample.lean`](Papers/arxiv_2212_12080/Counterexample.lean) — Section 9: construction of a decreasing nested atom sequence (`nestedAtomSeq`) and $L^1$-normalized martingale (`counterexampleMartingale`) proving that the partial sums of $I'_\alpha$ are not uniformly bounded from $L^1$ to $L^p$ (`not_uniformly_bounded_conjRieszPotential_L1_to_Lp`) and the formal conjugates are not uniformly bounded from $L^{p'}$ to $L^\infty$ (`not_uniformly_bounded_rieszPotential_Lp_to_Linfty`) on any atomless probability space with a point-separating atomic filtration.

## Scope

- Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- Theorem 2.1 (equation (2.2), the non-limit $L^p \to L^q$ martingale Hardy–Littlewood–Sobolev inequality for $1 < p < q < \infty$) is cited as background in Section 2 of the source preprint from Stolyarov and Yarcev (2022) and is not needed in the proofs of the paper's results.

## Formalization Notes

- **Domain of Theorem 3.1**: In Section 3 of `main.tex`, the first sentence of Theorem 3.1 and equation (3.2) state that $I'_\alpha$ maps $H_1(\mathfrak{X})$ continuously into $L_p(\mathfrak{X})$ with $\|I'_\alpha[F]\|_p \leq C \|F^*\|_1$, whereas the second sentence writes $F \in L_p(\mathfrak{X})$. In `ConjugateContinuity.lean`, `conjRieszPotential_continuous_H1_to_Lp` is proved for all $F \in H_1(P, \mathcal{F})$ (`MemH1 P ℱ F`), which strictly contains $L_p(P)$ on a probability space by Doob's $L^p$ maximal inequality (`memH1_of_memLp`), and `conjRieszPotential_eLpNorm_le_of_memLp` provides the corresponding $L^p \to L^p$ corollary.
- **Section 7 derivative threshold**: In Section 7 of `main.tex` (proof of Theorem 2.3), when showing that $\int_0^\theta \bigl((p-1)(1+t)^{p-2} - \frac{3\mu(p-1)}{p C^{1/p}}\bigr)\,dt \geq 0$ for $0 < \theta < 2$, the preprint writes the condition $(p-1)\max(1, 3^{p-2}) \geq \frac{3\mu(p-1)}{p C^{1/p}}$. For $1 < p < 2$, the function $t \mapsto (1+t)^{p-2}$ is decreasing on $[0, 2]$ with minimum $3^{p-2} < 1$, so non-negativity of the integrand on $[0, 2]$ requires $\min(1, 3^{p-2})$ in place of $\max(1, 3^{p-2})$. The formalization in `NumericalInequality.lean` uses $\min(1, 3^{p-2})$, completing the reduction to the non-singular case for all $p > 1$.
