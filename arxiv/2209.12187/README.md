# The Dynamic Behavior of Conjugate Multipliers on Some Reflexive Banach Spaces of Analytic Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhen Rong, *The dynamic behavior of conjugate multipliers on some reflexive Banach spaces of analytic functions*, `arXiv:2209.12187v2` (1 June 2023; `main.tex`).

## Source & Attribution

- **Title**: *The dynamic behavior of conjugate multipliers on some reflexive Banach spaces of analytic functions*
- **Author(s)**: Zhen Rong (College of Statistics and Mathematics, Inner Mongolia University of Finance and Economics, Hohhot)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.12187 (`arXiv:2209.12187v2`, 1 June 2023); arXiv math.FA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2209_12187.lean` and `Papers/arxiv_2209_12187/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2209.12187v2` (1 June 2023). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Let $\Omega \subseteq \mathbb{C}$ be a nonempty open connected domain and let $X \ne \{0\}$ be a reflexive complex Banach space of analytic functions on $\Omega$ (`Papers.arxiv_2209_12187.IsAnalyticFunctionSpace X Ω`) such that:

1. Every point evaluation $k_\lambda : X \to \mathbb{C}$, $k_\lambda(f) = f(\lambda)$ ($\lambda \in \Omega$), is continuous on $X$.
2. Every bounded analytic function $\psi : \Omega \to \mathbb{C}$ defines a continuous linear multiplication operator $M_\psi : X \to X$, $(M_\psi f)(z) = \psi(z) f(z)$, with $\|M_\psi\| \le \sup_{z \in \Omega} |\psi(z)|$.

For any nonconstant bounded analytic function $\varphi : \Omega \to \mathbb{C}$, **Theorem 1.1** (`Papers.arxiv_2209_12187.tfae_precomp_analyticMulCLM`, `Papers.arxiv_2209_12187.tfae_precomp_of_forall_apply_eq_mul`) proves that the following four properties of the Banach-space conjugate operator $M_\varphi^* : X^* \to X^*$ (`ContinuousLinearMap.precomp ℂ`) are equivalent:

1. $M_\varphi^*$ is hypercyclic (`Papers.arxiv_2209_12187.IsHypercyclic`);
2. $M_\varphi^*$ is topologically mixing (`Papers.arxiv_2209_12187.IsTopologicallyMixing`);
3. $M_\varphi^*$ is chaotic in the sense of Devaney (`Papers.arxiv_2209_12187.IsDevaneyChaotic`);
4. $\varphi(\Omega) \cap \mathbb{T} \ne \emptyset$, where $\mathbb{T} = \{w \in \mathbb{C} : |w| = 1\}$ (`Metric.sphere (0 : ℂ) 1`).

This generalizes the Hilbert-space characterizations of Godefroy and Shapiro (*J. Funct. Anal.* **98** (1991), Theorems 4.5, 4.9, and 6.2) to reflexive Banach spaces of analytic functions.

In **Example 2.8**, the hypotheses of Theorem 1.1 are verified for the classical disc Hardy spaces $H^p(\mathbb{D})$ (`Complex.DiskHardySpace p`) on the open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ (`Metric.ball (0 : ℂ) 1`):

- Continuity of interior point evaluations ($1 \le p < \infty$) via Hölder/Jensen reduction to radial $L^1$ means and Cauchy's integral formula on concentric circles $|z| < r < R < 1$;
- Boundedness of analytic multiplication operators $M_\psi : H^p(\mathbb{D}) \to H^p(\mathbb{D})$ with $\|M_\psi\| \le \sup_{z \in \mathbb{D}} |\psi(z)|$;
- Reflexivity of $H^p(\mathbb{D})$ for $1 < p < \infty$ via uniform convexity and Milman–Pettis (`Papers.arxiv_2209_12187.DiskHardySpace.surjective_inclusionInDoubleDual`);
- Full dynamical characterization of $M_\varphi^* : (H^p(\mathbb{D}))^* \to (H^p(\mathbb{D}))^*$ for $1 < p < \infty$ (`Papers.arxiv_2209_12187.DiskHardySpace.tfae_precomp_mulOp`), together with concrete formalized realizations across unit-circle regimes ($\varphi(z) = 2z$, $\varphi(z) = z + 1/2$, $\varphi(z) = z/2$, $\varphi(z) = z + 3$) and a joint-hypothesis non-vacuity witness (`Papers.arxiv_2209_12187.DiskHardySpace.exists_nontrivial_reflexive_analyticFunctionSpace_isHypercyclic_precomp`).

## Section-to-Module Mapping

All declarations below reside inside `namespace Papers.arxiv_2209_12187` (with Hardy-space items in subnamespace `DiskHardySpace`).

| Source section / item (`arXiv:2209.12187v2`) | Lean module | Key declarations (`Papers.arxiv_2209_12187.*`) |
|:--- |:--- |:--- |
| Section 1, dynamical definitions (`main.tex:329`) | `Papers/arxiv_2209_12187/Defs.lean` | `IsHypercyclic`, `IsTopologicallyTransitive`, `IsTopologicallyMixing`, `IsDevaneyChaotic` |
| Section 1, Theorem 1.1 & Section 2 proof (`main.tex:338–348, 431–469`) | `Papers/arxiv_2209_12187/Defs.lean`, `Papers/arxiv_2209_12187/ConjugateMultipliers.lean` | `analyticMulCLM`, `precomp_pointEvalCLM_of_forall_apply_eq_mul`, `precomp_analyticMulCLM_pointEvalCLM`, `tfae_precomp_analyticMulCLM`, `isHypercyclic_precomp_analyticMulCLM_iff`, `isTopologicallyMixing_precomp_analyticMulCLM_iff`, `isDevaneyChaotic_precomp_analyticMulCLM_iff`, `tfae_precomp_of_forall_apply_eq_mul`, `isHypercyclic_precomp_of_forall_apply_eq_mul_iff`, `isTopologicallyMixing_precomp_of_forall_apply_eq_mul_iff`, `isDevaneyChaotic_precomp_of_forall_apply_eq_mul_iff` |
| Section 2, Definition 2.1 — set annihilators $A^\perp$ and $F^\perp$ (`main.tex:360–368`) | `Papers/arxiv_2209_12187/Defs.lean`, `Papers/arxiv_2209_12187/Preliminaries.lean` | `setAnnihilator`, `setPreannihilator`, `doubleSetAnnihilator`, `setAnnihilator_closure_eq`, `setAnnihilator_eq_orthogonalBilin_span`, `setPreannihilator_eq_orthogonalBilin_span`, `setPreannihilator_closure_eq`, `doubleSetAnnihilator_eq_orthogonalBilin_span` |
| Section 2, Proposition 2.2 — reflexivity iff norm-closed subspaces of $X^*$ are weak$^*$-closed (`main.tex:374–376`) | `Papers/arxiv_2209_12187/Preliminaries.lean` | `isReflexiveBanach_iff_forall_isClosed_weakStar`, `isReflexiveBanach_iff_forall_isClosed_toWeakDual_image` |
| Section 2, Proposition 2.3 — double annihilator $F^{\perp\perp}$ as weak$^*$-closed span (`main.tex:380–382`) | `Papers/arxiv_2209_12187/Preliminaries.lean` | `doubleSetAnnihilator_eq_weakStarClosure_span`, `doubleSetAnnihilator_eq_self_of_isClosed_weakStar` |
| Section 2, Proposition 2.4 — identity principle on open connected $\Omega \subseteq \mathbb{C}$ (`main.tex:386–392`) | `Papers/arxiv_2209_12187/Preliminaries.lean` | `eqOn_zero_iff_accPt_zeros` |
| Section 2, Proposition 2.5 — Godefroy–Shapiro mixing and chaos criteria (`main.tex:396–405`) | `Papers/arxiv_2209_12187/Preliminaries.lean` | `godefroyShapiro_isTopologicallyMixing_and_isHypercyclic`, `godefroyShapiro_isDevaneyChaotic` |
| Section 2, Lemma 2.6 — norm density of $\mathrm{span}\{k_\lambda : \lambda \in \Lambda\}$ in $X^*$ (`main.tex:409–419`) | `Papers/arxiv_2209_12187/Defs.lean`, `Papers/arxiv_2209_12187/Preliminaries.lean` | `IsAnalyticFunctionSpace`, `pointEvalCLM`, `dense_span_pointEvalCLM_of_accPt` |
| Section 2, Remark 2.7 — separability of $X^*$ (`main.tex:425–427`) | `Papers/arxiv_2209_12187/Preliminaries.lean` | `separableSpace_strongDual_of_isAnalyticFunctionSpace` |
| Section 2, Example 2.8 — $H^p(\mathbb{D})$ point evaluations, bounded multipliers, and reflexivity (`main.tex:473–526`) | `Papers/arxiv_2209_12187/HardySpaces.lean` | `DiskHardySpace.instIsAnalyticFunctionSpace`, `DiskHardySpace.tendsto_apply_of_tendsto`, `DiskHardySpace.continuous_eval`, `DiskHardySpace.pointEvalCLM_eq_evalCLM`, `DiskHardySpace.exists_mulOp_le_sSup`, `DiskHardySpace.surjective_inclusionInDoubleDual` |
| Section 1 & Example 2.8 — $H^p(\mathbb{D})$ ($1 < p < \infty$) characterization, concrete symbols & non-vacuity (`main.tex:350, 527–528`) | `Papers/arxiv_2209_12187/HardyConjugateMultipliers.lean` | `DiskHardySpace.mulOp_eq_analyticMulCLM`, `DiskHardySpace.tfae_precomp_mulOp`, `DiskHardySpace.isHypercyclic_precomp_mulOp_iff`, `DiskHardySpace.isTopologicallyMixing_precomp_mulOp_iff`, `DiskHardySpace.isDevaneyChaotic_precomp_mulOp_iff`, `DiskHardySpace.isHypercyclic_precomp_mulOp_twoMulSymbol`, `DiskHardySpace.isHypercyclic_precomp_mulOp_addHalfSymbol`, `DiskHardySpace.not_isHypercyclic_precomp_mulOp_halfMulSymbol`, `DiskHardySpace.not_isHypercyclic_precomp_mulOp_addThreeSymbol`, `DiskHardySpace.exists_nontrivial_reflexive_analyticFunctionSpace_isHypercyclic_precomp` |
