# Formalization of `arXiv:2203.10015v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Second-Order Optimality Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive Systems*
- **Author(s)**: Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou
- **Copyright**: Copyright © 2022 Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10015v2 (`arXiv:2203.10015v2`); DOI: https://doi.org/10.1137/22m1484742; SIAM Journal on Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

**Umbrella module**: `Papers/arxiv_2203_10015.lean` (`Papers.arxiv_2203_10015`).

> **Scope and Refuted Literal Statements**: All sound definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2203.10015v2` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two statements as literally printed omit a hypothesis needed by their own proofs and are refuted by compiling Lean counterexamples under all standing and local assumptions, alongside sharp repaired theorems:
> 1. **Theorem 6.1 converse (Section 6, `main.tex:1610–1615`)**: omits first-order stationarity $\nabla_x L^\alpha(\bar{x}, \lambda) = 0$; refuted by `Papers.arxiv_2203_10015.disjunctive_unrepaired_converse_counterexample` and `Papers.arxiv_2203_10015.not_theorem_6_1_converse_unrepaired`, and repaired in `Papers.arxiv_2203_10015.isEssentialLocalMinSecondOrder_disjunctive_repaired`.
> 2. **Proposition 2.5 bipolar equality (Section 2.1, `main.tex:357–361`)**: omits $w \in T_S(z)$ in $\widehat{T}_S(z; w)^\circ = N_S^c(z; w)$; refuted when $w \notin T_S(z)$ by `VariationalAnalysis.polarCone_dirClarkeTangentCone_ne_dirClarkeNormalCone_Iic_zero` and `VariationalAnalysis.polarCone_dirClarkeTangentCone_ne_dirClarkeNormalCone_coordAxesSet`, and repaired under $w \in T_S(z)$ in `VariationalAnalysis.polarCone_dirClarkeTangentCone_eq_dirClarkeNormalCone`.
>
> See `## Formalization Notes` below for full mathematical details.

## Formalization Notes

Each discrepancy identified between the compiled source `main.tex` (`arXiv:2203.10015v2`) and Lean verification is documented below with exact source locations, mathematical explanation, compiling Lean counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and sharp repaired theorems:

1. **Missing first-order stationarity $\nabla_x L^\alpha(\bar{x}, \lambda) = 0$ in Theorem 6.1 converse (Section 6, `main.tex:1610–1615`, `arXiv:2203.10015v2`)**:
   - **Explanation**: The proof (`main.tex:1632–1635`) deduces the converse directly from Theorem 3.3 (lines 905–915) together with $\mathrm{d}^2 \delta_D(g(\bar{x}); \lambda)(\nabla g(\bar{x}) u) = 0$. However, Theorem 3.3 explicitly requires first-order stationarity $\nabla_x L^\alpha(\bar{x}, \lambda) = 0$ (Eq. (31), lines 908–909), as does the cited Gfrerer [9, Theorem 3.17]. Without $\nabla_x L^\alpha(\bar{x}, \lambda) = 0$, the critical cone $\mathcal{C}(\bar{x}) = \{u \mid \nabla g(\bar{x}) u \in T_D(g(\bar{x})),\ \langle \nabla f(\bar{x}), u \rangle \le 0\}$ contains strict first-order descent directions whenever $\nabla f(\bar{x}) \neq 0$. On $\mathbb{R}$ with $f(x) = x + \frac{1}{2} x^2$, $g = \mathrm{id}$, $D = \mathbb{R}$ (polyhedral), and $\bar{x} = 0$, every nonzero critical direction $u < 0$ satisfies all literal hypotheses with $(\alpha, \lambda) = (1, 0) \neq (0, 0)$ and $\nabla^2_{xx} L^1(0, 0)(u, u) = u^2 > 0$, yet $f(-t) = -t + \frac{1}{2} t^2 < 0 = f(0)$ for $t \in (0, 2)$, so $\bar{x} = 0$ is not a local minimizer.
   - **Lean disproofs & non-vacuity witness**: `Papers.arxiv_2203_10015.disjunctive_unrepaired_converse_counterexample` and `Papers.arxiv_2203_10015.not_theorem_6_1_converse_unrepaired` (`Papers/arxiv_2203_10015/DisjunctiveProgram.lean`), plus the 2D non-vacuity witness `Papers.arxiv_2203_10015.disjunctive_program_coordAxesSet_witness` on `EuclideanSpace ℝ (Fin 2)` with `D = coordAxesSet`.
   - **Sharp repair & downstream scope**: `Papers.arxiv_2203_10015.isEssentialLocalMinSecondOrder_disjunctive_repaired`, `Papers.arxiv_2203_10015.isEssentialLocalMinSecondOrder_disjunctive_repaired_innerFrechet`, and `Papers.arxiv_2203_10015.satisfiesQuadraticGrowthAt_disjunctive_of_gpDirSMultipliers` restore $\nabla_x L^\alpha(\bar{x}, \lambda) = 0$. Downstream results omitted: None (Theorem 6.1 is the final theorem of `arXiv:2203.10015v2`).

2. **Missing tangent-cone membership $w \in T_S(z)$ in Proposition 2.5 bipolar equality (Section 2.1, `main.tex:357–361`, `arXiv:2203.10015v2`)**:
   - **Explanation**: When $z \in S$ and $w \notin T_S(z)$, Definition 2.2 gives $\widehat{T}_S(z; w) = \mathbb{R}^n$ vacuously, while Definition 2.4 gives $N_S(z; w) = N_S^c(z; w) = \emptyset$. Thus $\widehat{T}_S(z; w) = N_S(z; w)^\circ = N_S^c(z; w)^\circ = \mathbb{R}^n$ holds unconditionally, whereas the fourth equality $\widehat{T}_S(z; w)^\circ = N_S^c(z; w)$ fails because $(\mathbb{R}^n)^\circ = \{0\} \neq \emptyset$ (matching Gfrerer–Ye–Zhou [16, Proposition 3], which assumes $N_S^c(z; w)$ is nonempty, i.e., $w \in T_S(z)$).
   - **Lean counterexamples**: `VariationalAnalysis.polarCone_dirClarkeTangentCone_ne_dirClarkeNormalCone_Iic_zero` (for `S = Set.Iic (0 : ℝ)`, `z = 0`, `w = 1`) and `VariationalAnalysis.polarCone_dirClarkeTangentCone_ne_dirClarkeNormalCone_coordAxesSet` (in 2D for `S = coordAxesSet`, `z = 0`, `w = e₀ + e₁`) in `PaperLib/Optimization/VariationalAnalysis/DirectionalNormalCone.lean`.
   - **Sharp repair & downstream scope**: Unconditional polar equalities $\widehat{T}_S(z; w) = N_S(z; w)^\circ = N_S^c(z; w)^\circ$ are proved in `VariationalAnalysis.polarCone_dirLimitingNormalCone_eq_dirClarkeTangentCone` and `VariationalAnalysis.polarCone_dirClarkeNormalCone_eq_dirClarkeTangentCone`, and the bipolar identity $\widehat{T}_S(z; w)^\circ = N_S^c(z; w)$ is proved under `w ∈ posTangentConeAt S z` in `VariationalAnalysis.polarCone_dirClarkeTangentCone_eq_dirClarkeNormalCone`. Downstream results omitted: None (the sole downstream citation in Proposition 2.6, `main.tex:370`, explicitly assumes $w \in T_S(z)$).

3. **Minor notation typo in Section 3 (`main.tex:867`, `arXiv:2203.10015v2`)**:
   - `\Lambda^p(\bar{x}) := \Lambda^s(\bar{x}; 0)` is a typographical slip for `\Lambda^p(\bar{x}) := \Lambda^p(\bar{x}; 0)`, matching lines 865–868 and $\Lambda^p(\bar{x}) \subset \Lambda^p(\bar{x}; u)$ on line 868. Formalized faithfully as `Papers.arxiv_2203_10015.gpProxMultipliers f g C xBar := gpDirProxMultipliers f g C xBar 0` in `Papers/arxiv_2203_10015/OptimalityConditions.lean`.

## Architecture & Module Map

### `PaperLib/Optimization/VariationalAnalysis/` (Section 2 Prerequisites)
- `ProximalNormal.lean` & `ProximalNormalExt.lean`: `innerProximalNormalCone`, local-to-global ball equivalence, convex agreement, generalized lineality space `Convex.linealitySpace` invariance (Eq. (5)), and finite-dimensional normal/tangent polarity (`[RoWe98 Theorem 6.28]`).
- `DirectionalTangentCone.lean`: directional regular tangent cone `dirClarkeTangentCone`, supplementary invariance lemmas on upstream `secondOrderTangentSet` (`SecondOrderTangent.lean`), closed convex cone properties, and Proposition 2.3.
- `PolyhedralVariational.lean`: `IsPolyhedralSet` (finite unions of finite closed halfspace intersections), local cone exactness Proposition 2.10, Proposition 2.11 (Eqs. (13)–(15)), polyhedral LP attainment on affine preimages, and Robinson global subregularity for polyhedral cones.
- `DirectionalNormalCone.lean`: `dirLimitingNormalCone`, `dirClarkeNormalCone`, `[GfrYeZh19 Lemma 3]`, convex directional identity Eq. (4), Proposition 2.5 (with bipolar counterexamples and sharp repair), and Proposition 2.6.
- `DirectionalProximalNormal.lean`: `dirNhd`, `dirProximalPrenormalCone`, `dirProximalNormalCone`, Eq. (7), Proposition 2.9, and convex exactness Eq. (8).
- `SecondSubderivative.lean`: `lowerGenSupportFun` (Definition 2.15), Fréchet vs. limiting normal equivalence, `lowerGenSupportFun ≤ supportFun`, Proposition 2.16, `secondSubderiv` (Definition 2.17), `[RoWe98 Example 13.8]`, Eq. (27), and Proposition 2.18.
- `DirectionalSubregularity.lean`: `HasDirMSCQWith`, `HasDirMSCQ`, `dirSubregModulus` (Definition 2.12), `HasMSCQ`, `HasDirFOSCMS` (Section 2.3, FOSCMS), `HasFOSCMS`, `[Gfr14a Lemma 2.1]`, polyhedral directional normal equalities, Proposition 2.13, and `[Gfr14a Theorem 2.6]` (`HasDirFOSCMS → HasDirMSCQ`).
- `HyperboloidMultiplier.lean`: smooth hyperboloid penalization coderivative multiplier bound (`[GfrOut16 Proposition 4.1]` / `[GfrYe Theorem 3]`).
- `DirectionalCalculus.lean` & `DirectionalSecondOrder.lean`: complete Proposition 2.14 (parts (1)–(7)), including `[GfrYeZh19 Lemma 1]`, `[BeGfrOut19 Theorem 3.1]`, `[GfrYeZh19 Proposition 5]`, and `[GfrOut16a Theorem 4]`.

### `Papers/arxiv_2203_10015/` (Sections 3–6)
- `OptimalityConditions.lean` (Section 3, Part 1 & Part 2): `(GP)` critical cone `gpCriticalCone`, Lagrangians `genLagrangian` and `lagrangian`, first- and second-order Fréchet/gradient calculus, directional and nondirectional multiplier sets (`gpDirMMultipliers`, `gpDirSMultipliers`, `gpDirProxMultipliers`, `gpMMultipliers`, `gpSMultipliers`, `gpProxMultipliers`), inclusion chain and convex equality, and Theorem 3.1 (parts (i) and (ii)).
- `SufficientOptimality.lean` (Section 3, Part 3 & Part 4): `SatisfiesQuadraticGrowthAt` (Eq. (36)), `IsEssentialLocalMinSecondOrder` (Definition 3.2), Theorem 3.3, Proposition 3.4, Lemma 3.5 (`(i) ⇔ (ii)` under directional MSCQ), Corollary 3.6, and `[Nontrivial]` witnesses in `ℝ` and `EuclideanSpace ℝ (Fin 2)`.
- `DisjunctiveSystems.lean` (Section 4 & Section 5 through Theorem 5.1): Theorem 4.1, `disjSMultipliers`, `disjMMultipliers`, `disjLinCone`, Eq. (39), and Theorem 5.1 (parts (i)–(iii) in both `HasDirMSCQWith` and exact `dirSubregModulus` forms).
- `DisjunctiveNondegeneracy.lean` (Section 5, Remark 5.2 through Corollary 5.8): Remark 5.2, weak duality identity, Corollary 5.4, Proposition 5.5, Corollary 5.6, Remark 5.7, inline domain inclusion (line 1512), Corollary 5.8, and 2D `[Nontrivial]` witnesses.
- `DisjunctiveProgram.lean` (Section 6 & formalization notes): polyhedral `G := id` evaluations from Theorem 5.1, Theorem 6.1 (parts (i) and (ii)), Theorem 6.1 converse counterexamples (`Papers.arxiv_2203_10015.disjunctive_unrepaired_converse_counterexample` and `Papers.arxiv_2203_10015.not_theorem_6_1_converse_unrepaired`), repaired converse (`Papers.arxiv_2203_10015.isEssentialLocalMinSecondOrder_disjunctive_repaired`), and a 2D `[Nontrivial]` disjunctive program witness on `coordAxesSet`.
