# Combinatorial Games on Galton–Watson Trees Involving Several-Generation-Jump Moves (`arXiv:2205.02124v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dhruv Bhasin and Moumanti Podder**, *"Combinatorial games on Galton-Watson trees involving several-generation-jump moves"*, `arXiv:2205.02124v3` (*Combinatorics and Number Theory* 13 (2024), 1–58), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2205_02124`.

## Formalization Notes

- **Title**: *Combinatorial games on Galton-Watson trees involving several-generation-jump moves*
- **Authors**: Dhruv Bhasin, Moumanti Podder
- **Source**: `arXiv:2205.02124v3` (https://arxiv.org/abs/2205.02124; DOI: https://doi.org/10.2140/cnt.2024.13.1)
- **Theorem 1.7 (`PoissonComparisons.lean`)**: The statement of Theorem 1.7 (`misere_normal_comparison_two_poisson`) matches the paper verbatim; in the proof, a minor sign slip in the source derivation is handled directly via `pgf_gamma_nl_two_poisson_lt` without altering the theorem statement.

## Source & Attribution

- **Title**: *Combinatorial games on Galton-Watson trees involving several-generation-jump moves*
- **Author(s)**: Moumanti Podder, Dhruv Bhasin
- **Copyright**: Copyright © 2022 Moumanti Podder, Dhruv Bhasin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02124 (`arXiv:2205.02124`, version `arXiv:2205.02124v3`); DOI: https://doi.org/10.2140/cnt.2024.13.1; Comb. Number Th. 13 (2024) 1-58
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built on rooted Ulam–Harris trees (`List ℕ → ℕ`, `aliveTreeGraph`, `ulamHarrisShift`, `HasInfiniteUlamHarrisRay` from `PaperLib.Probability.BranchingProcess.UlamHarrisTree`), Galton–Watson product tree measures (`gwTreeMeasure`, `HasFiniteOffspringMean`, `offspringMean`, `gwSurvivalProb` from `PaperLib.Probability.BranchingProcess.{TreeMeasure,Extinction}`), probability generating functions (`TauCeti.Probability.pgf`), and Poisson offspring laws (`ProbabilityTheory.poissonMeasure` from `Mathlib.Probability.Distributions.Poisson.Basic`).
- **Offspring generality**: General results hold for arbitrary probability measures $\mu$ on $\mathbb{N}$ satisfying the standing paper assumption $0 < \mu(\{0\}) < 1$, without imposing finite offspring mean except in the subcritical/critical extinction results where $\mathbb{E}[\chi] \le 1$ is assumed.
- **Non-theorem plot & numerical remarks**: Heuristic plot observations in Remark 6.7 ($1 < \lambda < 2$ convexity plots) and Remark 9.1 in Section 9 ($H'_k(c_k) < |F'_k(c_k)|^2$ checked numerically for a few $k > 3$) are non-theorem prose remarks rather than mathematical claims.

## Module Architecture & Source Correspondence

Umbrella entrypoint: `Papers/arxiv_2205_02124.lean` (`Papers.arxiv_2205_02124`).

| Module | Mathematical Scope & Main Results (`arXiv:2205.02124v3`) |
|:--- |:--- |
| `Papers/arxiv_2205_02124/SurvivalDifferenceMaps.lean` | PGF continuity, analyticity, derivatives, and strict monotonicity on $[0, 1]$; IVT fixed-point comparison lemmas; recursive survival-difference functions $F_i$ (`jumpF`) and unique fixed points $c_i$ (`jumpFixedPt`, `existsUnique_jumpFixedPt`, Lemma 2.2). |
| `Papers/arxiv_2205_02124/FixedPointFunctions.lean` | Recursive normal and misère combinators $g_j$ (`jumpNormalComb`), $\gamma_j$ (`jumpMisereComb`), domains $\mathcal{D}_j, \mathcal{D}'_j$, fixed-point maps $H_k$ (`jumpNormalMap`) and $J_k$ (`jumpMisereMap`), monotonicity on $[0, c_{k-1}]$, Lemma 4.1, Corollary 4.2, and unique misère intersection $\hat{c}_k$ (`jumpMisereFixedPt`). |
| `Papers/arxiv_2205_02124/KJumpGames.lean` | Bounded proper-descendant neighborhoods $\Gamma_i(u)$ (`jumpDescendantsFinset`) and geodesic distance in `aliveTreeGraph`; history-dependent strategies (`JumpStrategy`), normal and misère winning/losing/draw sets (`normalWin`, `normalLose`, `normalDraw`, `misereWin`, `misereLose`, `misereDraw`) and finite-round refinements (`*In`); compactness (`normalWin_eq_iUnion`, `normalLose_eq_iUnion`, Lemma 2.1, plus misère compactness); optimal minimax duration `normalDuration`. |
| `Papers/arxiv_2205_02124/JumpGameClasses.lean` | Subtree shift invariance under `ulamHarrisShift`, product $\sigma$-algebra measurability of all game outcome events and `normalDuration`, and refined vertex classes $\mathcal{C}_{i,j,n}$ (`jumpClassC`) and $\mathcal{D}_{i,j,n}$ (`jumpClassD`). |
| `Papers/arxiv_2205_02124/TreeRecurrences.lean` | Root outcome and class probabilities (`nl`, `nw`, `nd`, `ml`, `mw`, `md`, `*In`, `probC`, `probD`), root–subtree disintegration under `gwTreeMeasure`, finite-horizon PGF recurrences, and the limit $2$-GFSTA state system (`jumpClassCLim`, `probCLim`, Equations (1.1)–(1.4)). |
| `Papers/arxiv_2205_02124/TreeProbabilities.lean` | Closed-form class-probability combinators (`probC_eq_jumpNormalComb`, Lemma 2.3, and misère analogue `probD_eq_jumpMisereComb`), Theorem 1.1 (`nl_isLeast_fixedPt`, `nw_eq_one_sub_jumpF`) and Holroyd–Martin $k=1$ equivalence, Theorem 1.2 (`ml_isLeast_fixedPt`, `mw_eq_one_sub_jumpF_add`), Theorem 1.3 (`measureReal_zero_lt_nl`, `nl_le_jumpFixedPt`, `ml_le_jumpMisereFixedPt`, `nd_pos_iff_nl_lt_jumpFixedPt`, `md_pos_iff_ml_lt_jumpMisereFixedPt`), and zero-draw criteria for $\mathbb{E}[\chi] \le 1$. |
| `Papers/arxiv_2205_02124/PoissonFixedPoints.lean` | Global real extensions $F_{i,\lambda}$ (`extPoissonF`) and Poisson fixed points $c_{k,\lambda}$ (`cPoisson`), implicit-function-theorem $C^\infty$ smoothness and strict decrease in $\lambda$ (`cPoisson_strictAntiOn`, `deriv_cPoisson_two`), Lemma 5.2, and $\lambda \to \infty$ asymptotics of $c_{k,\lambda}$ and $F_{j,\lambda}(c_{k,\lambda})$. |
| `Papers/arxiv_2205_02124/PoissonAsymptotics.lean` | Inductive partial-derivative expansion of $g_{k,\lambda}$ (Lemma 5.1, `deriv_jumpNormalComb_poisson`), slope divergence $H'_{k,\lambda}(c_{k,\lambda}) \to \infty$, and Theorem 1.4 (`normal_draw_probab_limit_poisson`). |
| `Papers/arxiv_2205_02124/PoissonTwoJumpEta.lean` | Analysis of $\eta_\lambda = \lambda c_{2,\lambda}$ (`etaPoisson`, `etaPeakLambda`, Lemma 6.1), certified rational enclosures, strict increase of $\lambda \mapsto H'_{2,\lambda}(c_{2,\lambda})$ on $[1, \infty)$ (`strictMonoOn_deriv_jumpNormalMap_two_cPoisson`), and the unique critical slope threshold $\lambda_c \approx 2.41$ (`lambdaCrit`). |
| `Papers/arxiv_2205_02124/PoissonTwoJumpSubintervals.lean` | Auxiliary functions $\alpha_\lambda, \beta_\lambda$, second-derivative bracket decomposition $A_1, \dots, A_8$ (`deriv2_jumpNormalMap_two_poisson_eq`), threshold points $0 < \delta_\lambda < \gamma_\lambda$ (`deltaPoisson`, `gammaPoisson`) with IFT derivative, Lemma 6.6 (`convexity_lem_5`), and positivity of $H''_{2,\lambda}$ on $[0, \gamma_\lambda]$ for $\lambda \ge 2$. |
| `Papers/arxiv_2205_02124/PoissonTwoJumpPhase.lean` | Subinterval convexity estimates on $(\gamma_\lambda, c_{2,\lambda}]$: Lemma 6.2 (`convexity_lem_1`), Lemma 6.3 (`convexity_lem_2`), Lemma 6.4 (`convexity_lem_3`), and Lemma 6.5 (`convexity_lem_4`). Combines these with the $[0, \gamma_\lambda]$ bounds to establish strict convexity of $H_{2,\lambda}$ on $[0, c_{2,\lambda}]$ for $\lambda \ge 2$ (`strictConvexOn_jumpNormalMap_two_poisson`) and Theorem 1.5 (`poisson_two_jump_normal_phase_transition`). |
| `Papers/arxiv_2205_02124/PoissonComparisons.lean` | Super-polynomial decay precursor (Lemma 7.1, `jumpNormalMap_two_poisson_div_pow_lt`), Theorem 1.6 (`tendsto_pow_mul_nl_two_poisson_zero`), Theorem 1.7 (`misere_normal_comparison_two_poisson`), Remark 1.8 (`tendsto_pow_mul_ml_two_poisson_zero`), and Theorem 1.9 (`compare_one_vs_two_poisson`). |
| `Papers/arxiv_2205_02124/ExpectedDuration.lean` | Expected optimal normal duration $\mathbb{E}[T]$ (`expectedNormalDuration`), tail-sum identity $\sum_{n \ge 1} \mathrm{nd}_k^{(n)}$, and Theorem 1.10 (general-$k$ finite-expectation theorem `expectedNormalDuration_lt_top_of_max_deriv_lt_one`, explicit $k = 2, 3$ inequalities $H'_k(c_k) < |F'_k(c_k)|^2$, and `expectedNormalDuration_lt_top_two`, `expectedNormalDuration_lt_top_three`). |
