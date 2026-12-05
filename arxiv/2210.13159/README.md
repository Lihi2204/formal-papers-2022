# Formalization of *Towards an Understanding of Long-Tailed Runtimes of SLS Algorithms* (`arXiv:2210.13159v1`)

Lean 4 formalization of Jan-Hendrik Lorenz and Florian Wörz, *Towards an Understanding of Long-Tailed Runtimes of SLS Algorithms* (`arXiv:2210.13159v1`, 2022), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

**Scope summary:** All sound definitions, preliminaries, Johnson $S_B$ and three-parameter lognormal theory (including upstream library extraction to `PaperLib.Probability.Distributions.JohnsonSB`), usefulness of restarts for long-tailed distributions, asymptotic log-binomial / ratio-of-binomials theorems, the Schöning random walk (`SRWA`) Markov chain model, sound fixed-$L$ expected-runtime decompositions, restarted `SRWA` recursion, and asymptotic Johnson $S_B$ distributional theorems for the random variables $\boldsymbol{P}$, $\boldsymbol{Q}$, and $\boldsymbol{R}$ are proved in Lean 4. At the same time, nine key fixed-$L$ expected-runtime decomposition claims in Section 4.3 and Appendix A of `arXiv:2210.13159v1` are mathematically false under the paper's standing hypotheses; each is formally refuted in Lean 4 on explicit $2$-CNF witnesses satisfying all standing and local hypotheses (proved jointly inhabited in `Papers.arxiv_2210_13159.standing_nonvacuity`), and the downstream informal synthesis theorem in Section 4.5 (`main.tex:3023-3025`) that relies on those refuted decompositions is omitted rather than proved conditionally on a false statement.

## Source & Attribution

- **Title**: *Towards an Understanding of Long-Tailed Runtimes of SLS Algorithms*
- **Author(s)**: Jan-Hendrik Lorenz, Florian Wörz
- **Copyright**: Copyright © 2022 Jan-Hendrik Lorenz, Florian Wörz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13159 (`arXiv:2210.13159v1`); arXiv cs.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All nine disproofs below are proved under standard Lean axioms alone on explicit $2$-CNF instances (`exampleBaseFormula`, `unitElimFormula`, and logically entailed disjoint clause sets `witnessLy`, `witnessLxy`, `witnessLempty` lying in the width-$2$ resolution closure `resClosure 2 F \ F`). Joint satisfaction of all standing hypotheses of Section 4 is verified in `Papers.arxiv_2210_13159.standing_nonvacuity`.

1. **Lemma (`lem:LemmaWithSimpleEquation`, `main.tex:2436-2444`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.lemmaWithSimpleEquation_disproof`.
2. **Lemma (`lem:LemmaWithCZwoUndQ`, `main.tex:2497-2519`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.lemmaWithCZwoUndQ_disproof`.
3. **Corollary (`cor:ExpressionEAnaDone`, `main.tex:2544-2550`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.expressionEAnaDone_disproof`.
4. **Proposition (`recap:InfiniteCaseDone`, `main.tex:2559-2593`, and informal `prop:InfiniteCaseInformal`, `main.tex:2272-2293`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.infiniteCaseDone_disproof`.
5. **Equation (`eq:FirstIntroQ` / Subsection `sec:CaseSc1`, `main.tex:3316-3322`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.eqFirstIntroQ_disproof`.
6. **Subsection `sec:CaseSk0` identity (`main.tex:3328-3350`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.caseSk0_disproof`.
7. **Proposition (`recap:Finite`, Appendix A.3, `main.tex:3360-3391`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.recapFinite_disproof`.
8. **Proposition (`recap:FiniteCaseDone`, `main.tex:2635-2666`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.recapFiniteCaseDone_disproof` (refuting both exact equality and any constant-scaling relation $\mathrm{LHS} = \Phi(\mathrm{RHS})$).
9. **Theorem (`recap:expectation_distribution`, `main.tex:2682-2706`, `arXiv:2210.13159v1`)** — refuted by `Papers.arxiv_2210_13159.recapExpectationDistribution_disproof` (refuting both exact equality and any nondegenerate affine scaling $a \cdot \mathrm{RHS} + b$ with $a \neq 0$, since $\mathrm{LHS} < \infty$ while $\mathrm{RHS} = \infty$).

Downstream results omitted (depend on refuted `recap:expectation_distribution`): The unlabelled synthesis theorem in Section 4.5 (`\begin{mainresult}`, `main.tex:3023-3025`, `arXiv:2210.13159v1`), which summarizes the expected runtime $\mathrm{ER}_L$ via the refuted decomposition `recap:expectation_distribution`. (The individual asymptotic Johnson $S_B$ theorems for $\boldsymbol{P}$, $\boldsymbol{Q}$, and $\boldsymbol{R}$ in Section 4.4 are independently sound and fully proved in `RandomVariables.lean`.)

## Formalization Notes

### Mathematical Details of the Refuted Section 4.3 / Appendix A Claims

All counterexamples use the $2$-variable $2$-CNF formulas
$F_0 = \{(\bar x \lor y), (x \lor y), (x \lor \bar y)\}$ (`exampleBaseFormula`) and
$U_0 = \{(x \lor y), (\bar x \lor y)\}$ (`unitElimFormula`), together with width-$2$ resolution
consequences $L_1 = \{(y)\}$ (`witnessLy`), $L_2 = \{(x), (y)\}$ (`witnessLxy`), and $L_0 = \emptyset$
(`witnessLempty`), all disjoint from the base formula (`Papers.arxiv_2210_13159.standing_nonvacuity`).

- **`lem:LemmaWithSimpleEquation` (`main.tex:2436-2444`):** Conditioning the walk on $F \cup L$ to
  never select a clause from $L$ during the first $i$ steps reweights each trajectory by
  $\prod_{j=1}^{i} |\mathrm{UNSAT}_F(\gamma_{j-1})| / |\mathrm{UNSAT}_{F \cup L}(\gamma_{j-1})|$,
  which depends on the intermediate states visited. Consequently, the conditional probability of
  terminating at step $i$ differs from the unconditioned base-formula probability $C_1$. On
  $(F_0, L_1)$ from $\alpha = (\text{true}, \text{false})$ at $i = 3$, the conditioning event has
  positive probability while the LHS equals $3/22$ and $C_1 = 1/4$
  (`Papers.arxiv_2210_13159.lemmaWithSimpleEquation_disproof`).
- **`lem:LemmaWithCZwoUndQ` (`main.tex:2497-2519`):** In the law of total probability over the
  assignment $\gamma$ reached after $k - 1$ flips, summing only over falsifying assignments of $F$
  omits the absorbing branch where `SRWA` has already reached a satisfying assignment of $F$ before
  step $k$ (where $\mathrm{Sel}(k) = 0$ holds with probability $1$). On $(F_0, L_1)$ from
  $\alpha = (\text{true}, \text{false})$ at $k = 2$, the LHS is $3/4$ while the stated RHS is $1/4$
  (`Papers.arxiv_2210_13159.lemmaWithCZwoUndQ_disproof`).
- **`cor:ExpressionEAnaDone` (`main.tex:2544-2550`) & `recap:InfiniteCaseDone` / `prop:InfiniteCaseInformal` (`main.tex:2272-2293, 2559-2593`):**
  Combining the two steps above produces strict discrepancies on $(F_0, L_1, \alpha_{\mathrm{TF}})$:
  at $i = 3$, $\mathcal{E} = 3/64 \neq 1/128$ (`Papers.arxiv_2210_13159.expressionEAnaDone_disproof`),
  and summing over $i \in \mathbb{N}_0$ yields $\mathcal{I} \ge 25/64 > 5/16 \ge \mathrm{RHS}$
  (`Papers.arxiv_2210_13159.infiniteCaseDone_disproof`).
- **`eq:FirstIntroQ` (`main.tex:3316-3322`) & `sec:CaseSk0` (`main.tex:3328-3350`):** Appendix A.1–A.2
  identifies $\mathbb{P}_L[\mathrm{Sel}(c+1) = 1 \mid \dots]$ with $\boldsymbol{Q}$ (defined with
  $\mathrm{Sel}(k) = 0$) and $\mathbb{P}_L[\mathrm{Sel}(k) = 0 \mid \dots]$ with $\boldsymbol{R}$
  (defined with $\mathrm{Sel}(c+1) = 1$). On $(F_0, L_2)$ from $\alpha = (\text{false}, \text{false})$
  at $c = 0, k = 1$, these probabilities are $2/3$ and $1/3$, refuting both equalities
  (`Papers.arxiv_2210_13159.eqFirstIntroQ_disproof`, `Papers.arxiv_2210_13159.caseSk0_disproof`).
- **`recap:Finite` (`main.tex:3360-3391`):** In addition to the omitted absorbing states, the product
  repeats $C_4(\alpha, c, \gamma)$ across all indices $k \in \{1, \dots, c\}$ and factorizes
  $\mathbb{P}_L[\mathrm{FirstSel}(c+1) \mid A(\alpha)]$ incorrectly. On $(F_0, L_1, \alpha_{\mathrm{TF}})$,
  $\mathrm{ER}_L(A(\alpha)) = 17/9 > 43/24 \ge \mathrm{RHS}$
  (`Papers.arxiv_2210_13159.recapFinite_disproof`).
- **`recap:FiniteCaseDone` (`main.tex:2635-2666`):** Dropping the additive $c + 1$ flip count and
  constants $C_3, C_4$ via $\cong$ collapses the RHS to $0$ on $(U_0, L_1, \alpha_{\mathrm{FF}})$
  (because flipping $y$ immediately satisfies $U_0 \cup L_1$, making the residual expected runtime $0$),
  whereas the true finite-case contribution satisfies $\mathcal{F} \ge 1/2$. Comparing $L_1$ and
  $L_0 = \emptyset$ (where both sides equal $0$) rules out any functional rescaling $\mathrm{LHS} = \Phi(\mathrm{RHS})$
  (`Papers.arxiv_2210_13159.recapFiniteCaseDone_disproof`).
- **`recap:expectation_distribution` (`main.tex:2682-2706`):** Dropping the decaying factor $C_1 \cdot i$
  from the infinite-case sum yields $\sum_{i=0}^{\infty} \prod_{k=1}^{i} (\sum_{\gamma : F(\gamma)=0} \boldsymbol{Q})$.
  On $(F_0, \emptyset, \alpha_{\mathrm{FF}})$, $\boldsymbol{Q} = 1$ at every step, so the RHS diverges
  to $+\infty$ while $\mathrm{ER}_{\emptyset}(A(\alpha_{\mathrm{FF}})) < \infty$
  (`Papers.arxiv_2210_13159.recapExpectationDistribution_disproof`).

### Conjectures and Experimental Sections

- **Conjectures (`conj:strong`, `main.tex:1657-1660`; `conj:weak`, `main.tex:1692-1695`; Section 3.3 restarts conjecture, `main.tex:1937-1939`):**
  Formalized as explicit `Prop` predicates `StrongConjecture` and `WeakConjecture` in `ProbabilityPrelim.lean`, with the implication from `WeakConjecture` to `RestartsUseful` proved in `Restarts.lean` (`restartsUseful_of_weakConjecture`).
- **Empirical experiments (Section 3.2, `main.tex:1385-1655`):** Experimental benchmark plots and solver evaluations (`Figures 3–5`, `tikz-SB/*.pdf`) carry no mathematical theorem obligations; Algorithm 1 (`algo:main`), Algorithm 2 (`algo:res`), and the parametric bootstrap test Algorithm 3 (`algo:bootstrap`) are formalized in `RandomVariables.lean`.

## Module Structure

### Upstream Library (`PaperLib/`)

- `PaperLib/Probability/Distributions/JohnsonSB.lean`: Four-parameter Johnson $S_B$ density and measure (`johnsonSBPDFReal`, `johnsonSBMeasure`), CDF, logit-normal characterization, positive multiplicative scaling, three-parameter shifted lognormal family (`shiftedLogNormalMeasure`), reciprocal closure of lognormal (`logNormalMeasure_map_inv`), Wicksell–Johnson reciprocal-sum bridge (`map_inv_add_logNormalMeasure`), long-tailedness of lognormal via Mills' ratio (`isLongTailed_cdf_logNormalMeasure`), embedded-model convergence of Johnson $S_B$ to shifted lognormal as $\alpha \to 0^+$ (`tendsto_johnsonSBPDFReal_shiftedLogNormalPDFReal`, `tendsto_cdf_johnsonSBMeasure_shiftedLogNormalMeasure`, `tendsto_probabilityMeasure_johnsonSBMeasure_shiftedLogNormalMeasure`), and Cheng's reparametrized log-likelihood derivative at $0$ (`hasDerivAt_sbReparamLogLik_zero`).

### Paper Package (`Papers/arxiv-2210.13159/`)

- `Papers/arxiv-2210.13159.lean`: Package re-export module.
- `Papers/arxiv-2210.13159/LogicDefs.lean`: Boolean CNF logic, width-$w$ resolution closure (`def:width-w-res`, `resClosure`), unsatisfied-clause partitions (`def:UNSAT`, `unsatClausesWithVar`, `unsatClausesWithoutVar`), and `exampleBaseFormula_nonvacuity`.
- `Papers/arxiv-2210.13159/ProbabilityPrelim.lean`: Conditional probability/expectation random variables (`def:KomplizierteWahrscheinlichkeit`, `def:KomplizierterErwartungswert`), two-dice example (`two_dice_condExpRV_eq`), laws of total probability and expectation, chain rule (`thm:ChainRule`), CDF/quantile/survival/empirical CDF (`def:cdf_quantilemain`, `def:ecdf`), Johnson $S_B$ / lognormal recalls (`lem:MultiplicationOfSB`, `lem:LogNEmbeddedModelOfSB`, `lem:1/1+Y_for_Y_LogN_ist_SB_verteilt`), long-tailedness (`def:long_tail`), and `StrongConjecture` / `WeakConjecture`.
- `Papers/arxiv-2210.13159/BinomialAsymptotics.lean`: Order in probability $O_p$, consistent and $\sqrt{n}$-consistent estimators (`ex:SqrtNConsistentEstimator`), Slutsky's theorem (`slutsky_add_mul`), delta-method asymptotic normality of $\log \mathrm{Bin}(n, p)$ (`lem:log_binomial_normal`, `tendstoInDistribution_log_binomial`), and independent binomial ratio asymptotics (`cor:binomial_lognormal`, `tendstoInDistribution_log_ratio_indep_binomial`).
- `Papers/arxiv-2210.13159/Restarts.lean`: Independent restart processes on `Measure.infinitePi`, usefulness of restarts (`def:RestartsUseful`), quantile criterion (`theo:sufficient`, `restartsUseful_iff_exists_restartScore_lt`), tail-limit lemma (`lem:exp_infinite_restart`, `tendsto_restartScore_nhdsLT_one`), interval inverse function theorem (`thm:IfThm`), hazard-rate characterization of long-tailedness (`def:hazard_rate`, `lem:appendixlemma`), main restart theorem for long-tailed distributions (`theo:long_tail_restarts`, `restartsUseful_of_isLongTailed`), and non-vacuity on standard lognormal (`restartsUseful_logNormalMeasure_zero_one`).
- `Papers/arxiv-2210.13159/SRWAModel.lean`: Markov chain formulation of Schöning's random walk (`algo:schoening`, `srwaKernel`, `srwaPathLaw`, `srwaUniformPathLaw`).
- `Papers/arxiv-2210.13159/SRWAEvents.lean`: Walk events (`def:Aalpha`, `def:FirstSelAndNeverSel`, `def:ScIndVar`, `def:FromAlphaToBetaInC`, `def:FlipAlphacbetax`) and Markov shift/prefix factorizations.
- `Papers/arxiv-2210.13159/SRWARuntime.lean`: Hitting-time runtime `#Flips(G)` (`def:NumberOfFlips`, `srwaFlips`), almost-sure termination, finite expected runtime (`srwaPathLaw_expectedFlips_lt_top`), and Bellman equation (`srwaPathLaw_expectedFlips_bellman`).
- `Papers/arxiv-2210.13159/SRWADecompositions.lean`: Sound fixed-$L$ expected-runtime decompositions (`def:ERLEingefuehrt`, `erL_eq_sum_init`, `erLCond_alpha_eq_tsum_firstSel_add_neverSel`, `infCase_eq_tsum_prob_mul` for `lem:StepOneLemma`, `expression_eq_cond_prob_mul_prod` for `eq:ResultOfExpressionCalElone`, and `finiteCase_fixedL_recursion` for `prop:StatetheProp`).
- `Papers/arxiv-2210.13159/SRWARestarts.lean`: Restarted `SRWA` Markov chain with remaining-flips counter and counter recursion (`app:AllowingRestarts`, `srwaRestartedER_counter_recursion`).
- `Papers/arxiv-2210.13159/SRWADisproofHelpers.lean`: Concrete $2$-CNF witnesses, `standing_nonvacuity`, exact paper RHS definitions, and $2$-variable transition calculations.
- `Papers/arxiv-2210.13159/SRWADisproofsInfinite.lean`: Three-variable $1/3$ transition example (`ex:WalkNotation` (ii)) and standard-Lean-axiom disproofs of `lem:LemmaWithSimpleEquation`, `lem:LemmaWithCZwoUndQ`, `cor:ExpressionEAnaDone`, and `recap:InfiniteCaseDone`.
- `Papers/arxiv-2210.13159/SRWADisproofsFinite.lean`: Conditional zero probability (`ex:SelectFalsifyBeob`) and standard-Lean-axiom disproofs of `eq:FirstIntroQ`, `sec:CaseSk0`, `recap:Finite`, `recap:FiniteCaseDone`, and `recap:expectation_distribution`.
- `Papers/arxiv-2210.13159/RandomVariables.lean`: Parametric bootstrap (`algo:bootstrap`, `bootstrap_nonvacuity`), generating model and `Alfa` expected runtime (`algo:generating_model`, `algo:res`, `algo:main`), binomial laws and independence of unsatisfied clause counts, exact formulas for $\boldsymbol{P}$, $\boldsymbol{Q}$, $\boldsymbol{R}$, asymptotic Johnson $S_B$ theorems (`prop:PIsAsympSB`, `prop:QisAsyJSBdist`, `sec:AnalysisOfR` — `prop_PIsAsympSB`, `prop_QisAsyJSBdist`, `prop_RisAsyJSBdist`), and joint non-vacuity (`randomVariables_nonvacuity`).

## Verification

Verified under Lean `v4.36.0` (`module` system) via scoped `lake build PaperLib.Probability.Distributions.JohnsonSB`, `runLinter --no-build` (including `auditAxioms`), and `module-system`.
