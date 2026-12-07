# D-optimal Approximate Design for Binary Regression and Quantal Response in Toxicology Studies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Elvis Han Cui, *D-optimal Approximate Design for Binary Regression and
Quantal Response in Toxicology Studies* (`arXiv:2209.13191v1`), checked under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below concern compiled text in `OptimalDesign.tex`
(`arXiv:2209.13191v1`), excluding commented-out material. Every mathematical discrepancy is paired
with a compiling counterexample in
[ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean) and a repaired formalization in the
corresponding module.

1. **Equivalence theorem minimization vs. maximization (`OptimalDesign.tex`, `thm:equivalence`, L234)**
   - *Source statement*: Item 1 defines D-optimality as `\xi^* = \arg\min_{\xi} \det \mathfrak{M}(\xi)`.
   - *Note*: Table 1 (L121) and L203 specify minimizing `\log\det \mathfrak{M}^{-1}`, i.e., maximizing
     `\det \mathfrak{M}(\xi)`. Minimizing `\det \mathfrak{M}(\xi)` gives `0` on singular designs
     (such as Dirac designs) and fails equivalence with `\psi \le 0` even among positive-definite
     designs.
   - *Counterexample & repair*: `erratum_equivalence_argmin_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and `equivalence_theorem`
     ([BinaryRegression.lean](Papers/arxiv_2209_13191/BinaryRegression.lean)).

2. **Omitted `1/4` factor in two-parameter determinant equalities (`OptimalDesign.tex`, L261, L304)**
   - *Source statement*: L249 carries `\frac{1}{4}` in `\det \mathfrak{M}(\xi)`, L253 uses
     `\propto`, and L261 and L304 write `=` without the `1/4` prefactor.
   - *Note*: The exact determinant of an equally weighted two-point design has factor `1/4`.
   - *Counterexample & repair*: `erratum_twoParamDet_missing_quarter`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)),
     `det_binaryInfoMatrix_balancedTwoPoint_eta`, and `det_binaryInfoMatrix_symmetricTwoPoint`
     ([TwoParamWC.lean](Papers/arxiv_2209_13191/TwoParamWC.lean)).

3. **Symmetry axis phrasing and proof index notation (`OptimalDesign.tex`, L266, L283)**
   - *Source statement*: L266 writes `"symmetric around 2a"` for a density satisfying
     `f(a + s) = f(a - s)`, and L283 writes `x_i^* = (\eta_1^* - \beta_0)/\beta_1` and
     `x_i' = (2a - \eta_2^* - \beta_0)/\beta_1`.
   - *Note*: Reflection `(\eta_1, \eta_2) \mapsto (2a - \eta_2, 2a - \eta_1)` fixes pairs symmetric
     around `a` (`\eta_1^* + \eta_2^* = 2a`), not around `2a`; in L283, the indices should be
     `\eta_i^*` and `\eta_{3-i}^*`.
   - *Counterexample & repair*: `erratum_symmetry_around_twoA_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and `balancedTwoPointDesign_symm_ne`
     ([TwoParamWC.lean](Papers/arxiv_2209_13191/TwoParamWC.lean)).

4. **Logit Fisher weight denominator sign typo (`OptimalDesign.tex`, L315)**
   - *Source statement*: `Example (Logit)` prints `w = 1 / ((1 + \exp \eta)(1 - \exp \eta))`.
   - *Note*: As stated at L170, the Logit Fisher weight is `\exp(\eta)/(1 + \exp(\eta))^2 > 0`;
     the L315 expression is negative for `\eta > 0` and singular at `\eta = 0`.
   - *Counterexample & repair*: `erratum_logitWeight_formula_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and `logitFisherWeight_eq`
     ([SymmetricLinks.lean](Papers/arxiv_2209_13191/SymmetricLinks.lean)).

5. **Probit CDF lower integration limit (`OptimalDesign.tex`, L336)**
   - *Source statement*: `Example (Probit)` prints `\Phi(\eta) = \int_\infty^\eta f(s)\,ds`.
   - *Note*: The standard normal CDF is `\int_{-\infty}^\eta f(s)\,ds`; `\int_\infty^0 f(s)\,ds = -1/2`.
   - *Counterexample & repair*: `erratum_probitCDF_integral_limit_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and `probitCDF`
     ([SymmetricLinks.lean](Papers/arxiv_2209_13191/SymmetricLinks.lean)).

6. **Student `t` CDF formula for negative arguments (`OptimalDesign.tex`, L199)**
   - *Source statement*: Writes `F(\eta_i) = 1 - \frac{1}{2}\mathbf{I}_{x(\eta_i)}(k/2, 1/2)`
     for all `\eta_i`.
   - *Note*: Because `x(s) = k / (s^2 + k)` is even, `1 - \frac{1}{2}\mathbf{I}_{x(s)}(k/2, 1/2)`
     gives `F(\eta)` only for `\eta \ge 0`; for `\eta < 0`, the CDF is
     `\frac{1}{2}\mathbf{I}_{x(\eta)}(k/2, 1/2)`.
   - *Counterexample & repair*: `erratum_studentT_cdf_neg_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and `studentTCDF_eq_piecewise`
     ([SymmetricLinks.lean](Papers/arxiv_2209_13191/SymmetricLinks.lean)).

7. **Cox Fisher weight delimiter typo (`OptimalDesign.tex`, L194)**
   - *Source statement*: Prints `\exp(-\exp(\eta_i)-\exp(-2\exp(\eta_i)))` with `\exp(\eta_i)`
     missing a closing parenthesis inside the first exponential argument.
   - *Note*: The true Cox Fisher weight denominator is `\exp(-\exp(\eta_i)) - \exp(-2\exp(\eta_i))`;
     at `\eta = 0` the literal denominator exceeds the true denominator (`\exp(-1 - e^{-2}) > e^{-1} - e^{-2}`).
   - *Counterexample & repair*: `erratum_coxWeight_formula_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and `coxFisherWeight_eq`
     ([AsymmetricLinks.lean](Papers/arxiv_2209_13191/AsymmetricLinks.lean)).

8. **One-Hit `h(\eta)` limit near `0`, value at `1`, simple pole, and absence of zeros (`OptimalDesign.tex`, L437–443, `fig:exp_WC`)**
   - *Source statement*: Claims `\lim_{\eta \downarrow 0} h(\eta) = -\infty`, `h(1) \approx 5.2263`,
     and multiple zero points of `h(\eta)` near `0` (illustrated by floating-point cancellation in
     `optim_design/figures/exp_WC.jpeg`).
   - *Note*: Exact analysis shows `h(\eta)/\eta \to 2/3` (so `h(\eta) \to 0`) as `\eta \downarrow 0`,
     `h(1) \in (1.7, 1.8)`, `h(\eta) > 0` on `(0, 1]`, a simple pole `\eta_0 \in (1, 2)` where
     `2 - 2\exp(-\eta_0) - \eta_0 = 0`, and `h(\eta) \neq 0` on `(0, \infty) \setminus \{\eta_0\}`.
   - *Counterexample & repair*: `erratum_oneHitH_refutation`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)), `tendsto_oneHitH_div_id`,
     `tendsto_oneHitH_nhdsGT_zero`, `oneHitH_one_mem_Ioo`, `oneHitH_pos_of_mem_Ioc`,
     `exists_oneHitH_pole`, and `oneHitH_ne_zero` ([AsymmetricLinks.lean](Papers/arxiv_2209_13191/AsymmetricLinks.lean)).

9. **Weibull density vs. survival function (`OptimalDesign.tex`, L467)**
   - *Source statement*: Writes `f(x) = \exp(-\beta_0 - \beta_1 x^\alpha)` as the Weibull density.
   - *Note*: `\exp(-\beta_0 - \beta_1 x^\alpha)` is the survival function for `1 - \exp(-\beta_0 -
     \beta_1 x^\alpha)` (integrating to `\exp(-\beta_0)` for `\alpha = 1, \beta_1 = 1`), whereas
     the derivative with respect to `x` is `\beta_1 \alpha x^{\alpha - 1} \exp(-\beta_0 - \beta_1 x^\alpha)`.
   - *Counterexample & repair*: `erratum_weibull_density_counterexample`
     ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and `weibullDoseResponse_eq_cdf_weibullMeasure`
     ([AsymmetricLinks.lean](Papers/arxiv_2209_13191/AsymmetricLinks.lean)).

10. **Three-parameter model `F(\eta)` substitution for `\pi` (`OptimalDesign.tex`, L488–509)**
    - *Source statement*: Replaces `\pi = c + (1 - c) F(\eta)` by `F(\eta)` in `\partial \mathcal{L} / \partial \pi`
      and the single-point / `k`-point Fisher information matrices.
    - *Note*: This holds at `c = 0`, whereas for `c \in (0, 1)` the factor `(\pi(1 - \pi))^{-1}`
      differs from `(F(\eta) S(\eta))^{-1}`.
    - *Counterexample & repair*: `erratum_threeParam_score_and_info_counterexample`
      ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)), `threeParamTrueInfo`, and
      `three_para_binary_true` ([ThreeParamModel.lean](Papers/arxiv_2209_13191/ThreeParamModel.lean)).

11. **Omitted `(1 - c)` factor in `\tilde{x}_i` (`OptimalDesign.tex`, L530)**
    - *Source statement*: L516 defines `\tilde{x}_i = \frac{f(\eta_i)}{S(\eta_i)} (1 - c) x_i`,
      whereas L530 omits `(1 - c)` from `\tilde{x}_i`.
    - *Note*: Omitting `(1 - c)` scales `\det(\mathrm{Var}(\tilde{x}))` by `(1 - c)^{-4}` for `d = 2`.
    - *Counterexample & repair*: `erratum_threeParam_tiltedCov_missing_factor`
      ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and `three_para_binary_paper` /
      `three_para_binary_true` ([ThreeParamModel.lean](Papers/arxiv_2209_13191/ThreeParamModel.lean)).

12. **Omitted design weights `p_i` in $D_s$-optimality (`OptimalDesign.tex`, L533)**
    - *Source statement*: Drops `p_i` in the `(2, 2)` block `\sum_{i=1}^3 \frac{f(\eta_i)^2}{F(\eta_i)S(\eta_i)} x_i x_i^T`
      (in addition to using `F, S` in place of `\pi, 1 - \pi` and dropping `(1 - c)` factors).
    - *Note*: Restoring `p_i` in all blocks matches the exact Schur complement of the information matrix.
    - *Counterexample & repair*: `erratum_threeParam_dsOptimality_missing_weights`
      ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)) and
      `dsOptimalityObjective_threeParamPaperInfo` / `dsOptimalityObjective_threeParamTrueInfo`
      ([ThreeParamModel.lean](Papers/arxiv_2209_13191/ThreeParamModel.lean)).

13. **Three-parameter sensitivity dimension and `S(\eta)` scaling (`OptimalDesign.tex`, L536–537)**
    - *Source statement*: Defines `\psi(\mathbf{x}, \theta) = \mathbf{u}^T \mathfrak{M}(\xi)^{-1} \mathbf{u} - d`
      with `\mathbf{u}^T = (S(\eta), (1 - c)\sqrt{\omega(\mathbf{x})}\mathbf{x})`.
    - *Note*: For `\theta = (c, \beta) \in \mathbb{R}^{d+1}` (`d = 2`, three parameters), Kiefer–Wolfowitz
      requires subtracting `d + 1` (matching `fig:three_para_logit_link`, where `\psi \to -3` as
      `x \to \infty`), and `S(\eta)` requires the same `\sqrt{w}` normalization factor `(\pi(1-\pi))^{-1/2}`
      already absorbed into `\sqrt{\omega(\mathbf{x})}`.
    - *Counterexample & repair*: `erratum_threeParam_sensitivity_counterexample`
      ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)), `threeParamSensitivity`, and
      `threeParam_equivalence_theorem` ([ThreeParamModel.lean](Papers/arxiv_2209_13191/ThreeParamModel.lean)).

14. **Erratic-predictor Logit WC reduction (`OptimalDesign.tex`, L383–384)**
    - *Source statement*: For `\eta(x) = \beta_0 + \beta_1 x + \frac{1}{|x| + 1}`, writes that
      the WC equations boil down to `1.5434 = \eta(x)` and `-1.5434 = \eta(x)`.
    - *Note*: Because `\eta` is nonlinear, `(x_1 - x_2) \neq (\eta_1 - \eta_2)/\beta_1` and
      `\eta'(x_i) \neq \beta_1`. The two-point log-determinant stationarity system is
      `W(\eta(x_i))\eta'(x_i) + 2/(x_i - x_{3-i}) = 0`. For `\beta_0 = 0, \beta_1 = 1`, any
      pair `(x_1, x_2)` solving `\eta(x_1) = \eta^*`, `\eta(x_2) = -\eta^*` satisfies
      `x_1 > 0 > x_2`, has strictly positive stationarity residual sum, and is neither a local
      two-point maximizer nor locally D-optimal.
    - *Counterexample & repair*: `erratum_erraticLogit_wc_counterexample`
      ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)),
      `isLocalMax_implies_nonlinear_wcEquation` ([TwoParamWC.lean](Papers/arxiv_2209_13191/TwoParamWC.lean)), and
      `erraticLogit_isLocalMax_implies_nonlinear_wcEquation` ([SymmetricLinks.lean](Papers/arxiv_2209_13191/SymmetricLinks.lean)).

15. **Table 1 $E$-optimality and design-space interval notation (`OptimalDesign.tex`, L122, L386, L396, L455, L469)**
    - *Source statement*: Table 1 (`L122`) lists `\min \lambda_i(\mathfrak{M}) = \lambda_{\min}`
      under criteria `\phi` to minimize; `L396` states design space `[0, 1]` for the Student `t`
      right panel with `x_1 = 1.7121`; `L386`, `L455`, and `L469` write `\eta \in [-10, 10]`,
      `\eta \in [1, \infty]`, `\eta \in [0, 3]`, and `\eta \in [0, 1]`.
    - *Note*: $E$-optimality maximizes `\lambda_{\min}` (minimizes `-\lambda_{\min}` or
      `\lambda_{\min}^{-1}`). Comparing the text against `t_a0b1_0_10.png`,
      `logit_erratic_a0.1b1.png`, `exp_a0.3b1_0_10.png`, and `weibull_a0.5b1.png` confirms the
      printed intervals correspond to covariate `x` (`[0, 10]` for Student `t` right panel;
      `x \in [0, 10]` at `\beta_0 = 0.3` gives `\eta(0) = 0.3 \notin [1, \infty)`).
    - *Counterexample*: `erratum_designSpace_notation_counterexamples`
      ([ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean)).

## Source & Attribution

- **Title**: *D-optimal Approximate Design for Binary Regression and Quantal Response in Toxicology Studies*
- **Author(s)**: Elvis Han Cui
- **Copyright**: Copyright © 2022 Elvis Han Cui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.13191 (`arXiv:2209.13191v1`); arXiv stat.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, lemmas, theorems, analytical link derivations, root-existence and
  global D-optimality theorems, Carathéodory support bounds, and three-parameter determinant and
  sensitivity derivations from the compiled preprint (`OptimalDesign.tex`, `arXiv:2209.13191v1`) are
  formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  imported external axiomatic pillars.
- Numerical particle swarm optimization (`pyswarms`) experiments and R (`gtsummary`) regression fits
  on the empirical sea-urchin dataset (`Table 1` / `fig:data`) are heuristic/statistical data
  analyses outside formal proof scope; the formalization verifies the exact underlying mathematical
  claims (Carathéodory support bound `≤ 3`, positive definiteness of the three-parameter Logit
  design, exact Logit and Cox WC root brackets, and the rescaled sea-urchin design coordinates).
- Where the compiled preprint contains formula or statement discrepancies (such as `\arg\min` in
  `thm:equivalence`, the omitted `1/4` factor, the erratic-predictor WC reduction, the Cox
  weight denominator, One-Hit `h(η)` behavior near `0` and its simple pole in `(1, 2)`, or
  `c = 0` substitutions in Section 3), both the corrected mathematical statements and compiling
  counterexamples are provided; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2209_13191.lean](Papers/arxiv_2209_13191/) | Top-level module re-exporting the paper formalization |
| [BinaryRegression.lean](Papers/arxiv_2209_13191/BinaryRegression.lean) | Binary exponential-family score/Fisher weight (`eq:fisher_info_binary_reg`), Lemma 1 (`thm:property_d_optim`), Theorem 1 (`thm:equivalence`) |
| [TwoParamWC.lean](Papers/arxiv_2209_13191/TwoParamWC.lean) | Balanced two-point determinant, linear & nonlinear WC equations (`eq:WC`), Lemma 2 symmetry, symmetric/asymmetric reductions, affine invariance |
| [ThreeParamModel.lean](Papers/arxiv_2209_13191/ThreeParamModel.lean) | Three-parameter `π = c + (1 - c)F(η)` Fisher info, block tilted-covariance determinant (`eq:three_para_binary`), $D_s$-optimality, sensitivity equivalence, 3-point Logit witness |
| [SymmetricLinks.lean](Papers/arxiv_2209_13191/SymmetricLinks.lean) | Logit (WC root + global D-optimality on `ℝ`), Probit, Laplace (WC root + inverse CDF + non-optimality at `η = 0` + Carathéodory `≤ 3`), erratic Logit, Student `t`, sea-urchin Logit design |
| [AsymmetricLinks.lean](Papers/arxiv_2209_13191/AsymmetricLinks.lean) | Cox regression (WC root + sea-urchin Cox design), One-Hit `h(η)` asymptotics, pole in `(1, 2)`, and non-vanishing, Weibull reductions |
| [ErrataCounterexamples.lean](Papers/arxiv_2209_13191/ErrataCounterexamples.lean) | Compiling counterexamples on canonical carriers for all compiled-source discrepancies |

The paper-independent Carathéodory support-size theorem (`|supp(ξ')| ≤ p(p + 1)/2`, giving `≤ 3`
for two parameters) is formalized in `PaperLib.Statistics.OptimalDesign.CaratheodorySupport`.

## Verification

Verified under Lean `v4.36.0` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using scoped `lake build` and
`lake build PaperLib.Statistics.OptimalDesign.CaratheodorySupport`, `lake exe runLinter`,
`lake exe module-system`, and `lake exe axioms`.
