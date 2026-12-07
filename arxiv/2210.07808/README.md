# Optimal AdaBoost Converges (`arXiv:2210.07808v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to compiled text in `main.tex` (`arXiv:2210.07808v4`, prior to `\end{document}` at line 431), using the compiled single-counter numbering (Proposition 1, Definitions 2–4, Proposition 5, Lemma 6, Proposition 7, Lemma 8, Corollary 9, Definitions 10–11, Propositions 12–14, Theorems 15–16).

1. **Inline edge formula (`main.tex:99`) vs. Algorithm 1 (`main.tex:132`)**
   - *Discrepancy*: Line 99 writes $r_t = \argmin_{\eta \in \mathcal{H}_{\vec{y}}}(\vec{w}_t \cdot \eta)$, whereas Algorithm 1 (`main.tex:132–134`) specifies $\eta_t \in \mathrm{argmax}_{\eta' \in \mathcal{C}_{\vec{y}}}(\vec{w}_t \cdot \eta')$. Whenever a dichotomy in $\mathcal{C}_{\vec{y}}$ has nonpositive weighted edge, minimizing gives $r_t \le 0$, contradicting the weak-learning hypothesis $r_t > 0$ (`main.tex:100`).
   - *Counterexample*: `tieOscillationOrbit_argmin_edge_zero` (`Papers/arxiv_2210_07808/Counterexamples.lean`) exhibits $h \in \text{hypotheses}$ on `tieOscillationOrbit` with weighted edge $0$ at $t = 1$.
   - *Resolution*: `OptimalAdaBoostOrbit.selectedHyp_optimal` (`Papers/arxiv_2210_07808/Orbit.lean`) follows Algorithm 1 (`argmax`). (Similarly, the typographical summation subscripts $\eta_{t,i}$ at `main.tex:113` and $\eta_{l,i}$ at `main.tex:163` inside $\sum_{k=0}^t$ are formalized as $\eta_{k,i}$.)

2. **Sign in Proposition 5 (`main.tex:240–253`) and Lemma 6 proof (`main.tex:261–263`)**
   - *Discrepancy*: Line 242 asserts boundedness of $\mathrm{mar}_{t,i} - \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)$ for $i \in I(V)$, and lines 247–251 substitute $-\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)$ when quoting Equation (1) (`main.tex:163`), where $\log Z_k = +\frac{1}{2}\log(1 - r_k^2)$ enters with a `+` sign. Whenever $i \in I(V)$ and $\sum_{k=0}^\infty r_k^2 = \infty$, the `-` sign drives the expression to $+\infty$.
   - *Counterexample*: `uniqueSupportVectorOrbit_prop2_counterexample` (`Papers/arxiv_2210_07808/ErrataOrbits.lean`) constructs a $9$-example `OptimalAdaBoostOrbit` with $0 \in I(V)$ and $w_{t+1,0} \ge 1/6$ for all $t$, on which $\mathrm{mar}_{t,0} - \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \to +\infty$.
   - *Resolution*: Repaired with the `+` sign in `margin_add_halfLog_bounds` and `margin_add_halfLog_bounds_of_isSupportVector` (`Papers/arxiv_2210_07808/EntropyBounds.lean`).

3. **Omitted $A_t \to \infty$ hypothesis in Lemma 6 (`main.tex:254–265`) and Proposition 7 (`main.tex:275–288`)**
   - *Discrepancy*: Both statements assert asymptotic equality of $\overline{\mathrm{mar}}_{t,i}$ (for $i \in I(V)$) and $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t]$ with $-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)$ without requiring $A_t = \sum_{k=0}^t \alpha_k \to \infty$, which is not implied by $0 < r_t < 1$ alone.
   - *Counterexample*: `finiteNormConstOrbit_lemma1_prop3_counterexample` (`Papers/arxiv_2210_07808/Counterexamples.lean`) constructs an $8$-example `OptimalAdaBoostOrbit` with $A_t < 1$ for all $t$, $3 \in I(V)$, $\overline{\mathrm{mar}}_{t,3} = -1$, $-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \ge \frac{1}{2}\log(16/15) > 0$, and $\mathbb{E}_{\vec{w}_{t+1}}[\overline{\mathrm{mar}}_t]$ uniformly separated below $-A_t^{-1}\sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2)$.
   - *Resolution*: Repaired by explicitly adding `Tendsto O.normConst atTop atTop` in `tendsto_normMargin_iff_tendsto_neg_inv_normConst_sum_halfLog` and `tendsto_expectedNormMargin_iff_tendsto_neg_inv_normConst_sum_halfLog`, alongside unconditional finite-time bounds (`Papers/arxiv_2210_07808/EntropyBounds.lean`).

4. **Real-analytic convergence inference in Lemma 8 (`main.tex:293–326`), Corollary 9 (`main.tex:327–332`), and Proposition 12 (`main.tex:346–377`)**
   - *Discrepancy*: The proofs of Lemma 8 and Proposition 12 show that bounded sequences satisfy $\lim_{t \to \infty}(x_t - x_{t+l}) = 0$ for every fixed $l \in \mathbb{N}$ (using $A_{t+l} \to \infty$, omitted from the statements, and boundedness of $\alpha_k$, which requires a uniform upper bound $r_k \le r_{\max} < 1$), and conclude that boundedness plus fixed-lag vanishing implies convergence (`main.tex:299–300, 324–325, 374–376`), which Corollary 9 then inherits from Lemma 8. Boundedness together with fixed-lag vanishing does not imply convergence.
   - *Counterexample*: `sinLogLagVanishingCounterexample` (`Papers/arxiv_2210_07808/Counterexamples.lean`) verifies that $f(t) = \sin(\log(t + 1))$ satisfies $|f(t)| \le 1$ and $\lim_{t \to \infty}(f(t) - f(t + l)) = 0$ for all $l \in \mathbb{N}$, yet diverges.
   - *Resolution*: `Papers/arxiv_2210_07808/AsymptoticDynamics.lean` proves the uniform upper bound `edge_le_one_sub_inv_card_mul_pow` constructively, proves unconditional fixed-lag vanishing (`tendsto_normMargin_sub_normMargin_add`, `tendsto_expectedNormMargin_sub_expectedNormMargin_add`, `tendsto_dichotomyCoeff_sub_dichotomyCoeff_add`), proves unconditional convergence when `BddAbove (Set.range O.normConst)` (`tendsto_normMargin_of_bddAbove`, `tendsto_expectedNormMargin_of_bddAbove`, `tendsto_dichotomyCoeff_of_bddAbove`), and characterizes cluster points via `omegaLimit_eq_Icc_of_tendsto_sub_add` (`omegaLimit_normMargin_eq_Icc`, `omegaLimit_expectedNormMargin_eq_Icc`, `omegaLimit_dichotomyCoeff_eq_Icc`, converging if and only if $\liminf = \limsup$).

5. **Missing $A_t$ normalization in signed coefficient sums (Definition 11, `main.tex:339–345`) and Proposition 13 (`main.tex:379–384`)**
   - *Discrepancy*: $\beta^{\pm}_{t,i} = \sum_{k \in N^{\pm}_{t,i}} \alpha_k$ is defined without dividing by $A_t$, so $\pm \beta^{\pm}_{t,i} = \overline{\mathrm{mar}}_{t,i} \pm \beta^{\mp}_{t,i}$ (`main.tex:344`) and convergence of $\pm \beta^{\pm}_{t,i}$ (`main.tex:380`) fail when $A_t \to \infty$.
   - *Counterexample*: `tieOscillationOrbit_tendsto_posCoeffSum` (`Papers/arxiv_2210_07808/Counterexamples.lean`) proves $\beta^+_{t,0} \to +\infty$ on `tieOscillationOrbit`.
   - *Resolution*: Formalized both the unnormalized identity `posCoeffSum_sub_negCoeffSum` ($\beta^+_{t,i} - \beta^-_{t,i} = \mathrm{mar}_{t,i}$) and normalized quantities $\overline{\beta}^{\pm}_{t,i} = \beta^{\pm}_{t,i} / A_t$ satisfying $\pm \overline{\beta}^{\pm}_{t,i} = \overline{\mathrm{mar}}_{t,i} \pm \overline{\beta}^{\mp}_{t,i}$ (`normPosCoeffSum_eq_normMargin_add`, `neg_normNegCoeffSum_eq_normMargin_sub`, `tendsto_normPosCoeffSum_iff_tendsto_normMargin` in `Papers/arxiv_2210_07808/AsymptoticDynamics.lean`).

6. **Eventual-equality support vectors in Proposition 14 (`main.tex:385–390`) and Theorem 15 (`main.tex:391–410`)**
   - *Discrepancy*: Under the definition $V$ (Definition 2, `main.tex:197–201`) requiring $\overline{\mathrm{mar}}_{t,i} = \min_j \overline{\mathrm{mar}}_{t,j}$ for all $t \ge t_0$, tie-breaking oscillation can yield $V = \emptyset$ even when $A_t \to \infty$ and all normalized margins converge (`main.tex:386`), and even when $A_t \to \infty$ and $V \ne \emptyset$ a single example can uniquely minimize the margin for all $t \ge 0$, yielding $|V| = 1$. In addition, without $A_t \to \infty$ even the relaxed asymptotic support-vector set $V_\infty$ can have cardinality $1$, and if training features repeat ($x_i = x_j$ for $i \ne j$), $|I(V_\infty)| > 1$ can occur while $|V_\infty| = 1$.
   - *Counterexamples*:
     - `tieOscillationOrbit_supportVectorIndices_empty` (`Papers/arxiv_2210_07808/Counterexamples.lean`): $A_t \to \infty$ and all normalized margins converge (`tieOscillationOrbit_tendsto_normMargin`, `Papers/arxiv_2210_07808/TestPointCounterexample.lean`), yet $I(V) = \emptyset$ and $V = \emptyset$.
     - `uniqueSupportVectorOrbit_supportVectorIndices` (`Papers/arxiv_2210_07808/ErrataOrbits.lean`): $A_t \to \infty$ and $V \ne \emptyset$, yet $I(V) = \{0\}$ and $|V| = 1$ (while $I(V_\infty) = \mathrm{Fin}\,9$).
     - `finiteNormConstOrbit_supportVectorIndices` (`Papers/arxiv_2210_07808/Counterexamples.lean`): $A_t < 1$ with injective features yields $I(V) = I(V_\infty) = \{3\}$ of cardinality $1$.
     - `duplicateFeatureOrbit_ncard_asymptoticSupportVectors` (`Papers/arxiv_2210_07808/ErrataOrbits.lean`): $A_t \to \infty$ with repeated feature $x_0 = x_2$ yields $|I(V_\infty)| = 2$ while $|V_\infty| = 1$.
   - *Resolution*: Repaired via `IsAsymptoticSupportVector` ($V_\infty$), unconditional nonemptiness (`asymptoticSupportVectors_nonempty`), support-vector dominance (`tendsto_expectedNormMargin_sub_sum_asymptoticSupportVectors`), and $1 < |I(V_\infty)|$ (`one_lt_card_asymptoticSupportVectorIndices`, plus `one_lt_ncard_asymptoticSupportVectors` assuming `Function.Injective O.features`) under `Tendsto O.normConst atTop atTop` (`Papers/arxiv_2210_07808/SupportVectors.lean`).

7. **Off-training-set classifier divergence in Theorem 16 (`main.tex:411–416`)**
   - *Discrepancy*: Theorem 16's proof (`main.tex:415`) derives convergence of $f_t(x_i) = y_i \overline{\mathrm{mar}}_{t,i}$ only on training points $x_i$, leaving $f_t(x)$ unconstrained at unseen points $x \notin \{x_1,\dots,x_n\}$ when multiple hypotheses in $\mathcal{H}$ induce the same training-set dichotomy.
   - *Counterexample*: `testPointDivergenceOrbit_margins_and_dichotomies_converge` and `testPointDivergenceOrbit_not_tendsto_testPoint` (`Papers/arxiv_2210_07808/TestPointCounterexample.lean`) construct a $4$-point orbit with $3$ training points where $A_t \to \infty$, all normalized margins converge, and all dichotomy weights $\lambda_{t,\mu}$ converge, yet $f_t(3)$ oscillates between $\ge 1/2$ and $\le -1/2$ and diverges.
   - *Resolution*: Repaired on training features (`tendsto_normClassifier_features_of_tendsto_normMargin`), everywhere when $A_t$ is bounded (`tendsto_normClassifier_of_bddAbove`), unconditionally in fixed-lag differences (`tendsto_normClassifier_sub_normClassifier_add`), and globally across all $x \in X$ when dichotomy weights converge and hypotheses in $\mathcal{H}$ are separated on the training features (`tendsto_normClassifier_of_tendsto_dichotomyCoeff`, `Papers/arxiv_2210_07808/AsymptoticDynamics.lean`).

## Source & Attribution

- **Title**: *Optimal AdaBoost Converges*
- **Author(s)**: Conor Snedeker
- **Copyright**: Copyright © 2022 Conor Snedeker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07808 (`arXiv:2210.07808v4`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all compiled definitions, propositions, lemmas, and theorems of `main.tex` (`arXiv:2210.07808v4`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). It builds directly on existing canonical discrete probability (`ProbabilityTheory.IsProbDist`) and finite Shannon entropy (`InformationTheory.finiteShannonEntropy`) infrastructure. Where literal statements or proof inferences in `arXiv:2210.07808v4` require corrected signs, explicit divergence or injectivity hypotheses, or asymptotic support-vector relaxations, both the sharp amended statements and compiling Lean counterexamples on genuine `OptimalAdaBoostOrbit` instances are included and documented in `## Formalization Notes`.

## Module Structure

| Module | Source Coverage (`main.tex`, `arXiv:2210.07808v4`) | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2210_07808.lean` | Umbrella export | Re-exports all modules in `namespace Papers.arxiv_2210_07808` |
| `Papers/arxiv_2210_07808/Orbit.lean` | §2, Algorithm 1, Eq. (1), §3 Definitions 3–4 | `OptimalAdaBoostOrbit`, `isProbDist_weight`, `partitionFn_eq_sqrt_one_sub_sq`, `weight_succ_eq_div`, `neg_log_weight_succ`, `ofRationalUpdate` |
| `Papers/arxiv_2210_07808/EntropyBounds.lean` | §3 Proposition 1, Definition 2 (Support Vectors), Proposition 5, Lemma 6, Proposition 7 | `finiteShannonEntropy_weight_succ`, `expectedMargin_bounds`, `inv_numExamples_le_weight_of_isSupportVector`, `margin_add_halfLog_bounds`, `tendsto_normMargin_iff_tendsto_neg_inv_normConst_sum_halfLog`, `tendsto_expectedNormMargin_iff_tendsto_neg_inv_normConst_sum_halfLog`, `tendsto_expectedNormMargin_sub_normMargin_of_isSupportVector` |
| `Papers/arxiv_2210_07808/SupportVectors.lean` | §3 Proposition 14, Theorem 15 | `IsAsymptoticSupportVector`, `asymptoticSupportVectors_nonempty`, `weight_succ_le_exp_of_not_isAsymptoticSupportVector`, `tendsto_expectedNormMargin_sub_sum_asymptoticSupportVectors`, `one_lt_card_asymptoticSupportVectorIndices`, `one_lt_ncard_asymptoticSupportVectors` |
| `Papers/arxiv_2210_07808/AsymptoticDynamics.lean` | §3 Lemma 8, Corollary 9, Definitions 10–11, Proposition 12, Proposition 13, Theorem 16 | Constructive `edge_le_one_sub_inv_card_mul_pow`, `exists_learningCoeff_le`, `tendsto_normMargin_sub_normMargin_add`, `omegaLimit_eq_Icc_of_tendsto_sub_add`, `tendsto_normMargin_of_bddAbove`, `tendsto_dichotomyCoeff_sub_dichotomyCoeff_add`, `tendsto_normPosCoeffSum_iff_tendsto_normMargin`, `tendsto_normClassifier_of_tendsto_dichotomyCoeff` |
| `Papers/arxiv_2210_07808/Counterexamples.lean` | Sharpness & formalization notes witnesses for §2–§3 | `tieOscillationOrbit` (`V = ∅`, `β⁺_{t,0} → ∞`, `argmin` edge 0), `finiteNormConstOrbit` (`A_t < 1`), `sinLogLagVanishingCounterexample` |
| `Papers/arxiv_2210_07808/ErrataOrbits.lean` | Support-vector & Proposition 5 sharpness witnesses | `uniqueSupportVectorOrbit` (`A_t → ∞`, `I(V) = {0}`, Proposition 5 literal `-` divergence), `duplicateFeatureOrbit` (`|I(V_∞)| = 2`, `|V_∞| = 1`) |
| `Papers/arxiv_2210_07808/TestPointCounterexample.lean` | Convergence of margins/dichotomies & Theorem 16 off-training-set witness | `tieOscillationOrbit_tendsto_normMargin`, `tieOscillationOrbit_tendsto_dichotomyCoeff`, `testPointDivergenceOrbit` (`f_t(3)` diverges) |

## Highlighted Mathematical Results

- **Information-Content Identity & Entropy Bounds** (`Orbit.lean`, `EntropyBounds.lean`): Every `OptimalAdaBoostOrbit` satisfies $Z_t = \sqrt{1 - r_t^2}$, $w_{t+1,i} = w_{t,i}/(1 + \eta_{t,i} r_t)$, and
  $$H(\vec{w}_{t+1}) = \log n + \mathbb{E}_{\vec{w}_{t+1}}[\mathrm{mar}_t] + \sum_{k=0}^t \frac{1}{2}\log(1 - r_k^2) \in [0, \log n],$$
  yielding exact finite-time error bounds of order $(\log n)/A_t$.
- **Constructive Uniform Edge Bound** (`AsymptoticDynamics.lean`): Every `OptimalAdaBoostOrbit` on $n$ training examples satisfies $r_t \le 1 - (n \cdot 2^{2n - 1})^{-1} < 1$ uniformly in $t$, forcing $\alpha_t \le \alpha_{\max} < \infty$ and unconditional fixed-lag vanishing $\lim_{t \to \infty}(x_t - x_{t+l}) = 0$ for normalized margins, expected normalized margins, dichotomy coefficients $\lambda_{t,\mu}$, normalized signed sums $\overline{\beta}^{\pm}_{t,i}$, and normalized classifiers $f_t(x)$.
- **$\omega$-Limit Interval & Bounded-$A_t$ Convergence** (`AsymptoticDynamics.lean`): Every bounded fixed-lag-vanishing sequence has cluster-point set $[\liminf f, \limsup f]$, and when $A_t$ is bounded above (`BddAbove`) all normalized margins, dichotomy weights, and classifiers converge unconditionally.
- **Asymptotic Support Vectors** (`SupportVectors.lean`): Replacing eventual equality ($V$) by $\liminf_{t \to \infty}(\overline{\mathrm{mar}}_{t,i} - \min_j \overline{\mathrm{mar}}_{t,j}) = 0$ ($V_\infty$) guarantees $V_\infty \ne \emptyset$ unconditionally, exponential weight decay outside $V_\infty$, and $|I(V_\infty)| > 1$ whenever $A_t \to \infty$ (and $|V_\infty| > 1$ when features are distinct).
