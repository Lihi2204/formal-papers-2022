# Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information* (`arXiv:2211.03649v2`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external black-box axioms.

## Formalization Notes

All notes below refer strictly to the compiled text of `main.tex` (`arXiv:2211.03649v2`, before `\end{document}` and excluding `\iffalse...\fi` blocks).

The main theorems of the paper—Theorem 3.4, Theorem 4.6, and Theorem 4.8—and the statement of Lemma 3 itself all hold as stated and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Only two intermediate finite-$n$ steps inside the Section 6 proof of Lemma 3 do not hold in general.

### 1. Inequality (53) in the Proof of Lemma 3 (`arXiv:2211.03649v2`, Section 6, line 888)

#### Compiled Source Statement
In Section 6 (Proof of Theorem 4.6, Proof of Lemma 3, Equation (53), line 888 of `main.tex`), the proof writes:
$$H_\chi\bigg(\bigvee_{z \in \mathcal{Z}} (G^f_z)^{\vee n Q_n(z)}\bigg) \leq \sum_{z \in \mathcal{Z}} Q_n(z) H_\chi\big((G^f_z)^{\vee n}\big).$$

#### Note
Subadditivity of chromatic entropy across OR-product factors bounds $H_\chi\bigl(\bigvee_{z \in \mathcal{Z}} (G^f_z)^{\vee n Q_n(z)}\bigr)$ from above by $\sum_{z \in \mathcal{Z}} H_\chi\bigl((G^f_z)^{\vee n Q_n(z)}\bigr)$, rather than $\sum_{z \in \mathcal{Z}} Q_n(z) H_\chi\bigl((G^f_z)^{\vee n}\bigr)$. Replacing $H_\chi\bigl((G^f_z)^{\vee k}\bigr)$ (where $k = n Q_n(z) \le n$) by $\frac{k}{n} H_\chi\bigl((G^f_z)^{\vee n}\bigr) = Q_n(z) H_\chi\bigl((G^f_z)^{\vee n}\bigr)$ is not valid at finite blocklengths, because the normalized chromatic entropy $\frac{1}{k} H_\chi(G^{\vee k})$ can strictly decrease as $k$ increases.

#### Formal Counterexample (`Papers.arxiv_2211_03649.Errata`)
The model `(errPXY, errF, errG)` on $\mathcal{X} = \mathrm{Fin}\,4$, $\mathcal{Y} = \mathrm{Fin}\,4$, $\mathcal{Z} = \mathrm{Bool}$, and $\mathcal{U} = \mathrm{Fin}\,2$ satisfies all standing assumptions of Section 2 (`errPXY_fst_fullSupport`, `errPXY_snd_fullSupport`) and pairwise shared side information (`err_pairwiseSharedSI`), with uniform marginal $P_{g(Y)} = (1/2, 1/2)$ (`errPXY_map_g_snd`). Its auxiliary probabilistic graphs are:
- $G^f_{\mathrm{false}} = P_4$ (`SimpleGraph.pathGraph 4`, `auxGraph_err_false`) with vertex distribution $\mathrm{errW} = (\frac{2}{5}, \frac{1}{10}, \frac{1}{10}, \frac{2}{5})$ (`auxGraphPMF_err_false`), and
- $G^f_{\mathrm{true}} = \bot$ (`auxGraph_err_true`) with uniform distribution on $\mathrm{Fin}\,4$ (`auxGraphPMF_err_true`).

At blocklength $n = 2$ and balanced empirical type `errQ2` ($Q_2 = (1/2, 1/2)$, occurring with probability $1/2$ by `typePMF_err_two`):
- `chromaticEntropy_typeFiber_err_two` and `chromaticEntropy_pathGraph4_errW` establish
  $$H_\chi\bigg(\bigvee_{z \in \mathrm{Bool}} (G^f_z)^{\vee 2 Q_2(z)}\bigg) = H_\chi(P_4 \vee \bot) = H_\chi(P_4, \mathrm{errW}) = \log_2 5 - \frac{7}{5} \approx 0.9219.$$
- An explicit $5$-coloring (`chromaticEntropy_pathGraph4_orPow_two_le`) bounds $H_\chi(P_4^{\vee 2}, \mathrm{errW}^{\otimes 2}) \le 2 \log_2 5 - \frac{46}{25} - \frac{18}{25} \log_2 3 \approx 1.6647$, while $H_\chi(\bot^{\vee 2}) = 0$, giving
  $$\sum_{z \in \mathrm{Bool}} Q_2(z) H_\chi\big((G^f_z)^{\vee 2}\big) \le \log_2 5 - \frac{23}{25} - \frac{9}{25} \log_2 3 \approx 0.8323.$$
- Theorem `eq_proofA38_counterexample` proves the strict reversal
  $$\sum_{z \in \mathrm{Bool}} Q_2(z) H_\chi\big((G^f_z)^{\vee 2}\big) < H_\chi\bigg(\bigvee_{z \in \mathrm{Bool}} (G^f_z)^{\vee 2 Q_2(z)}\bigg).$$

### 2. Equality (54) in the Proof of Lemma 3 (`arXiv:2211.03649v2`, Section 6, lines 889–894)

#### Compiled Source Statement
Line 889 of `main.tex` continues Inequality (53) with Equality (54):
$$\sum_{z \in \mathcal{Z}} Q_n(z) H_\chi\big((G^f_z)^{\vee n}\big) = n \sum_{z \in \mathcal{Z}} Q_n(z) H_\kappa(G^f_z) + n \epsilon_n,$$
where $\epsilon_n \doteq \max_{z \in \mathcal{Z}} \bigl(\frac{1}{n} H_\chi((G^f_z)^{\vee n}) - H_\kappa(G^f_z)\bigr)$, and deduces Inequality (55) (line 893):
$$\left| H_\chi(G^{Q_n}_{[n]}) - n \sum_{z \in \mathcal{Z}} Q_n(z) H_\kappa(G^f_z) \right| \leq n \epsilon_n.$$

#### Note
Since $\frac{1}{n} H_\chi\bigl((G^f_z)^{\vee n}\bigr) \le H_\kappa(G^f_z) + \epsilon_n$ for every $z \in \mathcal{Z}$ and $\sum_{z \in \mathcal{Z}} Q_n(z) = 1$, the upper bound $\sum_{z \in \mathcal{Z}} Q_n(z) H_\chi\bigl((G^f_z)^{\vee n}\bigr) \le n \sum_{z \in \mathcal{Z}} Q_n(z) H_\kappa(G^f_z) + n \epsilon_n$ holds, whereas Equation (54) asserts equality (`=`) by replacing every per-symbol gap $\frac{1}{n} H_\chi\bigl((G^f_z)^{\vee n}\bigr) - H_\kappa(G^f_z)$ with their maximum $\epsilon_n$. Whenever those per-symbol gaps are not identical across all $z \in \mathcal{Z}$ with $Q_n(z) > 0$, strict inequality holds instead of equality.

#### Formal Counterexample (`Papers.arxiv_2211_03649.Errata`)
On `(errPXY, errF, errG)` at $n = 2$ and `errQ2`:
- `kornerEntropy_pathGraph4_errW_le` gives $H_\kappa(P_4, \mathrm{errW}) \le \log_2 5 - \frac{8}{5}$ via an explicit covering channel;
- `two_mul_kornerEntropy_lt_chromaticEntropy_pathGraph4_orPow_two` establishes $2 (\log_2 5 - \frac{8}{5}) < H_\chi(P_4^{\vee 2}, \mathrm{errW}^{\otimes 2})$ by analyzing every possible optimal coloring of $P_4^{\vee 2}$;
- `eq_proofA39_counterexample` concludes $\epsilon_2 > 0$ and the strict inequality
  $$\sum_{z \in \mathrm{Bool}} Q_2(z) H_\chi\big((G^f_z)^{\vee 2}\big) < 2 \sum_{z \in \mathrm{Bool}} Q_2(z) H_\kappa(G^f_z) + 2 \epsilon_2,$$
  refuting Equation (54). Consequently, Inequality (55) is not proved by the chain (53)–(54).

### Repaired Proof of Lemma 3

In `Papers.arxiv_2211_03649.PairwiseShared` (via `InformationTheory.exists_forall_sum_eq_chromaticEntropy_piOrProd_orPow_le` in `PaperLib.InformationTheory.Entropy.GraphEntropy.AlonOrlitsky`, specialized to `(errPXY, errF, errG)` in `proofA3_repaired_uniform_bound`), Equations (53)–(55) are replaced by a direct uniform Alon–Orlitsky upper bound for arbitrary $n$-compositions: for every $\varepsilon > 0$, there exists $N \ge 1$ such that for all $n \ge N$ and every empirical type $k$ on $\mathcal{Z}$ of size $n$,
$$H_\chi\bigg(\bigvee_{z \in \mathcal{Z}} (G^f_z)^{\vee k(z)}\bigg) \le \sum_{z \in \mathcal{Z}} k(z) H_\kappa(G^f_z) + n \varepsilon.$$
Combining this uniform bound with the exact lower bound from `kornerEntropy_le_chromaticEntropy` and `kornerEntropy_piOrProd` yields `tendsto_prefixTypeEntropy_div` and `lemma_proofA3`, leaving Theorem 4.6 (`optimalRate_of_pairwiseSharedSI`) completely intact.

## Source & Attribution

- **Title**: *Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information*
- **Author(s)**: Nicolas Charpenay, Maël le Treust, Aline Roumy
- **Copyright**: Copyright © 2022 Nicolas Charpenay, Maël le Treust, Aline Roumy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03649 (`arXiv:2211.03649v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The preprint studies zero-error source coding for distributed function computation: an encoder observes i.i.d. source blocks $X^n$ together with deterministic side information $(g(Y_t))_{t \le n}$ and sends a prefix-free binary message to a decoder observing $Y^n$, which must recover $(f(X_t, Y_t))_{t \le n}$ with zero error on $\mathrm{supp}(P_{X, Y}^n)$.

This formalization covers every compiled definition, theorem, proposition, lemma, and worked example in Sections 2–6 of `main.tex` (`arXiv:2211.03649v2`, strictly up to `\end{document}` and excluding unpublished `\iffalse...\fi` draft sections), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General characterization (Theorem 3.4)**: Constructs `ZeroErrorCode`, achievable rates, `optimalRate`, and the $n$-shot characteristic graph `charGraph` ($G_{[n]}$), and proves $R^* = \lim_{n \to \infty} \frac{1}{n} H_\chi(G_{[n]}, P_{X, g(Y)}^n)$ via Fekete subadditivity and Kraft prefix-free coding (`tendsto_chromaticEntropy_charGraph_div_optimalRate`).
2. **Probabilistic AND/OR graph products (Definition 4.2)**: Formalizes both probabilistic AND and OR products and $n$-fold powers on canonical `SimpleGraph` carriers (`SimpleGraph.strongProd`, `SimpleGraph.strongPow`, `SimpleGraph.orProd`, `SimpleGraph.orPow`) and proves that in Alon–Orlitsky's restricted-inputs coding setting ($f(X, Y) = X$ with trivial encoder side information), $G_{[n]} \simeq_{\mathrm{prob}} G_{[1]}^{\wedge n}$ (`charGraph_restrictedInputs_isProbIso_strongPow`).
3. **Pairwise shared side information (Theorem 4.6)**: Under `PairwiseSharedSI` (and the support-restricted variant `PairwiseSharedSIOnPos`, which removes an implicit surjectivity requirement on $g$ when $P_{X, Y}$ has full support), decomposes $G_{[n]}$ into a disjoint union of OR products (`charGraph_isProbIso_disjointUnion`) and proves the single-letter formula
   $$R^* = \sum_{z \in \mathcal{Z}} P_{g(Y)}(z)\, H_\kappa(G^f_z)$$
   via empirical-type-prefixed colorings $\mathcal{S}_n$ (`lemma_proofA1`), disjoint-union chromatic-entropy invariance (`lemma_proofA2`), and the asymptotic type-fiber limit (`lemma_proofA3`, `optimalRate_of_pairwiseSharedSI`).
4. **Full-support refinement (Theorem 4.8)**: When $P_{X, Y}$ has full support, shows each $G^f_z$ is a complete multipartite pullback (`auxGraph_eq_comap_top_of_fullSupport`, `auxGraph_isCompleteMultipartite_of_fullSupport`) along the fiber evaluation word $j(x, z) = (f(x, y'))_{y' \in g^{-1}(z)}$ and proves $R^* = H_2(j(X, g(Y)) \mid g(Y))$ (`optimalRate_of_fullSupport`).
5. **Worked Section 5 example (Figure 2)**: Formalizes the $4 \times 8$ source table (`exPXY`, `exF`, `exG`), proves $G^f_0 \simeq C_4$ and $G^f_1 = K_4$, computes exact expressions for $H_\kappa(G^f_0)$, $H_\kappa(G^f_1)$, $R^*$, $R_{\mathrm{Huff}} = H(X \mid g(Y))$, $R_{\mathrm{No}\,g} = H(X)$, and $H(f(X, Y) \mid Y)$, and certifies the strict ordering $H(X) = R_{\mathrm{No}\,g} > R_{\mathrm{Huff}} > R^* > H(f(X, Y) \mid Y)$ and three-decimal numerical bounds (`ex_strict_rate_chain`, `ex_numerical_approx`).
6. **Proof discrepancies in Lemma 3 (`## Formalization Notes`, `Errata.lean`)**: Two intermediate finite-$n$ steps (Equations (53) and (54)) in the paper's proof of Lemma 3 (Section 6) do not hold in general; `Errata.lean` provides formal counterexamples on a genuine intended-domain model, while `PairwiseShared.lean` repairs Lemma 3 via a direct uniform $n$-type Alon–Orlitsky bound proved under standard Lean axioms.

## Module Structure

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2211_03649`](Papers/arxiv_2211_03649/) | All | Public umbrella re-exporting Sections 2–6 and formalization notes counterexamples |
| [`General`](Papers/arxiv_2211_03649/General.lean) | Sections 2–3 (Theorem 3.4) | `ZeroErrorCode`, `optimalRate`, `nInputPMF`, `charGraph`, Fekete convergence $R^* = \lim_n \frac{1}{n} H_\chi(G_{[n]})$ |
| [`GraphProducts`](Papers/arxiv_2211_03649/GraphProducts.lean) | Section 4 (Definition 4.2) | Probabilistic AND/OR products and powers, restricted-inputs isomorphism $G_{[n]} \simeq_{\mathrm{prob}} G_{[1]}^{\wedge n}$ |
| [`PairwiseShared`](Papers/arxiv_2211_03649/PairwiseShared.lean) | Sections 4, 6 (Theorem 4.6, Lemmas 1–3, Figure 3) | `PairwiseSharedSI`, `PairwiseSharedSIOnPos`, `auxGraph`, disjoint union of OR products, `EmpType`, `IsPrefixTypeColoring`, single-letter formula |
| [`FullSupport`](Papers/arxiv_2211_03649/FullSupport.lean) | Section 4 (Theorem 4.8) | `fullSupportWord`, `fullSupportCode`, complete multipartite pullback, $R^* = H(j(X, g(Y)) \mid g(Y))$ |
| [`Example`](Papers/arxiv_2211_03649/Example.lean) | Section 5 (Figure 2) | Worked $4 \times 8$ model, $G^f_0 \simeq C_4$, $G^f_1 = K_4$, exact rate comparisons, numerical bounds |
| [`Errata`](Papers/arxiv_2211_03649/Errata.lean) | Section 6 (Equations (53)–(55)) | Counterexample `(errPXY, errF, errG)` refuting Equations (53) and (54), plus specialized amended bound |

Supporting general graph-entropy definitions and Alon–Orlitsky theorems reside in `PaperLib.InformationTheory.Entropy.GraphEntropy` ([`OrProduct`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/GraphEntropy/OrProduct.lean), [`Defs`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/GraphEntropy/Defs.lean), [`Korner`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/GraphEntropy/Korner.lean), and [`AlonOrlitsky`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/GraphEntropy/AlonOrlitsky.lean), all proved under standard Lean axioms).

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2211_03649
```
