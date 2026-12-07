# Higher-Order Interactions and Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information (`arXiv:2205.04440v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During formalization of Abel Jansma, *"Higher-Order Interactions and Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information"* (`arXiv:2205.04440v2`, *Entropy* 2023, 25(4), 648; `infoPaper_for_arxiv.tex`), five mathematical discrepancies were identified in the compiled LaTeX source. Each item below is accompanied by a compiling Lean counterexample on genuine finite probability mass functions in `Papers/arxiv_2205_04440/ErrataCounterexamples.lean` and an amended theorem in the corresponding formalization module.

---

### 1. Sign placement in the entropy-from-MI Möbius inversion and three-variable expansion

- **Source location**: `infoPaper_for_arxiv.tex`, Section 2.2 ("Mutual Information as a Möbius Inversion", `arXiv:2205.04440v2`).
- **Source statement**: After defining $MI(\tau) = (-1)^{|\tau| - 1} \sum_{\eta \le \tau} \mu_P(\eta, \tau) H(\eta)$, the text displays
  $$H(\tau) = (-1)^{|\tau| - 1} \sum_{\eta \le \tau} MI(\eta)$$
  and specializes to three variables as
  $$H(X, Y, Z) = MI(X, Y, Z) + MI(X, Y) + MI(X, Z) + MI(Y, Z) + H(X) + H(Y) + H(Z).$$
- **Note**: Because $MI(\eta) = (-1)^{|\eta| - 1} \sum_{\xi \subseteq \eta} \mu_P(\xi, \eta) H(\xi)$, Rota's Möbius inversion identity applies to $f(\eta) = (-1)^{|\eta| - 1} MI(\eta)$, placing the sign $(-1)^{|\eta| - 1}$ *inside* the sum over $\eta \subseteq \tau$:
  $$H(\tau) = \sum_{\eta \subseteq \tau} (-1)^{|\eta| - 1} MI(\eta).$$
  For $|\eta| = 2$, $(-1)^{|\eta| - 1} = -1$, so the pairwise mutual informations enter with negative signs in the three-variable expansion:
  $$H(X, Y, Z) = MI(X, Y, Z) - MI(X, Y) - MI(X, Z) - MI(Y, Z) + H(X) + H(Y) + H(Z).$$
  - For two independent fair bits on `Fin 2 → Bool` (`PMF.uniformFintype (Fin 2 → Bool)`), $H(\{0, 1\}) = 2 \log 2$, whereas $(-1)^{2 - 1} \sum_{\eta \subseteq \{0, 1\}} MI(\eta) = -(0 + \log 2 + \log 2 + 0) = -2 \log 2$.
  - For three symmetric positively correlated bits on `Fin 3 → Bool` with $p(0,0,0) = p(1,1,1) = 3/8$ and $p(x) = 1/24$ on the remaining six states (strictly positive everywhere), every pairwise mutual information is strictly positive, so $H(X, Y, Z)$ is strictly smaller than the all-plus sum by $2(MI(X, Y) + MI(X, Z) + MI(Y, Z)) > 0$. On three identical fair bits (`three_var_diagonal_bool_witness`), $H(X, Y, Z) = \log 2$ whereas the un-repaired expression gives $7 \log 2$.
- **Lean formalization**: Amended theorems `subsetEntropyReal_eq_sum_higherMutualInfo` and `subsetEntropyReal_triple_eq` in `Papers/arxiv-2205.04440/MobiusEntropy.lean`; counterexamples in `Papers/arxiv-2205.04440/ErrataCounterexamples.lean`.

---

### 2. Marginal surprisal notation vs. generalized pointwise mutual information

- **Source location**: `infoPaper_for_arxiv.tex`, Section 2.2 ("Mutual Information as a Möbius Inversion", `arXiv:2205.04440v2`).
- **Source statement**: The text defines marginal surprisal by summing logarithms over marginalized coordinates,
  $$\log p(x; Y) \coloneqq \sum_y \log p(x, y),$$
  and defines $\mathrm{pmi}(T = \tau) \coloneqq (-1)^{|\tau|} \sum_{\eta \le \tau} \mu_P(\eta, \tau) \log p(\eta; \tau \setminus \eta)$, concluding for $\tau = \{X, Y\}$ that
  $$\mathrm{pmi}(X=x, Y=y) = \log p(x, y; \emptyset) - \log p(x; Y) - \log p(y; X) + \log p(\emptyset; X, Y) = \log \frac{p(x, y)}{p(x) p(y)}.$$
- **Note**: Summing logarithms across marginalized coordinates ($\sum_y \log p(x, y)$) does not coincide with taking the logarithm of the marginal probability ($\log \sum_y p(x, y)$). Evaluating the alternating sum with $\sum_{x_B} \log p(x_A, x_B)$ on the uniform distribution `PMF.uniformFintype (Fin 2 → Bool)` ($p(x, y) = 1/4$) yields
  $$\log\frac{1}{4} - 2\log\frac{1}{4} - 2\log\frac{1}{4} + 4\log\frac{1}{4} = \log\frac{1}{4} = -2\log 2 \neq 0 = \log \frac{1/4}{(1/2)(1/2)}.$$
  Replacing $\sum_y \log p(x, y)$ with $\log p(\eta) = \log \sum_{x_{\tau \setminus \eta}} p(\eta, x_{\tau \setminus \eta})$ gives the Möbius-inversion formula for pointwise mutual information.
- **Lean formalization**: Amended definitions and theorems `marginalProb`, `pointwiseMutualInfo`, `pointwiseMutualInfo_pair`, and `expected_pointwiseMutualInfo_pair` in `Papers/arxiv-2205.04440/MobiusEntropy.lean`; counterexample in `Papers/arxiv-2205.04440/ErrataCounterexamples.lean`.

---

### 3. Dual outeraction index domain and 3-variable commutative diagram cells

- **Source location**: `infoPaper_for_arxiv.tex`, Section 3.3 ("Information and Interactions on Dual Lattices", `arXiv:2205.04440v2`).
- **Source statement**:
  1. Section 3.3 of `infoPaper_for_arxiv.tex` writes $I^*(\tau; T) \coloneqq \sum_{s \preceq \hat{1}_{S^{\mathrm{op}}}} \mu_{S^{\mathrm{op}}}(s, \hat{1}_{S^{\mathrm{op}}}) \log p(\tau = s, T \setminus \tau = 0)$ on $S^{\mathrm{op}} = (\mathbb{B}^{|\tau|}, \preceq)$, and subsequently writes for $\tau = \{X\}$ in $T = \{X, Y, Z\}$ that $I^*(X; T) = I(X, Y, Z; T) + I(Y, Z; T) = \log \frac{p_{111} p_{100}}{p_{101} p_{110}}$.
  2. In the concrete 3-variable commutative diagram of Section 3.3 (`infoPaper_for_arxiv.tex`), for $T = \{X, Y, Z\}$ and $R = \{X, Y\}$, the left-hand column writes:
     - Top-left `(1, 1)`: $\sum_{(x,y,z)} p(x,y,z) \log p(x,y,z) - \sum_{(x,y)} p(x,y)$ (and the abstract diagram writes $\Delta(R; \hat{1}_P)$ without $\setminus R$).
     - Middle-left `(3, 1)`: $\log \frac{p(x, y, z)}{p(x, y)}$.
     - Bottom-left `(5, 1)`: $\log \frac{p(1, 1, 1)}{p(1, 1, 0)}$.
- **Note**:
  1. Inverting over $S^{\mathrm{op}} = (\mathbb{B}^{|\tau|}, \preceq)$ only sums over configurations of $\tau$ with $T \setminus \tau$ fixed to $0$, giving $(-1)^{|\tau|} I(\tau; T)$ (`outeractionStringFormula_eq`; for $\tau = \{X\}$, $-I_X = \log \frac{p_{000}}{p_{100}}$), whereas $I^*(X; T) = \log \frac{p_{111} p_{100}}{p_{101} p_{110}}$ is the Möbius inversion `outeraction` over upper sets $\{\eta \subseteq T : \tau \subseteq \eta\}$ in $P^{\mathrm{op}}$.
  2. For $T = \{X, Y, Z\}$ and $R = \{X, Y\}$, the upper interval $\{\eta : R \subseteq \eta \subseteq T\}$ consists of $\{X, Y\}$ ($\mu_{P^{\mathrm{op}}}(\{X, Y\}, \{X, Y\}) = 1$) and $\{X, Y, Z\}$ ($\mu_{P^{\mathrm{op}}}(\{X, Y, Z\}, \{X, Y\}) = -1$). Under $M_{P^{\mathrm{op}}}$:
     - Top-left `(1, 1)` omits $\log p(x, y)$ in the second sum, evaluating to $-H(X, Y, Z) - 1$ rather than $-H(X, Y) + H(X, Y, Z) = \sum_{x,y,z} p(x,y,z)\log p(x,y,z) - \sum_{x,y} p(x,y)\log p(x,y)$.
     - Middle-left `(3, 1)` has inverted ratio $\log \frac{p(x, y, z)}{p(x, y)}$ instead of $\log \frac{p(x, y)}{p(x, y, z)}$, and applying $\mathrm{eval}_T$ ($x=1, y=1, z=1$) to $\log \frac{p(x, y, z)}{p(x, y)}$ yields $\log \frac{p(1, 1, 1)}{p(1, 1)}$, which differs from bottom-left `(5, 1)` ($\log \frac{p(1, 1, 1)}{p(1, 1, 0)}$) for every strictly positive distribution $p$ since $p(1, 1) = p(1, 1, 0) + p(1, 1, 1) > p(1, 1, 0) > 0$.
     - Bottom-left `(5, 1)` has inverted ratio $\log \frac{p(1, 1, 1)}{p(1, 1, 0)}$ instead of $\mathrm{outeraction}\;p\;\{X, Y, Z\}\;\{X, Y\} = \log \frac{p(1, 1, 0)}{p(1, 1, 1)}$.
- **Lean formalization**: Amended definitions and commuting-diagram theorems (`outeraction`, `outeraction_fin3_singleton`, `expectationMap_comp_mobiusPDual`, `evalMap_comp_mobiusPDual`, `pointwiseLogMap_comp_mobiusPDual`, `commDiag_fin3_cells`) in `Papers/arxiv-2205.04440/DualLattices.lean`; counterexamples in `Papers/arxiv-2205.04440/ErrataCounterexamples.lean`.

---

### 4. Missing minus sign on output marginal entropy $H(C)$ in Table 2

- **Source location**: `infoPaper_for_arxiv.tex`, Section 4.1, Table 2 (`arXiv:2205.04440v2`).
- **Source statement**: For noiseless `AND`, `OR`, `NAND`, and `NOR` gates under uniform input distribution, Table 2 reports the marginal output entropy as $H(C) = \log \frac{3^{3/4}}{4}$.
- **Note**: Because $3^3 = 27 < 256 = 4^4$, we have $0 < \frac{3^{3/4}}{4} < 1$ and hence $\log \frac{3^{3/4}}{4} < 0$. The output $C$ takes values $1$ and $0$ with probabilities $(1/4, 3/4)$ (for `AND`/`NOR`) or $(3/4, 1/4)$ (for `OR`/`NAND`), so its Shannon entropy is strictly positive and equals
  $$H(C) = -\frac{3}{4} \log \frac{3}{4} - \frac{1}{4} \log \frac{1}{4} = -\log \left(\frac{3^{3/4}}{4}\right) = 2 \log 2 - \frac{3}{4} \log 3 > 0,$$
  consistent with the paper's mutual-information expression $MI(A, B, C) = -\log\left(\frac{3^{3/4}}{4}\right) - 1$ immediately above Table 2.
- **Lean formalization**: Amended theorem `subsetEntropyReal_noiselessGate_2_of_imbalanced` in `Papers/arxiv-2205.04440/LogicGates.lean`; counterexample in `Papers/arxiv-2205.04440/ErrataCounterexamples.lean`.

---

### 5. Strict positivity condition in Markov-blanket symmetry

- **Source location**: `infoPaper_for_arxiv.tex`, Appendix A.1, Proposition 1 (`arXiv:2205.04440v2`).
- **Source statement**: For an arbitrary joint distribution $p(X)$ without a positivity hypothesis, Proposition 1 refers to "the minimal Markov blanket of $X$, $\mathrm{MB}_X$" and states $A \in \mathrm{MB}_B \iff B \in \mathrm{MB}_A$.
- **Note**: Without strict positivity of $p(X)$ (Pearl's positive-distribution condition for the intersection axiom of conditional independence), a unique least (minimum) Markov blanket need not exist (`not_exists_minimum_markovBlanket_asymm_fin3`), and inclusion-minimal Markov blankets need not be symmetric across choices. On `Fin 3 → Bool`, for $X_0 = X_1 = X_2 \sim \mathrm{Bernoulli}(1/2)$ (assigning probability $1/2$ to `(false, false, false)` and `(true, true, true)` and $0$ elsewhere), $M_0 = \{1\}$ is an inclusion-minimal Markov blanket of $0$ and $M_1 = \{2\}$ is an inclusion-minimal Markov blanket of $1$, so $1 \in M_0$ holds while $0 \in M_1$ fails (`errata5_diagonal_markovBlanket_counterexample`, alongside `errata5_markovBlanket_counterexample`).
- **Lean formalization**: Repaired uniqueness and symmetry theorems under strict positivity (`isMarkovBlanket_inter`, `existsUnique_minimalMarkovBlanket`, `minimalMarkovBlanket_symm`) in `Papers/arxiv-2205.04440/MarkovBlankets.lean`; counterexamples and amended identities (`IsInclusionMinimalMarkovBlanket`, `not_exists_minimum_markovBlanket_asymm_fin3`, `errata5_markovBlanket_counterexample`, `errata5_diagonal_markovBlanket_counterexample`, `errata5_markovBlanket_repaired`) in `Papers/arxiv-2205.04440/ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *Higher-Order Interactions and Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information*
- **Author(s)**: Abel Jansma
- **Copyright**: Copyright © 2022 Abel Jansma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04440 (`arXiv:2205.04440v2`, `infoPaper_for_arxiv.tex`); DOI: https://doi.org/10.3390/e25040648 (*Entropy* 2023, 25(4), 648)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a formalization in Lean 4 of Abel Jansma's paper *"Higher-Order Interactions and Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information"* (`arXiv:2205.04440v2`, `infoPaper_for_arxiv.tex`, *Entropy* 2023, 25(4), 648). All definitions, lemmas, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s or custom axioms, scoped inside `namespace Papers.arxiv_2205_04440`.

### Scope Notes

- **Gaussian causal DAG dynamics (`CausalDAGs.lean`)**: Following the generative specification in Section 4.2, the threshold-rounded conditional distributions of the six 3-node causal DAGs are derived directly from Mathlib's real Gaussian measure (`ProbabilityTheory.gaussianReal 0 v`), and all pairwise/three-point model-free interactions, covariance signs, partial-covariance numerators, mutual informations, and 6-way sign-pattern separations are established analytically in closed form for arbitrary noise variance $v > 0$ and orphan Bernoulli parameter $p \in (0, 1)$, specialized at the paper's simulation parameters ($p = 1/2, \sigma = 2/5$). Empirical Monte Carlo sampling ($100\text{k}$ draws) and bootstrap sign-flip frequencies ($F$ and $p$-values in Tables 4–9) are not simulated stochastically; instead, exact population quantities are proved.
- **Categorical product lattices (`ModelFreeInteractions.lean`, `DyadicTriadic.lean`)**: The order-theoretic product-chain Möbius formula (`mu_pi_linearOrder_apply`), transitivity (`catInteraction2_trans`), and bridge to Möbius inversion (`catInteraction2_fin3_eq_mobius`) are proved for two-variable ordinal product lattices `Fin 2 → Fin n`, while three-variable categorical 3-point interactions (`catInteraction3`), coordinate-swap antisymmetry, and full 216-triple separation of the dyadic and triadic distributions are proved on `Fin 3 → Fin 4`.
- **Statement discrepancies (`## Formalization Notes`)**: Five mathematical discrepancies in `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`) identified during formalization (sign conventions in entropy-from-MI Möbius inversion, marginal surprisal vs. marginal probability in generalized pointwise mutual information, dual outeraction domain vs. left-column cells in the 3-variable diagram, missing minus sign on $H(C)$ in Table 2, and strict positivity in Markov-blanket symmetry) are documented in `## Formalization Notes`, proved in amended form in the main modules, and accompanied by explicit counterexamples in `ErrataCounterexamples.lean`.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2205_04440` | Umbrella export | Re-exports all modules for `arXiv:2205.04440v2` (`infoPaper_for_arxiv.tex`) |
| `Papers.arxiv_2205_04440.ModelFreeInteractions` | Section 2.1, Section 3.1–3.2 | Iterated Boolean derivatives (`iterBoolDeriv`), model-free interactions (`mfi`), Boolean Möbius equivalence (`mfiMobius_eq_mfi`), 1-/2-/3-point log-ratios, conditional independence vanishing, inverse surprisal expansion, generalized Ising couplings (`ising_mfi_eq`), product-chain Möbius function (`mu_pi_linearOrder_apply`), and categorical pairwise interactions (`catInteraction2`) |
| `Papers.arxiv_2205_04440.MobiusEntropy` | Section 2.2, Section 4 (opening) | Boolean powerset Möbius function $\mu(s,t) = (-1)^{\|t\| - \|s\|}$, subset Möbius inversion, higher-order mutual information (`higherMutualInfo`), McGill–Yeung three-variable bounds, repaired entropy-from-MI inversion (`subsetEntropyReal_eq_sum_higherMutualInfo`), and pointwise mutual information (`pointwiseMutualInfo`) |
| `Papers.arxiv_2205_04440.DualLattices` | Section 3.3 | Order-dual powerset Möbius inversion, differential mutual information (`dualHigherMutualInfo`), outeractions (`outeraction`, `outeraction_singleton_eq`), formal surprisal space (`SurprisalSpace`, `evalMap`, `expectationMap`), and the commuting Möbius–expectation–evaluation diagram |
| `Papers.arxiv_2205_04440.LogicGates` | Section 4.1, Tables 1–3 | All six 2-input binary gates (`LogicGate2`), noisy/noiseless joint PMFs, Table 1 MFI hierarchy, Table 2 marginal entropies and mutual informations, 3-input XOR/AND/OR 4-point hierarchy, and Table 3 outeractions (`gateOuteraction3`, `signedOuteraction3`, `symSignedOuteraction3`) separating all six gates |
| `Papers.arxiv_2205_04440.CausalDAGs` | Section 4.2, Figure 4, Appendix A.2 | Real Gaussian tail probabilities (`gaussianUpperTail`), all six 3-node causal DAG dynamics (`CausalScenario`), exact closed-form MFIs, 6-way sign-pattern injectivity (`scenario_mfiSignPattern_injective`), and comparison against DAG adjacency, covariance, partial covariance, and mutual information |
| `Papers.arxiv_2205_04440.DyadicTriadic.Basic` | Section 4.3, Table 4 | Categorical 3-point interaction (`catInteraction3`), coordinate-swap antisymmetry, unrestricted zero-sum property, binary-string construction of dyadic and triadic supports, and noiseless/`ε`-noisy distributions |
| `Papers.arxiv_2205_04440.DyadicTriadic` | Section 4.3, Appendix A | Equality of 1- and 2-variable marginals, subset Shannon entropies, and higher mutual informations for dyadic and triadic distributions vs. separation via `catInteraction3` and the 216-triple sum `symCatInteraction3` ($0$ vs. $64 \log(\varepsilon / p)$) |
| `Papers.arxiv_2205_04440.MarkovBlankets` | Appendix A.1 | Conditional expectation reformulation of 2-point MFIs, Pearl Markov blankets (`IsMarkovBlanket`, `IsMinimalMarkovBlanket`), existence/uniqueness and symmetry under positivity (`minimalMarkovBlanket_symm`), Theorem 2 (`mfi_ne_zero_imp_pairwise_markovConnected`), underconditioning bias (`underconditioning_bias`), and the 8-node network witness |
| `Papers.arxiv_2205_04440.ErrataCounterexamples` | All formalization notes | Explicit `PMF` counterexamples and amended identities for the five source discrepancies in `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`) |
