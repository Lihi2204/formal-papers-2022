# Critical Long-Range Percolation Box Diameter (`arXiv:2211.16500`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianqi Wu, *"A sharp leading order asymptotic of the diameter of a long range percolation graph"* (`arXiv:2211.16500`).

## Formalization Notes

The notes below record mathematical statement discrepancies and minor equation nuances observed while formalizing Tianqi Wu, *"A sharp leading order asymptotic of the diameter of a long range percolation graph"* (`LRP_arxiv_preprint.tex`, `arXiv:2211.16500`).

---

### 1. Statement discrepancy in Lemma  (boundary cases $|V| \le 1$ and $V^c = \emptyset$)

- **Source location**: `LRP_arxiv_preprint.tex`, Section 3, Lemma  (lines 324–329), `arXiv:2211.16500`.
- **Note**: The lemma states that there exist finite, positive constants $c = c(d)$, $C = C(d)$, and $N_*$ such that for all $N \ge N_*$, every site $x \in [N]^d$, and every subset $V \subseteq [N]^d$,
  $$c \log\left(\frac{N^d}{|V^c|}\right) \le \rho(x, V) \le C \log |V|.$$
  As written without side conditions on $V$:
  1. For the upper bound, when $|V| = 1$ and the unique site $y \in V$ satisfies $\|x - y\|_1 = 1$, we have $\rho(x, V) = \beta / 1^d = \beta > 0$, whereas $C \log |V| = C \log 1 = 0$ (and when $V = \emptyset$, $\log |V|$ is singular).
  2. For the lower bound, when $V = [N]^d$ we have $|V^c| = 0$, so the ratio $N^d / |V^c|$ divides by zero.
  3. Because $\rho(x, V) = \sum_{y \in V,\, y \neq x} \beta / \|x - y\|_1^d$ carries the factor $\beta$, the constants $c$ and $C$ depend on both $d$ and $\beta$ (rather than $d$ alone).
- **Lean counterexample**: `Papers.arxiv_2211_16500.weight_estimate_counterexample` in [WeightBounds.lean](Papers/arxiv_2211_16500/WeightBounds.lean) proves that for every $d \ge 1$, $N \ge 1$, $\beta > 0$, and $C \in \mathbb{R}$, taking $x = 0$ and $V = \{e_0\}$ (where $e_0$ is the first standard unit vector in $[N]^d$) satisfies $V \neq \emptyset$, $V^c \neq \emptyset$, and $C \log |V| < \rho(x, V)$.
- **Amended statements**:
  - `Papers.arxiv_2211_16500.siteWeight_le_mul_log_card_add_one` proves $\rho(x, V) \le C(\beta, d) \log(|V| + 1)$ for all $N \in \mathbb{N}$, $x \in [N]^d$, and $V \subseteq [N]^d$.
  - `Papers.arxiv_2211_16500.siteWeight_le_mul_log_of_two_le` proves $\rho(x, V) \le C(\beta, d) \log N$ for all $N \ge 2$, $x \in [N]^d$, and $V \subseteq [N]^d$ (the form used in the proof of Lemma ).
  - `Papers.arxiv_2211_16500.mul_log_div_card_compl_le_siteWeight` proves $c(\beta, d) \log(N^d / |V^c|) \le \rho(x, V)$ for all $N \ge 1$, $x \in [N]^d$, and $V \subseteq [N]^d$ with $V^c \neq \emptyset$.

---

### 2. Nearest-neighbor edge probability in 

- **Source location**: `LRP_arxiv_preprint.tex`, Section 3, equation  (lines 307–314), `arXiv:2211.16500`.
- **Note**: Under the connection probability definition , pairs with $\|x - y\|_1 = 1$ are connected with probability $1$ rather than $1 - e^{-\beta}$. Consequently, for $y \notin S$ adjacent in $\ell_1$ to some $x \in S$, $\mathbb{P}(y \leftrightarrow S) = 1 \neq 1 - e^{-\rho(y, S)}$, and hence exact equality in ,
  $$\mathbb{E}\bigl[|\partial B_{m+1}| \mid \mathbf{B}_m\bigr] = \sum_{y \in B_m^c} \bigl(1 - \exp(-\rho(y, \partial B_m))\bigr),$$
  does not hold in general.
- **Lean counterexample**: `Papers.arxiv_2211_16500.sum_of_prob_counterexample` in [WeightBounds.lean](Papers/arxiv_2211_16500/WeightBounds.lean) proves the strict inequality for $d = 1$, $N = 2$, $\beta = 1$, $m = 0$, and $U = \{0\}$.
- **Amended statements**: `Papers.arxiv_2211_16500.sum_one_sub_exp_neg_siteWeight_le_cond_expectation` establishes the unconditional lower bound $\sum_{y \in B_m^c} (1 - e^{-\rho(y, \partial B_m)}) \le \mathbb{E}[|\partial B_{m+1}| \mid \mathbf{B}_m]$ (since $0 \le e^{-\beta}$), and `Papers.arxiv_2211_16500.cond_expectation_le_nn_add_sum_siteWeight` bounds the at most $2d |\partial B_m|$ nearest-neighbor sites separately to give $\mathbb{E}[|\partial B_{m+1}| \mid \mathbf{B}_m] \le 2d |\partial B_m| + \sum_{y \in B_m^c} \rho(y, \partial B_m)$, yielding the same leading-order upper bound in Lemma .

---

### 3. Nearest-neighbor edge probability in 

- **Source location**: `LRP_arxiv_preprint.tex`, Section 2, equation  (lines 245–249), `arXiv:2211.16500`.
- **Note**: As in Item 2, the intermediate equality step
  $$\mathbb{P}(\partial B_m(U_x) \leftrightarrow \partial B_m(U_y) \text{ in } G_{m+1} \mid \mathbf{Z}_{2m}) = 1 - \exp\left(-\sum_{z \in \partial B_m(U_x)} \sum_{w \in \partial B_m(U_y)} \frac{\beta}{\|z - w\|_1^d}\right)$$
  does not hold when $\partial B_m(U_x)$ and $\partial B_m(U_y)$ contain a nearest-neighbor pair $\|z - w\|_1 = 1$, because that edge is open with probability $1$ rather than $1 - e^{-\beta}$.
- **Lean counterexample**: `Papers.arxiv_2211_16500.uniform_estimate_counterexample` in [MainTheorem.lean](Papers/arxiv_2211_16500/MainTheorem.lean) proves the strict inequality for $d = 1$, $N = 2$, $\beta = 1$, $m = 0$, $U_x = \{0\}$, and $U_y = \{1\}$.
- **Amended statements**: `Papers.arxiv_2211_16500.two_balls_meet_cond_eq_one_sub_prod` gives the exact product formula $1 - \prod_{(z, w)} (1 - p_{z, w})$, and `Papers.arxiv_2211_16500.two_balls_meet_cond_ge` establishes the inequality  itself unconditionally.

---

### 4. Formalization note on the $\ell_1$-ball volume bound in 

- **Source location**: `LRP_arxiv_preprint.tex`, Section 2, line 277, `arXiv:2211.16500`.
- **Note**: In , $2 N^{-c_2 |U_x|} + 2 N^{-c_2 |U_y|} \le 4 N^{-c_2 R^d}$ assumes $|U_x| \ge R^d$ with unit coefficient, whereas at a corner of $[N]^d$ the exact $\ell_1$ ball cardinality is $|U_0| = \binom{R + d}{d} < R^d$ for $d \ge 2$ and large $R$. Using `card_boxL1Ball_ge` (`(R / d + 1)^d \le |U_x|` for $R / d \le N$) and absorbing $d^{-d}$ into $c_2$ (or setting $R = d R_0$, as in `Papers.arxiv_2211_16500.stopping_time_and_diam_upper_rate`) yields the same polynomial decay $N^{-c_2' R^d}$.

## Source & Attribution

- **Title**: *A sharp leading order asymptotic of the diameter of a long range percolation graph*
- **Author(s)**: Tianqi Wu
- **Copyright**: Copyright © 2022 Tianqi Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16500 (`arXiv:2211.16500v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, corollaries, and main theorems of `LRP_arxiv_preprint.tex` (Sections 1–4) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or unproven assumptions:

- **Critical LRP model (`s = d`)**: random graph `lrpGraph` on the finite $d$-dimensional hypercube $[N]^d = \{0, 1, \dots, N\}^d$ (`BoxVertex d N`) under the independent Bernoulli product measure `lrpMeasure d N β hβ`, where $\ell_1$-nearest neighbors are connected with probability $1$ and non-adjacent sites $x, y$ with probability $1 - \exp(-\beta / \|x - y\|_1^d)$.
- **Iterative ball process & concentration**: the Markovian $m$-step graph expansion $B_m(U)$ and boundary $\partial B_m(U)$ (`ballProcess`), fresh-edge conditional independence across `crossingEdges`, sharp logarithmic site-weight estimates (`WeightBounds`), iterative conditional expectation growth bounds (`prob_iterate`), conditional Chernoff concentration (`chernoff_boundary_cond`), and multi-step exponential concentration up to $m \le \alpha d \log N / \log \log N$ (`concentration`, `concentration_2`).
- **Diameter asymptotics**: the alternating two-ball stopping time `emeetTime`, cross-frontier meeting bounds, the quantitative upper rate `stopping_time_and_diam_upper_rate`, the sharp upper and lower bounds `main_theorem_upper` and `main_theorem_lower`, convergence in probability $D_N (\log \log N / \log N) \to d$ (`main_theorem`), and the Coppersmith–Gamarnik–Sviridenko scaling theorem (`prop_1`) with its equivalent graph-ball covering dichotomy (`prop_1_ball_dichotomy`, `prop_1_ball_dichotomy_at`).

A small boundary discrepancy in Lemma  (when $|V| = 1$ or $V^c = \emptyset$) and two intermediate nearest-neighbor equality steps are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2211_16500`.

| Module | Mathematical Role & Key Declarations | Source Labels |
|:--- |:--- |:--- |
| `Papers/arxiv_2211_16500.lean` | Umbrella module re-exporting all five modules below | All sections |
| [Elementary.lean](Papers/arxiv_2211_16500/Elementary.lean) | Exponential inequalities (`elementary_exp_bounds`, `mul_one_sub_le_one_sub_exp_neg`), two-sided Chernoff bounds (`two_sided_chernoff_bernoulli_sum_div`), discrete harmonic sum bounds, and iterated-log / stretched-exponential asymptotics | , , harmonic & asymptotic estimates |
| [Model.lean](Papers/arxiv_2211_16500/Model.lean) | Hypercube vertices `BoxVertex`, $\ell_1/\ell_\infty$ metrics, `lrpMeasure`, `lrpGraph`, `HasAllNearestNeighbors`, `graphExpansion`, `graphBoundary`, `ballProcess`, fresh-edge independence (`map_domRestrict_crossingEdges_cond`, `iIndepFun_boundaryAdjIndicator_cond`), and conditional expectations | , ,  |
| [WeightBounds.lean](Papers/arxiv_2211_16500/WeightBounds.lean) | Site weights `siteWeight` and symmetry (`sum_siteWeight_comm`), conditional expectation bounds (`sum_one_sub_exp_neg_siteWeight_le_cond_expectation`, `cond_expectation_le_nn_add_sum_siteWeight`), logarithmic weight estimates (`siteWeight_le_mul_log_card_add_one`, `siteWeight_le_mul_log_of_two_le`, `mul_log_div_card_compl_le_siteWeight`), counterexamples, and `prob_iterate` | , , , ,  |
| [Concentration.lean](Papers/arxiv_2211_16500/Concentration.lean) | Conditional Chernoff concentration (`chernoff_boundary_cond`), one-step growth (`prob_iterate_2`), prefix trajectory events (`goodStepEvent`, `goodPrefixEvent`), and multi-step concentration (`concentration_goodPrefixEvent`, `concentration`, `concentration_2`, `concentration_2_expansion_upper`) | , , , ,  |
| [MainTheorem.lean](Papers/arxiv_2211_16500/MainTheorem.lean) | Box-ball cardinality bounds (`card_boxL1Ball_ge`, `card_boxL1Ball_le`), alternating meeting time (`emeetTime`, `dist_le_of_emeetTime_le`), cross-frontier meeting probability (`two_balls_meet_cond_eq_one_sub_prod`, `two_balls_meet_cond_ge`, `prob_emeetTime_le_of_boundary_ge`), `stopping_time_and_diam_upper_rate`, `main_theorem`, `prop_1`, and `prop_1_ball_dichotomy` | , , , , , , ,  |

## Non-Vacuity Witness

The theorem `Papers.arxiv_2211_16500.lrpModel_nonvacuous_two_three` in [Model.lean](Papers/arxiv_2211_16500/Model.lean) exhibits an explicit nontrivial configuration on the $2$-dimensional box $[3]^2$ with $\beta = 1$, proving that `HasAllNearestNeighbors`, positive configuration probability, finite graph diameter bounded by $d N$, and nontrivial graph-boundary expansion hold jointly on an actual finite hypercube realization.

## Verification

- Scoped build: `lake build`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2211_16500'` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only)
