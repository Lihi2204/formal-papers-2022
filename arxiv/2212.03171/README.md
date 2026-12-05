# Exponential Taylor Series (`arXiv:2212.03171v1`)

Lean 4 formalization of André Pedroso Kowacs, *"Exponential Taylor Series"*, `arXiv:2212.03171v1`.

## Formalization Notes

This file records three statement discrepancies identified while formalizing
André Pedroso Kowacs, *"Exponential Taylor Series"*, `arXiv:2212.03171v1`
(`main.tex`), together with the corresponding Lean 4
counterexamples and amended theorems proved under standard Lean axioms.

---

### 1. Boundary Endpoints in Corollary 1 (`main.tex`, lines 81–84)

- **Compiled source location (`arXiv:2212.03171v1`)**: `main.tex`,
  Section 4, Corollary 1, second claim (lines 81–84).
- **Source statement**: For a $T$-periodic function $a \in C^\infty(\mathbb{R})$ with $T > 0$,
  $\lambda = \frac{2\pi i}{T}$, and $\sup_{\xi \in [0, T]} |D^{\lambda,(N)} a(\xi)| \le C_0 (N + k)!$
  for some $C_0 > 0$ and $k \in \mathbb{N}$, the $\lambda$-exponential Taylor series centered at
  $x_0$ is stated to converge uniformly to $a$ on the closed interval
  $[x_0 - T / 6, x_0 + T / 6] \subset \mathbb{R}$.
- **Note**: As noted immediately preceding Corollary 1 (`main.tex`, line 74) and
  in Example 1 (`main.tex`, line 116), the strict inequality $|e^{(2\pi i / T)\eta} - 1| < 1$
  holds on the open range $|\eta| < T / 6$, whereas at the boundary endpoints
  $x = x_0 \pm T / 6$ one has $|e^{\pm \pi i / 3} - 1| = 2\sin(\pi / 6) = 1$. For the $1$-periodic
  smooth cosine function $a(x) = \cos(2\pi x)$ with $T = 1$, $\lambda = 2\pi i$, $x_0 = 0$,
  $C_0 = 1$, and $k = 1$, all hypotheses of Corollary 1 hold, yet at $x = 1 / 6 \in [-1 / 6, 1 / 6]$
  every term of index $j \ge 2$ has modulus $1 / 2$, so the series diverges at $x = 1 / 6$ and
  cannot converge uniformly on $[-1 / 6, 1 / 6]$.
- **Lean counterexample and amended statements** (`Papers/arxiv-2212.03171/OneDimConvergence.lean`):
  - Counterexample on $[-1 / 6, 1 / 6]$:
    `Papers.arxiv_2212_03171.not_tendstoUniformlyOn_expTaylorPoly_Icc_div_six`.
  - Uniform convergence on every compact subinterval $[x_0 - r, x_0 + r]$ with $0 \le r < T / 6$:
    `Papers.arxiv_2212_03171.tendstoUniformlyOn_expTaylorPoly_Icc_of_lt_div_six`.
  - Pointwise absolute convergence (`HasSum` and `tsum`) on the open interval
    $|x - x_0| < T / 6$:
    `Papers.arxiv_2212_03171.hasSum_expTaylorTerm_of_abs_sub_lt_div_six` and
    `Papers.arxiv_2212_03171.expTaylorSeriesSum_eq_of_abs_sub_lt_div_six`.

---

### 2. Reciprocal Ratio Limit ($\limsup$ vs. $\liminf$) in Theorem 2 (`main.tex`, lines 94–105)

- **Compiled source location (`arXiv:2212.03171v1`)**: `main.tex`,
  Section 4, Theorem 2 (lines 94–105).
- **Source statement**: For $a \in C^\infty(\mathbb{R})$, $0 \neq \lambda \in \mathbb{C}$, and
  $x_0 \in \mathbb{R}$, Theorem 2 states that the $\lambda$-exponential Taylor series centered at
  $x_0$ converges for all $x$ satisfying $|e^{\lambda(x - x_0)} - 1| < r_{x_0}$ (and, when
  $\lambda = \frac{2\pi i}{T}$ with $T > 0$, for $|x - x_0| < \frac{T \arcsin(r_{x_0} / 2)}{\pi}$
  if $r_{x_0} \le 2$, or for all $x$ otherwise), with $r_{x_0}$ written as
  $\limsup_{j \to \infty} \frac{j \, |D^{\lambda,(j)} a(x_0)|}{|D^{\lambda,(j+1)} a(x_0)|}$.
- **Note**: The proof (`main.tex`, lines 103–105) applies d'Alembert's ratio test
  $\limsup_{n \to \infty} \frac{|a_{n+1}|}{|a_n|} < 1$ to
  $a_j = \frac{1}{j!} D^{\lambda,(j)} a(x_0) (e^{\lambda(x - x_0)} - 1)^j$. Taking reciprocals to
  isolate $|e^{\lambda(x - x_0)} - 1|$ replaces $\limsup$ by $\liminf$:
  $$\left(\limsup_{j \to \infty} \frac{|D^{\lambda,(j+1)} a(x_0)|}{(j + 1)\,|D^{\lambda,(j)} a(x_0)|}\right)^{-1}
    = \liminf_{j \to \infty} \frac{j \, |D^{\lambda,(j)} a(x_0)|}{|D^{\lambda,(j+1)} a(x_0)|}.$$
  For the smooth $1$-periodic function
  $a(x) = \frac{e^{2\pi i x}}{1 + 4(e^{2\pi i x} - 1)^2}$ (`ratioCounterexample`) with $T = 1$,
  $\lambda = 2\pi i$, and $x_0 = 0$, every derivative
  $D^{2\pi i,(j)} a(0) = j! \, (-4)^{\lfloor j / 2 \rfloor}$ is nonzero, the reciprocal-ratio
  $\limsup$ equals $1$ (both in $\mathbb{R}$ and in $[0, \infty]$) while the $\liminf$ equals
  $1 / 4$, and at $x = 1 / 8$ both $|e^{2\pi i / 8} - 1| = \sqrt{2 - \sqrt{2}} < 1$ and
  $|1 / 8 - 0| < \frac{\arcsin(1 / 2)}{\pi} = \frac{1}{6}$ hold while the even-indexed terms satisfy
  $|a_{2m}| = (4(2 - \sqrt{2}))^m \to \infty$ and the series diverges.
- **Lean counterexample and amended statements** (`Papers/arxiv-2212.03171/RatioCounterexample.lean`,
  `Papers/arxiv-2212.03171/Defs.lean`, `Papers/arxiv-2212.03171/RatioTest.lean`):
  - Counterexample: `Papers.arxiv_2212_03171.ratioCounterexample`,
    `Papers.arxiv_2212_03171.exists_contDiff_limsup_ratio_gt_divergent`,
    `Papers.arxiv_2212_03171.not_summable_expTaylorTerm_ratioCounterexample`, and
    `Papers.arxiv_2212_03171.not_exists_tendsto_expTaylorPoly_ratioCounterexample`.
  - Repaired $\liminf$ ratio radius in $[0, \infty]$ and convergence theorems:
    `Papers.arxiv_2212_03171.expTaylorRatioRadius`,
    `Papers.arxiv_2212_03171.summable_expTaylorTerm_of_norm_lt_expTaylorRatioRadius`,
    `Papers.arxiv_2212_03171.hasSum_expTaylorTerm_of_norm_lt_expTaylorRatioRadius`,
    `Papers.arxiv_2212_03171.tendsto_expTaylorPoly_of_norm_lt_expTaylorRatioRadius`,
    `Papers.arxiv_2212_03171.summable_expTaylorTerm_two_pi_I_div_of_le_two`,
    `Papers.arxiv_2212_03171.summable_expTaylorTerm_two_pi_I_div_of_gt_two`, and
    `Papers.arxiv_2212_03171.summable_expTaylorTerm_two_pi_I_div`.

---

### 3. Alternating Sign Factor in the General Stirling Series at $u = 1$ (`main.tex`, line 151)

- **Compiled source location (`arXiv:2212.03171v1` / staged `main.tex`)**: `main.tex`,
  Section 4, Example 3 in the staged `main.tex` (Example 2, line 151 in `arXiv:2212.03171v1`),
  penultimate display.
- **Source statement**: Generalizing the $k = 2$ evaluation
  $\sum_{j=2}^{\infty} \frac{S_{(j)}^{(2)}}{j!} = \frac{\log(2)^2}{2}$ (`main.tex`, line 148),
  line 151 writes
  $$\sum_{j=k}^{\infty} \frac{(-1)^j S_{(j)}^{(k)}}{j!} = \frac{\log(2)^k}{k!}$$
  for all $k \in \mathbb{N}$, where $S_{(j)}^{(k)}$ is the signed Stirling number of the first kind
  defined by $x(x - 1)\cdots(x - n + 1) = \sum_{k=0}^{n} S_{(n)}^{(k)} x^k$ (`main.tex`, line 121).
- **Note**: Evaluating $a(x) = x^k$ at $x = 1$ with $\lambda = \log 2$ and
  $x_0 = 0$ gives $(e^{\lambda(1 - 0)} - 1)^j = (2^1 - 1)^j = 1^j = 1$ (unlike $x = -1$ on lines
  149 and 152, where $(2^{-1} - 1)^j = (-1)^j / 2^j$). Because $S_{(j)}^{(k)} = s(j, k) =
  (-1)^{j - k} \genfrac{[}{]}{0pt}{}{j}{k}$ already carries the alternating sign $(-1)^{j - k}$,
  multiplying by $(-1)^j$ yields $(-1)^j s(j, k) = (-1)^k \genfrac{[}{]}{0pt}{}{j}{k}$, whose
  terms have constant sign $(-1)^k$ and whose partial sums diverge for every $k \ge 1$.
- **Lean counterexample and amended statement** (`Papers/arxiv-2212.03171/StirlingSeries.lean`):
  - Divergence of the $(-1)^j$-weighted series for every $k \ge 1$:
    `Papers.arxiv_2212_03171.not_tendsto_alternating_signedStirlingFirst_div_factorial`.
  - Repaired convergent identity $\lim_{N \to \infty} \sum_{j=k}^{N} \frac{s(j, k)}{j!} =
    \frac{\log(2)^k}{k!}$ for all $k \in \mathbb{N}$ (recovering line 148 at $k = 2$):
    `Papers.arxiv_2212_03171.tendsto_sum_signedStirlingFirst_div_factorial` and
    `Papers.arxiv_2212_03171.tendsto_sum_signedStirlingFirst_two_div_factorial`.

## Source & Attribution

- **Title**: Exponential Taylor Series
- **Author**: André Pedroso Kowacs (with advisor acknowledgment in the preprint title block: Alexandre Kirilov)
- **Copyright**: Copyright © 2022 André Pedroso Kowacs, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2212.03171 (formalized version: `arXiv:2212.03171v1`, dated 2022-11-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: `Papers/arxiv-2212.03171.lean`, the Lean 4 modules in `Papers/arxiv-2212.03171/`, and `README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:2212.03171v1`, translating its definitions, theorems, examples, and proofs into machine-checked Lean 4 code (including formal counterexamples and repaired statements for three statement discrepancies documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original author or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, inline periodic/modulus claim, and worked infinite-series example in `arXiv:2212.03171v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, inside `namespace Papers.arxiv_2212_03171`:

1. **Exponential Differential Operators and Signed Stirling Basis (Section 3, Definition 1; Section 4, Lemma 1 & Definition 3)**:
   - Recursive one-dimensional operators $D^{\lambda,(j)}$ (`iterExpDeriv`), locality, $C^k$ and $C^\infty$ regularity preservation, linearity, $T$-periodicity preservation, and action on exponential modes $t \mapsto e^{\alpha \lambda t}$.
   - Expansion of $D^{\lambda,(N)}$ ($N \ge 1$) in terms of signed Stirling numbers of the first kind `Nat.signedStirlingFirst` and ordinary iterated derivatives (`iterExpDeriv_eq_sum_signedStirlingFirst`).
   - Multi-dimensional partial operators $D_{x_i}^{\lambda,(j)}$ (`coordExpDeriv`), mixed-operator commutativity on $C^k$ open domains (`coordExpDeriv_comm`), multi-index operators $D^{\lambda,(\gamma)}$ (`multiExpDeriv`), exponential monomials $(e^{\lambda x} - 1)^\gamma$ (`expSubOneMonomial`), and closed coordinate boxes $Q(x, \tilde{x})$ (`coordBox`).
2. **One-Dimensional Exponential Taylor Formula, Periodic Bounds, and Remainder Convergence (Section 4, Theorem 1, Periodic Remarks, Definition 2, and Corollary 1)**:
   - Explicit integral remainder $R_N(x, x_0)$ (`expTaylorRemainder`), exact Taylor identity $a(x) = P_N(x) + R_N(x, x_0)$ (`eq_expTaylorPoly_add_expTaylorRemainder`), and chained supremum bounds over open segments $[[x_0, x]]$ and symmetric modulus balls (`norm_expTaylorRemainder_le_sSup_openSegment`, `norm_expTaylorRemainder_le_expModulusSup`, `expTaylor_oneDim`).
   - For $\lambda = \frac{2\pi i}{T}$, $T$-periodicity of the exponential Taylor polynomial and remainder, together with $|e^{(2\pi i / T)\eta} - 1| = 2|\sin(\pi\eta / T)| \le 2$ and $< 1$ on $|\eta| < |T| / 6$.
   - Ordered partial-sum convergence when the open-segment remainder estimate vanishes, uniform convergence on compact subintervals $[x_0 - r, x_0 + r]$ for $0 \le r < T / 6$, pointwise absolute convergence on $|x - x_0| < T / 6$ under factorial growth of $D^{2\pi i / T,(N)} a$, positive non-vacuity witness (`exists_oneDim_corollary_witness`), and a smooth $1$-periodic cosine counterexample at the boundary endpoints $x = x_0 \pm T / 6$ (see `## Formalization Notes` §1).
3. **Ratio-Test Convergence Radius (Section 4, Theorem 2)**:
   - Ratio-test convergence radius $r_{x_0} = \liminf_{j \to \infty} \frac{j \, \|D^{\lambda,(j)} a(x_0)\|}{\|D^{\lambda,(j+1)} a(x_0)\|} \in [0, \infty]$ (`expTaylorRatioRadius`), summability when $\|e^{\lambda(x - x_0)} - 1\| < r_{x_0}$, and periodic specialization $|x - x_0| < \frac{T \arcsin(r_{x_0} / 2)}{\pi}$ for $r_{x_0} \le 2$ (or all $x \in \mathbb{R}$ for $r_{x_0} > 2$), paired with non-vacuity witnesses for both branches (`exists_ratioRadius_le_two_witness`, `exists_ratioRadius_gt_two_witness`) and a smooth $1$-periodic counterexample to the $\limsup$ formulation (`ratioCounterexample`; see `## Formalization Notes` §2).
4. **Worked Trigonometric, Logarithmic, and Stirling Series (Section 4, Examples 1 & 2)**:
   - $1$-periodic cosine expansion $\cos(2\pi x) = 1 + \sum_{j=2}^{\infty} \frac{(-1)^j}{2}(e^{2\pi i x} - 1)^j$ for $|x| < 1 / 6$.
   - Linear expansions $x = \sum_{j=1}^{\infty} \frac{(-1)^{j-1}}{j \, 2\pi i}(e^{2\pi i x} - 1)^j$ (ordered partial sums on $|x| \le 1 / 6$ and `HasSum` on $|x| < 1 / 6$), $x = \sum_{j=1}^{\infty} \frac{(-1)^{j-1}}{j \log k}(k^x - 1)^j$ for $1 < k \in \mathbb{N}$ and $k^x - 1 < 1$ (including direct `expTaylorTerm` bridge `hasSum_expTaylorTerm_id_log_nat`), and $\sum_{j=1}^{\infty} \frac{1}{j}\left(\frac{k - 1}{k}\right)^j = \log k$.
   - Signed Stirling series $\lim_{N \to \infty} \sum_{j=k}^{N} \frac{s(j, k)}{j!} = \frac{(\log 2)^k}{k!}$ and $\sum_{j=k}^{\infty} \frac{(-1)^j s(j, k)}{2^j j!} = (-1)^k \frac{(\log 2)^k}{k!}$ for all $k \in \mathbb{N}$ (including the $k = 2$ specializations and the divergence proof for the $(-1)^j$-weighted variant on line 151; see `## Formalization Notes` §3).
5. **Multi-Dimensional Exponential Taylor Theorem and Convergence (Section 4, Theorem 3 and Corollary 2)**:
   - Multi-dimensional remainder bound on open domains containing $Q(x, \tilde{x})$ and on open-interval rectangles $U_1 \times \dots \times U_n$ (`norm_sub_expTaylorMultiPoly_le_of_coordBox_subset`, `norm_sub_expTaylorMultiPoly_le_pi`, `exists_expTaylorMultiRemainder`).
   - Local absolute multi-index summability (`HasSum` over `MultiIndex n`) and total-degree partial-sum convergence on $\|x - \tilde{x}\|_\infty < \delta_\lambda$ under local factorial bounds $\sup_{y \in V} |D^{\lambda,(\gamma)} a(y)| \le A \gamma!$ (`exists_pos_hasSum_expTaylorMultiTerm_of_open`, `exists_pos_hasSum_expTaylorMultiTerm_pi`), instantiated on a non-degenerate $2$-dimensional smooth witness (`twoDimBenchmark`).

## Module Map

| Source section (`main.tex`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 3 (Def. 1); Section 4 (Def. 2, Thm. 2, Def. 3) | `Papers/arxiv-2212.03171/Defs.lean` | Core definitions: `iterExpDeriv`, `expTaylorTerm`, `expTaylorFormalSeries`, `expTaylorPoly`, `expTaylorSeriesSum`, `expTaylorRemainder`, `expModulusSup`, `expTaylorRatioRadius`, `coordExpDeriv`, `multiExpDeriv`, `expSubOneMonomial`, `coordBox`, `multiDegLtFinset`, `multiDegEqFinset`, `expTaylorMultiTerm`, `expTaylorMultiPoly` |
| Section 3 (Def. 1); Section 4 (Lemma 1) | `Papers/arxiv-2212.03171/Operators.lean` | 1D operator regularity/linearity/periodicity, open segments, signed Stirling expansion, `expModulusSup` API |
| Section 4 (Def. 3) | `Papers/arxiv-2212.03171/MultiDimOperators.lean` | Partial/multi-index exponential derivative regularity & commutativity, monomials, coordinate boxes, degree-slice decompositions |
| Section 4 (Theorem 1, periodic remarks) | `Papers/arxiv-2212.03171/OneDimTaylor.lean` | 1D Taylor formula & remainder bounds, $T$-periodicity & $|e^{(2\pi i / T)\eta} - 1|$ estimates |
| Section 4 (Corollary 1) | `Papers/arxiv-2212.03171/OneDimConvergence.lean` | Corollary 1 convergence criteria, positive non-vacuity witness, and $T / 6$ endpoint counterexample |
| Section 4 (Theorem 2) | `Papers/arxiv-2212.03171/RatioTest.lean` | Repaired $\liminf$ ratio-test convergence and periodic $\arcsin$ radius criteria |
| Section 4 (Theorem 2) | `Papers/arxiv-2212.03171/RatioCounterexample.lean` | Smooth $1$-periodic $\limsup$ counterexample and non-vacuity witnesses for both $r \le 2$ and $r > 2$ branches |
| Section 4 (Example 1 & Example 2 linear/log) | `Papers/arxiv-2212.03171/Examples.lean` | Cosine series and linear $2\pi i$ and $\log k$ expansions |
| Section 4 (Example 2 Stirling series) | `Papers/arxiv-2212.03171/StirlingSeries.lean` | Signed Stirling infinite series identities and line 151 sign-factor divergence |
| Section 4 (Theorem 3) | `Papers/arxiv-2212.03171/MultiDimTaylor.lean` | Multi-dimensional exponential Taylor theorem and coordinate-box remainder bounds |
| Section 4 (Corollary 2) | `Papers/arxiv-2212.03171/MultiDimConvergence.lean` | Local factorial-growth series convergence and $2$-dimensional coupled benchmark witness |
| Paper umbrella | `Papers/arxiv-2212.03171.lean` | Public re-export of all modules for `arXiv:2212.03171v1` |
