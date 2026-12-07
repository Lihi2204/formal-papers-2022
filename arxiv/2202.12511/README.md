# Formalization of `arXiv:2202.12511v2`: Optimal Tie-Breaker Designs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harrison H. Li and Art B. Owen, *"A general characterization of optimal
tie-breaker designs"* (`arXiv:2202.12511v2`, `stat.ME`, October 2022; compiled TeX source:
`rev2.tex`).

## Scope

All results are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s, zero external axioms, and zero megatheorems. All formalizable
compiled definitions, lemmas, propositions, theorems, corollaries, and Section 5 examples in
`rev2.tex` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- Seven localized statement discrepancies in `rev2.tex` (plus minor typographical notes in
  Sections 5.1, 5.3, and Appendix D) are accompanied by formal counterexamples and sharp repaired
  theorems; see [Formalization Notes](#formalization-notes) for details and exact Lean identifiers.
- Empirical trade-off/histogram figures (`uniform_efficiency.pdf`, `uniform_x2z.pdf`,
  `weibull_efficiency.pdf`, `weibull_x2z.pdf`, `head_start.pdf`) and external R plotting/numerical
  code comments are non-theorem illustrations; all exact analytical values from Tables 1–2 and
  Sections 5.1–5.3 are formally verified.

## Source & Attribution

- **Title**: *A general characterization of optimal tie-breaker designs*
- **Author(s)**: Harrison H. Li, Art B. Owen
- **Copyright**: Copyright © 2022 Harrison H. Li, Art B. Owen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12511 (`arXiv:2202.12511v2`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Umbrella re-export: [`Papers/arxiv_2202_12511.lean`](Papers/arxiv_2202_12511/) (root namespace
`Papers.arxiv_2202_12511`). A reusable generalized Neyman–Pearson theorem (`lemma:np`) was added
upstream in [`PaperLib/Statistics/HypothesisTesting/GeneralizedNeymanPearson.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/HypothesisTesting/GeneralizedNeymanPearson.lean).

| Module | Summary | Key Source Correspondence (`rev2.tex`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2202_12511/Defs.lean) | `IsCenteredFiniteVar`, design families, `infoMatrix`, `schurM`, `eff`, `psiD`, fixed-`x` equivalence, `genRdd`, `feasibleInputSpace` | §1 (`eq:short_term_gain` repaired), §2 (`ass:F`, `eq:I`, `eq:M`, fixed-`x` reduction) |
| [`ShortTermGainAndInfo.lean`](Papers/arxiv_2202_12511/ShortTermGainAndInfo.lean) | Repaired Lemma 1 + boundary counterexample, repaired Corollary 1 + two-point counterexample, `D`-/`c`-optimality equivalence, `det_schurM_eq`, `aStar`, Lemma 2 | `lemma:stg`, `corollary:M11`, `lemma:convex_combinations`, `eq:optimal_design` |
| [`CdfDifferentiability.lean`](Papers/arxiv_2202_12511/CdfDifferentiability.lean) | `IsSymmetricPositiveDensity`, truncated moment derivatives, quantile calculus, conditional mean monotonicity and endpoint limits | §4, Appendix D & Appendix E prerequisites |
| [`GlobalOptimalUniqueness.lean`](Papers/arxiv_2202_12511/GlobalOptimalUniqueness.lean) | Almost-everywhere uniqueness of `IsTwoRootComplForm` and `IsIntervalForm` designs | Appendix A uniqueness |
| [`GlobalOptimal.lean`](Papers/arxiv_2202_12511/GlobalOptimal.lean) | Lemma 3 moment-image separation, Proposition 1 (`pMaxAll`, `pMinAll`), Theorem 1 (`thm_alt_pmax_pmin`) | `lemma:np`, `prop:pmax_pmin`, `thm:alt_pmax_pmin`, Appendix B |
| [`MonotoneOptimal.lean`](Papers/arxiv_2202_12511/MonotoneOptimal.lean) | Proposition 2 (`pMaxMon`, `pMinMon`) characterization and interval of attainable `E[x^2 z]` over monotone designs | `prop:pmax_pmin_prime`, Appendix C |
| [`MonotoneTwoLevel.lean`](Papers/arxiv_2202_12511/MonotoneTwoLevel.lean) | Theorem 2 (`IsMonotoneTwoLevelAeForm`), §5.3 discrete monotone threshold existence, uniqueness, monotonicity, and boundary counterexamples | `thm:alt_pmax_pmin_mon`, §5.3 (`2073-2105`) |
| [`TradeOffClaimsAndThm3.lean`](Papers/arxiv_2202_12511/TradeOffClaimsAndThm3.lean) | Positivity of `infoMatrix` for atomless laws, `optEffAll`, Claims 1 & 2 (counterexamples + repairs), Theorem 3 | `claim:p_opt_min`, `claim:p_opt_max`, `thm:opt_eff_monotonicity`, Appendix D |
| [`TradeOff.lean`](Papers/arxiv_2202_12511/TradeOff.lean) | `optEffMon`, elementary Cauchy–Schwarz tail domination, Theorem 4 (`exists_monotone_dominating_rct`) | `thm:inadmissibility`, Appendix E |
| [`Examples.lean`](Papers/arxiv_2202_12511/Examples.lean) | §5.1 `Unif(-1, 1)` Table 1 (with `Δ` counterexample) & Table 2 numerics, §5.2 centered Weibull (`zBar < 0` inadmissibility + `zBar > 0` admissibility disproof), Gaussian & discrete witnesses | §5.1 (`table:param_list`, `table:unif_example`), §5.2 (`eq:weibull`) |

## Key Formalized Results

- **Lemma 1 (`lemma:stg`)**: `Papers.arxiv_2202_12511.exz_le_exz_genRdd`,
  `genRdd_unique_ae`, and boundary counterexample `lemma_stg_boundary_counterexample`.
- **Corollary 1 (`corollary:M11`)**: `schurM_00_nonneg_of_feasible`,
  `schurM_00_pos_of_lt_exzMax`, `schurM_00_pos_of_not_twoPoint`, `schurM_00_pos_of_noAtoms`, and
  counterexample `corollary_M11_counterexample`.
- **Lemma 2 (`lemma:convex_combinations`)**: `lemma_convex_combinations` and
  `convexCombinationOptimizer_isOptimal`.
- **Lemma 3 (`lemma:np`)**: `lemma_np`, `lemma_np_allDesigns`, and
  `lemma_np_monotoneDesigns` (wrapping `PaperLib` `generalizedNeymanPearson_exists`).
- **Proposition 1 (`prop:pmax_pmin`)**: `pMaxAll_isMax`, `pMinAll_isMin`,
  `isMax_ex2z_allDesigns_iff`, `isMin_ex2z_allDesigns_iff`, and `attainableX2Z_allDesigns_eq_Icc`.
- **Theorem 1 (`thm:alt_pmax_pmin`)**: `thm_alt_pmax_pmin`.
- **Proposition 2 (`prop:pmax_pmin_prime`)**: `isMax_ex2z_monotoneDesigns_iff`,
  `isMin_ex2z_monotoneDesigns_iff`, and `attainableX2Z_monotoneDesigns_eq_Icc`.
- **Theorem 2 (`thm:alt_pmax_pmin_mon`)**:
  `exists_isOptimalDesign_monotone_twoLevelAeForm`.
- **Claims 1 & 2 (`claim:p_opt_min`, `claim:p_opt_max`)**:
  `IAllMin_nonpos_of_zBar_neg`, `IAllMax_nonneg_of_zBar_pos`, and zero-gain counterexamples
  `claim1_zero_counterexample`, `claim2_zero_counterexample`.
- **Theorem 3 (`thm:opt_eff_monotonicity`)**: `strictAntiOn_optEffAll`,
  `thm_opt_eff_monotonicity`, and `thm_opt_eff_monotonicity_psiD`.
- **Theorem 4 (`thm:inadmissibility`)**: `exists_monotone_dominating_rct`,
  `exists_monotone_dominating_rct_of_symmetricPositiveDensity`, and non-symmetric
  `exists_monotone_dominating_rct_neg_of_tail`.
- **Section 5 & Joint Non-Vacuity**: `table1_pMaxAll`, `table1_pMinAll`, `table1_pMaxMon`,
  `table1_pMinMon`, `table1_threeLevel_delta_repaired`, `table1_delta_counterexample`,
  `unif_table2_*`, `unif_half_*`, `centeredWeibull_inadmissible_zBar_neg`,
  `centeredWeibull_rct_admissible_zBar_pos`, `discreteUpperDesign_ell_nonunique_at_min_counterexample`,
  `discreteUpperDesign_strict_overlap_counterexample`, `gaussian_nonvacuity_witness`,
  `discrete_empirical_witness`.

## Formalization Notes

### Formalization Errata and Statement Discrepancies (`arXiv:2202.12511v2`)

The items below record statement discrepancies identified when formalizing the compiled source
`rev2.tex` (`arXiv:2202.12511v2`, October 2022) in Lean 4. Every
discrepancy listed is verified by both an explicit counterexample theorem and a sharp repaired
theorem in `Papers.arxiv_2202_12511` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Finite-Population Short-Term Gain Formula (`rev2.tex:305`, `eq:short_term_gain`)

- **Compiled statement**: In Section 1 (`rev2.tex:305`), the average expected response under the
  two-line regression model is written as
  $$\mathbb{E}(y_i) = \beta_0 + \beta_2 (2\bar{p} - 1) + \beta_3 (2\overline{xp} - 1).$$
- **Discrepancy**: For centered running variables $\sum_{i=1}^n x_i = 0$ and $z_i \in \{-1, 1\}$
  with $\mathbb{E}(z_i \mid x_i) = 2p_i - 1$, one has $\mathbb{E}(x_i z_i) = 2\overline{xp}$ rather
  than $2\overline{xp} - 1$ (since $\frac{1}{n}\sum_{i=1}^n x_i = 0$). Whenever $\beta_3 \neq 0$, the
  extra $-1$ shifts the expected response by $-\beta_3$.
- **Formalized counterexample & repair** (`Papers/arxiv_2202_12511/Defs.lean`):
  - Counterexample: `Papers.arxiv_2202_12511.finiteTwoLineExpectedY_eq_short_term_gain_counterexample`
    (witnessed on $n = 2$, $x = (-1, 1)$, $p = (1/2, 1/2)$).
  - Repaired identity: `Papers.arxiv_2202_12511.finiteTwoLineExpectedY_eq_short_term_gain`,
    establishing $\beta_0 + \beta_2(2\bar{p} - 1) + \beta_3(2\overline{xp})$.

---

### 2. Boundary Case in Lemma 1 (`rev2.tex:700-719`, `lemma:stg`)

- **Compiled statement**: Lemma 1 quantifies over every $\bar{z} \in [-1, 1]$ and asserts the
  existence of a finite real threshold $t \in \mathbb{R}$ (`eq:generalized_rdd`) such that
  $p_{\bar{z}}(x) = 1$ for $x > t$ and $p_{\bar{z}}(x) = 0$ for $x < t$.
- **Discrepancy**: At the boundary levels $\bar{z} \in \{-1, 1\}$, no finite threshold $t \in \mathbb{R}$
  can achieve $\mathbb{E}(z) = \pm 1$ whenever the running variable distribution has full (or
  unbounded) support; one needs extended thresholds $t \in \overline{\mathbb{R}}$ (with $t = +\infty$
  giving $p \equiv 0$ for $\bar{z} = -1$ and $t = -\infty$ giving $p \equiv 1$ for $\bar{z} = 1$), or
  to restrict finite thresholds $t \in \mathbb{R}$ to $\bar{z} \in (-1, 1)$.
- **Formalized counterexample & repair** (`Papers/arxiv_2202_12511/ShortTermGainAndInfo.lean`):
  - Counterexample: `Papers.arxiv_2202_12511.lemma_stg_boundary_counterexample` on
    $\mathcal{N}(0, 1)$ (`gaussianReal 0 1`) for both $\bar{z} = -1$ and $\bar{z} = 1$.
  - Repair: `Papers.arxiv_2202_12511.genRdd_threshold_finite_of_Ioo` gives a finite threshold for
    $\bar{z} \in (-1, 1)$, and `Papers.arxiv_2202_12511.exz_le_exz_genRdd` proves the sharp bound
    and a.e. uniqueness over all $\bar{z} \in [-1, 1]$ using `t ∈ EReal`.

---

### 3. Degenerate Two-Point Boundary in Corollary 1 (`rev2.tex:900-906`, `corollary:M11`)

- **Compiled statement**: Corollary 1 asserts that $M_{11} = 1 - \bar{z}^2 - \overline{xz}^2 /
  \mathbb{E}(x^2) > 0$ unconditionally for every $(\bar{z}, \overline{xz}) \in \mathcal{J}$ under
  Assumption 1 (`ass:F`).
- **Discrepancy**: Under Assumption 1 alone (`IsCenteredFiniteVar μ`), $\mu$ may be supported on two
  points, e.g. $\mu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$. Here $\mathbb{E}(x) = 0$,
  $\mathrm{Var}(x) = 1 \in (0, \infty)$, and $\overline{xz}_{\max}(0) = 1$, so $(0, 1) \in \mathcal{J}$
  while $M_{11}(0, 1) = 1 - 0 - 1 / 1 = 0$. (In the paper's 0-based matrix indexing used in Lean,
  this entry is `schurM μ p 0 0`.)
- **Formalized counterexample & sharp repairs** (`Papers/arxiv_2202_12511/ShortTermGainAndInfo.lean`):
  - Counterexample: `Papers.arxiv_2202_12511.corollary_M11_counterexample` on
    $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ at $(0, 1) \in \mathcal{J}$.
  - Sharp repairs:
    - `Papers.arxiv_2202_12511.schurM_00_nonneg_of_feasible` ($M_{11} \ge 0$ everywhere on
      $\mathcal{J}$);
    - `Papers.arxiv_2202_12511.schurM_00_pos_of_lt_exzMax` ($M_{11} > 0$ whenever
      $\overline{xz} < \overline{xz}_{\max}(\bar{z})$);
    - `Papers.arxiv_2202_12511.schurM_00_pos_of_not_twoPoint` ($M_{11} > 0$ on all of
      $\mathcal{J}$ whenever $\mu$ is not supported on at most two points);
    - `Papers.arxiv_2202_12511.schurM_00_pos_of_noAtoms` ($M_{11} > 0$ on all of $\mathcal{J}$
      for atomless $\mu$).

---

### 4. Table 1 Three-Level Bandwidth Formula (`rev2.tex:1835`, `table:param_list`)

- **Compiled statement**: Row 1 of Table 1 (`rev2.tex:1835`) lists the half-width parameter of
  $p_{3;\bar{z},\Delta}$ for $\mathrm{Unif}(-1, 1)$ as $\Delta = 2(1 - \bar{z}^2 - 2\overline{xz})^{1/2}$,
  while the caption (`rev2.tex:1828`) notes $\Delta \in [0, \min((1 - \bar{z})/2, (1 + \bar{z})/2)]$.
- **Discrepancy**: For $\mathrm{Unif}(-1, 1)$ with quantile function $F^{-1}(u) = 2u - 1$, the
  cutoffs are $-\bar{z} \pm 2\Delta$, yielding $\mathbb{E}_{p_{3;\bar{z},\Delta}}(xz) =
  (1 - \bar{z}^2)/2 - 2\Delta^2$, so $\Delta = \frac{1}{2}(1 - \bar{z}^2 - 2\overline{xz})^{1/2}$
  rather than $2(1 - \bar{z}^2 - 2\overline{xz})^{1/2}$ (indeed, Section 5.1 at `rev2.tex:1917`
  uses $\Delta = 0.05 = \frac{1}{2}\sqrt{1 - (-0.7)^2 - 2(0.25)}$ for Table 2 rather than $0.2$).
  In addition, at $(\bar{z}, \overline{xz}) = (0, 0)$ the literal formula yields $\Delta = 2 > 1/2$,
  and at $(\bar{z}, \overline{xz}) = (0, 63/128)$ it yields an interior admissible $\Delta = 1/4$
  whose three-level design has $\mathbb{E}(xz) = 3/8 \neq 63/128$.
- **Formalized counterexample & repair** (`Papers/arxiv_2202_12511/Examples.lean`):
  - Counterexample: `Papers.arxiv_2202_12511.table1_delta_counterexample`.
  - Repair: `Papers.arxiv_2202_12511.table1_threeLevel_delta_repaired`.

---

### 5. Centered Weibull RCT Inadmissibility Sign Condition (`rev2.tex:1998-2002`, `eq:weibull`)

- **Compiled statement**: For the centered Weibull distribution $F(x) = 1 - \exp(-\sqrt{x + 2})$ on
  $I = (-2, \infty)$ (`eq:weibull`), Section 5.2 (`rev2.tex:1998-2002`) states: *"We see,
  as expected by Theorem 4, that once again the fully randomized design is
  inadmissible, even within the class of monotone designs, when $\bar{z} \neq 0$."*
- **Discrepancy**: Not only is this distribution asymmetric with $\mathbb{E}(x^2) = 20 \ge (-2)^2 = 4$
  (so Theorem 4's $\bar{z} > 0$ support-endpoint variance condition fails), the inadmissibility
  conclusion itself fails for **every** $\bar{z} \in (0, 1)$: every monotone design $p_2$ satisfying
  $\mathbb{E}_{p_2}(z) = \bar{z} \in (0, 1)$ and $\mathbb{E}_{p_2}(xz) > 0$ obeys
  $\mathbb{E}_{p_2}(x^2 z) \ge 20\bar{z}$ and consequently $\mathrm{Eff}(p_2) < \mathrm{Eff}(p_1) = 20(1 - \bar{z}^2)$,
  so the RCT is strictly admissible among monotone designs whenever $\bar{z} \in (0, 1)$. Conversely,
  for every $\bar{z} \in (-1, 0)$, the RCT is indeed inadmissible among monotone designs by an
  elementary Cauchy–Schwarz tail construction (`exists_monotone_dominating_rct_neg_of_tail`).
- **Formalized disproof & sharp repair** (`Papers/arxiv_2202_12511/Examples.lean`, `TradeOff.lean`):
  - Disproof for $\bar{z} \in (0, 1)$:
    `Papers.arxiv_2202_12511.centeredWeibull_rct_admissible_zBar_pos`.
  - Sharp repair for $\bar{z} \in (-1, 0)$:
    `Papers.arxiv_2202_12511.centeredWeibull_inadmissible_zBar_neg`.

---

### 6. Discrete Monotone Threshold Uniqueness & Strict Monotonicity Boundaries (`rev2.tex:2078, 2083-2084`)

- **Compiled statement**: In Section 5.3 (`rev2.tex:2078`), the text states that given $(t, \epsilon)$
  with $p(t) = \epsilon$, *"there is at most one value $\ell = \ell(t, \epsilon) \in [0, 1]$ such
  that the resulting design $p$ in the form of $p_{\max}^{\dag}$ in (26) satisfies the treatment
  fraction constraint $\mathbb{E}_p(z) = \bar{z}$."* Immediately below (`rev2.tex:2083-2084`), it
  states that $\mathbb{E}_{p^{(t, \epsilon)}}(xz) < \mathbb{E}_{p^{(t', \epsilon')}}(xz)$ and
  $\ell(t, \epsilon) > \ell(t', \epsilon')$ whenever $t > t'$ (or $t = t'$ and $p(t) < p'(t)$).
- **Discrepancies**:
  1. At the minimum sample point $t = \min_i x_i$ (where $\neg \exists i,\, x_i < t$), the value $\ell$
     is never attained on $\{x_1, \dots, x_n\}$, so every $\ell \in [0, \epsilon]$ yields the exact
     same empirical design and $\mathbb{E}_p(z)$.
  2. When $\epsilon_1 = 1$ at $t_1 = x_k > x_{k-1} = t_2$ and $\epsilon_2 = \ell(t_1, 1)$ (with no
     sample point strictly between $x_{k-1}$ and $x_k$), the two distinct parameter triples
     $(\ell, 1, t_1)$ and $(\ell, \ell, t_2)$ induce the identical vector $(p(x_1), \dots, p(x_n))$,
     giving $\mathbb{E}_{p^{(t_1, \epsilon_1)}}(xz) = \mathbb{E}_{p^{(t_2, \epsilon_2)}}(xz)$ and
     $\ell(t_1, \epsilon_1) = \ell(t_2, \epsilon_2)$ despite $t_1 > t_2$ and $\exists i,\, x_i < t_2$.
- **Formalized counterexamples & sharp repairs** (`Papers/arxiv_2202_12511/MonotoneTwoLevel.lean`):
  - Counterexamples:
    `Papers.arxiv_2202_12511.discreteUpperDesign_ell_nonunique_at_min_counterexample` (on
    $x = (-3, 0, 1, 2)$, $t = -3$, $\epsilon = 1/4$, $\bar{z} = 5/8$, $\ell \in \{0, 1/4\}$) and
    `Papers.arxiv_2202_12511.discreteUpperDesign_strict_overlap_counterexample` (on
    $x = (-2, -1, 1, 2)$, $\bar{z} = 1/2$, $(2/3, 1, 2)$ vs $(2/3, 2/3, 1)$).
  - Sharp repairs: `Papers.arxiv_2202_12511.discreteUpperDesign_ell_unique` (under
    $\exists i,\, x_i < t$), `discreteUpperDesign_exz_lt_of_eq_threshold` (same threshold),
    `discreteUpperDesign_exz_le_and_ell_le` (weak $\le$ with explicit non-overlap conditions for
    strictness), and `discreteUpperDesign_params_unique` (canonical $\ell < \epsilon \le 1$).

---

### 7. Boundary Strictness at $\overline{xz} = 0$ in Claims 1 & 2 (`rev2.tex:2404-2409`, `claim:p_opt_min`, `claim:p_opt_max`)

- **Compiled statement**: Claim 1 asserts $I_{\mathcal{F};\min}(\bar{z}, \overline{xz}) \le 0 <
  a^*(\bar{z}, \overline{xz})$ for all $(\bar{z}, \overline{xz}) \in \mathcal{J}$ with $\bar{z} < 0$,
  and Claim 2 asserts $I_{\mathcal{F};\max}(\bar{z}, \overline{xz}) \ge 0 > a^*(\bar{z}, \overline{xz})$
  for all $(\bar{z}, \overline{xz}) \in \mathcal{J}$ with $\bar{z} > 0$.
- **Discrepancy**: Since $a^*(\bar{z}, \overline{xz}) = -\bar{z} \cdot \overline{xz}^2 / (1 - \bar{z}^2)$,
  at the boundary $\overline{xz} = 0$ one has $a^*(\bar{z}, 0) = 0$, so the strict inequalities
  $0 < a^*$ and $a^* < 0$ fail there. Non-strict inequalities $0 \le a^*$ and $a^* \le 0$ hold
  throughout $\mathcal{J}$, with strict inequality whenever $\overline{xz} > 0$.
- **Formalized counterexamples & repairs** (`Papers/arxiv_2202_12511/TradeOffClaimsAndThm3.lean`):
  - Counterexamples: `Papers.arxiv_2202_12511.claim1_zero_counterexample` at $(-1/2, 0)$ and
    `Papers.arxiv_2202_12511.claim2_zero_counterexample` at $(1/2, 0)$ on $\mathcal{N}(0, 1)$.
  - Sharp repairs: `Papers.arxiv_2202_12511.IAllMin_nonpos_of_zBar_neg` and
    `Papers.arxiv_2202_12511.IAllMax_nonneg_of_zBar_pos`.

---

### 8. Minor Typographical Notes (`rev2.tex:1848, 1922, 2101, 2438-2501`)

- **`rev2.tex:1848` (Table 1, $p_{\min;\bar{z},\overline{xz}}^{\dag}$)**: The formula for $u$ prints
  $1 + z$ in the numerator instead of $1 + \bar{z}$, i.e., $(1/2)(1 + \bar{z})^2 / (1 + \bar{z} - \overline{xz})$.
  The corrected expression is verified in `Papers.arxiv_2202_12511.table1_pMinMon` (`Examples.lean`).
- **`rev2.tex:1922` (Section 5.1 text for Table 2)**: The displayed subscript prints
  $p_{\max;-0.7,-0.25}^{\dag}$ with $-0.25$ instead of $0.25$, whereas Table 2 (`rev2.tex:1908`)
  and $\ell = 1/290 \approx 0.0034$, $t = 12/17 \approx 0.7059$ correspond to $\overline{xz} = 0.25$.
  Verified at $(\bar{z}, \overline{xz}) = (-7/10, 1/4)$ in `Papers.arxiv_2202_12511.unif_table2_monotone`.
- **`rev2.tex:2101` (Section 5.3 discrete two-level form)**: Prints
  $p(x) \equiv \ell' \mathbf{1}(x < t') + \epsilon' \mathbf{1}(x = t') + \mathbf{1}(x > t')$,
  omitting the upper level $u'$ before $\mathbf{1}(x > t')$; Theorem 2 (`IsMonotoneTwoLevelAeForm`,
  `MonotoneTwoLevel.lean`) formalizes the general $0 \le \ell' \le u' \le 1$ form.
- **Appendix D proof note (`rev2.tex:2438-2501`, `thm:opt_eff_monotonicity`)**: Appendix D
  analyzes monotonicity of $\det(M(p_{\mathrm{opt};\bar{z},\overline{xz}}))$ with respect to $\overline{xz}$,
  whereas Theorem 3 is stated for $\mathrm{Eff}(p) = \det(M(p)) / M_{11}(p)$ (where $M_{11}$ also varies
  with $\overline{xz}$). `Papers.arxiv_2202_12511.strictAntiOn_optEffAll` differentiates the full
  quotient $\mathrm{Eff} = \det(M) / M_{11}$ directly to prove Theorem 3 as stated.
