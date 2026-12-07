# Ergodicity of a Generalized Probabilistic Cellular Automaton with Parity-Based Neighbourhoods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2212.01753` (`arXiv:2212.01753v2`, submitted 2022-12-04) in
`namespace Papers.arxiv_2212_01753`, verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or unproven hypotheses.

## Formalization Notes

All headline results of `arXiv:2212.01753v2` (`mainTCS.tex`,
submitted 2022-12-04) — Theorem 1.1, Proposition 2.1, Proposition 2.2, Theorem 2.3, Remark 2.4 (`p = 0`), Lemma 3.1, and
Lemma 4.2 — hold without modification. Below we record five local
typographical or intermediate-step discrepancies encountered in Section 4 during formalization,
together with their repaired Lean formulations and compiling counterexamples on concrete
configurations and symmetric distributions in `namespace Papers.arxiv_2212_01753`.

---

### 1. Index Shifts in `f₃` and `f₄` of Lemma 4.1 (, `mainTCS.tex:437–456`)

- **Source statement (`arXiv:2212.01753v2`, `mainTCS.tex:437–456`)**:
  For an even starting site $i \in \mathbb{Z}$, parts (3) and (4) of Lemma 4.1 express
  $\widehat{E}_{p,q}\mu(b_1, \dots, b_{2k})_i$ and $\widehat{E}_{p,q}\mu(b_1, \dots, b_{2k-1})_i$
  using transition weights:
  - Part (3) (`mainTCS.tex:443–445`):
    $$f_3(a_1, \dots, a_{2k+2}, b_1, \dots, b_{2k}) = \widehat{\varphi}_{p,q}(a_1, a_2, b_1)\left(\prod_{t=1}^{k} \widehat{\varphi}_{p,q}(a_{2t-1}, a_{2t}, b_{2t-1})\,\widehat{\varphi}_{p,q}(a_{2t-1}, a_{2t}, b_{2t})\right)\widehat{\varphi}_{p,q}(a_{2k+1}, a_{2k}, b_{2k}).$$
  - Part (4) (`mainTCS.tex:453`):
    $$f_4(a_1, \dots, a_{2k}, b_1, \dots, b_{2k-1}) = \widehat{\varphi}_{p,q}(a_1, a_2, b_1)\left(\prod_{t=1}^{k-1} \widehat{\varphi}_{p,q}(a_{2t-1}, a_{2t}, b_{2t-1})\,\widehat{\varphi}_{p,q}(a_{2t-1}, a_{2t}, b_{2t})\right).$$
- **Note**:
  When $i$ is even, site $i$ depends on $(i, i+1)$ (indexed by $(a_1, a_2)$), while for each
  $t \in \{1, \dots, k-1\}$ both sites $i + 2t - 1$ (odd) and $i + 2t$ (even) share the neighbour
  pair $(i + 2t, i + 2t + 1)$ (indexed by $(a_{2t+1}, a_{2t+2})$ and outputs $(b_{2t}, b_{2t+1})$),
  and in part (3) the final odd site $i + 2k - 1$ depends on $(i + 2k, i + 2k + 1)$ (indexed by
  $(a_{2k+1}, a_{2k+2})$, rather than $(a_{2k+1}, a_{2k})$). In the displayed formulas above, the
  interior product was copied from $f_1$/$f_2$ without shifting the indices by $+2$ on $a$ and $+1$
  on $b$ (and with $a_{2k+2}$ mistyped as $a_{2k}$ in $f_3$).
- **Formalization & counterexamples ([`Cylinders.lean`](Papers/arxiv_2212_01753/Cylinders.lean))**:
  - Repaired transition weights and identities: `lemmaEPQ_f3`, `lemma_e_pq_3`, `lemmaEPQ_f4`, and
    `lemma_e_pq_4` (for $k \ge 1$).
  - Compiling counterexamples:
    - `erratum_lemma_e_pq_3_counterexample`: at $(p, q) = (1/4, 1/4) \in \mathcal{S}$,
      $\mu = \delta_{1^{\mathbb{Z}}}$, $i = 0$, $k = 1$, and $b = (0, 0)$, the true cylinder
      probability is $9/16$, whereas the unshifted $f_3$ expression gives $81/256$.
    - `erratum_lemma_e_pq_4_counterexample`: at $(p, q) = (1/4, 1/4) \in \mathcal{S}$,
      $\mu = \delta_{1^{\mathbb{Z}}}$, $i = 0$, $k = 2$, and $b = (0, 0, 1)$, the true cylinder
      probability is $9/64$, whereas the unshifted $f_4$ expression gives $27/64$.

---

### 2. Marginalization of $\mu(0\text{?})_0$ in Section 4.1 (`mainTCS.tex:912–924`)

- **Source calculation (`arXiv:2212.01753v2`, `mainTCS.tex:912–924`)**:
  Line 912 rewrites $2\mu(0\text{?})_0$ inside $w_0(\widehat{E}_{p,q}\mu) = (1 - (p+q)^2)(2\mu(0\text{?})_0 + \mu(\text{??})_0)$
  as $2(\mu(0\text{?}0)_0 + \mu(1\text{?}0)_0 + \mu(\text{??}0)_0)$ (which is $2\mu(\text{?}0)_1$ by left
  marginalization, rather than $2(\mu(0\text{?}0)_0 + \mu(0\text{?}1)_0 + \mu(0\text{??})_0)$ by right
  marginalization of $\mu(0\text{?})_0$), producing an intermediate line-919 expression with
  $-\mu(0\text{?}0)_0$.
- **Note**:
  For general symmetric distributions satisfying Lemma 4.2(i)–(iv), $\mu(0\text{?})_0$ need not equal
  $\mu(\text{?}0)_1 = \mu(0\text{?})_1$. Expanding $\mu(0\text{?})_0 = \mu(0\text{??})_0 + \mu(0\text{?}1)_0 + \mu(0\text{?}0)_0$
  and $\mu(0\text{??})_0 = \mu(00\text{??})_1 + \mu(10\text{??})_1 + \mu(\text{?}0\text{??})_1$ (together with
  $\mu(10\text{??})_1 = \mu(01\text{??})_1$ from symmetry (iv)) recovers the exact final identity
  displayed on `mainTCS.tex:922–923` without alteration.
- **Formalization & counterexample ([`WeightPositiveQ.lean`](Papers/arxiv_2212_01753/WeightPositiveQ.lean))**:
  - Exact identity (`mainTCS.tex:922–923`): `w0PosQ_diff`.
  - Compiling counterexample to the intermediate line-912/919 step:
    `erratum_w0PosQ_eq_counterexample` (at $(p, q) = (1/4, 1/4) \in \mathcal{S}$ on the symmetric
    two-step measure $\mu = \widehat{E}_{1/4,1/4}^2 \delta_{\text{?}^{\mathbb{Z}}}$, where
    $\mu(0\text{?})_0 = 15/128 \ne 1/16 = \mu(\text{?}0)_1$).

---

### 3. Coefficient of $\mu(00\widehat{**})_0$ in $\widehat{E}_{p,q}\mu(1\text{?}1)_0$ (`mainTCS.tex:948`)

- **Source equation (`arXiv:2212.01753v2`, `mainTCS.tex:948`)**:
  $$\widehat{E}_{p,q}\mu(1\text{?}1)_0 = (1-p)^2 r\,\mu(00\widehat{**})_0 + r q^2 \mu(\widehat{1*}\widehat{**})_0 + r q^2 \mu(\widehat{**}\widehat{**})_0.$$
- **Note**:
  In $(1\text{?}1)_0$, site $0$ (even) reads $(0, 1) \mapsto 00$ and updates to $1$ with probability
  $1 - p$, while sites $1$ (odd) and $2$ (even) both read $(2, 3) \mapsto \widehat{**}$ and update
  independently to $\text{?}$ (probability $r$) and $1$ (probability $q$). Thus the first
  coefficient is $(1 - p) r q$ rather than $(1 - p)^2 r$ (and lines 966 and 969 subsequently use
  $(1 - p) r q$).
- **Formalization & counterexample ([`WeightPositiveQ.lean`](Papers/arxiv_2212_01753/WeightPositiveQ.lean))**:
  - Repaired transition identity: `envPush_1q1_0`.
  - Compiling counterexample: `erratum_envPush_1q1_counterexample` (at $(p, q) = (1/4, 1/4)$ and
    symmetric $\mu = \widehat{E}_{1/4,1/4}\delta_{\text{?}^{\mathbb{Z}}}$, the true probability is
    $9/512$, whereas $(1 - p)^2 r$ yields $3/128$).

---

### 4. Missing Factors of `2` in the $\mu(00\widehat{**})_0$ Coefficient of $w_1(\mu) - w_1(\widehat{E}_{p,q}\mu)$ (`mainTCS.tex:966–969`)

- **Source equation (`arXiv:2212.01753v2`, `mainTCS.tex:966–969`)**:
  Lines 966 and 969 write the $\mu(00\widehat{**})_0$ coefficient in $w_1(\mu) - w_1(\widehat{E}_{p,q}\mu)$
  as $(p+q)^2 + (1-p)^2 r^2 + (1-p)pr + (1-p)rq - p^2 r^2$.
- **Note**:
  In the definition of $w_1(\mu)$ (`mainTCS.tex:929–930`), both $\mu(1\text{?}1)_0$ and
  $\mu(1\text{?}0)_0$ carry weight $-2$, so subtracting $w_1(\widehat{E}_{p,q}\mu)$ contributes
  $+2(1-p)rq + 2(1-p)pr$ to $\mu(00\widehat{**})_0$, simplifying the exact coefficient to
  $2p^2 + 2pq - 2p + 1 = 2p(p - 1) + 2pq + 1 \ge 2p^2 - 2p + 1 > 0$. (Note also that
  $\widehat{E}_{p,q}\mu(\text{?}0\text{??})_1 = p r^3 \mu(\widehat{**}\widehat{**})_0$ is omitted from the list
  on lines 935–961 but already included as $-pr^3$ on lines 968 and 971, giving the exact
  $\mu(\widehat{**}\widehat{**})_0$ coefficient $p^2 - q^2 + 2q$.)
- **Formalization & counterexample ([`WeightPositiveQ.lean`](Papers/arxiv_2212_01753/WeightPositiveQ.lean))**:
  - Exact drift identity: `w1PosQ_diff` (with `envPush_q0qq_1` proved explicitly).
  - Compiling counterexample: `erratum_w1PosQ_diff_00ss_counterexample` (at $(p, q) = (1/4, 1/4)$
    and symmetric $\mu = \widehat{E}_{1/4,1/4}\delta_{\text{?}^{\mathbb{Z}}}$, the true drift
    $w_1(\mu) - w_1(\widehat{E}_{1/4,1/4}\mu)$ equals $13/64$, whereas omitting the factors of $2$
    yields $101/512$).

---

### 5. Boundary Vanishing of the Relaxed Lower Bound in Section 4.1 (`mainTCS.tex:979–993`)

- **Source inequality (`arXiv:2212.01753v2`, `mainTCS.tex:979–993`)**:
  Line 979 lower-bounds $w_1(\mu) - w_1(\widehat{E}_{p,q}\mu)$ by
  $$r p q\,\mu(00\widehat{**})_0 + (-2q^2 + 2q(2-p) + 2p - 1)\,\mu(\widehat{1*}\widehat{**})_0 + r^2 p q\,\mu(\widehat{**}\widehat{**})_0$$
  and concludes on lines 988–993 that stationarity forces $\mu(00\widehat{**})_0 = \mu(\widehat{1*}\widehat{**})_0 = \mu(\widehat{**}\widehat{**})_0 = 0$
  across the entire Theorem 2.3(2) region (including $p = 0$ highlighted in Remark 2.4,
  `mainTCS.tex:311–321`, and $p + q = 1$ where $r = 0$).
- **Note**:
  On the boundary slices $p = 0$ and $r = 1 - p - q = 0$, the relaxed factors $rpq$ and $r^2pq$
  equal $0$, so the relaxed lower bound alone does not force $\mu(00\widehat{**})_0 = 0$ or
  $\mu(\widehat{**}\widehat{**})_0 = 0$. Retaining the exact unrelaxed coefficients from
  `w1PosQ_diff` — namely $2p^2 + 2pq - 2p + 1 \ge 1/2 > 0$ (`part2_coeff00_pos`) and
  $p^2 - q^2 + 2q \ge q(2 - q) > 0$ (`part2_coeffSS_pos` for $0 < q \le 1$) — establishes strict
  positivity across the entire region $p \ge 0$, $q > \max\{(-\sqrt{p^2+2}-p+2)/2, 0\}$,
  $p + q \le 1$ (including $p = 0$ and $p + q = 1$) without altering Theorem 1.1 or Theorem 2.3.
- **Formalization & counterexample ([`WeightPositiveQ.lean`](Papers/arxiv_2212_01753/WeightPositiveQ.lean))**:
  - Full proof including boundary slices: `no_stationary_qmark_of_part2`.
  - Compiling counterexample to strict positivity of the relaxed bound on the boundary:
    `erratum_part2_lower_bound_vanishes_at_boundary` (at $(p, q) = (0, 1/2) \in \mathcal{S}$ with
    $1/2 > (2 - \sqrt{2})/2$ and $\mu = \delta_{\text{?}^{\mathbb{Z}}}$, the exact drift is
    $3/4 > 0$ while the relaxed lower bound evaluates to $0$).

## Source & Attribution

- **Title**: *Ergodicity of a generalized probabilistic cellular automaton with parity-based neighbourhoods*
- **Author(s)**: Dhruv Bhasin, Sayar Karmakar, Moumanti Podder, Souvik Roy
- **Copyright**: Copyright © 2022 Dhruv Bhasin, Sayar Karmakar, Moumanti Podder, Souvik Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01753 (`arXiv:2212.01753` / `arXiv:2212.01753v2`, submitted 2022-12-04); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `mainTCS.tex` (`arXiv:2212.01753v2`,
  compiled body up to `\end{document}` at line 1006).
- **Canonical carriers reused**:
  - `ProbabilityTheory.Kernel` and `ProbabilityTheory.IsMarkovKernel` (`Mathlib`) for the general
    `d`-dimensional GPCA kernel `genGpcaKernel`, the binary parity-based GPCA `gpcaKernel`
    ($E_{p,q}$), and the three-symbol envelope GPCA `envKernel` ($\widehat{E}_{p,q}$).
  - `ProbabilityTheory.ProbabilityMeasure` (`Mathlib`) equipped with the weak-convergence topology
    on product spaces `(Fin d → ℤ) → A`, `ℤ → Fin 2`, and `ℤ → EnvSymbol`, and infinite product
    measures `MeasureTheory.Measure.infinitePi` for both one-step cellular updates and the random
    i.i.d. game board `boardMeasure` on `ℤ × ℤ`.
  - `ProbabilityTheory.IsStochasticallyDominated` and `ProbabilityTheory.IsMonotoneCoupling`
    (`PaperLib.Probability.Coupling.MonotoneCoupling`) for stochastic domination with respect to
    the linear order $0 < \text{?} < 1$ and the diamond partial order $0 \triangleleft \text{?} \triangleright 1$.
  - `TauCeti.Probability.blockSigma` and `TauCeti.Probability.indep_blockSigma_of_disjoint`
    (`TauCeti.Probability.Independence.DisjointBlocks`) for disjoint cone independence in the
    percolation game.
  - `Polynomial` (`Mathlib`) for the algebraic threshold roots $p_0 \approx 0.215$ of
    $p^5 - 5p^4 + 9p^3 - 8p^2 + 6p - 1$ and $p_1 \approx 0.555$ of $p^3 - 2p^2 - p + 1$.

## Mathematical Summary

For parameters $(p, q) \in \mathcal{S} = \{(p', q') \in [0, 1]^2 : 0 < p' + q' \le 1\}$, the
one-dimensional parity-based GPCA $E_{p,q}$ on $\{0, 1\}^{\mathbb{Z}}$ updates site $x \in \mathbb{Z}$
independently from its parity-dependent neighbour pair $(x, x+1)$ (when $x$ is even) or
$(x+1, x+2)$ (when $x$ is odd): $(0, 0)$ transitions to $0$ with probability $p$ and $1$ with
probability $1 - p$, while every pair in $\{0, 1\}^2 \setminus \{(0, 0)\}$ transitions to $0$ with
probability $1 - q$ and $1$ with probability $q$.

The paper connects $E_{p,q}$ to:
1. An **envelope GPCA** $\widehat{E}_{p,q}$ on $\{0, \text{?}, 1\}^{\mathbb{Z}}$ that extends
   $E_{p,q}$ by mapping pairs in $\{0, \text{?}\}^2 \setminus \{(0, 0)\}$ to $(0, \text{?}, 1)$
   with probabilities $(p, 1 - p - q, q)$.
2. A **two-player percolation game** on $\mathbb{Z}^2$ where each site is i.i.d. trap ($p$),
   target ($q$), or open ($r = 1 - p - q$), and moves from $(x, y)$ go to $(x, y+1)$ or
   $(x+1, y+1)$ for $x$ even and $(x+1, y+1)$ or $(x+2, y+1)$ for $x$ odd.

Using Strassen monotone couplings for $0 < \text{?} < 1$ and $0 \triangleleft \text{?} \triangleright 1$,
symmetry invariance of $\widehat{E}_{p,q}$, and potential/weight functions ($w_0, \dots, w_5$ for
$q = 0$ and $w_0, w_1$ for $q > 0$), the formalization establishes ergodicity of $E_{p,q}$,
absence of $\text{?}$-charging stationary distributions of $\widehat{E}_{p,q}$, and zero draw
probability for the percolation game when:
1. $q = 0$ and $p > p_0$ (unique real root of $p^5 - 5p^4 + 9p^3 - 8p^2 + 6p - 1$, $p_0 \in (0.215, 0.216)$), or
2. $p \ge 0$ and $q > \max\!\left\{\frac{-\sqrt{p^2 + 2} - p + 2}{2}, 0\right\}$.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2212_01753` and are re-exported by
[`Papers/arxiv_2212_01753.lean`](Papers/arxiv_2212_01753/).

| Module | Source section / label | Key Lean declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2212_01753/Basic.lean) | §1.1, §2.2–2.3 (`\ref{PCA_rule_1}`, `\ref{PCA_rule_2}`, `\ref{envelope_PCA_rule_1}`–`3`) | `InParamSpace`, `EnvSymbol`, `DiamondEnv`, `nbrPair`, `gpcaRule`, `envRule`, `gpcaKernel`, `envKernel`, `IsStationary`, `IsErgodic`, `cyl`, `gpcaCyl` |
| [`GeneralGPCA.lean`](Papers/arxiv_2212_01753/GeneralGPCA.lean) | §2.2 (`\ref{general_update_rule_eq}`), §2.4 ($W/L/D$ recursion on $H_k$) | `IsStochasticRule`, `genGpcaKernel`, `genGpcaKernel_singleton`, `map_genGpcaKernel_gpcaRule`, `map_genGpcaKernel_envRule`, `gameOutcome`, `gameOutcome_eq_localUpdate`, `map_gameOutcome_boardMeasure`, `map_gameOutcome_row_step` |
| [`OrderCoupling.lean`](Papers/arxiv_2212_01753/OrderCoupling.lean) | §3 Lemma 3.1 | `SiteLabel`, `rowLaw`, `localUpdate`, `rowStep`, `DomLe`, `DiamondDomLe`, `lemma_basic_1`, `lemma_basic_2`, `domLe_kernelIter_even_envKernel`, `domLe_kernelIter_odd_envKernel`, `diamondDomLe_kernelIter_envKernel` |
| [`EnvelopeReduction.lean`](Papers/arxiv_2212_01753/EnvelopeReduction.lean) | §2.4 Proposition 2.1, §3 proof | `embedPM`, `isStationary_embedPM_iff`, `prop_ergodic_env` |
| [`PercolationGame.lean`](Papers/arxiv_2212_01753/PercolationGame.lean) | §1.1, §2.1, §2.4 | `Board`, `boardMeasure`, `Strategy`, `HasWinningStrategyP1`, `HasWinningStrategyP2`, `GameIsDraw`, `gameState`, `gameIsDraw_iff_forall_gameState_qmark`, `map_gameState_boardMeasure` |
| [`Cylinders.lean`](Papers/arxiv_2212_01753/Cylinders.lean) | §4 Lemma 4.1 & Lemma 4.2 | `lemma_e_pq_1`–`lemma_e_pq_4`, `IsSymmetricEnvMeasure`, `lemma_suffice`, `isSymmetricEnvMeasure_dirac_qmark`, `isSymmetricEnvMeasure_of_tendsto` |
| [`GameErgodicity.lean`](Papers/arxiv_2212_01753/GameErgodicity.lean) | §2.4 Proposition 2.2, §4 Remark 4.3 | `envTopLimit`, `isStationary_envTopLimit`, `isSymmetricEnvMeasure_envTopLimit`, `no_stationary_qmark_of_forall_symmetric_stationary_qmark_zero`, `isErgodic_of_forall_symmetric_stationary_qmark_zero`, `boardMeasure_gameIsDraw_eq`, `prop_game_ergodic` |
| [`PolynomialRegions.lean`](Papers/arxiv_2212_01753/PolynomialRegions.lean) | §1.1, §2.4 Remark 2.5, §4 (`\ref{coeff_poly}`) | `p0Poly`, `p0`, `p0_approx`, `p1Poly`, `p1`, `p1_approx`, `part1_coeff1_pos`–`part1_coeff5_pos`, `part2Bound`, `part2Bound_zero_approx_four`, `part2_coeff00_pos`, `part2_coeffSS_pos`, `part2_coeff1S_pos` |
| [`CylinderCalculus.lean`](Papers/arxiv_2212_01753/CylinderCalculus.lean) | §4 ($\widehat{**}$, $\widehat{1*}$ cylinder notation & table) | `cylProb`, `PairClass`, `pairCyl`, `pairCylProb`, `IsSymmetricEnvMeasure.pairCylProb_starStar_ge`, `envPush_cylProb_eq_sum_pairClass` |
| [`WeightZeroQ.lean`](Papers/arxiv_2212_01753/WeightZeroQ.lean) | §4.1 ($q = 0$: $w_0, \dots, w_5$, , ) | `w0ZeroQ`–`w5ZeroQ`, `w2ZeroQ_diff_part_half`, `qmark_zero_of_q_eq_zero_half_lt`, `w5ZeroQ_diff_ge`, `qmark_zero_of_q_eq_zero_Ioo`, `no_stationary_qmark_of_q_eq_zero` |
| [`WeightPositiveQ.lean`](Papers/arxiv_2212_01753/WeightPositiveQ.lean) | §4.1 ($q > 0$: $w_0, w_1$, , ) | `w0PosQ`, `w1PosQ`, `w0PosQ_diff`, `w1PosQ_diff`, `no_stationary_qmark_of_part2` |
| [`MainTheorem.lean`](Papers/arxiv_2212_01753/MainTheorem.lean) | Theorem 1.1, Theorem 2.3, Remark 2.4 | `InMainRegion`, `qmarkOccurrenceSet`, `isErgodic_gpcaKernel_iff_no_stationary_qmark`, `thm_main_theorem`, `thm_main_theorem_ergodic_gpca`, `thm_main_theorem_game_draw_zero`, `remark_zero_p_no_stationary_qmark`, `remark_zero_p_ergodic_gpca` |
