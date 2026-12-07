# Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic Constructions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2205.05556v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), isolated inside `namespace Papers.arxiv_2205_05556` and
stated on canonical `Mathlib` and `PaperLib` carriers.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`ForwardPullbackDynamics.tex` of `arXiv:2205.05556v1` (Huy Huynh [listed as Huy Huy in the arXiv
metadata], Peter E. Kloeden, and Christian Pötzsche, *Forward and Pullback Dynamics of
Nonautonomous Integrodifference Equations: Basic Constructions*, Journal of Dynamics and
Differential Equations 34, 671–699, 2022). Each item below is accompanied in
`namespace Papers.arxiv_2205_05556` by both a compiling counterexample on genuine mathematical
carriers satisfying all standing assumptions of the paper and a amended theorem proved under
standard Lean axioms.

---

### 1. Proposition 3.2 (, `ForwardPullbackDynamics.tex` lines 423–430)

- **Compiled statement**: Assumes pointwise convergence
  $R_\tau := K \sum_{s=-\infty}^{\tau-1} b_s \prod_{r=s+1}^{\tau-1} (\alpha_r + K a_r) < \infty$
  for all $\tau \in \mathbb{I}$ and concludes that
  $\mathcal{A} = \{(t, u) \in \mathcal{U} : \|u\| \le \rho + R_t\}$ is a pullback absorbing set
  (and hence `(D)` is pullback dissipative).
- **Note**: By the standing definitions in Section 2 (`ForwardPullbackDynamics.tex` lines
  170 and 387–391), every pullback absorbing set must be a bounded nonautonomous set, meaning all
  fibres $\mathcal{A}(t)$ lie in a single ball $B_R(x_0)$ of radius $R$ independent of
  $t \in \mathbb{I}$. Finite pointwise values $R_\tau < \infty$ allow $\sup_{\tau \in \mathbb{I}} R_\tau = \infty$,
  in which case $\mathcal{A}$ is not bounded.
- **Lean counterexample & amended statements**:
  - Counterexample: `prop32_unbounded_counterexample` (`PullbackConvergence.lean`) on
    $X = \mathbb{R}$, $\mathbb{I} = \mathbb{Z}$, $U_t = \mathbb{R}$, $L_t = 0$,
    $N_t(u) = \max(0, t + 1)$, verifying $R_\tau = \max(0, \tau) < \infty$ for all
    $\tau \in \mathbb{Z}$ while giving a counterexample to both `IsBoundedNonaut` for $\mathcal{A}$ and
    `IsPullbackDissipative`.
  - Amended theorems: `semilinear_pullback_absorbing_pointwise` (`PullbackLimitSets.lean`,
    unconditional fibrewise pullback absorption into $\bar B_{\rho + R_\tau}(0)$),
    `semilinear_pullbackDissipative`, and `semilinear_uniformlyPullbackDissipative`
    (`PullbackConvergence.lean`) under `BddAbove (semilinearPullbackRadius α a b K '' I)`.

---

### 2. Theorem 3.3 (, lines 437–443) and Theorem 5.2 (, lines 1281–1283)

- **Compiled statements**:
  1. Assume there exists *a* $T \in \mathbb{I}$ such that
     $\prod_{s=-\infty}^{T-1} \mathrm{dar}(\mathscr{G}_s) = 0$ (respectively
     $\prod_{s=-\infty}^{T-1} \ell_s = 0$ in Theorem 5.2) and conclude the existence of a unique
     bounded pullback attractor $\mathcal{A}^\star$.
  2. State Theorem 3.3 over general time-varying closed subsets $U_t \subseteq X$ (lines 178 and
     437–443) without assuming that $\mathcal{U} = \{(t, u) : t \in \mathbb{I}, u \in U_t\}$ admits
     at least one bounded fibrewise-nonempty subset.
- **Discrepancies**:
  1. If $\mathrm{dar}(\mathscr{G}_{T-1}) = 0$ (for example $\mathscr{G}_{T-1} = 0$) while
     $\mathrm{dar}(\mathscr{G}_s) = 1$ for all $s < T - 1$, then the infinite product at $T$
     vanishes due to the single factor $s = T - 1$, whereas for $\tau < T$ the product over
     $s \le \tau - 1$ equals $1$ and fails to contract noncompactness on infinite-dimensional
     spaces.
  2. When the closed state sets $U_t$ drift to infinity as $t \to -\infty$ (e.g.
     $U_t = \{\max(0, -t)\} \subseteq \mathbb{R}$), every bounded nonautonomous subset of
     $\mathcal{U}$ has empty fibres for sufficiently negative times, so uniform pullback
     dissipativity holds vacuously while every entire solution is unbounded and no bounded pullback
     attractor exists. (For time-independent nonempty domains $U_t \equiv U_0$, constant fibres
     satisfy bounded nonemptiness automatically.)
- **Lean counterexamples & amended statements**:
  - Counterexamples: `thm33_exists_T_counterexample` (`PullbackConvergence.lean`) on
    $\ell^\infty(\mathbb{N}, \mathbb{R})$ with $U_t = \bar B_1(0)$,
    `thm52_exists_T_ide_counterexample` (`IntegrodifferencePullback.lean`) on
    $C([0, 1], \mathbb{R}^1)$ with Lebesgue measure on $[0, 1]$ and $Z = [-1, 1]$ at $T = 1$, and
    `thm33_timeVarying_emptyEntire_counterexample` (`PullbackConvergence.lean`) on $X = \mathbb{R}$,
    $\mathbb{I} = \mathbb{Z}$, $U_t = \{\max(0, -t)\}$, $\mathscr{G}_t = 0$,
    $\mathscr{K}_t(x) = \max(0, -(t + 1))$.
  - Amended theorems: `existsUnique_isPullbackAttractor_of_additive` (with bounded nonempty
    selection `hNe` and all-$T$ Darbo product decay), `existsUnique_isPullbackAttractor_of_additive_const`
    (for constant nonempty $U_0$, without `hNe`), `thm52_ide_pullbackAttractor`, and single-$T$
    corollaries `existsUnique_isPullbackAttractor_of_additive_pos`,
    `existsUnique_isPullbackAttractor_of_additive_pos_const`, and
    `thm52_ide_pullbackAttractor_of_pos` when all factors on $\mathbb{I}'$ are strictly positive.

---

### 3. Corollary 4.4, Display `(lem42c)` (, lines 586–588)

- **Compiled statement**: Asserts that positive invariance of $\mathcal{A}$ yields the simplified
  representation $\Omega_{\mathcal{A}}(\tau) = \bigcap_{s \ge 0} \overline{\varphi(\tau + s; \tau, \mathcal{A}(\tau))}$.
- **Note**: Positive invariance $\varphi(t + 1; t, \mathcal{A}(t)) \subseteq \mathcal{A}(t + 1)$
  does not imply nestedness $\varphi(\tau + s + 1; \tau, \mathcal{A}(\tau)) \subseteq \varphi(\tau + s; \tau, \mathcal{A}(\tau))$
  for nonautonomous dynamics (only for autonomous fibres $\mathcal{A}(t) \equiv A$). Without
  nestedness, the intersection over individual times $s \ge 0$ can be strictly smaller than the
  tail-union limit set $\Omega_{\mathcal{A}}(\tau)$.
- **Lean counterexample & amended statements**:
  - Counterexample: `exLem42c_counterexample` (`ForwardFibreLimitSets.lean`) on $X = \mathbb{R}$,
    $\mathbb{I} = \mathbb{N}_0$, $U = [0, 1]$, $\mathcal{A} = \mathbb{N}_0 \times [0, 1]$ with
    $F_0(x) = 0$ and $F_t(x) = 1 - x$ ($t \ge 1$), where $\varphi(s; 0, [0, 1])$ equals $[0, 1]$ at
    $s = 0$ and alternates between $\{0\}$ and $\{1\}$ for $s \ge 1$, giving
    $\bigcap_{s \ge 0} \overline{\varphi(s; 0, \mathcal{A}(0))} = \emptyset$ whereas
    $\Omega_{\mathcal{A}}(0) = \{0, 1\}$.
  - Amended theorems: `IsPosInvariant.forwardFibreLimitSet_subset_succ`
    ($\Omega_{\mathcal{A}}(\tau) \subseteq \Omega_{\mathcal{A}}(\tau + 1)$, the first claim of
    Corollary 4.4, which holds unconditionally) and
    `forwardFibreLimitSet_eq_iInter_closure_of_nested` (`ForwardFibreLimitSets.lean`) proving
    `(lem42c)` when the forward images from $\tau$ are nested.

---

### 4. Remark 4.7 (, lines 619–624)

- **Compiled statement**: Characterizes $u \in \omega_{\mathcal{A}}^+$ via sequences
  $\tau_n \in \mathbb{I}$ with $\lim_{n \to \infty} \tau_n = \infty$, $s_n \ge 0$, and
  $a_n \in \mathcal{A}(\tau_n)$ satisfying $\lim_{n \to \infty} \varphi(\tau_n + s_n; \tau_n, a_n) = u$,
  omitting $s_n \to \infty$ in the forward claim and asserting a converse with $\tau_n \to \infty$.
- **Note**: Without $s_n \to \infty$, taking $s_n = 0$ would place arbitrary limit points of
  $\mathcal{A}(\tau_n)$ in $\omega_{\mathcal{A}}^+$. Conversely, even with both $\tau_n \to \infty$
  and $s_n \to \infty$, slowly decaying dynamics at late initial times can converge to points
  outside $\omega_{\mathcal{A}}^+ = \overline{\bigcup_{\tau \in \mathbb{I}} \Omega_{\mathcal{A}}(\tau)}$
  (note that Theorem 4.10 itself holds without amendment because its proof fixes a single initial
  fibre $\tau_1$).
- **Lean counterexamples & amended statements**:
  - Counterexamples: `exRem47NoGrowth_counterexample` (at $s_n = 0$, $\tau_n = n$) and
    `exRem47Converse_counterexample` (`ForwardLimitSets.lean`) on $X = \mathbb{R}$, $U = [0, 1]$,
    $F_t(x) = \max(0, x - \frac{1}{3(t + 1)})$, where $\omega_{\mathcal{A}}^+ = \{0\}$ while
    $\tau_n = s_n = n \to \infty$, $a_n = 1$ yields a convergent subsequence with limit $\ge 2/3$.
  - Amended theorems: `mem_forwardOmegaPlus_imp_seq` (`ForwardLimitSets.lean`, producing both
    $\tau_n \to \infty$ and $s_n \to \infty$) and `mem_forwardFibreLimitSet_iff_seq`
    (`ForwardFibreLimitSets.lean`, exact equivalence for fixed $\tau$).

---

### 5. Theorem 4.9 (, lines 637–647) and Theorem 5.5(a) (lines 1377–1381)

- **Compiled statement**: Under forward asymptotic compactness of $\mathcal{A}$ into a compact set
  $K \subseteq U$, assumes $\lim_{n \to \infty} \mathrm{dist}(\varphi(\tau_n + s_n; \tau_n, K), K) = 0$
  whenever $\tau_n + s_n \to \infty$ and concludes that $\omega_{\mathcal{A}}^+$ is asymptotically
  positively invariant (and unconditionally so for Urysohn IDEs in Theorem 5.5(a)).
- **Note**: Line 649 of the proof invokes $\lim_{n \to \infty} \mathrm{dist}(\varphi(\tau_n + s_n; \tau_n, K), \omega_{\mathcal{A}}^+) = 0$,
  which holds for fixed-$\tau$ fibres $\mathcal{A}(\tau)$ (by Theorem 4.6(b)), but need not hold
  for $K$ or across growing initial times $\tau_n \to \infty$ with bounded steps $s_n = 1$: when
  $\omega_{\mathcal{A}}^+ \subsetneq K$, the evolution at sparse times can map points of
  $\omega_{\mathcal{A}}^+$ elsewhere inside $K \setminus \omega_{\mathcal{A}}^+$.
- **Lean counterexamples & amended statements**:
  - Counterexamples: `exThm49_counterexample` (`ForwardLimitSets.lean`) on $U = K = [0, 1]$,
    $\mathbb{I} = \mathbb{N}_0$, $F_t(x) = \max(1 - 2^t x, 2^{-(t+1)})$,
    $\mathcal{A}(t) = \{2^{-t}\}$ ($\omega_{\mathcal{A}}^+ = \{0\}$ while $\varphi(\tau + 1; \tau, 0) = 1$),
    and the genuine $1$-Lipschitz Urysohn IDE counterexample `thm55a_ide_counterexample`
    (`UrysohnCounterexamples.lean`) on $C([0, 1], \mathbb{R}^1)$ with Lebesgue measure,
    $Z = [0, 1]$, and $k_t(x, y, z) = \min(1, z + 1/2)$ at $t = 4^m - 1$ ($m \ge 2$) and $0$
    otherwise, where $\omega_{\mathcal{A}}^+ = \{0, 1/2\}$ while $F_{4^m - 1}(1/2) \equiv 1 \notin \omega_{\mathcal{A}}^+$.
  - Amended theorems: `isAsymptoticallyPosInvariant_target_of_tendsto` (`ForwardLimitSets.lean`)
    and `thm55a_urysohn_target_posInvariant` (`UrysohnForwardDynamics.lean`) proving asymptotic
    positive invariance of $K$, together with `isAsymptoticallyPosInvariant_forwardOmegaPlus` and
    `thm55a_urysohn_forwardOmegaPlus_posInvariant` proving asymptotic positive invariance of
    $\omega_{\mathcal{A}}^+$ when $\mathrm{dist}(\varphi(\tau_n + s_n; \tau_n, K), \omega_{\mathcal{A}}^+) \to 0$
    (in particular when $K = \omega_{\mathcal{A}}^+$).

---

### 6. Properties of $\omega_{\mathcal{A}}^\star$ (lines 1002–1008), Theorem 4.18 (, lines 1012–1023), and Corollary 4.19 (, lines 1083–1085)

- **Compiled statements**:
  1. Line 1003 writes $a_n \in \mathcal{A}(\tau + s_n)$ in the sequential characterization
     $\omega_{\mathcal{A}}^\star = \{u \in U : \exists s_n \to \infty, \exists a_n \in \mathcal{A}(\tau + s_n) : u = \lim_{n \to \infty} \varphi(\tau + s_n; \tau, a_n)\}$
     (and line 1008 remarks that $\omega_{\mathcal{A}}^\star \subseteq \omega_{\mathcal{A}}^-$ does
     not hold in general).
  2. Theorem 4.18 asserts that $\mathcal{A}^\star$ forward attracts $\mathcal{A}$ if and only if
     $\omega_{\mathcal{A}}^+ = \omega_{\mathcal{A}}^\star$ (and Corollary 4.19 deduces that
     $\mathcal{A}^\star$ is the forward attractor whenever $\omega_{\mathcal{A}}^+ = \omega_{\mathcal{A}}^\star$).
- **Discrepancies**:
  1. Because $\omega_{\mathcal{A}}^\star = \bigcap_{s \ge 0} \overline{\bigcup_{t \ge s} \varphi(\tau + t; \tau, \mathcal{A}^\star(\tau))}$
     is the forward fibre limit set of the invariant pullback core $\mathcal{A}^\star$, the initial
     points $a_n$ in $\varphi(\tau + s_n; \tau, a_n)$ must belong to $\mathcal{A}^\star(\tau)$
     rather than $\mathcal{A}(\tau + s_n)$ (and since $\mathcal{A}^\star(\tau) \subseteq \mathcal{A}(\tau)$,
     $\omega_{\mathcal{A}}^\star \subseteq \Omega_{\mathcal{A}}(\tau)$ holds for every
     $\tau \in \mathbb{Z}$, so $\omega_{\mathcal{A}}^\star \subseteq \omega_{\mathcal{A}}^-$ in fact
     always holds).
  2. In Theorem 4.18, $(\Rightarrow)$ holds unconditionally, whereas $(\Leftarrow)$ uses the
     asymmetric Hausdorff semidistance on lines 1076–1079 with
     $\mathrm{dist}(\mathcal{A}^\star(t), \omega_{\mathcal{A}}^\star) \to 0$ in place of
     $\mathrm{dist}(\omega_{\mathcal{A}}^\star, \mathcal{A}^\star(t)) \to 0$; $\mathcal{A}^\star(t)$
     can oscillate periodically between proper subsets of $\omega_{\mathcal{A}}^\star = \omega_{\mathcal{A}}^+$
     without forward attracting $\mathcal{A}$.
- **Lean counterexamples & amended statements**:
  - Counterexamples: `forwardStarOmega_L1003_seq_counterexample` (`ForwardAttractors.lean`,
    refuting $a_n \in \mathcal{A}(\tau + s_n)$ on $U = [0, 1]$ with $\omega_{\mathcal{A}}^\star = \{0\}$
    and $\varphi(s_n; 0, 1) = 1$), `forwardStarOmega_subset_forwardOmegaMinus` (proving
    $\omega_{\mathcal{A}}^\star \subseteq \omega_{\mathcal{A}}^-$ unconditionally), and
    `thm418_cor419_oscillatory_counterexample` (`ForwardAttractors.lean`) on $X = \mathbb{R}$,
    $\mathbb{I} = \mathbb{Z}$, $U = K = \{-1, 1\}$, $\mathcal{A} = \mathbb{Z} \times U$,
    $F_t(x) = 1$ ($t < 0$) and $-x$ ($t \ge 0$), where $\mathcal{A}^\star(t) = \{(-1)^t\}$ ($t \ge 0$)
    and $\omega_{\mathcal{A}}^+ = \{-1, 1\} = \omega_{\mathcal{A}}^\star$.
  - Amended theorems: `mem_forwardStarOmega_iff_seq` (with $a_n \in \mathcal{A}^\star(\tau)$),
    `forwardOmegaPlus_eq_forwardStarOmega_of_forwardAttractsNonaut` (unconditional $(\Rightarrow)$),
    `forwardAttractsNonaut_pullbackCore_iff`, and `isForwardAttractor_pullbackCore` under
    $\lim_{t \to \infty} \mathrm{dist}(\omega_{\mathcal{A}}^\star, \mathcal{A}^\star(t)) = 0$.

---

### 7. Example 4.20 (, lines 1126, 1128, 1138, and 1143)

- **Compiled statement**: For the piecewise-autonomous Beverton–Holt equation $v_{t+1} = \tilde a_t v_t / (1 + v_t)$
  with $\tilde a_t = \alpha_-$ ($t < 0$) and $\tilde a_t = \alpha_+$ ($t \ge 0$) on
  $\mathcal{A} = \mathbb{Z} \times [0, \max\{\alpha_-, \alpha_+\} + 1]$, states in the regime table
  and bullet list that $\omega_{\mathcal{A}}^- = \{0\}$ when $\alpha_- \le 1 < \alpha_+$ (line
  1126), $\omega_{\mathcal{A}}^- = [0, \alpha_- - 1]$ when $1 < \alpha_- < \alpha_+$ (line 1128),
  $\Omega_{\mathcal{A}}(\tau) = [0, \varphi(0; \tau, \alpha_+ + 1)]$ for $\tau < 0$ when
  $1 \le \alpha_- < \alpha_+$ (line 1138), and $\Omega_{\mathcal{A}}(\tau) \equiv [0, \alpha_+ + 1]$
  when $1 \le \alpha_+ \le \alpha_-$ (line 1143).
- **Note**: For every initial time $\tau < 0$, $\varphi(0; \tau, \mathcal{A}(\tau))$ is a
  nondegenerate interval $[0, c_\tau]$ with $c_\tau > 0$; for $t \ge 0$ the dynamics is autonomous
  with growth rate $\alpha_+$, which maps $[0, c_\tau]$ onto $[0, \varphi(t; 0, c_\tau)] \to [0, \max\{0, \alpha_+ - 1\}]$
  as $t \to \infty$. Consequently $\Omega_{\mathcal{A}}(\tau) = [0, \max\{0, \alpha_+ - 1\}]$ for
  every $\tau \in \mathbb{Z}$ and $\omega_{\mathcal{A}}^- = [0, \max\{0, \alpha_+ - 1\}] = \omega_{\mathcal{A}}^+$
  across all parameter regimes (and line 1143 additionally contains a sign typo $\alpha_+ + 1$ for
  $\alpha_+ - 1$).
- **Lean refutations & exact evaluations**:
  - Exact evaluations: `forwardFibreLimitSet_stepBevertonHolt`, `forwardOmegaMinus_stepBevertonHolt`,
    `forwardOmegaPlus_stepBevertonHolt` (`BevertonHoltStep.lean`), and the five regime theorems in
    `BevertonHoltRegimes.lean`.
  - Discrepancy refutations: `stepBevertonHolt_omegaMinus_ne_zero_of_le_one_lt`,
    `stepBevertonHolt_omegaMinus_ne_Icc_alphaMinus_of_lt`,
    `stepBevertonHolt_fibreLimitSet_ne_at_zero_image`, and
    `stepBevertonHolt_fibreLimitSet_ne_Icc_alphaPlus_add_one` (`BevertonHoltRegimes.lean`).

---

### 8. Proposition 5.4 (, line 1349) and Theorem 5.5(b) (, lines 1384–1386)

- **Compiled statements**:
  1. Proposition 5.4 defines the forward absorbing fibres via the open ball
     $\overline{\mathscr{K}_{t^\ast}(U \cap B_R(0))}$ where $R := \sup_{t \in \mathbb{I}} \rho_t$.
  2. Theorem 5.5(b) states the Lipschitz product bound `(thm55a)` on lines 1384–1386 as
     $\sup_{\tau \le t < \tau + T} \prod_{s=\tau}^{t-1} \int_\Omega \lambda_s(x, y)\,d\mu(y) < \infty$
     for all $\tau \in \mathbb{I}$ and $T \in \mathbb{N}$ (with $x$ unbound in the display, read on
     line 1405 via $\sup_{x \in \Omega}$ on each factor, and with $\forall \tau \in \mathbb{I}$
     quantified outside the supremum).
- **Discrepancies**:
  1. The majorant bound $\|\mathscr{K}_t(u)\|_0 \le \rho_t \le R$ places images in the closed ball
     $U \cap \bar B_R(0)$ rather than the open ball $U \cap B_R(0)$; at positive radius $R = 1 > 0$,
     solutions attaining norm $R = 1$ need never enter $\overline{\mathscr{K}_{t^\ast}(U \cap B_R(0))}$.
  2. Applying Theorem 4.10 requires a $T$-step Lipschitz constant $L_T$ on $K$ uniform across all
     initial times $\tau \in \mathbb{I}$ (up to $t = \tau + T$); when $\forall \tau \in \mathbb{I}$
     is placed outside the supremum and the product grows unboundedly with $\tau$, asymptotic
     negative invariance of $\omega_{\mathcal{A}}^+$ can fail.
- **Lean counterexamples & amended statements**:
  - Counterexamples: `prop54_openBall_counterexample` (`UrysohnCounterexamples.lean`) on
    $\Omega = [0, 1]$ with Lebesgue measure, $Z = \{0\} \cup [1, 2]$, $k_t(x, y, z) = \min(z_0, 1) e_0$,
    and $\kappa_t \equiv 1$ ($R = 1 > 0$, where $\overline{\mathscr{K}_{t^\ast}(U \cap B_1(0))} = \{0\}$
    fails to absorb $u \equiv 1$), and `thm55b_ide_counterexample` (`UrysohnCounterexamples.lean`)
    on $C([0, 1], \mathbb{R}^1)$ with Lebesgue measure, $Z = [0, 1]$, and
    $k_t(x, y, z) = \max(1 - 2^{t+1} z, 2^{-(t+1)})$, where each fixed-$\tau$ supremum is finite
    while $\omega_{\mathcal{A}}^+ = \{0\}$ fails asymptotic negative invariance at
    $0 \in \omega_{\mathcal{A}}^+$.
  - Amended theorems: `prop_urysohn_ide_dissipativity` (`IntegrodifferenceOperators.lean`) using
    `Metric.closedBall 0 R`, and `thm55b_urysohn_forwardOmegaPlus_negInvariant`
    (`UrysohnForwardDynamics.lean`) requiring uniformity over $\tau \in \mathbb{I}$,
    $t \le \tau + T$, and $x \in \Omega$.

## Source & Attribution

- **Title**: *Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic Constructions*
- **Author(s)**: Huy Huy (published as Huy Huynh), Peter E. Kloeden, Christian Pötzsche
- **Copyright**: Copyright © 2022 Huy Huy, Peter E. Kloeden, Christian Pötzsche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05556 (`arXiv:2205.05556v1`); DOI: https://doi.org/10.1007/s10884-020-09887-8; Journal of Dynamics and Differential Equations 34, 671--699, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled sections, definitions, lemmas, propositions, theorems, corollaries, remarks,
analytical examples, and mathematical regime diagrams of `arXiv:2205.05556v1` are formalized and
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry` declarations and zero external `megatheorem` axioms. Where compiled source statements
require routine mathematical hypotheses or sharper quantifiers (documented with compiling
counterexamples on genuine mathematical carriers in `## Formalization Notes`), both the counterexample
to the literal source statement and the amended theorem are proved.

### Canonical Shared Carriers

- **Metric geometry & Hausdorff semidistance**: `Metric.infDist`, `Metric.infEDist`,
  `Metric.thickening` (`Mathlib`), and `Metric.hausdorffESemidist` / `Metric.hausdorffSemidist`
  (`PaperLib.Dynamics.Semigroup.HausdorffSemidistance`).
- **Kuratowski measure of noncompactness**: `Metric.eKuratowskiMeasure`,
  `Metric.kuratowskiMeasure`, `Metric.kuratowski_nested_iInter`, and
  `Metric.kuratowskiMeasure_closedBall_lp_top`
  (`PaperLib.Dynamics.InfiniteDimensional.KuratowskiMeasure`).
- **Banach operator spectral radius**: `gelfandRadius` and
  `norm_pow_le_mul_pow_of_gelfandRadius_lt` (`Mathlib.Analysis.Normed.Algebra.GelfandRadius`).
- **Continuous function spaces & Urysohn integral operators**: `C(Ω, EuclideanSpace ℝ (Fin d))`,
  `BoundedContinuousFunction.arzela_ascoli`, and Bochner integration
  `∫ y, k x y (u y) ∂μ` over finite Borel measures `Measure Ω` (`Mathlib`).

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2 | `Defs.lean`, `AttractorDefs.lean`, `DifferenceEquations.lean` | Discrete intervals $\mathbb{I}$ and $\mathbb{I}'$, Darbo constants $\mathrm{dar}(\mathscr{F})$ and complete continuity, nonautonomous sets and fibres, 2-parameter evolution operator $\varphi(t; \tau, u_\tau)$ (`genSol`), semilinear variation of constants, Lemma 2.1 (`norm_genSol_semilinear_le`), Remark 2.2 (`norm_genSol_linearGrowth_le`), and Lemma 2.3 (`darboConst_genSol_additive_le`). |
| Section 3 | `PullbackLimitSets.lean`, `PullbackConvergence.lean` | Pullback limit sets $\mathcal{A}^\ast(\tau)$ and pullback cores $\mathcal{A}^\star(\tau)$, Proposition 3.1 (`pullbackCore_properties`), pullback attractor uniqueness and bounded entire-solution characterization (`isPullbackAttractor_eq_bounded_entire_solutions`), Proposition 3.2 (`semilinear_pullbackDissipative`, `semilinear_uniformlyPullbackDissipative` + `prop32_unbounded_counterexample`), Theorem 3.3 (`existsUnique_isPullbackAttractor_of_additive`, `existsUnique_isPullbackAttractor_of_additive_const` + `thm33_exists_T_counterexample`, `thm33_timeVarying_emptyEntire_counterexample`), and Remark 3.4 (periodicity). |
| Section 4.1 | `ForwardFibreLimitSets.lean`, `ForwardLimitSets.lean` | Forward asymptotic compactness (`IsForwardAsymptoticallyCompactWith`, `IsStronglyForwardAsymptoticallyCompactWith`, Remark 4.1), fibre limit sets $\Omega_{\mathcal{A}}(\tau)$ and forward $\omega$-limit sets $\omega_{\mathcal{A}}^-$, $\omega_{\mathcal{A}}^+$, Remark 4.3, Lemma 4.2, Corollary 4.4 (`IsPosInvariant.forwardFibreLimitSet_subset_succ`, `forwardFibreLimitSet_eq_iInter_closure_of_nested` + `exLem42c_counterexample`), Example 4.5, Theorem 4.6, Remark 4.7 (+ counterexamples), Remark 4.8, Theorem 4.9 (+ `exThm49_counterexample`), and Theorem 4.10 (`isAsymptoticallyNegInvariant_forwardOmegaPlus`). |
| Section 4.2 | `AsymptoticallyAutonomous.lean`, `AsymptoticallyAutonomousBanach.lean` | Theorem 4.11 (`asymptoticallyAutonomous_forwardLimitSets_eq`), Example 4.12 (asymptotically autonomous Beverton–Holt equation `tendsto_asyBevertonHoltRhs_uniform` and polynomial schedule `tendsto_asyBevertonHoltSum_poly`), Przyłuski spectral-radius bound (`norm_linTransition_const_le_of_gelfandRadius_lt`), Theorem 4.13 (`tendsto_asymptoticallyAutonomous_linear_on`), and Theorem 4.14 (`tendsto_asymptoticallyAutonomous_semilinear`). |
| Section 4.3 | `ForwardAttractors.lean`, `BevertonHoltStep.lean`, `BevertonHoltRegimes.lean` | Proposition 4.16 (`semilinear_forwardAbsorbing`), Proposition 4.17 (`exists_forwardAbsorbing_of_isForwardAttractor`), properties of $\omega_{\mathcal{A}}^\star$ (+ `forwardStarOmega_L1003_seq_counterexample`), Theorem 4.18 (`forwardOmegaPlus_eq_forwardStarOmega_of_forwardAttractsNonaut`, `forwardAttractsNonaut_pullbackCore_iff`), Corollary 4.19 (`isForwardAttractor_pullbackCore` + `thm418_cor419_oscillatory_counterexample`), and Example 4.20 (two-regime Beverton–Holt equation across all five parameter constellations and figures `pba1`, `pba3`, `pba4`, `pba5`). |
| Section 5 | `IntegrodifferenceKernels.lean`, `IntegrodifferenceOperators.lean`, `IntegrodifferencePullback.lean`, `SpatialBevertonHoltExtremal.lean`, `UrysohnForwardDynamics.lean`, `UrysohnCounterexamples.lean`, `SpatialRickerOperators.lean`, `EcologicalModels.lean` | Hypotheses $(H_1)$–$(H_4)$, Nemytskii Darbo bound (`darboConst_nemytskiiOp_le`), Urysohn complete continuity via Arzelà–Ascoli (`isCompletelyContinuousOn_urysohnOp`), Proposition 5.1 (`prop_ide_dissipativity`), Theorem 5.2 (`thm52_ide_pullbackAttractor` + `thm52_exists_T_ide_counterexample`), Example 5.3 & Figure 1 (spatial Beverton–Holt IDE, order-preserving upper extremal entire solution $\phi^+$, upper attractor enclosure $0 \le u \le \phi_t^+$, and $[-\pi, \pi]$ Laplace instantiation), Proposition 5.4 (`prop_urysohn_ide_dissipativity` + $R = 1$ `prop54_openBall_counterexample`), Theorem 5.5 (+ Urysohn IDE counterexamples), and Example 5.6 & Figure 2 (spatial Ricker IDE, exact linear norm $\|L_t\| = \alpha_t \gamma$, semilinear Lipschitz bound, autonomous contraction fixed point, Laplace kernel integral $\gamma = 1 - e^{-aL}$ on $[-L, L]$, and exact Figure 2 parameter instantiation at $\alpha_+ = 0.12$). |
