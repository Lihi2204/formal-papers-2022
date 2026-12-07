# Online Resource Allocation for Reusable Resources (`arXiv:2212.02855v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xilin Zhang and Wang Chi Cheung, *"Online Resource Allocation for Reusable
Resources"* (`arXiv:2212.02855v1`), inside `namespace Papers.arxiv_2212_02855` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Xilin Zhang and Wang Chi Cheung, *"Online Resource Allocation for Reusable Resources"*,
`arXiv:2212.02855v1` (`iMWU_v7.tex`), https://arxiv.org/abs/2212.02855.

During the Lean 4 formalization of `arXiv:2212.02855v1` under standard Lean axioms, four statement
discrepancies were identified in the compiled LaTeX source (`iMWU_v7.tex`). Each discrepancy is
documented below with its exact compiled-source location, an explicit mathematical explanation, a
compiling probabilistic counterexample on a regular allocation instance satisfying all standing
assumptions of the paper, and the sharp amended statement proved in `Papers/arxiv_2212_02855/`.

---

### 1. Empirical LP & Virtual MWU Reward Bounds (Lemma 4.2, Lemma 4.3, Section 4.2, lines 568 & 582; Appendix C.3, line 887)

#### Compiled Source Statement (`arXiv:2212.02855v1`, `iMWU_v7.tex`, lines 563–587 & 881–905)

In Lemma 4.2 (line 568), the second concentration inequality is printed as
$$\hat{\lambda}_*^{(q)} \leq \hat{\lambda}_*^{(q)} + \epsilon_A^{(q)} + \epsilon_B^{(q)} \quad \text{w.p. } 1 - 2\delta,$$
where the left-hand side contains a typographical repetition of $\hat{\lambda}_*^{(q)}$ in place of
$\lambda_* = \mathrm{opt}(\text{LP-S})$ (compare line 881 of Appendix C.3: *"We first show
$\lambda_* \leq \hat{\lambda}_* + \epsilon_A + \epsilon_B$"*).

More substantively, the proof in Appendix C.3 (lines 882–905) rescales an optimal steady-state LP
solution $y^*$ to $\hat{y}_{jk} = \frac{1}{1 + \epsilon_A^{(q)}} y^*_{jk}$ and concludes in
Appendix C.3 (line 887) that
$$\sum_{j \in \mathcal{J}} \sum_{k \in \mathcal{K}} \hat{p}_j w_{ijk} \hat{y}_{jk}
  = \frac{1}{1 + \epsilon_A^{(q)}} \sum_{j \in \mathcal{J}} \sum_{k \in \mathcal{K}} \hat{p}_j w_{ijk} y^*_{jk}
  \geq \frac{\lambda_* - \epsilon_B^{(q)}}{1 + \epsilon_A^{(q)}}
  \geq \lambda_* - \epsilon_B^{(q)} - \epsilon_A^{(q)}.$$
The final inequality $\frac{\lambda_*}{1 + \epsilon_A^{(q)}} \geq \lambda_* - \epsilon_A^{(q)}$
holds when $\lambda_* \leq 1$ (for instance when $w_{\max} \leq 1$), whereas Section 3.1 allows any
$w_{\max} \in \mathbb{R}_{\ge 0}$ and $\epsilon_A^{(q)}$ is dimensionless while $\lambda_*$ scales
linearly with $w_{\max}$. When $w_{\max} \gg 1$, the multiplicative rescaling gap
$\frac{\epsilon_A^{(q)}}{1 + \epsilon_A^{(q)}} \lambda_*$ exceeds $\epsilon_A^{(q)} + \epsilon_B^{(q)}$.
This unscaled $-\epsilon_A^{(q)}$ term also propagates directly into the first inequality of
Lemma 4.3 (line 582):
$$\frac{2}{\tau^{(q-1)}} \sum_{s=1}^{\tau^{(q-1)}/2} \sum_{j \in \mathcal{J}} p_j w_{i, j, \kappa(\theta^{(q)}(s), j)}
  \geq \lambda_* - \epsilon_A^{(q)} - \epsilon_B^{(q)} - \epsilon_C^{(q)} - \epsilon_D^{(q)}
  \quad \forall i \in \mathcal{I}_r \text{ w.p. } 1 - 6\delta.$$

#### Counterexamples (`Papers/arxiv_2212_02855/EmpiricalCounterexample.lean`)

- **Instance**: `empCounterInstance` (`empCounterInstance_isRegular`,
  `empCounterInstance_repairedAssCap`, `empCounterInstance_assCap`,
  `empCounterInstance_tauBase_eq_dMax`) has $|\mathcal{I}_r| = 1$,
  $|\mathcal{I}_c| = 50{,}000$ resources (`Fin 50000`) with $c_i = 250$,
  $\mathcal{J} = \mathrm{Fin}\,50001$ (`nullCustomer = 0` and $50{,}000$ active customer types with
  uniform arrival probability $p_m = 1 / 50{,}000$), $w_{\max} = 12{,}500{,}000$, $a_{\max} = 1$,
  $d_{\max} = \tau^{(-1)} = 12{,}500{,}000$, and $\xi = 1 / 250$ (satisfying both Assumption 1
  `AssCap` and `RepairedAssCap`).
- **Disproof of Lemma 4.2** (`lem_emp_paper_counterexample`): At phase $q = 0$ and
  $\delta = 10^{-3}$, $\lambda_* = 12{,}500{,}000$ (`empCounterInstance_lpSVal`),
  $\hat{\lambda}_*^{(0)} = 12{,}500{,}000 - \sum_{m=1}^{50{,}000} |Z_m|$ almost surely where $Z_m$
  is the centered bin count across the $6{,}250{,}000$ second-half arrival samples,
  $\epsilon_A^{(0)} + \epsilon_B^{(0)} < 20{,}002$, and by fourth-moment / Paley–Zygmund lower
  bounds on $\sum_m |Z_m|$,
  $$\Pr\!\left(\hat{\lambda}_*^{(0)} + \epsilon_A^{(0)} + \epsilon_B^{(0)} < \lambda_*\right)
    > 0.025 > 2\delta = 0.002.$$
- **Disproof of Lemma 4.3** (`lem_iMWU_paper_counterexample`): At $q = 0$ and $\delta = 10^{-3}$
  on the same regular `RepairedAssCap` instance `empCounterInstance`, for **every** optimization
  oracle $\kappa$ (`IsOptOracle κ`), the `VirtualMWU` primal–dual feedback caps the realized virtual
  reward average at $\hat{\lambda}_*^{(0)} - \epsilon_C^{(0)} + 252$, so Lemma 4.3's unscaled first
  inequality holds with probability strictly less than $1 - 6\delta$ (failing with probability
  $> 0.015 > 6\delta = 0.006$).

#### Amended Statements (`Papers/arxiv_2212_02855/EmpiricalLP.lean`, `EmpiricalMWU.lean`)

- `AllocationInstance.lem_emp_upper`: for arbitrary $w_{\max} \geq 0$,
  $$\Pr\!\left(\lambda_* > \bigl(1 + \epsilon_A^{(q)}\bigr)\hat{\lambda}_*^{(q)} + \epsilon_B^{(q)}\right) \leq 2\delta.$$
- `AllocationInstance.lem_emp_upper_of_wMax_le_one`: recovers the additive form
  $\Pr(\lambda_* > \hat{\lambda}_*^{(q)} + \epsilon_A^{(q)} + \epsilon_B^{(q)}) \leq 2\delta$
  whenever $w_{\max} \leq 1$.
- `AllocationInstance.lem_iMWU_reward` and `AllocationInstance.lem_iMWU_reward_of_wMax_le_one`:
  prove the scale-consistent `VirtualMWU` reward lower bound
  $\frac{\lambda_* - \epsilon_B^{(q)}}{1 + \epsilon_A^{(q)}} - \epsilon_C^{(q)} - \epsilon_D^{(q)}$
  jointly with the capacity bound $\le c_i + \epsilon_D^{(q)}$ w.p. $\ge 1 - 6\delta$ for arbitrary
  $w_{\max} \ge 0$, recovering the literal $-\epsilon_A^{(q)}$ form whenever $w_{\max} \le 1$.

---

### 2. Phase Rejection Probability Bound (Lemma 4.4, Section 4.2, lines 589–593; Appendix C.5, line 1048)

#### Compiled Source Statement (`arXiv:2212.02855v1`, `iMWU_v7.tex`, lines 589–593 & 1030–1050)

Under Assumption 1 ($\xi \log(|\mathcal{I}_c| / \xi) \leq 1$) and the default
discount parameter $\eta = \sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$ (Section 4.1, line 407),
Lemma 4.4 (lines 589–593) states that whenever
$\tau^{(q-1)} \geq \frac{384 \gamma^2}{c_{\min}^2} \log\frac{|\mathcal{I}_r| + |\mathcal{I}_c|}{\delta}$,
with probability at least $1 - 3\delta$,
$$\mathbb{E}\bigl[L(t) \mid \mathcal{H}(\tau^{(q-1)})\bigr] \geq 1 - 2\sqrt{\xi}$$
simultaneously for all $t \in \{\bar{\tau}^{(q-1)} + 1, \ldots, \tau^{(q)}\}$.

In Appendix C.5 (line 1048), after setting $\varepsilon = \frac{\eta}{1 + \bar{\epsilon}_D^{(q)}}$,
the proof bounds the per-resource rejection tail by
$$2 \exp\!\left(-\frac{\eta^2}{6 \xi (1 + \bar{\epsilon}_D^{(q)})^2}\right),$$
and then equates the exponent $\frac{\eta^2}{6 \xi (1 + \bar{\epsilon}_D^{(q)})^2}$ to
$\frac{\tau^{(q-1)} c_{\min}^2 \log(|\mathcal{I}_c| / \xi)}{384 \gamma^2 \log((|\mathcal{I}_r| + |\mathcal{I}_c|)/\delta)}$
before bounding it by $\frac{2}{|\mathcal{I}_c|}\sqrt{\xi}$. That equality conflates $\eta^2 / \xi$
with $1 / (\bar{\epsilon}_D^{(q)})^2$; in fact, for $\eta = \sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$
even as $\bar{\epsilon}_D^{(q)} \to 0$,
$$\frac{\eta^2}{6 \xi (1 + \bar{\epsilon}_D^{(q)})^2} \le \frac{1}{6} \log\frac{|\mathcal{I}_c|}{\xi},$$
whereas $\exp(-\text{exponent}) \leq |\mathcal{I}_c|^{-1} \xi^{1/2}$ requires an exponent of at
least $\log(|\mathcal{I}_c| / \sqrt{\xi}) = \log|\mathcal{I}_c| + \frac{1}{2}\log(1/\xi)$ (a factor
of roughly $6$ larger in $\eta^2$, i.e. $\eta \approx \frac{5}{2}\sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$),
together with sufficient capacity headroom ($\xi \le 1/4$ and
$12 \xi \log(|\mathcal{I}_c| / \xi) \leq 1$) so that $c_i - a_{\max}$ absorbs the discounted
steady-state load.

#### Counterexample (`Papers/arxiv_2212_02855/RejectionCounterexampleInstance.lean`, `RejectionCounterexample.lean`)

- **Instance**: `rejCounterInstance` (`rejCounterInstance_isRegular`, `rejCounterInstance_assCap`)
  has $|\mathcal{I}_r| = 1$, $|\mathcal{I}_c| = 60$ independent resources with $c_i = 6$,
  $a_{\max} = 1$, $d_{\max} = 10^6$, $w_{\max} = 10^{12}$, deterministic active arrival ($p_1 = 1$),
  and independent $\mathrm{Bern}(6 \times 10^{-6})$ per-resource consumption of duration $10^6$, so
  $\xi = 1 / 6$ and $\xi \log(60 / \xi) = \frac{1}{6} \log 360 < 1$ (`AssCap` holds).
- **Disproof** (`lem_bounding_reject_paper_counterexample`): At $\delta = 10^{-2}$, $q = 80$
  (satisfying $\tau^{(79)} \geq \frac{4096 \gamma^2}{c_{\min}^2} \log\frac{61}{\delta} \geq \frac{384 \gamma^2}{c_{\min}^2} \log\frac{61}{\delta}$),
  and $t = \bar{\tau}^{(79)}$, for every optimization oracle $\kappa$ and warm-up action, every
  virtual weight vector selects the active action ($w_{\max} = 10^{12}$), each resource's active
  occupancy at step $t$ dominates $\mathrm{Binomial}(10^6 - 1, p_{\text{eff}})$ with mean $> 3$, and
  across the $60$ independent resources
  $$\mathbb{E}\bigl[L(t) \mid \mathcal{H}(\tau^{(79)})\bigr] \le 0.073 < 1 - 2\sqrt{1/6} \approx 0.1835$$
  almost surely (hence with probability $1 > 3\delta = 0.03$).

#### Amended Statements (`Papers/arxiv_2212_02855/PhaseRejection.lean`)

- `AllocationInstance.lem_bounding_reject_repaired` and
  `AllocationInstance.lem_bounding_reject_repaired_ae`: under the tightened capacity condition
  `RepairedAssCap` ($\xi \le 1 / 4 \land 12 \xi \log(|\mathcal{I}_c| / \xi) \leq 1$), scaled
  discount parameter `etaRepaired` ($\frac{5}{2}\sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$),
  `IsOptOracle κ`, and phase warm-up condition
  $\tau^{(q-1)} \geq \frac{4096 \gamma^2}{c_{\min}^2} \log\frac{|\mathcal{I}_r| + |\mathcal{I}_c|}{\delta}$,
  with probability at least $1 - 3\delta$, simultaneously for all
  $t \in [\bar{\tau}^{(q-1)}, \tau^{(q)})$,
  $$\mathbb{E}\bigl[L(t) \mid \mathcal{H}(\tau^{(q-1)})\bigr] \geq 1 - 2\sqrt{\xi}$$
  (and almost everywhere on `goodPhaseCapEvent` for each step $t$).

---

### 3. Coupled Expected Reward Scaling for $c_{\min} < 1$ (Claim 4.1, Section 4.2, lines 594–621)

#### Compiled Source Statement (`arXiv:2212.02855v1`, `iMWU_v7.tex`, lines 594–621)

Claim 4.1 (line 597) states that with
probability at least $1 - 6\delta$, simultaneously for all
$t \in \{\bar{\tau}^{(q-1)} + 1, \ldots, \tau^{(q)}\}$ and $i \in \mathcal{I}_r$,
$$\mathbb{E}\bigl[\hat{W}_i(t) \mid \mathcal{H}(\tau^{(q-1)})\bigr]
  \geq \left(1 - \sqrt{\xi \log\frac{|\mathcal{I}_c|}{\xi}}\right)\lambda_*
    - \epsilon_A^{(q)} - \epsilon_B^{(q)} - \epsilon_C^{(q)} - (1 + \lambda_*)\epsilon_D^{(q)}.$$
In the proof on lines 611–612, the factor $\frac{1}{1 + \bar{\epsilon}_D^{(q)} + \eta}\lambda_*$ is
lower-bounded by $\lambda_*(1 - \eta) - \lambda_* \epsilon_D^{(q)}$, implicitly treating
$\bar{\epsilon}_D^{(q)} = \epsilon_D^{(q)} / c_{\min}$ as bounded by $\epsilon_D^{(q)}$ (which
requires $c_{\min} \geq 1$). Section 3.1 assumes only $c_i \in \mathbb{R}_{> 0}$; when
$c_{\min} \ll 1$ (with $a_{\max} \ll c_{\min}$ so $\xi = a_{\max} / c_{\min}$ remains tiny),
$\bar{\epsilon}_D^{(q)} = \epsilon_D^{(q)} / c_{\min} \gg \epsilon_D^{(q)}$, and the true error term
from discounting by $\frac{1}{1 + \bar{\epsilon}_D^{(q)} + \eta}$ is
$-\bigl(1 + \lambda_* / c_{\min}\bigr)\epsilon_D^{(q)}$. (Claim 4.1 also inherits the $w_{\max} > 1$
scaling $-\lambda_* \epsilon_A^{(q)}$ of Lemma 4.2 / Lemma 4.3 when $w_{\max} > 1$.)

#### Counterexample (`Papers/arxiv_2212_02855/ClaimCounterexample.lean`)

- **Instance**: `claimCounterInstance` (`claimCounterInstance_isRegular`,
  `claimCounterInstance_repairedAssCap`, `claimCounterInstance_assCap`, `claimCounter_tauBase`) has
  $|\mathcal{I}_r| = |\mathcal{I}_c| = 1$, $c_1 = 10^{-2}$, $a_{\max} = 10^{-10}$,
  $d_{\max} = \tau^{(-1)} = 2$ ($v_{\max} = 2 \times 10^{-10}$), $w_{\max} = 1$ (so Note 1 does
  not activate), and $\xi = 10^{-8}$ (satisfying both `RepairedAssCap` and `AssCap`), with
  $\lambda_* = 1$ (`claimCounterInstance_lpSVal`).
- **Disproof** (`claim_bound_hat_W_paper_counterexample`): At $\delta = 10^{-2}$, $q = 28$
  (satisfying $\tau^{(27)} = 2^{29} \geq \frac{4096 \gamma^2}{c_{\min}^2} \log\frac{2}{\delta}$),
  and $t = \bar{\tau}^{(27)} = 2^{29} + 2 < 2^{30} = \tau^{(28)}$,
  $\epsilon_D^{(28)} \approx 7.8 \times 10^{-4}$ while
  $\bar{\epsilon}_D^{(28)} = 100 \epsilon_D^{(28)} \approx 0.078$, so for every optimization oracle
  $\kappa$ and warm-up action,
  $\mathbb{E}[\hat{W}_1(t) \mid \mathcal{H}(\tau^{(27)})] \le \frac{1}{1 + \bar{\epsilon}_D^{(28)} + \eta} < 0.93$,
  whereas the unscaled right-hand side exceeds $0.99$, failing with probability $1 > 6\delta = 0.06$.

#### Amended Statements (`Papers/arxiv_2212_02855/PhaseConcentration.lean`)

- `AllocationInstance.claim_bound_hat_W_repaired` (and `claim_bound_hat_W_repaired_ae`): for any
  discount parameter $\eta \ge 0$ and $\delta \in (0, 1]$ under `IsOptOracle κ` (requiring neither
  `RepairedAssCap` nor a phase-length lower bound), with probability at least $1 - 6\delta$,
  simultaneously for all $t \in [\bar{\tau}^{(q-1)}, \tau^{(q)})$ and $i \in \mathcal{I}_r$,
  $$\mathbb{E}\bigl[\hat{W}_i(t) \mid \mathcal{H}(\tau^{(q-1)})\bigr]
    \geq (1 - \eta)\lambda_* - \lambda_* \epsilon_A^{(q)} - \epsilon_B^{(q)} - \epsilon_C^{(q)}
      - \left(1 + \frac{\lambda_*}{c_{\min}}\right)\epsilon_D^{(q)}.$$
- `AllocationInstance.bound_hat_W_and_L_repaired` (and `bound_hat_W_and_L_repaired_ae`, repairing
  Eq. (20), lines 617–621): combining amended Lemma 4.4 and Claim 4.1 under
  `RepairedAssCap`, `etaRepaired`, and the phase warm-up condition, with probability at least
  $1 - 7\delta$ (in fact $\ge 1 - 6\delta$ since `goodPhaseEvent ⊆ goodPhaseCapEvent`),
  simultaneously for all $t \in [\bar{\tau}^{(q-1)}, \tau^{(q)})$ and $i \in \mathcal{I}_r$,
  $$\mathbb{E}\bigl[\hat{W}_i(t) L(t) \mid \mathcal{H}(\tau^{(q-1)})\bigr]
    \geq \bigl(1 - \eta_{\text{rep}} - 2\sqrt{\xi}\bigr)\lambda_*
      - \lambda_* \epsilon_A^{(q)} - \epsilon_B^{(q)} - \epsilon_C^{(q)}
      - \left(1 + \frac{\lambda_*}{c_{\min}}\right)\epsilon_D^{(q)}.$$

---

### 4. Phase Stride Concentration & Main Competitive Ratio under Unscaled Assumption 1 (Lemma 4.5, Theorem 4.1, lines 373–381 & 622–625)

#### Compiled Source Statement (`arXiv:2212.02855v1`, `iMWU_v7.tex`, lines 373–381 & 622–625)

Under Assumption 1 (`AssCap`: $\xi \log(|\mathcal{I}_c| / \xi) \leq 1$) and default discount
parameter $\eta = \sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$, Lemma 4.5 (lines 622–625) asserts a
full-phase coupled reward lower bound of
$(1 - 3\eta)\lambda_*(\tau^{(q)} - \tau^{(q-1)}) - O(\sqrt{\tau^{(q)} - \tau^{(q-1)}})$ with
probability at least $1 - 8\delta$, and Theorem 4.1 (Eq. (2), lines 373–381) states that for any
$\delta \in (0, 1)$, `iMWU` satisfies
$$\min_{i \in \mathcal{I}_r} \left\{\frac{1}{T} \sum_{t=1}^T W_i(t)\right\}
  \geq \left(1 - 3\sqrt{\xi \log\frac{|\mathcal{I}_c|}{\xi}}\right)\mathrm{opt}(\text{IP-C})
    - O\!\left(\frac{\log T}{\sqrt{T}}\right)$$
with probability at least $1 - (8 \log T)\delta$.

Even when $|\mathcal{I}_c| = |\mathcal{I}_r| = 1$, $c_{\min} = 1$, and $w_{\max} = 1$, the function
$x \mapsto x \log(1 / x)$ on $(0, 1]$ attains a global maximum of $1 / e < 1$ and approaches $0$ as
$x \to 1^-$. Consequently, $\xi = 0.9999$ satisfies Assumption 1 with
$\xi \log(1 / \xi) \leq 1 - \xi = 10^{-4} \leq 1$ and $\eta \leq 0.01$, so Lemma 4.5 and
Theorem 4.1 assert a competitive ratio of $1 - 3\eta \geq 0.97$. However, when each accepted
request consumes $a_{\max} = 0.9999 > 1/2$ units of capacity $c_1 = 1$ for deterministic duration
$d_{\max} = 2$:
1. An offline/online parity-alternating policy accepts at every even time step and idles at every
   odd time step, achieving $\mathrm{opt}(\text{IP-C}) \geq 1/2$ on even horizons (and
   $\lambda_* = 5000 / 9999 > 1 / 2$, `mainCounterInstance_lpSVal`), so
   $(1 - 3\eta)\mathrm{opt}(\text{IP-C}) \geq 0.485$.
2. On every pair of adjacent steps $(t, t+1)$, `iMWU` can accept at most one request (because an
   acceptance at $t$ leaves $0.0001 < a_{\max}$ residual capacity at $t+1$), and in phase $q$ the
   virtual MWU capacity constraint forces at least roughly half of the virtual weight vectors to
   play the null action $0$. Independent uniform sampling from $\Theta^{(q)}$ therefore plays action
   $0$ at *both* steps of each disjoint pair $(2k, 2k+1)$ in phase $q$ with conditional probability
   $\gtrsim (1/2)^2 = 1/4$, leaving at least $20\%$ of pairs completely idle and capping both the
   coupled phase sum $\frac{1}{\tau^{(q)} - \tau^{(q-1)}} \sum_{t=\tau^{(q-1)}+1}^{\tau^{(q)}} \hat{W}_1(t) L(t)$
   and `iMWU`'s time-averaged reward at $\leq 0.45 < 0.485$ with high probability for arbitrarily
   large phases $q$ and horizons $T$.

#### Counterexamples (`Papers/arxiv_2212_02855/MainCounterexample.lean`)

- **Instance**: `mainCounterInstance` (`mainCounterInstance_isRegular`, `mainCounterInstance_assCap`,
  `mainCounterInstance_lpSVal`) has $|\mathcal{I}_r| = |\mathcal{I}_c| = 1$, $c_1 = 1$,
  $a_{\max} = 9999 / 10000$, $d_{\max} = \tau^{(-1)} = 2$, $w_{\max} = 1$, $\xi = 9999 / 10000$,
  and $\lambda_* = 5000 / 9999$.
- **Disproof of Lemma 4.5** (`lem_correlated_paper_counterexample`): For **every** constant
  $C \in \mathbb{R}$ in the $O(\sqrt{\tau^{(q)} - \tau^{(q-1)}})$ term, at $\delta = 10^{-2}$ there
  exists a phase $q$ satisfying the warm-up threshold
  $\tau^{(q-1)} \ge \frac{4096 \gamma^2}{c_{\min}^2} \log\frac{2}{\delta}$ such that for every
  optimization oracle $\kappa$ and warm-up action, the full-phase coupled sum satisfies Lemma 4.5's
  $(1 - 3\eta)\lambda_*(\tau^{(q)} - \tau^{(q-1)}) - C\sqrt{\tau^{(q)} - \tau^{(q-1)}}$ bound with
  probability at most $4\delta = 0.04 < 0.92 = 1 - 8\delta$.
- **Disproof of Theorem 4.1** (`thm_main_paper_counterexample`): For **every** constant
  $C \in \mathbb{R}$ in the $O(\log T / \sqrt{T})$ term, there exist $T \geq 2$ and
  $\delta \in (0, 1)$ such that for every optimization oracle $\kappa$ and warm-up action,
  `iMWUPolicy` with `etaPaper` satisfies
  $$\Pr\!\left(\min_{i \in \mathcal{I}_r} \frac{1}{T}\sum_{t=0}^{T-1} W_i(t)
    \geq \bigl(1 - 3\eta\bigr)\mathrm{opt}(\text{IP-C}) - C \frac{\log T}{\sqrt{T}}\right)
    < 1 - (8 \log T)\delta.$$

#### Amended Statements (`Papers/arxiv_2212_02855/PhaseConcentration.lean`, `MainRegret.lean`)

- `AllocationInstance.lem_correlated_repaired` and
  `AllocationInstance.lem_correlated_repaired_fullPhase`: prove the $(1 - 8\delta)$ phase
  concentration bound under `RepairedAssCap`, `etaRepaired`, and the phase warm-up condition over
  both $[\bar{\tau}^{(q-1)}, \tau^{(q)})$ and the full phase $[\tau^{(q-1)}, \tau^{(q)})$.
- `AllocationInstance.thm_main_repaired` and
  `AllocationInstance.thm_main_repaired_log_T_div_sqrt_T`: under `RepairedAssCap`
  ($\xi \le 1 / 4 \land 12 \xi \log(|\mathcal{I}_c| / \xi) \leq 1$, where $\xi \le 1 / 4$ rules out
  $\xi \to 1^-$ so $|\mathcal{I}_c| / \xi \ge 4 > e$, and together with
  $12 \xi \log(|\mathcal{I}_c| / \xi) \leq 1$ forces $\xi < 1 / 36$) and `etaRepaired`
  ($\frac{5}{2}\sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$), since
  $\eta_{\text{rep}} + 2\sqrt{\xi} \leq 4\sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$
  (`etaRepaired_add_two_sqrt_xi_le`), `iMWUPolicy` is almost surely `(IP-C)`-feasible and satisfies
  $$\min_{i \in \mathcal{I}_r} \left\{\frac{1}{T}\sum_{t=0}^{T-1} W_i(t)\right\}
    \geq \left(1 - 4\sqrt{\xi \log\frac{|\mathcal{I}_c|}{\xi}}\right)\mathrm{opt}(\text{IP-C})
      - C_{\text{reg}}(\delta)\frac{\lceil \log_2 T \rceil + 1}{\sqrt{T}}$$
  with probability at least $1 - 8 \cdot \mathrm{phaseCount}(T) \cdot \delta \geq 1 - 8(\lceil \log_2 T \rceil + 1)\delta$
  (and in natural-logarithm form for $T \geq 2$, additive error
  $4 C_{\text{reg}}(\delta)\frac{\log T}{\sqrt{T}}$ with probability at least
  $1 - (32 \log T)\delta$), where `mainRegretConst δ` depends explicitly only on
  $|\mathcal{I}_r|, |\mathcal{I}_c|, d_{\max}, w_{\max}, v_{\max}, c_{\min}, \delta$ and is
  independent of $|\mathcal{J}|, |\mathcal{K}|, T$.
- `admissionControlWitness_thm_main`: instantiates `thm_main_repaired` on the non-degenerate
  correlated stochastic 2-objective, 2-resource admission control instance `admissionControlWitness`
  ($\xi = 1 / 120$).

## Source & Attribution

- **Title**: *Online Resource Allocation for Reusable Resources*
- **Author(s)**: Xilin Zhang, Wang Chi Cheung
- **Copyright**: Copyright © 2022 Xilin Zhang, Wang Chi Cheung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02855 (`arXiv:2212.02855v1`,
  `iMWU_v7.tex`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, LP benchmarks, application models, probabilistic concentration
inequalities, main high-probability performance guarantees, and counterexample witnesses are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

During formalization of `arXiv:2212.02855v1`, four statement discrepancies in the compiled preprint
(`iMWU_v7.tex`) were identified and resolved:

1. **Empirical LP & Virtual MWU reward bounds (Lemma 4.2, Lemma 4.3)**: When
   $w_{\max} > 1$, rescaling a steady-state LP solution by $(1 + \epsilon_A^{(q)})^{-1}$ introduces
   a multiplicative factor $(1 + \epsilon_A^{(q)})\hat{\lambda}_*^{(q)}$ rather than an unscaled
   additive $\epsilon_A^{(q)}$ (`AllocationInstance.lem_emp_upper` and
   `AllocationInstance.lem_iMWU_reward`, with the additive forms recovered under $w_{\max} \le 1$ in
   `AllocationInstance.lem_emp_upper_of_wMax_le_one` and
   `AllocationInstance.lem_iMWU_reward_of_wMax_le_one`, and disproved for general $w_{\max} \ge 0$
   in `lem_emp_paper_counterexample` and `lem_iMWU_paper_counterexample`).
2. **Phase acceptance probability bound (Lemma 4.4)**: Bounding the active
   resource occupancy tail across $|\mathcal{I}_c|$ reusable resources requires the scaled discount
   parameter `etaRepaired` ($\frac{5}{2}\sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$) and tightened
   capacity headroom `RepairedAssCap`
   ($\xi \le \frac{1}{4} \land 12 \xi \log(|\mathcal{I}_c| / \xi) \le 1$) in place of the unscaled
   $\xi \log(|\mathcal{I}_c| / \xi) \le 1$ and $\eta = \sqrt{\xi \log(|\mathcal{I}_c| / \xi)}$
   (`AllocationInstance.lem_bounding_reject_repaired` and
   `AllocationInstance.lem_bounding_reject_repaired_ae` vs.
   `lem_bounding_reject_paper_counterexample`).
3. **Coupled expected reward bound for $c_{\min} < 1$ (Claim 4.1)**: Because
   $\bar{\epsilon}_D^{(q)} = \epsilon_D^{(q)} / c_{\min}$, arbitrary positive capacities $c_i > 0$
   incur an error term $-(1 + \lambda_* / c_{\min})\epsilon_D^{(q)}$ rather than
   $-(1 + \lambda_*)\epsilon_D^{(q)}$ (`AllocationInstance.claim_bound_hat_W_repaired` on
   $\hat{W}_i(t)$ w.p. $\ge 1 - 6\delta$ and `AllocationInstance.bound_hat_W_and_L_repaired` on
   $\hat{W}_i(t) L(t)$ w.p. $\ge 1 - 7\delta$, vs. `claim_bound_hat_W_paper_counterexample`).
4. **Phase stride concentration & main competitive ratio (Lemma 4.5, Theorem 4.1)**:
   Under unscaled `AssCap` ($\xi \log(|\mathcal{I}_c| / \xi) \le 1$), instances with
   $|\mathcal{I}_c| = 1$ and $\xi$ close to $1$ violate both the $(1 - 3\eta)\lambda_*$ phase
   concentration bound (`lem_correlated_paper_counterexample`) and the
   $(1 - 3\eta)\mathrm{opt}(\text{IP-C}) - O(\log T / \sqrt{T})$ main guarantee for every additive
   constant (`thm_main_paper_counterexample`). Under `RepairedAssCap` and `etaRepaired`,
   `AllocationInstance.lem_correlated_repaired` / `AllocationInstance.lem_correlated_repaired_fullPhase`
   establish phase concentration and `AllocationInstance.thm_main_repaired` /
   `AllocationInstance.thm_main_repaired_log_T_div_sqrt_T` establish the high-probability
   $\bigl(1 - 4\sqrt{\xi \log(|\mathcal{I}_c| / \xi)}\bigr)\mathrm{opt}(\text{IP-C}) - O(\log T / \sqrt{T})$
   guarantee for arbitrary $w_{\max} \ge 0$ and $c_{\min} > 0$, instantiated on the correlated
   stochastic multi-objective admission-control witness `admissionControlWitness_thm_main`.

Full mathematical details, compiled-source citations, counterexample parameters, and repaired
theorems are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 3.1: Reusable resource allocation model, sample-path probability space, non-anticipatory policies, `(IP-C)` | `Model.lean` | `Outcome`, `AllocationInstance`, `AllocationInstance.IsRegular`, `SamplePath`, `AllocationInstance.pathMeasure`, `Policy`, `IsNonAnticipatory`, `IsIPCFeasible`, `AllocationInstance.ipCVal`, `AssCap`, `RepairedAssCap`, `admissionControlWitness` |
| Sec. 3.1 & App. B: Offline LP relaxations `(LP-E)`, `(LP-S)`, `(LP-RS)`, Lemma 3.1 & Lemma 4.1, LP duality & $d/8$ gap | `LPBenchmarks.lean` | `IsLPEFeasible`, `IsLPSFeasible`, `IsLPRSFeasible`, `AllocationInstance.ipCVal_le_lpEVal`, `AllocationInstance.lpSVal_le_lpEVal`, `AllocationInstance.lpEVal_sub_div_le_lpSVal`, `lpBenchmarkGapInstance`, `benchmark2_gap_witness` |
| Sec. 3.1, Sec. 3.2 & Sec. 6: KPI target scaling, multi-resource admission control, correlated MNL assortment planning, DGT LP reformulation | `Applications.lean` | `kpiScaledInstance`, `kpiScaled_reward_equiv`, `admissionControlInstance`, `admissionControl_oracle_decide`, `mnlChoiceProb`, `assortmentInstance`, `section6_oracle_eq`, `mnlLP_val_eq_oracle_val` |
| Sec. 4.1: Algorithms 1–2 (`iMWU`, `VirtualMWU`), doubling phases, oracle $\kappa$, almost-sure `(IP-C)` feasibility, virtual/coupled actions | `Algorithm.lean` | `AllocationInstance.phaseStart`, `AllocationInstance.phaseEnd`, `AllocationInstance.etaPaper`, `AllocationInstance.etaRepaired`, `AllocationInstance.IsOptOracle`, `AllocationInstance.virtualWeight`, `iMWUPolicy`, `iMWU_isNonAnticipatory`, `iMWU_isIPCFeasible`, `sum_policyReward_ge_sum_hatReward_mul_acceptInd_min` |
| App. A & Sec. 4.2 filtrations: Azuma–Hoeffding (Proposition 7.1), multiplicative Chernoff (Proposition 7.2), Anytime Hedge (Proposition 7.3), conditional multiplicative Chernoff (Lemma 4.6, Lemma 8.1), phase & stride conditional independence | `AppendixBridges.lean`, `SamplePathBridges.lean`, `PhaseCouplingBridges.lean`, `StepExpectations.lean`, `VirtualConcentration.lean` | `azuma_hoeffding_avg_abs_prob`, `prop_multi_Chernoff_upper`, `prop_multi_Chernoff_lower`, `prop_MWU`, `lem_multi_AZ_upper`, `lem_multi_AZ_lower_inter`, `AllocationInstance.iCondIndepFun_hatActiveUsage_window`, `AllocationInstance.iCondIndepFun_hatReward_mul_acceptInd_stride`, `AllocationInstance.conc_Phi_event_prob` |
| Sec. 4.2 & App. C.3–C.4: Empirical LP concentration (Lemma 4.2) and virtual MWU primal–dual bounds (Lemma 4.3) | `EmpiricalLP.lean`, `EmpiricalMWU.lean` | `AllocationInstance.lem_emp_lower`, `AllocationInstance.lem_emp_upper`, `AllocationInstance.lem_emp_upper_of_wMax_le_one`, `AllocationInstance.lem_iMWU_cap`, `AllocationInstance.lem_iMWU_reward`, `AllocationInstance.lem_iMWU_reward_of_wMax_le_one` |
| Sec. 4.2 & App. C.5–C.6: Phase acceptance bound (Lemma 4.4), Claim 4.1, Eq. (20), Eq. (12), and stride concentration (Lemma 4.5) | `PhaseRejection.lean`, `PhaseConcentration.lean` | `AllocationInstance.lem_bounding_reject_repaired`, `AllocationInstance.lem_bounding_reject_repaired_ae`, `AllocationInstance.claim_bound_hat_W_repaired`, `AllocationInstance.bound_hat_W_and_L_repaired`, `AllocationInstance.phase_eq12_repaired`, `AllocationInstance.lem_correlated_repaired`, `AllocationInstance.lem_correlated_repaired_fullPhase` |
| Sec. 4 & Sec. 4.2: Main competitive ratio & regret guarantee (Theorem 4.1) and intended-domain non-vacuity witness | `MainRegret.lean` | `AllocationInstance.mainRegretConst`, `AllocationInstance.etaRepaired_add_two_sqrt_xi_le`, `AllocationInstance.thm_main_repaired`, `AllocationInstance.thm_main_repaired_log_T_div_sqrt_T`, `admissionControlWitness_thm_main` |
| Formalization notes 1–4 counterexamples (Lemma 4.2, Lemma 4.3, Lemma 4.4, Claim 4.1, Lemma 4.5, Theorem 4.1) | `EmpiricalCounterexample.lean`, `RejectionCounterexampleInstance.lean`, `RejectionCounterexample.lean`, `ClaimCounterexample.lean`, `MainCounterexample.lean` | `empCounterInstance`, `lem_emp_paper_counterexample`, `lem_iMWU_paper_counterexample`, `rejCounterInstance`, `lem_bounding_reject_paper_counterexample`, `claimCounterInstance`, `claim_bound_hat_W_paper_counterexample`, `mainCounterInstance`, `lem_correlated_paper_counterexample`, `thm_main_paper_counterexample` |
