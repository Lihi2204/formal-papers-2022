# Optimal Periodic $L_2$-Discrepancy and Diaphony Bounds for Higher-Order Digital Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Friedrich Pillichshammer, *"Optimal periodic $L_2$-discrepancy and
diaphony bounds for higher order digital sequences"* (`arXiv:2212.05747v1`, submitted 2022-12-12).

## Scope and Verification

All definitions, intermediate lemmas, propositions, remarks, and main theorems of the compiled
manuscript (`main.tex`, `arXiv:2212.05747v1`) are formalized inside
`namespace Papers.arxiv_2212_05747` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Explicit interlaced Sobol'/Niederreiter sequences** (`DigitalSequence`): digital nets and
  sequences over $\mathbb{Z}_2$, order-$\alpha$ digital $(t, m, d)$-nets and $(t, d)$-sequences,
  order-reduction quality parameter $t' = \lceil t \alpha' / \alpha \rceil$, digit interlacing
  $\mathscr{D}_\alpha^d$ and matrix interlacing with $t = \alpha t' + d \binom{\alpha}{2}$,
  existence and enumeration of primitive polynomials over $\mathbb{Z}_2$, and the explicit
  Sobol'/Niederreiter construction with $e_{j, k, l} = 0$ for $k > \alpha l$.
- **Walsh series expansion of periodic $L_2$-discrepancy** (`WalshKernel`, `WalshAntideriv`,
  `WalshCoefficients`, `WalshSeries`): base-2 Walsh functions and dyadic addition on dyadic
  rationals, exact closed form of the Walsh–RKHS kernel coefficients $\rho(k, l)$ (see
  `## Formalization Notes` for two factor corrections), sharp upper bounds $|\rho(\mathbf{k}, \mathbf{l})| \le
  2^d / 2^{\mu(\mathbf{k}) + \mu(\mathbf{l})}$, and the multivariate Walsh series representation
  of $(L_{2, N}^{\mathrm{per}}(\mathcal{P}))^2$.
- **Dual-net formulas and coupled counting bounds** (`DualNetFormula`, `DualNetCounting`,
  `DualNetDecay`): exact periodic $L_2$-discrepancy formulas for digital nets and digitally
  shifted digital nets (matching the manuscript's restriction to dyadic-rational shifts
  $\boldsymbol{\sigma} \in [0, 1)^d$ at `main.tex:313–316, 380–381`), Dick-weight lower bounds
  on dual nets, level-set counting estimates, and geometric decay for order $\alpha \ge 5$ digital
  sequences (incorporating the self-contained proof of the coupled dual-net sum estimate cited
  from Dick–Pillichshammer 2014).
- **Main theorems and diaphony equivalence** (`DyadicBlocks`, `MainTheorem`): base-2
  sum-of-digits function $S(N)$ and dyadic block decomposition, Theorem 2 (compiled Theorem 9;
  generalized to all $d \ge 1$ and uniform over all valid Sobol' primitive-polynomial orderings),
  Theorem 1 (compiled Theorem 2) for the explicit sequence `interlacedSobolSeq d 5`, two-sided
  equivalence $L_{2, N}^{\mathrm{per}} \asymp_d F_N$ with Zinterhof's $\rho(\mathbf{h})$-weighted
  diaphony, and optimal diaphony bounds for both Zinterhof diaphony and
  `NumberTheory.Discrepancy.diaphony`.

## Section-to-Module Map

| Source section / compiled item (`main.tex`) | Module | Key Lean declarations |
|---|---|---|
| Section 1, Eq. (1) (`main.tex:111–131`) & diaphony $F_N$ | `WalshKernel`, `MainTheorem` | `periodicL2Discrepancy`, `periodicL2Discrepancy_eq_diaphony`, `zinterhofDiaphony`, `periodicL2Discrepancy_asymp_zinterhofDiaphony` |
| Section 1, Theorem 1 (compiled Theorem 2, `main.tex:153–159`) | `MainTheorem` | `theorem_one_periodicL2Discrepancy`, `theorem_one_diaphony` |
| Section 1, Remark 3 on $S(N)$ (`main.tex:161–163`) | `DyadicBlocks` | `binaryDigitSum`, `binaryDigitSum_two_pow`, `binaryDigitSum_two_pow_sub_one`, `binaryDigitSum_le_const_mul_log`, `binaryDigitSum_two_pow_sub_one_eq_log` |
| Section 2, Remark 4, Definitions 5–6, Eq. (5) (`main.tex:175–233`) | `DigitalSequence` | `DigitalNet`, `DigitalSeqMatrix`, `digitalNetPoint`, `digitalSeqPoint`, `IsOrderAlphaDigitalNet`, `IsOrderAlphaDigitalSeq`, `IsOrderAlphaDigitalSeq.of_le` |
| Section 2, Eq. (4), Definition 7, Proposition 8, Eq. (6) (`main.tex:194–278`) | `DigitalSequence` | `IsPrimitivePoly`, `sobolPoly`, `IsSobolPrimitiveTuple`, `niederreiterSeq`, `niederreiterSeq_isOrderOne`, `interlaceSeqMatrix`, `interlaceSeqMatrix_isOrderAlpha`, `interlacedSobolSeq`, `interlacedSobolSeq_isOrderAlpha` |
| Section 2, Theorem 2 (compiled Theorem 9, `main.tex:282–287`) | `MainTheorem` | `theorem_two_periodicL2Discrepancy` |
| Section 3, Eqs. (7)–(8) (`main.tex:295–331`) | `WalshKernel`, `DigitalSequence`, `DualNetFormula` | `walsh2`, `walsh2Multi`, `dyadicAdd`, `walsh2Multi_dyadicAdd`, `sum_walshMulti_digitalNetPoint`, `sum_walsh2Multi_digitalNetPoint` |
| Section 3, Lemma 10 (`main.tex:335–363`) & kernel coefficients | `WalshAntideriv`, `WalshCoefficients` | `betaFourier`, `rho1D`, `rhoMulti`, `rho1D_eq`, `abs_rho1D_le`, `abs_rhoMulti_le` |
| Section 3, Lemma 11, Eq. (9) (`main.tex:371–378`) | `WalshSeries` | `periodicL2Discrepancy_sq_eq_tsum_walsh2` |
| Section 3, Lemma 12 (`main.tex:380–393`) | `DualNetFormula` | `periodicL2Discrepancy_sq_digitalNet`, `periodicL2Discrepancy_sq_shiftedDigitalNet`, `dickWeightMulti_gt_of_inDualNet`, `muWeight_gt_of_inDualNet` |
| Section 3, Proof of Theorem 9, Eqs. (12)–(13) (`main.tex:408–498`) | `DualNetCounting`, `DualNetDecay`, `DyadicBlocks`, `MainTheorem` | `card_dualNetLevel_le`, `card_dualPartnerLevel_le`, `card_dualPairLevel_le`, `exists_dualPairSum_const`, `digitalSeqPoint_dyadicPrefix_add`, `seqPeriodicL2Discrepancy_sq_le_dualPairSum`, `seqPeriodicL2Discrepancy_le_of_orderFive` |

## Formalization Notes

The two discrepancies below occur in the compiled manuscript `main.tex`
(`arXiv:2212.05747v1`, submitted 2022-12-12). Both involve constant factors in intermediate
formulas for the Walsh–RKHS coefficients $\rho(k, l)$ and do not affect the validity of
Theorems 1 and 2 (compiled Theorems 2 and 9). In addition, note that in Lemma 12
(`main.tex:382–393`), `periodicL2Discrepancy_sq_shiftedDigitalNet` explicitly requires
`∀ j, IsDyadicRational (σ j)`, which is 1:1 faithful to the manuscript's definition of $\oplus$
and digitally shifted digital nets $\mathcal{P}_{2^m, d}(\boldsymbol{\sigma})$ at
`main.tex:313–316, 380–381` (*"we restrict to $\boldsymbol{\sigma}$ with dyadic rationals as
components"*).

---

### 1. Constant factors in Lemma 10 (Section 3, `main.tex:352–363` of `arXiv:2212.05747v1`)

#### Note

In Section 3 (`main.tex:350`, `arXiv:2212.05747v1`),
$\rho(k, l)$ is defined for $k, l \in \mathbb{N}$ via
$$\rho(k, l) = \frac{6}{4\pi^2} \sum_{\substack{h \in \mathbb{Z} \\ h \neq 0}}
  \frac{\beta_{h, k} \overline{\beta_{h, l}}}{h^2} = 6 \gamma_2(k, l),$$
where $\gamma_2(k, l)$ are the Walsh coefficients of the normalized periodic second Bernoulli
polynomial from Dick–Pillichshammer (2010, Lemma 14.17).

The displayed formula in Lemma 10 (`main.tex:356–361`) states for $k, l \ge 1$ with
highest binary bit positions $a_1, b_1 \ge 1$, remainders $k' = k - 2^{a_1 - 1}$,
$l' = l - 2^{b_1 - 1}$, and second remainders $k'' = k' - 2^{a_2 - 1}$, $l'' = l' - 2^{b_2 - 1}$:
$$\rho_{\mathrm{printed}}(k, l) =
\begin{cases}
  2^{-2 a_1} & \text{if } k = l, \\
  2^{-a_1 - b_1 - 2} & \text{if } k' = l' > 0 \text{ and } k \neq l, \\
  -2^{-a_1 - a_2 - 2} & \text{if } k'' = l, \\
  -2^{-b_1 - b_2 - 2} & \text{if } k = l'', \\
  0 & \text{otherwise.}
\end{cases}$$

From $\rho(k, l) = 6 \gamma_2(k, l)$ and the exact evaluation of $\beta_{h, k}$ via the periodic
second Bernoulli polynomial $B_2(\{x - y\}) = \{x - y\}^2 - \{x - y\} + 1/6$, the actual value is:
$$\rho(k, l) =
\begin{cases}
  2^{-2 a_1 - 1} & \text{if } k = l \text{ and } k' = 0, \\
  2^{-2 a_1 + 1} & \text{if } k = l \text{ and } k' > 0, \\
  3 \cdot 2^{-a_1 - b_1 - 1} & \text{if } k' = l' > 0 \text{ and } k \neq l, \\
  -3 \cdot 2^{-a_1 - a_2 - 1} & \text{if } k' > 0 \text{ and } k'' = l, \\
  -3 \cdot 2^{-b_1 - b_2 - 1} & \text{if } l' > 0 \text{ and } k = l'', \\
  0 & \text{otherwise.}
\end{cases}$$

Specifically, the printed formula differs from $6 \gamma_2(k, l)$ by a factor of $1/2$ on the
diagonal when $k' = 0$ (powers of $2$), by a factor of $2$ on the diagonal when $k' > 0$, and by
the omitted factor of $6$ (since $6 \cdot 2^{-2} = 3 \cdot 2^{-1}$) on all nonzero off-diagonal
branches. (Notice also that the $k'' = l$ and $k = l''$ cases require $k' > 0$ and $l' > 0$,
respectively, so that $a_2$ and $b_2$ exist.)

#### Formalized counterexamples and amended theorem

In `Papers/arxiv_2212_05747/WalshCoefficients.lean`:

- `paperPrintedRho1D` encodes the printed formula from Lemma 10 (`main.tex:352–363`).
- `rho1D_1_1_ne_paperPrinted`: $\rho(1, 1) = 1/8 \neq 1/4 = \rho_{\mathrm{printed}}(1, 1)$.
- `rho1D_3_3_ne_paperPrinted`: $\rho(3, 3) = 1/8 \neq 1/16 = \rho_{\mathrm{printed}}(3, 3)$.
- `rho1D_5_3_ne_paperPrinted`: $\rho(5, 3) = 3/64 \neq 1/128 = \rho_{\mathrm{printed}}(5, 3)$.
- `rho1D_7_1_ne_paperPrinted`: $\rho(7, 1) = -3/64 \neq -1/128 = \rho_{\mathrm{printed}}(7, 1)$.
- `rho1D_1_7_ne_paperPrinted`: $\rho(1, 7) = -3/64 \neq -1/128 = \rho_{\mathrm{printed}}(1, 7)$.
- `rho1D_eq`: proves the exact closed-form evaluation above for all $k, l \ge 1$.

---

### 2. Missing $2^d$ factor in the coefficient bound (Section 3, `main.tex:484`, and Eqs. (12)–(13) at `main.tex:485–495` of `arXiv:2212.05747v1`)

#### Note

In the proof of Theorem 2 (compiled Theorem 9, Section 3, `main.tex:484`,
`arXiv:2212.05747v1`), the manuscript deduces from Lemma 10 (`main.tex:352–363`) the bound
$$|\rho(\mathbf{k}, \mathbf{l})| \le \frac{1}{2^{\mu(\mathbf{k}) + \mu(\mathbf{l})}}$$
for $(\mathbf{k}, \mathbf{l}) \in \mathcal{E}_{i, i'}$, and substitutes it into Eqs. (12) and (13)
(`main.tex:485–495`) with leading prefactor $1 / 3^d$.

Because $\rho(k, k) = 2^{-2 a_1 + 1} = 2 \cdot 2^{-(\mu(k) + \mu(k))}$ whenever $k$ has at least
two nonzero binary digits (for example $k = 3$, where $\mu(3) = 2$ and $\rho(3, 3) = 1/8 > 1/16$),
the one-dimensional bound requires an extra factor of $2$, and the $d$-dimensional product
$\rho(\mathbf{k}, \mathbf{l}) = \prod_{j=1}^d \rho(k_j, l_j)$ exceeds
$2^{-(\mu(\mathbf{k}) + \mu(\mathbf{l}))}$ by the exact factor $2^d$ at
$\mathbf{k} = \mathbf{l} = (3, \dots, 3)$.

#### Formalized counterexamples and amended theorems

In `Papers/arxiv_2212_05747/WalshCoefficients.lean` and `Papers/arxiv_2212_05747/DyadicBlocks.lean`:

- `abs_rho1D_3_3_gt_paperBound`: $|\rho(3, 3)| = 1/8 > 1/16 = 2^{-(\mu(3) + \mu(3))}$.
- `rhoMulti_line484_counterexample`: for every $d \ge 1$ and $\mathbf{k} = (3, \dots, 3)$,
  $|\rho(\mathbf{k}, \mathbf{k})| = (1/8)^d > (1/16)^d = 2^{-(\mu(\mathbf{k}) + \mu(\mathbf{k}))}$.
- `abs_rho1D_le`: proves the sharp one-dimensional bound $|\rho(k, l)| \le 2 / 2^{\mu(k) + \mu(l)}$
  for all $k, l \in \mathbb{N}$.
- `abs_rhoMulti_le`: proves the sharp $d$-dimensional bound
  $|\rho(\mathbf{k}, \mathbf{l})| \le 2^d / 2^{\mu(\mathbf{k}) + \mu(\mathbf{l})}$ for all
  $\mathbf{k}, \mathbf{l} \in \mathbb{N}^d$.
- `seqPeriodicL2Discrepancy_sq_le_dualPairSum`: proves the amended Eq. (12) (`main.tex:485–487`)
  with the leading prefactor $2^d / 3^d$ in place of $1 / 3^d$. Since $2^d$ depends only on the
  dimension $d$, the asymptotic estimates in Theorems 1 and 2 (compiled Theorems 2 and 9) hold
  without modification.

## Source & Attribution

- **Title**: *Optimal periodic $L_2$-discrepancy and diaphony bounds for higher order digital sequences*
- **Author(s)**: Friedrich Pillichshammer
- **Copyright**: Copyright © 2022 Friedrich Pillichshammer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05747 (`arXiv:2212.05747`, version `arXiv:2212.05747v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
