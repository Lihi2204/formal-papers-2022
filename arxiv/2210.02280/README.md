# Formalization of *Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of **Minoru Wakimoto**, *Mock theta functions and indefinite modular forms II*, `arXiv:2210.02280v2` (`2022-10-05`), exported via `Papers/arxiv_2210_02280.lean` inside `namespace Papers.arxiv_2210_02280`.

Every definition, intermediate note, lemma, proposition, specialization, holomorphic/modular bridge, and Section 11 modular-form identity in `arXiv:2210.02280v2` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero external axioms** and **zero assumed conjecture hypotheses**.

## Formalization Notes

The notes below record missing hypotheses and typographical sign, argument, and summation-index slips identified in the compiled preprint **Minoru Wakimoto, *Mock theta functions and indefinite modular forms II*, `arXiv:2210.02280v2` (`2022-10-05`)**, together with the exact repairs implemented in `Papers/arxiv_2210_02280/` and machine-checked counterexamples to the literal printed statements in `Papers/arxiv_2210_02280/Errata.lean` and `Papers/arxiv_2210_02280/Errata2.lean`.

Every counterexample below is proved on the exact canonical complex/modular carriers of the formalization (`thetaPlus`, `thetaMinus`, `phi1`, `phiAst`, `zwegersQ`, `zwegersR`, `phiAdd`, `phiTildeAst`, `g1_k`, `g2_k`, `g_j`, `ModularForm.eta`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Summary Table

| # | Paper Location (`arXiv:2210.02280v2`) | Issue | Repaired Declaration(s) | Counterexample Declaration(s) |
|---|---|---|---|---|
| 1 | Lemma 2.3 (lines 295–332) | On the `(-)` branch, $\Phi_2^{(-)[m,s]}$ acquires a $(-1)^p$ sign factor under $z_2 \mapsto z_2 + p\tau$ while $\Phi_1^{(-)[m,s]}$ does not, so the printed `(-)` identity requires `Even p` (automatic when $m \in \frac12\mathbb{N}_{\mathrm{odd}}$ and $mp \in \mathbb{Z}$, failing for integer $m$ and odd $p$) | `phiAst_neg_add_tau_mul_nonneg`, `phiAst_neg_add_tau_mul_neg` | `errata_lemma_2_3_counterexample` |
| 2 | Lemma 4.1 (line 1172) | Leading right-hand term printed with $(\tau, 0)$ instead of $(\tau, z)$ | `lemma_4_1` | `errata_lemma_4_1_counterexample` |
| 3a | Lemma 4.2 (line 1564) | Leading right-hand term printed with $(\tau, 0)$ instead of $(\tau, z)$ | `lemma_4_2` | `errata_lemma_4_2_z_arg_counterexample` |
| 3b | Lemma 4.2 (line 1558) | Second elliptic argument on the left-hand side printed with $+p\tau$ instead of $-p\tau$ | `lemma_4_2` | `errata_lemma_4_2_sign_counterexample` |
| 4 | Lemma 5.1(2) (lines 1933–1947), Lemma 5.2(1)–(2) (lines 1962–1973), Proposition 5.1 (lines 2034–2058) | Missing $a \ge 0$ hypothesis ($a \in \frac12\mathbb{Z}_{\ge 0}$) for finite sums over $0 \le k \le 2a$ and $1 \le k \le 2a$ | `lemma_5_1_part2`, `lemma_5_2_part1`, `lemma_5_2_part2`, `prop_5_1` | `errata_lemma_5_1_part2_counterexample`, `errata_lemma_5_2_part1_counterexample`, `errata_lemma_5_2_part2_counterexample`, `errata_prop_5_1_counterexample` |
| 5 | Lemma 6.1 (line 2341) & Lemma 6.2 (line 2768) | Stated for $p \in \mathbb{Z}$, but both the proof (applying Proposition 5.1 with $a = p + \frac12$ and Lemma 2.2) and the finite sums over $-p \le r \le p$ and $0 \le r \le p - 1$ require $p \in \mathbb{Z}_{\ge 0}$ | `lemma_6_1`, `lemma_6_2` | `errata_lemma_6_1_counterexample`, `errata_lemma_6_2_counterexample` |
| 6 | Proposition 7.1(1) & (2) (lines 3194 & 3268) | Leading right-hand terms printed with $(\tau, 0)$ instead of $(\tau, z)$ (inherited from Lemmas 4.1–4.2), whereas Section 8.2 restores $(\tau, z)$ in $\Upsilon^{(i)[m,p]\,\ast}(\tau, z)$ | `prop_7_1_part1`, `prop_7_1_part2` | `errata_prop_7_1_part1_counterexample`, `errata_prop_7_1_part2_counterexample` |
| 7 | Proposition 9.3(1)(i) (line 4819) & Proposition 10.1(1)(i) (line 5483) | Inside $\sum_{p'=0}^{2m}$, the $k = 0$ boundary term is printed with outer index $p$ ($g_0^{(1)[m,p]\,\ast}(\tau)$ and $g_0^{[m,p]\,\ast}(\tau)$) instead of summation index $p'$ | `prop_9_3_part1_i`, `prop_10_1_part1_i` | `errata_prop_9_3_part1_i_counterexample`, `errata_prop_10_1_part1_i_counterexample` |
| 8 | Proposition 9.4(1)(iii) & (2)(iii) (lines 5344 & 5424) | Trailing sum over $r \in \mathbb{Z}$ printed with inclusive bounds $-p \le r \le p$ instead of strict bounds $-p < r < p$ (miscopied from Proposition 7.1 in Section 9.3 and contradicting Section 11 at $m = 1, p = 1$) | `prop_9_4_part1_iii`, `prop_9_4_part2_iii` | `errata_prop_9_4_part1_iii_counterexample`, `errata_prop_9_4_part2_iii_counterexample` |

---

### Detailed Analysis

#### Item 1: Missing `Even p` hypothesis on the `(-)` branch of Lemma 2.3 (`arXiv:2210.02280v2`)

- **Location**: Section 2, Lemma 2.3 (`main.tex` lines 295–332).
- **Printed statement**: For both `(±)` branches ($m \in \frac12\mathbb{N}_+$, $s \in \frac12\mathbb{Z}$, $p \in \mathbb{Z}$ with $mp \in \mathbb{Z}$),
  - for $p \ge 0$:
    $$\Phi^{(\pm)[m,s]\,\ast}(\tau, z_1, z_2 + p\tau, 0) = e^{-2\pi i m p z_1}\Phi^{(\pm)[m,s]\,\ast}(\tau, z_1, z_2, 0) - e^{-2\pi i m p z_1}\sum_{k=0}^{mp-1} e^{\pi i (s+k)(z_1-z_2)} q^{-\frac{(s+k)^2}{4m}} \big[\theta_{s+k,m}^{(\pm)} + \theta_{-(s+k),m}^{(\pm)}\big](\tau, z_1+z_2),$$
  - and analogously for $p < 0$.
- **Note**: Under $z_2 \mapsto z_2 + p\tau$ with $mp \in \mathbb{Z}$, $\Phi_1^{(-)[m,s]}(\tau, z_1, z_2 + p\tau, 0) = e^{-2\pi i m p z_1}\Phi_1^{(-)[m, s+mp]}(\tau, z_1, z_2, 0)$ (`phi1_add_tau_mul`) carries no $(-1)^p$ factor, whereas $\Phi_2^{(-)[m,s]}(\tau, z_1, z_2 + p\tau, 0) = (-1)^p e^{-2\pi i m p z_1}\Phi_2^{(-)[m, s+mp]}(\tau, z_1, z_2, 0)$ (`phi2_add_tau_mul`) acquires $(-1)^p$ from shifting the $\vartheta_{11}$ denominator by $p\tau$, and neither piece introduces $(-1)^k$ inside the $\theta_{s+k,m}^{(-)}$ residue sum. Consequently, $\Phi_1^{(-)} + \Phi_2^{(-)}$ recombines into $\Phi^{(-)[m,s]\,\ast}$ on the right-hand side when $p$ is even (which holds automatically when $m \in \frac12\mathbb{N}_{\mathrm{odd}}$ and $mp \in \mathbb{Z}$, but fails for integer $m$ and odd $p$). Note that Sections 3–11 of `arXiv:2210.02280v2` exclusively use the `(+)` branch $\Phi^{[m,0]\,\ast} = \Phi^{(+)[m,0]\,\ast}$, where the printed formula holds for all $p \in \mathbb{Z}$ with $mp \in \mathbb{Z}$.
- **Formalization**: On the `(+)` branch, `phiAst_pos_add_tau_mul_nonneg` and `phiAst_pos_add_tau_mul_neg` (`MockThetaShifts.lean`) prove the printed formula for all $m > 0$, $s \in \mathbb{R}$, and $p \in \mathbb{Z}$ with $mp \in \mathbb{Z}$. On the `(-)` branch, `phiAst_neg_add_tau_mul_nonneg` and `phiAst_neg_add_tau_mul_neg` (`MockThetaShifts.lean`) add the hypothesis `(hpe : Even p)` with the printed right-hand side unchanged.
- **Counterexample**: `errata_lemma_2_3_counterexample` (`Errata.lean`) specializes the `(-)` branch to $m = 1, s = 0, p = 1, \tau = i, z_1 = \frac14, z_2 = \frac14$ (off the lattice $\mathbb{Z}i + \mathbb{Z}$). At this point the printed identity forces $\Phi_1^{(-)[1,1]}(i, \frac14, \frac14, 0) - \Phi_2^{(-)[1,1]}(i, \frac14, \frac14, 0) = \Phi_1^{(-)[1,1]}(i, \frac14, \frac14, 0) + \Phi_2^{(-)[1,1]}(i, \frac14, \frac14, 0)$, contradicting $\Phi_2^{(-)[1,1]}(i, \frac14, \frac14, 0) = \Phi_1^{(-)[1,1]}(i, -\frac14, -\frac14, 0) \neq 0$.

---

#### Item 2: Argument $(\tau, 0)$ vs. $(\tau, z)$ in Lemma 4.1 (`arXiv:2210.02280v2`)

- **Location**: Section 4.1, Lemma 4.1 (`main.tex` line 1172).
- **Printed statement**: The first term on the right-hand side of Lemma 4.1 is printed as
  $$q^{\frac{m}{4}(2p+1)^2} \frac{\eta(\tau)^3}{\theta_{0,\frac12}(\tau, z)} \cdot \big[\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}\big](\tau, 0).$$
- **Note**: In the proof of Lemma 4.1 (`main.tex` lines 1228–1265), Proposition 3.2 is specialized at $z_1 = \frac{z}{2} + \frac{\tau}{2} - \frac12 + p\tau$ and $z_2 = \frac{z}{2} - \frac{\tau}{2} + \frac12 - p\tau$, where $z_1 + z_2 = z$ (not $0$), and Note 2.2(1) evaluates the shifted theta factor as $\big[\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}\big](\tau, z)$. Moreover, Section 8.2 (`main.tex` line 4131) defines $\Upsilon^{(1)[m,p]\,\ast}(\tau, z) = \frac{\eta(\tau)^3}{\theta_{0,\frac12}(\tau, z)}\big[\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}\big](\tau, z)$ from this leading term with $(\tau, z)$ restored.
- **Formalization**: `lemma_4_1` (`MockThetaSpecializations.lean`) uses $(\tau, z)$: `(thetaPlus p ((m : ℝ) + 1 / 2) τ z + thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z)`.
- **Counterexample**: `errata_lemma_4_1_counterexample` (`Errata.lean`) evaluates at $m = 1, p = 0, \tau = i, z = \frac12$, where $\theta_{0,\frac12}(i, \frac12) \neq 0$, $\eta(i)^3 \neq 0$, and $\theta_{0,\frac32}(i, \frac12) \neq \theta_{0,\frac32}(i, 0)$.

---

#### Item 3: Two typographical slips in Lemma 4.2 (`arXiv:2210.02280v2`)

- **Location**: Section 4.2, Lemma 4.2 (`main.tex` lines 1558 and 1564).
- **Printed statement**:
  $$\theta_{2mp+m+\frac12, m+\frac12}^{(-)}(\tau, 0)\,\Phi^{[m,0]\,\ast}\Big(\tau, \frac{z}{2} + \frac{\tau}{2} + p\tau, \frac{z}{2} - \frac{\tau}{2} + p\tau, 0\Big) = (-1)^p q^{\frac{m}{4}(2p+1)^2}\frac{\eta(\tau)^3}{\theta_{0,\frac12}^{(-)}(\tau, z)} \cdot \big[\theta_{p, m+\frac12}^{(-)} + \theta_{-p, m+\frac12}^{(-)}\big](\tau, 0) - \cdots$$
- **Discrepancies**:
  1. **(3a, line 1564)**: Just as in Lemma 4.1, the leading theta factor on the right-hand side is evaluated at $(\tau, z)$, not $(\tau, 0)$ (confirmed by the proof in Section 4.2 and by $\Upsilon^{(2)[m,p]\,\ast}(\tau, z)$ in Section 8.2, `main.tex` line 4139).
  2. **(3b, line 1558)**: The subsection title specifies $z_1 - z_2 = (1 + 2p)\tau$, and the proof (`main.tex` line 1619) sets $z_1 = \frac{z}{2} + (p + \frac12)\tau$ and $z_2 = \frac{z}{2} - (p + \frac12)\tau = \frac{z}{2} - \frac{\tau}{2} - p\tau$ so that $z_1 + z_2 = z$ and $z_1 - z_2 = (2p + 1)\tau$. In line 1558, the second argument of $\Phi^{[m,0]\,\ast}$ is printed with $+p\tau$ instead of $-p\tau$.
- **Formalization**: `lemma_4_2` (`MockThetaSpecializations.lean`) uses $z_2 = \frac{z}{2} - \frac{\tau}{2} - p\tau$ on the left-hand side and $(\tau, z)$ in $\theta_{p, m+\frac12}^{(-)} + \theta_{-p, m+\frac12}^{(-)}$ on the right-hand side.
- **Counterexamples** (`Errata.lean`):
  - `errata_lemma_4_2_z_arg_counterexample` isolates **(3a)** at $m = 1, p = 0, \tau = i, z = \frac12$ (where $+p\tau = -p\tau = 0$, so the left-hand side is unaffected by **(3b)**).
  - `errata_lemma_4_2_sign_counterexample` isolates **(3b)** at $m = 1, p = -1, \tau = i, z = 0$ (where $(\tau, z) = (\tau, 0)$, so the right-hand side is unaffected by **(3a)**, $\theta_{0,\frac12}^{(-)}(i, 0) > 0$, $\theta_{-\frac12, \frac32}^{(-)}(i, 0) \neq 0$, and $\Phi^{[1,0]\,\ast}(i, -\frac{i}{2}, \frac{i}{2}, 0) \neq \Phi^{[1,0]\,\ast}(i, -\frac{i}{2}, -\frac{3i}{2}, 0)$).

---

#### Item 4: Missing $a \ge 0$ hypotheses in Section 5 (`arXiv:2210.02280v2`)

- **Location**: Section 5, Lemma 5.1(2) (lines 1924 & 1933–1947), Lemma 5.2(1)–(2) (lines 1962–1973), and Proposition 5.1 (lines 2034–2058).
- **Printed statements**: Lemma 5.1 assumes only $a, b \in \mathbb{R}$ with $2a \in \mathbb{Z}$ and $4mb \in \mathbb{Z}$, while Lemma 5.2 and Proposition 5.1 assume $a, b \in \frac12\mathbb{Z}$, and all four formulas express the result via standard finite sums $\sum_{0 \le k \le 2a}$ and $\sum_{1 \le k \le 2a}$.
- **Note**: In `W2022c` (cited in the proof of Lemma 5.1(2) as `(4.6b)`), the difference $\operatorname{sgn}(n + \frac12) - \operatorname{sgn}(n - a + \frac{j}{2m})$ has support on $0 \le n \le 2a$ only when $a \ge 0$; for $a < 0$, standard indexing $\sum_{0 \le k \le 2a}$ is empty ($= 0$), whereas $Q_{j,m}(\tau, a\tau + b)$, $R_{j,m}(\tau, a\tau + b)$, and $\Phi_{\rm add}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ are nonzero. (Indeed, Lemma 5.3 immediately afterward specializes Proposition 5.1 to $a = \frac12 > 0$, and Lemmas 6.1–6.2 apply it to $a = p + \frac12$ for $p \ge 0$.)
- **Formalization**: Parameterized $2a = K$ with $K : \mathbb{N}$ (i.e., $a = K / 2 \ge 0$) in `lemma_5_1_part2`, `lemma_5_2_part1`, `lemma_5_2_part2`, and `prop_5_1` (`ZwegersR.lean`), while keeping $2a \in \mathbb{Z}$ unrestricted in `lemma_5_1_part1` (which holds for all $a \in \frac12\mathbb{Z}$).
- **Counterexamples** (`Errata2.lean`):
  - `errata_lemma_5_1_part2_counterexample`: at $m = 1, j = 0, a = -1, b = 0, \tau = i$, the printed sums over $0 \le k \le -2$ vanish, while $2 Q_{0,1}(i, -i) = -2 e^{-2\pi} \neq 0$.
  - `errata_lemma_5_2_part1_counterexample`: at $m = 1, j = 1, a = -\frac12, b = 0, \tau = i$, the printed sum over $1 \le k \le -1$ vanishes, while $2 R_{1,1}(i, -\frac{i}{2}) = -2 R_{1,1}(i, \frac{i}{2}) = -2 e^{-\pi/2} \neq 0$.
  - `errata_lemma_5_2_part2_counterexample`: at $m = 1, a = -1, b = 0, \tau = i$, the printed sum over $0 \le k \le -2$ vanishes, while $R_{0,1}(i, -i) = Q_{0,1}(i, -i) = -e^{-2\pi} \neq 0$.
  - `errata_prop_5_1_counterexample`: at $m = 1, a = -\frac12, b = 0, \tau = i, z_1 = -\frac{i}{2}, z_2 = \frac{i}{2}$, both printed sums vanish, while $\Phi_{\rm add}^{[1,0]\,\ast}(i, -\frac{i}{2}, \frac{i}{2}, 0) = e^{-\pi/2}\theta_{1,1}(i, 0) > 0$.

---

#### Item 5: Missing $p \ge 0$ hypotheses in Lemmas 6.1 and 6.2 (`arXiv:2210.02280v2`)

- **Location**: Section 6, Lemma 6.1 (line 2341) and Lemma 6.2 (line 2768).
- **Printed statements**: Both lemmas state "For $m \in \mathbb{N}$ and $p \in \mathbb{Z}$" (where Wakimoto writes $\mathbb{N} = \mathbb{Z}_{\ge 1}$), with right-hand finite sums over $-p \le r \le p$ and $0 \le r \le p - 1$.
- **Note**: Both proofs (`main.tex` lines 2394–2456 and 2824–2850) invoke Lemma 2.2 (which explicitly requires $p \in \mathbb{Z}_{\ge 0}$) and Proposition 5.1 with $a = p + \frac12$ (which requires $a \ge 0$, i.e., $p \ge 0$ for integer $p$). Downstream, Proposition 7.1 (`main.tex` line 3182) already restricts to $p \in \mathbb{Z}_{\ge 0}$. For $p \le -1$, all printed finite sums on the right-hand side of Lemmas 6.1 and 6.2 are empty, so the printed identities do not hold.
- **Formalization**: Stated `lemma_6_1` and `lemma_6_2` (`MockThetaZwegersShift.lean`) for `p : ℕ` ($p \in \mathbb{Z}_{\ge 0}$), along with the explicit non-vanishing condition $\theta_{0,\frac12}(\tau, z) \neq 0$ (resp. $\theta_{0,\frac12}^{(-)}(\tau, z) \neq 0$) ensuring the elliptic arguments lie off the lattice $\mathbb{Z}\tau + \mathbb{Z}$.
- **Counterexamples** (`Errata2.lean`):
  - `errata_lemma_6_1_counterexample`: at $m = 1, p = -1, \tau = i, z = 0$, the printed right-hand side equals $0$ (all finite sums are empty and $\widetilde{\Phi}^{[1,0]\,\ast}(i, \frac{i-1}{2}, \frac{-i+1}{2}, 0) = 0$ by the $S$-transformation at $\tau = i$ and $1$-periodicity), whereas $\Phi^{[1,0]\,\ast}(i, -\frac{i+1}{2}, \frac{i+1}{2}, 0) = e^{-\pi/2}\theta_{1,1}(i, 0) > 0$.
  - `errata_lemma_6_2_counterexample`: at $m = 1, p = -1, \tau = i, z = 0$, the printed right-hand side equals $0$ ($\widetilde{\Phi}^{[1,0]\,\ast}(i, \frac{i}{2}, -\frac{i}{2}, 0) = 0$), whereas $\Phi^{[1,0]\,\ast}(i, -\frac{i}{2}, \frac{i}{2}, 0) = -e^{-\pi/2}\theta_{1,1}(i, 0) < 0$.

---

#### Item 6: Argument $(\tau, 0)$ vs. $(\tau, z)$ in Proposition 7.1(1)–(2) (`arXiv:2210.02280v2`)

- **Location**: Section 7, Proposition 7.1 (`main.tex` lines 3194 and 3268).
- **Printed statements**:
  - Part 1) begins with $\frac{\eta(\tau)^3}{\theta_{0,\frac12}(\tau, z)} \cdot \big[\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}\big](\tau, 0) - \cdots$.
  - Part 2) begins with $(-1)^p \frac{\eta(\tau)^3}{\theta_{0,\frac12}^{(-)}(\tau, z)} \cdot \big[\theta_{p, m+\frac12}^{(-)} + \theta_{-p, m+\frac12}^{(-)}\big](\tau, 0) - \cdots$.
- **Note**: Proposition 7.1 is obtained directly by substituting Lemmas 6.1–6.2 into Lemmas 4.1–4.2, inheriting the $(\tau, 0)$ typo of Items 2 and 3a. Section 8.2 (`main.tex` lines 4125–4140) defines $\Upsilon^{(i)[m,p]\,\ast}(\tau, z)$ with $(\tau, z)$ restored in $\big[\theta_{p, m+\frac12}^{(\pm)} + \theta_{-p, m+\frac12}^{(\pm)}\big](\tau, z)$, and Section 9.1 (`main.tex` line 4414) sets $G^{(i)[m,p]\,\ast}(\tau, z) := \Xi^{(i)[m,p]\,\ast}(\tau, z) - \Upsilon^{(i)[m,p]\,\ast}(\tau, z)$ equal to the remaining theta combination of Proposition 7.1.
- **Formalization**: `prop_7_1_part1` and `prop_7_1_part2` (`MockThetaProp71.lean`) use $(\tau, z)$ in the leading theta factors.
- **Counterexamples** (`Errata2.lean`): `errata_prop_7_1_part1_counterexample` and `errata_prop_7_1_part2_counterexample` evaluate at $m = 1, p = 0, \tau = i, z = \frac12$.

---

#### Item 7: Typographical $p$ vs. $p'$ in Propositions 9.3(1)(i) and 10.1(1)(i) (`arXiv:2210.02280v2`)

- **Location**: Section 9.2, Proposition 9.3(1)(i) (`main.tex` line 4819) and Section 10, Proposition 10.1(1)(i) (`main.tex` line 5483).
- **Printed statements**: For $0 < j < m$,
  $$g_j^{(1)[m,p]\,\ast}\Big(-\frac{1}{\tau}\Big) = \frac{-i\tau}{\sqrt{m(m+\frac12)}}\sum_{p'=0}^{2m}\sum_{0 < k < m} e^{\frac{2\pi i}{2m+1}p p'}\cos\frac{\pi j k}{m}\,g_k^{(1)[m,p']\,\ast}(\tau) + \frac{-i\tau}{\sqrt{m(m+\frac12)}}\sum_{p'=0}^{2m} e^{\frac{2\pi i}{2m+1}p p'}\Big\{g_0^{(1)[m,p]\,\ast}(\tau) + (-1)^j g_m^{(1)[m,p']\,\ast}(\tau)\Big\},$$
  and identically for $g_j^{[m,p]\,\ast}(-1/\tau)$ in Proposition 10.1(1)(i) with $g_0^{[m,p]\,\ast}(\tau)$ instead of $g_0^{[m,p']\,\ast}(\tau)$.
- **Note**: In the proof of Proposition 9.3 (`main.tex` lines 4916–4942, and inverted at lines 5015–5028), expanding $G^{(1)[m,p']\,\ast}(\tau, z)$ inside $\sum_{p'=0}^{2m}$ yields $g_0^{(1)[m,p']\,\ast}(\tau)$ (written with $p'$ in parts 1(ii) and 1(iii) at lines 4835 and 4852, and throughout the proof at lines 4923 and 5027). Writing $p$ instead of $p'$ in the statement breaks the $S^2 = \mathrm{id}$ involution for every $m \ge 2$.
- **Formalization**: `prop_9_3_part1_i` (`IndefiniteModular.lean`) and `prop_10_1_part1_i` (`IndefiniteComponentsS10.lean`) use `g1_k m p' 0 τ` and `g_j m p' 0 τ`.
- **Counterexamples** (`Errata2.lean`): `errata_prop_9_3_part1_i_counterexample` and `errata_prop_10_1_part1_i_counterexample` evaluate at $m = 2, p = 0, j = 1, \tau = i$. Combining the true $S$-transformations for $j = 0, 1, 2$ at $p = 0, \tau = i$ gives $2\sum_{p'=0}^4 g_0^{(1)[2,p']\,\ast}(i) = \sqrt{5}\big(g_0^{(1)[2,0]\,\ast}(i) + g_1^{(1)[2,0]\,\ast}(i) + g_2^{(1)[2,0]\,\ast}(i)\big)$, whereas the printed formula forces $\sum_{p'=0}^4 g_0^{(1)[2,p']\,\ast}(i) = 5 g_0^{(1)[2,0]\,\ast}(i)$, contradicting the explicit $q$-series norm bound $\|g_1^{(1)[2,0]\,\ast}(i)\| + \|g_2^{(1)[2,0]\,\ast}(i)\| < 2\|g_0^{(1)[2,0]\,\ast}(i)\|$.

---

#### Item 8: Inclusive $-p \le r \le p$ vs. strict $-p < r < p$ in Proposition 9.4 (`arXiv:2210.02280v2`)

- **Location**: Section 9.3, Proposition 9.4(1)(iii) and (2)(iii) (`main.tex` lines 5344 and 5424).
- **Printed statements**: Both formulas for $2 g_m^{(i)[m,p]\,\ast}(\tau)$ ($i = 1, 2$) print the trailing finite sum as
  $$\sum_{\substack{r \in \mathbb{Z} \\ -p \le r \le p}} q^{-m r^2}$$
  (and line 5334 writes $0 < r \le j$ for $\frac12\mathbb{Z}_{\mathrm{odd}}$, which is equivalent to $0 \le r \le j$ on positive odd half-integers since there is no odd half-integer in $(0, \frac12)$, whereas line 5414 writes $0 \le r \le j$).
- **Note**: $g_m^{(i)[m,p]\,\ast}(\tau)$ is defined in Eq. `(9.1d)` (`main.tex` lines 4423–4442) as the coefficient of $2\theta_{m,m}(\tau, z)$ in $G^{(i)[m,p]\,\ast}(\tau, z)$. In Proposition 7.1 (`main.tex` lines 3253 and 3327), the $\theta_{m,m}(\tau, z)$ sum has strict bounds $-p < r < p$ (`Finset.Ioo (-p) p`), whereas Section 9.3 miscopies the range as $-p \le r \le p$ at lines 5190 and 5252 and consequently in Proposition 9.4 at lines 5344 and 5424. Indeed, in Section 11 (`main.tex` lines 5578 and 5628), Wakimoto specializes $2 g_1^{[1,p]\,\ast}(\tau)$ at $m = 1$ with strict bounds $-(p-1) \le r \le p-1$ ($-p < r < p$): at $p = 1$, only $r = 0$ contributes $+\theta_{\frac72,\frac32}^{(-)}(\tau, 0)$, without $r = \pm 1$ terms.
- **Formalization**: `prop_9_4_part1_iii` and `prop_9_4_part2_iii` (`IndefiniteComponentsS10.lean`) sum over `Finset.Ioo (-(p : ℤ)) p` ($-p < r < p$).
- **Counterexamples** (`Errata2.lean`): `errata_prop_9_4_part1_iii_counterexample` and `errata_prop_9_4_part2_iii_counterexample` evaluate at $m = 1, p = 1, \tau = i$, where the extra $r = \pm 1$ terms contribute $\pm 2 e^{-2\pi}\theta_{\frac72,\frac32}^{(-)}(i, 0) \neq 0$.

## Source & Attribution

- **Title**: *Mock theta functions and indefinite modular forms II*
- **Author(s)**: Minoru Wakimoto
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.02280 (`arXiv:2210.02280`, `arXiv:2210.02280v2`); arXiv math.NT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Architecture

Wakimoto (`arXiv:2210.02280v2`) studies higher-level Appell–Lerch / mock-theta series $\Phi^{[m,s]\,\ast}(\tau, z_1, z_2, t)$ and Zwegers's real-analytic completion $\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0) = \Phi^{[m,0]\,\ast}(\tau, z_1, z_2, 0) + \Phi_{\mathrm{add}}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$, constructs holomorphic indefinite theta series $g_j^{[m,p]\,\ast}(\tau)$ ($0 \le p \le 2m$, $0 \le j \le m$) of weight $1$ transforming under $\mathrm{SL}(2, \mathbb{Z})$ via explicit unitary matrices, and in Section 11 proves four infinite-product / indefinite-theta modular identities at $m = 1$ (Proposition 11.1) by comparing $\mathrm{SL}(2, \mathbb{Z})$ representations and cusp limits as $\mathrm{Im}\,\tau \to +\infty$.

The formalization is organized into **32 leaf modules** in `Papers/arxiv_2210_02280/` (re-exported by `Papers/arxiv_2210_02280.lean`):

1. **Theta functions, Jacobi's derivative identity, modular laws, and cusp asymptotics**:
   - `ThetaFunctions.lean`: $\theta_{j,m}^{(\pm)}(\tau, z)$ (`thetaPlus`, `thetaMinus`), $\vartheta_{11}(\tau, z)$ (`vartheta11`), bridge to `jacobiTheta₂`, holomorphicity, elliptic quasi-periodicity, and lattice zero locus of $\vartheta_{11}$.
   - `ThetaDerivative.lean`: Jacobi's triple-product derivative $\vartheta_{11}'(\tau, 0) = -2\pi\,\eta(\tau)^3$ (`deriv_vartheta11_zero`) and shifted-theta identities **Notes 2.1, 2.2, and 2.3**.
   - `ThetaModular.lean`: Poisson / `jacobiTheta₂` modular $S$- and $T$-transformations **Notes 8.1 and 9.1**.
   - `ThetaCuspFourier.lean`: Cusp limits (`atImInfty`) for $\theta_{j,3}(\tau, 0)/\eta(\tau)$ and Fourier/theta linear independence (`eq_zero_of_sum_thetaPlus_symm_eq_zero`).
2. **Mock theta functions $\Phi^{(\pm)[m,s]\,\ast}$ and explicit residue-class formulas (Sections 2–4)**:
   - `MockThetaPhi.lean`: Appell–Lerch series $\Phi_1^{(\pm)[m,s]}$, $\Phi_2^{(\pm)[m,s]}$, $\Phi^{(\pm)[m,s]\,\ast}$ (`phi1`, `phi2`, `phiAst`), locally uniform convergence, and meromorphicity off $\mathbb{Z}\tau + \mathbb{Z}$.
   - `MockThetaShifts.lean`: Elliptic shift identities **Lemmas 2.1, 2.2, and 2.3** (plus `W2022b` Lemmas 2.1 & 2.5).
   - `MockThetaEta.lean` & `MockThetaW2022d.lean`: Self-contained proofs of the cited series identities from Wakimoto's companion papers (`W2022e` Lemma 2.1 and `W2022d` Proposition 3.1 / Equation `(3.2)`).
   - `MockThetaProp31.lean` & `MockThetaFormula.lean`: **Proposition 3.1**, **Note 3.1**, and **Proposition 3.2**.
   - `MockThetaSpecializations.lean`: Specializations at $z_1 - z_2 = (2p+1)\tau - 1$ and $z_1 - z_2 = (2p+1)\tau$ (**Lemmas 4.1 and 4.2**).
3. **Zwegers's $R_{j,m}$, correction $\Phi_{\mathrm{add}}^{[m,0]\,\ast}$, and completion $\widetilde{\Phi}^{[m,0]\,\ast}$ (Sections 5–8)**:
   - `ZwegersR.lean`: Error-function integral $E(z)$ (`zwegersE`), $P_{j,m}, Q_{j,m}, R_{j,m}$, $\Phi_{\mathrm{add}}^{[m,0]\,\ast}$ (`phiAdd`), **Lemmas 5.1, 5.2, 5.3**, and **Proposition 5.1**.
   - `MockThetaZwegersShift.lean` & `MockThetaProp71.lean`: $\widetilde{\Phi}^{[m,0]\,\ast}$ (`phiTildeAst`), **Lemmas 6.1 and 6.2**, and **Proposition 7.1**.
   - `ZwegersCompletionShifts.lean`, `ZwegersCompletionWirtinger.lean`, `ZwegersCompletionHolo.lean`, `ZwegersCompletionPoles.lean`, `ZwegersCompletion.lean`: Full analytic proof of Zwegers's $S$-transformation $\widetilde{\Phi}^{[m,0]\,\ast}(-1/\tau, z_1/\tau, z_2/\tau, 0) = \tau e^{2\pi i m z_1 z_2/\tau}\widetilde{\Phi}^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ (`phiTildeAst_S_transform`) via Wirtinger $\bar\partial$-cancellation (`TauCeti.Real.hasDerivAt_erf` and `thetaPlus_S_transform_int`, with Gaussian tail bounds from `TauCeti.Real.erfc_le_komatsu`), lattice pole cancellation, Riemann's removable singularity theorem, Liouville's theorem, and the identity theorem.
   - `IndefiniteComponents.lean`: $\widetilde{\psi}^{(i)[m]\,\ast}$, $\Xi^{(i)[m,p]\,\ast}$, $\Upsilon^{(i)[m,p]\,\ast}$, and **Lemmas 8.1, 8.2, and 8.3**.
4. **Indefinite modular forms $g_k^{(i)[m,p]\,\ast}(\tau)$ and $g_j^{[m,p]\,\ast}(\tau)$ (Sections 9–10)**:
   - `IndefiniteCoefficients.lean` & `IndefiniteThetaDecomp.lean`: $G^{(i)[m,p]\,\ast}$, $g_k^{(i)[m,p]\,\ast}$ (`g1_k`, `g2_k`), theta-basis decompositions (Eq. `(9.1d)`), and **Propositions 9.1 and 9.2**.
   - `IndefiniteModularHolo.lean`, `IndefiniteModular.lean`, `IndefiniteComponentsS10.lean`: Holomorphicity on $\mathbb{H}$, **Lemma 9.1**, **Proposition 9.3**, **Proposition 9.4**, unified $g_j^{[m,p]\,\ast}(\tau)$ (`g_j`), **Equation `(10.1)`**, and **Proposition 10.1**.
5. **The case $m = 1$ and finite-dimensional $\mathrm{SL}(2, \mathbb{Z})$ vanishing (Section 11)**:
   - `UnitaryModularZero.lean`: General vanishing theorem on `UpperHalfPlane` (`ℍ`) for tuples of holomorphic weight-$k$ forms transforming under $\mathrm{SL}(2, \mathbb{Z})$ with a positive-definite weighted norm invariant and vanishing cusp limit (`eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero`), specialized to Wakimoto's $4 \times 4$ matrix (`eq_zero_of_wakimotoM1_tendsto_zero`, `eq_of_wakimotoM1_pair`), plus non-vacuity witnesses via `Delta`.
   - `ExampleM1Shifts.lean`, `ExampleM1CuspBase.lean`, `ExampleM1Cusp.lean`, `ExampleM1.lean`: Equations `(11.2a)`–`(11.2b)`, **Notes 11.1 and 11.2**, $f_0,\dots,f_3$ (`fM1`), $h_0,\dots,h_3$ (`hM1`), **Lemmas 11.1 and 11.2** (including all cusp limits as $\mathrm{Im}\,\tau \to +\infty$), $f_j = h_j$ (`fM1_eq_hM1`), and **Proposition 11.1(i)–(iv)**.
6. **Formalization notes counterexamples**:
   - `Errata.lean` & `Errata2.lean`: Machine-checked counterexamples on canonical carriers for all 8 formalization notes items documented in `## Formalization Notes`.

## Canonical Shared Carriers

| Mathematical Object | Canonical Upstream Carrier | Source Library |
|---|---|---|
| Upper half-plane $\mathbb{H}$ and cusp filter $\mathrm{Im}\,\tau \to +\infty$ | `UpperHalfPlane` (`ℍ`), `UpperHalfPlane.atImInfty` | `Mathlib` |
| Modular group $\mathrm{SL}(2, \mathbb{Z})$ and generators $S, T$ | `SL(2, ℤ)`, `ModularGroup.S`, `ModularGroup.T` | `Mathlib` |
| Dedekind eta function $\eta(\tau)$ | `ModularForm.eta` | `Mathlib` / `TauCeti` |
| Jacobi theta function $\vartheta_3(z, \tau)$ & simple zeros | `jacobiTheta₂`, `jacobiTheta₂'` | `Mathlib` / `PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero` |
| Period pair & elliptic lattice $\mathbb{Z}\tau + \mathbb{Z}$ | `UpperHalfPlane.periodPair`, `PeriodPair.lattice` | `TauCeti` |
| Error function & Komatsu Gaussian tail bound | `TauCeti.Real.erf`, `TauCeti.Real.erfc`, `TauCeti.Real.erfc_le_komatsu` | `TauCeti` / `PaperLib.Analysis.SpecialFunctions.Mehler` |

## Complete Paper-to-Lean Fidelity Table

| Paper Item (`arXiv:2210.02280v2`) | Lean Declaration(s) | Module | Kind | Axiom Profile | Fidelity Status | Notes |
|---|---|---|---|---|---|---|
| §1 Theta defs (`main.tex` lines 75–92) | `thetaPlus`, `thetaMinus`, `vartheta11` | `ThetaFunctions.lean` | `def` | Standard Lean axioms | Exact | Linked to `jacobiTheta₂` via `thetaPlus_eq_mul_jacobiTheta₂`, `vartheta11_eq_mul_jacobiTheta₂` |
| §1 Eq. `(1.1)` | `phi1`, `phi2`, `phiAst` | `MockThetaPhi.lean` | `def` | Standard Lean axioms | Exact | Full $(\pm)[m,s]$ Appell–Lerch series with $t$-parameter |
| Lemma 2.1 | `phiAst_shift_z_tau` | `MockThetaShifts.lean` | `theorem` | Standard Lean axioms | Exact | Proved for both $\varepsilon \in \{1, -1\}$ |
| Lemma 2.2 | `phiAst_pos_shift_z_tau_nat`, `phiAst_neg_shift_z_tau_nat` | `MockThetaShifts.lean` | `theorem` | Standard Lean axioms | Exact | Proved for $m = M/2$ ($M \in \mathbb{N}_+$) and $a \in \mathbb{N}$ |
| Lemma 2.3 | `phiAst_pos_add_tau_mul_nonneg`, `phiAst_pos_add_tau_mul_neg`, `phiAst_neg_add_tau_mul_nonneg`, `phiAst_neg_add_tau_mul_neg` | `MockThetaShifts.lean` | `theorem` | Standard Lean axioms | `(+)` Generalizes; `(-)` Repaired (Notes #1) | `(+)` branch generalizes to $m > 0, s \in \mathbb{R}$; `(-)` branch adds `Even p`, with odd-$p$ counterexample `errata_lemma_2_3_counterexample` |
| Note 2.1 | `thetaMinus_shift_half_nat_sub_one`, `thetaMinus_shift_half_nat` | `ThetaDerivative.lean` | `theorem` | Standard Lean axioms | Exact | Parts 1) and 2) |
| Note 2.2 | `thetaMinus_neg_half_shift_add_sub_one`, `thetaMinus_half_shift_sub_sub_one`, `thetaMinus_neg_half_shift_add`, `thetaMinus_half_shift_sub` | `ThetaDerivative.lean` | `theorem` | Standard Lean axioms | Exact | Parts 1)(i)–(ii) and 2)(i)–(ii) |
| Note 2.3 | `vartheta11_half_add_sub_one`, `vartheta11_half_sub_sub_one`, `vartheta11_half_add_shift`, `vartheta11_half_sub_shift` | `ThetaDerivative.lean` | `theorem` | Standard Lean axioms | Exact | Parts 1)(i)–(ii) and 2)(i)–(ii) |
| Cited `W2022e` Lemma 2.1 & `W2022d` Prop 3.1 / Eq. `(3.2)` | `phi1_neg_one_half_half_neg`, `w2022d_3_1a`, `w2022d_3_1b`, `phiAst_sum_eq_phi1_half_sum` | `MockThetaEta.lean`, `MockThetaW2022d.lean` | `theorem` | Standard Lean axioms | Exact | Proved from first principles (zero external axioms) |
| Proposition 3.1 | `thetaMinus_mul_phiAst_eq` | `MockThetaProp31.lean` | `theorem` | Standard Lean axioms | Exact | Explicit formula for $\theta_{\frac12,m+\frac12}^{(-)}(\tau, \frac{m(z_1-z_2)}{m+\frac12})\Phi^{[m,0]\,\ast}(\tau, z_1, z_2, 0)$ |
| Note 3.1 | `note_3_1` | `MockThetaFormula.lean` | `theorem` | Standard Lean axioms | Exact | Residue-class decomposition mod $2m$ |
| Proposition 3.2 | `thetaMinus_mul_phiAst_eq_split` | `MockThetaFormula.lean` | `theorem` | Standard Lean axioms | Exact | Rewritten $(j, r, s)$ formula |
| Lemma 4.1 | `lemma_4_1` | `MockThetaSpecializations.lean` | `theorem` | Standard Lean axioms | Repaired (Notes #2) | Leading $(\tau, 0)$ typo repaired to $(\tau, z)$ (`errata_lemma_4_1_counterexample`) |
| Lemma 4.2 | `lemma_4_2` | `MockThetaSpecializations.lean` | `theorem` | Standard Lean axioms | Repaired (Notes #3a, #3b) | Repairs $+p\tau \to -p\tau$ in $z_2$ and $(\tau, 0) \to (\tau, z)$ (`errata_lemma_4_2_z_arg_counterexample`, `errata_lemma_4_2_sign_counterexample`) |
| §5 Defs ($E, P_{j,m}, Q_{j,m}, R_{j,m}, \Phi_{\mathrm{add}}^{[m,0]\,\ast}$) | `zwegersE`, `zwegersP`, `zwegersQ`, `zwegersR`, `phiAdd` | `ZwegersR.lean` | `def` | Standard Lean axioms | Exact | Includes $R_{j,m} = P_{j,m} + Q_{j,m}$ (`zwegersR_eq_P_add_Q`) |
| Lemma 5.1 | `lemma_5_1_part1`, `lemma_5_1_part2` | `ZwegersR.lean` | `theorem` | Standard Lean axioms | Part 1 Exact; Part 2 Repaired (Notes #4) | Part 2 adds $2a = K \in \mathbb{N}$ ($a \ge 0$); `errata_lemma_5_1_part2_counterexample` |
| Lemma 5.2 | `lemma_5_2_part1`, `lemma_5_2_part2` | `ZwegersR.lean` | `theorem` | Standard Lean axioms | Repaired (Notes #4) | Adds $a = K/2 \ge 0$ (`K : ℕ`); `errata_lemma_5_2_part1_counterexample`, `errata_lemma_5_2_part2_counterexample` |
| Proposition 5.1 | `prop_5_1` | `ZwegersR.lean` | `theorem` | Standard Lean axioms | Repaired (Notes #4) | Adds $a = K/2 \ge 0$ (`K : ℕ`); `errata_prop_5_1_counterexample` |
| Lemma 5.3 | `lemma_5_3_part1`, `lemma_5_3_part2` | `ZwegersR.lean` | `theorem` | Standard Lean axioms | Exact | Specializations at $a = \frac12$, $b = -\frac12$ and $b = 0$ |
| Lemma 6.1 | `lemma_6_1` | `MockThetaZwegersShift.lean` | `theorem` | Standard Lean axioms | Repaired (Notes #5) | Restricts $p$ to $\mathbb{N}$ ($p \ge 0$); `errata_lemma_6_1_counterexample` |
| Lemma 6.2 | `lemma_6_2` | `MockThetaZwegersShift.lean` | `theorem` | Standard Lean axioms | Repaired (Notes #5) | Restricts $p$ to $\mathbb{N}$ ($p \ge 0$); `errata_lemma_6_2_counterexample` |
| Proposition 7.1 | `prop_7_1_part1`, `prop_7_1_part2` | `MockThetaProp71.lean` | `theorem` | Standard Lean axioms | Repaired (Notes #6) | Leading $(\tau, 0)$ repaired to $(\tau, z)$; `errata_prop_7_1_part1_counterexample`, `errata_prop_7_1_part2_counterexample` |
| Zwegers's $S$- & $T$-transformations of $\widetilde{\Phi}^{[m,0]\,\ast}$ | `phiTildeAst_S_transform`, `phiTildeAst_add_one_tau` | `ZwegersCompletion.lean`, `ZwegersCompletionShifts.lean` | `theorem` | Standard Lean axioms | Exact | Proved analytically via Wirtinger $\bar\partial$-cancellation + residue cancellation + Liouville |
| §8.1–8.2 Defs ($\widetilde{\psi}^{(i)[m]\,\ast}, \Xi^{(i)[m,p]\,\ast}, \Upsilon^{(i)[m,p]\,\ast}$) | `psiTilde1`, `psiTilde2`, `Xi1`, `Xi2`, `Upsilon1`, `Upsilon2` | `IndefiniteComponents.lean` | `def` | Standard Lean axioms | Exact | Matches Section 8.1–8.2 definitions |
| Lemma 8.1 | `lemma_8_1_part1`, `lemma_8_1_part2` | `IndefiniteComponents.lean` | `theorem` | Standard Lean axioms | Exact | $S$- and $T$-transformations of $\widetilde{\psi}^{(1)[m]\,\ast}$ |
| Note 8.1 | `thetaMinus_half_S_transform`, `thetaMinus_half_add_one_tau`, `thetaPlus_half_symm_S_transform`, `thetaPlus_half_symm_S_transform_pos`, `thetaPlus_half_symm_add_one_tau` | `ThetaModular.lean` | `theorem` | Standard Lean axioms | Exact | All parts 1)(i)–(ii) and 2)(i)–(ii) |
| Lemma 8.2 | `lemma_8_2_part1`, `lemma_8_2_part2` | `IndefiniteComponents.lean` | `theorem` | Standard Lean axioms | Exact | $S$- and $T$-transformations of $\Xi^{(1)[m,p]\,\ast}$ |
| Lemma 8.3 | `lemma_8_3_part1`, `lemma_8_3_part2` | `IndefiniteComponents.lean` | `theorem` | Standard Lean axioms | Exact | $S$- and $T$-transformations of $\Upsilon^{(1)[m,p]\,\ast}$ |
| §9.1 Defs & Eq. `(9.1d)` ($G^{(i)[m,p]\,\ast}, g_k^{(i)[m,p]\,\ast}$) | `G1`, `G2`, `g1_k`, `g2_k`, `G1_eq_sum_thetaPlus`, `G2_eq_sum_thetaPlus` | `IndefiniteCoefficients.lean`, `IndefiniteThetaDecomp.lean` | `def` / `theorem` | Standard Lean axioms | Exact | Holomorphicity on $\mathbb{H}$ proved in `differentiableOn_g1_k` |
| Proposition 9.1 | `prop_9_1_part1`, `prop_9_1_part2` | `IndefiniteCoefficients.lean` | `theorem` | Standard Lean axioms | Generalizes | $S$- and $T$-transformations of $G^{(1)[m,p]\,\ast}$ for all $p \in \mathbb{N}$ |
| Proposition 9.2 | `prop_9_2` | `IndefiniteCoefficients.lean` | `theorem` | Standard Lean axioms | Exact | Inverse DFT sum recovering $G^{(1)[m,\ell]\,\ast}(\tau, z)$ from $G^{(1)[m,p]\,\ast}(-1/\tau, z/\tau)$ |
| Note 9.1 | `thetaPlus_nat_symm_S_transform`, `thetaPlus_nat_zero_S_transform`, `thetaPlus_nat_self_S_transform`, `thetaPlus_nat_symm_add_one_tau`, `thetaPlus_nat_zero_add_one_tau`, `thetaPlus_nat_self_add_one_tau` | `ThetaModular.lean` | `theorem` | Standard Lean axioms | Exact | All parts 1)(i)–(iii) and 2)(i)–(iii) |
| Lemma 9.1 | `lemma_9_1_part1_i1`, `lemma_9_1_part1_i2`, `lemma_9_1_part2_i1`, `lemma_9_1_part2_i2` | `IndefiniteModular.lean` | `theorem` | Standard Lean axioms | Exact | Both $i \in \{1, 2\}$ for $S$ and $T$ |
| Proposition 9.3 | `prop_9_3_part1_i`, `prop_9_3_part1_ii`, `prop_9_3_part1_iii`, `prop_9_3_part2_i`, `prop_9_3_part2_ii`, `prop_9_3_part2_iii` | `IndefiniteModular.lean` | `theorem` | Standard Lean axioms | Part 1(i) Repaired (Notes #7); others Exact / Generalizes | Repairs $g_0^{(1)[m,p]} \to g_0^{(1)[m,p']}$ in 1(i) (`errata_prop_9_3_part1_i_counterexample`) |
| Proposition 9.4 | `prop_9_4_part1_i`, `prop_9_4_part1_ii`, `prop_9_4_part1_iii`, `prop_9_4_part2_i`, `prop_9_4_part2_ii`, `prop_9_4_part2_iii` | `IndefiniteComponentsS10.lean` | `theorem` | Standard Lean axioms | Parts 1(iii), 2(iii) Repaired (Notes #8); others Generalizes | Repairs $-p \le r \le p \to -p < r < p$ (`errata_prop_9_4_part1_iii_counterexample`, `errata_prop_9_4_part2_iii_counterexample`) |
| §10 Eq. `(10.1)` & Def `(10.2)` ($g_j^{[m,p]\,\ast}$) | `eq_10_1`, `g_j` | `IndefiniteComponentsS10.lean` | `theorem` / `def` | Standard Lean axioms | Exact | $g_j^{(2)[m,p]\,\ast}(\tau) = (-1)^{j+p} g_j^{(1)[m,p]\,\ast}(\tau)$ |
| Proposition 10.1 | `prop_10_1_part1_i`, `prop_10_1_part1_ii`, `prop_10_1_part1_iii`, `prop_10_1_part2` | `IndefiniteComponentsS10.lean` | `theorem` | Standard Lean axioms | Part 1(i) Repaired (Notes #7); others Exact / Generalizes | Repairs $g_0^{[m,p]} \to g_0^{[m,p']}$ in 1(i) (`errata_prop_10_1_part1_i_counterexample`) |
| §11 Eqs. `(11.2a)`–`(11.2b)` ($m = 1$ formulas) | `eq_11_2a`, `eq_11_2b` | `ExampleM1Shifts.lean` | `theorem` | Standard Lean axioms | Generalizes | Explicit $q$-series for $g_0^{[1,p]\,\ast}$ and $g_1^{[1,p]\,\ast}$ |
| Note 11.1 | `note_11_1_part1`, `note_11_1_part2`, `note_11_1_part3_p1`, `note_11_1_part3_symm`, `note_11_1_part4_p1`, `note_11_1_part4_symm`, `cusp_g100`, `cusp_g101`, `cusp_g110`, `cusp_g111` | `ExampleM1Shifts.lean`, `ExampleM1Cusp.lean` | `theorem` | Standard Lean axioms | Exact | Explicit series for $p = 0, 1$, symmetries $g_0^{[1,1]\,\ast} = g_0^{[1,2]\,\ast}$ and $g_1^{[1,1]\,\ast} = g_1^{[1,2]\,\ast}$, and cusp asymptotics |
| Note 11.2 | `note_11_2_part1`, `note_11_2_part2`, `note_11_2_part3`, `note_11_2_part4` | `ExampleM1Shifts.lean` | `theorem` | Standard Lean axioms | Exact | $4 \times 4$ modular $S$-transformations of $g_1^{[1,1]\,\ast}, g_0^{[1,0]\,\ast}, g_0^{[1,1]\,\ast}$ |
| §11 Defs $f_0,\dots,f_3$ & $h_0,\dots,h_3$ | `fM1`, `hM1` | `ExampleM1.lean` | `def` | Standard Lean axioms | Exact | Indexed over `Fin 4` with simp lemmas `fM1_zero..three`, `hM1_zero..three` |
| Lemma 11.1 | `lemma_11_1_part1_zero..three`, `lemma_11_1_part2_zero..three`, `cusp_f0_sub_qinv24`, `cusp_f1`, `cusp_f2`, `cusp_f3` | `ExampleM1.lean`, `ExampleM1Cusp.lean` | `theorem` | Standard Lean axioms | Exact | $S$-, $T$-transformations and cusp limits of $(f_0, f_1, f_2, f_3)$ |
| Lemma 11.2 | `lemma_11_2_part1_zero..three`, `lemma_11_2_part2_zero..three`, `cusp_h1`, `cusp_h2`, `cusp_h3`, `fM1_eq_hM1` | `ExampleM1.lean`, `ExampleM1Cusp.lean` | `theorem` | Standard Lean axioms | Exact | Modular transformations, cusp limits, and $f_j(\tau) = h_j(\tau)$ for $j \in \{0, 1, 2, 3\}$ |
| Proposition 11.1 | `prop_11_1_i`, `prop_11_1_ii`, `prop_11_1_iii`, `prop_11_1_iv` | `ExampleM1.lean` | `theorem` | Standard Lean axioms | Exact | All four indefinite-theta / Dedekind-eta identities (i)–(iv) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2210_02280
lake exe axioms --module Papers.arxiv_2210_02280
```
