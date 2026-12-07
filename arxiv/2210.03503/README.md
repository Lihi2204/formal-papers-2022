# A Note on $n$-Divisible Positive Definite Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Saulius Norvidas**, *A note on $n$-divisible positive definite functions* (`arXiv:2210.03503v1`, 2022).

## Formalization Notes

All main theorems of `arXiv:2210.03503v1` (Theorem 1, Theorem 2, and Theorem 5) hold as stated in the preprint and are formalized without modification. In the two concrete examples illustrating Theorem 2 (Example 3 and Example 4), there are minor algebraic and typographical discrepancies in the displayed formulas, documented below together with compiling Lean counterexamples and sharp amended statements.

---

### 1. Example 3, Equation (13) (`main.tex`, lines 134–150)

- **Source statement (`arXiv:2210.03503v1`)**: For $n \in \mathbb{N}$, $n > 1$, Example 3 defines $f_1$ by Equation (11) (`main.tex`, lines 137–140), observes that $\mathrm{comp}(S_{f_1}) = 5$ via Equation (12) (`main.tex`, line 144) and $f_1 \in PD_n(\mathbb{R})$, and writes in Equation (13) (`main.tex`, line 148):
  $$\mathrm{card}(D_n(f_1)) = n^5.$$
- **Note**: Because $\mathrm{comp}(S_{f_1}) = 5 = 2k - 1$ corresponds to $k = 3$ ($k - 1 = 2$ positive components $(\pi, 2\pi)$ and $(10, 15)$), Theorem 1 (`main.tex`, Equation (7)) and Theorem 2 (`main.tex`, Equation (9)) give $\mathrm{card}(D_n(f_1)) = n^{k-1} = n^2$ rather than $n^{\mathrm{comp}(S_{f_1})} = n^5$. For every integer $n \ge 2$, $n^2 \ne n^5$.
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2210_03503/Example3.lean`)**:
  - `Papers.arxiv_2210_03503.essentialSupport_exampleF1`, `Papers.arxiv_2210_03503.compCount_essentialSupport_exampleF1`, and `Papers.arxiv_2210_03503.isNDivisiblePosDef_exampleF1` verify Equation (12), $\mathrm{comp}(S_{f_1}) = 5$, and $f_1 \in PD_n(\mathbb{R})$ for all $n \ge 2$.
  - `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1_ne` proves `(posDefRoots n (exampleF1 n)).encard ≠ (n : ℕ∞) ^ 5` for every $n \ge 2$.
  - `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1` proves the exact repaired count `(posDefRoots n (exampleF1 n)).encard = (n : ℕ∞) ^ 2` for every $n \ge 2$.

---

### 2. Example 4, Equations (14) and (16) (`main.tex`, lines 152–165 and 407–411)

- **Source statement (`arXiv:2210.03503v1`)**: For $a > 15$ and $n \in \mathbb{N}$, $n > 1$, Example 4 writes in Equation (14) (`main.tex`, line 155):
  $$f_2(x) = f_1(x) + \frac{1}{2^{2n}}\left(\sum_{r=1}^{\infty} \frac{1}{2^r}\Lambda_1(x - a - r)\right)^n + \left(\sum_{r=1}^{\infty} \frac{1}{2^r}\Lambda_1(x + a + r)\right)^n,$$
  states $\mathrm{comp}(S_{f_2}) = 7$ (Equation (15)) and $f_2 \in PD_n(\mathbb{R})$, and writes in Equation (16) (`main.tex`, line 163):
  $$\mathrm{card}(D_n(f_2)) = n^7.$$
- **Statement discrepancies**:
  1. *Missing brackets around the symmetric tail pair in Equation (14)*: In the proof of Example 4 (`main.tex`, line 409), the tail weight is $\alpha_3 = 1/4$, intending $\alpha_3^n (u_3^n(x) + u_3^n(-x)) = 2^{-2n}[\dots + \dots]$ as in Equation (11). Without brackets around both series, the printed function satisfies $f_2(a + 1) = 2^{-3n}$ while $f_2(-(a + 1)) = 2^{-n} \ne \overline{f_2(a + 1)}$ for all $a > 15$ and $n \ge 2$, violating Hermitian symmetry $f(-x) = \overline{f(x)}$ (Equation (1)) and hence $f_2 \notin PD(\mathbb{R})$.
  2. *Central-term weight matching $\omega_0 = 1$*: Even after bracketing the $2^{-2n}$ factor around both tail series while keeping $f_1$'s central term $\Lambda_n(x) = \Lambda_1(x)^n$, at $n = 2$ the candidate root with sign $-1$ on all three positive components has Lebesgue integral $1 - \frac{1}{2} - \frac{1}{2} - \frac{1}{2} = -\frac{1}{2} < 0$ and thus is not positive definite, leaving at most $7 < 2^3$ roots in $D_2$. In the Theorem 2 template (`main.tex`, Equation (38), line 296), the proof's parameter choice $\omega_0 = 1$ with $l = 0, \theta_0 = 0$ (`main.tex`, line 409) gives $u_0(x) = \omega_0(\Lambda_1(x - 0) + \Lambda_1(x + 0)) = 2\Lambda_1(x)$, whose $n$-th power on $(-1, 1)$ is $(2\Lambda_1(x))^n = 2^n \Lambda_n(x)$.
  3. *Exponent in Equation (16)*: Since $\mathrm{comp}(S_{f_2}) = 7 = 2k - 1$ has $k = 4$ (as noted in `main.tex`, line 409), Theorem 1 and Theorem 2 give $\mathrm{card}(D_n(f_2)) = n^{k-1} = n^3$ rather than $n^7$.
- **Lean counterexamples & adjusted formulation (`Papers/arxiv_2210_03503/Examples.lean`)**:
  - `Papers.arxiv_2210_03503.not_isPositiveDefiniteSub_exampleF2Literal` and `Papers.arxiv_2210_03503.not_isNDivisiblePosDef_exampleF2Literal` prove that the literal formula `Papers.arxiv_2210_03503.exampleF2Literal` of Equation (14) fails positive definiteness and $n$-divisibility for every $a > 15$ and $n \ge 2$.
  - `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Bracketed_le`, `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Bracketed_ne`, and `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Bracketed_ne_eight` prove that the bracket-only version `Papers.arxiv_2210_03503.exampleF2Bracketed` satisfies `(posDefRoots 2 (exampleF2Bracketed a 2)).encard ≤ 7` (hence $\ne 2^7$ and $\ne 2^3$) for every $a > 15$.
  - Using `Papers.arxiv_2210_03503.exampleF2Repaired` (restoring the symmetric tail brackets and the $\omega_0 = 1$ central term $2^n \Lambda_n(x)$), `Papers.arxiv_2210_03503.essentialSupport_exampleF2Repaired`, `Papers.arxiv_2210_03503.compCount_essentialSupport_exampleF2Repaired`, `Papers.arxiv_2210_03503.isNDivisiblePosDef_exampleF2Repaired`, `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Repaired_ne`, and `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Repaired` prove Equation (15), $\mathrm{comp}(S_{f_2}) = 7$, $f_2 \in PD_n(\mathbb{R})$, `(posDefRoots n (exampleF2Repaired a n)).encard ≠ (n : ℕ∞) ^ 7`, and the sharp amended identity `(posDefRoots n (exampleF2Repaired a n)).encard = (n : ℕ∞) ^ 3` for all $a > 15$ and $n \ge 2$.

## Source & Attribution

- **Title**: *A note on n-divisible positive definite functions*
- **Author / Creator**: Saulius Norvidas (Faculty of Mathematics and Informatics, Vilnius University, Lithuania)
- **Source**: [https://arxiv.org/abs/2210.03503](https://arxiv.org/abs/2210.03503) (formalized version: `arXiv:2210.03503v1`, dated 2022-09-25)
- **Public-Domain Dedication & License**: Dedicated to the public domain by the author under the **CC0 1.0 Universal (CC0 1.0) Public Domain Dedication** ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/); legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 4(c) of CC0 1.0 Universal, the original work is provided "as-is", without warranties or representations of any kind, express or implied.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2210_03503/`, the umbrella file `Papers/arxiv_2210_03503.lean`, and the accompanying documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2210.03503v1`.
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by Saulius Norvidas or Vilnius University of the adapted Lean 4 code or documentation (CC0 1.0 Universal, Section 4(d)).

## Mathematical Overview & Scope

Let $PD(\mathbb{R})$ denote the class of continuous, nontrivial ($f \not\equiv 0$) positive-definite functions $f : \mathbb{R} \to \mathbb{C}$. For an integer $n \ge 2$, a function $f \in PD(\mathbb{R})$ is *$n$-divisible* ($f \in PD_n(\mathbb{R})$) if the root set

$$D_n(f) = \{g \in PD(\mathbb{R}) : g^n = f\}$$

is nonempty, and *infinitely divisible* ($f \in PD_\infty(\mathbb{R})$) if $f \in PD_n(\mathbb{R})$ for every integer $n \ge 2$. Whereas every $f \in PD_\infty(\mathbb{R})$ is nowhere vanishing on $\mathbb{R}$ and therefore admits a unique $n$-th root in $PD(\mathbb{R})$, an $n$-divisible function $f \in PD_n(\mathbb{R})$ whose essential support $S_f = \{x \in \mathbb{R} : f(x) \ne 0\}$ has disconnected components can admit multiple positive-definite $n$-th roots.

All definitions, theorems, illustrative examples, and infinite-divisibility comparisons in `arXiv:2210.03503v1` are formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no imported `megatheorem` axioms and no open-conjecture or conditional hypotheses:

1. **Essential-support symmetry and parity (`Defs.lean`)**: For every $f \in PD(\mathbb{R})$, $S_f$ is open, $0 \in S_f$, and $-S_f = S_f$ (Equation (5)), so its number of connected components $\mathrm{comp}(S_f) \in \mathbb{N}_\infty$ satisfies either $\mathrm{comp}(S_f) = 2k - 1$ for some integer $k \ge 1$ or $\mathrm{comp}(S_f) = \infty$.
2. **Sharp upper bound — Theorem 1 (`Defs.lean`)**: If $n \ge 2$, $f \in PD_n(\mathbb{R})$, and $\mathrm{comp}(S_f) = 2k - 1$ ($k \ge 1$), then $\mathrm{card}(D_n(f)) \le n^{k-1}$ (`Papers.arxiv_2210_03503.card_posDefRoots_le`).
3. **Exact finite-component attainability — Theorem 2 (`Construction.lean`)**: For every $n \ge 2$, $k \ge 1$, and open set $E \subseteq \mathbb{R}$ satisfying $0 \in E$, $-E = E$, and $\mathrm{comp}(E) = 2k - 1$, there exists $f \in PD_n(\mathbb{R})$ with $S_f = E$ and $\mathrm{card}(D_n(f)) = n^{k-1}$ (`Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_card_eq`, explicitly witnessed on $(-4, -2) \cup (-1, 1) \cup (2, 4)$ by `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_threeComponents`).
4. **Infinite-component realization — Theorem 5 (`Construction.lean`)**: For every open set $E \subseteq \mathbb{R}$ satisfying $0 \in E$, $-E = E$, $\mathrm{comp}(E) = \infty$, and $\inf_{C \in \Sigma} \mathrm{diam}(C) = 2\sigma$ for some $\sigma > 0$, and every $n \ge 2$, there exists $f \in PD_n(\mathbb{R})$ with $S_f = E$ and $\mathrm{card}(D_n(f)) = \infty$ (`Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_card_eq_top`), together with an explicit periodic open-union witness $\bigcup_{m \in \mathbb{Z}} (3m - 1, 3m + 1)$ (`Papers.arxiv_2210_03503.periodicOpenUnion`).
5. **Truncated power kernels, Examples 3 & 4, and $PD_\infty(\mathbb{R})$ uniqueness (`Example3.lean`, `Examples.lean`)**: Full characterization $\Lambda_\alpha \in PD(\mathbb{R}) \iff \alpha \ge 1$ for $\alpha > 0$ (`Papers.arxiv_2210_03503.isPositiveDefiniteSub_truncatedPower_iff`), formalization of Examples 3 and 4 (alongside compiling disproofs and adjusted formulations of the exponent and normalization discrepancies documented in `## Formalization Notes`), and proof that every $f \in PD_\infty(\mathbb{R})$ has $S_f = \mathbb{R}$ and $\mathrm{card}(D_n(f)) = 1$ (`Papers.arxiv_2210_03503.essentialSupport_eq_univ_of_isInfDivisiblePosDef`, `Papers.arxiv_2210_03503.existsUnique_root_of_isInfDivisiblePosDef`), with non-constant witness $e^{-|x|} \in PD_\infty(\mathbb{R})$ (`Papers.arxiv_2210_03503.isInfDivisiblePosDef_exp_neg_abs`).

## Module Guide

| Paper section (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 Eqs. (1)–(5), §2 Eqs. (20)–(21), component parity, **Theorem 1** (Eqs. (6)–(7)) | `Papers/arxiv_2210_03503/Defs.lean` | `Papers.arxiv_2210_03503.IsNontrivialContPosDef`, `Papers.arxiv_2210_03503.isPositiveDefiniteSub_pow`, `Papers.arxiv_2210_03503.bochnerMeasure_pow`, `Papers.arxiv_2210_03503.posDefRoots`, `Papers.arxiv_2210_03503.IsNDivisiblePosDef`, `Papers.arxiv_2210_03503.IsInfDivisiblePosDef`, `Papers.arxiv_2210_03503.essentialSupport`, `Papers.arxiv_2210_03503.openComponents`, `Papers.arxiv_2210_03503.compCount`, `Papers.arxiv_2210_03503.compCount_dichotomy_of_symm`, `Papers.arxiv_2210_03503.card_posDefRoots_le` |
| §1 **Theorem 2** (Eqs. (8)–(9)), **Theorem 5** (Eqs. (17)–(19)), and §2 proofs | `Papers/arxiv_2210_03503/Construction.lean` | `Papers.arxiv_2210_03503.intervalTentBump`, `Papers.arxiv_2210_03503.rayTentBump`, `Papers.arxiv_2210_03503.exists_phaseFamily_posDefRoots`, `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_card_eq`, `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_threeComponents`, `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_card_eq_top`, `Papers.arxiv_2210_03503.periodicOpenUnion`, `Papers.arxiv_2210_03503.exists_isNDivisiblePosDef_periodicOpenUnion` |
| §1 Eq. (10), **Example 3** (Eqs. (11)–(13)), Abstract / §1 / §3 $PD_\infty(\mathbb{R})$ uniqueness | `Papers/arxiv_2210_03503/Example3.lean` | `Papers.arxiv_2210_03503.truncatedPower`, `Papers.arxiv_2210_03503.isPositiveDefiniteSub_truncatedPower_iff`, `Papers.arxiv_2210_03503.exampleF1`, `Papers.arxiv_2210_03503.exampleF1Root`, `Papers.arxiv_2210_03503.essentialSupport_exampleF1`, `Papers.arxiv_2210_03503.compCount_essentialSupport_exampleF1`, `Papers.arxiv_2210_03503.isNDivisiblePosDef_exampleF1`, `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1`, `Papers.arxiv_2210_03503.card_posDefRoots_exampleF1_ne`, `Papers.arxiv_2210_03503.essentialSupport_eq_univ_of_isInfDivisiblePosDef`, `Papers.arxiv_2210_03503.existsUnique_root_of_isInfDivisiblePosDef`, `Papers.arxiv_2210_03503.isInfDivisiblePosDef_exp_neg_abs` |
| §1 **Example 4** (Eqs. (14)–(16)) and §2 proof | `Papers/arxiv_2210_03503/Examples.lean` | `Papers.arxiv_2210_03503.exampleTail`, `Papers.arxiv_2210_03503.exampleF2Literal`, `Papers.arxiv_2210_03503.not_isPositiveDefiniteSub_exampleF2Literal`, `Papers.arxiv_2210_03503.exampleF2Bracketed`, `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Bracketed_le`, `Papers.arxiv_2210_03503.exampleF2Repaired`, `Papers.arxiv_2210_03503.exampleF2Root`, `Papers.arxiv_2210_03503.essentialSupport_exampleF2Repaired`, `Papers.arxiv_2210_03503.compCount_essentialSupport_exampleF2Repaired`, `Papers.arxiv_2210_03503.isNDivisiblePosDef_exampleF2Repaired`, `Papers.arxiv_2210_03503.card_posDefRoots_exampleF2Repaired` |
| Umbrella re-export | `Papers/arxiv_2210_03503.lean` | Re-exports all modules above |
