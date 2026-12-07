# New Generalized Geometric Difference Sequence Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the formalization of Saubhagyalaxmi Singh, *"New Generalized Geometric Difference Sequence Spaces"* (`arXiv:2211.00284v1`, `main.tex`), five statement discrepancies were identified and resolved with compiling counterexamples on genuine geometric sequence spaces and sharpened theorem statements:

1. **Initial coordinate sum index and strong-norm display in Eqs. (2.1)–(2.4), Theorem 2.2, and Theorem 2.3 (`main.tex`, lines 159–164, 188–190, 250–252)**:
   - *Source statement*: Prints the initial coordinate sum as ${}_G\sum_{i=1}^n |x_i|^G$ with an unbound upper summation index $n$ (and line 211 specializes to $m = 1$ using $|x_1|^G$); additionally, Theorem 2.3 (line 251) prints the strong absolute mean $|\Delta_G^m x_i|^G$ in its statement while proving completeness for the weak Cesàro difference norm.
   - *Counterexample*: Checking only the initial term $|x_0|^G$ fails norm definiteness for every $m \ge 2$: `Papers.arxiv_2211_00284.exists_ne_zero_head_zero_seqDiffIter_zero` exhibits $x_k = e_G(k) \in [C, 1]_G(\Delta_G^m) \setminus \{0_G\}$ with $|x_0|^G = 1$ and $\Delta_G^m x_k = 0_G$ for all $k$. Moreover, `Papers.arxiv_2211_00284.exists_memGeomCesaro_not_bddAbove_vpAbsMean` exhibits $x \in (C, 1)_G(\Delta_G^m)$ (with $\Delta^m \log_G x_k = (-1)^k \sqrt{k}$) on which the strong Cesàro absolute means printed in line 251 are unbounded above.
   - *Amended statement*: Replacing the unbound upper index with $m$ ($\bigoplus_{i < m} |x_i|^G$) and pairing $(C, 1)_G(\Delta_G^m)$ / $(V, \lambda)_G(\Delta_G^m)$ with the weak vector-mean norm (and $[C, 1]_G(\Delta_G^m)$ / $[V, \lambda]_G(\Delta_G^m)$ with the strong absolute-mean norm) yields a genuine normed linear space and Banach space (`CompleteSpace`) for all four spaces and every $m \in \mathbb{N}$ (`weakVpLogNorm`, `strongVpLogNorm`, `GeomVpSpace`, `GeomStrongVpSpace`, `GeomCesaroSpace`, `GeomStrongCesaroSpace`), covering Theorem 2.2, Theorem 2.3, and Remark 2.4.

2. **Geometric difference vs. geometric quotient in Theorem 3.4 (`main.tex`, line 396)**:
   - *Source statement*: States ${}_G\liminf_{\eta \to \infty}(e^{\lambda_\eta} \ominus e^\eta) > 1 \implies S(\Delta_G^m) \subset S_\lambda(\Delta_G^m)$, whereas line 407 of the proof uses the geometric quotient $e^{\lambda_\eta} \oslash e^\eta = \exp(\lambda_\eta / \eta)$.
   - *Counterexample*: Because $(e^{\lambda_\eta} \ominus e^\eta).\mathrm{val} = \exp(\lambda_\eta - \eta) \le 1$ for every generalized de la Vallée-Poussin weight ($\lambda_1 = 1$, $\lambda_{\eta+1} \le \lambda_\eta + 1$), the printed hypothesis with $\ominus$ is never satisfied (`Papers.arxiv_2211_00284.val_ofReal_sub_le_one_of_isValleePoussinWeight`, `not_one_lt_liminf_ofReal_sub_of_isValleePoussinWeight`).
   - *Amended statement*: Under the quotient hypothesis $1 < \liminf_{n \to \infty} (e^{\lambda_n} \oslash e^{n+1}).\mathrm{val}$ (equivalently $0 < \liminf_{n \to \infty} \lambda_n / (n + 1)$), the inclusion $S(\Delta_G^m) \subseteq S_\lambda(\Delta_G^m)$ holds (`geomVpStatTendsto_of_geomStatTendsto`, `memGeomStat_subset_memGeomVpStat`).

3. **Unbound paranorm exponent and infimum lower bound in Theorem 4.2 (`main.tex`, lines 462–469)**:
   - *Source statement*: Assumes only that $p = (p_k)$ is a bounded sequence of strictly positive real numbers and defines the paranorm on $[V, \lambda, M, p]_0^G(\Delta_G^m)$ with exponent $(p_n)^G / H$, where $n$ is unbound in the infimum expression and $H = \max\{1, \sup_k p_k\}$.
   - *Counterexample*: Without $0 < \inf_k p_k$, taking $p_k = (k + 1)^{-1}$ satisfies $0 < p_k$ and boundedness while $\inf_k p_k = 0$, giving `geomVpOrliczZeroParanorm lam M p m 0 = 1 ≠ 0` (`Papers.arxiv_2211_00284.exists_bounded_pos_seq_geomVpOrliczZeroParanorm_zero_ne_zero`). Under the literal fixed-index exponent $p_{n_0} / H$ even with $0 < \inf_k p_k$ (`p k = if k = n₀ then 1 else 1 / 2`, `lam = cesaroWeight`, `M = OrliczFun.power 1 le_rfl`), subadditivity fails for every $n_0, m \in \mathbb{N}$ (`Papers.arxiv_2211_00284.exists_fixedIndex_orliczParanorm_not_subadditive`).
   - *Amended statement*: Using the uniform infimum exponent `sInf (Set.range p) / max 1 (sSup (Set.range p))` under the positive lower bound `0 < sInf (Set.range p)` yields a genuine paranorm satisfying nonnegativity, vanishing at $0_G$, symmetry, subadditivity, and joint continuity of scalar multiplication (`geomVpOrliczZeroParanorm` and its properties in `OrliczSpaces.lean`).

4. **$\Delta_2$-condition vs. linear upper growth in Theorem 4.6 (`main.tex`, lines 585–601)**:
   - *Source statement*: States `[V, \lambda](\Delta_G^m) \subset [V, \lambda, M](\Delta_G^m)` for every Orlicz function $M$ satisfying the $\Delta_2$-condition, bounding the large-modulus terms in the proof (lines 596–598) by a scalar multiple $K \odot \delta^{-1} \odot M(t) \odot A_n$ as for sublinear/modulus functions.
   - *Counterexample*: `Papers.arxiv_2211_00284.exists_memGeomStrongCesaro_not_memGeomVpOrliczOne_sq` constructs a dyadic spike sequence in $[C, 1]_G(\Delta_G^m) \setminus [C, 1, M]^G(\Delta_G^m)$ for the Orlicz function $M(t) = t^2$, which satisfies the $\Delta_2$-condition ($M(2t) = 4M(t)$).
   - *Amended statement*: Under linear upper growth $M(t) \le C t$ (`HasLinearGrowth`), the inclusion $[V, \lambda]_G(\Delta_G^m) \subseteq [V, \lambda, M]^G(\Delta_G^m)$ holds (`memGeomVpOrliczOne_of_memGeomStrongVp_of_linearGrowth`).

5. **Sublinear de la Vallée-Poussin weights in growth bounds and $\alpha$-duals (Lemma 5.1, Lemma 5.3, and Theorem 5.4; `main.tex`, lines 657–754)**:
   - *Source statement*: Bounds $\sum_{k \in I_n} \Delta_G^m x_k$ by $\sum_{i=1}^n \Delta_G^m x_i$ (line 668) to deduce $\sup_k e^{(\lambda_k)^{-1}} \odot |\Delta_G^{m-1} x_k|^G < \infty$ and $[uV_\infty^\lambda(\Delta_G^m)]^\alpha = \{a : {}_G\sum_k e^{(\lambda_k)^m} \odot |a_k|^G < \infty\}$.
   - *Counterexample*: `Papers.arxiv_2211_00284.exists_sublinear_vpWeight_counterexample_lemma5_1` shows that for the sublinear generalized de la Vallée-Poussin weight $\lambda_n = \lfloor n^{1/4} \rfloor + 1$ and $x_k = e_G(k^{3/4}) \in uV_\infty^\lambda(\Delta_G^1)$, $\sup_k \lambda_k^{-1} \|\log_G x_k\| = \infty$ and $a_k = e_G((k+1)^{-7/4})$ satisfies $\sum_k \lambda_k \|\log_G a_k\| < \infty$ while $a \notin [uV_\infty^\lambda(\Delta_G^1)]_G^\alpha$.
   - *Amended statement*: For every generalized de la Vallée-Poussin weight $\lambda$, the universal growth bound $\sup_k e^{(k+1)^{-1}} \odot |\Delta_G^{m-1} x_k|^G < \infty$ (`bddAbove_inv_succ_mul_norm_seqDiffIter_of_memGeomHeadTrunc`) and the dual equality $[V_\infty^\lambda(\Delta_G^m)]_G^\alpha = [uV_\infty^\lambda(\Delta_G^m)]_G^\alpha$ (`geomAlphaDual_vpDiffBounded_eq_headTrunc`, Theorem 5.5) hold unconditionally; under linear weight growth $\exists c > 0,\ \forall k,\ c(k+1) \le \lambda_k$ (including the Cesàro weight $\lambda_k = k + 1$), the exact $\lambda$-weighted growth bounds and $\alpha$-dual characterization hold (`bddAbove_inv_lam_mul_norm_seqDiffIter_of_linearGrowth`, `geomAlphaDual_headTruncVpDiffBounded_eq`, `geomAlphaDual_headTruncCesaroDiffBounded_eq`).

## Source & Attribution

- **Title**: *New Generalized Geometric Difference Sequence Spaces*
- **Author(s)**: Saubhagyalaxmi Singh
- **Copyright**: Copyright © 2022 Saubhagyalaxmi Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00284 (`arXiv:2211.00284`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the definitions, topological structures, strict inclusions, geometric statistical convergence theorems, geometric Orlicz paranormed sequence spaces, and Köthe–Toeplitz $\alpha$- and $\beta$-dual characterizations of Saubhagyalaxmi Singh, *"New Generalized Geometric Difference Sequence Spaces"* (`arXiv:2211.00284v1`). All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2211_00284/Topological.lean` | Sections 1 & 2.1 | Geometric difference sequence spaces $(C, 1)_G(\Delta_G^m)$, $[C, 1]_G(\Delta_G^m)$, $(V, \lambda)_G(\Delta_G^m)$, $[V, \lambda]_G(\Delta_G^m)$, $\ell_\infty^G(\Delta_G^m)$; $\mathbb{C}(G)$-linearity (Theorem 2.1); strict inclusions (Theorem 2.5). |
| `Papers/arxiv_2211_00284/BanachSpace.lean` | Section 2.1 | Geometric norms (Eqs. (2.1)–(2.4)), normed linear space theorem (Theorem 2.2), and Banach space completeness (Theorem 2.3, Remark 2.4). |
| `Papers/arxiv_2211_00284/StatisticalConvergence.lean` | Section 3 | $\Delta_G^m$- and $\lambda$-geometric statistical convergence $S(\Delta_G^m)$, $S_\lambda(\Delta_G^m)$, Tauberian equivalence on $\ell_\infty^G(\Delta_G^m)$ (Theorem 3.3), and statistical inclusion theorem (Theorem 3.4). |
| `Papers/arxiv_2211_00284/OrliczSpaces.lean` | Section 4 | Geometric Orlicz difference spaces $[V, \lambda, M, p]^G(\Delta_G^m)$, $[V, \lambda, M, p]_0^G(\Delta_G^m)$, $[V, \lambda, M, p]_\infty^G(\Delta_G^m)$, linearity (Theorem 4.1), and paranorm structure (Theorem 4.2). |
| `Papers/arxiv_2211_00284/OrliczInclusions.lean` | Section 4 | Order monotonicity and strict inclusions (Theorem 4.3), solidity (Theorem 4.5), $\Delta_2$ counterexample and linear-growth repair (Theorem 4.6), and statistical convergence inclusion (Theorem 4.7). |
| `Papers/arxiv_2211_00284/DualSpaces.lean` | Section 5 | Geometric $\alpha$- and $\beta$-duals, $V_p^\lambda(\Delta_G^m)$, $uV_p^\lambda(\Delta_G^m)$, growth bounds (Lemma 5.1, Corollary 5.2, Lemma 5.3), and $\alpha$-dual characterizations of $uV_\infty^\lambda(\Delta_G^m)$ and $V_\infty^\lambda(\Delta_G^m)$ ($m \ge 1$; Theorems 5.4–5.5). |
| `PaperLib/Analysis/Calculus/Geometric/Field.lean` | Reusable carrier | Ordered field and complete normed field structures on $\mathbb{R}(G) = (0, \infty)$ and $\mathbb{C}(G)$. |
| `PaperLib/Analysis/Calculus/Geometric/Difference.lean` | Reusable carrier | Iterated forward difference operator $\Delta^m$ on additive commutative groups, binomial expansion, telescoping sums, monomial identities, and $\mathbb{C}(G)$-conjugation. |
