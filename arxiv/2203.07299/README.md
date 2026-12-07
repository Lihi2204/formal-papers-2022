# Embedding Between Lebesgue and Weak Lebesgue Sequence Spaces Is Strictly Singular

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jan Lang and Aleš Nekvinda**, *"Embedding between Lebesgue and weak Lebesgue sequence spaces is strictly singular"* (`arXiv:2203.07299v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of Jan Lang and Aleš Nekvinda, *"Embedding between Lebesgue and weak Lebesgue sequence spaces is strictly singular"* (`arXiv:2203.07299v1`), together with compiling Lean 4 counterexamples on genuine carriers and the amended statements used in the formalization.

---

### 1. Non-Increasing Rearrangement Minimum Formula (Section 2, Definition 2.4)

#### Location in `arXiv:2203.07299v1`

Section 2, Definition 2.4: for a sequence $a = (a(1), a(2), \dots) \in c_0$, the paper defines for $\lambda > 0$

$$\mu_a(\lambda) = \#\{i : |a(i)| > \lambda\}$$

and defines the $1$-based non-increasing rearrangement $a^* = (a^*(1), a^*(2), \dots)$ by

$$a^*(j) = \min\{\lambda > 0 : \mu_a(\lambda) \le j\}.$$

#### Note

Under the paper's $1$-based indexing $j \in \{1, 2, \dots\}$ (used immediately afterward in Definition 2.5, Remark 2.6, and Definition 2.7, e.g. $\|u\|_{p,\infty} = \sup_{j \ge 1} j^{1/p} u^*(j)$ and $u^\diamond(n_j) = u^*(j)$ for $j \in \{1, \dots, k\}$), the formula $\min\{\lambda > 0 : \mu_a(\lambda) \le j\}$ differs from the $j$-th largest magnitude of $a$ in two ways on sequences in $c_0 \cap \ell_p$:

1. **Index shift by one ($\mu_a(\lambda) \le j$ vs. $\mu_a(\lambda) \le j - 1$)**: For a sequence with distinct positive terms $a(1) > a(2) > \dots > 0$, the condition $\#\{i \ge 1 : |a(i)| > \lambda\} \le j$ holds if and only if $\lambda \ge a(j + 1)$, so the minimum is $a(j + 1)$ rather than $a(j)$. For example, on $a(i) = 1/i$ ($i \ge 1$), $\min\{\lambda > 0 : \mu_a(\lambda) \le 1\} = 1/2 \neq 1 = a^*(1)$, which would also give $\|e_1\|_{p,\infty} = 0$ rather than $1$.
2. **Strict inequality $\lambda > 0$ on finitely supported sequences**: Whenever $a \in c_0$ has finite support of size $k$ (for instance, every truncated block vector $v_m = P_m u$ in Lemma 2.12 and Theorem 3.1), for every $j \ge k$ and every $\lambda > 0$ one has $\mu_a(\lambda) \le k \le j$. Hence $\{\lambda > 0 : \mu_a(\lambda) \le j\} = (0, \infty)$, which is open on the left and has **no minimum** ($\inf = 0$ is not attained in $(0, \infty)$).

This is the standard continuous-vs-discrete convention slip from `[BS]` (Bennett–Sharpley, *Interpolation of Operators*, Definition II.1.5, $\inf\{\lambda > 0 : \mu_f(\lambda) \le t\}$ evaluated at $t = j - 1$ or on $[0, 1), [1, 2), \dots$): in $0$-based indexing $j \in \mathbb{N} = \{0, 1, 2, \dots\}$ with $\lambda \ge 0$, the minimum $\min\{\lambda \ge 0 : \mu_a(\lambda) \le j\}$ is attained for every $a \in c_0$ and equals the $(j + 1)$-th largest magnitude of $a$.

#### Compiling Lean 4 Counterexamples and Amended Statement

All declarations below are in `Papers/arxiv_2203_07299/Preliminaries.lean` (`namespace Papers.arxiv_2203_07299`):

- **Index-shift witness on $c_0 \cap \ell_2$ (`harmonicInv_isLeast_off_by_one`)**: for $a(i) = (i + 1)^{-1}$ ($i \in \mathbb{N}$), proves `Memℓp a 2`, `Tendsto a atTop (𝓝 0)`, and that for every $j \ge 1$, the set $\{\lambda > 0 : \mu_a(\lambda) \le j\}$ has least element $(j + 1)^{-1}$, whereas the $j$-th largest magnitude `seqRearrangement a (j - 1)` is $j^{-1} \neq (j + 1)^{-1}$.
- **Non-existence of minimum on finite-support sequences in $c_0 \cap \ell_2$ (`singleZero_dist_set_eq_Ioi`)**: for $e_0 = \mathrm{Pi.single}\;0\;1 \in c_0 \cap \ell_2$, proves $\{\lambda > 0 : \mu_{e_0}(\lambda) \le 1\} = (0, \infty)$ and `¬ ∃ m : ℝ, IsLeast {lam : ℝ | 0 < lam ∧ seqDistFun e₀ lam ≤ 1} m`.
- **Amended $0$-based minimum characterization (`isLeast_seqRearrangement`)**: for every $a \in c_0$ (`Tendsto a atTop (𝓝 0)`) and every $0$-based $j \in \mathbb{N}$, proves
  `IsLeast {lam : ℝ | 0 ≤ lam ∧ seqDistFun a lam ≤ (j : ℕ∞)} (seqRearrangement a j)`,
  matching both `TauCeti.decreasingRearrangement` and `Measure.count.decreasingRearrangement` (`seqERearrangement_eq_ofReal`).

## Source & Attribution

- **Title**: *Embedding between Lebesgue and weak Lebesgue sequence spaces is strictly singular*
- **Author(s)**: Jan Lang, Aleš Nekvinda
- **Copyright**: Copyright © 2022 Jan Lang, Aleš Nekvinda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07299 (`arXiv:2203.07299v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For $1 < p < \infty$, the classical Lebesgue sequence space $\ell_p$ embeds continuously and non-compactly into the weak Lebesgue (Marcinkiewicz–Lorentz) sequence space $\ell_{p,\infty}$ consisting of real sequences $u$ whose non-increasing rearrangement $u^*$ satisfies

$$\|u\|_{p,\infty} = \sup_{j \ge 1} j^{1/p} u^*(j) < \infty.$$

Unlike $\ell_p \hookrightarrow \ell_q$ for $p < q$, the embedding $I \colon \ell_p \hookrightarrow \ell_{p,\infty}$ preserves the primary exponent $p$; moreover, $\|\cdot\|_{p,\infty}$ is only a quasi-norm and is normed via Calderón's equivalent maximal rearrangement norm $\|u\|_{(p,\infty)} = \sup_{t > 0} t^{1/p} u^{**}(t)$ (which satisfies $\|u\|_{p,\infty} \le \|u\|_{(p,\infty)} \le \frac{p}{p - 1}\|u\|_{p,\infty}$ for $1 < p < \infty$).

Lang and Nekvinda prove that $I \colon \ell_p \hookrightarrow \ell_{p,\infty}$ is **strictly singular**: its restriction to any closed infinite-dimensional subspace $X \subseteq \ell_p$ fails to be a topological isomorphism onto its range. Their proof combines:

1. **Normalized gliding-hump block vectors (Section 2, Lemma 2.12)**: inside any infinite-dimensional subspace $X \subseteq \ell_p$, and after vanishing on the first $n$ coordinates ($X_n$), one constructs normalized vectors $u \in X_n$ ($\|u\|_p = 1$) whose prefix truncation $v = P_m u$ is supported in $\{n+1, \dots, m\}$, has arbitrarily small $\ell_\infty$ coordinates ($|v(j)| \le \varepsilon$), and carries nearly all of the $\ell_p$ norm ($1 - \delta \le \|v\|_p \le 1$, $\|R_m u\|_p \le \delta$).
2. **Zero-filled block tower & rearrangement control (Section 3, Theorem 3.1)**: iterating the block lemma with rapidly growing block lengths $2 n_{k-1} < n_k$ and coordinate decay $|v_{k+1}(j)| \le \min\{b_k, (n_k - n_{k-1})^{-1/p}\}$ where $b_k = \min\{|v_k(i)| : v_k(i) \neq 0\}$ and $(n_{k+1} - n_k)^{-1/p} \le b_k$, one replaces the zeros of $|v_k|$ on block $I_k$ by $(n_k - n_{k-1})^{-1/p}$ to form $\widetilde{v}_k$ and $\widetilde{z}_N = \sum_{k=1}^N \widetilde{v}_k$. Every entry of $\widetilde{v}_{k}$ dominates every entry of $\widetilde{v}_{k+1}$, so the global rearrangement $(\widetilde{z}_N)^*$ reduces block-by-block to $(\widetilde{v}_k)^*(j - n_{k-1})$. Splitting each block into $j \le 2 n_{k-1}$ and $j > 2 n_{k-1}$ bounds $\|\widetilde{z}_N\|_{p,\infty} \le 2^{1 + 1/p}$ uniformly in $N$, while $\left\|\sum_{k=1}^N u_k\right\|_p \ge (1 - \delta) N^{1/p} - \delta \to \infty$.

### Formalization Scope & Conventions

- **Full coverage of the source paper (`arXiv:2203.07299v1`)**: every formalizable definition, remark, lemma, and theorem in Sections 1–3 is formalized. (Uncompiled scratch notes appearing after `\end{document}` in the arXiv `.tex` source are outside the paper and are not part of the formalization.)
- **Indexing convention**: Lean sequences are indexed by $0$-based `ℕ` (`0, 1, 2, …`), whereas `arXiv:2203.07299v1` uses $1$-based $\mathbb{N} = \{1, 2, \dots\}$. Thus the $1$-based prefix $\{1, \dots, m\}$ is `Set.Iio m`, the $1$-based block $\{n+1, \dots, m\}$ is `Set.Ico n m`, and the $1$-based $j$-th rearranged term corresponds to `(j + 1 : ℝ) ^ (1 / p.toReal) * seqRearrangement u j` for `j : ℕ`.
- **Erratum in Definition 2.4**: documented with compiling counterexamples on $c_0 \cap \ell_2$ in `## Formalization Notes` (`harmonicInv_isLeast_off_by_one` and `singleZero_dist_set_eq_Ioi` in `Preliminaries.lean`).

## Section-to-Module Mapping

| Source item (`arXiv:2203.07299v1`) | Mathematical content | Module | Key Lean declaration(s) |
|:--- |:--- |:--- |:--- |
| Section 1, eq. (1.2) | Non-compactness of the natural embedding $I \colon \ell_p \hookrightarrow \ell_{p,\infty}$ ($1 < p < \infty$) and $p = 2$ witness | `StrictSingularity.lean` | `not_isCompactOperator_lpToWeakLpCLM`, `isStrictlySingular_and_not_compact_lpToWeakLpCLM_two` |
| Section 2, Definition 2.1 | Strictly singular operators via absence of closed infinite-dimensional isomorphic subspaces | `Preliminaries.lean` | `ContinuousLinearMap.IsStrictlySingular`, `isStrictlySingular_iff_no_closed_linearEquiv` |
| Section 2, Definition 2.2 & completeness remark | Sequence Banach function norms, sequence Banach function spaces, and Riesz–Fischer completeness | `Preliminaries.lean` | `IsSeqFunctionNorm`, `SeqBanachFunctionSpace`, `SeqBanachFunctionSpace.instCompleteSpace` |
| Section 2, Definition 2.3 | Equivalent unit-sphere infimum characterization $\inf\{\|Tx\|_Y : x \in Z, \|x\|_X = 1\} = 0$ on all infinite-dimensional subspaces | `Preliminaries.lean` | `isStrictlySingular_iff_sInf_unit_eq_zero` |
| Section 2, Definition 2.4 | Distribution function $\mu_a(\lambda)$ and non-increasing rearrangement $a^*(j)$ (with repaired $0$-based `IsLeast` theorem and formalization notes counterexamples) | `Preliminaries.lean` | `seqDistFun`, `seqERearrangement`, `seqRearrangement`, `isLeast_seqRearrangement`, `harmonicInv_isLeast_off_by_one`, `singleZero_dist_set_eq_Ioi` |
| Section 2, Definition 2.5, Remark 2.6, & eq. (2.1) | Rearrangement $u^\diamond$ with respect to $\mathrm{supp}(u)$ and contiguous-block identity $u^\diamond(j) = u^*(j - n)$ | `Preliminaries.lean` | `supportRearrangement`, `supportRearrangement_orderEmbOfFin`, `supportRearrangement_eq_seqRearrangement_sub` |
| Section 2, Definition 2.7 & triangle-inequality remark | Norms/quasi-norms $\|\cdot\|_p$, $\|\cdot\|_{p,\infty}$, failure of triangle inequality for $\|\cdot\|_{p,\infty}$, and Calderón's equivalent norm $\|\cdot\|_{(p,\infty)}$ | `WeakLpSpace.lean` | `lpSeqENorm`, `weakLpSeqENorm`, `weakLpSeqQuasiNorm`, `exists_weakLpSeqQuasiNorm_add_gt`, `weakLpSeqMaxENorm`, `WeakLpSeq` |
| Section 2, Lemma 2.8 & eq. (2.2) | $\ell_p$ and $\ell_{p,\infty}$ are sequence Banach function spaces, $\ell_p \hookrightarrow \ell_{p,\infty}$ continuously and strictly, and $D_p = 1$ | `WeakLpSpace.lean` | `isSeqFunctionNorm_lpSeqENorm`, `isSeqFunctionNorm_weakLpSeqMaxENorm`, `WeakLpSeq.equivSeqBanachFunctionSpace`, `lpToWeakLpCLM`, `exists_mem_weakLpSeq_not_memℓp`, `embeddingQuasiNormConst`, `embeddingQuasiNormConst_eq_one` |
| Section 2, $P_m$ and $R_m$ | Prefix and tail coordinate truncations on sequences and on $\ell_p$ | `GlidingHump.lean` | `seqPrefix`, `seqTail`, `lpPrefixCLM`, `lpTailCLM` |
| Section 2, Definition 2.9 | Elements of absolutely continuous norm ($u \in X_a$), closedness of $X_a$, and sequence spaces of absolutely continuous norm ($X_a = X$) | `StrictSingularity.lean` | `seqTailBfs`, `HasAbsContinuousElem`, `absContinuousSubspace`, `isClosed_absContinuousSubspace`, `HasAbsContinuousNorm` |
| Section 2, Lemma 2.10 | $\ell_p$ has absolutely continuous norm ($\lim_{m \to \infty} \|R_m u\|_p = 0$), whereas $\ell_{p,\infty}$ does not | `GlidingHump.lean`, `StrictSingularity.lean` | `tendsto_lpTailCLM_zero`, `hasAbsContinuousNorm_lpSeqENorm`, `not_hasAbsContinuousNorm_weakLpSeqMaxENorm` |
| Section 2, Lemma 2.11 | Coordinate-vanishing subspace $X_n \subseteq X$ has $\dim X_n = \infty$ whenever $\dim X = \infty$ | `GlidingHump.lean` | `tailSubspace`, `not_finite_tailSubspace` |
| Section 2, Lemma 2.12 | Normalized gliding-hump block lemma in $X_n$ (proved without requiring closedness of $X$) | `GlidingHump.lean` | `exists_gliding_hump_block` |
| Section 3, Theorem 3.1 (block tower & $\widetilde{z}_N$ estimate) | Inductive gliding-hump tower, zero-filled sequence $\widetilde{z}_N$, inter-block monotonicity, and uniform weak-$\ell_p$ bound | `BlockRearrangement.lean` | `GlidingHumpTower`, `buildGlidingHumpTower`, `filledBlock`, `filledSum`, `filledBlock_antitone_interblock`, `seqRearrangement_filledSum_eq_block`, `weakLpSeqQuasiNorm_filledSum_le`, `norm_lp_sum_u_ge`, `norm_weakLp_sum_u_le` |
| Section 3, Theorem 3.1 (main theorem) | For $1 < p < \infty$, the embedding $\ell_p \hookrightarrow \ell_{p,\infty}$ is strictly singular (plus $p = \infty$ endpoint check) | `StrictSingularity.lean` | `isStrictlySingular_lpToWeakLpCLM`, `not_exists_closed_linearEquiv_lpToWeakLp`, `sInf_unit_weakLp_eq_zero_of_not_finite`, `sInf_unit_weakLpQuasiNorm_eq_zero_of_not_finite`, `weakLpSeq_top_eq_lp_top` |
