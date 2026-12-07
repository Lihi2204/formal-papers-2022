# Formalization of *Baker domain for a transcendental skew-product* (`arXiv:2212.04426v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Ramanpreet Kaur, *Baker domain for a
transcendental skew-product* (`arXiv:2212.04426v2`, 2022), compiled entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Summary of Results

For the transcendental skew-product $F : \mathbb{C}^2 \to \mathbb{C}^2$ defined in Equation (1) by
$$F(z, w) = (e^{-(z + w)} + z + w,\; e^{-2w} + 2w + 1),$$
we prove:
- $F$ is a transcendental skew-product and an open entire map (`SkewProductMap.lean`), and every
  integer-slope point $[m : 1 : 0] \in \ell_\infty \subset \mathbb{C}\mathbb{P}^2$ (in particular
  $[2 : 1 : 0]$ and $[1 : 1 : 0]$) is an essential singularity at infinity for $F$
  (`EssentialSingularity.lean`).
- The forward-invariant domain $L = \bigcup_{\alpha > 1} L_\alpha$ lies in an invariant Fatou
  component $U$ (`bakerDomain`) on which $F^n \to [1 : 1 : 0]$ locally uniformly, proving
  Theorem 1: $F$ possesses a Baker domain (`BakerDomain.lean`).
- $U = A := \bigcup_{n \in \mathbb{N}} F^{-n}(L)$, proving Lemma 4: $L$ is an
  absorbing domain for $U$ (`BakerEscape.lean`, `CompleteInvariance.lean`, `AbsorbingDomain.lean`).
- Every discrepancy observed in the preprint — including the $[2 : 1 : 0]$ vs. $[1 : 1 : 0]$ limit
  in Lemma 1, the diagonal-sequence step in Section 1, the non-plurisubharmonicity
  of $u_n$, and the algebraic step on line 146 in the proof of Lemma 3 — is
  documented with an explicit counterexample theorem and a repaired proof under standard Lean axioms
  in [Formalization Notes](#formalization-notes).

## Module Map

All declarations live in `namespace Papers.arxiv_2212_04426` and are re-exported by
[`Papers/arxiv_2212_04426.lean`](Papers/arxiv_2212_04426/).

| Module | Contents |
| --- | --- |
| [`ProjectiveCP2.lean`](Papers/arxiv_2212_04426/ProjectiveCP2.lean) | Compact metric structure on $\mathbb{C}\mathbb{P}^2$, affine embedding $\mathbb{C}^2 \hookrightarrow \mathbb{C}\mathbb{P}^2$, line at infinity $\ell_\infty$, and chart convergence criteria for $[1 : 1 : 0]$ and $[2 : 1 : 0]$. |
| [`FatouDefs.lean`](Papers/arxiv_2212_04426/FatouDefs.lean) | Transcendental entire maps on $\mathbb{C}^2$, transcendental skew-products, normality of $\mathbb{C}\mathbb{P}^2$-valued families, Fatou and Julia sets, and Cantor diagonalization on $\mathscr{F}(F)$. |
| [`FatouInvariance.lean`](Papers/arxiv_2212_04426/FatouInvariance.lean) | Complete invariance of $\mathscr{F}(F)$ for open entire maps, holomorphic identity principle on $\mathbb{C}\mathbb{P}^2$, convergence propagation on preconnected normal regions, and definitions of Fatou components, essential singularities at infinity, Baker domains, and absorbing domains. |
| [`SkewProductMap.lean`](Papers/arxiv_2212_04426/SkewProductMap.lean) | Definition of $F$ (`skewMap`, Equation (1)), complex differentiability, transcendence, and openness. |
| [`EssentialSingularity.lean`](Papers/arxiv_2212_04426/EssentialSingularity.lean) | Essential singularities $[m : 1 : 0]$ at infinity for $F$ (including $[2 : 1 : 0]$ and $[1 : 1 : 0]$) and counterexample to the Section 1 diagonal-sequence step. |
| [`BakerDomain.lean`](Papers/arxiv_2212_04426/BakerDomain.lean) | Forward-invariant slices $L_\alpha$ and union $L$, Remark growth bounds, telescoping identity for $w_n - z_n$, amended Lemma 1 with $[2 : 1 : 0]$ counterexample, Baker domain $U$, Theorem 1, and absorbing union $A$. |
| [`PlurisubharmonicSeq.lean`](Papers/arxiv_2212_04426/PlurisubharmonicSeq.lean) | Auxiliary potentials $u_n$, uniform bounds $-2 \le u_n \le 0$, Lemma 2, and proof that $u_n$ is not plurisubharmonic on $L$ or $U$ for any $n \in \mathbb{N}$. |
| [`BakerEscape.lean`](Papers/arxiv_2212_04426/BakerEscape.lean) | Direct proof of $U \subseteq A$ via Borel–Carathéodory logarithmic-derivative estimates and cone bounds for `skewSnd`. |
| [`CompleteInvariance.lean`](Papers/arxiv_2212_04426/CompleteInvariance.lean) | Proof of $F^{-1}(U) = U$ and $A \subseteq U$ via shear factorization $F(z, w) = (h(z + w), h(2w) + 1)$, path-connectedness of $F^{-1}(R)$, boundedness of connected preimages, and path-lifting outside critical-value lines. |
| [`AbsorbingDomain.lean`](Papers/arxiv_2212_04426/AbsorbingDomain.lean) | Synthesis proving $U = A$, Lemma 4, Lemma 3, the combined headline theorem, and the line 146 counterexample. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2212_04426`) | Status |
| --- | --- | --- |
| Equation (1) (L38–41) | `skewFst`, `skewSnd`, `skewMap`, `isTranscendentalSkewProduct_skewMap` | Exact |
| Essential singularity at $[2 : 1 : 0]$ (L73–82) | `IsEssentialSingularityAtInfty`, `isEssentialSingularityAtInfty_twoOneZero`, `isEssentialSingularityAtInfty_oneOneZero`, `exists_tendsto_auxEntireH_not_tendsto_skewMap` | Proved (see [Formalization Notes](#formalization-notes) §§1–2) |
| Theorem 1 (L69–71, L112–114) | `isBakerDomain_bakerDomain`, `exists_transcendentalSkewProduct_hasBakerDomain` | Exact (limit $[1 : 1 : 0]$) |
| Domains $L_\alpha$, $L$ & invariance (L84–99) | `invariantSlice`, `invariantSet`, `mapsTo_skewMap_invariantSlice`, `mapsTo_skewMap_invariantSet` | Exact |
| Remark (L100–102) | `re_snd_iterate_gt`, `re_fst_iterate_gt`, `eventually_norm_iterate_ge_on_isCompact` | Exact |
| Lemma 1 (L103–111) | `coord_diff_iterate`, `tendstoUniformlyOn_iterate_oneOneZero_of_isCompact`, `tendstoUniformlyOn_ratio_iterate_one_of_isCompact`, `not_tendsto_embedCP2_iterate_twoOneZero` | Repaired to $[1 : 1 : 0]$ + counterexample ([Formalization Notes](#formalization-notes) §3) |
| Sequence $u_n$ & upper bound (L125–127) | `uBase`, `uIter`, `uIter_nonpos`, `limsup_uIter_le_zero`, `not_isPlurisubharmonicOn_uIter` | Bounds exact + PSH counterexample ([Formalization Notes](#formalization-notes) §4) |
| Lemma 2 (L129–141) | `limsup_uIter_le_neg_one_on_isCompact`, `limsup_uIter_eq_neg_one_of_mem_absorbingUnion` | Exact |
| Lemma 3 (L142–148) | `limsup_uIter_eq_zero_on_sdiff`, `exists_seq_uBase_lt_neg_alpha_not_mem_invariantSlice` | Proved (vacuous since $U = A$) + L146 counterexample ([Formalization Notes](#formalization-notes) §5) |
| Lemma 4 (L149–154) | `bakerDomain_eq_absorbingUnion`, `isAbsorbingDomain_invariantSet`, `exists_transcendentalSkewProduct_hasBakerDomain_with_absorbingDomain` | Exact (direct proof via `BakerEscape` + `CompleteInvariance`) |

## Formalization Notes

This section records mathematical discrepancies observed in the source paper of Ramanpreet
Kaur, *Baker domain for a transcendental skew-product* (`arXiv:2212.04426v2`,
`main.tex`), together with the corresponding counterexamples and
repaired proofs formalized under standard Lean axioms in `namespace Papers.arxiv_2212_04426`. All
headline results of the paper — existence of a Baker domain for $F$ (Theorem 1) and
existence of the absorbing domain $L$ with $U = A$ (Lemma 4) — hold with the repairs
below.

### 1. Swapped quantifiers in the definition of essential singularity at infinity (`main.tex:73`, Section 1)

- **Source text**: Line 73 states that "$[p : q : 0]$ is an essential singularity at infinity if for
  any point $[s : t : 0]$ there exists a sequence $(z_n, w_n) \in \mathbb{C}^2$ converging to
  $[s : t : 0]$ such that $F(z_n, w_n)$ converges to $[p : q : 0]$."
- **Note**: This reverses the roles of $[p : q : 0]$ and $[s : t : 0]$ relative to the cited
  definition in Arosio et al. (*Math. Ann.* 373 (2019), 853–894) and relative to the author's own
  verification immediately below in lines 75–82, which tests a sequence $(\zeta_n, 2\zeta_n)$
  approaching a fixed point on $\ell_\infty$ (intended as $[2 : 1 : 0]$, though
  $(\zeta_n, 2\zeta_n) \to [1 : 2 : 0]$ under $(z, w) \mapsto [z : w : 1]$) whose images under $F$
  are asserted to converge to an arbitrary $[s : t : 0]$.
- **Resolution**: `Papers.arxiv_2212_04426.IsEssentialSingularityAtInfty` (`FatouInvariance.lean`)
  formalizes the standard definition of Arosio et al. used in lines 75–82: $p \in \ell_\infty$ is an
  essential singularity at infinity for $F$ if for every $q \in \ell_\infty$ there is a sequence
  $u_n \in \mathbb{C}^2$ with $u_n \to p$ and $F(u_n) \to q$ in $\mathbb{C}\mathbb{P}^2$.

### 2. Diagonal-sequence step in the verification for $[2 : 1 : 0]$ (`main.tex:75–82`, Section 1)

- **Source text**: Lines 76–81 define $h(\zeta) = (e^{-3\zeta} + 3\zeta - 1)/(4\zeta)$, pick a
  sequence $\zeta_n \to \infty$ with $h(\zeta_n) \to s/t$, and assert that
  $F(\zeta_n, 2\zeta_n) = (h(\zeta_n) 4\zeta_n + 1,\; e^{-4\zeta_n} + 4\zeta_n + 1) \to [s : t : 0]$.
- **Note**: Knowing $h(\zeta_n) \to s/t$ implies $e^{-3\zeta_n} = O(\zeta_n)$ rather than
  $e^{-4\zeta_n} = o(\zeta_n)$; along sequences with $\mathrm{Re}\,\zeta_n \to -\infty$,
  $|e^{-4\zeta_n}| = |e^{-3\zeta_n}|^{4/3}$ dominates $|\zeta_n|$ and forces
  $F(\zeta_n, 2\zeta_n) \to [0 : 1 : 0]$ instead of $[s : t : 0]$.
- **Counterexample**: `Papers.arxiv_2212_04426.exists_tendsto_auxEntireH_not_tendsto_skewMap`
  (`EssentialSingularity.lean`) exhibits an explicit sequence $\zeta_n \to \infty$ with
  $h(\zeta_n) \to 7/4$ for which $F(\zeta_n, 2\zeta_n)$ does not converge to $[7 : 4 : 0]$
  (converging instead to $[0 : 1 : 0]$).
- **Amended proof**: The underlying claim is true.
  `Papers.arxiv_2212_04426.isEssentialSingularityAtInfty_int` proves that every integer-slope
  point $[m : 1 : 0]$ — including $[2 : 1 : 0]$ (`isEssentialSingularityAtInfty_twoOneZero`) and
  $[1 : 1 : 0]$ (`isEssentialSingularityAtInfty_oneOneZero`) — is an essential singularity at
  infinity for $F$.

### 3. Limit point of iterates in Lemma 1 (`main.tex:103–111`, Section 2)

- **Source text**: Lemma 1 states that the iterates of $F$ converge uniformly on
  compact subsets of $L$ to $[2 : 1 : 0]$, and the proof asserts that $w_n / z_n \to 2$ uniformly on
  compact subsets $K \subseteq L$.
- **Note**: On $L$, the second coordinate grows exponentially ($\mathrm{Re}\,w_n \ge 2^n
  \mathrm{Re}\,w_0$), whereas the telescoping identity of line 108 gives
  $w_n - z_n = w_0 - z_0 + n + O(1)$, which grows only linearly. Hence
  $w_n / z_n = 1 + (w_n - z_n) / z_n \to 1$, so the iterates converge to $[1 : 1 : 0]$, not
  $[2 : 1 : 0]$.
- **Counterexample**: `Papers.arxiv_2212_04426.not_tendsto_embedCP2_iterate_twoOneZero` and
  `Papers.arxiv_2212_04426.not_tendstoLocallyUniformlyOn_iterate_twoOneZero` (`BakerDomain.lean`)
  prove that the orbit of $(2, 4) \in L$ does not converge to $[2 : 1 : 0]$.
- **Amended statement and downstream impact**:
  `Papers.arxiv_2212_04426.tendstoUniformlyOn_iterate_oneOneZero_of_isCompact` and
  `Papers.arxiv_2212_04426.tendstoUniformlyOn_ratio_iterate_one_of_isCompact` prove uniform
  convergence of $F^n$ to $[1 : 1 : 0]$ and of $w_n / z_n$ to $1$ on compact subsets of $L$ (and
  locally uniform convergence on $U$ in `tendstoLocallyUniformlyOn_iterate_oneOneZero_bakerDomain`).
  Since $[1 : 1 : 0]$ is an essential singularity at infinity
  (`isEssentialSingularityAtInfty_oneOneZero`), Theorem 1 holds as stated
  (`isBakerDomain_bakerDomain`, `exists_transcendentalSkewProduct_hasBakerDomain`).

### 4. Claimed plurisubharmonicity of the auxiliary sequence $u_n$ (`main.tex:125–127`, Section 2)

- **Source text**: Lines 125–127 define $u_n : U \to \mathbb{R}$ by
  $u_n(z_0, w_0) = -(\mathrm{Re}\,w_n - \mathrm{Re}\,z_n) / (|w_n| + |z_n|) - 1$ and state that
  $u_n$ is a sequence of plurisubharmonic functions on $U$.
- **Note**: For every $n \in \mathbb{N}$, $u_n$ fails to be plurisubharmonic on $L$ and
  hence on $U$. Restricting $u_n$ to the complex line $\zeta \mapsto (2 + \zeta, 4)$ in $L$, the
  second coordinate $W_n = \mathrm{skewSnd}^n(4) > 1$ is constant while the first coordinate
  $Z_n(\zeta)$ satisfies $Z_n(0) = X_n \in [2, W_n)$, $W_n \le 2 X_n$, and $Z_n'(0) > 0$. The Levi
  diagonal evaluates to $|Z_n'(0)|^2 (W_n^2 - X_n^2 - 4 W_n X_n) / (4 X_n (W_n + X_n)^3) < 0$.
- **Counterexample**: `Papers.arxiv_2212_04426.not_isPlurisubharmonicOn_uIter_invariantSet` and
  `Papers.arxiv_2212_04426.not_isPlurisubharmonicOn_uIter` (`PlurisubharmonicSeq.lean`).

### 5. Algebraic deduction in the proof of Lemma 3 (`main.tex:146–147`, Section 2)

- **Source text**: Line 146 assumes that for some $(z_0, w_0) \in U \setminus A$, $\alpha_1 > 0$,
  and $N \in \mathbb{N}$, $u_n(z_0, w_0) < -\alpha_1$ for all $n \ge N$, rewrites this as
  $\mathrm{Re}\,w_n - \mathrm{Re}\,z_n \ge (\alpha_1 - 1)(|w_n| + |z_n|)$, and concludes from
  $|z_n|, |w_n| \to \infty$ that $\mathrm{Re}\,w_n - \mathrm{Re}\,z_n > \alpha_2 > 1$ for
  sufficiently large $n$.
- **Note**: For $0 < \alpha_1 \le 1$, the coefficient $\alpha_1 - 1$ is non-positive, so
  $(\alpha_1 - 1)(|w_n| + |z_n|)$ does not diverge to $+\infty$ as $|z_n|, |w_n| \to \infty$.
- **Counterexample**: `Papers.arxiv_2212_04426.exists_seq_uBase_lt_neg_alpha_not_mem_invariantSlice`
  (`AbsorbingDomain.lean`) witnesses the failure of this deduction using $\alpha_1 = 1/2$ and
  $(z_n, w_n) = (n + 1, n + 1)$.
- **Amended proof of Lemmas 3 and 4**: Bypassing the plurisubharmonic argument of lines 118–154,
  `BakerEscape.lean` proves $U \subseteq A$ (`bakerDomain_subset_absorbingUnion`) via
  Borel–Carathéodory logarithmic-derivative bounds and cone estimates for `skewSnd`, while
  `CompleteInvariance.lean` proves $F^{-1}(U) = U$ (`preimage_bakerDomain_eq`) and $A \subseteq U$
  (`absorbingUnion_subset_bakerDomain`) via shear factorization and path-lifting outside the
  critical-value lines. Combining both inclusions yields $U = A$ (`bakerDomain_eq_absorbingUnion`),
  establishing Lemma 4 (`isAbsorbingDomain_invariantSet`) and Lemma 3
  (`limsup_uIter_eq_zero_on_sdiff`, on the empty set $U \setminus A$).

## Source & Attribution

- **Title**: *Baker Domain for a transcendental skew-product*
- **Author(s)**: Ramanpreet Kaur
- **Copyright**: Copyright © 2022 Ramanpreet Kaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04426 (`arXiv:2212.04426v2`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
