# Multiple Packing: Lower Bounds via Infinite Constellations (`arXiv:2211.04407`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled LaTeX sources `multipack-ppp-journal-mod2.tex` and `unbdd.tex` of `arXiv:2211.04407` (*Multiple Packing: Lower Bounds via Infinite Constellations*, Yihan Zhang and Shashank Vatedka; `NOTICE` omits the `arXiv` `vN` revision suffix, `arxiv_metadata.json` is absent, and the staged sources pin the IEEE Transactions on Information Theory 2023 journal source, `DOI: 10.1109/tit.2023.3260950`). Each entry cites the compiled source location, states the discrepancy under the paper's standing assumptions, and points to a compiling counterexample and amended theorem in `Papers.arxiv_2211_04407`.

### 1. Missing Compactness / Tail-Gap and Continuity Hypotheses in Laplace's Method (`multipack-ppp-journal-mod2.tex:578-592`, )

- **Compiled statement**: Theorem  states that if $f : \mathbb{R}^d \to \mathbb{R}$ is $C^2$ on $\mathcal{A} \subset \mathbb{R}^d$ with a unique global minimizer $\vec{t}^* \in \mathrm{int}(\mathcal{A})$, $(\mathrm{Hess}\,f)(\vec{t}^*) \succ 0$, and $g(\vec{t}) > 0$, then
  $$\int_{\mathcal{A}} g(\vec{t})\,\mathrm{e}^{-M f(\vec{t})}\,\mathrm{d}\vec{t} \stackrel{M\to\infty}{\asymp} \mathrm{e}^{-M f(\vec{t}^*)}\left(\frac{2\pi}{M}\right)^{d/2} \frac{g(\vec{t}^*)}{\sqrt{\det((\mathrm{Hess}\,f)(\vec{t}^*))}}.$$
- **Discrepancies**:
  1. Without compactness of $\mathcal{A}$ (or a global tail gap away from $\vec{t}^*$ together with exponential integrability for some $M_0$), the integral need not even be finite.
  2. Pointwise positivity of $g$ without continuity at $\vec{t}^*$ allows changing $g(\vec{t}^*)$ on the null set $\{\vec{t}^*\}$, altering the right-hand side without changing the integral.
- **Lean counterexamples**:
  - `Papers.arxiv_2211_04407.not_integrableOn_laplace_univ_without_gap` (`Defs.lean`, backed by `Asymptotics.not_integrableOn_mvLaplace_without_tail_gap` in `CompactInteriorMin.lean`): on $\mathcal{A} = \mathbb{R}^1$ with $f(t) = 1 - \mathrm{e}^{-\|t\|^2}$ and $g(t) = 1$, $0 \in \mathrm{int}(\mathcal{A})$ is the strict global minimizer with positive-definite Hessian, yet $g(t)\,\mathrm{e}^{-M f(t)}$ is non-integrable on $\mathcal{A}$ for every $M \in \mathbb{R}$.
  - `Papers.arxiv_2211_04407.not_isEquivalent_laplace_discontinuous_amplitude` (`Defs.lean`, backed by `Asymptotics.not_isEquivalent_mvLaplace_discontinuous` in `CompactInteriorMin.lean`): on $\mathcal{A} = \overline{B}(0, 1) \subset \mathbb{R}^1$ with $f(t) = \|t\|^2$ and $g(t) = 2$ at $t = 0$ and $1$ elsewhere, all literal hypotheses hold yet the left-hand side is asymptotically half the right-hand side.
- **Formalized statement**: `Papers.arxiv_2211_04407.isEquivalent_laplace_interior_min` (`Defs.lean`) and `Asymptotics.isEquivalent_mvLaplace_interior_min` / `Asymptotics.isEquivalent_mvLaplace_interior_min_of_isCompact` (`CompactInteriorMin.lean`), adding compactness of $\mathcal{A}$ (or tail gap + $M_0$-integrability), continuity/integrability of $g$, and continuity of $g$ at $\vec{t}^*$ with $g(\vec{t}^*) > 0$ (plus $d \ge 1$).

### 2. Unnormalized Optimal Radii and Gauge Convexity (`multipack-ppp-journal-mod2.tex:766-770, 865, 874, 888`, , )

- **Compiled statements**:
  1.  (lines 865 and 874) defines the squared list-decoding radii at rate $R$ as
     $$\overline{\mathrm{rad}}_L^2(R) \coloneqq \limsup_{n\to\infty}\sup_{\mathcal{C}\subseteq\mathbb{R}^n : R(\mathcal{C})\ge R}\overline{\mathrm{rad}}_L^2(\mathcal{C}), \qquad \mathrm{rad}_L^2(R) \coloneqq \limsup_{n\to\infty}\sup_{\mathcal{C}\subseteq\mathbb{R}^n : R(\mathcal{C})\ge R}\mathrm{rad}_L^2(\mathcal{C}),$$
     without dividing $\overline{\mathrm{rad}}_L^2(\mathcal{C})$ or $\mathrm{rad}_L^2(\mathcal{C})$ by the blocklength $n$, and line 888 asserts that bounding $C_{L-1}(N)$ (resp. $\overline{C}_{L-1}(N)$) is equivalent to bounding $\mathrm{rad}_L^2(R)$ (resp. $\overline{\mathrm{rad}}_L^2(R)$).
  2.  (lines 766–770) lets the rate gauge $\mathcal{B} \subset \mathbb{R}^n$ be any centrally symmetric connected compact set with nonempty interior, without requiring convexity or $0 \in \mathcal{B}$.
- **Note**: For every fixed $L \ge 2$ and real rate $R \in \mathbb{R}$, achievable packing radii scale linearly in $n$ ($> nN$ for $N > 0$ satisfying $R_{\mathrm{PPP}}(L, N) > R$), so the unnormalized `limsup` over $n$ diverges to $+\infty$ and cannot stand in finite equivalence with $C_{L-1}(N)$ or $\overline{C}_{L-1}(N)$. Separately, without convexity, a centrally symmetric connected compact set with nonempty interior in $\mathbb{R}^2$ need not even contain $0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2211_04407.unnormalizedOptAvgRadSq_eq_top` and `Papers.arxiv_2211_04407.unnormalizedOptChebyshevRadSq_eq_top` (`MainBounds.lean`): prove that for every $L \ge 2$ and every $R \in \mathbb{R}$, both literal unnormalized quantities `unnormalizedOptAvgRadSq L (R : EReal)` and `unnormalizedOptChebyshevRadSq L (R : EReal)` equal `⊤`.
  - `Papers.arxiv_2211_04407.exists_isAdmissibleGauge_zero_notMem` (`Defs.lean`): the closed annulus $\overline{B}(0, 2) \setminus B(0, 1) \subset \mathbb{R}^2$ satisfies all literal conditions of  yet omits $0$.
- **Formalized statement**: `optAvgRadSq` and `optChebyshevRadSq` (`Defs.lean`) divide `codeAvgRadSq n L C` and `codeChebyshevRadSq n L C` by $n$, restoring the exact radius–capacity equivalence in `le_optAvgRadSq_of_lt_avgRadListDecodingCapacity`, `le_avgRadListDecodingCapacity_of_lt_optAvgRadSq`, `le_optChebyshevRadSq_of_lt_listDecodingCapacity`, `le_listDecodingCapacity_of_lt_optChebyshevRadSq`, `optAvgRadSq_ge_ppp`, and `optChebyshevRadSq_le_eliasBassalygo` (`MainBounds.lean`).

### 3. Gauge Choice and Finiteness in Space-Fraction Density Equivalence (`multipack-ppp-journal-mod2.tex:905-910`, )

- **Compiled statement**: Theorem  states that for any $N > 0$, $L \in \mathbb{Z}_{\ge 2}$, and any $(N, L - 1)$-multiple packing $\mathcal{C} \subset \mathbb{R}^n$, $\Delta(\mathcal{C}) \stackrel{n\to\infty}{\asymp} R(\mathcal{C}) + \frac{1}{2}\ln(2\pi\mathrm{e}N)$, where $R(\mathcal{C})$ in  allows arbitrary admissible gauges (such as cubes or Euclidean balls).
- **Note**: For sparse packings concentrated along rapidly growing coordinate shells, the Euclidean-ball packing rate `ballPackingRate` and the hypercube packing rate `cubePackingRate` can differ strictly; moreover, multiplicative asymptotic equivalence $\sim$ requires finite rates (whereas empty or super-dense configurations can have rate $-\infty$, or finite-dimensional $R(\mathcal{C}) + \frac{1}{2}\ln(2\pi\mathrm{e}N) = 0$ would break $\sim$ without the Elias–Bassalygo upper bound gap).
- **Lean counterexample**: `Papers.arxiv_2211_04407.exists_multiplePacking_ballPackingRate_ne_cubePackingRate` (`Density.lean`) constructs an explicit $(1, 1)$-multiple packing $\mathcal{C} \subset \mathbb{R}^2$ built from sparse corner grid blocks on shells $R_k = 100^{2^{k+1}}$ satisfying `ballPackingRate 2 C < cubePackingRate 2 C`.
- **Formalized statement**: `Papers.arxiv_2211_04407.isEquivalent_spaceFractionDensity` (`EliasBassalygo.lean`, building on `exists_tendsto_zero_spaceFractionDensity_diff` in `Density.lean`), stated using the Euclidean-ball rate `ballPackingRate` matched by the proof and finite sequence rates $r_n \in \mathbb{R}$ (automatically bounded strictly below $-\frac{1}{2}\ln(2\pi\mathrm{e}N)$ via `limsup_ballPackingRate_le_eliasBassalygo`).

### 4. Uniqueness in Centroid-Moment Representation of Chebyshev Radius (`multipack-ppp-journal-mod2.tex:1008-1014`,  part (3))

- **Compiled statement**: Part (3) of Theorem  for Chebyshev radii states that for every $L \in \mathbb{Z}_{\ge 2}$ and $\vec{x}_1, \dots, \vec{x}_L \in \mathbb{R}^n$, there exists a *unique* $1 \le q \le \infty$ such that
  $$\mathrm{rad}^2(\vec{x}_1, \dots, \vec{x}_L) = \left(\frac{1}{L}\sum_{i=1}^L \|\vec{x}_i - \bar{\vec{x}}\|_2^{2q}\right)^{1/q}, \qquad \bar{\vec{x}} = \frac{1}{L}\sum_{i=1}^L \vec{x}_i.$$
- **Note**: Whenever all distances $\|\vec{x}_i - \bar{\vec{x}}\|_2$ are equal across $i \in [L]$ (including non-degenerate lists of distinct points, such as any antipodal pair $(-\vec{e}_0, \vec{e}_0)$ in $\mathbb{R}^n$, or any regular simplex), the power mean equals $\|\vec{x}_1 - \bar{\vec{x}}\|_2^2 = \mathrm{rad}^2(\vec{x}_1, \dots, \vec{x}_L)$ for *every* $q \in [1, \infty]$, so $q$ is not unique.
- **Lean counterexample**: `Papers.arxiv_2211_04407.not_unique_centroidMomentRadSq_fin2` (`Radius.lean`): for any $n \ge 1$, the distinct antipodal pair $x = (-e_0, e_0)$ in $\mathbb{R}^n$ satisfies `centroidMomentRadSq q x = listChebyshevRadSq x = 1` for all $q \in [1, \infty]$.
- **Formalized statement**: unconditional existence `exists_centroidMomentRadSq_eq_listChebyshevRadSq` and sharp uniqueness whenever $\|\vec{x}_i - \bar{\vec{x}}\|_2$ is nonconstant across $i \in [L]$ in `existsUnique_centroidMomentRadSq_eq_of_nonconstant_dist` (`Radius.lean`).

### 5. Sign discrepancy and False $K$-Uniformity in `lemma:avg_rad_exponent`, plus Radius Typo in `lemma:finitecodebook_avgrad` (`multipack-ppp-journal-mod2.tex:1258-1263, 1277-1286`)

- **Compiled statements**:
  1.  (lines 1277–1286) states that for $\vec{X}_1, \dots, \vec{X}_L$ drawn i.i.d. uniformly from $\mathcal{A} = [-K, K]^n$,
     $$\mathbb{P}(\overline{\mathrm{rad}}^2(\vec{X}_1, \dots, \vec{X}_L) \le nN) = \mathrm{e}^{n E(K) + o(n)},$$
     where the $o(n)$ term is claimed to be independent of $K$ and $E(K) = \frac{L-1}{2}\ln\frac{L-1}{2\pi\mathrm{e}NL} - \frac{1}{2}\ln L + (L-1)\ln(2K)$.
  2.  (line 1259) describes $\mathcal{C}_K$ as "having minimum average squared radius at least $\sqrt{nN}$".
- **Discrepancies**:
  1. Because $E(K) \to +\infty$ as $K \to \infty$, the sign $+n E(K)$ in  yields $\mathrm{e}^{n E(K) + o(n)} \to +\infty > 1$ for large $K$ (the proof in `\eqref{eqn:expt-bad}` at line 1538 uses the negated exponent $-n E(K)$).
  2. Even after correcting the exponent to $-n E(K)$, the $o(n)$ remainder cannot be chosen independent of $K$: for fixed $N = 2$ and $L = 2$, taking $K = 1$ puts the entire support $[-1, 1]^n$ within pairwise distance $2\sqrt{n}$, so the probability equals $1$ for every $n \ge 1$ while $E(1) = \frac{1}{2}\ln\frac{1}{4\pi\mathrm{e}} < 0$, making $\mathrm{e}^{-n E(1)} \to +\infty$.
  3. Line 1259 writes $\sqrt{nN}$ for the *squared* average radius threshold, whereas `\eqref{eqn:avg-rad-bd}`, , and `unbdd.tex` require average *squared* radius $> nN$.
- **Lean counterexamples**:
  - `Papers.arxiv_2211_04407.not_avgRadExponent_pos_sign` (`QuadFormLDP.lean`): for every $L \ge 2$ and $N > 0$, there exists $K > 0$ with $E(K) > 0$ such that the probability tends to $0$ as $n \to \infty$ while equality with $\mathrm{e}^{n E(K) + \mathrm{err}(n)}$ fails for every $\mathrm{err}(n) = o(n)$.
  - `Papers.arxiv_2211_04407.prob_avgRadSq_le_eq_one_and_avgRadExponent_neg` (`QuadFormLDP.lean`): at $L = 2, N = 2, K = 1$, the probability equals $1$ for every $n \ge 1$ while `avgRadExponent 2 2 1 < 0`, and no $K$-independent sequence $\mathrm{err}(n) = o(n)$ can match $\mathrm{e}^{-n E(K) + \mathrm{err}(n)}$ for all $K > 0$.
- **Amended formulations**: fixed-$K$ Cramér LDP `tendsto_inv_mul_log_prob_listAvgRadSq_le`, large-$K$ rate convergence `tendsto_cramerRateNeg_sub_log`, the non-asymptotic universal Chernoff tail bound `measure_pi_listAvgRadSq_le_exp_bound` proving $\mathbb{P}_K(\overline{\mathrm{rad}}^2 \le nN) \le \mathrm{e}^{-n E(K)}$ for every $n \ge 1, L \ge 2, K > 0, N > 0$ (`QuadFormLDP.lean`), and `exists_expurgated_finiteCodebook_avgRad` (`MainBounds.lean`) proving `n * N < finsetAvgRadSq S` for every $L$-subset $S \subseteq \mathcal{C}_0$.

### 6. Missing Factor of $2$ in Periodic Tiling Lattice (`unbdd.tex:7`)

- **Compiled statement**: `unbdd.tex` line 7 defines $\mathcal{C}_\infty \coloneqq \mathcal{C}_n + (n^2 + n^{0.6})\mathbb{Z}^n$ for $\mathcal{C}_n \subseteq [-n^2, n^2]^n$, while line 9 describes this as leaving a gap of width $2 n^{0.6}$ between adjacent translates and line 13 normalizes the density by $|[-(n^2+n^{0.6}), (n^2+n^{0.6})]^n| = (2(n^2+n^{0.6}))^n$.
- **Note**: Because the cube $[-n^2, n^2]^n$ has sidelength $2 n^2$, tiling with period $n^2 + n^{0.6}$ causes adjacent copies of $[-n^2, n^2]^n$ to overlap heavily for all $n \ge 2$ (points from distinct translates can collide at distance $0$), falsifying the cross-tile separation $\ge 2 n^{0.6}$ on line 23.
- **Lean counterexample**: `Papers.arxiv_2211_04407.exists_overlap_undoubled_tiling_shift` (`PeriodicTiling.lean`) exhibits, for every $n \ge 2$, vectors $u_1, u_2 \in [-n^2, n^2]^n$ and distinct integer shifts $z_1 \ne z_2 \in \mathbb{Z}^n$ satisfying $u_1 + (n^2 + n^{3/5}) z_1 = u_2 + (n^2 + n^{3/5}) z_2$.
- **Formalized statement**: `periodicTiling K W C₀` (`PeriodicTiling.lean`) uses the doubled shift period $2(K + W)$ (matching lines 9 and 13 of `unbdd.tex`), yielding `isAvgRadMultiplePacking_periodicTiling`, `cubePackingRate_periodicTiling`, and `exists_periodic_avgRadMultiplePacking_rate_ge` (`MainBounds.lean`).

### 7. Equivalence of Multiple Packing and Strict Code Chebyshev Radius Fails for Infinite Codes (`multipack-ppp-journal-mod2.tex:870`, )

- **Compiled statement**: Line 870 asserts that for a code $\mathcal{C} \subseteq \mathbb{R}^n$, $(L - 1)$-list-decodability (`IsMultiplePacking n N L C`) is equivalent to $\mathrm{rad}_L^2(\mathcal{C}) > nN$, where `\eqref{eqn:rad-code}` defines $\mathrm{rad}_L^2(\mathcal{C}) = \min_{\mathcal{L} \in \binom{\mathcal{C}}{L}} \mathrm{rad}^2(\mathcal{L})$.
- **Note**: For unbounded/infinite codes $\mathcal{C} \subseteq \mathbb{R}^n$ (the main setting of Section II), the code Chebyshev radius `codeChebyshevRadSq n L C` is an infimum over finite $L$-subsets rather than an attained minimum. Consequently, while `ENNReal.ofReal (n * N) < codeChebyshevRadSq n L C` always implies `IsMultiplePacking n N L C`, the converse can fail when every $L$-subset strictly exceeds $nN$ yet the infimum equals $nN$.
- **Lean counterexample**: `Papers.arxiv_2211_04407.exists_isMultiplePacking_codeChebyshevRadSq_eq` (`Defs.lean`): for every $n \ge 1$ and $N > 0$ (e.g., $n = 1, N = 1, L = 2$, yielding $\mathcal{C} = \{10k\} \cup \{10k + 2 + (k + 1)^{-1}\} \subset \mathbb{R}^1$ with `codeChebyshevRadSq 1 2 C = 1`), the infinite code $\mathcal{C} = \{M k e_0\} \cup \{(M k + 2\sqrt{nN} + (k + 1)^{-1}) e_0\}$ ($M = 10(\sqrt{nN} + 1)$) satisfies `IsMultiplePacking n N 2 C` while `codeChebyshevRadSq n 2 C = ENNReal.ofReal (n * N)`.
- **Amended formulations**: `Papers.arxiv_2211_04407.isMultiplePacking_iff_lt_codeChebyshevRadSq_of_finite` (`isMultiplePacking_iff_lt_codeChebyshevRadSq`) for finite codes $\mathcal{C}$, `Papers.arxiv_2211_04407.isMultiplePacking_iff_forall_finsetChebyshevRadSq_gt` (universal strict $L$-subset characterization valid for arbitrary codes $\mathcal{C}$), and `Papers.arxiv_2211_04407.isMultiplePacking_of_lt_codeChebyshevRadSq` (unconditional sufficiency) in `Defs.lean`.

## Source & Attribution

- **Title**: *Multiple Packing:Lower Bounds via Infinite Constellations*
- **Author(s)**: Yihan Zhang, Shashank Vatedka
- **Copyright**: Copyright © 2023 Yihan Zhang, Shashank Vatedka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04407 (`arXiv:2211.04407v2`); DOI: https://doi.org/10.1109/tit.2023.3260950; IEEE Transactions on Information Theory (Rank #113)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the compiled LaTeX sources
`multipack-ppp-journal-mod2.tex`
and `unbdd.tex` for `arXiv:2211.04407`
(note that `NOTICE` omits the `arXiv` `vN` revision suffix,
`arxiv_metadata.json` is absent, and the staged files pin the IEEE Transactions on Information
Theory 2023 journal source, `DOI: 10.1109/tit.2023.3260950`).

- **Formalized mathematical scope**:
  - Preliminaries: injective $C^1$ Jacobian change of variables ( via `FinslerGeometry.jacobianMatrix`), multivariate Laplace's method at nondegenerate interior minima ( via `TauCeti.hessianMatrix`), and univariate Cramér large deviation bounds.
  - Basic definitions and representations: admissible gauges, normalized logarithmic density (hypercube `cubePackingRate` and Euclidean-ball `ballPackingRate`), standard and average-radius $(N, L - 1)$-multiple packings, capacities $C_{L-1}(N)$ and $\overline{C}_{L-1}(N)$, normalized optimal radii, space-fraction density equivalence, the smallest-enclosing-ball vs. circumscribed-sphere geometric remarks (`multipack-ppp-journal-mod2.tex:809–814`), and all six Chebyshev and average-radius representations.
  - Lower bound via infinite constellations ( and `unbdd.tex`): Helmert orthogonal diagonalization of $I_L - L^{-1}J_L$, fiberwise integral reduction over $U^\top [-1, 1]^L$ and Laplace asymptotics, Cramér large deviation asymptotics and universal Chernoff tail bound, finite-codebook random coding with expurgation, period-doubled infinite lattice tiling (`periodicTiling`), and the main lower bound
    $$\overline{C}_{L-1}(N) \ge \frac{1}{2}\ln\frac{L - 1}{2\pi\mathrm{e}NL} - \frac{1}{2(L - 1)}\ln L$$, together with the $L = 2$ Minkowski specialization, comparison against the Blachman–Few lower bound (`\eqref{eqn:compare-lb-bf-unbdd}`), and $N = 0$ capacity divergence.
  - Upper bounds, large-$L$ capacity, and duality (, `\eqref{eqn:compare-eb-unbdd}`,  item (2), line 888): Euclidean list-decoding Plotkin bound, Elias–Bassalygo upper bound, explicit $O(\varepsilon^{-1}\ln\varepsilon^{-1})$ achievability and $e^{\Omega(n\varepsilon)}$ converse, large-$L$ coincidence $\overline{C}_{\mathrm{LD}}(N) = C_{\mathrm{LD}}(N) = \frac{1}{2}\ln\frac{1}{2\pi\mathrm{e}N}$, and radius–capacity duality.
- **Non-theorem prose, open questions, and plots**:
  - Figures 1–2 (`fig/LDUnbdd.pdf`, `fig/PPPEB.pdf`) are purely numerical comparison plots of the closed-form analytic expressions (`\eqref{eqn:compare-lb-ppp}`, `\eqref{eqn:compare-lb-bf-unbdd}`, `\eqref{eqn:compare-eb-unbdd}`, `\eqref{eqn:compare-ld-cap-unbdd}`); the underlying formulas and ordering inequalities are proved analytically.
  - Section 7 item (1) (, $\ell_p$ multiple packing) is stated in prose as an open research problem; Section 7 item (2) ($\overline{C}_{\mathrm{LD}}(N) = C_{\mathrm{LD}}(N)$) is proved (`avgRadLargeListCapacity_eq_largeListCapacity`).
- **Formalization notes**: Seven statement discrepancies in the compiled TeX are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure

| File | Scope |
|:--- |:--- |
| [`PaperLib/Analysis/Asymptotics/MultivariateLaplace/CompactInteriorMin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Asymptotics/MultivariateLaplace/CompactInteriorMin.lean) | Paper-independent $C^2$ Peano Taylor expansion, spectral Hessian positivity, multivariate Laplace asymptotics at interior minima, 2D Gaussian benchmark, and sharpness counterexamples |
| [`Papers/arxiv_2211_04407.lean`](Papers/arxiv_2211_04407/) | Root export umbrella for `Papers.arxiv_2211_04407` |
| [`Defs.lean`](Papers/arxiv_2211_04407/Defs.lean) | Preliminaries, admissible gauges, packing rates, radii, packing predicates, infinite-code line 870 counterexample, capacities, and normalized optimal radii |
| [`Radius.lean`](Papers/arxiv_2211_04407/Radius.lean) | Pairwise average-radius formulas, simplex minimax duality, smallest-enclosing-ball vs. circumsphere remark (`lines 809–814`), $p$-norm limits, and centroid-moment representation |
| [`Density.lean`](Papers/arxiv_2211_04407/Density.lean) | Space-fraction density (`\eqref{eqn:density-unbdd-frac-space}`), ball-volume asymptotics, sandwich bounds, and gauge-dependence counterexample |
| [`HelmertMatrix.lean`](Papers/arxiv_2211_04407/HelmertMatrix.lean) | Centering matrix $A = I_L - L^{-1}J_L$ and orthonormal Helmert matrix $U$ (`\eqref{eqn:matrix-u}`) |
| [`HelmertLaplace.lean`](Papers/arxiv_2211_04407/HelmertLaplace.lean) | Change of variables to $U^\top[-1, 1]^L$, fiber integration (`\eqref{eqn:to-be-cont-lap}`), and Laplace asymptotics |
| [`PeriodicTiling.lean`](Papers/arxiv_2211_04407/PeriodicTiling.lean) | Expurgation lemma, period-doubled tiling (`periodicTiling`), packing preservation, rate formula, and undoubled-period overlap counterexample |
| [`EliasBassalygo.lean`](Papers/arxiv_2211_04407/EliasBassalygo.lean) | Euclidean Plotkin bound, Elias–Bassalygo upper bound (`\eqref{eqn:compare-eb-unbdd}`), space-fraction equivalence, and large-$L$ exponential converse |
| [`QuadFormLDP.lean`](Papers/arxiv_2211_04407/QuadFormLDP.lean) | Cramér LDP for centering quadratic forms, large-$K$ exponent limit, non-asymptotic Chernoff bound, and formalization note counterexamples for  |
| [`MainBounds.lean`](Papers/arxiv_2211_04407/MainBounds.lean) | Finite-codebook construction, infinite-constellation lower bound, large-$L$ capacity theorems, radius–capacity duality, and unnormalized-radius divergence disproof |
