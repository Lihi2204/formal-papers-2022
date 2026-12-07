# A Derivative-Hilbert Operator Acting on Dirichlet Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yun Xu, Shanli Ye, and Zhihui Zhou,
*A Derivative-Hilbert operator Acting on Dirichlet spaces* (`arXiv:2207.08368`).

## Formalization Notes

- **Finite-measure hypothesis (`[IsFiniteMeasure μ]` / `μ([0, 1)) < ∞`) relative to `main.tex:108,146,255` (`arXiv:2207.08368`)**: Although `main.tex:38,62,108,146,255` states the ambient measure as a "positive Borel measure on $[0, 1)$", the proof at `main.tex:167` explicitly assumes a *finite* positive Borel measure on $[0, 1)$. Without finiteness of the total mass $\mu_0 = \mu([0, 1)) < \infty$, a $\sigma$-finite atomic measure such as $\sum_{k=0}^\infty \delta_{2^{-(k+1)}}$ satisfies $\mu_n = (2^n - 1)^{-1} = o(n^{-s})$ as $n \to \infty$ for every $s > 0$, yet $\mu_0 = +\infty$ renders $\mathcal{DH}_\mu(1)(0) = \mu_0 = +\infty$ undefined. Because Lean's Bochner integral totalizes non-integrable functions to `0` (`integral_undef`) and `Measure.real` maps `⊤` to `0`, the Lean formalization adds `[IsFiniteMeasure μ]` to the moment, well-definedness, boundedness, compactness, and auxiliary-operator theorems (and guards the underlying predicates in `Defs.lean` with `μ (Set.Ico (0 : ℝ) 1) < ⊤` or `ENNReal` bounds) so moments $\mu_n = \int_{[0, 1)} t^n\,d\mu(t)$ are genuine finite integrals.
- **Proof-level test family `g_t` replacing `f_t` at the Bergman endpoint $\alpha = 2$ (`main.tex:221,312`, `arXiv:2207.08368`)**: In the necessity proofs `(iii) ⇒ (i)` of Theorems 2.2 and 2.3 (`main.tex:221,312`), the source introduces $f_t(z) = (1 - t^2)^{1 - \alpha/2} \sum_{n=0}^\infty t^n z^n$ and asserts $\|f_t\|_{\mathcal{D}_\alpha}^2 \approx 1$. At the endpoint $\alpha = 2$ (the Bergman space $\mathcal{D}_2 = A^2$), however, $\|f_t\|_{\mathcal{D}_2}^2 = \sum_{n=0}^\infty (n+1)^{-1} t^{2n} = -t^{-2}\log(1 - t^2) \to +\infty$ as $t \to 1^-$. The Lean formalization (`Boundedness.lean`, `Compactness.lean`) replaces this proof-level test family with the Bergman-adapted family $g_t(z) = (1 - t^2)^{2 - \alpha/2} \sum_{n=0}^\infty (n+1) t^n z^n$ (`testFun`), which stays uniformly bounded in $\mathcal{D}_\alpha$ (`norm_testFun_le`) and converges weakly to `0` as $t \to 1^-$ (`tendsto_clm_testFunTotal_zero`) for all $0 < \alpha \le 2$, establishing every theorem statement (including $\alpha = \beta = 2$) as stated.
- **Minor proof-level indexing/notation typos (`main.tex:235,274`, `arXiv:2207.08368`)**: `main.tex:235` writes $\|\mathcal{DH}_\mu\|_{\mathcal{D}_\beta}^2 \|f_t\|_{\mathcal{D}_\beta}^2$ for $\|\mathcal{DH}_\mu\|_{\mathcal{D}_\alpha \to \mathcal{D}_\beta}^2 \|f_t\|_{\mathcal{D}_\alpha}^2$, and `main.tex:274` writes $|\mu_m| < \varepsilon n^{-(2-(\beta-\alpha)/2)}$ for $m > N$; both are formalized cleanly in `Boundedness.lean` and `Compactness.lean` without altering any theorem statements.

## Source & Attribution

- **Title**: *A Derivative-Hilbert operator Acting on Dirichlet spaces*
- **Author(s)**: Yun Xu, Shanli Ye, Zhihui Zhou
- **Copyright**: Copyright © 2022 Yun Xu, Shanli Ye, Zhihui Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08368 (`arXiv:2207.08368v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, identities, lemmas, theorems, and corollaries in
`main.tex` (`arXiv:2207.08368`) are formalized for finite positive Borel measures `[IsFiniteMeasure μ]`
in `namespace Papers.arxiv_2207_08368` on canonical shared carriers
(`Complex.WeightedHardySpace`, `Complex.DiskBergmanSpace 2`, `MeasureTheory.Measure ℝ`, and
`IsCompactOperator`).

## Module Overview

- `Papers/arxiv_2207_08368.lean`: Top-level export module.
- `Papers/arxiv_2207_08368/BergmanBridge.lean`: Parseval isometric bridge between
  `Complex.WeightedHardySpace` with weight $(n + 1)^{-1}$ and `Complex.DiskBergmanSpace 2`.
- `Papers/arxiv_2207_08368/Defs.lean`: Dirichlet spaces $\mathcal{D}_\alpha$, isometric
  identification $\mathcal{D}_1 \simeq H^2$, diagonal isometries $V_\alpha$ and $T_\beta$,
  moments $\mu_n = \int_{[0, 1)} t^n\,d\mu(t)$, Hankel entries $\mu_{n,k} = \mu_{n+k}$,
  $s$-Carleson and vanishing $s$-Carleson measures on $[0, 1)$, and the formal operators
  $\mathcal{H}_\mu$ and $\mathcal{DH}_\mu$ (guarded against infinite-measure totalization).
- `Papers/arxiv_2207_08368/BergmanDefs.lean`: isometric identification $\mathcal{D}_2 \simeq A^2$
  with `Complex.DiskBergmanSpace 2` and Bergman-space boundedness predicate.
- `Papers/arxiv_2207_08368/LayerCake.lean`: layer-cake identity
  $\mu_n = n \int_0^1 t^{n-1} \mu([t, 1))\,dt$ for finite positive Borel measures on $[0, 1)$.
- `Papers/arxiv_2207_08368/WellDefined.lean`: Theorem 2.1 (well-definedness of $\mathcal{DH}_\mu$
  on $\mathcal{D}_\alpha$), power-series representation and derivative relation
  $\mathcal{DH}_\mu(f)(z) = (z\mathcal{H}_\mu(f)(z))'$ on $\mathbb{D}$, and shifted $O(\cdot)$ /
  $o(\cdot)$ moment characterizations for finite measures.
- `Papers/arxiv_2207_08368/CarlesonMoments.lean`: Carleson-to-moment implications $(i) \Rightarrow
  (ii)$ for both Carleson and vanishing Carleson measures.
- `Papers/arxiv_2207_08368/HomogeneousKernel.lean`: Lemma 2.1 (Hardy–Littlewood–Pólya Theorem 318
  under both monotonicity hypotheses $(iii)$ and $(iii')$, plus its $H^2$ form), real Beta-function
  identities on $(0, 1)$ and $(0, \infty)$, and specialization to the Dirichlet kernel
  $K_{\alpha,\beta}(x, y)$.
- `Papers/arxiv_2207_08368/PowerSeriesEstimates.lean`: Weighted power-series summation bounds
  $\sum_{n=0}^\infty (n + 1)^p r^n \asymp (1 - r)^{-(p + 1)}$.
- `Papers/arxiv_2207_08368/TestFun.lean`: Uniform test family
  $g_t(z) = (1 - t^2)^{2 - \alpha/2} \sum_{n=0}^\infty (n + 1) t^n z^n \in \mathcal{D}_\alpha$
  ($0 < \alpha \le 2$) and the Carleson tail lower bound via $\mathcal{DH}_\mu(g_t)$.
- `Papers/arxiv_2207_08368/Boundedness.lean`: Auxiliary operator $S_\mu$ on $H^2$ with tail
  $\ell^2$ bounds, factorization $\mathcal{DH}_\mu = T_\beta \circ S_\mu \circ V_\alpha$,
  Theorem 2.2, and Corollary 2.1 on $A^2$.
- `Papers/arxiv_2207_08368/Compactness.lean`: Finite-rank truncation approximation of $S_\mu$,
  weak convergence $g_t \rightharpoonup 0$ in $\mathcal{D}_\alpha$, and Theorem 2.3.
- `Papers/arxiv_2207_08368/Witnesses.lean`: Finite-measure non-vacuity and sharpness witnesses
  (`lebesgueUnitIco_bounded_not_compact` and `diracHalf_compact_and_bergman_bounded`).
- `Papers/arxiv_2207_08368/InfiniteMeasureWitnesses.lean`: Infinite-measure rejection witnesses
  (`infiniteDirac_not_valid` and `atomicInfMeasure_not_valid`).
- `Papers/arxiv_2207_08368/SplitMonotoneWitness.lean`: Concrete non-antitone witness for
  `IsSplitMonotoneOnIoi` (`isSplitMonotoneOnIoi_witness`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2207_08368`) |
|:--- |:--- |
| Derivative identity (`main.tex:72`) | `derivHilbertOpFun_eq_deriv_mul_hankelOpFun` |
| Theorem 2.1 (, `main.tex:107-121`) | `derivHilbert_wellDefined` |
| Lemma 2.1 (, `main.tex:124-144`) | `hardy_littlewood_polya_thm318`, `hardy_littlewood_polya_thm318_hardySpace` |
| Beta identities (`main.tex:157-162`) | `realBeta_eq_gamma_div`, `integral_Ioi_rpow_div_one_add_rpow` |
| Layer-cake identity (`main.tex:169`) | `moment_eq_mul_integral_tail` |
| Theorem 2.2 (, `main.tex:145-244`) | `derivHilbert_bounded_tfae`, `isBoundedDerivHilbert_iff_isCarlesonMeasure`, `isBoundedDerivHilbert_iff_moment_isBigO`, `isBoundedDerivHilbert_of_moment_isBigO` |
| Corollary 2.1 (`main.tex:248-251`) | `derivHilbert_bounded_bergman_iff` |
| Theorem 2.3 (`main.tex:254-326`) | `derivHilbert_compact_tfae`, `isCompactDerivHilbert_iff_isVanishingCarlesonMeasure`, `isCompactDerivHilbert_iff_moment_isLittleO`, `isCompactDerivHilbert_of_moment_isLittleO` |
