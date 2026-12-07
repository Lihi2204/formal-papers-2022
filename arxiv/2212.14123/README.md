# Comparison Results for Gromov-Wasserstein and Gromov-Monge Distances

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Comparison Results for Gromov-Wasserstein and Gromov-Monge
Distances* (`arXiv:2212.14123v3`) by Facundo Mémoli and Tom Needham. All paper declarations reside
in `namespace Papers.arxiv_2212_14123`.

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing
Facundo Mémoli and Tom Needham, *Comparison Results for Gromov-Wasserstein and Gromov-Monge
Distances*, `arXiv:2212.14123v3` (`mainFinal.tex`), together with
verified counterexamples on genuine carriers and the corresponding sharp formalized statements. All
paper declarations live in `namespace Papers.arxiv_2212_14123`.

---

### 1. Metric Completeness in Zero-Distance Rigidity for Metric Measure Spaces

- **Source location (`arXiv:2212.14123v3`)**: Section 2.1, line 240, and Section 2.2, Theorem 1
  (bullets 1 and 2, `mainFinal.tex` lines 358–363), together with
  Definition 2.1 (`mainFinal.tex` lines 213–217).
- **Statement note**: Definition 2.1 defines a measure network $(X, \omega_X, \mu_X)$ over a Polish
  topological space $X$ (separable and completely metrizable) with a fully supported Borel
  probability measure $\mu_X$, and defines a metric measure space $(X, d_X, \mu_X) \in \mathsf{M}$
  as the specialization where $d_X$ is a metric generating the topology of $X$ (without requiring
  $d_X$ itself to be Cauchy-complete; compare Section 4.3, line 762, where arbitrary Polish subsets
  $X \subset \mathbb{R}^n$ inherit the restricted Euclidean distance). Line 240 states that weakly
  isomorphic metric measure spaces are strongly isomorphic, and Theorem 1 (bullets 1 and 2) states
  that on $\mathsf{M}_p$ (respectively $\mathsf{M}$), $\mathrm{GW}_p(\mathcal{X}, \mathcal{Y}) = 0$
  (respectively $\mathrm{GM}_p(\mathcal{X}, \mathcal{Y}) = 0$) holds if and only if $\mathcal{X}$
  and $\mathcal{Y}$ are strongly isomorphic (citing Sturm, *The Space of Spaces*, Mem. Amer. Math.
  Soc. 290, 2023, Proposition 1.12, where metric measure spaces are assumed Cauchy-complete).
  Without Cauchy completeness of $(X, d_X)$ and $(Y, d_Y)$, an open Polish subspace can embed
  isometrically and measure-preservingly as a dense conull subset of its compact completion: both
  $\mathrm{GW}_p$ and $\mathrm{GM}_p$ vanish, whereas no distance-preserving bijection exists
  because any surjective isometry is a homeomorphism.
- **Counterexample (`Papers/arxiv-2212.14123/LawvereExamples.lean`)**:
  Let $\mathcal{X} = ((0, 1), |\cdot|, \lambda|_{(0,1)})$ (`openUnitIntervalMM`) and
  $\mathcal{Y} = ([0, 1], |\cdot|, \lambda|_{[0,1]})$ (`closedUnitIntervalMM`). Both are Polish
  topological spaces whose standard Euclidean metrics generate their topologies, carry fully
  supported Borel probability measures, and belong to $\mathsf{M}_p$ for every $p \in [1, \infty]$
  (`hasFiniteSize_openUnitIntervalMM`, `hasFiniteSize_closedUnitIntervalMM`). The inclusion
  $(0, 1) \hookrightarrow [0, 1]$ is isometric and measure-preserving, giving
  $\mathrm{GM}_p(\mathcal{X}, \mathcal{Y}) = 0$ and
  $\mathrm{GW}_p(\mathcal{X}, \mathcal{Y}) = 0$ for all $p \in [1, \infty]$
  (`gmEDist_openUnitIntervalMM_closedUnitIntervalMM`,
  `gwEDist_openUnitIntervalMM_closedUnitIntervalMM`), yet $\mathcal{X}$ and $\mathcal{Y}$ are not
  strongly isomorphic (`not_areStronglyIsomorphic_openUnitIntervalMM_closedUnitIntervalMM`).
- **Amended statements (`Papers/arxiv-2212.14123/LawvereExamples.lean`)**:
  Adding `[CompleteSpace M] [CompleteSpace N]` restores the equivalences for all nonzero
  $p \in (0, \infty]$:
  - `PolishMetricMeasureSpace.areWeaklyIsomorphic_iff_areStronglyIsomorphic`
  - `PolishMetricMeasureSpace.gwEDist_eq_zero_iff_areStronglyIsomorphic`
  - `PolishMetricMeasureSpace.gmEDist_eq_zero_iff_areStronglyIsomorphic`

  Keeping `PolishMetricMeasureSpace` faithful to Definition 2.1 without baking in `CompleteSpace`
  preserves full generality for Sections 3 and 4 (including non-closed Polish subsets of
  $\mathbb{R}^n$ in Section 4.3).

---

### 2. Markov Threshold Factor in the Quantitative Correspondence Lemma

- **Source location (`arXiv:2212.14123v3`)**: Section 4.3, Lemma 4.4 (equations (2)–(3) and
  proof line 804, `mainFinal.tex` lines 780–811).
- **Statement note**: For bounded metric measure spaces $\mathcal{X}, \mathcal{Y}$ with
  $M = \max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$ and
  $\mathrm{GM}_p^{\mathrm{em}}(\mathcal{X}, \mathcal{Y}) \le \epsilon M$ ($\epsilon \le 1$),
  Lemma 4.4 claims the existence of $X_\epsilon \subset X$, $Y_\epsilon = \phi(X_\epsilon) \subset
  Y$, $R_\epsilon \in \mathcal{R}(X_\epsilon, Y_\epsilon)$, and $\phi \in \mathcal{T}(\mu_X, \mu_Y)$
  satisfying simultaneously
  $$\min\{\mu_X(X_\epsilon), \mu_Y(Y_\epsilon), \pi_\phi(R_\epsilon)\} \ge 1 - \epsilon^{p/2}
  \quad\text{and}\quad
  \sup_{(x,y),(x',y') \in R_\epsilon} |d_X(x, x') - d_Y(y, y')| \le \epsilon^{1/2} M.$$
  In the proof (`mainFinal.tex` line 800), $R_\epsilon$ is defined with cutoff
  $d_Z(x, \phi(x)) \le \epsilon^{1/2} M / 2$; on the complement $X \setminus X_\epsilon$ one has
  $d_Z(z, \phi(z))^p > 2^{-p} \epsilon^{p/2} M^p$, whereas line 804 omits the factor $2^{-p}$ (and
  also assumes a transport map attains the infimum $\mathrm{GM}_p^{\mathrm{em}}$ at equality).
- **Counterexample (`Papers/arxiv-2212.14123/EuclideanCorrespondence.lean`)**:
  Take $p = 2$ and two-point bounded Euclidean metric measure spaces in $\mathbb{R}^1$:
  $\mathcal{X} = \{0, 1\}$ with uniform measure (`counterexampleEuclX`, $\mathrm{diam}(X) = 1$)
  and $\mathcal{Y} = \{0, 1/5\}$ with uniform measure (`counterexampleEuclY`,
  $\mathrm{diam}(Y) = 1/5$), so $M = 1$. Translating $\mathcal{Y}$ by $+2/5$ in $\mathbb{R}^1$
  yields $\mathrm{GM}_2^{\mathrm{em}}(\mathcal{X}, \mathcal{Y}) \le 2/5 < 11/25 = \epsilon M$ for
  $\epsilon = 11/25 \le 1$ (`gmEmbedEDist_counterexampleEucl_lt`). However,
  $1 - \epsilon^{p/2} = 14/25 > 1/2$ forces $X_\epsilon = X$, on which every correspondence has
  pairwise distance distortion at least $1 - 1/5 = 4/5 > \sqrt{11/25} = \epsilon^{1/2} M$
  (`not_exists_unscaled_euclidean_lemma`).
- **Amended statements and downstream impact (`Papers/arxiv-2212.14123/EuclideanCorrespondence.lean`, `Papers/arxiv-2212.14123/EuclideanComparison.lean`)**:
  Under the strict infimum bound $\mathrm{GM}_p^{\mathrm{em}}(\mathcal{X}, \mathcal{Y}) <
  \epsilon M$ ($1 \le p < \infty$, bounded $\mathcal{X}, \mathcal{Y}$), both sharp Markov trade-offs
  are proved:
  - Cutoff $\epsilon^{1/2} M / 2$: mass $\ge 1 - 2^p \epsilon^{p/2}$ and distortion
    $\le \epsilon^{1/2} M$ (`exists_correspondence_of_gmEmbedEDist_lt`).
  - Cutoff $\epsilon^{1/2} M$: mass $\ge 1 - \epsilon^{p/2}$ and distortion
    $\le 2 \epsilon^{1/2} M$ (`exists_correspondence_two_mul_of_gmEmbedEDist_lt`).

  Propagating the $2^p$ factor into the proof of Theorem 6 (`mainFinal.tex` lines 769–775)
  contributes only a constant factor of $2$ after taking $1/p$-th
  roots, so **Theorem 6 holds unconditionally as stated** with an explicit dimension-only constant
  $c_n = 4 + 3 a_n$ (`gmEmbedEDist_le_isoMongeEDist_and_le`,
  `isoMongeEDist_le_mul_gmEmbedEDist_rpow`, `isoMongeEDist_le_ofReal_diam_mul_gmEmbedEDist_rpow`).

## Source & Attribution

- **Title**: *Comparison Results for Gromov-Wasserstein and Gromov-Monge Distances*
- **Authors**: Facundo Mémoli, Tom Needham
- **Source**: [https://arxiv.org/abs/2212.14123](https://arxiv.org/abs/2212.14123)
  (formalized from `arXiv:2212.14123v3`, `mainFinal.tex`; initial
  e-print posted 2022-12-28)
- **Source License**: Creative Commons CC0 1.0 Universal Public Domain Dedication
  ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/),
  legal code:
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)),
  dedicated to the public domain by the authors via arXiv (`SOURCE_LICENSE.txt`).
- **Disclaimer of Warranties**: Pursuant to Section 4(c) of the CC0 1.0 Universal legal code, the
  source work is provided "as-is", without warranties or representations of any kind.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2212.14123/`,
  `Papers/arxiv-2212.14123.lean`, and the accompanying documentation (`README.md`) are
  an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original authors of the source paper.

## Mathematical Scope

Every theorem, proposition, lemma, and quantitative example in `arXiv:2212.14123v3` is formalized in
Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no
extra axioms or external megatheorems, and no open-conjecture hypotheses:

1. **Measure networks, metric measure spaces, and Lawvere/pseudometric structure** (Section 2):
   Polish measure networks $\mathcal{X} = (X, \omega_X, \mu_X)$ and metric measure spaces
   $(X, d_X, \mu_X)$, strong and weak isomorphism, couplings and induced graph plans, Wasserstein
   and Monge $p$-distances ($p \in [1, \infty]$), Gromov-Wasserstein ($\mathrm{GW}_p$) and
   Gromov-Monge ($\mathrm{GM}_p$) distances, optimal coupling attainment, $p$-size identities against
   the one-point space, Theorem 1, Proposition 2.15, and the finite positive-GM weak-isomorphism
   witness of Example 2.16.
2. **Equality of $\mathrm{GM}_p$ and $\mathrm{GW}_p$ on non-atomic spaces** (Section 3.1):
   strict Borel measure-space isomorphism onto the unit square $([0, 1]^2, \lambda^2)$
   (Lemma 3.2), distance invariance on model spaces (Lemma 3.4), weak approximation of couplings by
   measure-preserving maps (Lemma 3.5), weak continuity of $p$-distortion on finite-size couplings,
   and Theorem 2 ($\mathrm{GM}_p(\mathcal{X}, \mathcal{Y}) = \mathrm{GW}_p(\mathcal{X},
   \mathcal{Y})$ for $p \in [1, \infty)$).
3. **Discrete uniform spaces and positive-definite network functions** (Section 3.2):
   divisibility characterization $\mathrm{GM}_p(\mathcal{X}, \mathcal{Y}) < \infty \iff n \mid m$
   and equal-cardinality symmetry (Proposition 3.7), and realization of $\mathrm{GW}_2$ by a
   measure-preserving bijection for symmetric positive definite kernels via Gram/Cholesky
   factorization and Birkhoff's theorem (Proposition 3.8).
4. **Mass-splitting characterization on metric measure spaces** (Section 3.3):
   pullback pseudometrics, mass splittings, Theorem 3 ($\mathrm{GW}_p(\mathcal{X}, \mathcal{Y}) =
   \inf_{\mathcal{Z}} \mathrm{GM}_p(\mathcal{Z}, \mathcal{Y})$), and the one-point vs. two-point
   splitting calculation (Example 3.11).
5. **Joint-embedding formulations $\mathrm{GW}_p^{\mathrm{em}}$ and $\mathrm{GM}_p^{\mathrm{em}}$**
   (Sections 4.1–4.2):
   equivalence with Sturm's transportation distance and metric couplings, non-atomic equality
   $\mathrm{GW}_p^{\mathrm{em}} = \mathrm{GM}_p^{\mathrm{em}}$ via Pratelli's theorem
   (Theorem 4), general comparison $\frac{1}{2}\mathrm{GM}_p \le \mathrm{GM}_p^{\mathrm{em}}$ with
   equality at $p = \infty$ (Theorem 5), and discrete-simplex ($\Delta_n$) non-bi-Lipschitz and
   factor-$1/2$ tightness examples (Examples 4.1–4.2 and Remark 4.3).
6. **Euclidean metric measure spaces and isometry-invariant Monge distance** (Section 4.3):
   quantitative correspondence extraction (Lemma 4.4), the
   Alestalo–Trotsenko–Väisälä Euclidean isometric approximation theorem
   (`PaperLib.Geometry.Euclidean.IsometricApproximation`), and bi-Hölder equivalence
   $\mathrm{GM}_p^{\mathrm{em}}(\mathcal{X}, \mathcal{Y}) \le
   \mathrm{M}_p^{\mathrm{iso}}(\mathcal{X}, \mathcal{Y}) \le
   M^{3/4} c_n \mathrm{GM}_p^{\mathrm{em}}(\mathcal{X}, \mathcal{Y})^{1/4}$ in $\mathbb{R}^n$
   (Theorem 6).

Two minor statement discrepancies in `arXiv:2212.14123v3` (metric completeness in Theorem 1 bullets
1–2 and a factor of $2^p$ in Markov's inequality in Lemma 4.4, which leaves Theorem 6 unchanged) are
documented with verified Lean counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Module | Main Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv-2212.14123.lean` | Re-exports all paper modules |
| Section 2 (`§2.1–2.2`) | `Papers/arxiv-2212.14123/Defs.lean` | `MeasureNetwork`, `PolishMetricMeasureSpace`, `StrongIso`, `AreWeaklyIsomorphic`, `couplings`, `mongeEDist` |
| Section 2 (`§2.2`) | `Papers/arxiv-2212.14123/Distances.lean` | `couplingDistortion`, `mapDistortion`, `gwEDist`, `gmEDist`, `netSize`, `HasFiniteSize`, strong-iso invariance |
| Section 2 (`§2.2`) | `Papers/arxiv-2212.14123/LawvereExamples.lean` | `IsLawvereMetric`, Theorem 1 (`gwEDist = 0` / `gmEDist = 0`), `(0, 1)` vs. `[0, 1]` counterexample, Proposition 2.15, Example 2.16 |
| Section 3 (`§3.1`) | `Papers/arxiv-2212.14123/ModelSpaces.lean` | Unit-square and unit-interval model spaces (`modelSquare`, `modelInterval`), Lemmas 3.2, 3.4, and 3.5 |
| Section 3 (`§3.1`) | `Papers/arxiv-2212.14123/NonAtomic.lean` | Weak continuity of `couplingDistortion`, Theorem 2 (`gmEDist_eq_gwEDist_of_nullSingleton`), non-vacuity and sharpness witnesses |
| Section 3 (`§3.2`) | `Papers/arxiv-2212.14123/DiscreteUniform.lean` | `IsFiniteUniform`, `IsFiniteUniformOfCard`, Proposition 3.7 (`gmEDist_lt_top_iff_dvd`, equal-cardinality symmetry) |
| Section 3 (`§3.2`) | `Papers/arxiv-2212.14123/DiscretePosDef.lean` | `IsSymmPosDef`, Proposition 3.8 (`exists_measurePreserving_mapDistortion_two_eq_gwEDist`), 3-point SPD examples |
| Section 3 (`§3.3`) | `Papers/arxiv-2212.14123/MassSplitting.lean` | `pullbackDist`, `MassSplitting`, Theorem 3 (`gwEDist_eq_iInf_massSplitting`), Example 3.11 |
| Section 4 (`§4.1`) | `Papers/arxiv-2212.14123/Embedding.lean` | `gwEmbedEDist`, `gmEmbedEDist`, Sturm/metric-coupling characterizations, Theorem 4 (`gwEmbedEDist_eq_gmEmbedEDist`) |
| Section 4 (`§4.2`) | `Papers/arxiv-2212.14123/EmbeddingComparison.lean` | Theorem 5 (`half_mul_gmEDist_le_gmEmbedEDist`), `DiscreteSimplex`, Examples 4.1 & 4.2, Remark 4.3 |
| Section 4 (`§4.3`) | `Papers/arxiv-2212.14123/EuclideanCorrespondence.lean` | `EuclideanMetricMeasureSpace`, `isoMongeEDist`, amended Lemma 4.4 & two-point counterexample |
| Section 4 (`§4.3`) | `Papers/arxiv-2212.14123/EuclideanComparison.lean` | `euclideanGMConst`, Theorem 6 (`gmEmbedEDist_le_isoMongeEDist_and_le`), planar witness |
