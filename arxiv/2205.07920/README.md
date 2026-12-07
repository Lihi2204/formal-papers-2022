# An Extension to Basis-Hypervectors for Learning from Circular Data in Hyperdimensional Computing (`arXiv:2205.07920v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, algorithms, and theorems in Igor Nunes, Mike Heddes, Tony Givargis, and Alexandru Nicolau, *An Extension to Basis-Hypervectors for Learning from Circular Data in Hyperdimensional Computing* (`arXiv:2205.07920v1`).

## Formalization Notes

The notes below record statement discrepancies identified between the compiled LaTeX source of `arXiv:2205.07920v1` and the exact mathematical identities satisfied by the constructions in the paper.

### 1. Step Size in Deterministic Disjoint-Flip Level Hypervectors

- **Source location**: `content/levelHVs.tex`, Section 4, line 5.
- **Note**: The text states that generating $m$ level hypervectors $\mathbf{L} = \{L_1, \dots, L_m\}$ from a uniform $d$-dimensional vector $L_1$ by flipping $d / (2m)$ fresh bits at each step causes the endpoint vectors $L_1$ and $L_m$ to share exactly $d / 2$ bits (normalized Hamming distance $1 / 2$).
- **Resolution**: Because there are $m - 1$ transitions from $L_1$ to $L_m$, flipping $d / (2m)$ disjoint bits per transition flips $(m - 1) d / (2m) < d / 2$ bits total. Achieving $\delta(L_1, L_m) = 1 / 2$ requires flipping $s = d / (2(m - 1))$ disjoint bits per transition, matching the target formula $\Delta^{i,j} = \frac{j - i}{2(m - 1)}$ in Section 4.2 (`content/levelHVs.tex`, line 43). In `Papers/arxiv_2205_07920/LevelHypervectors.lean`, `deterministicLevel` is parameterized by the per-step flip count $s$, and `normalizedHammingDist_deterministicLevel_eq_target` establishes $\delta(L_i, L_j) = \Delta^{i,j}$ when $d = 2(m - 1)s$.

### 2. Cosine Angular Distance vs. Piecewise-Linear Cyclic Expected Distance

- **Source location**: `content/circularHVs.tex`, Section 5.1, lines 21–24.
- **Note**: The source states the target expected normalized Hamming distance for circular hypervectors $\mathbf{C} = \{C_1, \dots, C_m\}$ as
  $$\mathbb{E}[\delta(C_i, C_j)] = \frac{1}{2}\rho\left((i - 1)\frac{2\pi}{m}, (j - 1)\frac{2\pi}{m}\right), \qquad \rho(\alpha, \beta) = \frac{1}{2}(1 - \cos(\alpha - \beta)).$$
- **Resolution**: Under the two-phase construction in Section 5.1 (, `content/circularHVs.tex`, lines 33–45) built from Algorithm 1 level hypervectors on the first half-circle ($m = 2h$), each transition step changes the expected normalized Hamming distance linearly by $1 / m$, so the realized expected normalized Hamming distance is the piecewise-linear cyclic distance
  $$\mathbb{E}[\delta(C_i, C_j)] = \frac{\min(|j - i|, m - |j - i|)}{m}$$
  (`expected_normalizedHammingDist_circular` in `Papers/arxiv_2205_07920/CircularHypervectors.lean`). The two formulas agree when $i = j$ (both equal $0$), when $|j - i| = m / 2$ (both equal $1 / 2$), and for all pairs when $m \in \{2, 4\}$, but differ for $m \ge 6$: for instance, when $m = 6$, $i = 0$, and $j = 1$ (0-indexed), $\frac{1}{2}\rho(0, \pi / 3) = \frac{1}{8}$ whereas $\frac{\min(1, 5)}{6} = \frac{1}{6}$ (proved in `targetCircularCosDist_ne_linear_six`).

## Source & Attribution

- **Title**: *An Extension to Basis-Hypervectors for Learning from Circular Data in Hyperdimensional Computing*
- **Author(s)**: Igor Nunes, Mike Heddes, Tony Givargis, Alexandru Nicolau
- **Copyright**: Copyright © 2022 Igor Nunes, Mike Heddes, Tony Givargis, and Alexandru Nicolau (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2205.07920 (`arXiv:2205.07920v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2205_07920` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **`Papers.arxiv_2205_07920.Basic`** (Sections 2–4.1):
  - Binary hyperspace $\mathcal{H} = \{0, 1\}^d$ (`Hypervector d := Fin d → Bool`), normalized Hamming distance $\delta(A, B) \in [0, 1]$ (`normalizedHammingDist`), and similarity $1 - \delta(A, B)$ (`hypervectorSimilarity`) with metric properties.
  - Elementwise XOR binding (`bind`), commutativity, associativity, self-inverse law $A \otimes (A \otimes B) = B$, and Hamming distance invariance.
  - Coordinate-wise majority bundling (`bundle`), odd-arity XOR distributivity over bundling (`bind_bundle_of_odd`), and prototype minimum-average-distance optimality (`avg_normalizedHammingDist_bundle_le`).
  - Cyclic shift permutations $\Pi^k$ (`cyclicShift`), group law, Hamming isometry, and sequence encoding (`encodeSequence`).
  - HDC classification (`classPrototypes`, `classifyHypervector`, `classify`) and regression (`regressionMemory`, `regressLevelIndex`, `regress`, `regress_single_sample`) training and inference rules.
  - Uniform real-interval quantization grid $\xi_i = a + (i - 1)\frac{b - a}{m - 1}$ (`levelGridPoint`, `quantizeIndex`) with half-step quantization error bound (`abs_sub_levelGridPoint_quantizeIndex_le`), and Shannon information content $\mathscr{I}(\varepsilon) = \log_2(1/\mathbb{P}(\varepsilon))$ (`shannonInfoContent`, `shannonInfoContent_orthogonal_lt_quasiOrthogonal`).

- **`Papers.arxiv_2205_07920.LevelHypervectors`** (Section 4):
  - Target expected normalized Hamming distance $\Delta^{i,j} = \frac{j - i}{2(m - 1)}$ (`targetLevelDist`, `targetLevelSymmDist`).
  - Classical disjoint-flip level hypervectors (`deterministicLevel`, `normalizedHammingDist_deterministicLevel_eq_target`).
  - Bit-flipping Markov chain transition probabilities (`flipAwayProb`, `flipBackProb`) and unique closed-form solution to the tridiagonal expected absorption-time recurrence (`IsAbsorptionTimeRecurrence`, `absorptionExpectedTime_isRecurrence`, `absorptionExpectedTime_unique`).
  - Product probability space (`CoordSample`, `coordMeasure`, `levelSampleMeasure`), Algorithm 1 interpolation filters (`levelThreshold`, `algorithm1Level`), and **Proposition 1** proving $\mathbb{E}[\delta(L_i, L_j)] = \Delta^{i,j}$ (`expected_normalizedHammingDist_algorithm1`, `expected_normalizedHammingDist_algorithm1_symm`, `expected_normalizedHammingDist_algorithm1_endpoints`).

- **`Papers.arxiv_2205_07920.CircularHypervectors`** (Section 5.1):
  - Angular distance $\rho(\alpha, \beta) = \frac{1}{2}(1 - \cos(\alpha - \beta))$ (`angularDist`), equidistant angular grid (`circularAngle`), and comparison between cosine angular distance and piecewise-linear cyclic distance (`targetCircularCosDist`, `targetCircularLinearDist`, `targetCircularCosDist_ne_linear_six`).
  - Two-phase circular-hypervector construction (`transitionHV`, `circularHV`), Phase-2 transition recurrence (`circularHV_phase2_rec`), endpoint transition folding $C_{m/2 + 1} = C_1 \otimes \bigotimes_{i=1}^{m/2} T_i$ (`circularHV_half_eq_foldl`), and antipodal distance invariance $\delta(C_s, C_{h+s}) = \delta(L_0, L_h)$ (`circularHV_antipodal_normalizedHammingDist`).
  - Exact expected circular Hamming distance $\mathbb{E}[\delta(C_i, C_j)] = \frac{\min(|j - i|, 2h - |j - i|)}{2h}$ (`expected_normalizedHammingDist_circular`), antipodal quasi-orthogonality (`expected_normalizedHammingDist_circular_antipodal`), and odd-cardinality subset extraction (`circularHVOddSubset`, `expected_normalizedHammingDist_circularOddSubset`).

- **`Papers.arxiv_2205_07920.RandomnessTradeoff`** (Sections 5.2 & 6.3):
  - Trade-off hyperparameter $r \in [0, 1]$, transition count per block $n = r + (1 - r)(m - 1)$ (`transitionsPerBlock`), and stacked modular thresholds $\tau_l = 1 - \frac{(l - 1) \bmod n}{n}$ (`concatLevelThreshold`).
  - Stacked multi-block level hypervectors (`rConcatLevel`), exact reduction to Algorithm 1 at $r = 0$ (`rConcatLevel_zero_interior`), and exact reduction to independent random hypervectors at $r = 1$ (`rConcatLevel_one_of_lt_one`).
  - Pairwise quasi-orthogonality $\mathbb{E}[\delta(X_i, X_j)] = 1/2$ for all $i \neq j$ in the $r = 1$ random limit for both level hypervectors (`expected_normalizedHammingDist_randomBasis`) and circular hypervectors (`expected_normalizedHammingDist_circular_random`).
  - Normalized accuracy error $\frac{1 - \alpha}{1 - \bar{\alpha}}$ (`normalizedAccuracyError`).

Empirical dataset evaluations in Section 6 (`content/experiments.tex`, Tables 1–2 and empirical benchmark plots on JIGSAWS, Beijing air quality, and Mars Express telemetry) are empirical experiments rather than mathematical theorems and are not formalized.
