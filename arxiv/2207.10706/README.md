# From Schwartz Space to Mellin Transform (`arXiv:2207.10706v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mateusz Krukowski, *"From Schwartz space to Mellin transform"* (`arXiv:2207.10706v1`, submitted 2022-07-21). All definitions, lemmas, propositions, theorems, and corollaries of `main.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor statement and proof discrepancies were identified in `main.tex` (`arXiv:2207.10706v1`, submitted 2022-07-21) during formalization. Each discrepancy is resolved in the Lean 4 development under standard Lean axioms.

### 1. Sign of the peak-node recurrence in Lemma 4

- **Source location**: `main.tex`, Section 2, Lemma 4, item 6 (line 252) and proof (line 264).
- **Note**: Item 6 defines the evaluation nodes recursively by $t_1 := -1/2$ and $t_{\beta+1} := 2 t_\beta + 1$ and asserts $\eta^{(\beta)}(t_\beta) = 2^{\binom{\beta+1}{2}}$ for all $\beta \in \mathbb{N}$. With $t_{\beta+1} = 2 t_\beta + 1$, one obtains $t_\beta = 2^{\beta-2} - 1$ for all $\beta \ge 1$; in particular, $t_2 = 0$, where $\eta''(0) = 0 \ne 2^{\binom{3}{2}} = 8$, $t_3 = 1$ lies on the boundary of $[-1, 1]$ (outside $(-1, 1)$), and $t_\beta > 1$ lies strictly outside the support $[-1, 1]$ of $\eta$ for all $\beta \ge 4$.
- **Lean witness**: `Papers.arxiv_2207_10706.iteratedDeriv_two_superBump_zero` proves `iteratedDeriv 2 superBump 0 = 0`.
- **Resolution**: In the inductive step (line 264), evaluating $\eta^{(\beta+1)}(t_{\beta+1}) = 2^{\beta+1}(\eta^{(\beta)}(2 t_{\beta+1} + 1) - \eta^{(\beta)}(2 t_{\beta+1} - 1))$ requires $2 t_{\beta+1} + 1 = t_\beta$, i.e., $t_{\beta+1} = (t_\beta - 1)/2 = -1 + 2^{-(\beta+1)}$. This corrected sequence is formalized as `Papers.arxiv_2207_10706.superBumpNode` (`superBumpNode (β - 1)` for $\beta \ge 1$), and `Papers.arxiv_2207_10706.iteratedDeriv_superBump_node` proves $\eta^{(\beta)}(t_\beta) = 2^{\binom{\beta+1}{2}}$ for all $\beta \ge 1$.

### 2. Weight bound for negative exponents in Theorem 5

- **Source location**: `main.tex`, Section 2, Theorem 5, proof (line 313).
- **Note**: On $\mathrm{supp}(f_m) = [m^{-1/(\beta_n+1)}, 3 m^{-1/(\beta_n+1)}]$, line 313 bounds $x^\alpha \le 3^{|\alpha|}$ for all $\alpha \in \mathbb{Z}$. When $\alpha < 0$ and $m > 3^{\beta_n+1}$ (for example, $\alpha = -1$, $m = 4^{\beta_n+1}$, and $x = 1/4 \in [1/4, 3/4]$), one instead has $x^\alpha = 4 > 3 = 3^{|-1|}$.
- **Lean witness**: `Papers.arxiv_2207_10706.erratum_support_zpow_bound_counterexample` exhibits $m = 4$ and $x = 1/4 \in [m^{-1}, 3 m^{-1}]$ with $\neg (x^{-1} \le 3^{|-1|})$.
- **Resolution**: In `Papers.arxiv_2207_10706.not_isNormableSpace`, the sequence $f_m$ is scaled by the additional factor $m^{-|\alpha|_{\max}/(\beta_n+1)}$ (absorbing the lower-endpoint growth $x^\alpha \le m^{|\alpha|_{\max}/(\beta_n+1)}$ for $\alpha < 0$) and tested against the seminorm at derivative order $\beta_n + |\alpha|_{\max} + 2$, preserving membership in the basic neighborhood $V$ while still diverging to $\infty$.

### 3. Exponent shift in the proof of Theorem 16

- **Source location**: `main.tex`, Section 4, Theorem 16, proof (line 966).
- **Note**: With $m_s(f) := \int_0^\infty x^{s-1} f(x)\,dx$ (line 791) and $E_c(s) := \int_1^3 (x^s - x^c) \exp(-1/((3-x)(x-1)))\,dx$ (line 910), line 966 writes $m(f) - m_{s_{**}}(f) = \int_0^\infty (x^s - x^{s_{**}}) f(x)\,dx = E_{s_{**}}(s)$. Because $m_s$ integrates against $x^{s-1}$ rather than $x^s$, for $s > s_{**}$ and $x \in (1, 3)$ one has $0 < x^{s-1} - x^{s_{**}-1} = x^{-1}(x^s - x^{s_{**}}) < x^s - x^{s_{**}}$, so $m_s(f) - m_{s_{**}}(f) = E_{s_{**}-1}(s - 1)$ rather than $E_{s_{**}}(s)$.
- **Lean witness**: `Papers.arxiv_2207_10706.mellinCharacter_sub_smoothBumpOneThree_ne_energy` proves $m_1(f) - m_0(f) \ne E_0(1)$ for $f = \mathrm{smoothBumpOneThree}$.
- **Resolution**: `Papers.arxiv_2207_10706.mellinCharacter_sub_smoothBumpOneThree` establishes the exact identity $m_s(f) - m_c(f) = E_{c-1}(s - 1)$, and `Papers.arxiv_2207_10706.continuous_structureSpaceToReal` applies strict monotonicity of $E_{s_{**}-1}$ at $s - 1$.

## Source & Attribution

- **Title**: *From Schwartz space to Mellin transform*
- **Author(s)**: Mateusz Krukowski
- **Copyright**: Copyright © 2022 Mateusz Krukowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10706 (`arXiv:2207.10706v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization models the Schwartz space $\mathcal{S}(\mathbb{R}_+)$ of smooth rapidly decreasing functions on $(0, \infty)$ (canonically extended by `0` on $(-\infty, 0]$), establishes its Fréchet space and non-normability properties, constructs the Mellin convolution algebra $(\mathcal{S}(\mathbb{R}_+), \star)$, proves the Mellin–Young convolution inequality, identifies the weak* structure space $\Delta(\mathcal{S}(\mathbb{R}_+), \star)$ (`WeakDual.characterSpace ℝ SchwartzPos`) homeomorphically with $\mathbb{R}$, and derives the Mellin transform $\mathfrak{M} : \mathcal{S}(\mathbb{R}_+) \to C(\mathbb{R})$ as the Gelfand transform on this structure space.

All declarations reside in namespace `Papers.arxiv_2207_10706` and are exported through `Papers/arxiv_2207_10706.lean`.

## Module Map

| Module | Source section (`main.tex`) | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_10706/Basic.lean` | Section 2 (lines 133–170), Section 4 (lines 671–684, 951–958) | `SchwartzPos`, `seminorm`, `schwartzSeminormFamily`, `schwartzDist`, `withSeminorms_schwartzSeminormFamily`, `instLocallyConvexSpace`, `HasCompactPosSupport`, `dilate`, `dilatePos`, `smoothBumpOneThree` |
| `Papers/arxiv_2207_10706/FrechetSpace.lean` | Section 2 (lines 173–229) | `integrableOn_and_integral_lt_of_isVonNBounded`, `contDiffOn_one_and_hasDerivAt_of_tendstoUniformlyOn`, `instCompleteSpace`, `instIsFrechetSpace` |
| `Papers/arxiv_2207_10706/NotNormableAndDensity.lean` | Section 2 (lines 233–436) | `superBump`, `iteratedDeriv_superBump_eq`, `iteratedDeriv_superBump_node`, `not_isNormableSpace`, `cutoffSeq`, `dense_hasCompactPosSupport` |
| `Papers/arxiv_2207_10706/MellinConvolution.lean` | Section 3 (lines 446–655) | `mellinConvFun`, `hasDerivAt_integral_zpow_mul_iteratedDeriv_div_mul`, `contDiffOn_mellinConvFun`, `mellinConv`, `instNonUnitalCommRing`, `instContinuousMul`, `mellin_young_inequality` |
| `Papers/arxiv_2207_10706/StructureSpace.lean` | Section 4 (lines 660–904) | `dilate_mellinConv_dilate`, `continuousOn_dilate`, `continuous_dilatePos`, `mellinCharacter`, `exists_unique_mellinCharacter`, `structureSpaceToReal`, `structureSpaceEquiv` |
| `Papers/arxiv_2207_10706/StructureSpaceHomeo.lean` | Section 4 (lines 906–1100), Section 5 (lines 1111–1113) | `structureSpaceEnergy`, `strictMono_structureSpaceEnergy`, `continuous_structureSpaceToReal`, `exists_nhds_and_Icc_integral_lt`, `isOpenMap_structureSpaceToReal`, `structureSpaceHomeo`, `mellinTransform_eq_nonUnitalGelfandTransform` |
| `Papers/arxiv_2207_10706/MellinTransform.lean` | Section 5 (lines 1103–1156) | `mellinTransformFun`, `continuous_mellinTransformFun`, `mellinTransform`, `nonUnitalGelfandTransform`, `tendsto_mellinTransformFun_cutoffSeq_two`, `not_tendsto_zero_cocompact_mellinTransform_cutoffSeq_two`, `mellinTransformFun_mul`, `mellinTransformAlgHom` |

## Statement-by-Statement Correspondence

- **Section 2 — Schwartz functions on positive reals**:
  - Definition (Equation (1)): `SchwartzPos`, `seminorm`, `schwartzSeminormFamily`, `schwartzDist`, `withSeminorms_schwartzSeminormFamily`.
  - Lemma 1: `integrableOn_and_integral_lt_of_isVonNBounded` (uniform $L^p((0, \infty))$ integrability and `< 2 M^p` bound on von Neumann bounded subsets for $1 \le p$).
  - Lemma 2: `contDiffOn_one_and_hasDerivAt_of_tendstoUniformlyOn`.
  - Theorem 3 (Fréchet completeness): `instCompleteSpace`, `instIsFrechetSpace`.
  - Lemma 4: `superBump`, `tsupport_superBump`, `superBump_zero`, `deriv_superBump`, `iteratedDeriv_superBump_eq`, `superBumpNode`, `iteratedDeriv_superBump_node`.
  - Theorem 5: `not_isNormableSpace`.
  - Lemma 6: `cutoffSeq`, `tsupport_cutoffSeq`, `cutoffSeq_eq_one_of_mem_Icc`, `abs_iteratedDeriv_cutoffSeq_le`.
  - Theorem 7: `dense_hasCompactPosSupport`.
- **Section 3 — Mellin convolution**:
  - Definition (Equation (9)): `mellinConvFun`, `mellinConv`.
  - Theorem 8: `integrableOn_zpow_mul_iteratedDeriv_div_mul`, `hasDerivAt_integral_zpow_mul_iteratedDeriv_div_mul`, `iteratedDeriv_mellinConvFun`, `contDiffOn_mellinConvFun`.
  - Corollary 9 (closure in $\mathcal{S}(\mathbb{R}_+)$): `mellinConv`.
  - Theorem 10 (commutative Fréchet algebra): `instNonUnitalCommRing`, `instIsScalarTower`, `instSMulCommClass`, `continuous_mellinConv`, `instContinuousMul`.
  - Theorem 11 (Mellin–Young inequality, Equation (14)): `mellin_young_inequality`.
- **Section 4 — Structure space of the Schwartz class**:
  - Lemma 12: `dilate_mellinConv_dilate`, `dilatePos_mul_dilatePos`.
  - Lemma 13: `continuousOn_dilate`, `continuous_dilatePos`.
  - Theorem 14: `mellinCharacter`, `exists_unique_mellinCharacter`, `structureSpaceToReal`, `structureSpaceEquiv`.
  - Lemma 15: `structureSpaceEnergy`, `strictMono_structureSpaceEnergy`.
  - Theorem 16: `continuous_structureSpaceToReal`.
  - Lemma 17: `exists_nhds_and_Icc_integral_lt`.
  - Theorem 18: `isOpenMap_structureSpaceToReal`, `structureSpaceHomeo`.
- **Section 5 — Final remarks on Mellin transform**:
  - Lemma 19 (continuity of $\mathfrak{M}_f$): `continuous_mellinTransformFun`, `mellinTransform`.
  - Comparison with Gelfand transform and non-vanishing at infinity on $\theta_2$: `nonUnitalGelfandTransform`, `mellinTransform_eq_nonUnitalGelfandTransform`, `tendsto_mellinTransformFun_cutoffSeq_two`, `not_tendsto_zero_cocompact_mellinTransform_cutoffSeq_two`.
  - Mellin convolution theorem (Equation (36)): `mellinTransformFun_mul`, `mellinTransformAlgHom`.
