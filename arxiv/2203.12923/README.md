# Formalization of `arXiv:2203.12923v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jia-Bao Liu, Jiao-Jiao Gu, and Kang Wang**, *"The expected values and
limiting behaviours for the Gutman index, Schultz index, multiplicative degree-Kirchhoff index and
additive degree-kirchhoff index of a random cyclooctane chain"* (`arXiv:2203.12923v1`, 2022-03-24).

## Formalization Notes

The notes below record three numerical coefficient discrepancies observed while formalizing
`Manuscript.tex` (`arXiv:2203.12923v1`, submitted 2022-03-24).
In each case, the underlying recurrence derivation in the paper is structurally sound; the
formalization in [`GutmanSchultz.lean`](Papers/arxiv_2203_12923/GutmanSchultz.lean) includes both a compiling
counterexample to the printed expression on the canonical infinite-product probability space
`canonicalChainMeasure (1 / 4) (1 / 4) (1 / 4)` (satisfying both `Hypothesis1` and `Hypothesis2`)
and a proof of the sharp amended identity.

---

### 1. Theorem 2.1 — Linear Coefficient `95` vs. `77` in `𝔼[Gut(COC_n)]`

- **Source location**: `Manuscript.tex`, Section 2, Theorem 2.1 (lines 230–236) and end of
  the proof of Theorem 2.1 (lines 328–331), `arXiv:2203.12923v1`.
- **Note**: Theorem 2.1 states that for $n \ge 1$,
  $$\mathbb{E}\big(\mathrm{Gut}(\mathrm{COC}_n)\big) = (270 - 162p_1 - 108p_2 - 54p_3)n^3 + (486p_1 + 324p_2 + 162p_3 - 90)n^2 + (95 - 324p_1 - 216p_2 - 108p_3)n - 1.$$
  In the proof, Eq. (2.10) (`Manuscript.tex`, line 273) and Eq. (2.11) (`Manuscript.tex`, line 317)
  correctly establish
  $$\mathbb{E}\big(\mathrm{Gut}(\mathrm{COC}_{m+1})\big) - \mathbb{E}\big(\mathrm{Gut}(\mathrm{COC}_m)\big) = 18 A_m + 882 m + 239 = (810 - 486p_1 - 324p_2 - 162p_3)m^2 + (486p_1 + 324p_2 + 162p_3 + 630)m + 257$$
  together with the base value $\mathbb{E}\big(\mathrm{Gut}(\mathrm{COC}_1)\big) = 256$ (line 325).
  Telescoping from $m = 1$ to $n - 1$ yields the constant part of the linear coefficient in $n$ as
  $257 - \frac{630}{2} + \frac{810}{6} = 257 - 315 + 135 = 77$ rather than $95$. Consequently, the
  printed formula exceeds $\mathbb{E}\big(\mathrm{Gut}(\mathrm{COC}_n)\big)$ by $18n$ for every
  $n \ge 1$: at $n = 1$ it evaluates to $274$ rather than $256$, and at $n = 3$ with uniform
  interior probabilities $p_1 = p_2 = p_3 = 1/4$ it evaluates to $6278$ rather than $6224$.
- **Lean counterexample**: `Papers.arxiv_2203_12923.counterexample_thm_2_1_paper_formula` in
  [`GutmanSchultz.lean`](Papers/arxiv_2203_12923/GutmanSchultz.lean).
- **Formalized statement**: `Papers.arxiv_2203_12923.expected_gutmanChain` (and
  `expected_gutmanChain_of_hypothesis1`) in [`GutmanSchultz.lean`](Papers/arxiv_2203_12923/GutmanSchultz.lean), with linear
  term $(77 - 324p_1 - 216p_2 - 108p_3)n$.

---

### 2. Theorem 2.2 — Displayed Statement `-80 n² + 96 n` vs. Proof Conclusion `-40 n² + 56 n` in `𝔼[S(COC_n)]`

- **Source location**: `Manuscript.tex`, Section 2, Theorem 2.2 statement (lines 338–344,
  restated in Section 3 at lines 573–576) vs. end of the proof of Theorem 2.2 (lines 443–446),
  `arXiv:2203.12923v1`.
- **Note**: At the end of the proof of Theorem 2.2 (`Manuscript.tex`, lines 444–445),
  summing Eq. (2.14) (`\mathbb{E}(S(\mathrm{COC}_{m+1})) = \mathbb{E}(S(\mathrm{COC}_m)) + 8A_m + 18B_m + 824m + 248`)
  from $\mathbb{E}(S(\mathrm{COC}_1)) = 256$ derives the exact closed form
  $$\mathbb{E}\big(S(\mathrm{COC}_n)\big) = (240 - 144p_1 - 96p_2 - 48p_3)n^3 + (432p_1 + 288p_2 + 144p_3 - 40)n^2 + (56 - 288p_1 - 192p_2 - 96p_3)n.$$
  In the displayed statement of Theorem 2.2 (lines 341–342, and again at lines 574–575), the
  constants $-40$ and $56$ appear as $-80$ and $96$, which differs from the true expectation by
  $-40n(n - 1)$ for every $n \ge 2$. In particular, at $n = 2$ (where $\mathrm{COC}_2$ is
  deterministic up to isomorphism with $S(\mathrm{COC}_2) = 1872$) the printed statement gives
  $1792$, and at $n = 3$ with $p_1 = p_2 = p_3 = 1/4$ the true expectation is $5856$ whereas the
  printed statement gives $5616$.
- **Lean counterexample**: `Papers.arxiv_2203_12923.counterexample_thm_2_2_paper_statement` in
  [`GutmanSchultz.lean`](Papers/arxiv_2203_12923/GutmanSchultz.lean).
- **Formalized statement**: `Papers.arxiv_2203_12923.expected_schultzChain` (and
  `expected_schultzChain_of_hypothesis1`) in [`GutmanSchultz.lean`](Papers/arxiv_2203_12923/GutmanSchultz.lean), matching the
  expression derived at lines 444–445 of the proof.

---

### 3. Theorem 3.1 (i) — Typographical Constant `1268` vs. `1296` in `σ₁²` and `r₁`

- **Source location**: `Manuscript.tex`, Section 3, Theorem 3.1 (i) (lines 461–466) vs.
  Fact 3.1.3 (line 495) and the definition of $U_n$ (line 513), `arXiv:2203.12923v1`.
- **Note**: In the proof of Theorem 3.1, Fact 3.1.3 (`Manuscript.tex`, line 495) and line 513
  establish $C_n Z_n^3 = (C_{n-1} + 1296 n - 738) Z_n^3$ and
  $U_n = 648 Z_n^1 + 972 Z_n^2 + 1296 Z_n^3 + 1620 Z_n^4$ (since $18 \times 4 \times 18 = 1296$).
  In the displayed expressions for $\sigma_1^2 = \mathrm{Var}(U_b)$ and
  $r_1 = \mathrm{Cov}(U_b, V_b)$ inside the statement of Theorem 3.1 (i) (lines 461, 462, 465,
  466), the coefficient `1296` multiplying $p_3$ is printed four times as `1268`. Under uniform
  interior probabilities $p_1 = p_2 = p_3 = 1/4$ at $n = 3$, the true variance is
  $\mathrm{Var}(\mathrm{Gut}(\mathrm{COC}_3)) = 131220$, whereas substituting `1268` produces
  $127272$ (and the two expressions differ strictly for all $n \ge 3$).
- **Lean counterexample**: `Papers.arxiv_2203_12923.counterexample_thm_3_1_paper_typo_1268` in
  [`GutmanSchultz.lean`](Papers/arxiv_2203_12923/GutmanSchultz.lean).
- **Formalized statement**: `Papers.arxiv_2203_12923.gutmanSigmaSq`,
  `Papers.arxiv_2203_12923.gutmanCovR`, `Papers.arxiv_2203_12923.variance_gutmanChain`, and
  `Papers.arxiv_2203_12923.gutmanChain_variance_and_asymptoticNormality` in
  [`GutmanSchultz.lean`](Papers/arxiv_2203_12923/GutmanSchultz.lean).

## Source & Attribution

- **Title**: *The expected values and limiting behaviours for the Gutman index, Schultz index, multiplicative degree-Kirchhoff index and additive degree-kirchhoff index of a random cyclooctane chain*
- **Author(s)**: Jia-Bao Liu, Jiao-Jiao Gu, Kang Wang
- **Copyright**: Copyright © 2022 Jia-Bao Liu, Jiao-Jiao Gu, Kang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12923 (`arXiv:2203.12923v1`, submitted 2022-03-24); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Coverage**: Every definition, structural graph identity, auxiliary difference equation, cited
  external formula, expectation theorem, quintic variance theorem, and uniform asymptotic normality
  theorem across Sections 1–4 of `arXiv:2203.12923v1` (`Manuscript.tex`) is formalized inside
  `namespace Papers.arxiv_2203_12923`.
- **Axioms**: Proved completely under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero custom axioms, zero external pillar assumptions, and zero unproved
  conjecture hypotheses. In particular, the cited Chen–Zhang normalized-Laplacian spectral formula
  `[a11]` (Eq. (1.4)) and the cited Liu–Wu–You expected-value formulas `[a29, Theorems 3 & 5]` for
  `Kf*(COC_n)` and `Kf+(COC_n)` are proved directly from graph and electrical-network first
  principles.
- **Statement discrepancies**: Three numerical coefficient discrepancies in `Manuscript.tex` (the
  linear constant `95` vs. `77` in Theorem 2.1, the constants `-80 n² + 96 n` in the statement of
  Theorem 2.2 vs. `-40 n² + 56 n` derived at the end of its proof, and the typographical constant
  `1268` vs. `1296` in Theorem 3.1 (i)) are documented in `## Formalization Notes` alongside
  compiling counterexamples on the canonical infinite-product probability space and sharp repaired
  theorems.

## Section-to-Module Mapping

| Source section (`Manuscript.tex`) | Lean module | Mathematical contents |
|:--- |:--- |:--- |
| Section 1 (lines 91–142) & bridge/octagon primitives | [`TopologicalIndices.lean`](Papers/arxiv_2203_12923/TopologicalIndices.lean) | Weighted Wiener (`weightedWienerIndex`), Gutman (`gutmanIndex`), Schultz (`schultzIndex`), Kirchhoff (`kirchhoffIndex`), multiplicative degree-Kirchhoff (`mulDegreeKirchhoffIndex`), and additive degree-Kirchhoff (`addDegreeKirchhoffIndex`) indices; `Sym2` unordered-pair forms; Chen–Zhang normalized-Laplacian spectral formula (`mulDegreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv`); single-bridge graph attachment (`bridgeAttach`) with shortest-path and effective-resistance additivity; octagon (`SimpleGraph.cycleGraph 8`) base values and one-step attachment formulas. |
| Section 1 (lines 158–205) & stochastic recurrence theory | [`RandomChainProcess.lean`](Papers/arxiv_2203_12923/RandomChainProcess.lean) | Four-way step probabilities `stepProb`, choice indicators `choiceIndicator`, marginal law `HasStepDist` (Eq. (1.6)), standing `Hypothesis1` and `Hypothesis2`, canonical product probability space `canonicalChainMeasure` (`Measure.infinitePi` on `ℕ → Fin 4`), step moments (`fourPointMean`, `fourPointVar`, `fourPointCov`), universal quintic variance polynomial `varianceQuintic`, and weighted Lindeberg–Feller + Pólya–Slutsky Kolmogorov–Smirnov asymptotic normality (`asymptoticNormality_of_chainRecurrence`). |
| Section 1 (lines 145–180), Section 2 (Eqs. (2.7)–(2.9), (2.12)–(2.13)), Section 4 (Eqs. (4.20)–(4.21), `[a29, Eqs. (11), (15)]`) | [`CyclooctaneChain.lean`](Papers/arxiv_2203_12923/CyclooctaneChain.lean) | Concrete `SimpleGraph (Fin n × Fin 8)` construction (`cyclooctaneChainFromOffsets` and `cyclooctaneChain`); dihedral reflection/rotation isomorphism `cyclooctaneChainFromOffsetsIso` proving index invariance across symmetric attachment representatives (`x₂ ↔ x₈`, `x₃ ↔ x₇`, `x₄ ↔ x₆`); inductive bridge isomorphism `cyclooctaneChainSuccIso`; connectivity, vertex/edge/degree counts, rooted sums, one-step index recurrences, and deterministic `n = 1, 2` values. |
| Section 2 (lines 208–448) & Section 3 (lines 450–656) | [`GutmanSchultz.lean`](Papers/arxiv_2203_12923/GutmanSchultz.lean) | Auxiliary processes `A_n, B_n, C_n, D_n` and step combinations `U_n, V_n, U'_n, V'_n`; Facts 3.1.1–3.1.4 and 3.2.1–3.2.4; Eqs. (2.10)–(2.11), (2.14), (3.15)–(3.19); amended Theorems 2.1, 2.2, and 3.1 (i), exact Theorem 3.1 (ii) and Theorem 3.2 (i)–(ii), standing-assumption counterexamples to the three printed coefficient discrepancies, and joint non-vacuity (`gutman_schultz_quarter_nonvacuity`). |
| Section 4 (lines 658–866) | [`DegreeKirchhoff.lean`](Papers/arxiv_2203_12923/DegreeKirchhoff.lean) | Auxiliary processes `P_n, Q_n` and step combinations `Û_n, V̂_n, Ũ_n, Ṽ_n`; Facts 4.1.1–4.1.4 and 4.2.1–4.2.4; Eqs. (4.22)–(4.25); unconditional proofs of `[a29, Theorems 3 & 5]` (`expected_mulDegreeKirchhoffChain`, `expected_addDegreeKirchhoffChain`); Theorems 4.1 (i)–(ii) and 4.2 (i)–(ii), and joint non-vacuity (`degree_kirchhoff_quarter_nonvacuity`). |
| Umbrella export | [`../arxiv-2203.12923.lean`](Papers/arxiv_2203_12923/) | Re-exports all five modules under `Papers.arxiv_2203_12923`. |

## Main Formalized Results

| Source item (`arXiv:2203.12923v1`) | Lean declaration (`Papers.arxiv_2203_12923`) | Notes |
|:--- |:--- |:--- |
| Eq. (1.1) & `W(G, 1) = W(G)` | `weightedWienerIndex`, `weightedWienerIndex_one_mul_eq_wienerIndex` | Exact match on finite `SimpleGraph V`. |
| Eqs. (1.2)–(1.3) (`Gut(G)`, `S(G)`) | `gutmanIndex`, ` gutmanIndex_eq_sum_sym2`, `schultzIndex`, `schultzIndex_eq_sum_sym2` | Ordered double-sum and unordered `Sym2` forms. |
| Eq. (1.4) (`Kf*(G)` & Chen–Zhang spectrum) | `mulDegreeKirchhoffIndex`, `mulDegreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv` | Proved via normalized-Laplacian pseudoinverse trace and Kemeny's constant. |
| Eq. (1.5) (`Kf+(G)`) | `addDegreeKirchhoffIndex`, `addDegreeKirchhoffIndex_eq_sum_sym2` | Ordered double-sum and unordered `Sym2` forms. |
| Eq. (1.6) & Hypotheses 1–2 | `HasStepDist`, `Hypothesis1`, `Hypothesis2`, `hypothesis1_canonicalChainMeasure` | Jointly inhabited on `canonicalChainMeasure p₁ p₂ p₃ hp`. |
| Cases 1–4 choice symmetry | `cyclooctaneChainFromOffsetsIso` | Explicit graph isomorphism `≃g` for symmetric vertex choices. |
| Theorem 2.1 (`𝔼[Gut(COC_n)]`) | `expected_gutmanChain`, `expected_gutmanChain_of_hypothesis1` | Repaired linear coefficient `77` (vs. printed `95`; see `## Formalization Notes`). |
| Theorem 2.2 (`𝔼[S(COC_n)]`) | `expected_schultzChain`, `expected_schultzChain_of_hypothesis1` | Matches proof conclusion `-40 n² + 56 n` (vs. `-80 n² + 96 n` in statement; see `## Formalization Notes`). |
| Theorem 3.1 (i)–(ii) (`Gut(COC_n)`) | `variance_gutmanChain`, `asymptoticNormality_gutmanChain`, `gutmanChain_variance_and_asymptoticNormality` | Repaired `1296` (vs. printed `1268` in statement; see `## Formalization Notes`) + exact Kolmogorov–Smirnov `sSup` limit. |
| Theorem 3.2 (i)–(ii) (`S(COC_n)`) | `variance_schultzChain`, `asymptoticNormality_schultzChain`, `schultzChain_variance_and_asymptoticNormality` | Exact quintic variance and Kolmogorov–Smirnov `sSup` normal limit. |
| Cited `[a29, Theorem 3]` (`𝔼[Kf*(COC_n)]`) | `expected_mulDegreeKirchhoffChain`, `expected_mulDegreeKirchhoffChain_of_hypothesis1` | Proved directly from effective-resistance bridge recurrences. |
| Theorem 4.1 (i)–(ii) (`Kf*(COC_n)`) | `variance_mulDegreeKirchhoffChain`, `asymptoticNormality_mulDegreeKirchhoffChain`, `mulDegreeKirchhoffChain_variance_and_asymptoticNormality` | Exact quintic variance and Kolmogorov–Smirnov `sSup` normal limit. |
| Cited `[a29, Theorem 5]` (`𝔼[Kf+(COC_n)]`) | `expected_addDegreeKirchhoffChain`, `expected_addDegreeKirchhoffChain_of_hypothesis1` | Proved directly from effective-resistance bridge recurrences. |
| Theorem 4.2 (i)–(ii) (`Kf+(COC_n)`) | `variance_addDegreeKirchhoffChain`, `asymptoticNormality_addDegreeKirchhoffChain`, `addDegreeKirchhoffChain_variance_and_asymptoticNormality` | Exact quintic variance and Kolmogorov–Smirnov `sSup` normal limit. |
