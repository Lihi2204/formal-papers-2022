# On the oscillation of the modulus of the Rudin-Shapiro polynomials around the middle of their ranges (`arXiv:2210.04385v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tamás Erdélyi's paper *On the oscillation of the modulus of the Rudin-Shapiro polynomials around the middle of their ranges* (`arXiv:2210.04385v3`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

All references below refer to `RS25.tex` (Tamás Erdélyi, *On the oscillation of the modulus of the Rudin-Shapiro polynomials around the middle of their ranges*, `arXiv:2210.04385v3`, `\date` September 29, 2025). Each entry is accompanied by a compiling Lean counterexample on genuine Rudin–Shapiro objects in [`Errata.lean`](Papers/arxiv_2210_04385/Errata.lean).

### 1. Missing $k \ge 1$ hypothesis in Lemma 3.3 (Section 3)

- **Source statement** (`RS25.tex:165-168`, Section 3, Lemma 3.3): Lemma 3.3 states
  $$\mathcal{N}(I, R_k - n) - \frac{n|I|}{\pi} \le \frac{8}{\pi}(2n\log n)^{1/2}$$
  for every $I = [\alpha, \beta] \subset [0, 2\pi)$, without explicitly imposing $k \ge 1$ (while Section 1 defines $P_k, Q_k$ for $k = 0, 1, 2, \ldots$ and Theorem 2.1 explicitly states $k \ge 2$).
- **Note**: At $k = 0$ ($n = 2^0 = 1$), $P_0(z) = Q_0(z) = 1$, so $R_0(t) - 1 = 0$ identically for all $t \in \mathbb{R}$. Its zero set on $[0, 4] \subset [0, 2\pi)$ (and on $[0, 2\pi]$) is the entire interval (infinite), and $\{0, 1, 2, 3\} \subset [0, 4] \subset [0, 2\pi)$ already exhibits $4$ distinct zeros exceeding both $1 \cdot 4 / \pi + (8/\pi)(2\cdot 1\cdot \log 1)^{1/2} = 4/\pi < 2$ and $1 \cdot (2\pi)/\pi + (8/\pi)(2\cdot 1\cdot \log 1)^{1/2} = 2$. (In the proof of Lemma 3.3, $m := n - 1 = 0$ gives $\pm 2\cos(0) = \pm 2 \neq 0 = R_0 - 1$.)
- **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2210_04385.infinite_zeroSet_rudinShapiroModSqP_zero_sub`, `Papers.arxiv_2210_04385.infinite_zeroSet_rudinShapiroModSqQ_zero_sub`, `Papers.arxiv_2210_04385.infinite_zeroSet_rudinShapiroModSqP_zero_sub_lt_two_pi`, `Papers.arxiv_2210_04385.infinite_zeroSet_rudinShapiroModSqQ_zero_sub_lt_two_pi`, `Papers.arxiv_2210_04385.exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound`, `Papers.arxiv_2210_04385.exists_finset_zeroSet_rudinShapiroModSqQ_zero_gt_bound`, `Papers.arxiv_2210_04385.exists_finset_zeroSet_rudinShapiroModSqP_zero_gt_bound_lt_two_pi`, and `Papers.arxiv_2210_04385.exists_finset_zeroSet_rudinShapiroModSqQ_zero_gt_bound_lt_two_pi`.
- **Amended statement (`Lemmas.lean`)**: `Papers.arxiv_2210_04385.rudinShapiroModSqP_sub_trigZeroCount_le`, `Papers.arxiv_2210_04385.rudinShapiroModSqQ_sub_trigZeroCount_le`, `Papers.arxiv_2210_04385.rudinShapiroModSqP_sub_ncard_le`, and `Papers.arxiv_2210_04385.rudinShapiroModSqQ_sub_ncard_le` with hypothesis $1 \le k$.

### 2. Missing $k \ge 3$ hypothesis in Lemma 3.4 (Section 3; invoked in Section 4)

- **Source statement** (`RS25.tex:178-182`, Section 3, Lemma 3.4): Lemma 3.4 states
  $$N(I, R_{k-2} - n/4) - \frac{n|I|}{4\pi} \le \frac{4}{\pi}(2n\log n)^{1/2}$$
  for every $I = [\alpha, \beta] \subset [0, 2\pi]$, and Section 4 (Proof of Theorem 2.1) invokes Lemma 3.4 for $k \ge 2$.
- **Note**: Since Lemma 3.3 requires index at least $1$, substituting $k - 2$ requires $k \ge 3$. At $k = 2$ ($n = 4$, $k - 2 = 0$), $R_{k-2}(t) - n/4 = R_0(t) - 1 = 0$ identically, so the zero set on $[0, 2\pi]$ is the entire interval $[0, 2\pi]$ (infinite), and $\{m / 2 : 0 \le m < 10\} \subset [0, 2\pi]$ exhibits $10$ distinct zeros exceeding $4(2\pi)/(4\pi) + (4/\pi)(8\log 4)^{1/2} = 2 + (4/\pi)\sqrt{8\log 4} < 10$. Theorem 2.1 itself remains valid at $k = 2$ because its lower bound $4|I|/(8\pi) - (2/\pi)(8\log 4)^{1/2} - 1$ is nonpositive for all $I \subseteq [0, 2\pi]$.
- **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2210_04385.infinite_zeroSet_rudinShapiroModSqP_two_sub_quarter`, `Papers.arxiv_2210_04385.infinite_zeroSet_rudinShapiroModSqQ_two_sub_quarter`, `Papers.arxiv_2210_04385.exists_finset_zeroSet_rudinShapiroModSqP_two_quarter_gt_bound`, and `Papers.arxiv_2210_04385.exists_finset_zeroSet_rudinShapiroModSqQ_two_quarter_gt_bound`.
- **Amended statement (`Lemmas.lean`, `MainTheorem.lean`)**: Lemma 3.4 (`Papers.arxiv_2210_04385.rudinShapiroModSqP_sub_quarter_trigZeroCount_le`, `Papers.arxiv_2210_04385.rudinShapiroModSqQ_sub_quarter_trigZeroCount_le`) is stated with $3 \le k$, and Theorem 2.1 (`Papers.arxiv_2210_04385.rudinShapiroModSqP_sub_zeroSet_ncard_bounds`, `Papers.arxiv_2210_04385.rudinShapiroModSqQ_sub_zeroSet_ncard_bounds`) proves $k = 2$ directly without Lemma 3.4.

## Source & Attribution

- **Title**: *On the oscillation of the modulus of the Rudin-Shapiro polynomials around the middle of their ranges* (metadata title: *On the oscillations of the modulus of Rudin-Shapiro polynomials around the middle of their ranges*)
- **Author**: Tamás Erdélyi (Department of Mathematics, Texas A&M University)
- **Copyright**: Copyright © 2022 Tamás Erdélyi (retained by the author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2210.04385](https://arxiv.org/abs/2210.04385) (`arXiv:2210.04385v3`; `RS25.tex` dated September 29, 2025; submitted 2025-10-03, updated 2025-10-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper and this adapted formalization are provided as-is without warranties (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint (mathematical definitions, statements, and proofs translated and formalized in Lean 4, with explicit domain hypotheses and verified statement notes documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all definitions, equations, preliminary results, lemmas, and main theorems in Sections 1–4 of `RS25.tex` (with the explicit index repairs recorded in `## Formalization Notes`):

- **Upstream reusable library**: Built on `Mathlib` and concrete `PaperLib` leaf modules (`PaperLib.Computability.AutomaticSequence.RudinShapiro`, `PaperLib.Analysis.Polynomial.LogCircleIntegral`, `PaperLib.Analysis.Polynomial.ErdosTuran.Discrepancy`, and `PaperLib.Analysis.Polynomial.ErdosTuran.TrigZero`), all verified solely under standard Lean axioms.
- **Erdős–Turán & Soundararajan infrastructure**: Soundararajan's Fourier-analytic proof of the Erdős–Turán angular discrepancy inequality (with constants $4/\sqrt{\pi} < 8/\pi < 16$) and the trigonometric zero-count bound for extremal cosine polynomials $\pm 2\cos(m\theta) + \sum_{|j| < m} a_j e^{ij\theta}$ are proved in full under standard Lean axioms.
- **Main oscillation theorem (Theorem 2.1)**: Proved for every integer $k \ge 2$, every closed subinterval $I = [\alpha, \beta] \subseteq [0, 2\pi]$, and both $R_k^P(t) := |P_k(e^{it})|^2$ and $R_k^Q(t) := |Q_k(e^{it})|^2$, in both distinct-zero (`Set.ncard`, together with finiteness) and multiplicity-counted (`Real.trigZeroCount`) formulations.

## Section-to-Module Map

All declarations below reside in `namespace Papers.arxiv_2210_04385`:

| Source section (`RS25.tex`) | Mathematical content | Lean file / declarations |
|:--- |:--- |:--- |
| §1 | Recursive Rudin–Shapiro polynomials $P_k, Q_k$, coefficients in $\{-1, 1\}$, degree $2^k - 1$ | [`RudinShapiro.lean`](Papers/arxiv_2210_04385/RudinShapiro.lean) (`rudinShapiroP`, `rudinShapiroQ`, `coeff_rudinShapiroP_mem_pm_one`, `natDegree_rudinShapiroP`) |
| §1, Eq. (1.1) | Parallelogram identity $\lvert P_k(z)\rvert^2 + \lvert Q_k(z)\rvert^2 = 2^{k+1}$ on $\partial D$ and $\lvert R_k(t) - 2^k\rvert \le 2^k$ | [`RudinShapiro.lean`](Papers/arxiv_2210_04385/RudinShapiro.lean) (`norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ`, `abs_rudinShapiroModSqP_sub_le`, `abs_rudinShapiroModSqQ_sub_le`) |
| §1, Eq. (1.2) | Reciprocal symmetry $Q_k(-z) = (-1)^{k-1} z^{2^k-1} P_k(z^{-1})$ and $\lvert Q_k(-z)\rvert = \lvert P_k(z)\rvert$ | [`RudinShapiro.lean`](Papers/arxiv_2210_04385/RudinShapiro.lean) (`rudinShapiroQ_eval_neg`, `norm_rudinShapiroQ_eval_neg`, `rudinShapiroModSqQ_sub_eq_neg`) |
| §1, Eq. (1.3) & Thm 1.1 | Monic Erdős–Turán inequality ($C = 16$) and Soundararajan improvement ($C = 8/\pi$) on $[\alpha, \beta] \subseteq [0, 2\pi]$ | [`Prelims.lean`](Papers/arxiv_2210_04385/Prelims.lean) (`abs_rootCountInInterval_sub_le_erdosTuran_of_monic`, `abs_rootCountInInterval_sub_le_soundararajan_of_monic`) |
| §3, Lemma 3.1 | Dyadic root-of-unity evaluations ($k \ge 2$) at $z_j = e^{2\pi i j / 2^k}$ | [`RudinShapiro.lean`](Papers/arxiv_2210_04385/RudinShapiro.lean) (`rudinShapiroP_eval_dyadic_even`, `rudinShapiroP_eval_dyadic_odd`) |
| §3, Eq. (3.1) & Lemma 3.2 | Cosine trigonometric form of $R_k - 2^k$ ($k \ge 1$) and extremal trigonometric zero bound | [`RudinShapiro.lean`](Papers/arxiv_2210_04385/RudinShapiro.lean), [`Lemmas.lean`](Papers/arxiv_2210_04385/Lemmas.lean) (`exists_trigPoly_rudinShapiroModSqP_sub`, `trigPoly_zeroCount_sub_le`) |
| §3, Lemma 3.3 | Upper bound on zeros of $R_k - 2^k$ in $[\alpha, \beta] \subseteq [0, 2\pi]$ ($k \ge 1$) | [`Lemmas.lean`](Papers/arxiv_2210_04385/Lemmas.lean) (`rudinShapiroModSqP_sub_trigZeroCount_le`, `rudinShapiroModSqQ_sub_trigZeroCount_le`, `rudinShapiroModSqP_sub_ncard_le`) |
| §3, Lemma 3.4 | Quarter-shifted upper bound on zeros of $R_{k-2} - 2^k / 4$ in $[\alpha, \beta] \subseteq [0, 2\pi]$ ($k \ge 3$) | [`Lemmas.lean`](Papers/arxiv_2210_04385/Lemmas.lean) (`rudinShapiroModSqP_sub_quarter_trigZeroCount_le`, `rudinShapiroModSqQ_sub_quarter_trigZeroCount_le`) |
| Abstract, §2 & §4, Thm 2.1 | Two-sided oscillation bounds for $R_k^P - 2^k$ and $R_k^Q - 2^k$ ($k \ge 2$) | [`MainTheorem.lean`](Papers/arxiv_2210_04385/MainTheorem.lean) (`rudinShapiroModSqP_sub_zeroSet_ncard_bounds`, `rudinShapiroModSqQ_sub_zeroSet_ncard_bounds`, `rudinShapiroModSqP_sub_trigZeroCount_bounds`, `rudinShapiroModSqQ_sub_trigZeroCount_bounds`) |
| Compiled-source notes | Counterexamples for Lemma 3.3 and Lemma 3.4 | [`Errata.lean`](Papers/arxiv_2210_04385/Errata.lean) & `## Formalization Notes` |
