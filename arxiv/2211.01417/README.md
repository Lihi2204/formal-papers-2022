# Erdős Covering Systems (`arXiv:2211.01417v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Erdős covering systems* by Paul Balister, Béla Bollobás, Robert Morris, Julian Sahasrabudhe, and Marius Tiba (`arXiv:2211.01417v1`, *Acta Mathematica Hungarica* 161 (2020), 540–549).

## Scope

Every theorem, corollary, lemma, definition, and remark in the compiled LaTeX source (`main.tex`) — including Theorem 1.1 (Hough, 2015, minimum modulus at most $10^{16}$), Theorem 2.1 (linear-growth hyperplane covering theorem), Corollary 2.2 (bounded minimum modulus for square-free covering systems), Definition 3.1, Lemma 3.2 (with its `## Formalization Notes` repair and counterexample), Lemmas 4.1–4.3, and Remark 5.1 — is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

All covering-system statements use the canonical `PaperLib.Data.Int.CoveringSystem` carrier (`Int.CongruenceClass`, `Int.CongruenceClass.IsCoveringSystem`, `Int.CongruenceClass.moduli`), and all prime lower bounds reuse `PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof` (`Nat.rosser_nth_prime_lower_bound`).

## Module Map

| Module | Source correspondence | Key declarations (`namespace Papers.arxiv_2211_01417`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2211.01417/Hyperplanes.lean` | Section 2 (lines 102–106), Section 3 (144–159), Section 4 (248–250) | `BoxCover.Hyperplane`, `Hyperplane.fixedCoords`, `Hyperplane.Parallel`, `Hyperplane.restrict`, `Hyperplane.prefixRestrict`, `BoxCover.CoversBox`, `BoxCover.NoParallel` |
| `Papers/arxiv-2211.01417/Distortion.lean` | Section 3 (Definition 3.1, Lemma 3.2) | `BoxCover.distortionMeasure`, `BoxCover.distortionMeasureFull`, `BoxCover.distortionMeasureFull_succ_eq_of_isPrefixMeasurable`, `BoxCover.distortionMeasureFull_succ_le`, `BoxCover.not_coversBox_of_const_distortion_lt_one`, `BoxCover.not_coversBox_of_distortion_lt_one`, `BoxCover.errata_lemma32_literal_false_of_univ_mem`, `BoxCover.errata_lemma32_witness_finTwo`, `BoxCover.distortion_finTwo_single_witness` |
| `Papers/arxiv-2211.01417/Moments.lean` | Section 4 (Lemmas 4.1–4.3) | `BoxCover.nu`, `BoxCover.distortionProb_hyperplane_le`, `BoxCover.distortionExpectation_alphaRound_sq_le`, `BoxCover.distortionExpectation_alphaRound_sq_le_prod`, `BoxCover.sum_piFinset_prod_pow_le`, `BoxCover.sum_piFinset_prod_pow_max_le` |
| `Papers/arxiv-2211.01417/LinearGrowthTheorem.lean` | Section 2 (Theorem 2.1, Corollary 2.2), Section 5 (Remark 5.1) | `theorem_GMM`, `exists_const_of_linear_growth`, `corollary_MM`, `remark51_explicit_squarefree_bound`, `squarefreeCoveringSystem210` |
| `Papers/arxiv-2211.01417/PrimeTailBounds.lean` | Prime-table and analytic tail bounds for Section 1 (Theorem 1.1) | `PrimeTail.first100Primes`, `PrimeTail.houghPart1Bound`, `PrimeTail.houghPrefixProd`, `PrimeTail.hough_part1_prod_lt`, `PrimeTail.hough_prefix_prod_lt`, `PrimeTail.hough_part2_sum_lt`, `PrimeTail.hough_total_bound_lt_one` |
| `Papers/arxiv-2211.01417/HoughTheorem.lean` | Section 1 (Theorem 1.1) | `hough_min_modulus_le`, `erdosCoveringSystem12` |
| `Papers/arxiv-2211.01417.lean` | Top-level entry point | Re-exports all six modules above |

## Formalization Notes

See below for a minor omitted hypothesis (`F(A) ≠ ∅`, i.e., `Q ∉ 𝒜`) in Lemma 3.2.

Source checked: `main.tex` (`arXiv:2211.01417v1`, *Acta Mathematica Hungarica* 161 (2020), 540–549).

### 1. Lemma 3.2 (`main.tex`, lines 187–193 and 205)

- **Statement in source**: Lemma 3.2 states that for any collection $\mathcal{A}$ of hyperplanes in $Q = S_1 \times \dots \times S_n$, if $\frac{1}{4\delta(1-\delta)} \sum_{k=1}^n \mathbb{E}_{k-1}[\alpha_k(x)^2] < 1$, then $\mathcal{A}$ does not cover $Q$.
- **Note**: Under the definition of a hyperplane in Section 2 (`main.tex`, lines 104–105), the entire box $Q = S_1 \times \dots \times S_n$ is itself a hyperplane with empty set of fixed coordinates $F(Q) = \emptyset$ (indeed, the $k = 0$ base case in the proof of Lemma 4.2, `main.tex`, line 254, uses $F(A) = \emptyset$). Because the round partition in Section 3 (`main.tex`, line 145) is $\mathcal{A}_k = \{A \in \mathcal{A} : \max(F(A)) = k\}$ for $1 \le k \le n$, the universal hyperplane $Q$ belongs to no round $\mathcal{A}_k$. Hence for $\mathcal{A} = \{Q\}$ on any product box with $|S_i| \ge 2$ and any $\delta \in (0, 1/2]$, we have $B_k = \emptyset$ and $\alpha_k \equiv 0$ for every $1 \le k \le n$, so the left-hand side of Equation (3) is $0 < 1$, yet $\mathcal{A}$ covers $Q$. In the proof (`main.tex`, line 205), the inequality $\mathbb{P}_n(R) \ge 1 - \sum_{k=1}^n \mathbb{P}_n(B_k)$ assumes $\bigcup_{A \in \mathcal{A}} A = \bigcup_{k=1}^n B_k$, which holds precisely when every $A \in \mathcal{A}$ has $F(A) \neq \emptyset$ (equivalently $Q \notin \mathcal{A}$).
- **Counterexample in Lean**: `Papers.arxiv_2211_01417.BoxCover.errata_lemma32_literal_false_of_univ_mem` (`Papers/arxiv-2211.01417/Distortion.lean`) constructs $\mathcal{A} = \{\mathrm{Hyperplane.univ}\ S\}$ on any product box $Q$ and proves that for every $\delta \in (0, 1/2]$, $0 < 4\delta(1-\delta)$, the left-hand side of Equation (3) is $< 1$, and $\mathcal{A}$ covers $Q$ (instantiated concretely on $Q = \mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2$ with $2 \le |S_i|$ and $\delta = 1/4$ in `Papers.arxiv_2211_01417.BoxCover.errata_lemma32_witness_finTwo`).
- **Formalization**: Add the hypothesis $\forall A \in \mathcal{A},\; F(A) \neq \emptyset$ (equivalently $Q \notin \mathcal{A}$), formalized in `Papers.arxiv_2211_01417.BoxCover.not_coversBox_of_const_distortion_lt_one` and its round-dependent generalization `Papers.arxiv_2211_01417.BoxCover.not_coversBox_of_distortion_lt_one` (`Papers/arxiv-2211.01417/Distortion.lean`). Note that in the downstream application in Section 5 (`main.tex`, line 312), the assumption $F(A) \not\subset \{1, \ldots, C\}$ for all $A \in \mathcal{A}$ automatically implies $F(A) \neq \emptyset$, so Theorem 2.1 and Corollary 2.2 are unaffected.

## Source & Attribution

- **Title**: *Erdős covering systems*
- **Author(s)**: Paul Balister, Béla Bollobás, Robert Morris, Julian Sahasrabudhe, Marius Tiba
- **Copyright**: Copyright © 2022 Paul Balister, Béla Bollobás, Robert Morris, Julian Sahasrabudhe, Marius Tiba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01417 (`arXiv:2211.01417v1`); Acta Mathematica Hungarica, 161 (2020), 540-549
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
