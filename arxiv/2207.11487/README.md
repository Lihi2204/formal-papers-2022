# Convergence in Mean for $d$-Dimensional Arrays of Random Vectors in Hilbert Spaces under Cesàro Uniform Integrability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `Dat.tex` (`arXiv:2207.11487v1`, submitted 2022-07-23).

### 1. Theorem 3.2(i): Missing Nonnegativity Hypothesis on the Test Function $\phi$

- **Source location**: Section 3, Theorem 3.2, lines 352–360, and the proof of part (i), lines 364–378 (`Dat.tex`, `arXiv:2207.11487v1`).
- **Note**: In Theorem 3.2, condition (A) requires only a measurable function $\phi$ defined on $[0, \infty)$ with $\phi(0) = 0$ such that $\phi(t)/t \to \infty$ as $t \to \infty$ and
  $$\sup_{\mathbf{n} \succ \mathbf{1}} \frac{1}{|\mathbf{n}|} \sum_{\mathbf{i} \prec \mathbf{n}} \mathbb{E}\bigl(\phi(|X_{\mathbf{i}}|)\bigr) < \infty,$$
  without assuming $\phi(t) \ge 0$ (or boundedness from below) on $[0, \infty)$. In the proof of part (i) (line 371), the step
  $$\mathbb{E}\bigl(|X_{\mathbf{i}}|\mathbf{1}(|X_{\mathbf{i}}| > a)\bigr) \le \mathbb{E}\!\left(\frac{\varepsilon\,\phi(|X_{\mathbf{i}}|)\mathbf{1}(|X_{\mathbf{i}}| > a)}{K + 1}\right) < \varepsilon$$
  omits the indicator $\mathbf{1}(|X_{\mathbf{i}}| > a)$ on the right-hand side, which requires $\phi(|X_{\mathbf{i}}|) \ge 0$ on $\{|X_{\mathbf{i}}| \le a\}$ (as well as $K + 1 > 0$).
- **Counterexample**: Take $d = 1$ on $([0, 1], \mathcal{B}([0, 1]), \mathrm{Lebesgue})$ and define the Borel measurable function $\phi : [0, \infty) \to \mathbb{R}$ by $\phi(0) = 0$, $\phi(t) = -\lfloor 1/t \rfloor$ for $0 < t \le 1$, and $\phi(t) = t^2$ for $t > 1$. Then $\phi(0) = 0$ and $\phi(t)/t = t \to \infty$ as $t \to \infty$. For each integer $m \ge 1$, define the two-valued random variable $X_m(\omega) = m + 1$ for $\omega \in [0, \frac{1}{m+1})$ and $X_m(\omega) = \frac{1}{m+1}$ for $\omega \in [\frac{1}{m+1}, 1]$. Then $\phi(|X_m|) \in L^1$ with
  $$\mathbb{E}\bigl[\phi(|X_m|)\bigr] = \frac{1}{m+1}(m+1)^2 + \frac{m}{m+1}\bigl(-(m+1)\bigr) = 1$$
  for every $m \ge 1$, so $\frac{1}{n}\sum_{m=1}^n \mathbb{E}[\phi(|X_m|)] = 1$ for all $n \ge 1$. However, for any $a > 0$ and every $m > a$, $\mathbb{E}[|X_m|\mathbf{1}(|X_m| > a)] = \frac{1}{m+1}(m+1) = 1$, so $\sup_{n \ge 1} \frac{1}{n}\sum_{m=1}^n \mathbb{E}[|X_m|\mathbf{1}(|X_m| > a)] = 1$ for all $a > 0$, and $\{X_n\}$ is not uniformly integrable in the Cesàro sense. (Setting $\widetilde{X}_{(n_1, \dots, n_d)}(\omega) = X_{n_1}(\omega)$ extends the counterexample to every dimension $d \ge 1$.)
- **Lean formalization**:
  - Counterexample (with both $X_m \in L^1$ and $\phi(|X_m|) \in L^1$, in $d = 1$ and every $d \ge 1$): `Papers.arxiv_2207_11487.theorem32_i_counterexample_without_nonneg`, `Papers.arxiv_2207_11487.theorem32_i_counterexample_without_nonneg_of_pos`, and `integrable_counterexampleArray` in `Papers/arxiv_2207_11487/Errata.lean`.
  - Repaired sufficiency theorems (under `∀ t ≥ 0, 0 ≤ φ t` on any measure space, and sharply under `∃ c, ∀ t ≥ 0, c ≤ φ t` on probability spaces) and full equivalence: `Papers.arxiv_2207_11487.theorem32_i`, `Papers.arxiv_2207_11487.theorem32_i_of_bddBelow`, and `Papers.arxiv_2207_11487.theorem32_iff` in `Papers/arxiv_2207_11487/CesaroCriteria.lean`.

### 2. Minor Proof-Step Notes (Statements Unaffected)

- **Line 433 (`Dat.tex`, proof of Theorem 3.2(ii))**: For a nonnegative random variable $Y = |X_{\mathbf{k}}|$ and integer $N_j \ge 1$, the tail sum $\sum_{i = N_j}^{\infty} \mathbb{P}(|X_{\mathbf{k}}| > i)$ is in general bounded above by $\mathbb{E}[|X_{\mathbf{k}}|\mathbf{1}(|X_{\mathbf{k}}| \ge N_j)]$ rather than equal to it (for instance, when $|X_{\mathbf{k}}| \equiv N_j$, the sum is $0$ while the expectation is $N_j$). Since only the upper bound $\le$ is used on line 434, the conclusion of Theorem 3.2(ii) holds unchanged.
- **Line 226 (`Dat.tex`, proof of Theorem 2.2)**: The final displayed equation writes $|\mathbf{n}| \to 0$ as a typographical slip for $|\mathbf{n}| \to \infty$ (as written in equation (24) and line 222).

## Source & Attribution

- **Title**: *A note on convergence in mean for $d$-dimensional arrays of random vectors in Hilbert spaces under the Ces\`{a}ro uniform integrability*
- **Author(s)**: Dat Thai Van
- **Copyright**: Copyright © 2022 Dat Thai Van (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11487 (`arXiv:2207.11487v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory formalizes the results of Dat Thai Van (`arXiv:2207.11487v1`, `Dat.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or extra axioms.

All sections of the paper are formalized:
1. **Multidimensional positive integer lattice and Cesàro uniform integrability** (Section 1): positive integer lattice $\mathbb{Z}^d_+$ ($d \ge 1$) with coordinatewise order $\mathbf{m} \prec \mathbf{n}$, product volume $|\mathbf{n}| = \prod_{r=1}^d n_r$, limit filter $|\mathbf{n}| \to \infty$, and Cesàro uniform integrability in both extended-nonnegative (`ENNReal`) and Bochner `ℝ` formulations, including automatic $L^1$ integrability of every entry of a Cesàro uniformly integrable array.
2. **Convergence in mean for maximal partial normed sums** (Section 2):
   - **Theorem 2.1**: $L^p$ convergence ($0 < p < 1$) of $\max_{\mathbf{1} \prec \mathbf{k} \prec \mathbf{n}} \bigl\|\sum_{\mathbf{i} \prec \mathbf{k}} X_{\mathbf{i}}\bigr\| / |\mathbf{n}|^{1/p} \to 0$ as $|\mathbf{n}| \to \infty$ for arbitrary (possibly dependent) arrays of $\mathcal{H}$-valued random vectors whenever $\{\|X_{\mathbf{n}}\|^p\}$ is uniformly integrable in the Cesàro sense.
   - **Lemma 2.4 & Theorem 2.2**: complete proof of Móricz's $d$-dimensional Rademacher–Menshov $L^2$ maximal inequality for pairwise independent mean-zero $\mathcal{H}$-valued random vectors (`PaperLib.Probability.RademacherMenshov` and `lemma24`), and $L^1$ convergence of $\max_{\mathbf{1} \prec \mathbf{k} \prec \mathbf{n}} \bigl\|\sum_{\mathbf{i} \prec \mathbf{k}} (X_{\mathbf{i}} - \mathbb{E} X_{\mathbf{i}})\bigr\| / |\mathbf{n}| \to 0$ as $|\mathbf{n}| \to \infty$ for pairwise independent arrays when $\{\|X_{\mathbf{n}}\|\}$ is uniformly integrable in the Cesàro sense.
3. **Characterizations of Cesàro uniform integrability** (Section 3):
   - **Theorem 3.1**: Chandra-type necessary and sufficient characterization via uniform Cesàro $L^1$-boundedness and uniform Cesàro absolute continuity.
   - **Theorem 3.2**: de La Vallée Poussin superlinear criterion (with both the standard nonnegativity hypothesis $\varphi \ge 0$ on $[0, \infty)$ in `theorem32_i` and the sharp lower-boundedness hypothesis on probability spaces in `theorem32_i_of_bddBelow`, together with an explicit counterexample on $([0, 1], \mathrm{Lebesgue})$ showing necessity of lower-boundedness; see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2207_11487`) |
|:--- |:--- |:--- |
| Section 1 (Introduction & Cesàro UI) | `Papers/arxiv_2207_11487/Lattice.lean` | `Lattice`, `latticeNorm`, `latticeIic`, `latticeAtTop`, `cesaroTailAvg`, `CesaroUniformIntegrable`, `cesaroUniformIntegrable_iff_real`, `CesaroUniformIntegrable.integrable` |
| Section 2 (Main Results: Thm 2.1, Lem 2.4, Thm 2.2) | `Papers/arxiv_2207_11487/MeanConvergence.lean` | `maxPartialNorm`, `theorem21`, `theorem21_eLpNorm`, `lemma24`, `theorem22`, `theorem22_eLpNorm` |
| Section 3 (Criteria: Thm 3.1, Thm 3.2) | `Papers/arxiv_2207_11487/CesaroCriteria.lean` | `theorem31`, `theorem31_real`, `theorem32_i`, `theorem32_i_of_bddBelow`, `theorem32_ii`, `theorem32_iff` |
| Section 3 (Counterexample to un-repaired Thm 3.2(i)) | `Papers/arxiv_2207_11487/Errata.lean` | `counterexamplePhi`, `counterexampleArray`, `integrable_counterexampleArray`, `theorem32_i_counterexample_without_nonneg`, `theorem32_i_counterexample_without_nonneg_of_pos` |
| Non-vacuity & intended-domain witnesses | `Papers/arxiv_2207_11487/Witnesses.lean` | `exists_hilbert_rademacher_array_witness`, `exists_unbounded_cesaroUniformIntegrable_witness` |
| Umbrella export | `Papers/arxiv_2207_11487.lean` | Re-exports all modules above |
