# Remarks on Some Conditional Generalized Borel–Cantelli Lemmas (`arXiv:2211.15964`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of B. L. S. Prakasa Rao, *Remarks on some conditional generalized Borel-Cantelli lemmas* (`arXiv:2211.15964v1`, 2022-11-29).

## Formalization Notes

All references below target the compiled LaTeX source `main.tex` (`arXiv:2211.15964v1`, 2022-11-29). Every discrepancy is accompanied by compiling counterexamples on genuine probability spaces (`[IsProbabilityMeasure P]`) in [`Errata.lean`](Papers/arxiv_2211_15964/Errata.lean) and repaired formalizations in [`Section1.lean`](Papers/arxiv_2211_15964/Section1.lean), [`Section2.lean`](Papers/arxiv_2211_15964/Section2.lean), and [`Section5.lean`](Papers/arxiv_2211_15964/Section5.lean).

1. **Theorem 1.2 (`main.tex:231`, Second Borel–Cantelli Lemma): convergent vs. divergent sum hypothesis**
   - *Discrepancy*: The hypothesis prints $\sum_{n=1}^\infty P(A_n) < \infty$ in place of $\sum_{n=1}^\infty P(A_n) = \infty$. By Theorem 1.1, a convergent probability sum implies $P(\limsup A_n) = 0$ rather than $1$.
   - *Counterexample*: `counterexample_theorem_1_2` (`Errata.lean`) and `theorem_1_2_literal_counterexample` (`Section1.lean`) construct mutually independent events with convergent probability sum and $P(\limsup A_n) = 0 \neq 1$.
   - *Repair*: `theorem_1_2_repaired` (`Section1.lean`) replaces the hypothesis with `(∑' n : ℕ, P (A (n + 1))) = ∞`.

2. **Equation (1.1) and Theorem 3.4 (`main.tex:234–237, 407–411`): prefix-only vs. full finite-subset conditional independence**
   - *Discrepancy*: Equation (1.1) defines conditional independence of $\{A_n, n \ge 1\}$ via prefix factorizations $P(\bigcap_{i=1}^n A_i \mid \mathcal{F}) = \prod_{i=1}^n P(A_i \mid \mathcal{F})$ a.s. for $n \ge 1$. Under prefix factorization alone, $\{A_n^c\}$ need not factor conditionally (for instance when $A_1 = \emptyset$ and $A_k = B$ for $k \ge 2$), making the complement-product step (`main.tex:413–417`) and conclusion of Theorem 3.4 false.
   - *Counterexample*: `counterexample_eq_1_1_theorem_3_4` (`Errata.lean`) takes fair Bernoulli $B = \{\mathrm{true}\}$ on $\mathrm{Bool}$ with $A_1 = \emptyset$, $A_k = B$ ($k \ge 2$), $\mathcal{F} = \bot$, and $\psi(N) = 2N + 1$; prefix factorization and the divergence rate hold, yet at $n = 2, N = 2$ both $\bigcup_{i=2}^{\psi(3)} A_i$ and $\bigcup_{i=1}^{\psi(3)} A_i$ have conditional probability $1/2 < 1 - e^{-2}$.
   - *Repair*: `theorem_3_4_tail` and `theorem_3_4` (`Section3.lean`) use full finite-subset conditional independence `ProbabilityTheory.IsCondIndepEventFamily`.

3. **Theorem 2.1 (`main.tex:335–360`): converse implication $(2.1) \implies (2.2)$**
   - *Discrepancy*: While $(2.2) \implies (2.1)$ holds unconditionally (`theorem_2_1_forward`), the proof in `main.tex:357–360` verifies only the contrapositive of $(2.2) \implies (2.1)$ and then asserts $(2.1) \implies (2.2)$. Whenever $P(\limsup A_n \mid \mathcal{F}) = 1$ a.s., the tail intersection $A_n^* = \bigcap_{k=n}^\infty A_k^c \subseteq (\limsup A_n)^c$ satisfies $P(A_n^* \mid \mathcal{F}) = 0$ a.s. for every $n$, so the defining relation $P(A_n^c \cap A_{n+1}^* \mid \mathcal{F}) = [P(A_n^c \mid \mathcal{F})]^{\alpha_n} P(A_{n+1}^* \mid \mathcal{F})$ holds identically as $0 = 0$ for any sequence $\alpha_n \ge 0$, including summable positive sequences.
   - *Counterexamples*: `counterexample_theorem_2_1_converse` (on $\mathbb{N} \to \mathrm{Bool}$ with $\alpha_n = 2^{-n}$), `counterexample_theorem_2_1_converse_lebesgue` (on $[0,1]$ with $A_n = (2^{-n}, 1]$ and $\alpha_n = n^{-2}$), and `theorem_2_1_converse_counterexample` (`Section2.lean`).
   - *Repair*: `theorem_2_1_forward` (`Section2.lean`) formalizes the valid implication $(2.2) \implies (2.1)$.

4. **Section 2 unnumbered coefficient formula (`main.tex:362–363`): $A_{n+1}$ in place of $A_{n+1}^c$**
   - *Discrepancy*: For the power-$A_n^c$ coefficient $\beta_n$ between $A_n^c$ and $A_{n+1}^c$, the display writes $\log P(A_n^c A_{n+1} \mid \mathcal{F}) - \log P(A_{n+1} \mid \mathcal{F})$ in the numerator instead of $\log P(A_n^c A_{n+1}^c \mid \mathcal{F}) - \log P(A_{n+1}^c \mid \mathcal{F})$.
   - *Counterexample*: `counterexample_line_363_formula` (`Errata.lean`) exhibits uniform events on $\mathrm{Fin}\,8$ with $\beta_n = 2$ for which the printed expression evaluates to $(\log(3/8) - \log(1/2))/\log(1/2) \neq 2$.
   - *Repair*: `powerCondIndepCoeff_markov_formula` and `powerCondIndepCoeff_markov_formula_of_measurable` (`Section2.lean`) formalize the identity with $(A_{n+1})^c$.

5. **Lemma 5.1 (`main.tex:483–491`): existential index $n > m$ outside the almost-sure quantifier**
   - *Discrepancy*: Equation (5.2) places $\exists n > m$ before "almost surely", requiring a single deterministic horizon $n$ independent of $\omega$. For non-trivial $\mathcal{F}$, conditional probabilities converge pointwise a.s. as $n \to \infty$ rather than uniformly in $\omega$, so (5.1) does not imply the uniform deterministic form of (5.2).
   - *Counterexample*: `counterexample_lemma_5_1` (`Errata.lean`) takes $\Omega = \mathbb{N}$ with geometric probability $P(\{k\}) = 2^{-(k+1)}$, $\mathcal{F} = \top$, $A_i = \{k \mid k < i\}$, and $a_j = 1$; (5.1) holds a.s., yet for $m = 1, \ell = 1$ and any deterministic $n > 1$, the event $\{n + 1\}$ has positive measure $2^{-(n+2)}$ on which (5.2) fails.
   - *Repair*: `lemma_5_1_repaired_ereal` and `lemma_5_1_repaired_real` (`Section5.lean`) place `∃ n > m` inside `∀ᵐ ω ∂P`.

6. **Lemma 5.2 (`main.tex:495–499`): omitted conditioning on LHS and deterministic $n > m$**
   - *Discrepancy*: Equation (5.3) writes the unconditional probability $P(\bigcup_{i=m+1}^n A_i)$ on the left-hand side instead of $P(\bigcup_{i=m+1}^n A_i \mid \mathcal{F})$, and also places $\exists n > m$ outside the almost-sure quantifier.
   - *Counterexamples*: `counterexample_lemma_5_2_unconditional` (`Errata.lean`, on $\mathrm{Bool} \times [0,1]$ with $\mathcal{F} = \sigma(\mathrm{fst})$) disproves the unconditional LHS even when $n$ may depend on $\omega$; `counterexample_lemma_5_2_det` (`Errata.lean`, on $\mathbb{N}$) disproves deterministic outer $\exists n > m$ even when conditioning `| ℱ` is restored.
   - *Repair*: `lemma_5_2_repaired` (`Section5.lean`) restores `condSetProb ℱ P` on the union and moves `∃ n > m` inside `∀ᵐ ω ∂P`.

7. **Lemma 5.3 (`main.tex:501–505`, Conditional Chung–Erdős inequality): mismatched upper index `j` vs. `n`**
   - *Discrepancy*: The left-hand side sums over $1 \le k \le n$ while the right-hand side of (5.4) uses a free index $j$ unrelated to $n$.
   - *Counterexample*: `counterexample_lemma_5_3` (`Errata.lean`) exhibits $n = 1$, $A_1 = \emptyset$, $j = 2$, $A_2 = \Omega$ on $\mathrm{Bool}$, where the left-hand side is $0$ and the right-hand side is $1$.
   - *Repair*: `lemma_5_3_prod` and `lemma_5_3_repaired` (`Section5.lean`) align the right-hand sums to `Finset.Icc 1 n`.

8. **Theorem 5.4 (`main.tex:511–517`, Quantitative conditional Kochen–Stone theorem): deterministic $n > m$ outside `∀ᵐ ω` (and `k = 1` vs. `k = m + 1`)**
   - *Discrepancy*: Theorem 5.4 places $\exists n > m$ before "almost surely", which fails even when the rate function $\phi$ is deterministic and even with the prefix union $\bigcup_{k=1}^n A_k$ on the left-hand side (which is also weaker than the tail union $\bigcup_{k=m+1}^n A_k$ needed for Lemma 5.1).
   - *Counterexample*: `counterexample_theorem_5_4` (`Errata.lean`) takes $\Omega = \mathbb{N} \times \mathrm{Fin}\,10$ with geometric $\times$ uniform measure, $\mathcal{F} = \sigma(\mathrm{fst})$, $A_k = \{\omega \mid \omega.1 + 1 < k \vee \omega.2 = 0\}$, deterministic $\phi(N) = 10N$, $m = 1$, $\ell = 2$, and $g(i) = 10i + 1$; for every deterministic $n > 1$, taking $j = 10n \in [n, g(n)]$ violates (5.5) on $\{\omega \mid \omega.1 = n\}$ of positive measure $2^{-(n+1)}$.
   - *Repair*: `theorem_5_4_repaired_tail` (with $\bigcup_{k=m+1}^n A_k$) and `theorem_5_4_repaired` (with $\bigcup_{k=1}^n A_k$) in [`Section5.lean`](Papers/arxiv_2211_15964/Section5.lean) place `∃ n > m` inside `∀ᵐ ω ∂P`.

## Source & Attribution

- **Title**: *Remarks on some conditional generalized Borel-Cantelli lemmas*
- **Author**: B. L. S. Prakasa Rao
- **Copyright**: Copyright © 2022 B. L. S. Prakasa Rao (retained under the Creative Commons license below)
- **Source**: [arXiv:2211.15964](https://arxiv.org/abs/2211.15964) (`v1`, 2022-11-29, `main.tex` with `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or conditions of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint. Mathematical statements and proofs were translated into Lean 4, routine measurability and positive-denominator hypotheses were made explicit, and statement discrepancies listed in `## Formalization Notes` were repaired with accompanying counterexamples. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Carriers**: Events and sub-$\sigma$-algebras are formalized directly on Mathlib probability spaces `Measure Ω` (`[IsProbabilityMeasure P]` / `[IsFiniteMeasure P]`), sub-$\sigma$-algebras `ℱ ≤ mΩ`, and conditional expectations `MeasureTheory.condSetProb ℱ P A = P[A.indicator 1 | ℱ]`. Random rate functions `φ` and `ψ` require only ambient `mΩ`-measurability (handled via the `ℱ`-measurable conditional essential infimum `MeasureTheory.condEssInf`).
- **Amended statements**: Theorem 1.2, the converse direction of Theorem 2.1, the unnumbered coefficient formula in Section 2, and the Section 5 quantifier/conditioning/index discrepancies are amended in the formalization and documented with compiling counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_2211_15964.*`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2211_15964.lean`](Papers/arxiv_2211_15964/) | Umbrella | Re-exports `Section1`–`Section5` and `Errata` |
| [`Section1.lean`](Papers/arxiv_2211_15964/Section1.lean) | Section 1 (lines 221–325) | `theorem_1_1`, `theorem_1_2_repaired`, `IsPrefixCondIndepEvents`, `IsCondIndepRealSeq`, `theorem_1_3`, `theorem_1_4`, `theorem_1_5`, `theorem_1_6`, `tsum_condSetProb_inter_compl_eq`, `theorem_1_7`, `witness_theorem_1_5` |
| [`Section2.lean`](Papers/arxiv_2211_15964/Section2.lean) | Section 2 (lines 327–364) | `IsPowerCondIndepCoeff`, `tailComplInter`, `theorem_2_1_forward`, `powerCondIndepCoeff_markov_formula`, `witness_theorem_2_1_forward` |
| [`Section3.lean`](Papers/arxiv_2211_15964/Section3.lean) | Section 3 (lines 365–444) | `theorem_3_1`, `theorem_3_2`, `theorem_3_3`, `theorem_3_4_tail`, `theorem_3_4`, `second_cond_borel_cantelli_of_theorem_3_4`, `witness_theorem_3_3`, `witness_theorem_3_4` |
| [`Section4.lean`](Papers/arxiv_2211_15964/Section4.lean) | Section 4 (lines 445–478) | `lemma_4_1_prod`, `lemma_4_1`, `erdosRenyiIndex`, `theorem_4_2`, `witness_theorem_4_2` |
| [`Section5.lean`](Papers/arxiv_2211_15964/Section5.lean) | Section 5 (lines 479–518) | `lemma_5_1_repaired_ereal`, `lemma_5_1_repaired_real`, `lemma_5_2_repaired`, `lemma_5_3_prod`, `lemma_5_3_repaired`, `theorem_5_4_repaired_tail`, `theorem_5_4_repaired`, `witness_theorem_5_4_repaired` |
| [`Errata.lean`](Papers/arxiv_2211_15964/Errata.lean) | Compiled discrepancies | `counterexample_theorem_1_2`, `counterexample_eq_1_1_theorem_3_4`, `counterexample_theorem_2_1_converse`, `counterexample_theorem_2_1_converse_lebesgue`, `counterexample_line_363_formula`, `counterexample_lemma_5_1`, `counterexample_lemma_5_2_unconditional`, `counterexample_lemma_5_2_det`, `counterexample_lemma_5_3`, `counterexample_theorem_5_4` |

Reusable single-$\sigma$-algebra conditional Borel–Cantelli primitives (`MeasureTheory.condSetProb`, `MeasureTheory.condEssInf`, `ProbabilityTheory.IsCondIndepEventFamily`, conditional Chung–Erdős, conditional $m$-step Barndorff-Nielsen, and conditional Kochen–Stone) live in `PaperLib.Probability.BorelCantelli.Subsigma`.

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Probability.BorelCantelli.Subsigma Papers.arxiv_2211_15964
lake exe runLinter --no-build PaperLib.Probability.BorelCantelli.Subsigma Papers.arxiv_2211_15964
lake exe module-system PaperLib.Probability.BorelCantelli.Subsigma Papers.arxiv_2211_15964
lake exe axioms --module PaperLib.Probability.BorelCantelli.Subsigma
lake exe axioms --module Papers.arxiv_2211_15964
```
