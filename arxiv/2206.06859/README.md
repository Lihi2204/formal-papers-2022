# A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem (`arXiv:2206.06859v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yuke Liao's paper *"A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem"* (`arXiv:2206.06859v6`, `mypaper_test.tex`).

## Formalization Notes

The notes below record three mathematical discrepancies encountered while formalizing Yuke Liao, *"A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem"* (`arXiv:2206.06859v6`, compiled source `mypaper_test.tex`), together with compiling Lean 4 counterexamples under all stated assumptions and the corresponding amended theorems.

### Summary

1. **Lemma 3.7 (`mypaper_test.tex:662–668`)**: omits the assumption that $A_i$ is infinite.
2. **Lemma 3.8 (`mypaper_test.tex:683–701`)**: omits the upper bound $r \le |B^n| = 2^n$ and writes the cyclic congruence modulo $r$ rather than modulo $|B^n| = 2^n$.
3. **Theorem 3.10 proof step (`mypaper_test.tex:726`)**: infers $w + x \in FS(A_i)$ from $x \in A_i$, $w \in FS(A_i)$, and $\mu(x) < \lambda(w)$ without requiring the summands of $w$ to avoid $x$ or lie binary-apart from $x$.

---

### 1. Omitted Infinitude Assumption in Lemma 3.7

- **Source location**: Lemma 3.7 (`mypaper_test.tex:662–668`, `arXiv:2206.06859v6`).
- **Printed statement**: *"Let $A_i$ be a $\Pi_3^0$ set with weak apartness and $n$ be a number such that $I(n) = i$. Then for any $r > 1$ and $Y$, there exists a sequence $x_1 \ll x_2 \ll \cdots \ll x_r$ all in $A_i$ such that (1) $\lambda(x_1) > Y$, (2) for any $g \in (0, r)$, $\lim_s Q_n(\mu(x_g), \lambda(x_{g+1}), s) = x_g$."*
- **Note**: Unlike Lemmas 3.3, 3.6, 3.8, and Theorem 3.10, the statement does not assume that $A_i$ is infinite, yet $I(n) = i$ can occur for a finite nonempty (even singleton) $\Pi_3^0$ set with weak apartness, in which no pair $x_1 \ll x_2$ exists (for any $r > 1$). Indeed, the proof (`mypaper_test.tex:676–677`) selects $x_1 \in A_i$ with $\lambda(x_1) > Y$ and $x_2 \gg x_1$ in $A_i$ with $\lambda(x_2) > k_0$.
- **Lean counterexample**: `Papers.arxiv_2206_06859.lem_final1_counterexample_finite` ([Pi03Priority.lean](Papers/arxiv_2206_06859/Pi03Priority.lean)), proving that `pi03Set 0 = {2}` is $\Pi_3^0$, satisfies `HasWeakApartness (pi03Set 0)`, and satisfies `pi03ChoiceLim 1 = (0 : ℕ∞)`, yet `¬ ∃ x₁ ∈ pi03Set 0, ∃ x₂ ∈ pi03Set 0, BinaryApart x₁ x₂`.
- **Formalization**: `Papers.arxiv_2206_06859.lem_final1` ([Pi03Priority.lean](Papers/arxiv_2206_06859/Pi03Priority.lean)) adds the explicit hypothesis `(hinf : (pi03Set i).Infinite)`.

---

### 2. Omitted Cardinality Bound $r \le 2^n$ and Modulus Notation in Lemma 3.8

- **Source location**: Lemma 3.8 (`mypaper_test.tex:683–701`, `arXiv:2206.06859v6`).
- **Printed statement**: *"Let $A_i$ be an infinite $\Pi_3^0$ set with weak apartness, $n$ be a natural number such that $I(n) = i$ and $R(n, w)$ be the function constructed. For any $r > 1$, there exist $r$ different numbers $w_j, j < r$ in $FS(A_i)$ such that (1) for any $w_j$, $\lambda(w_j) > n$; (2) for any two different $w_{j_1}$ and $w_{j_2}$, $R(n, w_{j_1}) \neq R(n, w_{j_2})$."*
- **Note**: By construction (`mypaper_test.tex:593–594`), $R(n, w)$ always takes values in $B^n$, which has cardinality $|B^n| = 2^n$. Consequently, whenever $r > 2^n$, it is impossible by the pigeonhole principle for $r$ inputs $w_0, \dots, w_{r-1}$ to have pairwise distinct values $R(n, w_j)$. Moreover, the step congruences in the proof (`mypaper_test.tex:697–700`) write $\bmod r$ even though $R_0(n, \cdot)$ is constructed via Corollary 1 with modulus $|B^n| = 2^n$ (`mypaper_test.tex:593–594`), so $R_0(n, w_{h_1}) \equiv R_0(n, w_{h_2}) - (h_1 - h_2) \pmod{2^n}$ gives distinctness precisely when $0 < |h_1 - h_2| < r \le 2^n$. (In Lemma 3.9, `mypaper_test.tex:712`, Lemma 3.8 is invoked only at $r = |B^n| = 2^n$, where $r \le 2^n$ holds for $n \ge 1$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2206_06859.not_exists_pairwise_ne_pi03R_of_two_pow_lt` ([Pi03WeakApartness.lean](Papers/arxiv_2206_06859/Pi03WeakApartness.lean)): shows by pigeonhole on `bitBlock n` that for every $n, r \in \mathbb{N}$ with $2^n < r$, no `w : Fin r → ℕ` has pairwise distinct `pi03R n (w j)` values.
  - `Papers.arxiv_2206_06859.lem_final3_counterexample_gt_two_pow` ([Pi03WeakApartness.lean](Papers/arxiv_2206_06859/Pi03WeakApartness.lean)): exhibits an infinite $\Pi_3^0$ set `pi03Set i = {2 ^ (2 * k) | k : ℕ}` with weak apartness and a block `n` with `pi03ChoiceLim n = (i : ℕ∞)` satisfying all printed hypotheses of Lemma 3.8 at $r = 2^n + 1 > 1$, for which the conclusion fails.
- **Formalization**: `Papers.arxiv_2206_06859.lem_final3` ([Pi03WeakApartness.lean](Papers/arxiv_2206_06859/Pi03WeakApartness.lean)) adds the bound `(hr_le : r ≤ 2 ^ n)` and carries out the recurrence modulo $2^n$.

---

### 3. Unjustified Closure Inference in the Proof of Theorem 3.10

- **Source location**: Proof of Theorem 3.10 (`mypaper_test.tex:726`, `arXiv:2206.06859v6`).
- **Printed step**: After obtaining $x \in B^n \cap A_i$, $w \in FS(A_i)$, and $\lambda(w) > n$ with $R(n, w) = x$ from Lemma 3.9, the proof writes: *"Because $\lambda(w) > n = \mu(x)$, both $w$ and $w + x$ are in $FS(A_i)$."*
- **Note**: For a general set $A_i$ (even an infinite computable $\Pi_3^0$ set with weak apartness), knowing $x \in A_i$, $w \in FS(A_i)$, and $\mu(x) < \lambda(w)$ does not imply $w + x \in FS(A_i)$, because $w$ may be formed from summands whose binary supports overlap $x$ or include $x$ itself while cancelling low bits into $\lambda(w) > \mu(x)$.
- **Lean counterexample**: `Papers.arxiv_2206_06859.thm_c2s3_main1_step_counterexample` ([Pi03WeakApartness.lean](Papers/arxiv_2206_06859/Pi03WeakApartness.lean)), proving that $A = \{3, 5\} \cup \{2^{4(k+1)} \mid k \in \mathbb{N}\}$ is an infinite $\Pi_3^0$ set satisfying `HasWeakApartness A`, with $x = 3 \in A$, $w = 8 = 3 + 5 \in FS(A)$, and $\mu(3) = 1 < 3 = \lambda(8)$, yet $w + x = 11 \notin FS(A)$.
- **Formalization**: `Papers.arxiv_2206_06859.lem_final3` and `Papers.arxiv_2206_06859.lem_final4` ([Pi03WeakApartness.lean](Papers/arxiv_2206_06859/Pi03WeakApartness.lean)) directly record that $w$ lies in `FS({y ∈ pi03Set i | BinaryApart x y})` (since every summand $y$ has $n = \mu(x) < \lambda(y)$), and `Papers.arxiv_2206_06859.add_mem_finiteSums_of_finiteSums_binaryApart` ([Pi03WeakApartness.lean](Papers/arxiv_2206_06859/Pi03WeakApartness.lean)) deduces $w + x \in FS(A_i)$ validly for Theorem 3.10 (`thm_c2s3_main1`).

## Source & Attribution

- **Title**: *A recursive coloring function without $\Pi_3^0$ solution for Hindman theorem* (also titled *"A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem"* in `mypaper_test.tex`)
- **Author(s)**: Yuke Liao
- **Copyright**: Copyright © 2022 Yuke Liao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06859 (`arXiv:2206.06859v6`, `mypaper_test.tex`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered results**: All definitions, constructions, lemmas, propositions, theorems, and corollaries across Sections 1–4 of `mypaper_test.tex` (`arXiv:2206.06859v6`)—including `thm_hindman`, `thm_bhs_upper` / `thm_bhs_upper_computable`, `lem_ch1s1_improvement`, `thm_pi03_unsolvability`, `thm_bhs_lower` / `thm_bhs_lower_relativized`, `thm_restricted_hindman_r_k`, `thm_restricted_hindman_k`, and the joint non-vacuity checks—are formalized in `Papers/arxiv_2206_06859/`.
- **Formalization notes and repairs**: Three localized statement or proof-step discrepancies found in `arXiv:2206.06859v6` (omitted infinitude in Lemma 3.7, omitted bound $r \le 2^n = |B^n|$ and modulus notation in Lemma 3.8, and an unjustified finite-sum closure step in the proof of Theorem 3.10) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.
- **Open questions (Section 5)**: Questions 1–3 at the end of `mypaper_test.tex` are open problems without asserted proofs and are outside formal theorem coverage.

## Axioms

All results proved in Sections 2–4 (including the paper's main $\Delta^0_3$- and $\Pi^0_3$-unsolvability theorems `delta03_unsolvability`, `delta03_ht_le_three_unsolvability_fin`, `pi03_ht_unsolvability_fin`, `thm_pi03_unsolvability`, `lem_ch1s1_improvement`, `thm_hindman`, `thm_bhs_lower`, `thm_bhs_lower_relativized`, `thm_restricted_hindman_r_k`, `thm_restricted_hindman_k`, and all non-vacuity checks and counterexamples) depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The Section 1 background upper-bound theorems `thm_bhs_upper` and `thm_bhs_upper_computable` additionally depend on one allowlisted `PaperLib` `@[megatheorem]`:

- `PaperLib.Computability.blassHirstSimpson_omegaPlusOne_upperBound` (`PaperLib/Computability/TuringDegree/EffectiveHindman.lean`) — Blass, Hirst, and Simpson (1987), Theorem 1.1: every finite coloring $c : \mathbb{N} \to \mathrm{Fin}\,r$ has an infinite positive Hindman solution Turing reducible to $c^{(\omega+1)}$.

## Module Map

### Paper Formalization (`Papers.arxiv_2206_06859`)

- [Defs.lean](Papers/arxiv_2206_06859/Defs.lean) — Highest/lowest binary bit functions (`mu`, `lam`), apartness (`BinaryApart`, `HasApartness`), dyadic blocks (`bitBlock`, `bitBlockLe`), `HasWeakApartness`, and the binary-ones parity coloring (`example_2_2`).
- [Delta03Approximations.lean](Papers/arxiv_2206_06859/Delta03Approximations.lean) — Uniform primitive-recursive `{0, 1}`-valued double-limit approximations (`delta03Approx`, `prop_limit1`).
- [Pi03Approximations.lean](Papers/arxiv_2206_06859/Pi03Approximations.lean) — Uniform monotone stage approximations and $\Pi^0_3$ enumeration (`pi03Approx`, `pi03Limit`, `pi03Set`, `lem_list`).
- [RequestTree.lean](Papers/arxiv_2206_06859/RequestTree.lean) — Dyadic interval decomposition and tree acyclicity of request graphs.
- [TreeColoring.lean](Papers/arxiv_2206_06859/TreeColoring.lean) — Total computable request-tree colorings and cyclic congruence bounds (`lem_main0`, `lem_main`).
- [PartialRequestColoring.lean](Papers/arxiv_2206_06859/PartialRequestColoring.lean) — Uniform computable partial request-tree colorings via single-oracle codes (`col_pre1`).
- [Pi03Priority.lean](Papers/arxiv_2206_06859/Pi03Priority.lean) — Block minimum and element guessing (`lem_single`, `lem_pi03BlockMin`), priority choice (`pi03Choice`), triple-limit stabilization (`lem_lim1`, `lem_lim2`), finite-set counterexample (`lem_final1_counterexample_finite`), and stabilization chains (`lem_final1`).
- [Delta03Unsolvability.lean](Papers/arxiv_2206_06859/Delta03Unsolvability.lean) — $\Delta^0_3$ weak-apartness unsolvability (`lem_oldlem2`, `lem_c1s2_final2`, `prop_result0`), effective apartness thinning (`hindman_apartness_thinning`), and $\Delta^0_3$-unsolvability of Hindman's theorem (`delta03_unsolvability`).
- [Pi03WeakApartness.lean](Papers/arxiv_2206_06859/Pi03WeakApartness.lean) — $\Pi^0_3$ priority coloring (`pi03Coloring`), pigeonhole counterexamples (`lem_final3_counterexample_gt_two_pow`) and repaired coverage (`lem_final3`), hitting (`lem_final4`), binary-apart closure repair (`thm_c2s3_main1_step_counterexample`, `add_mem_finiteSums_of_finiteSums_binaryApart`), and Theorem 3.10 (`thm_c2s3_main1`, `pi03_weakApartness_unsolvability`).
- [UnsolvabilityWithoutApartness.lean](Papers/arxiv_2206_06859/UnsolvabilityWithoutApartness.lean) — Parity four-coloring removing weak apartness (`lem_remove`, `lem_remove_fin`), unconditional $\Delta^0_3$-unsolvability of $\mathrm{HT}^{\le 3}_8$ (`delta03_ht_le_three_unsolvability_fin`), and unconditional $\Pi^0_3$-unsolvability of $\mathrm{HT}_8$ (`pi03_ht_unsolvability_fin`).
- [Introduction.lean](Papers/arxiv_2206_06859/Introduction.lean) — Section 1 theorems (Theorems 1.1–1.6) and concrete joint non-vacuity checks on `{2 ^ (2 * k) | k}` and `{x | 0 < x}`.

### Shared Domain Prerequisites (`PaperLib`)

- [PaperLib/Combinatorics/Ramsey/FiniteSums.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Ramsey/FiniteSums.lean) — Finite-sums sets (`Set.finiteSums`, `Set.finiteSumsLe`), `Combinatorics.IsHindmanSolution`, `Combinatorics.IsRestrictedHindmanSolution`, and Hindman's theorems.
- [PaperLib/Computability/TuringDegree/DeltaTwo.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/TuringDegree/DeltaTwo.lean) — Post's hierarchy theorem, Shoenfield's limit lemma, and iterated stagewise convergence.
- [PaperLib/Computability/TuringDegree/EffectiveHindman.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/TuringDegree/EffectiveHindman.lean) — $\omega$-jump monotonicity, effective apartness thinning, Blass–Hirst–Simpson jump lower bound, and the allowlisted megatheorem `PaperLib.Computability.blassHirstSimpson_omegaPlusOne_upperBound`.

## Building & Checking

```bash
lake build
lake exe axioms --root Papers
```
