# Formalization of `arXiv:2206.10356v1`: Sums of Fibonacci Numbers Close to a Power of 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elchin Hasanalizade, *"Sums of Fibonacci numbers close to a power of 2"* (`arXiv:2206.10356v1`).

## Formalization Notes

All six numbered results in Elchin Hasanalizade, *"Sums of Fibonacci numbers close to a power of 2"* (`main.tex`, `arXiv:2206.10356v1`, source date `2022-06-14`) hold as stated. Four mathematical discrepancies in the intermediate arguments of Section 1 and Section 3 are documented below with Lean 4 witnesses and adjusted formulations, all proved under standard Lean axioms.

### 1. Initial Fibonacci indexing convention (`main.tex:101`)

- **Source statement**: Section 1 (`main.tex:101`) defines $(F_n)_{n \ge 0}$ by $F_0 = F_1 = 1$ with $F_{n+2} = F_{n+1} + F_n$.
- **Note**: Throughout the remainder of the paper — including $F_0 = 0$ immediately below in the summary of Bugeaud–Mignotte–Siksek, the Lucas identity $L_k = F_{k-1} + F_{k+1}$ (`main.tex:154`), Binet's formula (2.1) (`main.tex:172`), (2.2), and every solution in Section 4 — the standard convention $F_0 = 0, F_1 = 1$ (`Nat.fib`) is used. With shifted indices $F'_k = F_{k+1}$, neither $L_1 = F'_0 + F'_2$ nor the Appendix solution $(42, 29, 28)$ holds.
- **Lean witness**: `Papers.arxiv_2206_10356.shifted_fib_contradicts_appendix_and_lucas` (`MainTheorems.lean`) proves `Nat.fib (0 + 1) + Nat.fib (2 + 1) ≠ Nat.lucas 1` and `¬ IsCloseToPowTwo (Nat.fib (42 + 1) + Nat.fib (29 + 1)) 28`.
- **Resolution**: Standard `Nat.fib` indexing ($F_0 = 0, F_1 = 1$) is used throughout, matching Theorem 1.1, Corollary 1.2, and all 52 Appendix triples.

### 2. Sign slip in the intermediate upper bound of (3.1) (`main.tex:258`)

- **Source statement**: For $n > 1$, (3.1) (`main.tex:258`) writes
  $$F_n = \alpha^n \frac{1 - (-1)^n \alpha^{-2n}}{\sqrt{5}} \le \alpha^n \frac{1 - \alpha^{-6}}{\sqrt{5}} < 0.48\alpha^n.$$
- **Note**: For odd $n \ge 3$, $(-1)^n = -1$, so the numerator factor is $1 + \alpha^{-2n} > 1 > 1 - \alpha^{-6}$. The middle inequality fails at $n = 3$ (and at every odd $n \ge 3$).
- **Lean witness & repair**:
  - `Papers.arxiv_2206_10356.not_fib_three_le_source_eq5` (`Defs.lean`) proves `¬ (Nat.fib 3 : ℝ) ≤ Real.goldenRatio ^ 3 * (1 - Real.goldenRatio ^ (-6 : ℤ)) / Real.sqrt 5`.
  - `Papers.arxiv_2206_10356.fib_le_repaired_eq5` (`Defs.lean`) proves the sharp bound $F_n \le \alpha^n (1 + \alpha^{-6}) / \sqrt{5}$ for all $n \ge 2$.
  - `Papers.arxiv_2206_10356.fib_lt_048_mul_goldenRatio_pow` (`Defs.lean`) confirms that the outer estimate $F_n < 0.48\alpha^n$ still holds for all $n \ge 2$ since $(1 + \alpha^{-6})/\sqrt{5} < 0.48$.

### 3. Missing $\log 2$ factor in Case 2 and Step 1 of Section 3 (`main.tex:404, 409, 453`)

- **Source statements**:
  - In Section 3.1, Case 2 (`main.tex:404`), rearranging the right inequality of (3.3), $a < n\frac{\log\alpha}{\log 2} + 1$, writes
    $$n - a > n \frac{1 - \log\alpha}{\log 2} - 1,$$
    and `main.tex:409` subsequently prints `$a < 2.3 \times 10^{14}$ and $n < 1.6 \times 10^{14}$` (with the numerical bounds on $a$ and $n$ reversed despite $a < n$).
  - In Section 3.2, Step 1 (`main.tex:453`), after bounding $\min\{n-m, n-a\} < 158$, the text concludes that $n - a < 158$ implies $n < 213$.
- **Note**: Subtracting (3.3) from $n$ gives $(\log 2 - \log\alpha)/\log 2 \approx 0.3057$ rather than $(1 - \log\alpha)/\log 2 \approx 0.748$. The printed inequality at `main.tex:404` fails even for solutions in Theorem 1.1 such as $(42, 29, 28)$ (since $42 - 28 = 14 < 30.43 \approx 42(1 - \log\alpha)/\log 2 - 1$). Moreover, (3.3) together with $n - a < 158$ only yields $n \le 516$, not $n < 213$: at $(n, a) = (300, 208)$ both inequalities of (3.3) and $n - a = 92 < 158$ hold while $n \ge 213$.
- **Lean witnesses & repairs**:
  - `Papers.arxiv_2206_10356.not_n_sub_a_source_404` (`Defs.lean`) proves `IsFibSumCloseToPowTwo 42 29 28` while negating the `main.tex:404` inequality at $(42, 28)$.
  - `Papers.arxiv_2206_10356.not_eq7_and_na_lt_158_implies_n_lt_213` (`MainTheorems.lean`) proves that `(n, a) = (300, 208)` satisfies both inequalities of (3.3) and `300 - 208 < 158` while `¬ 300 < 213`.
  - `Papers.arxiv_2206_10356.n_sub_a_gt_repaired` (`Defs.lean`) proves the amended bound $n \frac{\log 2 - \log\alpha}{\log 2} - 1 < n - a$. Under this amended bound, `case2_bound` (`MatveevBound.lean`) still yields $n < 10^{15}$ (hence $a < 4.5 \times 10^{28}$ and $n < 6.6 \times 10^{28}$), and `n_sub_m_lt_158_of_gt_250` (`Reduction.lean`) closes the remaining range $250 < n \le 516$ ($a \le 362$) via an extra Dujella–Pethő reduction at $q_9 = 2761$ (`step1b_dp_bound` in `LogBounds.lean`), yielding $\min\{n-m, n-a\} < 27$, which contradicts `n_sub_a_gt_repaired` for $n > 250$.

### 4. Dujella–Pethő exponent bound in Step 2 (`main.tex:469`)

- **Source statement**: In Section 3.2, Step 2 (`main.tex:469`), applying Lemma 2.3 with $M = 1.3 \times 10^{16}$, $A = 4/\log\alpha$, and $B = \sqrt{2}$ for $n - m \in \{1, \dots, 158\} \setminus \{2, 6\}$, the text reports $a \le 67$ and $n \le 100$.
- **Note**: Because $\epsilon = \|\mu q\| - M\|\gamma q\| \le 1/2$ and $q > 6M = 7.8 \times 10^{16}$, we have
  $$\frac{\log(Aq/\epsilon)}{\log\sqrt{2}} > \frac{\log\big((8.31)(7.8 \times 10^{16})/0.5\big)}{\frac{1}{2}\log 2} > 120$$
  for every convergent $q > 6M$ and every $\mu \in \mathbb{R}$. At $q_{41} = 2252596765806035975$ and $t = 1$, the Dujella–Pethő threshold is approximately $130.11$; across all $t \in \{1, \dots, 158\} \setminus \{2, 6\}$, the threshold at $q_{41}$ ranges from approximately $130.10$ (at $t = 39$) to approximately $140.73 < 141$ (at $t = 10$). The printed $a \le 67$ is consistent with replacing $\log\sqrt{2}$ by $\log 2$ (bounding $a/2$ instead of $a$).
- **Lean witnesses & repair**:
  - `Papers.arxiv_2206_10356.not_step2_dp_bound_le_67` (`MainTheorems.lean`) proves `120 < log ((4 / log φ) * q / ε) / log √2` for every `q > 6 * 1.3e16` and positive `ε`.
  - `Papers.arxiv_2206_10356.step2_dp_bound_gt_67_at_q41` (`MainTheorems.lean`) instantiates the failure of `≤ 67` at $q_{41}$ and $t = 1$.
  - `Papers.arxiv_2206_10356.step2_dp_bound` (`LogBounds.lean`) establishes the sharp bound `< 141` across all $1 \le t \le 158$ with $t \notin \{2, 6\}$, which still contradicts $170 \le a$ (`two_le_a_of_gt_250`) for $n > 250$.

### Additional Minor Typographical Notes

These notation slips in `main.tex` do not affect any formal statement or proof:
- `main.tex:175`: prints $\alpha = \frac{1-\sqrt{5}}{2}$ instead of $\beta = \frac{1-\sqrt{5}}{2}$.
- `main.tex:188`: prints $\frac{1}{\alpha}$ instead of $\frac{1}{d}$ in front of the Weil logarithmic height formula.
- `main.tex:228`: writes $\|X\| = \min\{|x-n|,\ n \in \mathbb{Z}\}$ with lowercase $x$ on the right-hand side.
- `main.tex:445` and `main.tex:467`: write $\mu \coloneqq \frac{\sqrt{5}}{\log\alpha}$ and $\mu \coloneqq \frac{\phi(n-m)}{\log\alpha}$ omitting $\log$ on $\sqrt{5}$ and $\phi(n-m)$, respectively (compare (3.11) at `main.tex:462`).
- `main.tex:469`: lists $n - m \in \{1, \dots, 158\}$ whereas Step 1 proves $n - m < 158$; `step2_dp_bound` verifies the full range $1 \le t \le 158$ ($t \notin \{2, 6\}$).

## Source & Attribution

- **Title**: *Sums of Fibonacci numbers close to a power of 2*
- **Author(s)**: Elchin Hasanalizade
- **Copyright**: Copyright © 2022 Elchin Hasanalizade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10356v1 (`arXiv:2206.10356v1`, source date `2022-06-14`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 6 numbered results in `main.tex` (Theorem 1.1, Corollary 1.2, Theorem 2.1, Lemma 2.2, Lemma 2.3, Proposition 3.1) and the 52-solution Appendix table are formalized in `Papers.arxiv_2206_10356` (including a verified finite search classifying all Fibonacci-sum solutions for `n ≤ 250` and Lucas solutions for `n ≤ 249`, `< 10^{-70}` rational enclosures, and the 68-term continued-fraction prefix of `γ = log 2 / log φ`).

Four minor proof/text discrepancies in `main.tex` do not invalidate any numbered theorem statement and are documented with Lean disproofs and adjusted formulations in `## Formalization Notes`.

## Axioms

All 682 declarations in `Papers.arxiv_2206_10356` depend only on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one registered `PaperLib` external-literature megatheorem:

- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev, 2000; cited in the paper as Theorem 2.1 and accessed via `PaperLib.Real.mul_log_sub_log_lt_of_matveev` / `PaperLib.Real.exp_neg_lt_abs_of_matveev`): used in `MatveevBound.lean`, `Reduction.lean`, and `MainTheorems.lean` (`theorem_2_1`, `theorem_1_1`, `corollary_1_2`).

All declarations in `Defs.lean`, `SmallSolutions.lean` (`proposition_3_1`), and `LogBounds.lean`, as well as `lemma_2_2`, `lemma_2_3`, and all errata disproof witnesses, are proved under standard Lean axioms only (zero `sorry`, zero `admit`, zero `native_decide`).

## Module Map

- [Defs.lean](Papers/arxiv_2206_10356/Defs.lean) — Closeness predicates (`IsCloseToPowTwo`, `IsFibSumCloseToPowTwo`, `IsLucasCloseToPowTwo`), explicit solution Finsets (`fibSumSolutions`, `lucasSolutions`), golden-ratio identities and numerical bounds, Binet inequalities ((2.1)–(2.2), (3.1)–(3.3)), elementary exponential estimates, `gamma = log 2 / log φ`, and `irrational_gamma`.
- [SmallSolutions.lean](Papers/arxiv_2206_10356/SmallSolutions.lean) — Verified computable range sweep proving `proposition_3_1` (`n ≤ 250`, 52 triples) and `isLucasCloseToPowTwo_le_249_iff` (`n ≤ 249`, 9 pairs).
- [MatveevBound.lean](Papers/arxiv_2206_10356/MatveevBound.lean) — Section 3.1 bounds over `ℚ(√5)` via `PaperLib.Real.mul_log_sub_log_lt_of_matveev`: `eq9_bound`, `matveev_bound_eq12`, `eq13_bound`, `matveev_bound_min_lt`, `a_lt_45e28_and_n_lt_66e28` (`a < 4.5e28`, `n < 6.6e28`), and the single-Fibonacci bound `single_fib_bound_of_gt_250`.
- [LogBounds.lean](Papers/arxiv_2206_10356/LogBounds.lean) — Certified `< 10^{-70}` rational intervals (`sqrt5Lo`/`sqrt5Hi`, `log2`, `log5`, `logφ`, `γ`, `μ₁`), verified 68-term regular continued-fraction prefix of `γ` (including `q_9`, `q_{36}`, `q_{41}`, `q_{67}`, and `max_{0 ≤ i ≤ 36} a_i(γ) = 134`), Dujella–Pethő certificates (`step1_dp_bound`, `step1b_dp_bound`, `single_fib_dp_bound`, `step2_dp_bound`), and Legendre reduction bounds (`n_lt_187_of_legendre`).
- [Reduction.lean](Papers/arxiv_2206_10356/Reduction.lean) — Section 3.2 elimination of `n > 250`: single-Fibonacci boundary elimination (`no_single_fibCloseToPowTwo_of_gt_250`), Step 1 + Step 1b (`n_sub_m_lt_158_of_gt_250`), Step 2 (`not_t_ne_2_6_of_gt_250`), Legendre special cases `t ∈ {2, 6}` (`not_t_eq_2_or_6_of_gt_250`), `no_fibSumCloseToPowTwo_of_gt_250`, and `no_lucasCloseToPowTwo_of_gt_249`.
- [MainTheorems.lean](Papers/arxiv_2206_10356/MainTheorems.lean) — `theorem_1_1`, `corollary_1_2`, `theorem_2_1`, `lemma_2_2`, `lemma_2_3`, sanity checks, and formalization notes disproof witnesses.
- Reusable shared foundation in `PaperLib/`: `PaperLib.NumberTheory.DiophantineApproximation.DujellaPetho` (`PaperLib/NumberTheory/DiophantineApproximation/DujellaPetho.lean`), providing the general Dujella–Pethő reduction lemma, bounded-partial-quotient Legendre criterion, and computable interval continued-fraction prefix verifier under standard Lean axioms.

## Main Declarations

| Paper Result | Lean Declaration | Module |
|:--- |:--- |:--- |
| Theorem 1.1 | `Papers.arxiv_2206_10356.theorem_1_1` | `MainTheorems.lean` |
| Corollary 1.2 | `Papers.arxiv_2206_10356.corollary_1_2` | `MainTheorems.lean` |
| Theorem 2.1 (Matveev) | `Papers.arxiv_2206_10356.theorem_2_1` | `MainTheorems.lean` |
| Lemma 2.2 (Legendre) | `Papers.arxiv_2206_10356.lemma_2_2` | `MainTheorems.lean` |
| Lemma 2.3 (Dujella–Pethő) | `Papers.arxiv_2206_10356.lemma_2_3` | `MainTheorems.lean` |
| Proposition 3.1 | `Papers.arxiv_2206_10356.proposition_3_1` | `SmallSolutions.lean` |
| `a < 4.5e28, n < 6.6e28` ((3.10)) | `Papers.arxiv_2206_10356.a_lt_45e28_and_n_lt_66e28` | `MatveevBound.lean` |
| Nonexistence for `n > 250` | `Papers.arxiv_2206_10356.no_fibSumCloseToPowTwo_of_gt_250` | `Reduction.lean` |
