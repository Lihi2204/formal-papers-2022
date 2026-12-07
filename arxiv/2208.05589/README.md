# Formalization of `arXiv:2208.05589`: *Certain floor function sums over powers*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Certain floor function sums over powers*
- **Author(s)**: Joshua Stucky
- **Copyright**: Copyright © 2022 Joshua Stucky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05589 (`arXiv:2208.05589v1`); arXiv math.NT (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2208_05589.lean` and `Papers/arxiv_2208_05589/*.lean`) and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This formalization covers all formalizable mathematical definitions, lemmas, theorems, corollaries, and conjecture statements from the compiled source `Fractional_Sums_over_Powers.tex` (`arXiv:2208.05589v1`), isolated in `namespace Papers.arxiv_2208_05589`, in Lean 4 (`v4.36.0`, `module` system) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`s, zero `megatheorem` axioms, and zero unproven conjectures assumed as axioms:

- **Formalized under standard Lean axioms**:
  - Arithmetic definitions of $r$th-power-supported functions `powerSupported`, floor sums `floorSum`, open/closed truncated sums `floorTruncSum` / `floorClosedTruncSum`, asymptotic main-term constant `floorMainConst` (with absolute summability throughout $0 \le \alpha < 2r - 1$), decomposition sums `floorFlatSum` / `floorSharpSum`, sawtooth error terms `sawtoothFlat` / `sawtoothSharp` / `sawtoothErr`, and Conjecture 1.2 (`PowerFloorSumConjectureAt`, `PowerFloorSumConjecture`, canonically defined in `PaperLib.NumberTheory.ArithmeticFunction.PowerFloorSum` under `PaperLib.NumberTheory.ArithmeticFunction` and recalled 1:1 in `Defs.lean`).
  - Huxley–Nair polynomial approximation lemma (Lemma 2.1, via `PaperLib.NumberTheory.ExponentialSum.HuxleyNair`) and the Roth–Halberstam spacing lemma (Lemma 2.2), covering both non-critical $\alpha \ne (r+1-l)/(2l-1)$ (`spacing_lemma`), the repaired critical-exponent $1 + \log(\max(1, A))$ bound (`spacing_lemma_critical`), and an explicit disproof of the unlogged critical statement at $r = l = \alpha = 1$ (`not_spacing_lemma_at_critical_one_one`) (`Spacing.lean`).
  - Dual sawtooth log-free endpoint estimate (`norm_floorClosedTruncSum_le_of_dual_sawtooth`) for $S_f^\dagger(x; x^{1/(r+1)})$ at $\alpha = 1/(2r-1)$ via `PowerPhase.hasMonomialSmoothScaleOrder_rpow_inv_sub_const` and `SawtoothSum` (`DualSawtooth.lean`).
  - Section 3.1 hyperbola decomposition with isolated boundary overlap counterexample (`floorSum_decomposition_boundary_counterexample`) and bound (`norm_floorSum_sub_decomp_le`), Section 3.1 main/error bounds (Eqs. (3.4), (3.5), (3.7), and (3.9)), Theorem 1.1 (`general_wu_zhai`), and the Section 1 comparison with the trivial bound (`floorSum_trivial_bound`, `general_wu_zhai_exponent_lt_trivial`) (`GeneralWuZhai.lean`).
  - Graham–Kolesnik sawtooth exponential-sum lemma (Lemma 3.1, via `PaperLib.NumberTheory.ExponentialSum.SawtoothSum` and `PowerPhase`, together with the literal $C^1 + g(t) \asymp y t^{-r}$ counterexample `graham_kolesnik_literal_counterexample`), dyadic Abel summation bounds (Eq. (3.10)), Theorem 1.3 verbatim on the full closed interval $[0, 1/(2r-1)]$ (`conj_proof_pos`, `conj_proof_zero`, `conj_proof_endpoint`, `conj_proof`), Corollary 1.4 item 3 ($r = 4$, `cor_conj_proof_four`, via `AProcess`), and Conjecture 1.5 (`exponent_pair_ratio_conjecture`, proved unconditionally via `CircleMethod.exponentPairRatioConjecture` in `SawtoothSum.lean`) (`ExponentPairBounds.lean`).
  - Corollary 1.4 items 1 and 2 (`cor_conj_proof_two`, `cor_conj_proof_three`) verbatim on $[0, 1/3]$ and $[0, 1/5]$, together with the unconditional resolution of Conjecture 1.2 for $r = 2$ (`power_floor_sum_conjecture_two`), using the newly formalized Weyl–van der Corput $A$-process (`AProcess.lean`) and van der Corput $B$-process (`BProcess.lean`) exponent pairs $(2/7, 4/7) = B A^2(1/2, 1/2)$ and $(11/53, 33/53) = B A B A^2 B A^2(1/2, 1/2)$ (`Corollaries.lean`).
- **Uncompiled source exclusion**: Lines 183–298 of `Fractional_Sums_over_Powers.tex` (a `%`-commented-out "$L^p$ Estimates" section containing an uncompiled theorem and fractional-part lemma) are commented out in the source TeX and are therefore excluded from the formalization.
- **Formalization notes**: See [Formalization Notes](#formalization-notes) for the three documented formalization notes (Lemma 2.2 critical-exponent logarithm and omitted norm bars, the Section 3.1 $n = \lfloor B \rfloor$ boundary overlap, and the informal $C^1 + g(n) \asymp y n^{-r}$ wording of Lemma 3.1).

## Module Mapping

| Source Section (`Fractional_Sums_over_Powers.tex`) | Mathematical Content | Lean Module |
| :--- | :--- | :--- |
| §1 & §3.1 (Eqs. (1.3)–(1.7), Conjecture 1.2, Eqs. (3.3), (3.6), (3.8)) | Power-supported functions, floor sums, $C_f$ convergence, sawtooth sums, and Conjecture 1.2 (recalled from `PaperLib.NumberTheory.ArithmeticFunction.PowerFloorSum`) | [`Papers/arxiv_2208_05589/Defs.lean`](Papers/arxiv_2208_05589/Defs.lean) |
| §2 (Lemmas 2.1–2.2) | Huxley–Nair polynomial approximation & Roth–Halberstam spacing lemma (non-critical & critical) | [`Papers/arxiv_2208_05589/Spacing.lean`](Papers/arxiv_2208_05589/Spacing.lean) |
| §3.3 endpoint ($\alpha = 1/(2r-1)$) | Log-free dual sawtooth bound for $S_f^\dagger(x; x^{1/(r+1)})$ | [`Papers/arxiv_2208_05589/DualSawtooth.lean`](Papers/arxiv_2208_05589/DualSawtooth.lean) |
| §3.1–3.2, §1 (Eqs. (3.4)–(3.5), (3.7), (3.9), Theorem 1.1) | Hyperbola decomposition, sawtooth trivial bounds, Theorem 1.1, and trivial-bound comparison | [`Papers/arxiv_2208_05589/GeneralWuZhai.lean`](Papers/arxiv_2208_05589/GeneralWuZhai.lean) |
| §3.3, §1 (Lemma 3.1, Eq. (3.10), Theorem 1.3, Corollary 1.4(3), Conjecture 1.5) | Graham–Kolesnik sawtooth bound, verbatim Theorem 1.3 on $[0, 1/(2r-1)]$, Corollary 1.4 item 3 ($r=4$), Conjecture 1.5 | [`Papers/arxiv_2208_05589/ExponentPairBounds.lean`](Papers/arxiv_2208_05589/ExponentPairBounds.lean) |
| §1 (Corollary 1.4(1)–(2), Conjecture 1.2 at $r = 2$) | Verbatim Corollary 1.4 items 1 ($r=2$) and 2 ($r=3$) via $(2/7, 4/7)$ and $(11/53, 33/53)$, and `power_floor_sum_conjecture_two` | [`Papers/arxiv_2208_05589/Corollaries.lean`](Papers/arxiv_2208_05589/Corollaries.lean) |
| Umbrella re-export | Re-exports all modules inside `namespace Papers.arxiv_2208_05589` | [`Papers/arxiv_2208_05589.lean`](Papers/arxiv_2208_05589/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2208_05589
lake exe module-system Papers.arxiv_2208_05589
```

## Formalization Notes

This document records discrepancies discovered while formalizing the compiled source `Fractional_Sums_over_Powers.tex` (`arXiv:2208.05589v1`).

### 1. Critical-exponent logarithmic loss and omitted norm bars in Lemma 2.2

- **Location**: Section 2, Lemma 2.2 (Eq. (2.1) and Eq. (2.2), lines 313–318 and 380–383 of `Fractional_Sums_over_Powers.tex`).
- **Source statement**: For every integer $1 \le l \le r$, $\alpha, C \ge 0$, $h(d) \le C d^\alpha$ (omitting norm bars for complex-valued $h$), and $A \le C_r x^{(r+1-l)/(2r+1-l)}$,
  $$
    \sum_{n < A} f\!\left(\left\lfloor \frac{x}{n} \right\rfloor\right)
    \ll x^{\frac{l-1}{r(2l-1)} + \frac{\alpha}{r}}
      \left(A^{\frac{r+1-l}{r(2l-1)} - \frac{\alpha}{r}} + 1\right).
  $$
- **Discrepancy**:
  1. For complex-valued $h : \mathbb{N} \to \mathbb{C}$, the stated bound $h(d) \le C d^\alpha$ omits norm bars and intends $\|h(d)\| \le C d^\alpha$.
  2. In the proof, Eq. (2.2) sums $D^{\alpha} T(D) \ll D^{\alpha - (r+1-l)/(2l-1)} x^{1/(2l-1)}$ over dyadic $D \in [(x/A)^{1/r}, x^{1/r}]$. At the critical exponent $\alpha = \frac{r+1-l}{2l-1}$, the exponent on $D$ vanishes identically and the $O(1 + \log(\max(1, A)))$ dyadic blocks each contribute $x^{1/(2l-1)}$, producing an extra logarithmic factor. Moreover, the literal statement without a logarithm fails at $r = 1, l = 1, \alpha = 1$: taking $h(d) = d$, $x = A^2$, and $A \to \infty$ gives $\sum_{1 \le n < A} \lfloor A^2 / n \rfloor \sim A^2 \log A$, whereas the stated bound is $O(A^2) = O(x)$.
- **Formalization**:
  - `Papers.arxiv_2208_05589.not_spacing_lemma_at_critical_one_one` (`Papers/arxiv_2208_05589/Spacing.lean`) proves the literal non-logarithmic bound fails at $r = 1, l = 1, \alpha = 1$.
  - `Papers.arxiv_2208_05589.spacing_lemma` proves the stated bound whenever $\alpha \ne \frac{r+1-l}{2l-1}$ (and `norm_floorClosedTruncSum_le_of_spacing` extends this non-critical bound to the closed truncation `floorClosedTruncSum`).
  - `Papers.arxiv_2208_05589.spacing_lemma_critical` proves the repaired critical-exponent bound $K x^{1 / (2l - 1)} (1 + \log(\max(1, A)))$. (Note: at the right endpoint $\alpha = 1 / (2r - 1)$ of Theorem 1.3 and Corollary 1.4, `DualSawtooth.norm_floorClosedTruncSum_le_of_dual_sawtooth` bypasses this spacing-proof gap and establishes Theorem 1.3, Corollary 1.4 items 1–3, and Conjecture 1.2 for $r = 2$ verbatim with zero logarithmic loss.)

### 2. Hyperbola decomposition endpoint overlap in Section 3.1

- **Location**: Section 3.1, unnumbered decomposition display (lines 391–402 of `Fractional_Sums_over_Powers.tex`).
- **Source statement**: For $1 \le B \le A \le \sqrt{x}$,
  $$
    S_f(x) = S_f^\dagger(x; B) + S_f^\flat(x; A; B) + S_f^\sharp(x; A),
  $$
  where $S_f^\dagger(x; B) = \sum_{n \le B} f(\lfloor x/n \rfloor)$ and $S_f^\flat(x; A; B) = \sum_{(x/A)^{1/r} < d < (x/B)^{1/r}} h(d)(\lfloor x/d^r \rfloor - \lfloor x/(d^r+1) \rfloor)$.
- **Discrepancy**: Note first that the paper changes $S_f^\dagger(x; A)$ from strict $< A$ in Eq. (1.4) (`floorTruncSum`) to closed $\le B$ in Section 3.1 (`floorClosedTruncSum`). Whenever there exists an integer $d$ with $1 \le d \le \max(\lfloor (x / A)^{1/r} \rfloor, \lceil (x / B)^{1/r} \rceil - 1)$ such that $\lfloor x / \lfloor B \rfloor \rfloor = d^r$, the single term $n = \lfloor B \rfloor$ is counted once in $S_f^\dagger(x; B)$ and again either inside $S_f^\flat(x; A; B)$ (when $(x / A)^{1/r} < d < (x / B)^{1/r}$) or inside $S_f^\sharp(x; A)$ (when $d \le (x / A)^{1/r}$, for instance when $A = B$ and $x / B = d^r$). Concretely, for $r = 2$, $h \equiv 1$, $x = 9$, $A = 3$, $B = 2$ (satisfying $1 \le B \le A \le \sqrt{x}$), we have $\sqrt{3} < 2 < \sqrt{4.5}$ and $\lfloor 9 / 2 \rfloor = 4 = 2^2$, so $n = 2$ is counted in both $S_f^\dagger(9; 2)$ and $S_f^\flat(9; 3; 2)$, giving $S_f(9) = 7$ whereas $S_f^\dagger(9; 2) + S_f^\flat(9; 3; 2) + S_f^\sharp(9; 3) = 8$.
- **Formalization**: `Papers.arxiv_2208_05589.floorSum_decomposition_boundary_counterexample` (`Papers/arxiv_2208_05589/GeneralWuZhai.lean`) exhibits this exact witness; `decomp_sub_floorSum_eq` isolates the exact single-term discrepancy; and `norm_floorSum_sub_decomp_le` bounds it by $C (x / B)^{\alpha / r}$, which is cleanly absorbed into Eq. (3.7) (`norm_floorSum_sub_main_four_terms`).

### 3. Informal statement of Lemma 3.1

- **Location**: Section 3.3, Lemma 3.1 (lines 488–493 of `Fractional_Sums_over_Powers.tex`).
- **Source statement**: "Let $g(n) \asymp y n^{-r}$ for some $r > 0$ and $g \in C^1([N, 2N])$ with $N \ge 1$. Then for any exponent pair $(k, \ell)$ and any $N' \in [N, 2N]$, we have $\sum_{N < n \le N'} \psi(g(n)) \ll y^{k/(k+1)} N^{(\ell - r k)/(k+1)} + N^{r+1}/y$."
- **Discrepancy**: Literally requiring only $g(t) \asymp y t^{-r}$ and $g \in C^1([N, 2N])$ without higher-derivative monomial asymptotic control (Graham and Kolesnik's Lemma 4.3 derivative-scale condition $|g^{(p+1)}(t) - (-1)^{p+1} r(r+1)\cdots(r+p) y t^{-(r+1+p)}| \le \varepsilon \cdots$) is false. Concretely, for any $r > 0$ and any positive integer $m$, the constant integer phase $g(t) \equiv m$ on $[N, 2N]$ with $N = m^2$ and $y = N^{r + 1/2}$ satisfies both $y t^{-r} \le g(t) \le 2^r y t^{-r}$ (i.e. $g(t) \asymp y t^{-r}$) and $g \in C^\infty([N, 2N])$, yet $|\sum_{N < n \le 2N} \psi(g(n))| = m^2 / 2$, whereas the Lemma 3.1 right-hand side for the valid exponent pair $(1/2, 1/2)$ is $y^{1/3} N^{(1 - r)/3} + N^{r + 1} / y = 2m = o(m^2)$.
- **Formalization**:
  - `Papers.arxiv_2208_05589.graham_kolesnik_literal_counterexample` (`Papers/arxiv_2208_05589/ExponentPairBounds.lean`) proves the exact constant-integer counterexample above for every $r > 0$ and $C \in \mathbb{R}$.
  - `Papers.arxiv_2208_05589.graham_kolesnik_sawtooth_lemma` formalizes Lemma 3.1 faithfully for every `CircleMethod.IsGKExponentPair κ lam` (proving `0 < κ ∨ lam = 1` automatically via `CircleMethod.IsGKExponentPair.pos_or_eq_one`) under Graham–Kolesnik's monomial derivative class `CircleMethod.HasMonomialSmoothScaleOrder P g N (N' - N) (r + 1) (r * y * N ^ (-(r + 1))) ε`.
  - `Papers.arxiv_2208_05589.graham_kolesnik_sawtooth_shifted_power` verifies these hypotheses directly for the paper's actual shifted reciprocal power phase $g(d) = x / (d^r + \delta)$.
