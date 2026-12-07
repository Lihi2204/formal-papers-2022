# Lean 4 Formalization of `arXiv:2208.06934v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Martin Chuaqui and Rodrigo Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies between the compiled source text (`main.tex`, `arXiv:2208.06934v2`) and the Lean 4 formalization in `Papers/arxiv_2208_06934/`, together with compiling counterexamples on the canonical polydisk carriers.

### 1. Omitted `i ≠ k` condition in polydisk-automorphism Schwarzian vanishing (`main.tex` line 198)

* **Source location**: Section 2, display at `main.tex` line 198.
* **Source statement**: For a polydisk automorphism $\psi = \psi_a$, the fourth equation prints
  $$S^k_{ij}\psi(z) = 0, \quad i \neq j,\; k \neq j.$$
* **Actual behavior**: Immediately above at line 197, $S^k_{kj}\psi(z) = -\frac{1}{n+1}\frac{\psi_j''}{\psi_j'}(z_j)$ for $j \neq k$. When $i = k \neq j$ and $a_j \neq 0$, both $i \neq j$ and $k \neq j$ hold while
  $$S^k_{kj}\psi(0) = -\frac{1}{n+1}\cdot 2\,\overline{a_j} \neq 0.$$
  Notice also that the proof text at line 203 uses the correct vanishing locus ($S^k_{ij}\psi = 0$ except when $(i,j) = (k,k)$ or $(k,j)$ or $(j,k)$). The exact fourth identity requires the additional condition $i \neq k$ (giving $i \neq j$, $k \neq j$, and $i \neq k$; combined with the second identity $S^k_{jj}\psi(z) = 0$ for $j \neq k$ at line 196, $S^k_{ij}\psi(z) = 0$ holds whenever $i \neq k$ and $j \neq k$).
* **Counterexample and formalization**:
  * Disproof for every `2 ≤ n`: `Papers.arxiv_2208_06934.counterexample_moebius_line198` (`Papers/arxiv_2208_06934/Counterexamples.lean`), taking `a = Pi.single 1 (1 / 2) ∈ polydisk n`, `z = 0`, `k = i = 0`, `j = 1`, which gives `schwarzianCoeff (Complex.polydiscMoebius a) 0 0 1 0 = -(1 / (n + 1)) ≠ 0`.
  * Amended statement: `Papers.arxiv_2208_06934.schwarzianCoeff_polydiscMoebius_ne` (`Papers/arxiv_2208_06934/SchwarzianNorm.lean`) proves `schwarzianCoeff (Complex.polydiscMoebius a) k i j z = 0` under `i ≠ k` and `j ≠ k`.

### 2. Unstated dimension assumption `n ≥ 2` in Sections 2–4

* **Source location**: Section 2 (`main.tex` line 88 introduces $\mathbb{C}^n$ without $n > 1$, and line 99 only states $n > 1$ for the Möbius characterization $S^k_{ij} f = 0 \iff f = M$; Lemmas 2.4–2.5 at lines 286–443) and Sections 3–4 (Lemma 3.3, Corollary 3.4, Lemma 3.5, Theorem 3.6, Theorem 3.8, Corollary 3.9, Theorem 3.10, Corollary 3.11, Theorem 3.12, `(4.1)`, Theorem 4.1, and Theorem 4.2 at lines 538–940).
* **Actual behavior**: In dimension $n = 1$, the trace-cancellation identity forces $S^1_{11} f(z) = 0$ (`schwarzianCoeff f 0 0 0 z = 0`) identically for every locally biholomorphic map $f : \mathbb{P}^1 \to \mathbb{C}$, so $\|S_f\| = 0$ for all $f$. Meanwhile the zeroth-order coefficient $P^0_{11} = S^0_{11} f$ (`schwarzianZeroCoeff f 0 0 z`) is unconstrained by `‖P‖ ≤ α`: in particular, the family $f_c(z) = (e^{cz} - 1)/c$ ($c \neq 0$) lies in $\mathcal{F}_0 \subseteq \mathcal{F}_{\alpha}$ for every $\alpha \ge 0$, with $S^0_{11} f_c = c^2 / 4$ (`schwarzianZeroCoeff (dimOneExpMap c) 0 0 z = c^2 / 4`), $J_{f_c}'(0) = c$, and $u_c(z) = \cosh(cz/2)$.
  * In Lemma 2.5 `(2.12)`–`(2.13)`, the constants $c_1(n)$ and $c_2(n)$ contain explicit $(n - 1)$ denominators.
  * For every $n = 1$ statement listed above, the stated uniform bound, compactness, non-vanishing, or finite-order conclusion fails.
* **Counterexample and formalization**:
  * Explicit `n = 1` disproofs for every $\alpha \ge 0$ (and $\alpha = 0$ for the small-norm regime) are formalized in `Papers/arxiv_2208_06934/SchwarzianIntegrability.lean` (`exists_not_moebius_schwarzianCoeff_eq_zero_dim_one`) and `Papers/arxiv_2208_06934/Counterexamples.lean`:
    `counterexample_dim_one_lemma24_zeroQuad`, `counterexample_dim_one_lemma25_sliceVec`, `counterexample_dim_one_lemma33`, `counterexample_dim_one_corollary34`, `counterexample_dim_one_lemma35`, `counterexample_dim_one_theorem36`, `counterexample_dim_one_theorem38`, `counterexample_dim_one_corollary39`, `counterexample_dim_one_theorem310`, `counterexample_dim_one_corollary311`, `counterexample_dim_one_theorem312`, `counterexample_dim_one_theorem41`, and `counterexample_dim_one_theorem42`.
  * All corresponding Section 2–4 results in `SchwarzianIntegrability.lean`, `SchwarzianBounds.lean`, `Normalization.lean`, `PrintedSliceBounds.lean`, `PrintedGrowthBounds.lean`, `SmallNormSliceBounds.lean`, `SmallNormRiccati.lean`, `SmallNormDistortion.lean`, `RestrictedFamilies.lean`, and `OrderBounds.lean` include the explicit hypothesis `2 ≤ n`, while the `n`-independent bounds (`(2.7)`, `(2.10)`, `|A|` in `(2.11)`, and Lemma 3.1) are stated for all `n : ℕ`.

### Proof Typographical Notes (True Statements Proved as Printed)

The following items are minor typographical slips inside proof blocks or formulas where the stated theorem holds unconditionally for `2 ≤ n`:

* **Lemma 3.3 exponent (`main.tex` line 547 vs line 586)**: Line 547 states $2\gamma = \sqrt{1 + b + a^2} - 1$, whereas Lemma 3.2 (`(3.2)`–`(3.3)`) and the closing line 586 give $2\gamma = a + \sqrt{1 + b + a^2} - 1$. Both exponents are true for all `2 ≤ n` and `0 ≤ α`: `Normalization.lean` proves `lemma33_pde_solution_bounds` via Lemma 3.2 with `lemma33Gamma` (`a + √(1 + b + a^2) - 1`), and `PrintedSliceBounds.lean` / `PrintedGrowthBounds.lean` prove `lemma33_pde_solution_bounds_printed` with the literal printed exponent `lemma33GammaPrinted` (`√(1 + b + a^2) - 1`) using sharper slice bounds.
* **Lemma 3.5 comparison display (`main.tex` line 624)**: The display for $y''$ prints $-\delta / (1 - t^2)$ without the square on $(1 - t^2)$, whereas lines 616, 620, and 632 use the intended $-\delta / (1 - t^2)^2$ barrier. `SturmBarrier.lean` constructs the explicit hyperbolic barrier `lowerBarrierSol` solving the sharper lower-comparison ODE $y'' + (\varepsilon + 2)/(1 - t^2)^2\, y = -2\delta\sqrt{1 - t^2}/(1 - t^2)^2\,((1 + t)/(1 - t))^\gamma$ (valid on $[0, 1/2]$ because $\varepsilon + 2 \ge \varepsilon$ and $2\sqrt{1 - t^2} \ge 1$) to prove Lemma 3.5 (`Normalization.lean`).
* **Theorem 3.6 order bound (`main.tex` line 644 vs line 659)**: The theorem statement writes `1 / s₀`, while the proof at line 659 derives $\lambda_\alpha \le (n + 1) / s_0$. Setting `coveringRadius n α = uniformCoveringRadius / (n + 1)` matches the stated `1 / coveringRadius n α` order bound, the `coveringRadius n α` Euclidean-ball covering of $\mathcal{F}_{\alpha,0}$, and the `coveringRadius n α / 2` covering of $\mathcal{F}_\alpha$ simultaneously (`Normalization.lean`, `PrintedGrowthBounds.lean`).
* **Theorem 3.12 covering radius (`main.tex` line 818 vs line 836)**: Line 818 writes $\frac{1}{2}(1 - |z|_\infty)\eta(z)s_0(n, \beta)$, whereas the proof at line 836 establishes the sharper factor $1 - |z|_\infty^2 \ge 1 - |z|_\infty$. `SmallNormDistortion.lean` (`theorem312_covering_and_log_jacobian_grad`) proves both the literal $(1 - \|z\|)$ statement and the sharper $(1 - \|z\|^2)$ radius.
* **Theorem 4.2 zero-Schwarzian estimate (`main.tex` line 935)**: The middle inequality prints $(n + 1)\bigl(\sum_i |a_i|\bigr)^2 \le n + 1$ with an extraneous square; since $\sum_i |a_i| \le 1$, the bound follows directly from $\sqrt{\sum_i |a_i|^2} \le \sum_i |a_i| \le 1$, as proved in `OrderBounds.lean` (`familyOrder_zero_eq`).

## Source & Attribution

- **Title**: *Families of Homomorphic Mappings in the Polydisk*
- **Author(s)**: Martin Chuaqui, Rodrigo Hernández
- **Copyright**: Copyright © 2022 Martin Chuaqui, Rodrigo Hernández (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06934 (`arXiv:2208.06934`, `arXiv:2208.06934v2`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Exact compiled coverage**: All 19 numbered definitions, lemmas, propositions, theorems, and corollaries across Sections 2–4 of `main.tex` (`arXiv:2208.06934v2`) are formalized in `namespace Papers.arxiv_2208_06934` on canonical polydisk, Möbius, Cauchy-integral, Montel, Hurwitz, and differential-inequality foundations.
* **Clarified source assumptions**: Every statement requiring `2 ≤ n` carries `hn : 2 ≤ n` explicitly (with compiling `n = 1` disproofs across Sections 2–4), and the polydisk-automorphism vanishing equation (`main.tex` line 198) carries the corrected `i ≠ k ∧ j ≠ k` condition alongside a compiling `2 ≤ n` disproof of the printed `i ≠ j ∧ k ≠ j` condition. See `## Formalization Notes`.

## Module Map

| Module | Source Coverage |
|:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2208_06934/Preliminaries.lean) | Polydisk domains, complex partials, Oda Schwarzians $S^k_{ij}, S^0_{ij}$, PDE `(2.2)` |
| [PolydiskFamilies.lean](Papers/arxiv_2208_06934/PolydiskFamilies.lean) | Montel compactness, Weierstrass convergence, Banach covering, radial Gronwall |
| [SchwarzianIntegrability.lean](Papers/arxiv_2208_06934/SchwarzianIntegrability.lean) | Composition `(2.1)`, converse reconstruction from `(2.2)`, Oda Möbius theorem (`2 ≤ n`) |
| [DiscDerivBounds.lean](Papers/arxiv_2208_06934/DiscDerivBounds.lean) | Lemma 2.3 unit-disc derivative estimates and boundary-decay vanishing |
| [SchwarzianNorm.lean](Papers/arxiv_2208_06934/SchwarzianNorm.lean) | Defs 2.1–2.2, Bergman norm, `‖S_f‖`, `𝓕_α`, automorphisms `(2.4)`–`(2.5)`, `(2.6)` |
| [SchwarzianBounds.lean](Papers/arxiv_2208_06934/SchwarzianBounds.lean) | `[CH1]` vanishing & $(1 - \lvert z_i\rvert^2)$ bound, Lemma 2.4 (`(2.7)`–`(2.10)`), Lemma 2.5 (`(2.11)`–`(2.14)`), `(2.15)` |
| [ODEComparison.lean](Papers/arxiv_2208_06934/ODEComparison.lean) | Lemma 3.2 scalar differential inequality bounds `(3.2)`–`(3.3)` |
| [SturmBarrier.lean](Papers/arxiv_2208_06934/SturmBarrier.lean) | Hyperbolic-coordinate lower barrier and Sturm comparison for Lemma 3.5 |
| [Riccati310.lean](Papers/arxiv_2208_06934/Riccati310.lean) | Lemma 3.7 Riccati comparison, global bound (`c ≤ 1/6.1`), blow-up above critical $c$ |
| [MoebiusNormalization.lean](Papers/arxiv_2208_06934/MoebiusNormalization.lean) | Order `λ_α`, Möbius normalizations `T_a`, `𝓕_{α,0}`, Lemma 3.1 `(3.1)`, normalized solution `u` |
| [Normalization.lean](Papers/arxiv_2208_06934/Normalization.lean) | Lemma 3.3 (`2γ = a + √(1+b+a^2) - 1`), Cor 3.4, Lemma 3.5, Thm 3.6 |
| [PrintedSliceBounds.lean](Papers/arxiv_2208_06934/PrintedSliceBounds.lean) | Printed Lemma 3.3 exponent (`main.tex` L547), slice comparison, and `n = 2` proof |
| [PrintedGrowthBounds.lean](Papers/arxiv_2208_06934/PrintedGrowthBounds.lean) | Row-square bound, printed Lemma 3.3 (`2 ≤ n`), Möbius left-invariance, Euclidean-ball Lem 3.5 / Thm 3.6 |
| [SmallNormSliceBounds.lean](Papers/arxiv_2208_06934/SmallNormSliceBounds.lean) | Refined `10 / 3` Cauchy derivative bound and small-norm slice bounds `a₀ + b₀ ≤ 1` |
| [SmallNormRiccati.lean](Papers/arxiv_2208_06934/SmallNormRiccati.lean) | Theorem 3.8 zero-freeness and logarithmic gradient bound `(3.14)` |
| [SmallNormDistortion.lean](Papers/arxiv_2208_06934/SmallNormDistortion.lean) | Corollary 3.9, Theorem 3.10, Corollary 3.11, and Theorem 3.12 |
| [RestrictedFamilies.lean](Papers/arxiv_2208_06934/RestrictedFamilies.lean) | Restricted families `𝓕_{α,r}`, order `μ_r(α)` `(4.1)`, and compactness |
| [OrderBounds.lean](Papers/arxiv_2208_06934/OrderBounds.lean) | Theorem 4.1 (`(4.2)`), `(4.3)`, `λ_0 = n + 1`, right-continuity, and Theorem 4.2 |
| [Counterexamples.lean](Papers/arxiv_2208_06934/Counterexamples.lean) | Compiling `n = 1` disproofs, `2 ≤ n` L198 disproof, and joint small-norm non-Möbius witness |

## Verification

To build and verify the complete formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2208_06934'
lake exe axioms --root Papers
```
