# On Some Algebraic Properties of Hermite--Padé Polynomials (`arXiv:2202.11809v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey P. Suetin's preprint *"On Some Algebraic Properties of Hermite--Padé Polynomials"* (`arXiv:2202.11809v1`, 2022-02-23), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or external megatheorems. All declarations reside inside `namespace Papers.arxiv_2202_11809`.

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing Sergey P. Suetin's *"On Some Algebraic Properties of Hermite--Padé Polynomials"* (`arXiv:2202.11809v1`, 2022-02-23, `main.tex`) under standard Lean axioms. Neither item affects the paper's main matrix inversion theorem (Theorem 1, `main.tex:328-369`), whose proof uses only the upper degree bounds $\deg Q^{(k)}_j \le n - 1$ ($j \neq k$), $\deg Q^{(k)}_k \le n$, $\deg P^{(s)}_j \le mn - 1$ ($j \neq s$), $\deg P^{(s)}_s \le mn$, and the normalizations $Q^{(k)}_k(0) = P^{(s)}_s(0) = 1$.

---

### 1. Section 3, `main.tex:315` (`arXiv:2202.11809v1`) — Exact Degree of $Q^{(k)}_k$

- **Source passage (`main.tex:315`, `arXiv:2202.11809v1`)**: Following relation `(5)` (`main.tex:310-313`), the text remarks:
  > *"The relation (5) implies that $\deg Q^{(k)}_k = k$ and $Q^{(k)}_k(0) \neq 0$ because otherwise we would obtain that multi-index $(n-1,\dots,n-1)\in\mathbb{N}^{m+1}$ is not normal for the given tuple $[f_0,\dots,f_m]$."*
- **Observation**:
  1. The nonvanishing $Q^{(k)}_k(0) \neq 0$ holds as stated: if $Q^{(k)}_k(0) = 0$, writing $Q^{(k)}_k(z) = z \widetilde{Q}^{(k)}_k(z)$ with $\deg \widetilde{Q}^{(k)}_k \le n - 1$ reduces `(5)` to a nontrivial Type I relation for $(n - 1, \dots, n - 1)$, contradicting `IsTypeINormal f (fun _ ↦ n)` (`eval_zero_self_ne_zero_of_isSuetinTypeIRow`).
  2. By contrast, $\deg Q^{(k)}_k = k$ is a typographical slip for $\deg Q^{(k)}_k = n$, and for $m \ge 2$ even $\deg Q^{(k)}_k = n$ need not hold under full general position (`IsGeneralPosition f`). Specifically, `deg Q^{(k)}_k < n` means the constant term of the reflected polynomial $(Q^{(k)}_k)^*(1/z)$ vanishes, which drops a single power of $\zeta = 1/z$ on only *one* component rather than all $m + 1$ components simultaneously.
- **Formalization resolution & counterexample (`CounterexamplesAndSharpness.lean`)**:
  - `HermitePadeMatrix.lean` proves $Q^{(k)}_k(0) \neq 0$ (`eval_zero_self_ne_zero_of_isSuetinTypeIRow`) and Theorem 1 (`suetinMatrix1_mul_suetinMatrix2_eq_one`) using only $\deg Q^{(k)}_k \le n$ and $Q^{(k)}_k(0) = 1$.
  - `CounterexamplesAndSharpness.lean` proves Hermite--Mahler exponential perfection (`isGeneralPosition_expPowerSeries`) and exhibits the tuple $[1, e^{1/z}, e^{2/z}]$ (`expTriple012`) for $m = 2, n = 1, k = 1$: every multi-index is normal (`isGeneralPosition_expTriple012`) and all series have constant term $1$ at $z = \infty$ (`coeff_zero_expTriple012_ne_zero`), yet the unique normalized Type I row is $(Q^{(1)}_0, Q^{(1)}_1, Q^{(1)}_2) = (\tfrac{1}{2}, 1, -\tfrac{1}{2})$ (`counterexample315Row`, `eq_counterexample315Row_of_isSuetinTypeIRow`, `counterexample_main_tex_315`), which has $\deg Q^{(1)}_1 = 0 \neq 1$ (simultaneously refuting $\deg Q^{(k)}_k = k$ and $\deg Q^{(k)}_k = n$).

---

### 2. Section 3, `main.tex:324` (`arXiv:2202.11809v1`) — Multi-Index Justifying $\deg P^{(s)}_s = mn$

- **Source passage (`main.tex:324`, `arXiv:2202.11809v1`)**: Following relation `(6)` (`main.tex:320-322`), the text remarks:
  > *"The relations (6) imply that $\deg P^{(s)}_s = mn$ and $P^{(s)}_s(0) \neq 0$ because otherwise we would obtain that the multi-index $(mn-1,\dots,mn-1)$ is not normal for the given tuple $[f_0,\dots,f_m]$."*
- **Observation**:
  1. Both conclusions $P^{(s)}_s(0) \neq 0$ and $\deg P^{(s)}_s = mn$ hold when $[f_0, \dots, f_m]$ is in general position (`IsGeneralPosition f`).
  2. However, while $P^{(s)}_s(0) \neq 0$ follows from Type II normality at $(mn - 1, \dots, mn - 1)$ (and hence from uniform Type I normality `IsTypeINormal f (fun _ ↦ n)`; see `isTypeIINormal_of_isTypeINormal_const` and `eval_zero_self_ne_zero_of_isSuetinTypeIICol`), the exact degree $\deg P^{(s)}_s = mn$ for $m \ge 2, n \ge 2$ corresponds by block-Toeplitz duality to Type I normality of the *shifted* multi-index with $n - 2$ at slot $s$ and $n - 1$ elsewhere (`IsTypeINormal f (fun j ↦ if j = s then n - 1 else n)`; see `eq_zero_of_typeII_drop_of_isTypeINormal` and `natDegree_self_eq_of_isSuetinTypeIICol`), rather than normality of $(mn - 1, \dots, mn - 1)$ alone.
- **Formalization resolution & counterexample (`CounterexamplesAndSharpness.lean`)**:
  - `HermitePadeMatrix.lean` proves `natDegree_self_eq_of_isSuetinTypeIICol` under `IsTypeINormal f (fun j ↦ if j = s then n - 1 else n)` (hence unconditionally under `IsGeneralPosition f` in `natDegree_suetinTypeIICol` and `suetin_theorem1_of_isGeneralPosition`), while proving Theorem 1 without requiring $\deg P^{(s)}_s = mn$.
  - `CounterexamplesAndSharpness.lean` constructs an explicit tuple `counterexample324Tuple` ($m = 2, n = 2, s = 0$, $mn = 4$) with constant terms $f_j(\infty) = 1$ (`coeff_zero_counterexample324Tuple`) for which $(mn - 1, mn - 1, mn - 1) = (3, 3, 3)$ is normal in both Type I (`isTypeINormal_counterexample324Tuple_four`) and Type II (`isTypeIINormal_counterexample324Tuple`) senses (along with `isTypeINormal_counterexample324Tuple_two`), yet the unique normalized Type II column at $s = 0$ is $P^{(0)} = (1 + z - z^3, 1 - z^2, -z^2)$ (`counterexample324Col`, `eq_counterexample324Col_of_isSuetinTypeIICol`, `counterexample_main_tex_324`) with $\deg P^{(0)}_0 = 3 < 4 = mn$.

---

### Minor Typographical Notes (Non-Mathematical, `arXiv:2202.11809v1`)

The following self-evident TeX slips are formalized according to standard mathematical meaning:
- `main.tex:271` (eq. `(3)`): writes `=\left(\frac{1}{z^n}\right)` with the big-`O` symbol omitted (`O(1/z^n)`).
- `main.tex:278, 283, 284` (eq. `(4)`): writes `Q^{(1)}` as shorthand for `Q^{(1)}_1`.
- `main.tex:311` (eq. `(5)`): writes `z Q^{(k)}_{k+1}` with `f_{k+1}` omitted in the ellipsis display (`\sum_{j \neq k} z Q^{(k)}_j f_j + Q^{(k)}_k f_k`).

## Source & Attribution

- **Title**: *On Some Algebraic Properties of Hermite--Padé Polynomials*
- **Author(s)**: Sergey P. Suetin
- **Copyright**: Copyright © 2022 Sergey P. Suetin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11809 (`arXiv:2202.11809v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Architecture

Let $[f_0, \dots, f_m]$ be a tuple of formal power series in nonnegative powers of $\zeta = 1/z$ over a field $K$ (`Fin (m + 1) → K⟦X⟧`) with nonzero constant terms at $z = \infty$ (`(f s).coeff 0 ≠ 0`). Embedding polynomials $P \in K[X]$ into `LaurentSeries K` via $z \mapsto \zeta^{-1}$ (`polyAtInfty`), the paper constructs Type I and Type II Hermite--Padé polynomial families normalized at $z = 0$ and assembles two $(m + 1) \times (m + 1)$ polynomial matrices $M_1(z), M_2(z) \in \mathrm{GL}(m + 1, K[X])$ satisfying $M_1(z) M_2(z) = I_{m+1}$.

| File | Scope | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2202.11809/SeriesAtInfinity.lean` | Formal series at $z = \infty$, polynomial reversal (`Polynomial.reflect`), formal $O(z^{-M})$ calculus, Type I / Type II normality, and block-Toeplitz duality | `zInfty`, `polyAtInfty`, `IsBigOInfty`, `IsTypeINormal`, `IsGeneralPosition`, `IsTypeIINormal`, `eq_zero_of_mul_ratio_coeff_window_eq_zero`, `isTypeIINormal_of_isTypeINormal_const`, `eq_zero_of_typeII_drop_of_isTypeINormal` |
| `Papers/arxiv-2202.11809/PadeCaseMOne.lean` | Section 2 (`m = 1`, Padé case): reciprocal normality, connection to `PowerSeries.IsFrobeniusPadeApprox`, `PowerSeries.IsBakerPadeApprox`, and `PowerSeries.padeAMatrix`, equations `(1)`--`(4)`, and $M(z) \in \mathrm{GL}(2, K[X])$ | `isTypeINormal_fin2_swap`, `padeAMatrix_det_ne_zero_of_isTypeINormal`, `padeSection2Q00`, `padeSection2Q01`, `padeSection2Q10`, `padeSection2Q11`, `eval_zero_ne_zero_of_section2_eq1`, `suetinPadeMatrix`, `suetinPadeMatrixInv`, `padeSection2MatrixGL` |
| `Papers/arxiv-2202.11809/HermitePadeMatrix.lean` | Section 3 (general `m`) and Theorem 1: Type I (`eq. (5)`) and Type II (`eq. (6)`) families, equation `(7)`, $M_1(z) M_2(z) = 1$, $\det M_1 = \det M_2 = 1$, $\mathrm{GL}(m + 1, K[X])$ lifts, and `m = 1` specialization | `IsSuetinTypeIRow`, `suetinTypeIRow`, `IsSuetinTypeIICol`, `suetinTypeIICol`, `suetinMatrix1`, `suetinMatrix2`, `suetinMatrix1_mul_suetinMatrix2_eq_one`, `suetinMatrix1GL`, `suetinMatrix2GL`, `suetin_theorem1_of_isGeneralPosition`, `suetin_m1_typeII_from_pade` |
| `Papers/arxiv-2202.11809/CounterexamplesAndSharpness.lean` | Hermite--Mahler perfection of distinct exponential series, intended-domain witnesses for Sections 2 and 3, and verified counterexamples for `## Formalization Notes` | `expPowerSeries`, `isGeneralPosition_expPowerSeries`, `expPairGeneralPosition`, `suetin_theorem1_expTripleSym`, `suetinMatrix1_mul_suetinMatrix2_expTripleSym`, `counterexample_main_tex_315`, `counterexample_main_tex_324`, `not_isTypeINormal_counterexample324Tuple_shifted` |
| `Papers/arxiv-2202.11809.lean` | Root umbrella re-exporting all modules | — |
