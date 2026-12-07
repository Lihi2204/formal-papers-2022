# The Half-Form $\sqrt{dx}$ (`arXiv:2205.15017v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Camosso, *The half-form $\sqrt{dx}$*, Arhimede Mathematical Journal, 2025, vol. 12(1), 4–11 (`arXiv:2205.15017v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Remainder orders $o(n^{-5/2})$ and $o(n^{-3/2})$ in the Ramanujan expansions (Section II, Eqs. (4) and (5); `main.tex`, lines 104–118)**:
   - **Printed statements**: Eqs. (4) and (5) (`main.tex`, lines 107 and 116) write
     $$\sum_{k=1}^n \sqrt{k} = \frac{2}{3}n\sqrt{n} + \frac{1}{2}\sqrt{n} - \frac{\zeta(3/2)}{4\pi} + \frac{1}{24\sqrt{n}} + o\!\left(\frac{1}{n^{5/2}}\right)$$
     and
     $$\sum_{k=1}^n \frac{1}{\sqrt{k}} = 2\sqrt{n} + \frac{1}{2\sqrt{n}} + \zeta\!\left(\frac{1}{2}\right) + o\!\left(\frac{1}{n^{3/2}}\right).$$
   - **Note**: In Ramanujan's Euler–Maclaurin expansions (S. Ramanujan, *On the sum of the square roots of the first $n$ natural numbers*, J. Indian Math. Soc. 7 (1915), 173–175), the next terms are $-\frac{1}{1920}n^{-5/2} + O(n^{-7/2})$ and $-\frac{1}{24}n^{-3/2} + O(n^{-5/2})$, respectively. Because the coefficients $-\frac{1}{1920}$ and $-\frac{1}{24}$ are nonzero, the remainders after the displayed terms are $O(n^{-5/2})$ and $O(n^{-3/2})$ rather than $o(n^{-5/2})$ and $o(n^{-3/2})$.
   - **Counterexample / disproof and formalization**: `Papers.arxiv_2205_15017.sum_sqrt_asymptotic` and `Papers.arxiv_2205_15017.sum_inv_sqrt_asymptotic` (`Papers/arxiv-2205.15017/RamanujanSums.lean`) establish the full expansions to $O(n^{-7/2})$ and $O(n^{-5/2})$, `Papers.arxiv_2205_15017.sum_sqrt_isBigO` and `Papers.arxiv_2205_15017.sum_inv_sqrt_isBigO` prove the repaired $O(n^{-5/2})$ and $O(n^{-3/2})$ bounds, and `Papers.arxiv_2205_15017.sum_sqrt_not_isLittleO` and `Papers.arxiv_2205_15017.sum_inv_sqrt_not_isLittleO` disprove the printed little-$o$ remainders.

2. **Symmetric-interval convergence of the unnormalized sum for $\int_{[a,b]} x\,\sqrt{dx}$ (Section V, Eq. (14); `main.tex`, lines 206–211)**:
   - **Printed statement**: Following Eq. (14), `main.tex` line 211 states regarding $\int_{[a,b]} x\,\sqrt{dx}$: *"Without the correction the integral diverges."*
   - **Note**: Under the paper's uniform right-endpoint partition $x_i = a + i\frac{b-a}{n}$ ($a < b$),
     $$\sum_{i=1}^n x_i\sqrt{\frac{b-a}{n}} = \sqrt{n}\left(a\sqrt{b-a} + \frac{(b-a)\sqrt{b-a}}{2}\cdot\frac{n+1}{n}\right) = \sqrt{n}\sqrt{b-a}\left(\frac{a+b}{2} + \frac{b-a}{2n}\right).$$
     This diverges to $+\infty$ when $a + b > 0$ and to $-\infty$ when $a + b < 0$, but when $a + b = 0$ the leading term vanishes and the sum equals $\frac{b\sqrt{2b}}{\sqrt{n}} \to 0$ as $n \to +\infty$.
   - **Counterexample and formalization**: On the non-degenerate symmetric interval $[a, b] = [-1, 1]$ ($a < b$, $a + b = 0$), the unnormalized sum converges to $0$ (`Papers.arxiv_2205_15017.errata_uncorrected_id_counterexample` and `Papers.arxiv_2205_15017.tendsto_uncorrectedHalfSum_id_zero` in `Papers/arxiv-2205.15017/CorrectedIntegral.lean`), while divergence to $\pm\infty$ for $a < b$ with $a + b \ne 0$ is proved in `Papers.arxiv_2205_15017.tendsto_uncorrectedHalfSum_id_atTop` and `Papers.arxiv_2205_15017.tendsto_uncorrectedHalfSum_id_atBot`.

3. **Omitted factor $a$ in the quadratic corrected integral (Section V, Eq. (17); `main.tex`, lines 231–236)**:
   - **Printed statement**: Eq. (17) (`main.tex`, line 234) states
     $$\prescript{}{\gamma}{\int_{[a,b]}} x^2\,\sqrt{dx} = a^2\sqrt{b-a} + (b-a)\sqrt{b-a} + \frac{1}{3}(b-a)^2\sqrt{b-a}.$$
   - **Note**: Expanding the right-endpoint partition nodes $x_i = a + i h$ with $h = \frac{b-a}{n}$ and $\gamma(n) = \frac{1}{\sqrt{n}}$ gives
     $$\gamma(n)\sum_{i=1}^n (a + i h)^2 \sqrt{h} = a^2\sqrt{b-a} + a(b-a)\sqrt{b-a}\frac{n+1}{n} + \frac{1}{3}(b-a)^2\sqrt{b-a}\frac{(n+1)(2n+1)}{2n^2},$$
     whose limit as $n \to +\infty$ is
     $$\prescript{}{\gamma}{\int_{[a,b]}} x^2\,\sqrt{dx} = a^2\sqrt{b-a} + a(b-a)\sqrt{b-a} + \frac{1}{3}(b-a)^2\sqrt{b-a} = \frac{1}{\sqrt{b-a}}\int_a^b x^2\,dx.$$
     The middle term in Eq. (17) (`main.tex`, line 234) omits the factor $a$.
   - **Counterexample and formalization**: On $[a, b] = [2, 3]$ ($a = 2$, $b = 3$, $a < b$), the corrected integral evaluates to $4 + 2 + \frac{1}{3} = \frac{19}{3}$, whereas the printed expression evaluates to $4 + 1 + \frac{1}{3} = \frac{16}{3}$. Both the amended identity and this counterexample are formalized in `Papers.arxiv_2205_15017.correctedHalfIntegral_sq` and `Papers.arxiv_2205_15017.errata_sq_counterexample` (`Papers/arxiv-2205.15017/CorrectedIntegral.lean`).

## Source & Attribution

- **Title**: *The half-form $\sqrt{dx}$*
- **Author(s)**: Camosso Simone (S. Camosso)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.15017 (`arXiv:2205.15017v1`); Arhimede Mathematical Journal, 2025, vol. 12(1), 4–11
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers the definitions, constructions, asymptotic expansions, calculations, and comparisons in the compiled source `main.tex` (`arXiv:2205.15017v1`) under standard Lean axioms, with three statement discrepancies repaired and documented in `## Formalization Notes`:

1. **Divergence of the unnormalized square-root sum (Section I)**: On a uniform $n$-subinterval partition of $[a, b]$ ($a < b$) with step size $\Delta x_i = (b - a)/n$, $\sum_{i=1}^n \sqrt{\Delta x_i} = \sqrt{(b - a)n} \to +\infty$ as $n \to +\infty$.
2. **Ramanujan's square-root series and $\gamma$-normalization (Section II)**: Establishes the full Euler–Maclaurin asymptotic expansions $\sum_{k=1}^n \sqrt{k} = \frac{2}{3}n\sqrt{n} + \frac{1}{2}\sqrt{n} - \frac{\zeta(3/2)}{4\pi} + \frac{1}{24\sqrt{n}} - \frac{1}{1920 n^{5/2}} + O(n^{-7/2})$ and $\sum_{k=1}^n \frac{1}{\sqrt{k}} = 2\sqrt{n} + \frac{1}{2\sqrt{n}} + \zeta(1/2) - \frac{1}{24 n^{3/2}} + O(n^{-5/2})$ via analytic continuation of the second-differenced Dirichlet eta series and the functional equation $\zeta(-1/2) = -\frac{\zeta(3/2)}{4\pi}$ (repairing the printed $o(n^{-5/2})$ and $o(n^{-3/2})$ remainders in Eqs. (4)–(5) to $O(n^{-5/2})$ and $O(n^{-3/2})$, with disproofs of little-$o$), proves the leading limits $\lim_{n\to\infty} \frac{1}{n\sqrt{n}}\sum_{k=1}^n \sqrt{k} = \frac{2}{3}$ and $\lim_{n\to\infty} \frac{1}{\sqrt{n}}\sum_{k=1}^n \frac{1}{\sqrt{k}} = 2$ motivating $\gamma(n) = 1/\sqrt{n}$, and proves $\prescript{}{\gamma}{\int_{[a,b]}} \sqrt{dx} = \sqrt{b - a}$ for $a \le b$.
3. **Half-densities, $T^\vee\mathbb{R}$, $\sqrt{dx}$, and half-form $L^2$ norms (Sections III–IV)**: Defines complex and real $\frac{1}{2}$-densities $|\mathbb{R}|^{1/2}$ both on ambient linear endomorphisms and on frames $F(\mathbb{R}) \cong \mathbb{R}^\times$ under $GL(1, \mathbb{R})$, proves they form $1$-dimensional vector spaces, connects to the canonical symplectic form and vertical Lagrangian polarization on $M = T^\vee\mathbb{R}$ (`TauCeti.CotangentBundle`), constructs the tensor-square map into `TauCeti.Density` encoding $\sqrt{dx} \otimes \sqrt{dx} = dx$ (`AlternatingMap.toDensity`), and establishes $\prescript{}{\gamma}{\int_{[a,b]}} f(x)\,\sqrt{dx} = \frac{1}{\sqrt{b-a}}\int_a^b f(x)\,dx$ for continuous $f$ on $[a, b]$ ($a < b$) together with $\left(\prescript{}{\gamma}{\int_{[a,b]}} \sqrt{dx}\right)^2 = \|\sqrt{dx}\|_{[a,b]}^2 = b - a$.
4. **Polynomial evaluations (Section V)**: Proves the divergence of the unnormalized sum for $x\,\sqrt{dx}$ when $a < b$ and $a + b \ne 0$ (along with symmetric-interval convergence to $0$ when $a + b = 0$; see `## Formalization Notes`) and proves the exact finite-$n$ algebraic formulas and limits for $f(x) = x$ and $f(x) = x^2$ (restoring the omitted factor $a$ in the middle term of Eq. (17), `main.tex` line 234; see `## Formalization Notes`).
5. **Riemann–Liouville fractional integral comparison (Section VI)**: Connects $\prescript{}{\gamma}{\int_{[a,b]}} 1\,\sqrt{dx}$ to `MeasureTheory.riemannLiouvilleIntegral` of order $1/2$, proving $D_{[a,b]}^{-1/2} 1 = \frac{2}{\Gamma(1/2)}\sqrt{b-a}$, the scaled Euler Beta integral formula on $[0, x]$, and $\prescript{}{\gamma}{\int_{[a,b]}} 1\,\sqrt{dx} = \frac{\Gamma(1/2)}{2} D_{[a,b]}^{-1/2} 1$.
6. **Interchange and non-interchange identities (Section VII)**: Proves $\prescript{}{\gamma}{\int_{[a,b]}} 1\,\sqrt{dx} = \sqrt{\int_a^b 1\,dx}$, disproves $\prescript{}{\gamma}{\int_{[a,b]}} f(x)\,\sqrt{dx} = \sqrt{\int_a^b f(x)\,dx}$ at $f(x) = x$ on $[0, 1]$, and evaluates $F(x) = \prescript{}{\gamma}{\int_{[0,x]}} 1\,\sqrt{ds} = \sqrt{x}$ for $x \ge 0$.

## Module Structure

- `Papers/arxiv-2205.15017.lean`: Top-level module importing all formalization components.
- `Papers/arxiv-2205.15017/CorrectedIntegral.lean`: Uniform partitions, unnormalized divergence, leading asymptotics of Ramanujan's sums, the $\gamma$-corrected half-form integral, Riemann-integral representation, polynomial evaluations, formalization notes counterexamples, and interchange laws.
- `Papers/arxiv-2205.15017/EulerMaclaurin.lean`: Special value $\zeta(-1/2) = -\zeta(3/2)/(4\pi)$, analytic continuation of the second-differenced Dirichlet eta series to $\mathrm{Re}(s) > -1$, and $3$-step / $5$-step Euler–Maclaurin remainder machinery.
- `Papers/arxiv-2205.15017/RamanujanSums.lean`: Full Euler–Maclaurin asymptotic expansions, $O(n^{-5/2})$ and $O(n^{-3/2})$ remainder bounds, and little-$o$ disproofs for Ramanujan's sums.
- `Papers/arxiv-2205.15017/HalfDensities.lean`: Complex and real $\frac{1}{2}$-densities, frame-set equivalence, $T^\vee\mathbb{R}$ vertical Lagrangian polarization, squaring map to `TauCeti.Density` / `AlternatingMap.toDensity`, canonical section $\sqrt{dx}$, and half-form $L^2$ norm identities.
- `Papers/arxiv-2205.15017/FractionalCalculus.lean`: Comparison with `MeasureTheory.riemannLiouvilleIntegral` of order $1/2$ and the scaled Euler Beta integral on $[0, x]$.
- `## Formalization Notes`: Formalization notes and compiling counterexamples/disproofs for the three statement discrepancies in `arXiv:2205.15017v1`.
