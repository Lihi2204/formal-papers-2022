# Formalization of *On the $\nu$-zeros of the Bessel functions of purely imaginary order* (`arXiv:2204.09306v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four statement discrepancies appear in the compiled LaTeX source of R. B. Paris, *On the $\nu$-zeros of the Bessel functions of purely imaginary order* (`arXiv:2204.09306v1`, `main.tex`, compiled lines 1–388 up to `\end{document}`). All counterexamples and amended identities below are formally proved in [`Errata.lean`](Papers/arxiv_2204_09306/Errata.lean) under standard Lean axioms.

### 1. Missing factor $i$ in the denominator of $G_{i\nu}(x)$ (, line 89)

- **Printed formula**:
  $$G_{i\nu}(x) = \frac{1}{2\sinh \frac{1}{2}\pi\nu}\{J_{i\nu}(x) - J_{-i\nu}(x)\}$$
  (represented literally by `besselGImagLiteral`).
- **Note**: For real $\nu$ and $x \ge 0$, $J_{-i\nu}(x) = \overline{J_{i\nu}(x)}$, so $J_{i\nu}(x) - J_{-i\nu}(x) = 2i\,\mathrm{Im}\,J_{i\nu}(x)$ is purely imaginary while $2\sinh(\frac{1}{2}\pi\nu)$ is real. Consequently, `besselGImagLiteral ν x` has zero real part for every $\nu \in \mathbb{R}$ and $x \ge 0$ (`besselGImagLiteral_re_eq_zero`), and at $\nu = 1$ there exists $x > 0$ where its imaginary part is nonzero so that it fails to be real-valued (`exists_pos_besselGImagLiteral_im_ne_zero`).
- **Formalization**: Restore the factor $i$ in the denominator, matching Dunster (1990, eq. (3.4)) and the Section 3 expansion (line 270):
  $$G_{i\nu}(x) = \frac{1}{2i\sinh \frac{1}{2}\pi\nu}\{J_{i\nu}(x) - J_{-i\nu}(x)\}$$
  (`besselGImag`, proved real-valued via `besselGImag_repaired_real`).

### 2. Sign on $\nu\log(\frac{1}{2}x)$ in $\Phi$ (, line 142)

- **Printed formula**:
  $$\Phi := \nu\log\nu - \nu + \nu\log \tfrac{1}{2}x + \frac{\pi}{4} = \nu\log\lambda\nu + \frac{\pi}{4}, \qquad \lambda := \frac{2}{ex}$$
  (literal left-hand expanded form `phaseFnLiteral`).
- **Note**: Substituting $\lambda = 2/(ex)$ into $\nu\log(\lambda\nu) + \pi/4$ yields $-\nu\log(\frac{1}{2}x)$ rather than $+\nu\log(\frac{1}{2}x)$. Thus `phaseFnLiteral ν x - phaseFn ν x = 2 * ν * Real.log (x / 2)` for $\nu \ne 0$ and $x > 0$ (`phaseFnLiteral_sub_phaseFn`), giving a discrepancy of $2\log 2 > 0$ at $(\nu, x) = (1, 4)$ (`phaseFnLiteral_one_four_sub_phaseFn`, `phaseFnLiteral_one_four_ne_phaseFn`) and equality for $x > 0$ if and only if $\nu = 0$ or $x = 2$ (`phaseFnLiteral_eq_phaseFn_iff`).
- **Formalization**: Use $\Phi(\nu, x) = \nu\log(\lambda\nu) + \pi/4 = \nu\log\nu - \nu - \nu\log(\frac{1}{2}x) + \pi/4$ (`phaseFn` and `phaseFn_repaired`).

### 3. Swapped numerator terms in $b_1$ (line 199)

- **Printed formula**:
  $$b_1 = \frac{A_0 - A_1 b_0 - \frac{1}{2}b_0^2}{1 + \log\lambda\xi}$$
  (represented literally by `asympSubCoeffB1Literal`).
- **Note**: Equating the $\xi^{-3}$ coefficients in Section 2.1 (lines 191–192) gives $b_1(1 + \log\lambda\xi) + \frac{1}{2}b_0^2 = -(A_1 - A_0 b_0)$, whose numerator is $A_0 b_0 - A_1 - \frac{1}{2}b_0^2$ rather than $A_0 - A_1 b_0 - \frac{1}{2}b_0^2$. The two differ by $(A_0 + A_1)(1 - b_0)/(1 + \log\lambda\xi)$ (`asympSubCoeffB1Literal_sub_asympSubCoeffB1`), and on the Section 2 Bessel asymptotic coefficients at $x = 1$, $n = 1$ ($m = m_+$), `asympSubCoeffB1Literal` differs from `asympSubCoeffB1` (`asympSubCoeffB1Literal_bessel_one_ne`).
- **Formalization**: Define $b_1 = (A_0 b_0 - A_1 - \frac{1}{2}b_0^2)/(1 + \log\lambda\xi)$ (`asympSubCoeffB1`), which matches the numerator of $B_1$ in  (line 211) via `asympSubCoeffB1_eq_repaired`.

### 4. Swapped summation indices in $\hat{a}_k$ (line 263)

- **Printed formula**:
  $$\hat{a}_k = C_k(-\chi) + \sum_{r=1}^k \gamma_k C_{r-k}(-\chi) \qquad (k \ge 1)$$
  (represented literally by `hatBesselAsympCoeffLiteral`).
- **Note**: In the Cauchy product of the Stirling series $\sum_{r\ge 0} \gamma_r (i\nu)^{-r}$ and hypergeometric series $\sum_{j\ge 0} C_j(-\chi)(i\nu)^{-j}$, the summand is $\gamma_r C_{k-r}(-\chi)$ rather than $\gamma_k C_{r-k}(-\chi)$ (which leaves $r - k < 0$ for $r < k$). Guarding negative indices by $0$, at $k = 2$ and $\chi = 1/4$ ($x = 1$), `hatBesselAsympCoeffLiteral 2 (1 / 4)` differs from `besselAsympCoeff 2 (-1 / 4)` by $-1/48$ (`hatBesselAsympCoeffLiteral_two_sub`, `hatBesselAsympCoeffLiteral_two_ne`).
- **Formalization**: Define $\hat{a}_k = a_k(-\chi) = C_k(-\chi) + \sum_{r=1}^k \gamma_r C_{k-r}(-\chi)$ (`besselAsympCoeff k (-χ)` and `hatBesselAsympCoeff_repaired`).

## Source & Attribution

- **Title**: *On the $\nu$-zeros of the Bessel functions of purely imaginary order*
- **Author(s)**: R B Paris (`R. B. Paris`)
- **Copyright**: Copyright © 2022 R B Paris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09306 (`arXiv:2204.09306`, staged `2022-04-20`, corresponding to `v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, asymptotic expansions, and main theorems in `main.tex` lines 1–388 (up to `\end{document}`; trailing lines 391–730 follow `\end{document}` and are excluded). All declarations live inside `namespace Papers.arxiv_2204_09306` and use shared canonical Bessel, Lambert $W$, and Stirling carriers (`Complex.besselI`, `Complex.besselJ`, `Real.besselK`, `Real.besselKImag`, `Real.lambertW`, `Complex.stirlingApprox`, `Real.logTaylorPoly`).

- **Sections 1–3 (complete formalization)**: Dunster's real companion functions $L_{i\nu}(x)$, $F_{i\nu}(x)$, $G_{i\nu}(x)$ and Macdonald's $K_{i\nu}(x)$ (both via the connection formula and Schläfli's integral, including $K_0(x) > 0$ nonvanishing at $\nu = 0$); order entireness/analyticity and Macdonald analytic continuation; sectorial $O(\|\mu\|^{-7})$ inverse-Gamma Stirling and ${}_0F_1$ hypergeometric expansions for $I_{\pm i\mu}(x)$ and $J_{\pm i\mu}(x)$; Cauchy $O(\nu^{-8})$ derivative error bounds for the normalized real functions; tangent inversion and Lambert $W$ root inversion; Theorems 1–3 establishing branch zero existence, uniqueness, simplicity, parity symmetry, three-term Lambert $W$ approximations with $O((\xi^7(1 + \log(\lambda\xi)))^{-1})$ and $O((\log(\lambda m_\pm))^6 / m_\pm^7)$ error bounds, $o(m_\pm^{-5})$ remainder decay, and $\nu_n \sim m_\pm/\log(\lambda m_\pm) \sim \pi n/\log n$; countability, compact finiteness, and large-$\nu$ branch exhaustiveness of the real/positive $\nu$-zero sets; and unique strictly increasing global ordinal enumerations $\mathbb{N} \simeq_o \{\nu > 0 : f(\nu) = 0\}$ aligned with a fixed shift of Theorems 1–3 and satisfying the unshifted ordinal leading law $\nu_n \sim \pi n / \log n$.
- **Section 4 (`x = 1` numerical illustrations)**: Tables 1–2 present floating-point *Mathematica* `FindRoot` numerical comparisons at $x = 1$ rather than proved theorems; the formalization verifies the exact $x = 1$ branch-zero specializations (`besselLImag_zeros_at_one`, `besselKImag_zeros_at_one`, `besselFImag_zeros_at_one`, `besselGImag_zeros_at_one`) together with exact rational coefficient witnesses at $x = 1$, $\chi = 1/4$ in `Errata.lean`.
- **Formalization notes**: Four formula discrepancies in the compiled preprint (`arXiv:2204.09306v1`, lines 1–388) are documented with formal counterexamples and repairs in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2204_09306/Errata.lean).

## Modules

| Module | Contents |
|:--- |:--- |
| [`../arxiv-2204.09306.lean`](Papers/arxiv_2204_09306/) | Umbrella module re-exporting all formalization leaves |
| [`Defs.lean`](Papers/arxiv_2204_09306/Defs.lean) | Imaginary-order Bessel companions, parities, $\gamma_k$, $C_k(u)$, $a_k(u)$, phase $\Phi$, $A_k$, $\xi$, $b_k$, $B_k$, $m_\pm$ |
| [`Connection.lean`](Papers/arxiv_2204_09306/Connection.lean) | Order entireness of $I_\mu, J_\mu$, Macdonald analytic continuation, `besselKImagConn = Real.besselKImag`, order regularity |
| [`StirlingInv.lean`](Papers/arxiv_2204_09306/StirlingInv.lean) | Complex phase $\Phi(\mu, x)$, Bessel prefactor, sectorial $O(\|\mu\|^{-7})$ inverse-Gamma Stirling bounds |
| [`HypergeomAsymp.lean`](Papers/arxiv_2204_09306/HypergeomAsymp.lean) | Hypergeometric ${}_0F_1$ representations and sectorial $O(\|\mu\|^{-7})$ expansions for $I_{\pm i\mu}(x)$, $J_{\pm i\mu}(x)$ |
| [`TanInversion.lean`](Papers/arxiv_2204_09306/TanInversion.lean) | Truncated series polynomials and rigorous $O(\nu^{-7})$ tangent inversion |
| [`LambertWInversion.lean`](Papers/arxiv_2204_09306/LambertWInversion.lean) | Lambert $W$ root inversion (`zeroAsympApprox3`) and $\nu_n \sim \pi n / \log n$ reductions |
| [`BranchZeros.lean`](Papers/arxiv_2204_09306/BranchZeros.lean) | Abstract cosine-type and sine-type branch zero existence, uniqueness, and simplicity theorems |
| [`BesselAsymp.lean`](Papers/arxiv_2204_09306/BesselAsymp.lean) | Normalized real asymptotic expansions and Cauchy $O(\nu^{-8})$ derivative bounds |
| [`Zeros.lean`](Papers/arxiv_2204_09306/Zeros.lean) | Theorems 1–3 for $L_{i\nu}$, $K_{i\nu}$, $F_{i\nu}$, $G_{i\nu}$, two-term Lambert $W$ asymptotics, and $x = 1$ witnesses |
| [`ZeroStructure.lean`](Papers/arxiv_2204_09306/ZeroStructure.lean) | Real-analyticity, countability, compact finiteness, and large-$\nu$ branch exhaustiveness |
| [`ZeroEnumeration.lean`](Papers/arxiv_2204_09306/ZeroEnumeration.lean) | $K_0(x) \ne 0$, unique global ordinal zero enumerations $\mathbb{N} \simeq_o \{\nu > 0 : f(\nu)=0\}$, and unshifted $\pi n / \log n$ law |
| [`Errata.lean`](Papers/arxiv_2204_09306/Errata.lean) | Counterexamples and adjusted formulations for the four compiled-TeX discrepancies |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
```
