# Volumes of Spheres and Special Values of Zeta Functions of $\mathbb{Z}$ and $\mathbb{Z}/n\mathbb{Z}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anders Karlsson and Massimiliano Pallich,
*Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
$\mathbb{Z}/n\mathbb{Z}$* (`arXiv:2209.03590`).

## Formalization Notes

The following discrepancies were observed in the compiled LaTeX source
`main.tex` of Anders Karlsson and Massimiliano Pallich,
*Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
$\mathbb{Z}/n\mathbb{Z}$* (`arXiv:2209.03590`):

1. **Section 4, displayed formula for $\zeta_{\mathbb{Z}/n\mathbb{Z}}(2)$ (`main.tex:403`)**:
   The source states
   $$
   \zeta_{\mathbb{Z}/n\mathbb{Z}}(2) = \frac{1}{720}\left(n^4 + 10 n^2 + 11\right).
   $$
   The constant term has a sign discrepancy (`+ 11` instead of `- 11`). At $n = 1$,
   $\zeta_{\mathbb{Z}/1\mathbb{Z}}(2) = 0 \neq \frac{22}{720}$, and at $n = 2$,
   $\zeta_{\mathbb{Z}/2\mathbb{Z}}(2) = \frac{1}{16} = \frac{45}{720} \neq \frac{67}{720}$.
   - **Counterexamples**:
     `Papers.arxiv_2209_03590.zetaZMod_two_counterexample_one` ($n = 1$),
     `Papers.arxiv_2209_03590.zetaZMod_two_counterexample_two` ($n = 2$), and
     `Papers.arxiv_2209_03590.zetaZMod_two_ne_printed` (for all $n \ge 1$) in
     `Papers/arxiv_2209_03590/DiscreteCircle.lean`.
   - **Corrected statement**:
     `Papers.arxiv_2209_03590.zetaZMod_two` proves
     $\zeta_{\mathbb{Z}/n\mathbb{Z}}(2) = \frac{1}{720}(n^4 + 10 n^2 - 11)$ for all $n \ge 1$.

2. **Section 3, intermediate factor in Eq. (`main.tex:273`)**:
   In the derivation of $\zeta_{\mathbb{Z}}(-n + \tfrac{1}{2})$ for $n \ge 1$, the middle expression
   is printed as $4^n \pi^{-1/2} \frac{\Gamma(n)}{\Gamma(1/2 + n)}$ instead of
   $4^{n - 1/2} \pi^{-1/2} \frac{\Gamma(n)}{\Gamma(1/2 + n)}$ (off by a factor of $2$). The final
   evaluated identity $\zeta_{\mathbb{Z}}(-n + \tfrac{1}{2}) = \frac{4^{2n}}{2 \pi n} \binom{2n}{n}^{-1}$
   is unaffected and holds as stated.
   - **Counterexample**:
     `Papers.arxiv_2209_03590.zetaZ_neg_half_intermediate_factor_ne` ($n = 1$) in
     `Papers/arxiv_2209_03590/SpecialValuesZ.lean`.
   - **Verified statement**:
     `Papers.arxiv_2209_03590.zetaZ_neg_nat_add_half` proves the exact final formula for all
     $n \ge 1$.

## Source & Attribution

- **Title**: *Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and $\mathbb{Z}/n\mathbb{Z}$*
- **Author(s)**: Anders Karlsson, Massimiliano Pallich
- **Copyright**: Copyright © 2022 Anders Karlsson, Massimiliano Pallich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03590 (`arXiv:2209.03590v1`); *Acta Arithmetica*; arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, propositions, displayed formulas, and
proof arguments of `main.tex` (`arXiv:2209.03590`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor typographical
discrepancies in the compiled source (the `+ 11` constant term in $\zeta_{\mathbb{Z}/n\mathbb{Z}}(2)$
and the intermediate factor $4^n$ vs $4^{n-1/2}$ in $\zeta_{\mathbb{Z}}(-n + 1/2)$) are documented
with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2209_03590` and are re-exported by
[Papers/arxiv_2209_03590.lean](Papers/arxiv_2209_03590/):

- [Defs.lean](Papers/arxiv_2209_03590/Defs.lean) — Definitions of $\zeta_{\mathbb{Z}}(s)$, the completed function
  $Z(s) = \pi 2^s \zeta_{\mathbb{Z}}(s/2)$, the discrete circle Laplacian `zmodLaplacian` on
  `ZMod n` (with character eigenfunctions via `ZMod.stdAddChar`), and
  $\zeta_{\mathbb{Z}/n\mathbb{Z}}(s)$ (with its `ZMod n \ {0}` spectral sum representation);
  Dubout's $\Gamma(1-2s)/\Gamma(1-s)^2$ formula; the $s \leftrightarrow 1-s$ functional symmetry of
  $Z(s)$; and the Mellin–Bessel integral representations
  $\zeta_{\mathbb{Z}}(s) = \Gamma(s)^{-1} \int_0^\infty e^{-2t} I_0(2t) t^{s-1}\,dt$
  for $0 < \mathrm{Re}(s) < 1/2$ on `Real.besselI 0` and `Lattice.heatKernel 1 0`.
- [VolumeAndProduct.lean](Papers/arxiv_2209_03590/VolumeAndProduct.lean) — Sections 1–2: sphere volume ratio
  $\mathrm{vol}(S^n)/\mathrm{vol}(S^{n-1}) = Z(-n+1)$, Theorem 1
  expressing `TauCeti.roundSphereVolume n` and Euclidean Hausdorff measure of unit spheres as
  $2 \prod_{k=0}^{n-1} Z(-k)$, low-dimensional values ($n = 0, 1, 2, 3$), Theorem 2 infinite
  product for $\zeta_{\mathbb{Z}}(s)$ (with inverse product, punctured positive-integer product,
  zeros at positive integers, and poles at positive half-integers), and the Catalan number product
  specializations.
- [SpecialValuesZ.lean](Papers/arxiv_2209_03590/SpecialValuesZ.lean) — Section 3: special values of $\zeta_{\mathbb{Z}}$
  at $0$, $-n$, $-n + 1/2$, and $n \ge 1$; general logarithmic-derivative formula in terms of
  `Complex.polygamma 0`; digamma evaluations at positive integers and half-integers; Proposition 3
  special values of $\zeta_{\mathbb{Z}}'$ at $0$, $-1/2$, $-n$, and $-n + 1/2$; and Proposition 4
  $\zeta_{\mathbb{Z}}'(n) = \frac{1}{n}\binom{2n}{n}^{-1}$ for $n \ge 1$.
- [SineAsymptoticsEngine.lean](Papers/arxiv_2209_03590/SineAsymptoticsEngine.lean),
  [SineAsymptoticsComplex.lean](Papers/arxiv_2209_03590/SineAsymptoticsComplex.lean),
  [SineAsymptotics.lean](Papers/arxiv_2209_03590/SineAsymptotics.lean) — Euler–Maclaurin boundary cancellation engine and
  the Sidi / Friedli–Karlsson / Meiners–Vertman asymptotic expansions of
  $\sum_{k=1}^{n-1} (\sin(\pi k/n))^{-s}$ for $-1 < \mathrm{Re}(s) < 1$, all-order expansion at
  $s = -1$, and even-power expansion at $s = -2m$.
- [DiscreteCircle.lean](Papers/arxiv_2209_03590/DiscreteCircle.lean) — Section 4: Merca's binomial formula for
  $\zeta_{\mathbb{Z}/n\mathbb{Z}}(-m)$ and its $m < n$ simplification; Proposition 5 finite cotangent sum for $\zeta_{\mathbb{Z}/n\mathbb{Z}}(-1/2 - m)$;
  deduction of $\zeta(0) = -1/2$, Euler's $\zeta(-m) = (-1)^m B_{m+1}/(m+1)$, trivial zeros
  $\zeta(-2m) = 0$, and $\zeta(2m)$ via the functional equation; and closed-form formulas
  $\zeta_{\mathbb{Z}/n\mathbb{Z}}(1) = (n^2 - 1)/12$ and
  $\zeta_{\mathbb{Z}/n\mathbb{Z}}(2) = (n^4 + 10 n^2 - 11)/720$ with counterexamples to the
  source sign typo.
