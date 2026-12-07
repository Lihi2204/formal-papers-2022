# On Geometry of $p$-adic Polynomials (`arXiv:2203.02279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Evgeny Zelenov, *On geometry of p-adic polynomials* (`arXiv:2203.02279`). All declarations in `Papers/arxiv_2203_02279/` are placed inside `namespace Papers.arxiv_2203_02279`.

## Source & Attribution

- **Title**: On geometry of p-adic polynomials
- **Author**: Evgeny Zelenov
- **Source**: [arXiv:2203.02279v1](https://arxiv.org/abs/2203.02279) (`arXiv:2203.02279`, February 2022; published version DOI `10.1142/S0217751X22430266`)
- **Source Paper License / Public Domain Dedication**: CC0 1.0 Universal (`CC0 1.0`), [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Copyright**: Dedicated to the public domain by the author under CC0 1.0
- **Disclaimer of Warranties**: The source work and this formalization are provided "as-is", without warranties of any kind (see Section 4(b) of CC0 1.0 at [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author is implied.

## Scope

- **Scope**: Complete formalization of every theorem, corollary, proof step, and optimality example in `main.tex`, formalized directly over Mathlib's $p$-adic complex field `ℂ_[p]` (`PadicComplex p`), closed metric disks `Metric.closedBall`, and univariate polynomials `Polynomial` (alongside a general version over arbitrary characteristic-zero ultrametric normed fields).

## Module & Source Mapping

All declarations below reside in `namespace Papers.arxiv_2203_02279`.

| Source Item (`main.tex`) | Description | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 1 | Setup on $\mathbb{C}_p$, closed disks, derivatives | `Mathlib.NumberTheory.Padics.Complex` (`ℂ_[p]`), `Metric.closedBall` |
| Section 2 | Non-Archimedean Gauss--Lucas disk radii $r_k$ and root counts | `Radius.lean`: `nonarchimedeanGaussLucasRadius`<br>`PadicComplex.lean`: `padicComplex_card_filter_roots_derivative_closedBall_ge`<br>`UltrametricGaussLucas.lean`: `card_filter_roots_derivative_closedBall_ge` |
| Section 2 | At least one critical point in $D(a, r \lvert n\rvert^{-1/(n-1)})$ ($n \ge 2$) | `PadicComplex.lean`: `padicComplex_exists_isRoot_derivative_closedBall`<br>`UltrametricGaussLucas.lean`: `exists_isRoot_derivative_closedBall` |
| Section 2 | All critical points in $D(a, r \lvert n\rvert^{-1})$ ($n \ge 1$) | `PadicComplex.lean`: `padicComplex_isRoot_derivative_mem_closedBall_mul_inv`<br>`UltrametricGaussLucas.lean`: `isRoot_derivative_mem_closedBall_mul_inv` |
| Section 2 (lines 78--79) | $3$-adic optimality example $P(z) = z^2(z - 1)$ | `PadicComplex.lean`: `sharpness_cubic_three` |
| Section 2 | Exact Gauss--Lucas disk preservation when $p \nmid n$ ($\lvert n\rvert = 1$) | `PadicComplex.lean`: `padicComplex_norm_natCast_eq_one_iff_not_dvd`, `padicComplex_isRoot_derivative_mem_closedBall_of_not_dvd`, `nonvacuity_witness_not_dvd` |
| Section 3 | Shift invariance, norm-sorted root equivalence, Vieta identities and bounds, strict-maximum ultrametric sum norm, strong induction | `VietaUltrametric.lean`, `Radius.lean`, `UltrametricGaussLucas.lean` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2203_02279'
```
