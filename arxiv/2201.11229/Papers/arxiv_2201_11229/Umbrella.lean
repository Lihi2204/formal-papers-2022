/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munirah Alotaibi, Mohamed Jleli, Maria
   Alessandra Ragusa, Bessem Samet, "On the absence of global weak solutions for a nonlinear
   time-fractional Schr\"odinger equation", arXiv:2201.11229v1, https://arxiv.org/abs/2201.11229.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

import Papers.arxiv_2201_11229.Preliminaries
import Papers.arxiv_2201_11229.TestFunctions
import Papers.arxiv_2201_11229.Examples
import Papers.arxiv_2201_11229.Estimates
import Papers.arxiv_2201_11229.BlowupBounds
import Papers.arxiv_2201_11229.MainResults

/-!
# On the Absence of Global Weak Solutions for a Nonlinear Time-Fractional Schrödinger Equation

Root module exporting the Lean 4 formalization of:
Munirah Alotaibi, Mohamed Jleli, Maria Alessandra Ragusa, and Bessem Samet,
*"On the absence of global weak solutions for a nonlinear time-fractional Schrödinger equation"*,
`arXiv:2201.11229v1` (`https://arxiv.org/abs/2201.11229`).

Every theorem, proposition, lemma, remark, corollary, and concrete initial-value example in the
paper is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Module Map

* `Papers.arxiv_2201_11229.Preliminaries` (Section 2): Riemann-Liouville fractional integration by
  parts (`Lemma 2.1`), endpoint vanishing limits (`Remark 2.1`), Hadamard fractional integration by
  parts (`Lemma 2.2`), and explicit right-sided Hadamard fractional integrals of logarithmic power
  functions (`Lemma 2.3`).
* `Papers.arxiv_2201_11229.TestFunctions` (Section 3): real-imaginary system decomposition
  (`(3.1)`), radial test functions $\varphi(t, x) = t^{-1}(\ln(T/a))^{-\kappa}(\ln(T/t))^\kappa
  \xi_R(x)^\ell$, and global weak solutions (`Definition 3.1`).
* `Papers.arxiv_2201_11229.Examples` (Section 3): initial-data integrability and phase-rotated
  sign condition (`(3.5)`) and parameter verification for `Examples 3.1–3.3`.
* `Papers.arxiv_2201_11229.Estimates` (Section 4): $\varepsilon$-Young estimates (`(4.3)`–`(4.4)`)
  and separated temporal-spatial bounds for $K_1(\varphi)$ and $K_2(\varphi)$
  (`(4.7)`–`(4.14)`).
* `Papers.arxiv_2201_11229.BlowupBounds` (Section 4): a priori test-function energy inequalities
  (`(4.5)`) and two-scale $(T, R)$ cutoff scaling bounds (`(4.15)`–`(4.16)`).
* `Papers.arxiv_2201_11229.MainResults` (Sections 3–4): `Theorem 3.1`, `Remark 3.1`,
  `Theorem 3.2`, `Corollary 3.1`, `Remark 3.2`, and `Examples 3.1–3.3`.
-/

namespace Papers.arxiv_2201_11229

end Papers.arxiv_2201_11229
