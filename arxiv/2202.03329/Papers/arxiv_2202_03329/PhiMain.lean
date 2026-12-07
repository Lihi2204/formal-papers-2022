module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.PhiBivarSeries
public import Papers.arxiv_2202_03329.PhiIdentities
public import Papers.arxiv_2202_03329.PhiPositivity

/-!
# Main Theorem 5.1 for the Mock Theta Function $\phi(q)$

This module assembles the Section 5 bivariate generating-series expansions (`PhiBivarSeries`), the
analytic $q$-series identities and $z = 1$ derivative (`PhiIdentities`), and the formal
power-series positivity and analytic evaluation bridge (`PhiPositivity`) to establish the
combinatorial $M_2$-rank expansion of $\phi(q)$ and the main Beck-type Theorem 5.1 for
`arXiv:2202.03329v2` under standard Lean axioms.

## Main declarations

- `mockThetaPhi_eq_tsum_doEven_sub_doOdd`: $\phi(q) = \sum_{n=0}^\infty (do_e(n) - do_o(n)) q^n$
  for $\lVert q \rVert < 1$.
- `hasDerivAt_aPhi_add_bPhi_neg_inv_one_eq_evalComplexPS`: analytic derivative
  $\left.\frac{\partial}{\partial z}\right|_{z=1}(A_\phi(z; q) + B_\phi(-z^{-1}; q)) =
  \mathrm{evalComplexPS}(F_1 - F_2, q)$ for $\lVert q \rVert < 1$.
- `thm_phimain`: Theorem 5.1 combining the derivative identity
  $\left.\frac{\partial}{\partial z}\right|_{z=1}(A_\phi(z; q) + B_\phi(-z^{-1}; q)) =
  F_1(q) - F_2(q)$, the analytic evaluation bridge `evalComplexPS (phiF1PS - phiF2PS) q =
  phiF1Series q - phiF2Series q`, and coefficientwise non-negativity $F_1(q) - F_2(q) \succeq 0$.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.03329v2`):

- Section 5 (line 562): `mockThetaPhi_eq_tsum_doEven_sub_doOdd`.
- Section 5, Theorem 5.1 (, , lines 586--590):
  `hasDerivAt_aPhi_add_bPhi_neg_inv_one_eq_evalComplexPS`, `thm_phimain`.

## Formalization Notes

None (see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2202_03329

/-- Combinatorial $M_2$-rank generating-series expansion
$\phi(q) = \sum_{n=0}^\infty (do_e(n) - do_o(n)) q^n$ for $\lVert q \rVert < 1$. -/
theorem mockThetaPhi_eq_tsum_doEven_sub_doOdd {q : ℂ} (hq : ‖q‖ < 1) :
    mockThetaPhi q = ∑' n : ℕ, ((doEvenCount n : ℂ) - (doOddCount n : ℂ)) * q ^ n := by
  rw [← bPhiBivarSeries_neg_one_eq_mockThetaPhi hq,
    bPhiBivarSeries_neg_one_eq_tsum_doEven_sub_doOdd hq]

/-- Analytic derivative of $A_\phi(z; q) + B_\phi(-z^{-1}; q)$ at $z = 1$ expressed directly as the
convergent complex evaluation of the non-negative formal power series `phiF1PS - phiF2PS`. -/
theorem hasDerivAt_aPhi_add_bPhi_neg_inv_one_eq_evalComplexPS {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ aPhiBivarSeries z q + bPhiBivarSeries (-z⁻¹) q)
      (evalComplexPS (phiF1PS - phiF2PS) q) 1 := by
  rw [evalComplexPS_phiF1PS_sub_phiF2PS hq]
  exact hasDerivAt_aPhi_add_bPhi_neg_inv_one hq

/-- Theorem 5.1 (`thm_phimain`): for every $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\left.\frac{\partial}{\partial z}\right|_{z=1} (A_\phi(z; q) + B_\phi(-z^{-1}; q)) =
F_1(q) - F_2(q)$, this analytic difference equals the convergent evaluation of the formal power
series `phiF1PS - phiF2PS`, and every $q$-series coefficient of $F_1(q) - F_2(q)$ is
non-negative. -/
theorem thm_phimain {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ aPhiBivarSeries z q + bPhiBivarSeries (-z⁻¹) q)
      (phiF1Series q - phiF2Series q) 1 ∧
    evalComplexPS (phiF1PS - phiF2PS) q = phiF1Series q - phiF2Series q ∧
    SeriesNonneg (phiF1PS - phiF2PS) :=
  ⟨hasDerivAt_aPhi_add_bPhi_neg_inv_one hq,
    evalComplexPS_phiF1PS_sub_phiF2PS hq,
    seriesNonneg_phiF1PS_sub_phiF2PS⟩

end Papers.arxiv_2202_03329
