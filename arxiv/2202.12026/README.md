# Zinbiel Algebras Are Nilpotent

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **David A. Towers**, *Zinbiel algebras are nilpotent*, `arXiv:2202.12026v1` (published in *Journal of Algebra and Its Applications*, DOI `10.1142/s0219498823501669`).

## Source & Attribution

- **Title**: *Zinbiel algebras are nilpotent*
- **Author(s)**: David A. Towers
- **Copyright**: Copyright © 2022 David A. Towers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12026 (`arXiv:2202.12026v1`); DOI: https://doi.org/10.1142/s0219498823501669; *Journal of Algebra and Its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Status

Every definition, introductory structural claim, lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2202.12026v1`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` obligations and no open-conjecture hypotheses.

In particular, the cited solvability theorem of Dzhumadil'daev and Tulenbaev (2005) for finite-dimensional Zinbiel algebras over arbitrary fields and scalar-extension descent for nilpotency and solvability along field extensions are proved from first principles in `PaperLib.Algebra.NonAssociative.Zinbiel.Solvable` and `PaperLib.Algebra.NonAssociative.Zinbiel.BaseChange`. Concrete finite-dimensional truncated divided-power Zinbiel algebras (`TruncatedDividedPowerZinbiel F 3`, specialized to arbitrary fields as well as positive-characteristic prime fields `ZMod 2` and `ZMod 3`) instantiate all standing and local hypotheses simultaneously on non-commutative, non-associative Zinbiel algebras.

## Section-to-Module Mapping

| Paper reference (`arXiv:2202.12026v1`) | Mathematical content | Lean module and declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex`, lines 35–48) | Zinbiel identity, field-extension descent of solvability and nilpotency, one-indexed left-power and derived series $Z^k$ and $Z^{(k)}$, $n$-fold parenthesized word vanishing, zero ideals, Frattini subalgebra $F(Z)$, and Frattini ideal $\phi(Z)$ | `Papers.arxiv_2202_12026.MinimalIdeals` (`Papers.arxiv_2202_12026.leftPowerSeries`, `Papers.arxiv_2202_12026.derivedPowerSeries`, `Papers.arxiv_2202_12026.magmaWord_eval_eq_zero_of_leftPowerSeries_eq_bot`, `Papers.arxiv_2202_12026.isSolvable_extension_iff`, `Papers.arxiv_2202_12026.isNilpotent_extension_iff`, `Papers.arxiv_2202_12026.IsZeroIdeal`); `Papers.arxiv_2202_12026.FrattiniNilpotency` (`Papers.arxiv_2202_12026.frattiniSubalgebra`, `Papers.arxiv_2202_12026.frattiniIdeal`, `Papers.arxiv_2202_12026.le_frattiniIdeal_iff`) |
| Section 2, Lemma 2.1 (, lines 51–54) | If $B$ is a right ideal of a Zinbiel algebra $Z$, then $[Z, B]$ is a two-sided ideal of $Z$ | `Papers.arxiv_2202_12026.MinimalIdeals` (`Papers.arxiv_2202_12026.isTwoSidedIdeal_mul_top_of_isRightIdeal`, `Papers.arxiv_2202_12026.leftMulTop_toSubmodule`) |
| Section 2, Proposition 2.2 (, lines 56–72) | If $A$ is a minimal ideal of $Z$ and $B \subseteq A$ is a minimal right ideal of $Z$, then $A = B$ | `Papers.arxiv_2202_12026.MinimalIdeals` (`Papers.arxiv_2202_12026.minimalIdeal_eq_minimalRightIdeal`, `Papers.arxiv_2202_12026.minimalIdeal_eq_minimalRightIdeal_of_isSolvable`) |
| Section 2, Corollary 2.3 (, lines 74–80) | Every minimal ideal $A$ of $Z$ satisfies $[Z, A] = [A, Z] = 0$ and $\dim_F A = 1$ | `Papers.arxiv_2202_12026.MinimalIdeals` (`Papers.arxiv_2202_12026.minimalIdeal_central_and_finrank_eq_one`, `Papers.arxiv_2202_12026.mul_top_minimalIdeal_eq_bot`, `Papers.arxiv_2202_12026.mul_minimalIdeal_top_eq_bot`, `Papers.arxiv_2202_12026.finrank_minimalIdeal_eq_one`) |
| Section 2, Theorem 2.4 (lines 82–85) | Every finite-dimensional Zinbiel algebra over an arbitrary field is nilpotent | `Papers.arxiv_2202_12026.FrattiniNilpotency` (`Papers.arxiv_2202_12026.isNilpotent_of_finiteDimensional`, `Papers.arxiv_2202_12026.leftPower_finrank_eq_bot`, `Papers.arxiv_2202_12026.exists_leftPowerSeries_eq_bot_of_finiteDimensional`, `Papers.arxiv_2202_12026.exists_magmaWord_eval_eq_zero_of_finiteDimensional`) |
| Section 2, Corollary 2.5 (, lines 87–90) | Maximal subalgebras of Zinbiel algebras are two-sided ideals | `Papers.arxiv_2202_12026.FrattiniNilpotency` (`Papers.arxiv_2202_12026.isTwoSidedIdeal_of_isCoatom`, `Papers.arxiv_2202_12026.maximalSubalgebraToIdeal`, `Papers.arxiv_2202_12026.isTwoSidedIdeal_of_isCoatom_of_isNilpotent`) |
| Section 2, Corollary 2.6 (lines 92–95) | For every finite-dimensional Zinbiel algebra $Z$ over a field, $F(Z) = \phi(Z) = Z^2$ | `Papers.arxiv_2202_12026.FrattiniNilpotency` (`Papers.arxiv_2202_12026.frattiniSubalgebra_eq_frattiniIdeal_and_eq_squareSubmodule`, `Papers.arxiv_2202_12026.frattiniSubalgebra_toSubmodule_eq_squareSubmodule`, `Papers.arxiv_2202_12026.frattiniIdeal_toSubmodule_eq_squareSubmodule`, `Papers.arxiv_2202_12026.frattiniSubalgebra_eq_frattiniIdeal_and_eq_leftPowerSeries_two`) |

## Reusable Infrastructure (`PaperLib.Algebra.NonAssociative.Zinbiel`)

- `PaperLib.Algebra.NonAssociative.Zinbiel.Basic`: Zinbiel magmas and rings (`IsZinbiel`, `ZinbielRing`), bridges to `ZinbielAlgebra` and `ZinbielHom`, right-commutativity, symmetrized commutative associative rings (`Zinbiel.Symmetrized`), characteristic-free absence of nonzero idempotents, bundled one-sided and two-sided ideals (`ZinbielRightIdeal`, `ZinbielIdeal`), quotients (`ZinbielIdeal.Quotient`), and collapse of lower central and lower power filtrations onto `Zinbiel.leftPower`.
- `PaperLib.Algebra.NonAssociative.Zinbiel.Solvable`: formal magma words (`Zinbiel.MagmaWord`), derived filtration bounds, the characteristic-free Dzhumadil'daev–Tulenbaev solvability theorem (`Zinbiel.isSolvable_of_finiteDimensional`), infinite-dimensional divided-power counterexamples (`DividedPowerZinbiel`), and finite-dimensional truncated divided-power models (`TruncatedDividedPowerZinbiel`).
- `PaperLib.Algebra.NonAssociative.Zinbiel.BaseChange`: left-iterated powers (`Zinbiel.leftElemPow`), universal binomial and factorial right-multiplication laws (`Zinbiel.mulRight_pow_eq_zero_of_charP`), and scalar extension (`Zinbiel.BaseChange`) with descent of nilpotency and solvability.

## Verification Commands

```bash
lake build \
  PaperLib.Algebra.NonAssociative.Zinbiel.Basic \
  PaperLib.Algebra.NonAssociative.Zinbiel.Solvable \
  PaperLib.Algebra.NonAssociative.Zinbiel.BaseChange
lake exe runLinter --no-build \
  PaperLib.Algebra.NonAssociative.Zinbiel.Basic \
  PaperLib.Algebra.NonAssociative.Zinbiel.Solvable \
  PaperLib.Algebra.NonAssociative.Zinbiel.BaseChange
lake exe axioms --module 'Papers.arxiv_2202_12026'
```
