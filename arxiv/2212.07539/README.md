# Formalization of `arXiv:2212.07539v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Cullinan, *"On the Irreducibility of the Krawtchouck Polynomials"*, `arXiv:2212.07539v1`.

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled LaTeX source of John Cullinan, *"On the Irreducibility of the Krawtchouck Polynomials"*, `arXiv:2212.07539v1` (`main.tex`).

### 1. Transposed $\delta = 0$ and $\delta = 1$ Hyperelliptic Rational Point Lists in Example 4.0.4

- **Source location**: `main.tex`, Section 4, Example 4.0.4, lines 639–647 (in `arXiv:2212.07539v1`).
- **Note**: Example 4.0.4 introduces the two genus-2 hyperelliptic discriminant curves
  $$s^2 = g_0(t) := \frac{3}{128}\bigl(675 t^6 - 11475 t^5 + 81225 t^4 - 303125 t^3 + 622860 t^2 - 668080 t + 304704\bigr)$$
  for $\delta = 0$ (line 639) and
  $$s^2 = g_1(t) := \frac{3}{128}\bigl(2205 t^6 - 50715 t^5 + 492009 t^4 - 2561825 t^3 + 7539882 t^2 - 11982460 t + 8267304\bigr)$$
  for $\delta = 1$ (line 640), and then lists rational points up to height $10^7$ on lines 644–645 as:
  - $\delta = 0$: $(3, 117/2),\ (4, 165/4),\ (5, 48),\ (6, 120),\ (14, 7680)$,
  - $\delta = 1$: $(2, 63/4),\ (3, 21/2),\ (4, 12),\ (5, 48),\ (12, 3072)$,
  asserting that all of them lie on their respective curves and correspond to reducible specializations of $\mathcal{K}_3^{(\delta, t)}(x)$.

  The $\delta = 0$ and $\delta = 1$ labels on the two lists are transposed. Specifically, under the definitions of $g_0, g_1$ on lines 639–640 and $\mathcal{K}_3^{(\delta, t)}(x)$ in Eqs. (1.2.4)–(1.2.5):
  - For $\delta = 0$, the points $(6, 120)$ and $(14, 7680)$ do not satisfy $s^2 = g_0(t)$, and the specializations $\mathcal{K}_3^{(0, 6)}(x)$ and $\mathcal{K}_3^{(0, 14)}(x)$ are irreducible over $\mathbb{Q}$.
  - For $\delta = 1$, the point $(12, 3072)$ does not satisfy $s^2 = g_1(t)$, and $\mathcal{K}_3^{(1, 12)}(x)$ is irreducible over $\mathbb{Q}$.
  - Moreover, $(3, 117/2)$ and $(4, 165/4)$ fail $s^2 = g_0(t)$ while satisfying $s^2 = g_1(t)$, and $(2, 63/4)$, $(3, 21/2)$, and $(4, 12)$ fail $s^2 = g_1(t)$ while satisfying $s^2 = g_0(t)$; only $(5, 48)$ lies on both curves.

- **Counterexamples in Lean**: Proved in `Papers/arxiv_2212_07539/CubicExample.lean` under standard Lean axioms:
  - `Papers.arxiv_2212_07539.not_eval_discriminantSextic_zero_and_irreducible_six`
  - `Papers.arxiv_2212_07539.not_eval_discriminantSextic_zero_and_irreducible_fourteen`
  - `Papers.arxiv_2212_07539.not_eval_discriminantSextic_one_and_irreducible_twelve`
- **Amended statement in Lean**: Swapping the $\delta = 0$ and $\delta = 1$ labels yields the exact correspondence in which all five points on each list satisfy $s^2 = g_\delta(t)$ and correspond to reducible specializations of $\mathcal{K}_3^{(\delta, t)}(x)$:
  - $\delta = 0$: $(2, 63/4),\ (3, 21/2),\ (4, 12),\ (5, 48),\ (12, 3072)$ (`Papers.arxiv_2212_07539.repairedHyperellipticPoints_zero`)
  - $\delta = 1$: $(3, 117/2),\ (4, 165/4),\ (5, 48),\ (6, 120),\ (14, 7680)$ (`Papers.arxiv_2212_07539.repairedHyperellipticPoints_one`)

## Source & Attribution

- **Title**: *On the Irreducibility of the Krawtchouck Polynomials*
- **Author(s)**: John Cullinan
- **Copyright**: Copyright © 2022 John Cullinan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07539 (`arXiv:2212.07539v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, conjectures, and examples in the compiled text of `arXiv:2212.07539v1` (`main.tex`) are formalized inside `namespace Papers.arxiv_2212_07539` across the modules in `Papers/arxiv_2212_07539/`:

- **Open conjectures**: Conjectures 1.2.6 and 4.0.3 are formalized as the named proposition `UnderlyingKrawtchoukGaloisConjecture` (together with its non-square discriminant consequence and verification for `m = 1, 2`).
- **Computational search remarks**: In Example 4.0.2, the formalization proves the exact discriminant factorization, non-square discriminant, irreducibility over `ℚ`, the count of `410` primes in `(7, 2857)`, and `Gal_ℚ(K_{10}^{(0, 20)}(x)) ≅ S_{10}` via explicit modular reductions at `q = 37` and `p = 47` (rather than enumerating all `65` of the `410` primes with a `7`-cycle in Magma). In Example 4.0.4, the formalization proves `Infinite E_0(ℚ)` and `Infinite E_1(ℚ)` (hence infinitely many reducible specializations) directly via Lutz–Nagell without determining the full Mordell–Weil rank `4`, and verifies the five rational points on each genus-2 discriminant curve (after repairing the transposed `δ = 0`/`δ = 1` labels documented in `## Formalization Notes`) without asserting completeness of the Magma height-`10^7` search or reproducing the Section 4 Magma experiment over `|a| ≤ 10^4, 1 ≤ b ≤ 10^4, n ≤ 20`.
- **Faltings–Mordell theorem**: In `CubicExample.lean` (Example 4.0.4), finiteness of rational points on the genus-2 discriminant curves (`finite_affineHyperellipticPoints_discriminantSextic`, `finite_ratPoints_discriminantSextic`) and finiteness of irreducible `A_3` specializations (`finite_irreducible_not_surjective_galActionHom_underlyingKrawtchouk_three`, `finite_irreducible_alternatingGroup_underlyingKrawtchouk_three`) are proved unconditionally via PaperLib's number-field Faltings–Mordell corollaries (`AlgebraicGeometry.finite_affineHyperellipticPoints_of_numberField` and `AlgebraicGeometry.finite_isSquare_eval_of_numberField`), which depend on PaperLib's two external megatheorem axioms (`PaperLib.AlgebraicGeometry.AbelianVariety.exists_albanese_of_smoothProperCurve` and `PaperLib.AlgebraicGeometry.AbelianVariety.mordellLang_charZero`). All other theorems in the formalization—including every headline theorem, the birational equivalence with `E_0, E_1`, infinitude of reducible specializations via Lutz–Nagell, the genus-2 discriminant curve model, and the small-height point counterexamples and repairs—depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Subscript note in Proposition 1.2.7**: The statement of Proposition 1.2.7 writes `E_{2^k}^{(0, -1)}` while its proof establishes the non-maximal `2`-rank bound `< 2^{k-1}` for `E_{2^{k-1}}^{(0, -1)}` (corresponding to `n = 2^k = 2 \cdot 2^{k-1}`). Both `natCard_elementaryTwoGroup_two_pow_pred_lt` (`m = 2^{k-1}`, `k ≥ 2`) and `natCard_elementaryTwoGroup_two_pow_lt` (`m = 2^k`, `k ≥ 1`) are proved in `WreathGalois.lean`.

## Module Map

### Paper Modules (`Papers/arxiv_2212_07539/`)

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Eqs. (1.1.1)–(1.1.2), binary Krawtchouk `K_n^{(t)}(x)` | `krawtchoukEval`, `krawtchoukEval_eq_tauCeti`, `jacobiEval`, `binaryKrawtchouk`, `natDegree_binaryKrawtchouk`, `leadingCoeff_binaryKrawtchouk`, `coeff_zero_binaryKrawtchouk`, `separable_binaryKrawtchouk_ratFunc` |
| `Parity.lean` | Jacobi specialization, Lemma 2.0.1, Eqs. (1.2.4)–(1.2.5) | `binaryKrawtchouk_eq_jacobi`, `eval_binaryKrawtchouk_neg_add_half`, `comp_binaryKrawtchouk_neg_X_add_half`, `underlyingKrawtchouk`, `underlyingKrawtchouk_zero_comp_sq`, `X_mul_underlyingKrawtchouk_one_comp_sq` |
| `NewtonPolygon.lean` | Eqs. (2.0.3)–(2.0.4), Example 1.2.1, Theorem 1.2.2, Corollary 1.2.3 (Sec. 1 & 3) | `cullinanNewtonPolygon`, `padicValRat_factorial_eq_div`, `IsDegreeBasedTwoAdicNewtonPolygon`, `isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk`, `example_binaryKrawtchouk_19_valuations`, `example_binaryKrawtchouk_19_breaks`, `exists_reverse_lift_isEisensteinAt_binaryKrawtchouk_two_pow`, `irreducible_binaryKrawtchouk_two_pow` |
| `WreathGalois.lean` | Wreath embedding `S_2 ≀ S_m`, `E_m^{(δ, t)}`, Conjectures 1.2.6 & 4.0.3, Proposition 1.2.7 | `elementaryTwoGroup`, `exists_injective_gal_to_wreathProduct_fin`, `natCard_elementaryTwoGroup_dvd`, `UnderlyingKrawtchoukGaloisConjecture`, `not_isSquare_discr_of_underlyingKrawtchoukGaloisConjecture`, `irreducible_binaryKrawtchouk_two_pow_neg_one`, `natCard_elementaryTwoGroup_two_pow_pred_lt`, `natCard_elementaryTwoGroup_two_pow_lt` |
| `Computations.lean` | Theorem 4.0.1 (Jordan's Criterion), Example 4.0.2 (`K_{20}^{(20)}` & `K_{10}^{(0, 20)}`) | `jordans_criterion`, `jordansCriterionGalMulEquiv`, `underlyingKrawtchoukInt10`, `discr_underlyingKrawtchoukInt10`, `card_primes_Ioo_7_2857`, `irreducible_underlyingKrawtchouk_10`, `factorDegrees_underlyingKrawtchoukInt10_47`, `surjective_galActionHom_underlyingKrawtchouk_10`, `galMulEquivUnderlyingKrawtchouk10`, `isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_20` |
| `CubicExample.lean` | Example 4.0.4 (`K_3^{(δ, t)}`, elliptic curves `E_0, E_1`, genus-2 discriminant curves, Faltings finiteness via `PaperLib`, and formalization note counterexamples & repairs) | `depressedCubic`, `weierstrassCurveE0`, `weierstrassCurveE1`, `bijOn_weierstrassBirationalOpen`, `infinite_point_weierstrassCurveE`, `infinite_not_irreducible_underlyingKrawtchouk_three`, `discriminantSextic`, `genus_hyperellipticCurve_discriminantSextic`, `finite_irreducible_alternatingGroup_underlyingKrawtchouk_three`, `repairedHyperellipticPoints_zero`, `repairedHyperellipticPoints_one` |

### Reusable `PaperLib/` Modules Added

- `PaperLib/FieldTheory/GaloisGroups/JordanCriterion.lean`: Jordan's prime-cycle criterion without explicit primitivity, rational `p`-adic additive valuation, polynomial Newton index, and Jordan's `p`-adic Newton polygon criterion over `ℚ` (proved under standard Lean axioms).
- `PaperLib/FieldTheory/GaloisGroups/NonMonicReduction.lean`: Polynomial monicization, root bijection and Galois group invariance, and non-monic Dedekind–Jordan criteria over `ℤ` and `ℚ` (proved under standard Lean axioms).
- `PaperLib/NumberTheory/FaltingsMordell/HyperellipticCurve.lean`: Smooth proper two-chart hyperelliptic curve model for `y^2 = f(x)`, genus formula `⌊(deg f - 1) / 2⌋`, affine point embedding, and Faltings finiteness of affine rational points and square-value loci over `[HasFaltingsMordell K]` (under standard Lean axioms) and over algebraic number fields (via `hasFaltingsMordell_of_numberField`).
