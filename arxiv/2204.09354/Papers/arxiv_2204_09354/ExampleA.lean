module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.ExampleA.Boundary
public import Papers.arxiv_2204_09354.ExampleA.Generator
public import Papers.arxiv_2204_09354.ExampleA.Resolvent

/-!
# Example A: Brownian Motion with Sticky-Elastic-Exit Boundary on `[0, ∞]`

This umbrella module re-exports the formalization of Section 6.1 (`\ref{exa1}`,
`konkusarchiv.tex`, ll. 847–883) of Adam Bobrowski, *Concatenation of dishonest Feller processes,
exit laws, and limit theorems on graphs*, `arXiv:2204.09354v1`:

1. **`ExampleA.Generator`**: Compactified half-line `HalfLineComp := OnePoint ℝ≥0`, extension
   `halfLineExtend`, homeomorphism `halfLineEquivUnitI : HalfLineComp ≃ₜ Set.Icc (0 : ℝ) 1`,
   sticky-elastic-exit generator `exaAGenerator a b c` (`\eqref{bc}`), domain density
   `dense_exaADomain`, and positive maximum principle `positiveMaximumPrinciple_exaAGenerator`.
2. **`ExampleA.Resolvent`**: Boundary constants `exaAResolventC` and `exaAResolventD`, explicit
   resolvent `exaAResolventOp`, Feller generation `isFellerGeneratorC_exaAGenerator`, and unique
   Feller contraction semigroup `exaASemigroup` (`existsUnique_exaASemigroup`).
3. **`ExampleA.Boundary`**: Explicit lifetime exit law `lifetimeExitLaw_exaASemigroup_coe`
   (`\eqref{exa1:1}`), kernel triviality `ker_exaAGenerator_eq_bot`, regular Feller boundary
   `hasRegularFellerBoundary_exaASemigroup` (`κ = 1`), and the four parameter regimes (conservative
   `c = 0`, elementary exit `b = 0`, elastic `a = 0`, and minimal Brownian motion on `C₀` for
   `a = b = 0 ≠ c`).

## Source correspondence

* Section 6.1, `\ref{exa1}` (ll. 847–883): `\eqref{bc}` (l. 849), explicit resolvent (ll. 853–858),
  `\eqref{exa1:1}` (l. 864), and four parameter regimes (ll. 870–881).

## Formalization Notes

None.
-/

public section

end
