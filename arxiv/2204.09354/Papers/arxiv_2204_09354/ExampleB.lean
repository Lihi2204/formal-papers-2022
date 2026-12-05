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

public import Papers.arxiv_2204_09354.ExampleB.Boundary
public import Papers.arxiv_2204_09354.ExampleB.Carrier
public import Papers.arxiv_2204_09354.ExampleB.Generator
public import Papers.arxiv_2204_09354.ExampleB.Resolvent
public import Papers.arxiv_2204_09354.ExampleB.SpecialCases

/-!
# Example B: Brownian Motion on `[0, r]` with General Feller Boundary Conditions

This umbrella module re-exports the formalization of Section 6.2 (,
`konkusarchiv.tex`, ll. 885–1057) of Adam Bobrowski, *Concatenation of dishonest Feller processes,
exit laws, and limit theorems on graphs*, `arXiv:2204.09354v1`:

1. **`ExampleB.Carrier`**: Compact interval `IntervalI r := Set.Icc (0 : ℝ) r`, `C^2[0, r]`
   calculus (`HasContinuousSecondDeriv`, `intervalDeriv`, `intervalDeriv2`), boundary functionals
   `exaBF1` and `exaBF2`, and collar bump extensions.
2. **`ExampleB.Generator`**: Interval generator `exaBGenerator` (`\eqref{exa2:1}`) and
   auxiliary concatenated generator `exaBConcatGenerator` (`\eqref{exa2:2}`, `\eqref{exa2:4}`),
   domain density, and positive maximum principle.
3. **`ExampleB.Resolvent`**: Inhomogeneous kernel `exaBH`, Cramer system (`\ref{alsf}`),
   explicit resolvents `exaBResolvent` and `exaBConcatResolvent` (`\eqref{exa2:5}`), Feller
   generation (`isFellerGeneratorC_exaBGenerator`), and exit laws `exaBEll1`, `exaBEll2`.
4. **`ExampleB.Boundary`**: ODE/boundary characterization (`\ref{remarkable}`), excessive
   functions `exaBPhi1`, `exaBPhi2` (`\eqref{exa2:7}`), exact kernel characterization
   `ker_exaBGenerator_eq_bot_iff`, and `HasRegularFellerBoundary` for two and one exits.
5. **`ExampleB.SpecialCases`**: Special cases (`\ref{apc}`, Section 6.2.4 repaired, `\ref{tdg}`,
   `\ref{sheep}` repaired), source discrepancy witnesses, and
   `exaBConcatResolvent_eq_concatResolvent`.

## Source correspondence

* Section 6.2 (, ll. 885–1057).

## Formalization Notes

* Section 6.2.4 (ll. 984, 986): `exaBEll1_one_zero_erratum_ne`, `exaBEll2_one_zero_erratum_ne`.
* Section 6.2.6 (, l. 1027): `tendsto_exaBEll1_sheep`,
  `tendsto_exaBEll1_sheep_erratum_ne`.
* Section 6.2: `ker_exaBGenerator_eq_bot_iff`.
-/

public section

end
