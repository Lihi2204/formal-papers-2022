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

public import Papers.arxiv_2204_09354.ExampleC.Boundary
public import Papers.arxiv_2204_09354.ExampleC.Carrier
public import Papers.arxiv_2204_09354.ExampleC.Generator
public import Papers.arxiv_2204_09354.ExampleC.Resolvent

/-!
# Example C: Walsh-Type Brownian Motion on a Star-Like Graph

This umbrella module re-exports the formalization of Section 6.3 (,
`konkusarchiv.tex`, ll. 1058–1196) of Adam Bobrowski, *Concatenation of dishonest Feller processes,
exit laws, and limit theorems on graphs*, `arXiv:2204.09354v1`:

1. **`ExampleC.Carrier`**: Metric star-like graph carrier `StarGraph κ r` ($K_{1, \kappa}$),
   embedding `starBranchVec`, compactness, restriction `starRestrict`, gluing isomorphism
   `starContinuousEquiv`, arm-wise $C^2$ calculus `exaC2Domain`, second derivative `starDeriv2`,
   and boundary functionals `exaCF_center` and `exaCF_arm`.
2. **`ExampleC.Generator`**: Walsh-type generator `exaCGenerator` on `C(StarGraph κ r, ℝ)` and
   concatenated operator `exaCConcatGenerator` on `C(StarGraph κ r ⊕ Fin κ, ℝ)`, domain density
   (`dense_exaCDomain`, `dense_exaCConcatDomain`), and the positive maximum principle
   (`positiveMaximumPrinciple_exaCGenerator`, `positiveMaximumPrinciple_exaCConcatGenerator`).
3. **`ExampleC.Resolvent`**: Auxiliary operator `exaCH` (`\eqref{exa3:2a}`, `F h_λ = 0`),
   normalized exit profile `exaCUnitEll`, exit law `exaCEll` (`\eqref{exa3:5a}`), explicit
   resolvents `exaCResolvent` and `exaCConcatResolvent`, `IsFellerGeneratorC` and
   `IsFellerResolvent` generation theorems, repaired system solution
   (`exaCConcatResolventOp_eq_system`), and source erratum counterexample `exa3_5aa_erratum_ne`.
4. **`ExampleC.Boundary`**: Exit-law decomposition `\eqref{exa3:7}` (`exaCResolvent_eq_sub_sum_ell`,
   `exaCConcatResolvent_eq_ell`), `IsExitLaw` (`isExitLaw_exaCEll`), excessive functions `exaCPhi`
   (`\eqref{exa3:6}`), small-`λ` limits (`tendsto_exaMLam_nhdsGT_zero`,
   `tendsto_exaCEll_nhdsGT_zero`), `IsExcessive` (`isExcessive_exaCPhi`), kernel triviality
   (`ker_exaCGenerator_eq_bot`), regular Feller boundary (`hasRegularFellerBoundary_exaCResolvent`),
   repaired `β = 1` nontrivial kernel theorem (`mem_ker_exaCGenerator_of_beta_one`,
   `exaC_beta_one_erratum_fails_boundary`), and the concatenation bridge
   `exaCConcatResolvent_eq_concatResolvent` to `concatResolvent`.

## Source correspondence

* Section 6.3 (, ll. 1058–1083): `StarGraph`, `starContinuousEquiv`, `exaCDomain`,
  `exaCGenerator`.
* Section 6.3.1 (, ll. 1085–1087): `dense_exaCDomain`,
  `positiveMaximumPrinciple_exaCGenerator`.
* Section 6.3.2 (ll. 1090–1155): `exaCConcatDomain`, `exaCConcatGenerator`,
  `dense_exaCConcatDomain`, `positiveMaximumPrinciple_exaCConcatGenerator`, `exaCH`,
  `exaCResolvent`, `exaCConcatResolvent`, `isFellerGeneratorC_exaCGenerator`,
  `isFellerGeneratorC_exaCConcatGenerator`, `exaCConcatResolventOp_eq_system`.
* Section 6.3.3 (ll. 1156–1173): `exaCEll`, `exaCConcatResolvent_eq_ell`, `exaCEll_calculus`,
  `exaCResolvent_eq_sub_sum_ell`, `isExitLaw_exaCEll`, `exaCConcatResolvent_eq_concatResolvent`.
* Section 6.3.4 (ll. 1174–1187): `exaCPhi`, `tendsto_exaMLam_nhdsGT_zero`,
  `tendsto_exaCEll_nhdsGT_zero`, `sum_exaCPhi_eq_one`, `excessiveExitLaw_exaCPhi_eq_exaCEll`,
  `isExcessive_exaCPhi`.
* Section 6.3.5 (ll. 1189–1195): `ker_exaCGenerator_eq_bot`,
  `hasRegularFellerBoundary_exaCResolvent`, `mem_ker_exaCGenerator_of_beta_one`,
  `ker_exaCGenerator_ne_bot_of_beta_one`.

## Formalization Notes

* In `\eqref{exa3:5}` (l. 1142) and `\eqref{exa3:5aa}` (l. 1150) of `arXiv:2204.09354v1`,
  the source omits the cancellation of `∑_k α_k h_{λ, k}'(0) = -2 β g(0)` against `β h_λ''(0)`,
  leaving an extra `-2 β g(0)` in `\eqref{exa3:5}` and `(2 β / m_λ) g(0)` in `\eqref{exa3:5aa}`
  (`exaCConcatResolventOp_eq_system`, `exa3_5aa_erratum_ne`).
* At  (ll. 1194–1195) of `arXiv:2204.09354v1` for `β = 1`, the source writes
  `[0, 1]` instead of `[0, r]` and `m x - d⁻¹(1 - q + d m) r` instead of
  `m x - d⁻¹ m (1 - q + d r)` (`mem_ker_exaCGenerator_of_beta_one`,
  `exaC_beta_one_erratum_fails_boundary`).
-/

public section

end
