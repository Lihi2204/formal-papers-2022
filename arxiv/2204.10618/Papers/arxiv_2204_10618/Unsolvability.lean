module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10618.UnsolvabilityPatternwise
public import Papers.arxiv_2204_10618.UnsolvabilityExpectation
public import Papers.arxiv_2204_10618.UnsolvabilityWitnesses

/-!
# Sufficient Conditions and Witnesses for Unsolvability

Re-export module combining Sections 8–9 of Cassius Manuel's *"An Upper Bound of the Information
Flow From Children to Parent Node on Trees"* (`arXiv:2204.10618v1`):

* `Papers.arxiv_2204_10618.UnsolvabilityPatternwise`: depth-`g` exponential decay and sufficient
  conditions for patternwise unsolvability (Theorem 8.1, Corollary 8.2, Corollary 8.3).
* `Papers.arxiv_2204_10618.UnsolvabilityExpectation`: expected-norm root-children inequalities
  under the exact `4 * ε / (1 + 2 * ε)` threshold (Proposition 9.1) and expectation/TV unsolvability
  under the `8 / 5` threshold (Proposition 9.2).
* `Papers.arxiv_2204_10618.UnsolvabilityWitnesses`: Proposition 9.1 strict-inequality
  counterexample (`not_expectedMemDist_node_strict_at_uninformative`) and concrete asymmetric
  non-vacuity witnesses on `Fin 2` (`witnessDist`, `witnessChannel`,
  `witnessChannel_satisfies_all_bounds`).
-/
