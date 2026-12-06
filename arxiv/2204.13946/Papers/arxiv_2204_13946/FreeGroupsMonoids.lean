module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13946.FreeGroups
public import Papers.arxiv_2204_13946.FreeMonoids

/-!
# Free Groups and Free Monoids: Section 3 Umbrella Module

Umbrella re-export of Section 3 (`\label{sec:free}`, lines 550–621) of Laura Ciobanu and Albert
Garreta, *Group equations with abelian predicates* (`main__1_.tex`),
split into:

- `Papers.arxiv_2204_13946.FreeMonoids`: Büchi–Senger (Theorem 3.1), Note 1 disproofs,
  and free-monoid constraint implications (Lemma 3.2(b)).
- `Papers.arxiv_2204_13946.FreeGroups`: free-group exponent-sum vs abelianization equivalence
  (Lemma 3.2(a)), ring interpretation of `ℤ` (Remark 3.4), and undecidability of `DP(F(Σ), ab)`
  and `DP(F(Σ), {|·|_i}_i)` (Theorem 3.3).
-/
