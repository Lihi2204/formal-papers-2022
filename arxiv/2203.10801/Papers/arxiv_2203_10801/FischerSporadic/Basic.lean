module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.FischerTransposition.Classification
public import Papers.arxiv_2203_10801.FischerSporadic.Centralizer
public import Papers.arxiv_2203_10801.FischerSporadic.OrthBridge
public import Papers.arxiv_2203_10801.FischerSporadic.UnitaryBridge
public import Papers.arxiv_2203_10801.OrthogonalCharThree.Bounds

/-!
# Projective Classical Bridges and Centralizer Chain Lifting for Fischer Sporadic Groups

Re-exports the projective orthogonal $\mathbb{F}_3$ bridges (`OrthBridge`), the projective
special unitary $PSU_n(2)$ bridges (`UnitaryBridge`), and the local centralizer chain-lifting
lemmas (`Centralizer`).
-/
