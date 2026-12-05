module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2204_04632.Foundations
public import Papers.arxiv_2204_04632.CadlagPaths
public import Papers.arxiv_2204_04632.LeftLimits
public import Papers.arxiv_2204_04632.RepairedNecessity
public import Papers.arxiv_2204_04632.Counterexamples
public import Papers.arxiv_2204_04632.CountableDiscontinuities
public import Papers.arxiv_2204_04632.Sufficiency
public import Papers.arxiv_2204_04632.Representation
public import Papers.arxiv_2204_04632.SetCadlag
public import Papers.arxiv_2204_04632.SolidAndIntervals
public import Papers.arxiv_2204_04632.NormalIntegrands
public import Papers.arxiv_2204_04632.ConvexInfimum
public import Papers.arxiv_2204_04632.InterchangeRule

/-!
# Michael Selections and Castaing Representations with Càdlàg Functions (`arXiv:2204.04632v1`)

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- Ari-Pekka Perkkiö and Erick Treviño-Aguilar,
  *Michael selections and Castaing representations with càdlàg functions*,
  `arXiv:2204.04632v1` (compiled source: `MichaelSelections_11feb2022.tex`, `CC BY 4.0`).

All declarations live in `namespace Papers.arxiv_2204_04632` and are exported through this root
module. See `Papers/arxiv_2204_04632/README.md` for the section-to-module map and
`README.md#formalization-notes` for counterexamples and sharp repairs to four statements in
`arXiv:2204.04632v1`.
-/

@[expose] public section

namespace Papers.arxiv_2204_04632

end Papers.arxiv_2204_04632
