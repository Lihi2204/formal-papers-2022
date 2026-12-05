module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.DehnTheorem
public import Papers.arxiv_2201_11545.AlmostIntegerTilings

/-!
# Max Dehn's Theorem and Almost-Integer Tilings

Umbrella re-exporting `DehnTheorem` (`obs`, `keylemma`, `maxdehntheorem`) and
`AlmostIntegerTilings` (`l:insteadofnetworks`, `maintheorem`, `intro_keycorollary`,
repaired `rectangletheorem`, `rectanglelemma`).
-/
