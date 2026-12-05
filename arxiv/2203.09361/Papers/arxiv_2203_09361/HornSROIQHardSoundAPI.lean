module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQHardSound

/-!
# Definitional API Lemmas for `HornSROIQHardSound`

Public equation lemmas for exposed definitions in `HornSROIQHardSound` so downstream modules
rewrite with explicit API lemmas rather than unfolding imported definitions directly.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

theorem natPath_eq1 (x : ℕ) :
    natPath 0 x = [] := rfl

theorem natPath_eq2 (x B : ℕ) :
    natPath B.succ x = x.testBit B :: natPath B x := rfl

end Papers.arxiv_2203_09361
