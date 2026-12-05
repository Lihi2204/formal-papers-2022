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

public import Papers.arxiv_2203_09361.HornSROIQHard
public import Papers.arxiv_2203_09361.HornSROIQUpper
public import Papers.arxiv_2203_09361.HornSROIQCor

/-!
# Theorem 4: `2ExpTime`-Completeness of 1-Step Horn-$\mathcal{SROIQ}$ Planning

Combines the `TwoEXP` upper bound (`oneStepHornSROIQ_mem_TwoEXP` in `HornSROIQUpper`) and the
`TwoEXP` hardness reduction (`oneStepHornSROIQ_hard_TwoEXP` in `HornSROIQHard`) to establish
**Theorem 4** of Borgwardt et al. (`arXiv:2203.09361`, Section 5):
- `oneStepHornSROIQ_twoExpTime_complete`:
  `Cslib.Complexity.PolyTimeComplete @TwoEXP encEKABTask oneStepHornSROIQPlan`.

Also re-exports **Theorem 5** (`hornSROIQ_no_poly_compilation` from `HornSROIQHard`) and
**Corollary 1** (`hornSROIQ_iq_no_poly_datalogNeg_rewriting` from `HornSROIQCor`).
-/

public section

namespace Papers.arxiv_2203_09361

open Cslib.Complexity

/-- **Theorem 4** (`no-compilation.tex:25`):
The 1-step Horn-$\mathcal{SROIQ}$ eKAB planning problem `oneStepHornSROIQPlan` is
`2ExpTime`-complete under polynomial-time many-one reductions. -/
theorem oneStepHornSROIQ_twoExpTime_complete :
    PolyTimeComplete @TwoEXP encEKABTask oneStepHornSROIQPlan :=
  ⟨oneStepHornSROIQ_mem_TwoEXP, oneStepHornSROIQ_hard_TwoEXP⟩

end Papers.arxiv_2203_09361
