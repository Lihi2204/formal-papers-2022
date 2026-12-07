module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v2), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05455.DeltaAnalysis.Domain
public import Papers.arxiv_2202_05455.DeltaAnalysis.LambertAsymptotics
public import Papers.arxiv_2202_05455.DeltaAnalysis.SingularityExpansion
public import Papers.arxiv_2202_05455.DeltaAnalysis.Section4Limit

/-!
# Complex-Analytic $\Delta$-Domain Parameterization and Singularity Analysis

Umbrella re-exporting the complex-analytic $\Delta$-domain parameterization, Laplace/Euler–Maclaurin
Lambert asymptotics, singular expansions at $z = 1/5$, and Section 4 Mellin-pole verification
for `arXiv:2202.05455v2` (Section 4).
-/

@[expose] public section
