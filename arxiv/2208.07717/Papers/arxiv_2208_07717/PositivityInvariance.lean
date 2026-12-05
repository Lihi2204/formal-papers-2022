module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud H. A. Saleh, Tarek M.
   Abed-Elhameed, "A new fractional model in Caputo sense for studying the dynamics of COVID-19
   spread in France", arXiv:2208.07717 (v1), https://arxiv.org/abs/2208.07717. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07717.Positivity
public import Papers.arxiv_2208_07717.BoundednessInvariance
public import Papers.arxiv_2208_07717.WellPosedness

/-!
# Positivity, Boundedness, and Positively Invariant Region of the SIHUR Model

Re-export umbrella for Section 3 (`\label{sec101}`–`\label{sec103}`, Lemma `\label{lem100}`,
Equations `\eqref{Epostive101}`, `\eqref{E106}`, `\eqref{E107}`) of Saleh and Abed-Elhameed,
*A new fractional model in Caputo sense for studying the dynamics of COVID-19 spread in France*
(`arXiv:2208.07717v1`):

- `Papers.«arxiv-2208.07717».Positivity`: total-population differential equation and upper
  inequality (`totalPop_sihurField`, `hasDerivAt_totalPop`, `deriv_totalPop_le`),
  integrating-factor and cooperative Metzler compartment non-negativity
  (`susceptible_nonneg_on_Icc`, `infected_hospitalized_icu_nonneg_on_Icc`,
  `recovered_nonneg_on_Icc`), and global strict positivity / orthant invariance
  (`totalPop_pos_and_mem_nonnegOrthant_of_pos`, `totalPop_pos_and_mem_nonnegOrthant`).
- `Papers.«arxiv-2208.07717».BoundednessInvariance`: exponential population upper bound
  (`totalPop_le_exp_bound`), asymptotic bound (`limsup_totalPop_le`), and positive invariance /
  global attractivity of the biologically feasible region $\Upsilon$
  (`mem_feasibleRegion_of_isSIHURSolution`, `eventually_totalPop_lt_of_isSIHURSolution`).
- `Papers.«arxiv-2208.07717».WellPosedness`: global existence and forward uniqueness on
  $[0, \infty)$ (`exists_isSIHURSolution`, `exists_isSIHURSolution_mem_feasibleRegion`,
  `eqOn_Ici_of_isSIHURSolution`).
-/
