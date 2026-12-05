module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Ahmed Roman, Ilya
   Nemenman, "Low probability states, data statistics, and entropy estimation", arXiv:2207.00962
   (v1), https://arxiv.org/abs/2207.00962, DOI: https://doi.org/10.1103/PhysRevE.108.014101.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00962.OccupancyStats
public import Papers.arxiv_2207_00962.LikelihoodApprox
public import Papers.arxiv_2207_00962.EntropyApprox
public import Papers.arxiv_2207_00962.SourceErrata

/-!
# Low Probability States, Data Statistics, and Entropy Estimation (`arXiv:2207.00962v1`)

Root umbrella module for the Lean 4 formalization of Damián G. Hernández, Ahmed Roman, and Ilya
Nemenman, *"Low probability states, data statistics, and entropy estimation"* (`arXiv:2207.00962v1`,
Phys. Rev. E **108**, 014101, 2023).

## Submodules

- `Papers.arxiv-2207.00962.OccupancyStats`: empirical PMF, ML entropy $S_0$, occupancy
  thresholds $K_m$, total coincidences $\Delta = N - K_1$, dispersion statistics $Q_j$ and
  $Q_{\max}$, summation-by-parts identity, and phase-diagram bounds.
- `Papers.arxiv-2207.00962.LikelihoodApprox`: Pitman–Yor marginal log-likelihood, EPPF identity,
  coincidence decomposition, power-series and non-asymptotic remainder bounds, and $d \to 0^+$
  Dirichlet Process limit.
- `Papers.arxiv-2207.00962.EntropyApprox`: digamma/trigamma remainder estimates, coincidence
  expansion of $N(S_0 - \log N)$, exact and approximate Pitman–Yor posterior mean entropies,
  non-asymptotic approximation error bound, affine decomposition $\hat{S} = \delta S + b S_0$,
  and Dirichlet Process / long-tail limits.
- `Papers.arxiv-2207.00962.SourceErrata`: explicit counterexamples and verified repairs for the
  marginal evidence upper product limit and log-likelihood $(K_1 - 1)\log d$ omission.
-/

public section

namespace Papers.arxiv_2207_00962

end Papers.arxiv_2207_00962
