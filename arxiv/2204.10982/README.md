# Continuity and Additivity Properties of Information Decompositions (`arXiv:2204.10982v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Continuity and Additivity Properties of Information Decompositions* by
Johannes Rauh, Pradeep Kr. Banerjee, Eckehard Olbrich, Guido Montúfar, and Jürgen Jost
(`arXiv:2204.10982v2`, published in *International Journal of Approximate Reasoning*, 2023).
All declarations reside in `namespace Papers.arxiv_2204_10982` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records statement discrepancies and proof notes encountered while formalizing
`CAD-PID.tex` (`arXiv:2204.10982v2`, Johannes Rauh, Pradeep Kr.
Banerjee, Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, *"Continuity and Additivity
Properties of Information Decompositions"*). All amended statements and finite-alphabet
counterexamples are verified under standard Lean axioms in `namespace Papers.arxiv_2204_10982`.

---

### 1. Omitted Crossing Hypothesis in Lemma 11

- **Source location**: `CAD-PID.tex`, Section 4, Lemma 11 (lines 606–611):
  > *As a consequence:*
  > **Lemma 11.** *If $\delta$ is subadditive, then $UI_\delta$ is subadditive, $SI_\delta$ is superadditive, but neither is additive.*
- **Mathematical note**: Lemma 11 is stated immediately after Lemma 10
  (Section 4, lines 579–585) as a direct consequence of applying Lemma 10 to
  $$SI_\delta(S; Z, Y) = \min\big\{I(S; Y) - \delta(S; Y \setminus Z),\; I(S; Z) - \delta(S; Z \setminus Y)\big\}.$$
  Part 1 of Lemma 10 unconditionally yields superadditivity of $SI_\delta$ (`sIConstr_superadditive`),
  superadditivity of $CI_\delta$ (`cIConstr_superadditive`), and subadditivity of $UI_\delta$
  (`uiConstrY_subadditive`, `uiConstrZ_subadditive`). However, Part 2 of Lemma 10 requires the
  crossing hypothesis that the two arguments $I_1 = I(S; Y) - \delta(S; Y \setminus Z)$ and
  $I_2 = I(S; Z) - \delta(S; Z \setminus Y)$ reverse order across some pair of distributions
  $P_1, P_2$. Without that crossing condition, $UI_\delta$ and $SI_\delta$ can be strictly
  additive even for non-zero functions $\delta$ satisfying all assumptions of Lemma 1
  ($0 \le \delta(S; Y \setminus Z) \le \min\{I(S; Y), I(S; Y \mid Z)\}$):
  1. Taking $\delta(S; Y \setminus Z) = UI_{\mathrm{BROJA}}(S; Y \setminus Z)$ (which is
     non-negative, bounded by $\min\{I(S; Y), I(S; Y \mid Z)\}$, strictly positive on full-support
     binary distributions, and additive — hence subadditive — by Lemma 9), unique-information
     consistency (Eq. (2)) makes the two arguments inside $\min$ identical, so
     $UI_\delta = UI_{\mathrm{BROJA}}$ and $SI_\delta = SI_{\mathrm{BROJA}}$ are additive.
  2. Even if one additionally requires $\delta$ to violate the consistency condition
     (Eq. (2), as motivated in the prose introducing Lemma 1 on line 291), the
     asymmetric pair $\delta_Y = UI_{\mathrm{BROJA}}(S; Y \setminus Z)$, $\delta_Z = 0$ is
     non-negative, satisfies Lemma 1's upper bounds, is subadditive, and violates consistency on
     full-support binary distributions whenever $UI_{\mathrm{BROJA}}(S; Z \setminus Y) > 0$, yet
     consistency of $UI_{\mathrm{BROJA}}$ together with $UI_{\mathrm{BROJA}}(S; Z \setminus Y) \ge 0$
     forces $\delta_Z + I(S; Y) - I(S; Z) \le \delta_Y$ everywhere, so the UI construction again
     recovers the strictly additive decomposition $I_{\mathrm{BROJA}}$.
- **Formalization**:
  - Unconditional subadditivity/superadditivity: `uiConstrY_subadditive`, `uiConstrZ_subadditive`,
    `sIConstr_superadditive`, `cIConstr_superadditive` (`Additivity.lean`).
  - Repaired non-additivity with the Lemma 10(2) crossing hypothesis:
    `not_isTripleAdditive_uiConstr_of_crossing` (`Additivity.lean`).
  - Counterexamples to unconditioned non-additivity (both symmetric and inconsistent):
    `exists_subadditive_delta_uiConstr_additive` and
    `exists_inconsistent_subadditive_delta_uiConstr_additive` (`ErrataCounterexamples.lean`).

---

### 2. Reversed Inequality Direction for $SI_{\mathrm{dep}}$ in Theorem 12

- **Source location**: `CAD-PID.tex`, Section 4, lines 571–573 and Theorem 12 (lines 612–618):
  > **Theorem 12.** *The shared information measures $SI_{\min}$, $SI_{\mathrm{MMI}}$, $SI_{\mathrm{red}}$, $SI_{\mathrm{dep}}$, and $SI_{\mathrm{IG}}$ are superadditive, but not additive.*
  > *Proof.* For $I_{\mathrm{MMI}}$, the claim follows directly from Lemma 10. The same is true for $I_{\mathrm{dep}}$, since $I_{P_{Y-S-Z}}(S; Y \mid Z)$ and $I_{P_\Delta}(S; Y \mid Z)$ are additive ...
- **Mathematical note**: In Section 2 ($I_{\mathrm{dep}}$, lines 217–220), $I_{\mathrm{dep}}$ is
  defined via its *unique* information rather than its shared information:
  $$UI_{\mathrm{dep}}(S; Y \setminus Z) = \min\big\{I_{P_{Y-S-Z}}(S; Y \mid Z),\; I_{P_\Delta}(S; Y \mid Z)\big\}, \qquad SI_{\mathrm{dep}}(S; Y, Z) = I(S; Y) - UI_{\mathrm{dep}}(S; Y \setminus Z).$$
  As noted in the proof on line 618, both $I_{P_{Y-S-Z}}(S; Y \mid Z)$ and $I_{P_\Delta}(S; Y \mid Z)$
  are additive (`isTripleAdditive_cmiSYZ_condIndepTriple`, `isTripleAdditive_cmiSYZ_pDelta`).
  Applying Lemma 10 to their pointwise minimum therefore makes **$UI_{\mathrm{dep}}$ superadditive**
  (and not additive when the two CMI functionals cross), which by additivity of $I(S; Y)$ makes
  **$SI_{\mathrm{dep}}$ and $CI_{\mathrm{dep}}$ subadditive** rather than superadditive:
  $$SI_{\mathrm{dep}}(P_1 \otimes P_2) \le SI_{\mathrm{dep}}(P_1) + SI_{\mathrm{dep}}(P_2),$$
  with strict inequality whenever $I_{P_{Y-S-Z}}(S; Y \mid Z)$ and $I_{P_\Delta}(S; Y \mid Z)$
  cross between $P_1$ and $P_2$. By continuity of $SI_{\mathrm{dep}}$ (`continuous_sIDep`), strict
  subadditivity persists even on full-support binary distributions. (Additivity of $I_{\mathrm{dep}}$
  on i.i.d. pairs, noted on line 577, continues to hold.)
- **Minor proof-formula note on $I_{\mathrm{IG}}$ (lines 644–649)**: In the $I_{\mathrm{IG}}$
  paragraph of the proof of Theorem 12, lines 645–648 write $SI(S_1 S_2; Y_1 Y_2, Z_1 Z_2) =
  \min_{t \in \mathbb{R}} D(P \Vert P^{(t)})$. By Section 2 ($I_{\mathrm{IG}}$, line 282),
  $\min_{t \in \mathbb{R}} D(P \Vert P^{(t)}) = D(P \Vert P^*)$ is the *complementary* information
  $CI_{\mathrm{IG}}(S; Y, Z)$ rather than $SI_{\mathrm{IG}}(S; Y, Z)$. Because the co-information
  $I(S; Y) - I(S; Y \mid Z) = SI_{\mathrm{IG}}(S; Y, Z) - CI_{\mathrm{IG}}(S; Y, Z)$ is additive on
  independent products, superadditivity (and non-additivity when the unique minimizers $t_1^* \ne
  t_2^*$ differ) of $CI_{\mathrm{IG}}$ immediately implies the stated superadditivity and
  non-additivity of $SI_{\mathrm{IG}}$ on full-support distributions.
- **Formalization**:
  - Sound Theorem 12 clauses for $SI_{\mathrm{MMI}}$, $SI_{\min}$, $SI_{\mathrm{red}}$, and
    full-support $SI_{\mathrm{IG}}$: `isTripleSuperadditive_sIMMI`, `not_isTripleAdditive_sIMMI`,
    `isTripleSuperadditive_sIMin`, `not_isTripleAdditive_sIMin`, `isTripleSuperadditive_sIRed`,
    `not_isTripleAdditive_sIRed`, `isTripleSuperadditiveOn_cIIG`, `isTripleSuperadditiveOn_sIIG`,
    `not_isTripleAdditiveOn_cIIG`, `not_isTripleAdditiveOn_sIIG` (`Superadditivity.lean`).
  - True direction for $I_{\mathrm{dep}}$ (superadditivity of $UI_{\mathrm{dep}}$, subadditivity
    of $SI_{\mathrm{dep}}$ and $CI_{\mathrm{dep}}$, and i.i.d. additivity):
    `isTripleSuperadditive_uIYDep`, `isTripleSuperadditive_uIZDep`, `isTripleSubadditive_sIDep`,
    `isTripleSubadditive_cIDep`, `isTripleIIDAdditive_sIDep` (`Superadditivity.lean`).
  - Counterexamples disproving superadditivity and additivity of $SI_{\mathrm{dep}}$ (both on
    `Bool × Bool × Bool` with full-support marginals and on full-support triple distributions):
    `sIDep_tripleProd_lt_add_witness`, `not_isTripleSuperadditive_sIDep`,
    `not_isTripleSuperadditiveOn_isFullSupport_sIDep`, `not_isTripleAdditive_sIDep`,
    `not_isTripleAdditiveOn_isFullSupport_sIDep` (`ErrataCounterexamples.lean`).

---

### 3. Deterministic-Pushforward Presentation in the Proof of Theorem 13

- **Source location**: `CAD-PID.tex`, Section 4, proof of Theorem 13 (lines 717–748):
  > *To prove subadditivity for $I_*$, we claim that for all random variables $S, Y, Z$ there exist random variables $S' = f_S(S, Y, Z)$, $Y' = f_Y(S, Y, Z)$, $Z' = f_Z(S, Y, Z)$ with $P(S, Y) = P(S', Y')$, $P(S, Z) = P(S', Z')$ and $I_*(S; Y, Z) = I_{\mathrm{GH}}(S'; Y', Z')$.*
- **Mathematical note**: **Theorem 13 itself holds unconditionally** for all three decompositions
  $I_\cap^\wedge$, $I_\cap^{\mathrm{GH}}$, and $I_\cap^*$. Moreover, the Markov coupling
  $(S', Y', Z', Q')$ defined on lines 737–740 by
  $$P(S' Y' Z' Q' = s y z q) = P(S Q = s q)\, P(Y = y \mid S Q = s q)\, P(Z = z \mid S Q = s q)$$
  genuinely defines a joint distribution $P'$ on $\mathcal{S} \times \mathcal{Y} \times \mathcal{Z}$
  having the same $(S, Y)$ and $(S, Z)$ marginals as $P$ and satisfying
  $SI_\cap^*(P) = SI_\cap^{\mathrm{GH}}(P')$ (`exists_commonGH_same_marginals_of_commonStar`).
  However, $(S', Y', Z')$ cannot in general be realized as deterministic functions
  $f_S(S, Y, Z), f_Y(S, Y, Z), f_Z(S, Y, Z)$ of $(S, Y, Z)$ on the original probability space,
  because the Markov coupling $P'$ can have strictly larger support than $P$. For example, on
  $\mathcal{S} = \{0, 1\}$, $\mathcal{Y} = \{0, 1, 2\}$, $\mathcal{Z} = \{0, 1\}$, the distribution
  $P$ assigning mass $1/6$ to $(0, 0, 1)$ and $(1, 2, 0)$ and mass $2/6$ to $(0, 1, 0)$ and
  $(1, 1, 1)$ has full-support individual marginals, $SI_\cap^{\mathrm{GH}}(P) = 0 < SI_\cap^*(P)$,
  and every deterministic map $(f_S, f_Y, f_Z)$ whose pushforward $P'$ preserves the $(S, Y)$ and
  $(S, Z)$ marginals satisfies $P' = P$, so $SI_\cap^{\mathrm{GH}}(P') = 0 \ne SI_\cap^*(P)$.
  Subadditivity of $SI_\cap^*$ follows directly without deterministic functions either by applying
  the Markov coupling $P'_1 \otimes P'_2$ at the level of distributions or by marginalizing and
  conditioning the optimal stochastic channels $(\lambda, \lambda')$ on an optimal source realization
  $s_1^*$, analogously to the $I_\cap^{\mathrm{GH}}$ subadditivity argument on lines 689–713.
- **Formalization**:
  - Unconditional additivity of $I_\cap^\wedge$, $I_\cap^{\mathrm{GH}}$, and $I_\cap^*$, plus the
    distribution-level Griffith–Ho Markov coupling: `isTripleAdditive_sICapWedge`,
    `isTripleAdditive_sICapGH`, `isTripleAdditive_sICapStar` (and all $UI$/$CI$ components), and
    `exists_commonGH_same_marginals_of_commonStar` (`IcapAdditivity.lean`).
  - Counterexample to the deterministic-function presentation $(f_S, f_Y, f_Z)$:
    `sICapGH_lt_sICapStar_witness` and `not_exists_deterministic_gh_reduction`
    (`ErrataCounterexamples.lean`).

## Source & Attribution

- **Title**: *Continuity and Additivity Properties of Information Decompositions*
- **Author(s)**: Johannes Rauh, Pradeep Kr. Banerjee, Eckehard Olbrich, Guido Montúfar, Jürgen Jost
- **Copyright**: Copyright © 2022 Johannes Rauh, Pradeep Kr. Banerjee, Eckehard Olbrich, Guido Montúfar, Jürgen Jost (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10982 (`arXiv:2204.10982v2`); International Journal of Approximate Reasoning, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formal definitions, lemmas, examples, and theorems of
`arXiv:2204.10982v2` (Sections 1–4) on finite-alphabet probability mass functions
`PMF (S × Y × Z)` under standard Lean axioms, with zero additional axioms or conditional
hypotheses:

1. **Bivariate PID Framework (Section 1)**:
   - The Williams–Beer bivariate linear system Eq. (1) (`BivariatePID`,
     `IsBivariatePID`, `IsBivariatePIDOn`, `IsNonnegBivariatePID`) and unique-information
     consistency equation Eq. (2) (`IsConsistentUI`,
     `isBivariatePID_of_consistent_uI`).
2. **Proposed Information Decompositions (Section 2)**:
   - **$I_{\min}$**: specific information `specificInfoSY`, `specificInfoSZ`,
     and nonnegative PID `pidMin` (`isNonnegBivariatePID_min`).
   - **$I_{\mathrm{MMI}}$**: minimum mutual information `pidMMI`, PID
     validity (`isNonnegBivariatePID_mmi`), and universal upper bound
     $SI \le SI_{\mathrm{MMI}}$ (`sI_le_sIMMI_of_isNonnegBivariatePID`).
   - **$I_{\mathrm{red}}$** (Eq. (3)): convex-hull KL
     projection `projDivSYZ` (`exists_isMin_projDivSYZ`), directional redundancy `iSYZ` / `iSZY`,
     equivalence with the UI construction (`pidRed_eq_pidConstr`), and nonnegativity
     (`isNonnegBivariatePID_red`).
   - **$I_{\mathrm{BROJA}}$**: marginal-polytope CMI minimization on
     $\Delta_P$ (`deltaSet`, `uIYBROJA`, `exists_isMin_uIYBROJA`, `isConsistentUI_broja`,
     `isNonnegBivariatePID_broja`).
   - **$I_{\mathrm{dep}}$**: maximum-entropy couplings $P_{Y-S-Z}$
     (`condIndepTriple`, `entropy_le_entropy_condIndepTriple`) and $P_\Delta$ (`delta2Set`,
     `exists_unique_maxEntropy_delta2Set`, `pDelta`), consistency (`isConsistentUI_dep`), and
     nonnegativity (`isNonnegBivariatePID_dep`).
   - **Common-information decompositions $I_\cap^\wedge$, $I_\cap^{\mathrm{GH}}$, $I_\cap^*$**
     (Eqs. (4)–(6)):
     deterministic common randomness (`sICapWedge`), Griffith–Ho Markov common information
     (`sICapGH`), Kolchinsky channel-preorder common information (`sICapStar`), and the
     Kolchinsky hierarchy $SI_\cap^\wedge \le SI_\cap^{\mathrm{GH}} \le SI_\cap^*$
     (`sICap_hierarchy`).
   - **$I_{\mathrm{IG}}$**: Markov projections `markovSZY` / `markovSYZ`,
     exponential geodesic family $P^{(t)}$ (`igCurve`), existence and uniqueness of the geodesic
     KL projection $P^*$ (`exists_isMin_klDivReal_igCurve`, `igCurve_eq_of_isMin`, `pStarIG`),
     both Generalized Pythagorean Theorems (`pythagorean_ig_right`, `pythagorean_ig_left`), and
     full-support PID validity and nonnegativity (`isBivariatePIDOn_ig`,
     `cIIG_nonneg_of_isFullSupport`, `uIYIG_nonneg_of_isFullSupport`,
     `uIZIG_nonneg_of_isFullSupport`).
   - **Lemma 1 — The UI construction**: `uiConstrY`, `uiConstrZ`,
     `sIConstr`, `cIConstr`, nonnegative PID validity (`isNonnegBivariatePID_uiConstr`), and
     minimality among consistent unique-information functions (`uiConstr_minimal`).
3. **Continuity, Discontinuity, Asymptotic Continuity, and Non-Locking (Section 3)**:
   - Continuity of $I_{\min}$, $I_{\mathrm{MMI}}$, continuity preservation of the UI
     construction, polyhedral stability on $\Delta_P$ and continuity of $I_{\mathrm{BROJA}}$
     (`Continuity.lean`).
   - Hoffman polyhedral stability on $\Delta_2(P)$, continuity of $P_\Delta$ and $I_{\mathrm{dep}}$,
     and continuity of $I_{\mathrm{red}}$ on the open full-support locus (`DepContinuity.lean`).
   - **Lemma 2 & Example 3**: explicit
     parametric family `example3Dist` proving discontinuity of all four components of
     $I_{\mathrm{red}}$ (`not_continuous_sIRed`, `not_continuous_components_red`).
   - **Lemma 4 & Example 5** (Eq. (7)):
     constant-support parametric family `example5Dist` proving discontinuity of $SI_\cap^*$, and
     Gács–Körner family `gacsKornerFamily` proving discontinuity of all components of
     $I_\cap^\wedge$, $I_\cap^{\mathrm{GH}}$, and $I_\cap^*$ (`Discontinuity.lean`).
   - **Lemma 6**: Fannes–Audenaert–Csiszár asymptotic continuity of Shannon
     entropy (`abs_entropy_sub_le`), Alicki–Fannes–Winter-type asymptotic continuity of
     conditional mutual information (`abs_cmiSYZ_sub_le`), and asymptotic continuity of
     $UI_{\mathrm{BROJA}}$ (`uIYBROJA_asymptotic_continuous`, `uIZBROJA_asymptotic_continuous`).
   - **Lemma 7** (Eq. (9)): non-locking
     lower bound for $UI_{\mathrm{BROJA}}$ (`uIYBROJA_ge_dropSideInfo_sub_entropy`) and tightness
     (`exists_bool_locking_eq`), together with the conditional mutual information non-locking
     bound of Eq. (8) (`cmiSYZ_ge_dropSideInfo_sub_entropy`).
4. **Additivity and Superadditivity (Section 4)**:
   - **Definition 8**: $n$-variate additivity and superadditivity
     (`IsNInfoAdditive`, `IsNInfoSuperadditive`), bivariate triple additivity, superadditivity,
     subadditivity, and i.i.d.-pair additivity (`IsTripleAdditive`, `IsTripleSuperadditive`,
     `IsTripleSubadditive`, `IsTripleIIDAdditive`), and equivalence for $n = 3$
     (`isTripleAdditive_iff_isNInfoAdditive_three`).
   - **Lemma 9**: additivity of $I_{\mathrm{BROJA}}$ (`isTripleAdditive_uIYBROJA`,
     `isTripleAdditive_uIZBROJA`, `isTripleAdditive_sIBROJA`, `isTripleAdditive_cIBROJA`).
   - **Lemma 10**: superadditivity and crossing non-additivity
     of $\min\{I_1, I_2\}$ (`isNInfoSuperadditive_min`, `not_isNInfoAdditive_min_of_crossing`,
     `isTripleSuperadditive_min`, `not_isTripleAdditive_min_of_crossing`).
   - **Lemma 11**: subadditivity of $UI_\delta$,
     superadditivity of $SI_\delta$ and $CI_\delta$, i.i.d. additivity (`uiConstrY_iidAdditive`),
     and crossing non-additivity (`not_isTripleAdditive_uiConstr_of_crossing`; see `## Formalization Notes`
     Note 1 for the crossing hypothesis and counterexamples).
   - **Theorem 12**: superadditivity and non-additivity of
     $SI_{\min}$, $SI_{\mathrm{MMI}}$, $SI_{\mathrm{red}}$, and full-support $SI_{\mathrm{IG}}$,
     together with i.i.d. additivity of $I_{\mathrm{red}}$, $I_{\mathrm{MMI}}$, $I_{\mathrm{dep}}$,
     and full-support $I_{\mathrm{IG}}$, i.i.d. non-additivity of $I_{\min}$, and the reversed
     direction for $I_{\mathrm{dep}}$ where $UI_{\mathrm{dep}}$ is superadditive and
     $SI_{\mathrm{dep}}$ is subadditive (see `## Formalization Notes` Note 2 and `ErrataCounterexamples.lean`).
   - **Theorem 13**: additivity of all components
     of $I_\cap^\wedge$, $I_\cap^{\mathrm{GH}}$, and $I_\cap^*$ (`IcapAdditivity.lean`; see
     `## Formalization Notes` Note 3 regarding the auxiliary deterministic-function step in the $I_\cap^*$
     proof).

## Module Guide

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2204_10982.lean` | Root umbrella module re-exporting all 19 leaf modules |
| `Papers/arxiv_2204_10982/Defs.lean` | Finite-alphabet `PMF` probability calculus, $\ell_1$/TV metric, simplex compactness |
| `Papers/arxiv_2204_10982/InformationFunctionals.lean` | Shannon entropy, conditional entropy, mutual information, CMI, KL divergence |
| `Papers/arxiv_2204_10982/Framework.lean` | Bivariate PID linear system Eq. (1) and UI consistency Eq. (2) |
| `Papers/arxiv_2204_10982/MeasuresBasic.lean` | $I_{\min}$, $I_{\mathrm{MMI}}$, and Lemma 1 (the UI construction) |
| `Papers/arxiv_2204_10982/RedundantInfo.lean` | Harder–Salge–Polani $I_{\mathrm{red}}$ (Section 2, Eq. (3)) |
| `Papers/arxiv_2204_10982/BrojaAndDep.lean` | $I_{\mathrm{BROJA}}$ and $I_{\mathrm{dep}}$ (Section 2) |
| `Papers/arxiv_2204_10982/CommonInfoMeasures.lean` | $I_\cap^\wedge$ (Eq. (4)) and $I_\cap^{\mathrm{GH}}$ (Eq. (5)) |
| `Papers/arxiv_2204_10982/CommonInfoStar.lean` | Kolchinsky $I_\cap^*$ (Eq. (6)) and hierarchy $SI_\cap^\wedge \le SI_\cap^{\mathrm{GH}} \le SI_\cap^*$ |
| `Papers/arxiv_2204_10982/InfoGeometry.lean` | Exponential geodesic family $P^{(t)}$, $P^*$, and Generalized Pythagorean Theorems |
| `Papers/arxiv_2204_10982/IGDecomposition.lean` | Niu–Quinn full-support decomposition $I_{\mathrm{IG}}$ (Section 2) |
| `Papers/arxiv_2204_10982/Continuity.lean` | Continuity of $I_{\min}$, $I_{\mathrm{MMI}}$, UI construction, and $I_{\mathrm{BROJA}}$ |
| `Papers/arxiv_2204_10982/DepContinuity.lean` | Continuity of $I_{\mathrm{dep}}$ and full-support continuity of $I_{\mathrm{red}}$ |
| `Papers/arxiv_2204_10982/Discontinuity.lean` | Lemmas 2 & 4 and Examples 3 & 5: discontinuity of $I_{\mathrm{red}}$ and $I_\cap^{\wedge,\mathrm{GH},*}$ |
| `Papers/arxiv_2204_10982/AsymptoticContinuity.lean` | Lemma 6: asymptotic continuity of entropy, CMI, and $UI_{\mathrm{BROJA}}$ |
| `Papers/arxiv_2204_10982/Locking.lean` | Eq. (8) and Lemma 7 (Eq. (9)): CMI and $UI_{\mathrm{BROJA}}$ non-locking |
| `Papers/arxiv_2204_10982/Additivity.lean` | Definition 8 and Lemmas 9, 10, 11: additivity of $I_{\mathrm{BROJA}}$, min superadditivity, UI construction |
| `Papers/arxiv_2204_10982/Superadditivity.lean` | Theorem 12: superadditivity/subadditivity of $I_{\mathrm{MMI}}, I_{\min}, I_{\mathrm{red}}, I_{\mathrm{dep}}, I_{\mathrm{IG}}$ |
| `Papers/arxiv_2204_10982/IcapAdditivity.lean` | Theorem 13: additivity of $I_\cap^\wedge$, $I_\cap^{\mathrm{GH}}$, and $I_\cap^*$ |
| `Papers/arxiv_2204_10982/ErrataCounterexamples.lean` | Concrete finite-alphabet counterexamples for the Section 4 discrepancies in `## Formalization Notes` |
