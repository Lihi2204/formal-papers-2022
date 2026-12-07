# The $\kappa$-Core and the $\kappa$-Balancedness of TU Games (`arXiv:2211.05843v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"The $\kappa$-core and the $\kappa$-balancedness of TU games"* by David
Bartl and Miklós Pintér (`arXiv:2211.05843v1`).

## Formalization Notes

The notes below record two minor statement discrepancies in Section 3 of `arXiv:2211.05843v1`
(David Bartl and Miklós Pintér, *"The $\kappa$-core and the $\kappa$-balancedness of TU games"*),
each verified by a compiling counterexample on the paper's standing domain.

### 1. Definition 4 (, `main.tex` line 239) vs. Boundedness of $\mathrm{ba}^\kappa(\mathcal{A})$ (`main.tex` line 244)

- **Source (`arXiv:2211.05843v1`, `main.tex` lines 238–244)**: Definition 4 defines a set function
  $\mu \colon \mathcal{A} \to \mathbb{R}$ on a chargeable space $(N, \mathcal{A})$ to be
  *$\kappa$-additive* if it is additive and $\kappa$-continuous, and writes: *"Let
  $\mathrm{ba}^\kappa(\mathcal{A})$ denote the set of $\kappa$-additive set functions over
  $\mathcal{A}$."* Immediately afterward (line 244), the text observes: *"Note that
  $\mathrm{ba}^\kappa(\mathcal{A})$ is a linear subspace of $\mathrm{ba}(\mathcal{A})$"*, matching
  lines 148, 163, 402, 432, and 1199, where $\mathrm{ba}^\kappa(\mathcal{A})$ denotes the space of
  *bounded* $\kappa$-additive set functions on $\mathcal{A}$ (with
  $\mathrm{ba}^{\aleph_0}(\mathcal{A}) = \mathrm{ca}(\mathcal{A})$).
- **Discrepancy and compiling counterexample**: On any $\sigma$-field $\mathcal{A}$, every
  $\kappa$-additive ($\kappa \ge \aleph_0$) real-valued set function is automatically bounded
  (`Papers.arxiv_2211_05843.IsKappaAdditive.isBoundedSetFun_of_iUnion_mem` in
  `KappaAdditive.lean`). On a general field of sets $(N, \mathcal{A})$, however, finite additivity
  and $\kappa$-continuity do not imply boundedness: on the algebra of clopen subsets
  `cantorClopenAlgebra` of the compact Cantor space `ℕ → Bool` (which is nonempty and forms a field
  of sets via `isSetAlgebra_cantorClopenAlgebra`), the signed point-count charge
  `cantorUnboundedCharge` in `KappaExamples.lean` is finitely additive and $\kappa$-continuous for
  every cardinal $\kappa$ (`isKappaAdditive_cantorUnboundedCharge`), yet unbounded
  (`not_isBoundedSetFun_cantorUnboundedCharge`).
- **Resolution in Lean**: `Papers.arxiv_2211_05843.IsKappaAdditive` formalizes Definition 4
  verbatim (finitely additive and $\kappa$-continuous), while
  `Papers.arxiv_2211_05843.kappaAdditiveSubmodule` models
  $\mathrm{ba}^\kappa(\mathcal{A}) \le \mathrm{ba}(\mathcal{A})$ as the subspace of bounded
  $\kappa$-additive set functions used in Lemma 8 and Sections 4–5.

### 2. Proposition 5, Second Bullet (`main.tex` line 253): Direction of Continuity at $\emptyset$

- **Source (`arXiv:2211.05843v1`, `main.tex` lines 246–259)**: The second bullet of Proposition 5
  states that an additive set function $\mu \colon \mathcal{A} \to \mathbb{R}$ is *"$\kappa$-continuous
  if and only if it is lower $\kappa$-continuos at $\emptyset$"*.
- **Discrepancy and compiling counterexample**: By the definition on line 233, lower
  $\kappa$-continuity at $\emptyset$ tests monotone increasing $\kappa$-nets $(S_i)_{i \in I}$ with
  $\bigcup_{i \in I} S_i = \emptyset$; any such net satisfies $S_i = \emptyset$ for every $i \in I$,
  so lower $\kappa$-continuity at $\emptyset$ holds trivially for *every* set function
  (`Papers.arxiv_2211_05843.isLowerKappaContinuousAt_empty` in `KappaAdditive.lean`). On the
  finite-cofinite field of sets `finCofinAlgebra` on the nonempty set `ℕ`
  (`isSetAlgebra_finCofinAlgebra`), the $\{0, 1\}$-valued bounded finitely additive charge
  `finCofinZeroOneCharge` in `KappaExamples.lean` (`isAdditiveSetFun_finCofinZeroOneCharge`,
  `isBoundedSetFun_finCofinZeroOneCharge`) is lower $\kappa$-continuous at $\emptyset$
  (`isLowerKappaContinuousAt_empty_finCofinZeroOneCharge`), yet fails $\kappa$-continuity for every
  infinite cardinal $\kappa \ge \aleph_0$ (`not_isKappaContinuous_finCofinZeroOneCharge`).
- **Resolution in Lean**: Replacing *"lower $\kappa$-continuos at $\emptyset$"* with **upper
  $\kappa$-continuous at $\emptyset$** (continuity from above at $\emptyset$, or equivalently lower
  $\kappa$-continuous at $N$) yields the intended characterization, proved in
  `Papers.arxiv_2211_05843.IsAdditiveSetFun.isKappaContinuous_iff_isUpperKappaContinuousAt_empty`
  and `Papers.arxiv_2211_05843.IsAdditiveSetFun.isKappaContinuous_iff_isLowerKappaContinuousAt_univ`
  in `KappaAdditive.lean`.

## Source & Attribution

- **Title**: *The $\kappa$-core and the $\kappa$-balancedness of TU games*
- **Author(s)**: David Bartl, Miklós Pintér
- **Copyright**: Copyright © 2022 David Bartl, Miklós Pintér (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05843 (`arXiv:2211.05843v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the compiled LaTeX source `main.tex`
(`arXiv:2211.05843v1`, Sections 2–5, including Subsection 5.1) inside
`namespace Papers.arxiv_2211_05843`, exported by `Papers/arxiv_2211_05843.lean`.

- **Axiomatic foundation**: All theorems, propositions, lemmas, corollaries, examples, and remarks
  are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
  external megatheorems or unproved conjecture/preprint hypotheses.
- **Canonical carriers**: Fields of sets and generated field hulls use
  `MeasureTheory.IsSetAlgebra` and `MeasureTheory.generateSetAlgebra`; bounded real functions and
  simple set functions $\Lambda(\mathcal{A})$ use `lp (fun _ : N ↦ ℝ) ∞`; weak topologies of dual
  pairs $(Y, Y^*)$ use `WeakBilin`; finitely supported coalition weights
  $\mathbb{R}^{(\mathcal{A}')}$ and cones $\mathbb{R}_+^{(\mathcal{A}')}$,
  $\mathbb{R}_*^{(\mathcal{A}')}$, $K_v^+$, $K_v$ use `𝒜' →₀ ℝ` and `PointedCone ℝ`; and
  finite-player cone closedness uses finite cone duality from
  `TauCeti.Geometry.Convex.Cone.FiniteDuality`.
- **Statement discrepancies**: Two minor Section 3 statement discrepancies in `arXiv:2211.05843v1`
  (the boundedness of $\mathrm{ba}^\kappa(\mathcal{A})$ on general fields of sets vs. Definition 4,
  and upper vs. lower $\kappa$-continuity at $\emptyset$ in the second bullet of Proposition 5) are
  documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

| Module | Source section (`arXiv:2211.05843v1`) | Key formalized content |
|:--- |:--- |:--- |
| `Duality.lean` | Section 2 (Definitions 1–2, Proposition 3) | Dual pairs `(Y, Y*)` (`IsDualPair`, `toWeakDualPair`), infinite linear programs `(P_LP)` and `(D_LP)`, primal superconsistency and supervalue (`IsPrimalSuperconsistent`, `primalSupervalue`), directed-net characterizations, and Anderson–Nash strong supervalue duality (`isPrimalSuperconsistent_and_isFiniteSupervalue_iff`, `primalSupervalue_eq_coe_iff_dualValue_eq_coe`, `primalSupervalue_le_dualValue`). |
| `KappaAdditive.lean` | Section 3 (Definition 4, Proposition 5) | Upper/lower $\kappa$-continuity (`IsUpperKappaContinuousAt`, `IsLowerKappaContinuousAt`, `IsKappaContinuous`), $\kappa$-additivity (`IsKappaAdditive`), Proposition 5 (`isUpperKappaContinuous_iff_isLowerKappaContinuous`, `isKappaContinuous_iff_isUpperKappaContinuousAt_empty`, `isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun`), automatic boundedness on $\sigma$-fields (`IsKappaAdditive.isBoundedSetFun_of_iUnion_mem`), and subspaces $\mathrm{ca}(\mathcal{A})$ (`countablyAdditiveSubmodule`) and $\mathrm{ba}^\kappa(\mathcal{A})$ (`kappaAdditiveSubmodule`) of $\mathrm{ba}(\mathcal{A})$ (`BoundedCharge`). |
| `KappaExamples.lean` | Section 3 (Examples 6–7 & counterexamples) | Finite-cofinite and Cantor clopen counterexamples (`finCofinZeroOneCharge`, `cantorUnboundedCharge`), Lebesgue measure on $([0, 1], \mathcal{B}([0, 1]))$ belonging to $\mathrm{ba}^{\aleph_0}$ while failing $\kappa$-additivity for all $\kappa \ge \mathfrak{c} = 2^{\aleph_0}$ (`lebesgueUnitIntervalCharge`, `lebesgueUnitIntervalCharge_mem_kappaAdditiveSubmodule_aleph0`, `lebesgueUnitIntervalCharge_notMem_kappaAdditiveSubmodule_of_continuum_le`), and $\ell^1$-Dirac point-mass series $\Delta \subseteq \mathrm{ba}^\kappa(\mathcal{P}(X))$ with cardinality bound $\#\mathrm{ca}(\mathbb{N}, \mathcal{P}(\mathbb{N})) \le \#\Delta$ for $\aleph_0 \le \#X$ (`BoundedCharge.l1DiracSeries`, `l1DiracDeltaSet`, `l1DiracDeltaSet_subset_kappaAdditiveSubmodule`, `lift_card_countablyAdditiveSubmodule_nat_le_l1DiracDeltaSet`). |
| `SimpleFunctions.lean` | Section 3 (Lemma 8) | Simple set functions $\Lambda(\mathcal{A})$ (`SimpleSetFun`), variation norm (`BoundedCharge.variationNorm`), isometric isomorphism $(\Lambda(\mathcal{A}))^\star \cong \mathrm{ba}(\mathcal{A})$ (`BoundedCharge.toStrongDual`, `BoundedCharge.norm_toStrongDual_eq_variationNorm`), and the dual pair $(\Lambda(\mathcal{A}), \mathrm{ba}^\kappa(\mathcal{A}))$ (`separatingLeft_kappaDualSubmodule`). |
| `CoreDefs.lean` | Section 4 (Subsections 4.1–4.2; Definitions 9–14, Remark 15) | TU games with and without restricted cooperation (`TUGame`, `WithoutRestrictedCooperation`, `WithRestrictedCooperation`), $\mathrm{ba}$-core, $\mathrm{ca}$-core, $\kappa$-core, and ordinary core (`baCore`, `caCore`, `kappaCore`, `ordinaryCore`), Schmeidler and ordinary balancedness (`IsSchmeidlerBalanced`, `IsOrdinarilyBalanced`), cones $K_v^+$ (`posGameCone`) and $K_v$ (`gameCone`), Schmeidler $\kappa$-balancedness (`IsSchmeidlerKappaBalanced`), $\kappa$-balancedness (`IsKappaBalanced`), and primal LP supervalue reformulations (`isSchmeidlerKappaBalanced_iff_primalSupervalue_le`, `isKappaBalanced_iff_primalSupervalue_le`). |
| `BalancednessLemma.lean` | Subsection 4.2 (Lemma 16) | Net characterizations of $K_v^+$ and $K_v$, bounded-below grand-coalition weight nets (`boundedBelowGrandNetFiber`), and equality of Schmeidler's $\kappa$-net supremum with the bounded-below grand-coalition $\kappa$-net supremum (`TUGame.sSup_schmeidlerKappaNetFiber_le_iff_sSup_boundedBelowGrandNetFiber_le`). |
| `MainTheorem.lean` | Section 5 & Section 4 finite-player notes (Theorem 17, Corollary 18) | Dual LP feasibility and value identification with `v.kappaCore κ`, the generalized Bondareva–Shapley theorem (`TUGame.nonempty_kappaCore_iff_isKappaBalanced` and `TUGame.nonempty_caCore_iff_isKappaBalanced_aleph0`), finite-player core equivalence via field-hull atoms (`ordinaryCoreEquivKappaCore`), weak closedness of $K_v$ and $K_v^+$ on finite player sets (`isClosed_gameCone_of_finite`, `isClosed_posGameCone_of_finite`), and the classical Bondareva–Shapley theorem (`TUGame.bondareva_shapley`). |
| `SigmaAdditiveCase.lean` | Subsection 5.1 (Example 19, Remark 20) | The $\{0, 1\}$-valued game `coOneGame` on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ with empty $\mathrm{ca}$-core (`caCore_coOneGame_eq_empty`) that is Schmeidler $\kappa$-balanced for every $\kappa$ (`isSchmeidlerKappaBalanced_coOneGame`), the explicit unbounded-below weight sequence refuting $\aleph_0$-balancedness (`coOneUnboundedWeightSeq`, `not_isKappaBalanced_aleph0_coOneGame`), and the general divergence criterion $\liminf_i \lambda_N^{(i)} = -\infty$ (`TUGame.liminf_grandCoalition_eq_bot_of_gt_grandValue`). |
| `SigmaBalancedness.lean` | Subsection 5.1 (Remark 21) | Countably supported balancing weights (`IsCountablySupportedNonneg`), extended real series (`sigmaExtendedSum`) and Riemann rearrangement for conditionally convergent series (`sigmaExtendedSum_eq_top_of_conditionallyConvergent`), pointwise vs. weak $\sigma(\Lambda(\mathcal{A}), \mathrm{ca}(\mathcal{A}))$ convergence (`tendsto_coalitionalLinearMap_finset_iff_forall_tendsto`, `hasSum_indicator_iff_tendsto_coalitionalLinearMap`), Schmeidler $\sigma$-balancedness (`TUGame.IsSigmaSchmeidlerBalanced`), the implication from Schmeidler $\aleph_0$-balancedness (`TUGame.IsSchmeidlerKappaBalanced.isSigmaSchmeidlerBalanced`), and verification on `coOneGame` (`isSigmaSchmeidlerBalanced_coOneGame`). |
