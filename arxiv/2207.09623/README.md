# On property-$(R_1)$ and relative Chebyshev centers in Banach spaces-II

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Syamantak Das and Tanmoy Paul, *On property-$(R_1)$ and relative Chebyshev centers in Banach spaces-II* (`arXiv:2207.09623v2`, *Quaestiones Mathematicae* 46(7), 2023).

## Source & Attribution

- **Title**: *On property-$(R_1)$ and relative Chebyshev centers in Banach spaces-II*
- **Author(s)**: Syamantak Das, Tanmoy Paul
- **Copyright**: Copyright © 2022 Syamantak Das, Tanmoy Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09623 (`arXiv:2207.09623v2`); DOI: https://doi.org/10.2989/16073606.2023.2229557; *Quaestiones Mathematicae* 46(7) 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, and corollary in the abstract and Sections 1–5 of `arXiv:2207.09623v2` is formalized in `namespace Papers.arxiv_2207_09623` with zero `sorry`s, solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The $L_1$-predual results in Sections 2 and 4 (`CompactAndLindenstrauss.lean` and `ContinuousFunctions.lean`) build on Lindenstrauss's $L_1$-predual characterization (`PaperLib.Analysis.Normed.L1Predual.lindenstrauss_isL1Predual_tfae`), which is proved under standard Lean axioms in `PaperLib`.

## Formalization Notes

- **Theorem 1.4 (`\label{t01}`, `main.tex:154-161`, `arXiv:2207.09623v2`) — invariance hypotheses on $\mathcal{F}$ (Case 1, repaired):**
  - **Discrepancy**: Theorem 1.4 states that for any Banach space $X$, any closed linear subspace $V \le X$, and any subfamily $\mathcal{F} \subseteq \mathcal{B}(X)$, the following are equivalent:
    (a) $(X, V, \mathcal{F})$ exhibits strong property-$(R_1)$;
    (b) $(X, V, \mathcal{F})$ exhibits property-$(R_1)$ and $\mathrm{Cent}_{B_V}(F) \neq \emptyset$ for all $F \in \mathcal{F}$;
    (c) $r(v, F) = \mathrm{rad}_V(F) + \|v - z\|$ for some $z \in \mathrm{Cent}_V(F)$, for all $v \in V$ and $F \in \mathcal{F}$.
    Without invariance hypotheses on $\mathcal{F}$, the implication `(b) → (a)` (and `(b) → (c)`) does not hold in general. Specifically, using James's non-proximinal hyperplane $C = \ker(\varphi) \cap B_{c_0}$ in $c_0$ (`NormedSpace.dyadicFunctional` in `PaperLib.Analysis.Normed.BestApproximation`), equip $X = c_0 \times \mathbb{R}$ (`DyadicLiftSpace`) with the norm $\|(v, t)\| = |t| + d(v, |t| C)$, take the closed hyperplane $V = c_0 \times \{0\}$ (`dyadicLiftSubspace`), and set $\mathcal{F} = \{\{(0, 1)\}\}$ (`dyadicLiftFamily`). Then $(X, V, \mathcal{F})$ exhibits property-$(R_1)$ and $(X, B_V, \mathcal{F})$ exhibits the restricted center property (`rcp`), because $0 \in \mathrm{Cent}_{B_V}(\{(0, 1)\})$, yet $(X, V, \mathcal{F})$ fails strong property-$(R_1)$ at $v = (u_0, 0) \in V$ with $u_0 = \frac{1}{2} e_0$, $r_1 = \frac{1}{4}$, and $r_2 = 1$, because $d(u_0, C) = \frac{1}{4}$ is not attained on $C$.
  - **Counterexample**: Formalized under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2207_09623.theorem_1_4_counterexample` (`ErrataCounterexamples.lean`).
  - **Sharp repair & non-vacuity**: Adding the hypotheses that $\mathcal{F}$ is closed under translation by $V$ (`∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ`) and positive scalar multiplication (`∀ F ∈ ℱ, ∀ c : ℝ, 0 < c → (fun x ↦ c • x) '' F ∈ ℱ`) makes all three conditions equivalent (`Papers.arxiv_2207_09623.hasStrongPropertyR1_tfae` in `Defs.lean`). Joint satisfiability of all hypotheses and conclusions of the repaired theorem on a nontrivial proper subspace is witnessed by `Papers.arxiv_2207_09623.hasStrongPropertyR1_tfae_nonvacuity` (`ErrataCounterexamples.lean`). All downstream applications in Sections 2–5 apply to invariant families ($\mathcal{F}(X)$, $\mathcal{K}(X)$, $\mathcal{B}(X)$).
- **Reduction to $v = 0$ (`main.tex:162`):** The characterizations `hasPropertyR1_iff_zero`, `hasPropertyR1_iff_infDist_zero`, `hasStrongPropertyR1_iff_zero`, and `hasStrongPropertyR1_iff_exists_center_zero` (`Defs.lean`) explicitly record the $V$-translation invariance hypothesis on $\mathcal{F}$ (`∀ F ∈ ℱ, ∀ v ∈ V, (fun x ↦ x - v) '' F ∈ ℱ`), which holds for all canonical families ($\mathcal{F}(X)$, $\mathcal{K}(X)$, $\mathcal{B}(X)$).
- **Proposition 2.13(d) (`\label{P3}`, `main.tex:364`):** `infDist_zero_relChebyshevCenter_withLpOne_prod` (`DirectSumsL1AndBidual.lean`) adds explicit nonemptiness guards `(relChebyshevCenter (Y₁ : Set X) F₁).Nonempty` and `(relChebyshevCenter (Y₂ : Set X) F₂).Nonempty` so that Mathlib's real-valued `Metric.infDist 0 ∅ = 0` convention cannot produce a spurious equality when one summand has no Chebyshev center.

## Module Overview

All nine modules live under [`Papers/arxiv_2207_09623/`](Papers/arxiv_2207_09623/) in `namespace Papers.arxiv_2207_09623`:

- [`Defs.lean`](Papers/arxiv_2207_09623/Defs.lean): Relative Chebyshev radius (`chebyshevRadius`, `relChebyshevRadius`), relative Chebyshev centers (`relChebyshevCenter`, `approxRelChebyshevCenter`), ball-intersection sets (`ballIntersectionSet`), subset families $\mathcal{B}(X), \mathcal{C}(X), \mathcal{K}(X), \mathcal{F}(X)$, the restricted center property (`HasRestrictedCenterProperty`), property-$(R_1)$ (`HasPropertyR1`), strong property-$(R_1)$ (`HasStrongPropertyR1`), property-$(P_1)$ (`HasPropertyP1`), locally constrained subspaces (`IsLocallyConstrainedVia`), Section 1 characterizations (Theorems 1.2 and repaired Theorem 1.4), and $v = 0$ reductions (`hasPropertyR1_iff_zero`, `hasStrongPropertyR1_iff_zero`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2207_09623/ErrataCounterexamples.lean): Standard-Lean-axioms counterexample refuting the unhypothesized `(b) → (a)` implication of Theorem 1.4 via James's non-proximinal hyperplane in $c_0$ (`theorem_1_4_counterexample`) and joint non-vacuity witness for the repaired Theorem 1.4 (`hasStrongPropertyR1_tfae_nonvacuity`).
- [`CompactAndLindenstrauss.lean`](Papers/arxiv_2207_09623/CompactAndLindenstrauss.lean): Extension from finite to compact subsets (Theorems 2.1–2.2 and Corollary 2.3), implication from property-$(R_1)$ to property-$(P_1)$ (`HasPropertyR1.hasPropertyP1`), $n$-ball intersection and unit-ball results in $L_1$-predual (Lindenstrauss) spaces for both $\mathcal{F}(X)$ and $\mathcal{K}(X)$ (Abstract, Theorems 2.5–2.8, Remark 2.7), and property-$(P_1)$ on closed unit balls of subspaces with strong property-$(R_1)$ (Theorem 2.9).
- [`DirectSumsSup.lean`](Papers/arxiv_2207_09623/DirectSumsSup.lean): Stability of property-$(R_1)$ and strong property-$(R_1)$ under $c_0$-direct sums (`C0DirectSum`) and $\ell_\infty$-direct sums (`lp`, `PiLp`) (Theorems 2.10–2.11 and finite $\ell_\infty(m)$ companion for Remark 2.12).
- [`C0ProximinalDecomp.lean`](Papers/arxiv_2207_09623/C0ProximinalDecomp.lean): Structural decomposition $Y = F \oplus_\infty Z$ of any finite-codimensional proximinal subspace $Y \le c_0$ (`finiteCodim_isProximinal_c0_decomposition`) and transfer of property-$(R_1)$ and strong property-$(R_1)$ between $(c_0, Y)$, $(\ell_\infty(n), F)$, and $(\ell_\infty, Y)$ (Remark 2.12).
- [`DirectSumsL1AndBidual.lean`](Papers/arxiv_2207_09623/DirectSumsL1AndBidual.lean): Additivity of Chebyshev radii and centers on $\ell_1$-sums (`WithLp 1`, `PiLp 1`, `lp`) (Proposition 2.13, Theorems 2.14–2.15) and bidual descent via the principle of local reflexivity (Theorem 2.16).
- [`LpInftyExamples.lean`](Papers/arxiv_2207_09623/LpInftyExamples.lean): Strong property-$(R_1)$ for $\mathrm{span}\{(1, 1)\}$ and $\mathrm{span}\{(1, -1)\}$ in $\ell_\infty(2)$, the Botelho–Rao representation of bi-contractive projections on $\ell_\infty$, and strong property-$(R_1)$ for ranges of bi-contractive projections and $\mathrm{span}\{(1, 1, \dots)\}$ in $\ell_\infty$ over both $\mathcal{F}(\ell_\infty)$ and $\mathcal{K}(\ell_\infty)$ (Propositions 3.1–3.2 and Theorems 3.3–3.4).
- [`ContinuousFunctions.lean`](Papers/arxiv_2207_09623/ContinuousFunctions.lean): Partition-of-unity approximations in $C(K, X)$ (Propositions 4.2–4.3), equivalence of property-$(R_1)$ for $(X, Y, \mathcal{F}(X))$ and $(C(K, X), C(K, Y), \mathcal{F}(C(K, X)))$ (Theorems 4.1 and 4.4), Bochner $L_1(\mu, X)$ descent (`hasPropertyR1_of_l1_bochner`, `hasPropertyR1_of_l1_bochner_sigmaFinite`), and strong property-$(R_1)$ for pullback subspaces $\psi^* C(S, E)$ and their basepoint kernels in $C(K, E)$ when $E$ is a real Lindenstrauss space (Theorem 4.5 and Corollary 4.6).
- [`LocallyConstrained.lean`](Papers/arxiv_2207_09623/LocallyConstrained.lean): Inheritance of `rcp`, property-$(R_1)$, and strong property-$(R_1)$ for locally constrained subspaces (Remark 5.2, Theorems 5.3–5.4), bidual heredity for pointwise constrained subspaces (Theorem 5.5), and a non-trivial concrete witness (`exists_nontrivial_locallyConstrained_and_strongPropertyR1`).

## Source Correspondence

| Source Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Abstract ($\mathcal{K}(X)$ in Lindenstrauss spaces, `main.tex:84`) | `IsL1Predual.hasRestrictedCenterProperty_closedBall_compactSets`, `IsL1Predual.hasPropertyP1_closedBall_compactSets`, `IsL1Predual.hasPropertyR1_closedBall_compactSets`, `IsL1Predual.hausdorffDist_relChebyshevCenter_closedBall_compactSets_le`, `IsL1Predual.hasStrongPropertyR1_closedBall_compactSets` | `CompactAndLindenstrauss.lean` |
| Section 1.1 Notation (`main.tex:98-115`) | `chebyshevRadius`, `relChebyshevRadius`, `relChebyshevCenter`, `approxRelChebyshevCenter`, `ballIntersectionSet`, `HasRestrictedCenterProperty` | `Defs.lean` |
| Definition 1.1 (`D2`, `main.tex:122-131`) | `HasPropertyR1`, `hasPropertyR1_iff_strict` | `Defs.lean` |
| Theorem 1.2 (`main.tex:138-141`) | `hasPropertyR1_iff_infDist` | `Defs.lean` |
| Definition 1.3 (`D3`, `main.tex:145-150`) | `HasStrongPropertyR1` | `Defs.lean` |
| Theorem 1.4 (`t01`, `main.tex:154-161`) & erratum | `hasStrongPropertyR1_iff_exists_center`, `hasStrongPropertyR1_tfae`; `theorem_1_4_counterexample`, `hasStrongPropertyR1_tfae_nonvacuity` | `Defs.lean`, `ErrataCounterexamples.lean` |
| Reduction to $v = 0$ (`main.tex:162`) | `hasPropertyR1_iff_zero`, `hasPropertyR1_iff_infDist_zero`, `hasStrongPropertyR1_iff_zero`, `hasStrongPropertyR1_iff_exists_center_zero` | `Defs.lean` |
| Theorem 2.1 (`T16`, `main.tex:181-183`) | `hasPropertyR1_compactSets_of_finiteSets` | `CompactAndLindenstrauss.lean` |
| Theorem 2.2 (`T11`, `main.tex:187-189`) | `hasStrongPropertyR1_compactSets_of_weakTopology` | `CompactAndLindenstrauss.lean` |
| Corollary 2.3 (`C13`, `main.tex:214-216`) | `hasStrongPropertyR1_compactSets_dual`, `hasStrongPropertyR1_compactSets_reflexive` | `CompactAndLindenstrauss.lean` |
| Definition 2.4 & $(R_1) \implies (P_1)$ (`main.tex:219-223`) | `HasPropertyP1`, `HasPropertyR1.hasPropertyP1` | `Defs.lean`, `CompactAndLindenstrauss.lean` |
| Theorem 2.5 (`T1`, `main.tex:226-228`) | `IsL1Predual.hasRestrictedCenterProperty_closedBall` | `CompactAndLindenstrauss.lean` |
| Theorem 2.6 (`T2`, `main.tex:239-241`) | `IsL1Predual.hasPropertyP1_closedBall` | `CompactAndLindenstrauss.lean` |
| Remark 2.7 (`main.tex:250-255`) | `IsL1Predual.hasPropertyR1_closedBall`, `IsL1Predual.hausdorffDist_relChebyshevCenter_closedBall_le` | `CompactAndLindenstrauss.lean` |
| Theorem 2.8 (`T12`, `main.tex:257-259`) | `IsL1Predual.hasStrongPropertyR1_closedBall` | `CompactAndLindenstrauss.lean` |
| Theorem 2.9 (`T1` L269, `main.tex:269-271`) | `HasStrongPropertyR1.hasPropertyP1_closedBall_of_subspace` | `CompactAndLindenstrauss.lean` |
| Theorem 2.10 (`main.tex:316-318`) | `hasPropertyR1_c0DirectSum_iff`, `hasStrongPropertyR1_c0DirectSum_iff` | `DirectSumsSup.lean` |
| Theorem 2.11 (`T5`, `main.tex:345-347`) | `hasPropertyR1_lpTop_iff`, `hasStrongPropertyR1_lpTop_iff`, `hasPropertyR1_lpTop_finiteSets_iff`, `hasStrongPropertyR1_lpTop_finiteSets_iff`, `hasPropertyR1_piLpTop_finiteSets_iff`, `hasStrongPropertyR1_piLpTop_finiteSets_iff` | `DirectSumsSup.lean` |
| Remark 2.12 (`main.tex:349-354`) | `c0ToLpTopLi`, `finiteCodim_isProximinal_c0_decomposition`, `hasPropertyR1_finiteCodim_isProximinal_c0_iff_piLpTop`, `hasStrongPropertyR1_finiteCodim_isProximinal_c0_iff_piLpTop`, `hasPropertyR1_finiteCodim_isProximinal_c0_iff_lpTop`, `hasStrongPropertyR1_finiteCodim_isProximinal_c0_iff_lpTop` | `C0ProximinalDecomp.lean` |
| Proposition 2.13 (`P3`, `main.tex:358-366`) | `chebyshevRadius_withLpOne_prod`, `relChebyshevRadius_withLpOne_prod`, `relChebyshevCenter_withLpOne_prod`, `infDist_zero_relChebyshevCenter_withLpOne_prod` | `DirectSumsL1AndBidual.lean` |
| Theorem 2.14 (`T8`, `main.tex:370-372`) | `hasPropertyR1_piLpOne_iff` | `DirectSumsL1AndBidual.lean` |
| Theorem 2.15 (`T7`, `main.tex:377-379`) | `hasPropertyR1_lpOne_iff` | `DirectSumsL1AndBidual.lean` |
| Theorem 2.16 (`main.tex:394-396`) | `hasPropertyR1_of_doubleAnnihilator` | `DirectSumsL1AndBidual.lean` |
| Propositions 3.1 (`p9`) & 3.2 (`p10`) | `hasStrongPropertyR1_diagSubspace2`, `hasStrongPropertyR1_antiDiagSubspace2` | `LpInftyExamples.lean` |
| Theorem 3.3 (`T9`, `main.tex:477-479, 558`) | `hasStrongPropertyR1_range_bicontractive_proj`, `hasStrongPropertyR1_range_bicontractive_proj_compactSets` | `LpInftyExamples.lean` |
| Theorem 3.4 (`T3`, `main.tex:483-485, 558`) | `hasStrongPropertyR1_constOneSubspace`, `hasStrongPropertyR1_constOneSubspace_compactSets` | `LpInftyExamples.lean` |
| Propositions 4.2 (`P1`) & 4.3 (`P2`) | `prop_4_2`, `prop_4_3` | `ContinuousFunctions.lean` |
| Theorems 4.1 (`T4`) & 4.4 (`T10`) | `hasPropertyR1_continuousMapSubspace`, `hasPropertyR1_of_continuousMapSubspace`, `hasPropertyR1_continuousMapSubspace_iff` | `ContinuousFunctions.lean` |
| Section 4 Bochner $L_1(\mu, X)$ remark (`main.tex:617`) | `l1Subspace`, `hasPropertyR1_of_l1_bochner`, `hasPropertyR1_of_l1_bochner_sigmaFinite` | `ContinuousFunctions.lean` |
| Theorem 4.5 (`1`) & Corollary 4.6 | `hasStrongPropertyR1_pullbackSubspace`, `hasStrongPropertyR1_pullbackKerSubspace` | `ContinuousFunctions.lean` |
| Definition 5.1 (`D51`) & Remark 5.2 | `IsLocallyConstrainedVia`, `isLocallyConstrainedVia_def`, `IsLocallyConstrainedVia.of_contractive_proj` | `Defs.lean`, `LocallyConstrained.lean` |
| Theorem 5.3 (`main.tex:680-682`) | `IsLocallyConstrainedVia.hasRestrictedCenterProperty`, `IsLocallyConstrainedVia.hasRestrictedCenterProperty_closedBall` | `LocallyConstrained.lean` |
| Theorem 5.4 (`L1`, `main.tex:698-700`) | `IsLocallyConstrainedVia.hasPropertyR1`, `IsLocallyConstrainedVia.hasStrongPropertyR1` | `LocallyConstrained.lean` |
| Theorem 5.5 (`T6`, `main.tex:704-706`) | `hasPropertyR1_doubleDual_of_pointwiseConstrained` | `LocallyConstrained.lean` |
