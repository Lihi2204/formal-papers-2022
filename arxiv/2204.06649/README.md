# Pointed Gromov–Hausdorff Topological Stability for Non-Compact Metric Spaces (`arXiv:2204.06649v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological Stability for non-compact metric spaces*, `pGHstable1.tex`, 2022-04-13) completely inside `namespace Papers.arxiv_2204_06649`, proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Pointed Gromov-Hausdorff Topological Stability for non-compact metric spaces*
- **Author(s)**: Luis Eduardo Osorio Acevedo, Henry Mauricio Sánchez Sanabria
- **Copyright**: Copyright © 2022 Luis Eduardo Osorio Acevedo, Henry Mauricio Sánchez Sanabria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06649 (`arXiv:2204.06649v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope, Canonical Carriers & Comparison with Upstream APIs

- **Axiom footprint**: Every theorem in `Papers.arxiv_2204_06649` depends strictly on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: Metric, compact, and proper spaces use `MetricSpace`, `CompactSpace`, `ProperSpace`, `Metric.hausdorffDist`, `GromovHausdorff.ghDist`, `Flow`, `UnitAddCircle`, `EuclideanSpace ℝ (Fin 2)`, `Dynamics.EuclideanTorus 2`, `TauCeti.catMap`, `Dynamics.toralAuto`, `Dynamics.circleMulMap`, `Dynamics.IsTopologicallyConjugate`, `Dynamics.PositiveContinuousMap`, `Dynamics.HasTopologicalShadowing`, `Dynamics.IsTwoSidedExpansive`, `Dynamics.HasTwoSidedShadowing`, `Dynamics.IsPositivelyExpansive`, and `Dynamics.HasShadowingProperty` from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Distinctness from `PaperLib`'s `Metric.pointedGHDist`**: `PaperLib.Topology.MetricSpace.PointedGromovHausdorff` defines `Metric.pointedGHDist` via `PseudoMetricSpace (X ⊕ Y)` couplings and Borel-measurable `Metric.IsEpsIsometry` on closed balls, whereas `arXiv:2204.06649v1` defines open-ball `IsPointedGHApprox` and `pointedGHApproxDist` via `edistortionOn` and `epsTube` without measurability restrictions. Both definitions are compatible in spirit, and `Papers.arxiv_2204_06649` formalizes the exact open-ball approximation notions of the paper.
- **Figures & notes**: All four figures (`cherry1.pdf`, `Deformado2.pdf`, `DynamicX.pdf`, `DeformS1.pdf`) and the Section 4 closure GH distance Note (`pGHstable1.tex:1280`) are incorporated into the formalization in `CherryAndCircleExamples.lean`, `CatMapExample.lean`, `NeckStretchingExample.lean`, and `PinchedCircleExample.lean`.

## Statement Refinements & Refuted Literal Claims

Thirteen compiled statements or remarks in `arXiv:2204.06649v1` contain literal omissions or overstatements under the paper's stated hypotheses; full details, exact `pGHstable1.tex` line citations, counterexamples, and sharp repairs are documented in [Formalization Notes](#formalization-notes):

1. **Literal Definition 4.4 & Theorem 4.3 (`pGHstable1.tex:1158–1167`)**: `Papers.arxiv_2204_06649.doublingHomeomorph_literal_pGH_stability_counterexample` and `noncompact_proper_doublingHomeomorph_witness` refute `IsTopologicallyPointedGHStableLiteral` (quantified over proper `[ProperSpace Y]` and allowing either pointed `IsRelaxedPointedGHApprox` or unpointed `IsGHApprox`) on the non-compact proper hyperbolic linear system `(ℝ, 0, x ↦ 2x)`, even though it satisfies `IsCExpansive`, `Dynamics.HasTopologicalShadowing`, `Dynamics.IsTwoSidedExpansive`, and `Dynamics.HasTwoSidedShadowing`. Sharp repairs are proved in `TopologicalStability.lean` via variable-scale global admissibility (`IsCTopologicallyGHStable`, matching the proof at `pGHstable1.tex:1188–1197`) and bounded-diameter pointed perturbations (`IsBoundedDiamPointedGHStable`, covering bounded/compact targets).
2. **Additional Section 2–4 refinements**: missing properness in Proposition 2.1 (`pointedGHApproxDist_rat_real_counterexample`), radius loss `r - ε` vs. `r - 2ε` (`pointedGHApprox_ball_sub_eps_counterexample`), local boundedness and bounded-radius convergence in Lemma 2.2 (`lemma2_2_missing_local_boundedness_counterexample`, `lemma2_2_global_tendstoMapPointedGH_counterexample`), open-pair quantification in Definition 2.16 (`not_isLocallyIsometricLiteral_id_real`, `not_isLocallyHomeomorphicLiteral_id_real`), omitted continuity of `g` in Theorem 3.1(3) (`discontMidMap_zero_dist_not_conjugate`, while Theorem 2.1(3) holds verbatim under its stated continuity hypothesis), unguarded two-pointed `4ε`-inverse remark (`twoPointed_four_mul_symm_counterexample`), basepoint fixed-point compatibility `(f x = x ↔ g y = y)` in Section 3's `{0, n}` example & Theorem 3.1(2),(3),(6) (`pointedC0GHEDist_id_addOne_eq_top`, `pointedC0GHEDist_twoPointSwapMap_eq_top`), scale guard in Theorem 3.1(1) (`localC0Dist_truncatedAbsSubOne_eq_zero_and_pointedC0GHDist_pos`), Lipschitz constant dependence in Theorem 3.1(5) (`pointedC0GHDist_constant_two_lipschitz_counterexample`), strict vs. non-strict `𝒞(X)`-expansiveness in Definition 4.3(1) vs. Lemma 4.2 (`not_uniform_escape_of_isCExpansiveStrictWith_cantorPointedShift`), compactness in Remark 4.2 (`exists_proper_hasTopologicalShadowing_not_hasTwoSidedShadowing`), and Example 2–3 hypotheses (`irrationalCircleRot_no_periodic_not_cShadowing`, `irrationalCircleRot_not_stable`, `CherryFlowSystem.not_isCExpansive_and_not_isTwoSidedExpansive_timeOne`, `not_isCExpansive_and_not_isTwoSidedExpansive_sphereNorthSouthHomeo`, `not_injective_circleMulMap_two`).

## Module Map

- [`Papers/arxiv-2204.06649.lean`](Papers/arxiv_2204_06649/): Top-level umbrella module exporting all 14 submodules.
- [`Defs.lean`](Papers/arxiv_2204_06649/Defs.lean): Core definitions (`epsTube`, `intrinsicGHDist`, `IsGHApprox`, `ghApproxDist`, `IsPointedGHApprox`, `pointedGHApproxDist`, `c0GHDist`, `pointedC0GHEDist`, `pointedC0GHDist`, conjugacies, and map-convergence predicates).
- [`GromovHausdorffPrelims.lean`](Papers/arxiv_2204_06649/GromovHausdorffPrelims.lean): Hausdorff formulas, equivalence of `intrinsicGHDist` and `GromovHausdorff.ghDist`, `4ε`-inverses, Lemma 2.1, Proposition 2.1, and Appendix Proposition 5.1.
- [`MapConvergence.lean`](Papers/arxiv_2204_06649/MapConvergence.lean): Ball-localized pointed and compact Gromov–Hausdorff map convergence (Proposition 2.2 / Wong Prop. B.1 and Lemma 2.2 / Rong Lemma 1.6.12).
- [`CompactC0GH.lean`](Papers/arxiv_2204_06649/CompactC0GH.lean): Remark 2.2, all 7 items of Theorem 2.1 for compact `c0GHDist`, and the `(3/2) * ε` `ghDist` bound.
- [`PointedC0GH.lean`](Papers/arxiv_2204_06649/PointedC0GH.lean): Section 3 pointed `4ε`-inverse lemmas, `{0, n + 1}` separation family (`twoPointSpace`), all 7 items of Theorem 3.1, and Lipschitz relaxed triangle inequalities.
- [`StabilityDefs.lean`](Papers/arxiv_2204_06649/StabilityDefs.lean): Classical and variable-scale `𝒞(X)`-expansiveness, shadowing, Remark 4.2, and topological / Gromov–Hausdorff / pointed GH stability predicates.
- [`TopologicalStability.lean`](Papers/arxiv_2204_06649/TopologicalStability.lean): Arbieto–Morales compact GH stability (Theorem 4.1), Walters' theorem, Lemmas 4.1–4.2, Remark 4.1, Lee–Nguyen–Yang `𝒞(X)`-stability (Theorem 4.2), and repaired pointed GH stability (Theorem 4.3).
- [`CherryAndCircleExamples.lean`](Papers/arxiv_2204_06649/CherryAndCircleExamples.lean): Cherry-flow axiomatization, Lemma 4.3 (absence of nonstationary periodic orbits and transitivity on `M \ W^s(p_s)`), concrete inhabited Bebutov witness `CherryModelCarrier`, and positive expansivity / shadowing of `Dynamics.circleMulMap 2` and conjugates.
- [`CatMapExample.lean`](Papers/arxiv_2204_06649/CatMapExample.lean): Closure GH distance Note (`ghApproxDist_closure_eq_zero`, `tendstoPointedGHApprox_closedIntervalSeq`) and Example 1 (hyperbolic toral automorphisms and Arnold's cat map on `Dynamics.EuclideanTorus 2`).
- [`NeckStretchingExample.lean`](Papers/arxiv_2204_06649/NeckStretchingExample.lean): Example 2 stretched-cylinder `StretchedNeck` limits (`(ℝ, p)`, `(Ici 0, 0)`, `(Iic 0, 0)`) and north–south `UnitSphere2` / real-line translation dynamics and expansivity properties.
- [`PinchedCircleExample.lean`](Papers/arxiv_2204_06649/PinchedCircleExample.lean): Example 3 pinched-circle metric deformations `PinchedCircle n → LimitPinchedCircle` and non-convergence of conjugate doubling maps in `c0GHDist` and `pointedC0GHEDist`.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2204_06649/ErrataCounterexamples.lean): Counterexamples for Section 2–3 errata items 1–9.
- [`ErrataStabilityCounterexamples.lean`](Papers/arxiv_2204_06649/ErrataStabilityCounterexamples.lean): Counterexamples for Section 4 expansivity and pointed GH stability errata items 10 and 12.
- [`ErrataExamplesCounterexamples.lean`](Papers/arxiv_2204_06649/ErrataExamplesCounterexamples.lean): Counterexamples for Section 4 Remark 4.2 and Example 2–3 errata items 11 and 13.
- [Formalization Notes](#formalization-notes): Detailed mathematical errata log for `arXiv:2204.06649v1`.

## Formalization Notes

### Mathematical Errata for `arXiv:2204.06649v1`

This note records thirteen compiled mathematical statements or remarks in `pGHstable1.tex` (`arXiv:2204.06649v1`, *Pointed Gromov-Hausdorff Topological Stability for non-compact metric spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo Osorio Acevedo, 2022) that are false as literally stated under the paper's standing assumptions, together with genuine-carrier Lean 4 counterexamples and sharp repaired theorems under standard Lean axioms in `Papers/arxiv-2204.06649/`.

---

### 1. Missing Properness Hypothesis in Pointed Zero-Distance Rigidity
- **Source location**: `pGHstable1.tex:314–317` (Proposition 2.1, `arXiv:2204.06649v1`).
- **Issue**: Proposition 2.1 states unconditionally that $d_{GH}^p((X, x), (Y, y)) = 0$ if and only if $(X, x)$ and $(Y, y)$ are pointed isometric, without requiring properness (closed bounded balls being compact, and metric completeness).
- **Counterexample**: `Papers.arxiv_2204_06649.pointedGHApproxDist_rat_real_counterexample` (`ErrataCounterexamples.lean`) shows on the metric spaces `(ℚ, 0)` and `(ℝ, 0)` that `pointedGHApproxDist (0 : ℚ) (0 : ℝ) = 0`, yet `¬ ArePointedIsometric (0 : ℚ) (0 : ℝ)` (because `ℚ` is countable and `ℝ` is uncountable).
- **Repair**: `Papers.arxiv_2204_06649.pointedGHApproxDist_eq_zero_iff_arePointedIsometric` (`GromovHausdorffPrelims.lean`) restores exact equivalence under `[MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]`.

---

### 2. Radius Loss in Pointed Ball-Covering Inclusion
- **Source location**: `pGHstable1.tex:294–297` (Section 2.2 remark following pointed `ε`-approximation definition, `arXiv:2204.06649v1`).
- **Issue**: The remark states that $i \in \mathrm{App}_\varepsilon((X, x), (Y, y))$ implies $B^Y(y, r - \varepsilon) \subset N_\varepsilon(i(B^X(x, r)))$ for $r \le \varepsilon^{-1}$. Because a point $q \in B^Y(y, r - \varepsilon)$ is $\varepsilon$-close to $i(p)$ with $|d(p, x) - d(i(p), y)| < \varepsilon$, the triangle inequality yields $d(p, x) < (r - \varepsilon) + 2\varepsilon = r + \varepsilon$, which need not lie inside $B^X(x, r)$.
- **Counterexample**: `Papers.arxiv_2204_06649.pointedGHApprox_ball_sub_eps_counterexample` (`ErrataCounterexamples.lean`) exhibits proper finite subsets $X = \{0, 101/100\}$, $Y = \{0, 3/5, 4/5\} \subset \mathbb{R}$ with $x = 0$, $y = 0$, $\varepsilon = 1/4$, and $r = 1$ satisfying `IsPointedGHApprox (1 / 4) x y i` yet violating `ball y (1 - 1 / 4) ⊆ epsTube (1 / 4) (i '' ball x 1)`.
- **Repair**: `Papers.arxiv_2204_06649.IsPointedGHApprox.ball_sub_two_mul_subset_epsTube` (`GromovHausdorffPrelims.lean`) proves the sharp inclusion `ball y (r - 2 * ε) ⊆ epsTube ε (i '' ball x r)`.

---

### 3. Missing Local Boundedness and Bounded-Radius Restriction in Lemma 2.2 (Map Convergence)
- **Source location**: `pGHstable1.tex:549–560` (Lemma 2.2, `arXiv:2204.06649v1`).
- **Issues**:
  1. Part (1) assumes equicontinuity of $f_k : (X_k, p_k) \to (Y_k, q_k)$ without requiring uniform boundedness of $f_k(B(p_k, R))$ (or connectedness of $X$ together with $f_k(p_k) = q_k$): on disconnected compact $X = \{0, 1\}$, an equicontinuous family with $f_k(0) = 0$ can diverge on $1$.
  2. In both parts (1) and (2), `IsPointedGHApprox ε_k` only constrains $i_k$ on $B(p_k, 1/\varepsilon_k)$, so an unbounded sequence $x_k$ outside $B(p_k, 1/\varepsilon_k)$ can satisfy $i_k(x_k) \to p$ while $j_k(f_k(x_k))$ diverges; thus subsequential convergence holds for bounded-radius sequences (`TendstoPointedGHMap`), not arbitrary sequences (`TendstoMapPointedGH`).
- **Counterexamples**: `Papers.arxiv_2204_06649.lemma2_2_missing_local_boundedness_counterexample` (on compact proper `X = {0, 1}` into proper `ℝ`) and `Papers.arxiv_2204_06649.lemma2_2_global_tendstoMapPointedGH_counterexample` (on proper `ℝ` with `f_k = id` isometric) in `ErrataCounterexamples.lean`.
- **Repair**: `exists_uniformContinuous_tendstoPointedGHMap`, `exists_uniformContinuous_tendstoPointedGHMap_of_connected`, and `exists_isometry_tendstoPointedGHMap` (`MapConvergence.lean`).

---

### 4. Universal vs. Paired Open-Set Quantification in Local Conjugacy
- **Source location**: `pGHstable1.tex:606–616` (Section 2.4 local stability definition, `arXiv:2204.06649v1`).
- **Issue**: The second paragraph of the definition asserts that $f$ is locally isometric (respectively, locally homeomorphic) to $g$ if **for all** open subsets $U \subseteq X$ and **all** open subsets $V \subseteq Y$ there exists an isometry (respectively, homeomorphism) $h : U \cup f(U) \to V \cup g(V)$ with $h(U) = V$ and $h \circ f = g \circ h$ on $U$. Because $U$ and $V$ vary independently, even $(X, f) = (Y, g) = (\mathbb{R}, \mathrm{id})$ violates this condition.
- **Counterexamples**: `Papers.arxiv_2204_06649.not_isLocallyIsometricLiteral_id_real` (`U = (0, 1)`, `V = (0, 2)`) and `Papers.arxiv_2204_06649.not_isLocallyHomeomorphicLiteral_id_real` (`U = (0, 1) ∪ (2, 3)` disconnected, `V = (0, 1)` connected) in `ErrataCounterexamples.lean`.
- **Repair**: `IsLocallyIsometricOn` and `IsLocallyHomeomorphicOn` (`Defs.lean`) quantify over paired open subsets `U, V` (`∀ U, IsOpen U → ∃ V, IsOpen V ∧ ...`), established as a consequence of pointed isometric conjugacy in `ArePointedIsometricallyConjugate.pointedC0GHDist_eq_zero` (`PointedC0GH.lean`).

---

### 5. Omitted Continuity Hypothesis in Theorem 3.1(3) (Zero-Distance Conjugacy)
- **Source location**: `pGHstable1.tex:898–900` (Theorem 3.1(3), `arXiv:2204.06649v1`; properness is assumed at `L893`, whereas `Continuous g` is commented out at `L899`).
- **Issue**: Theorem 3.1(3) asserts that $d^p_{GH^0}(f, g) = 0$ implies $f$ and $g$ are locally isometric without assuming continuity of $g$ (or basepoint fixed-point compatibility / paired local isometry). By contrast, Theorem 2.1(3) (`pGHstable1.tex:676–677`) explicitly assumes continuity of $g$ and holds verbatim (`c0GHDist_eq_zero_iff_areIsometricallyConjugate` in `CompactC0GH.lean`).
- **Counterexample**: On compact proper `unitIntervalSpace = Icc (0 : ℝ) 1` with basepoint `0`, `discontOpenMidMap` (indicator of `(1/3, 2/3)`) and `discontClosedMidMap` (indicator of `[1/3, 2/3]`) satisfy `c0GHDist = 0`, `pointedC0GHEDist = 0`, and `pointedC0GHDist = 0`, yet are neither topologically, isometrically, nor pointed isometrically conjugate, and satisfy neither paired nor literal local homeomorphism/isometry conjugacy (`Papers.arxiv_2204_06649.discontMidMap_zero_dist_not_conjugate`, `not_exists_isLocallyHomeomorphicOn_univ_discontMidMap`, and `not_exists_isLocallyIsometricOn_univ_discontMidMap` in `ErrataCounterexamples.lean`, also witnessing sharpness of `Continuous g` in Theorem 2.1(3)).
- **Repair**: `pointedC0GHEDist_eq_zero_iff` / `pointedC0GHDist_eq_zero_and_compat_iff` (`PointedC0GH.lean`, assuming `[ProperSpace]` and `Continuous g`).

---

### 6. Unguarded Two-Pointed `4ε`-Inverse Remark
- **Source location**: `pGHstable1.tex:869` (Section 3 remark on `4ε`-inverses for two-pointed approximations, `arXiv:2204.06649v1`).
- **Issue**: The remark asserts without side conditions that $i \in \mathrm{App}_\varepsilon((X, x, f(x)), (Y, y, g(y)))$ with $d_{0,\varepsilon}^{x,y}(i \circ f, g \circ i) < \varepsilon$ admits a two-pointed $4\varepsilon$-inverse $i' \in \mathrm{App}_{4\varepsilon}((Y, y, g(y)), (X, x, f(x)))$. When $d(x, f(x)) \ge \varepsilon^{-1}$ while $d(y, g(y)) < (4\varepsilon)^{-1}$, no map $i'$ sending $y \mapsto x$ and $g(y) \mapsto f(x)$ can have distortion $< 4\varepsilon$ on $B(y, (4\varepsilon)^{-1})$.
- **Counterexample**: `Papers.arxiv_2204_06649.twoPointed_four_mul_symm_counterexample` (`ErrataCounterexamples.lean`) constructs proper finite subsets $X = \{0, 10\}$, $Y = \{0, 1/8\} \subset \mathbb{R}$ at $\varepsilon = 1/4$ satisfying `IsTwoPointedGHApprox (1 / 4)` and `elocalC0Dist = 0` for which no two-pointed `4 * (1 / 4)`-inverse exists.
- **Repair**: `IsTwoPointedGHApprox.exists_four_mul_symm` and `IsTwoPointedGHApprox.exists_four_mul_symm_of_union_edistortion` (`PointedC0GH.lean`) prove the `4ε`-inverse under the disjoint-balls separation or union-ball distortion condition.

---

### 7. Basepoint Fixed-Point Compatibility in Section 3 Example and Theorem 3.1(2),(3),(6)
- **Source locations**: `pGHstable1.tex:847–856, 876–877, 897–907` (Section 3, `arXiv:2204.06649v1`).
- **Issue**: Definition `d^p_{GH^0}` requires maps $i \in \mathrm{App}_\varepsilon((X, x, f(x)), (Y, y, g(y)))$ and $j \in \mathrm{App}_\varepsilon((Y, y, g(y)), (X, x, f(x)))$, so in particular $i(x) = y$, $i(f(x)) = g(y)$, $j(y) = x$, and $j(g(y)) = f(x)$. Consequently, an admissible $\varepsilon$ exists **if and only if** $(f(x) = x \iff g(y) = y)$. When this compatibility fails — including in the Section 3 example $(\{0, n\}, 0, f)$ vs $(\{0\}, 0, \mathrm{id})$ whenever $f \neq \mathrm{id}$ moves $0$ — the admissible set is empty, $d^p_{GH^0}$ as an extended infimum is $+\infty$ (violating Theorem 3.1(6) $d^p_{GH^0} < \infty$ and Theorem 3.1(2) inequality $d^p_{GH} \le d^p_{GH^0}$ as a real infimum since $\inf_\mathbb{R} \emptyset = 0$).
- **Counterexamples**:
  - `Papers.arxiv_2204_06649.pointedC0GHEDist_id_addOne_eq_top` and `not_exists_isPointedC0GHAdmissible_id_addOne`: on `(ℝ, 0)`, `id` fixes `0` while `t ↦ t + 1` does not, giving `pointedC0GHEDist = ⊤` (`ErrataCounterexamples.lean`).
  - `Papers.arxiv_2204_06649.pointedC0GHEDist_twoPointSwapMap_eq_top`: on `({0, n + 1}, 0)` vs `({0}, 0)`, swapping `0` and `n + 1` gives `twoPointSwapMap n ≠ id` and `pointedC0GHEDist = ⊤` (`ErrataCounterexamples.lean`).
- **Repair**:
  - `exists_isPointedC0GHAdmissible_iff`, `pointedC0GHEDist_lt_top_iff`, `pointedGHApproxDist_le_pointedC0GHDist` (`PointedC0GH.lean`) characterize finiteness and establish Theorem 3.1(2),(6) under `(f x = x ↔ g y = y)`.
  - `twoPointConstMap` on `twoPointSpace n = {0, n + 1}` (fixing `0` and sending `n + 1 ↦ 0`) witnesses the intended Section 3 separation (`twoPointConstMap_ne_id`, `tendsto_pointedC0GHDist_twoPointSpace`, `ghApproxDist_twoPointSpace_ge`, `c0GHDist_twoPointSpace_ge` in `PointedC0GH.lean`).

---

### 8. Missing Scale Guard in Theorem 3.1(1)
- **Source locations**: `pGHstable1.tex:895, 913–922` (Theorem 3.1(1) statement and proof, `arXiv:2204.06649v1`).
- **Issue**: Theorem 3.1(1) writes $d^p_{GH^0}(f, g) \le d_{0, \varepsilon}^{x, y}(f, g)$ on a common pointed space $(X, x)$ (and the proof at L913 takes $\varepsilon = d_{0, \varepsilon_0}^{x, y}(f, g) + \delta$ while assuming $\mathrm{id} \in \mathrm{App}_{\varepsilon_0}$ and $d_{0, \varepsilon} \le d_{0, \varepsilon_0}$). However, $\varepsilon$ might be smaller than $\varepsilon_0$, making $B(x, 1/\varepsilon) \supsetneq B(x, 1/\varepsilon_0)$ strictly larger than the ball controlled by $d_{0, \varepsilon_0}$, and omitting $f(x) = g(x)$ also breaks pointed admissibility of $\mathrm{id}$.
- **Counterexample**: `Papers.arxiv_2204_06649.localC0Dist_truncatedAbsSubOne_eq_zero_and_pointedC0GHDist_pos` (`ErrataCounterexamples.lean`) shows for `truncatedAbsSubOne t = max 0 (|t| - 1)` and the zero map on `(ℝ, 0)` at `ε₀ = 2` (`1 / ε₀ = 1 / 2`) that `localC0Dist 2 0 truncatedAbsSubOne (fun _ ↦ 0) = 0 < pointedC0GHDist 0 truncatedAbsSubOne 0 (fun _ ↦ 0)`.
- **Repair**: `Papers.arxiv_2204_06649.pointedC0GHDist_le_max_localC0Dist` (`PointedC0GH.lean`) proves `pointedC0GHDist x f x g ≤ max ε₀ (localC0Dist ε₀ x f g)` whenever `0 < ε₀`, `f x = g x`, and `elocalC0Dist ε₀ x f g < ⊤` (and `pointedC0GHDist_le_localC0Dist` when `ε₀ ≤ localC0Dist ε₀ x f g`).

---

### 9. Factor-`2` Failure for General `C`-Lipschitz Self-Maps in Theorem 3.1(5)
- **Source locations**: `pGHstable1.tex:902–905, 1039–1085` (Theorem 3.1(5), `arXiv:2204.06649v1`).
- **Issue**: Theorem 3.1(5) claims the unscaled factor-`2` relaxed triangle inequality $d^p_{GH^0}(f_1, f_3) \le 2(d^p_{GH^0}(f_1, f_2) + d^p_{GH^0}(f_2, f_3))$ for arbitrary $C_m$-Lipschitz maps $f_m$. In the proof (L1042–1050), taking $\varepsilon_{13} = 2(\varepsilon_{12} + \varepsilon_{23})$ fails the ball inclusion $C_1 \varepsilon_{13}^{-1} + \varepsilon_{12} \le \varepsilon_{23}^{-1}$ and $C_2(\varepsilon_{13}^{-1} + \varepsilon_{12}) \le \varepsilon_{23}^{-1}$ whenever $C_1, C_2 > 1$ (since $f_1, f_2$ can send points in $B(x, 1/\varepsilon_{13})$ out to distance $\approx C/\varepsilon_{13} > 1/\varepsilon_{12}$, outside the ball where equivariance of $i_{12}, i_{23}$ holds).
- **Counterexample**: `Papers.arxiv_2204_06649.pointedC0GHDist_constant_two_lipschitz_counterexample` (`ErrataCounterexamples.lean`) constructs three finite proper subsets `lipTriSpaceA`, `lipTriSpaceB`, `lipTriSpaceC` of `ℝ` with `500`-Lipschitz maps such that `pointedC0GHDist` is `≤ 1/10` on `(A, B)` and `(B, C)` while `pointedC0GHDist (A, C) ≥ 9/20 > 2 * (1/10 + 1/10)`.
- **Repair**: `pointedC0GHDist_triangle_lipschitzWith` (`PointedC0GH.lean`) establishes the sharp Lipschitz-scaled triangle inequality `pointedC0GHDist x₁ f₁ x₃ f₃ ≤ 2 * C * (pointedC0GHDist x₁ f₁ x₂ f₂ + pointedC0GHDist x₂ f₂ x₃ f₃)` for `1 ≤ C` when both distances are `< 1 / (2 * C)`, and `pointedC0GHDist_triangle_lipschitzWith_one` recovers the unscaled factor `2` for `1`-Lipschitz maps when both distances are `≤ 1/2`.

---

### 10. Strict vs. Non-Strict Inequality in Fixed-Scale `𝒞(X)`-Expansiveness (Def. 4.3 vs. Lemma 4.2)
- **Source locations**: `pGHstable1.tex:1119` (Definition 4.3(1)) vs `pGHstable1.tex:1142–1145` (Lemma 4.2), `arXiv:2204.06649v1`.
- **Issue**: Definition 4.3(1) defines $\mathcal{C}$-expansiveness using strict inequality $d(f^n(x), f^n(y)) < \delta(f^n(x))$, whereas Lemma 4.2 (Lee Lemma 3.3) concludes $d(f^n(x_0), f^n(y)) \ge e(f^n(x_0))$ at the **same** expansive function $e \in \mathcal{C}(X)$. With strict `< e`, a sequence $y_k \to y$ with $\sup_n d(f^n(x_0), f^n(y_k)) < e$ could satisfy $d(f^n(x_0), f^n(y_k)) < e$ for all $|n| < k$ while converging to a point at distance $= e$ from $f^n(x_0)$ rather than violating strict `< e` within a uniform window $N$.
- **Counterexample**: `Papers.arxiv_2204_06649.not_uniform_escape_of_isCExpansiveStrictWith_cantorPointedShift` (`ErrataStabilityCounterexamples.lean`) constructs the compact, proper, locally compact `CantorPointedShiftSpace` (full two-sided `2`-shift plus an isolated fixed basepoint `none`) with `e = const 1` satisfying `IsCExpansiveStrictWith e cantorPointedShift`, where uniform finite-time escape to `≥ 1` fails at the basepoint.
- **Repair**: `isCExpansive_iff_exists_isCExpansiveWith` (`StabilityDefs.lean`) shows `IsCExpansive` is equivalent to non-strict `IsCExpansiveWith` (e.g. by replacing `e` with `e / 2`), and `exists_pos_nat_le_dist_zpow_of_isCExpansiveWith` (`TopologicalStability.lean`) proves Lemma 4.2 for any `IsCExpansiveWith e f`.

---

### 11. Missing Compactness Hypothesis in Remark 4.2 (`𝒞(X)`-Shadowing Implies POTP)
- **Source location**: `pGHstable1.tex:1152–1154` (Remark 4.2, `arXiv:2204.06649v1`).
- **Issue**: Remark 4.2 states without assuming compactness of $X$ that $\mathcal{C}(X)$-shadowing implies the uniform pseudo-orbit tracing property (POTP) by taking $\varepsilon \in \mathcal{C}(X)$ constant. On a non-compact space, the resulting $\delta \in \mathcal{C}(X)$ can decay to $0$ at infinity, so no uniform constant $\delta_0 > 0$ need exist.
- **Counterexample**: `Papers.arxiv_2204_06649.exists_proper_hasTopologicalShadowing_not_hasTwoSidedShadowing` (`ErrataExamplesCounterexamples.lean`) conjugates `doublingHomeomorph` on proper non-compact `ℝ` by `t ↦ sgn(t) · log(1 + |t|)` to obtain a homeomorphism `f : ℝ ≃ₜ ℝ` satisfying `Dynamics.HasTopologicalShadowing f.toEquiv` yet failing `Dynamics.HasTwoSidedShadowing f`.
- **Repair**: `Papers.arxiv_2204_06649.hasTwoSidedShadowing_of_hasTopologicalShadowing` (`StabilityDefs.lean`) proves the implication on nonempty compact metric spaces.

---

### 12. Single-Point Local Admissibility Failure in Definition 4.4 and Theorem 4.3
- **Source locations**: `pGHstable1.tex:1158–1167` (Definition 4.4 and Theorem 4.3), `arXiv:2204.06649v1`.
- **Issue**: Literal Definition 4.4 asks for $\delta \in \mathcal{C}(X)$ depending only on the single scalar condition $d^p_{GH^0}((X, x, f), (Y, y, g)) < \delta(f(x))$ (`IsTopologicallyPointedGHStableLiteral`, quantified over proper metric spaces `[ProperSpace Y]` and accepting either pointed `IsRelaxedPointedGHApprox` or unpointed `IsGHApprox`), which only controls a bounded ball $B(y, 1/\delta(f(x)))$. However, the proof of Theorem 4.3 (`pGHstable1.tex:1188–1197`) implicitly invokes global variable-scale $\delta$-proximity along the entire orbit $(g^n(q))_{n \in \mathbb{Z}}$. Even on a proper hyperbolic linear system on $\mathbb{R}$, a perturbation on proper $Y = \mathbb{R}$ coinciding with $f$ on $B(0, 1/\delta(f(0)))$ can trap an orbit inside a compact interval outside that ball, making any semiconjugacy collapse `1` to `0`.
- **Counterexample**: `Papers.arxiv_2204_06649.doublingHomeomorph_literal_pGH_stability_counterexample` and `noncompact_proper_doublingHomeomorph_witness` (`ErrataStabilityCounterexamples.lean`) prove on the non-compact proper metric space `(ℝ, 0)` that `doublingHomeomorph` (`x ↦ 2 * x`) satisfies `IsCExpansive`, `Dynamics.HasTopologicalShadowing`, `Dynamics.IsTwoSidedExpansive`, and `Dynamics.HasTwoSidedShadowing`, yet **refutes** `IsTopologicallyPointedGHStableLiteral (0 : ℝ) doublingHomeomorph` (ruling out both `IsRelaxedPointedGHApprox` and `IsGHApprox` semiconjugacies on proper `Y = ℝ`).
- **Repair**:
  - `isCTopologicallyGHStable_of_isCExpansive_hasCShadowing` (`TopologicalStability.lean`) proves Theorem 4.3 under the variable-scale global `𝒞(X)`-GH hypothesis `IsCTopologicallyGHStable` actually used in `pGHstable1.tex:1188–1197`.
  - `isBoundedDiamPointedGHStable_of_expansive_shadowing` and `isBoundedDiamPointedGHStable_of_isCExpansive_hasCShadowing_compact` (`TopologicalStability.lean`) establish the literal strict pointed $d^p_{GH^0} < \delta$ stability theorem `IsBoundedDiamPointedGHStable` when `(Y, y)` satisfies a diameter bound `D > 0` (including all compact spaces), with `exists_semiconj_of_isBoundedDiamPointedGHStable_admissible` giving the admissible-scale corollary.
  - Both repaired stability properties hold on `(ℝ, 0, doublingHomeomorph)` (`noncompact_proper_doublingHomeomorph_witness`).

---

### 13. Incomplete Hypotheses in Example 2 (Cherry Flow) and Non-Homeomorphism in Example 3 (`g(θ) = 2θ`)
- **Source locations**: `pGHstable1.tex:1323–1332, 1364` (Example 2, Lemma 4.3) and `pGHstable1.tex:1366–1368` (Example 3), `arXiv:2204.06649v1`.
- **Issues**:
  1. In Example 2 (`pGHstable1.tex:1332`), the text states that the time-1 map $f_0 = \varphi_1$ has the $\mathcal{C}$-shadowing property "by Lemma 4.3" (absence of periodic orbits + transitivity of $\Lambda = \mathbb{T}^2 \setminus W^s(p_s)$) and is $pGH$-stable "by property (1.) and Lemma 4.3". On a compact connected manifold, having no periodic orbits and transitive/dense orbits alone does **not** imply $\mathcal{C}$-shadowing, uniform shadowing, $\mathcal{C}$-expansiveness, or any topological/GH stability property; moreover, the time-1 map of any compact Cherry flow (and of the north–south sphere limit map at `pGHstable1.tex:1351–1364`) is never $\mathcal{C}$-expansive or uniformly two-sided expansive (whereas the stretched-neck translation $x \mapsto x + 1$ on non-compact $\mathbb{R}$ is $\mathcal{C}(\mathbb{R})$-expansive while failing uniform two-sided expansiveness).
  2. In Example 3 (`pGHstable1.tex:1367`), the circle doubling map $g(\theta) = 2\theta$ on $S^1$ is called a "homeomorphism" that is "expansive and has the POTP", whereas $g$ is a $2$-to-$1$ expanding covering map (not injective), so it is positively expansive rather than a homeomorphism.
- **Counterexamples**:
  - `Papers.arxiv_2204_06649.irrationalCircleRot_no_periodic_not_cShadowing` and `irrationalCircleRot_not_stable` (`ErrataExamplesCounterexamples.lean`) prove that irrational rotation `Homeomorph.addRight (√2 : UnitAddCircle)` on compact connected `UnitAddCircle` has no periodic points and everywhere dense orbits, yet fails `Dynamics.HasTopologicalShadowing`, `Dynamics.HasTwoSidedShadowing`, `IsCExpansive`, and all six topological/GH stability properties (`IsTopologicallyStable`, `IsTopologicallyGHStable`, `IsCTopologicallyStable`, `IsBoundedDiamPointedGHStable`, `IsCTopologicallyGHStable`, and `IsTopologicallyPointedGHStableLiteral`).
  - `Papers.arxiv_2204_06649.CherryFlowSystem.not_isCExpansive_and_not_isTwoSidedExpansive_timeOne` (`ErrataExamplesCounterexamples.lean`) proves that the time-1 map of every compact metric `CherryFlowSystem` fails both `IsCExpansive` and `Dynamics.IsTwoSidedExpansive`, and `not_isCExpansive_and_not_isTwoSidedExpansive_sphereNorthSouthHomeo` (`NeckStretchingExample.lean`) proves the same on `UnitSphere2` (while `isCExpansive_lineShiftHomeomorph` and `not_isTwoSidedExpansive_lineShiftHomeomorph` separate the two notions on `ℝ`).
  - `Papers.arxiv_2204_06649.not_injective_circleMulMap_two` (`ErrataExamplesCounterexamples.lean`) proves `Dynamics.circleMulMap 2 0 = 0 = Dynamics.circleMulMap 2 (1/2 : UnitAddCircle)`, so it is neither injective nor bijective.
- **Formalization**: `CherryAndCircleExamples.lean` formalizes the full Cherry-flow properties in `CherryFlowSystem` (proving Lemma 4.3's `no_nonstationary_periodic_orbit` and `isTopologicallyTransitive_complSinkBasin` plus a concrete inhabited Bebutov witness `nonempty_cherryFlowSystem`), and formalizes `isPositivelyExpansive_circleMulMap_two`, `hasShadowingProperty_circleMulMap_two`, and their conjugates `i_n ∘ g ∘ i_n⁻¹` for Example 3 (`PinchedCircleExample.lean`).
