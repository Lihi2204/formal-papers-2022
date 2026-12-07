# A Further Look at the Bayes Blind Spot (`arXiv:2206.02068v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Mark Shattuck and Carl Wagner, *A Further Look at the
Bayes Blind Spot* (`arXiv:2206.02068v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms. All declarations in the formalization
reside inside `namespace Papers.arxiv_2206_02068`.

## Formalization Notes

Every primary theorem and corollary in Mark Shattuck and Carl Wagner, *A Further Look at the Bayes
Blind Spot* (`arXiv:2206.02068v1`, `main.tex`)—namely Theorems 2.1,
2.2, Corollary 2.3, Theorem 3.1, Theorems 4.1, 4.2, and Theorem 5.1—holds as stated and is proved
without modification under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two auxiliary metric-space remarks in the second paragraph of the Section 4 Discussion (`main.tex`,
line 163) exhibit minor statement discrepancies when restricted from the ambient sequence spaces
$\ell^r(X)$ to the probability simplex $S = \mathrm{l1ProbSimplex}(X)$ on an infinite set $X$
(while the paragraph's main topological transfer claim for Theorems 4.1 and 4.2 remains valid for
every $1 \le r \le \infty$):

1. **Topological equivalence of the bounded metric $d(u, v) = \frac{|u - v|}{1 + |u - v|}$ and of
   the $\ell^r$-metrics on $S$ (`arXiv:2206.02068v1`, `main.tex`, line 163)**:
   - *Source statement*: Line 163 remarks that for $1 \le p < q \le \infty$ the $\ell^p$-norm
     topologies on $S$ become strictly finer as $p$ decreases, and that because
     $d(u, v) = \frac{|u - v|}{1 + |u - v|}$ is bounded on $S$, its induced topology is not
     equivalent to that of any $\ell^p$-norm.
   - *Discrepancy & formal counterexample*: Metric boundedness is not a topological invariant, and
     for any $u, v \in S$ one has $\|u - v\|_{\ell^r} \le \|u - v\|_{\ell^1} \le 2$, so
     $\frac{1}{3} \|u - v\|_{\ell^r} \le d(u, v) \le \|u - v\|_{\ell^r}$; thus $d$ is bi-Lipschitz
     equivalent to the $\ell^r$-metric on $S$ and induces the exact same uniformity and topology
     (`uniformSpace_simplexBoundedLpMetric_eq` and `topologicalSpace_simplexBoundedLpMetric_eq` in
     `Papers/arxiv_2206_02068/Topology.lean`). Moreover, by Scheffé's lemma on nonnegative unit-sum
     sequences, all $\ell^r$-metrics ($1 \le r \le \infty$) induce the exact same topology on $S$
     as the $\ell^1$ metric (`topologicalSpace_simplexLpMetric_eq` in
     `Papers/arxiv_2206_02068/Topology.lean`).
2. **Metric completeness of $(S, d_{\ell^r})$ and $(S, \frac{d_{\ell^r}}{1 + d_{\ell^r}})$ for
   $1 < r \le \infty$ (`arXiv:2206.02068v1`, `main.tex`, line 163)**:
   - *Source statement*: Line 163 describes the $\ell^r$-metric and $d = \frac{|\cdot|}{1 + |\cdot|}$
     as complete metrics on $S$ for every $r \ge 1$.
   - *Discrepancy & formal counterexample*: Although the ambient space $\ell^r(X)$ is complete for
     every $1 \le r \le \infty$, the probability simplex $S$ is not closed in $\ell^r(X)$ when $X$
     is infinite and $1 < r \le \infty$: uniform distributions $s_n$ supported on $n + 1$ points
     satisfy $\|s_n\|_{\ell^r} \to 0$, giving a Cauchy sequence in $(S, d_{\ell^r})$ and in
     $(S, \frac{d_{\ell^r}}{1 + d_{\ell^r}})$ with no limit in $S$. Both metric spaces are
     complete on infinite $X$ if and only if $r = 1$ (`completeSpace_simplexLpMetric_iff`,
     `completeSpace_simplexBoundedLpMetric_iff`, `not_completeSpace_simplexLpMetric`,
     `not_completeSpace_simplexBoundedLpMetric`, instantiated on $\mathbb{N}$ in
     `not_completeSpace_simplexLpMetric_nat_two` and `not_completeSpace_simplexLpMetric_nat_top` in
     `Papers/arxiv_2206_02068/Topology.lean`). Because their common topology on $S$ agrees with the
     complete $\ell^1$ metric ($r = 1$), $S$ is completely metrizable and hence a Baire space, so
     Theorems 4.1 and 4.2 hold for every $1 \le r \le \infty$.

## Source & Attribution

- **Title**: *A Further Look at the Bayes Blind Spot*
- **Author(s)**: Mark Shattuck, Carl Wagner
- **Copyright**: Copyright © 2022 Mark Shattuck, Carl Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02068 (`arXiv:2206.02068`, formalized version `arXiv:2206.02068v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

The formalization mirrors the mathematical development of `main.tex`
(version `arXiv:2206.02068v1`) across six leaf modules re-exported by `Papers.arxiv_2206_02068`:

- `Papers.arxiv_2206_02068.JeffreyConditioning`: Section 2 characterization of Jeffrey
  conditioning on countable measurable partitions (`tfae_comesFromByJC` for Theorem 2.1,
  `exists_nontrivial_comesFromByJC_iff` and `isPartitionCoarser_jcCoarsestPartition` for
  Theorem 2.2, `mem_bayesBlindSpot_iff_injective` for Corollary 2.3), Section 7 Notes 3, 4, and 5
  (`IsStrictlyCoherent`, `isPartitionCoarser_iff_sUnion`), and canonical equivalences across
  `MeasureTheory.Measure X`, `PMF X`, and `l1ProbSimplex X : Set (lp (fun _ : X ↦ ℝ) 1)`.
- `Papers.arxiv_2206_02068.Cardinality`: Section 3 continuum cardinality `𝔠` of the Bayes blind
  spot and countable joint Bayes blind spot on any countable state space `X` with `2 ≤ Cardinal.mk X`
  (`mk_simplexBlindSpot_eq_continuum`, `mk_simplexBlindSpotFamily_eq_continuum`,
  `mk_pmfBlindSpotFamily_eq_continuum`, `mk_bayesBlindSpotFamily_eq_continuum` for Theorem 3.1).
- `Papers.arxiv_2206_02068.Topology`: Section 4 Baire category, density, and empty interior of the
  Bayes blind spot and countable joint Bayes blind spot in `l1ProbSimplex X`
  (`baire_dense_emptyInterior_simplexBlindSpot` for Theorem 4.1,
  `baire_dense_emptyInterior_simplexBlindSpotFamily` for Theorem 4.2), density of the multi-ratio
  collision sets $S_\ell$, finite-state openness (`isOpen_simplexBlindSpot_of_finite`), invariance
  under all $\ell^r$-norms (`1 ≤ r ≤ ∞`) and bounded metrics $d/(1+d)$, and completeness iff $r = 1$
  (`completeSpace_simplexLpMetric_iff`; see `## Formalization Notes`).
- `Papers.arxiv_2206_02068.Measure`: Section 5 $\mathrm{GEM}(1)$ stick-breaking Borel probability
  measure `stickBreakingMeasure` on `l1ProbSimplex X` for countably infinite `X`, proving
  almost-sure convergence, atomlessness (`instNullSingletonClassStickBreakingMeasure`), nullity of
  finitely supported distributions (`stickBreakingMeasure_finitelySupported_eq_zero`), full measure
  of `simplexBlindSpot p` (`stickBreakingMeasure_simplexBlindSpot_eq_one` for Theorem 5.1) and
  `simplexBlindSpotFamily P` (`stickBreakingMeasure_simplexBlindSpotFamily_eq_one`), and pushforward
  transport to `PMF X` and `Measure X`.
- `Papers.arxiv_2206_02068.FiniteStickBreaking`: Section 5 Discussion terminated stick-breaking
  Borel probability measure `finStickBreakingMeasure` on `l1ProbSimplex X` for finite state spaces
  with `2 ≤ Fintype.card X`, proving `finStickBreakingMeasure_simplexBlindSpot_eq_one` and
  `finStickBreakingMeasure_simplexBlindSpotFamily_eq_one`.
- `Papers.arxiv_2206_02068.Summary`: Section 6 unified synthesis combining continuum cardinality,
  Baire second category / density / empty interior, and stick-breaking probability `1`
  (`bayesBlindSpotFamily_cardinality_baire_measure`,
  `bayesBlindSpotFamily_measure_cardinality_baire_measure`, `finiteState_bayesBlindSpot_contrast`),
  instantiated on a concrete countably infinite family of geometric priors on `ℕ`
  (`bayesBlindSpotFamily_range_geometricNatSimplex_summary`), together with the Section 7 Note 1
  lemmas on finite algebras of sets and countable additivity (`finiteSetRing_iUnion_mem`,
  `finiteSetAlgebra_toMeasurableSpace`, `finiteSetRing_addContent_iUnion_eq_tsum`).

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Theorem 2.1  (`main.tex:69–79`) | `comesFromByJC_iff_isRigidOnPartition`, `comesFromByJC_iff_ennreal_ratio_eq`, `comesFromByJC_iff_ratio_eq`, `tfae_comesFromByJC`, `comesFromByJC_iff`, `comesFromByJC_iff_real` (`JeffreyConditioning.lean`) | Both assume strictly coherent probability measures `p, q` on countable discrete `(X, ⊤)` (`IsStrictlyCoherent p`, `[IsProbabilityMeasure q]`) and a partition `E` of `X` (`Setoid.IsPartition E`; `(2.1) ↔ (2.2)` holds on any `(X, 𝒜)` and `IsCountableMeasurablePartition E`). | 3-way `List.TFAE` matching conditions `(2.1)` (`ComesFromByJC p E q`), `(2.2)` (`IsRigidOnPartition p E q`), and `(2.3)` (`∀ B ∈ E, ∀ x ∈ B, ∀ x' ∈ B, q.real {x} / p.real {x} = q.real {x'} / p.real {x'}`), together with the real-valued total-probability expansion `comesFromByJC_iff_real`. | `MeasureTheory.Measure`, `MeasureTheory.cond`, `IsStrictlyCoherent`, `IsCountableMeasurablePartition`, `ComesFromByJC`, `IsRigidOnPartition` | All binders are canonical Mathlib `Measure` types and standard partition predicates; non-vacuously satisfied on `Fin 2` (`uniformFinTwoSimplex`) and `ℕ` (`geometricNatSimplex`); zero extra axioms. | FAITHFUL |
| Theorem 2.2  (`main.tex:89–96`) | `exists_nontrivial_comesFromByJC_iff`, `exists_isCountableMeasurablePartition_comesFromByJC_iff`, `isPartitionCoarser_jcCoarsestPartition` (`JeffreyConditioning.lean`) | Both assume countable discrete `(X, ⊤)` (`[Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]`), strictly coherent prior `p` (`IsStrictlyCoherent p`), and probability measure `q` (`[IsProbabilityMeasure q]`). | `(∃ E, Setoid.IsPartition E ∧ E ≠ trivialPartition X ∧ ComesFromByJC p E q) ↔ ∃ x x', x ≠ x' ∧ q.real {x} / p.real {x} = q.real {x'} / p.real {x'}`; moreover, whenever `ComesFromByJC p E q` holds, `jcCoarsestPartition p q` is coarser than `E` (`IsPartitionCoarser E (jcCoarsestPartition p q)`). | `IsStrictlyCoherent`, `trivialPartition`, `ComesFromByJC`, `jcCoarsestPartition`, `IsPartitionCoarser` | Exact `↔` characterization and coarsest-partition optimality; singletons guarded against zero denominators via `IsStrictlyCoherent`; zero extra axioms. | FAITHFUL |
| Corollary 2.3  (`main.tex:100–102`) | `mem_bayesBlindSpot_iff_injective`, `mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure`, `mem_pmfBlindSpot_iff_injective`, `mem_simplexBlindSpot_iff_injective` (`JeffreyConditioning.lean`) | Countable state space `X`, strictly coherent prior `p` (`IsStrictlyCoherent p` on `Measure X`, `∀ x, p x ≠ 0` on `PMF X`, `∀ x, 0 < p x` on `l1ProbSimplex X`), and candidate `q`. | `q ∈ bayesBlindSpot p ↔ Function.Injective (fun x ↦ q.real {x} / p.real {x})` (and the exact mass-ratio counterparts on `PMF X` and `l1ProbSimplex X`). | `bayesBlindSpot`, `pmfBlindSpot`, `simplexBlindSpot`, `l1ProbSimplexEquivPMF`, `l1ProbSimplexEquivMeasure` | Matches `BS(p)` definition (neither `q` from `p` nor `p` from `q` via nontrivial Jeffrey conditioning); symmetric `p`/`q` injectivity proved cleanly; zero extra axioms. | FAITHFUL |
| Theorem 3.1  (`main.tex:110–119`) | `mk_simplexBlindSpotFamily_eq_continuum`, `mk_simplexBlindSpot_eq_continuum`, `mk_pmfBlindSpotFamily_eq_continuum`, `mk_bayesBlindSpotFamily_eq_continuum` (`Cardinality.lean`) | Countable state space `X` with `2 ≤ Cardinal.mk X` (`[Countable X] [Nontrivial X]`), countable family `P` of strictly positive priors (`P.Countable`, `∀ p ∈ P, ∀ x, 0 < p x`, plus `P.Nonempty` on `Measure X`). | `Cardinal.mk (simplexBlindSpotFamily P) = Cardinal.continuum` (and same `𝔠` cardinality on `PMF X` and `Measure X`), proved via inductive construction (`exists_pos_mem_simplexBlindSpotFamily`) and binary-choice embedding `(ℕ → Bool) ↪ simplexBlindSpotFamily P`. | `l1ProbSimplex`, `PMF`, `MeasureTheory.Measure`, `Cardinal.continuum`, `simplexBlindSpotFamily` | Generalizes simultaneously to finite (`[Nontrivial X]`) and countably infinite (`[Infinite X]`) countable state spaces; witnessed on `Fin 2` and `Set.range geometricNatSimplex`. | GENERALIZES |
| Theorem 4.1  (`main.tex:129–149`) | `baire_dense_emptyInterior_simplexBlindSpot` (`Topology.lean`) | Countably infinite state space `X` (`[Countable X] [Infinite X]`) and strictly positive prior `p : l1ProbSimplex X` (`∀ x, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x`). | `¬ IsMeagre (simplexBlindSpot p) ∧ Dense (simplexBlindSpot p) ∧ interior (simplexBlindSpot p) = ∅` in the $\ell^1$ topology on `l1ProbSimplex X` (`isGδ_simplexBlindSpot`, `dense_simplexBlindSpot`, `dense_compl_simplexBlindSpot`). | `l1ProbSimplex`, `lp (fun _ : X ↦ ℝ) 1`, `IsMeagre`, `Dense`, `interior` | Uses Polish/Baire property of `l1ProbSimplex X` (`BaireSpace`) and explicit `Gδ` intersection of dense open complements of closed hyperplanes `ratioEqSet p x y`; zero extra axioms. | FAITHFUL |
| Theorem 4.2  (`main.tex:153–158`) | `baire_dense_emptyInterior_simplexBlindSpotFamily` (`Topology.lean`) | Countably infinite state space `X` (`[Countable X] [Infinite X]`) and nonempty countable family `P` of strictly positive priors (`P.Nonempty`, `P.Countable`, `∀ p ∈ P, ∀ x, 0 < p x`). | `¬ IsMeagre (simplexBlindSpotFamily P) ∧ Dense (simplexBlindSpotFamily P) ∧ interior (simplexBlindSpotFamily P) = ∅` in the $\ell^1$ topology on `l1ProbSimplex X`. | `simplexBlindSpotFamily`, `IsMeagre`, `Dense`, `interior` | `isGδ_simplexBlindSpotFamily` expresses `simplexBlindSpotFamily P` as a countable intersection of dense open sets; witnessed on `Set.range geometricNatSimplex`. | FAITHFUL |
| Section 4 Discussion (`main.tex:161–167`) | `dense_multiRatioCollisionSet`, `isOpen_simplexBlindSpot_of_finite`, `not_isOpen_simplexBlindSpot`, `not_isClosed_simplexBlindSpot`, `baire_dense_emptyInterior_simplexBlindSpot_lpMetric`, `baire_dense_emptyInterior_simplexBlindSpot_boundedLpMetric`, `topologicalSpace_simplexLpMetric_eq`, `topologicalSpace_simplexBoundedLpMetric_eq`, `completeSpace_simplexLpMetric_iff`, `completeSpace_simplexBoundedLpMetric_iff` (`Topology.lean`) | `[Countable X] [Infinite X]` (or `[Finite X]` for finite contrast), strictly positive prior(s), and exponent `1 ≤ r ≤ ∞` (`Fact (1 ≤ r)`). | Proves density of multi-ratio collision sets $S_\ell$, openness of `simplexBlindSpot p` on finite `X` vs neither-open-nor-closed on infinite `X`, transfer of Theorems 4.1–4.2 to all $\ell^r$-metrics and bounded metrics $d/(1+d)$, and repairs two auxiliary remarks in `main.tex:163` (all $\ell^r$ and $d/(1+d)$ induce the exact same topology on $S$, and completeness on infinite $X$ holds iff $r = 1$). | `multiRatioCollisionSet`, `Sym2`, `simplexToLp`, `simplexLpMetric`, `simplexBoundedLpMetric`, `lp (fun _ : X ↦ ℝ) r`, `CompleteSpace` | Compiling counterexamples (`not_completeSpace_simplexLpMetric_nat_two`, `not_completeSpace_simplexLpMetric_nat_top`) documented in `## Formalization Notes`. | SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`) |
| Theorem 5.1  (`main.tex:173–187`) | `stickBreakingMeasure_simplexBlindSpot_eq_one`, `stickBreakingMeasure_finitelySupported_eq_zero`, `instNullSingletonClassStickBreakingMeasure` (`Measure.lean`) | Countably infinite state space `X` (`[Countable X] [Infinite X]`) and strictly positive prior `p : l1ProbSimplex X` (`∀ x, 0 < p x`). | Constructs the $\mathrm{GEM}(1)$ stick-breaking Borel probability measure `stickBreakingMeasure` on `l1ProbSimplex X`, proves finitely supported distributions have measure `0`, and proves `stickBreakingMeasure (simplexBlindSpot p) = 1`. | `unitInterval`, `MeasureTheory.Measure.infinitePi`, `MeasureTheory.lmarginal`, `l1ProbSimplex`, `stickBreakingMeasure` | Uses exact marginal/Fubini disintegration (`lmarginal_erase'`) on the infinite product of `[0, 1]` to show each ratio collision `X_a = c X_b` has measure `0`; zero extra axioms. | FAITHFUL |
| Section 5 Discussion (`main.tex:189–195`) | `stickBreakingMeasure_simplexBlindSpotFamily_eq_one`, `pmfStickBreakingMeasure_pmfBlindSpotFamily_eq_one`, `measureStickBreakingMeasure_bayesBlindSpotFamily_eq_one`, `finStickBreakingMeasure_simplexBlindSpot_eq_one`, `finStickBreakingMeasure_simplexBlindSpotFamily_eq_one` (`Measure.lean`, `FiniteStickBreaking.lean`) | Countable family `P` of strictly positive priors on countably infinite `X` (or finite `X` with `2 ≤ Fintype.card X` for the terminated stick-breaking measure `finStickBreakingMeasure hcard`). | Proves `stickBreakingMeasure (simplexBlindSpotFamily P) = 1`, transports to `PMF X` and `Measure X`, and constructs the terminated finite stick-breaking measure `finStickBreakingMeasure hcard` with `finStickBreakingMeasure hcard (simplexBlindSpotFamily P) = 1`. | `stickBreakingMeasure`, `pmfStickBreakingMeasure`, `measureStickBreakingMeasure`, `finStickBreakingMeasure` | Both countable-family extension (line 189) and terminated finite-state stick-breaking (lines 191–192) formalized unconditionally under standard Lean axioms. | FAITHFUL |
| Section 6 Summary (`main.tex:197–208`) | `bayesBlindSpotFamily_cardinality_baire_measure`, `bayesBlindSpotFamily_measure_cardinality_baire_measure`, `finiteState_bayesBlindSpot_contrast`, `bayesBlindSpotFamily_range_geometricNatSimplex_summary` (`Summary.lean`) | Countably infinite `X` and nonempty countable family `P` of strictly positive priors (or finite `X` with `2 ≤ Fintype.card X`). | Unifies the cardinality (`𝔠`), Baire-category/density/empty-interior, and stick-breaking probability-`1` conclusions for `simplexBlindSpotFamily P` and `bayesBlindSpotFamily P`, plus the finite-state contrast and concrete witness on `ℕ`. | `simplexBlindSpotFamily`, `bayesBlindSpotFamily`, `stickBreakingMeasure`, `finStickBreakingMeasure`, `geometricNatSimplex` | Jointly inhabited on `ℕ` by the explicit countably infinite geometric prior family `Set.range geometricNatSimplex`. | FAITHFUL |
| Section 7 Notes 1, 3, 4, 5 (`main.tex:212–220`) | `finiteSetRing_iUnion_mem`, `finiteSetAlgebra_toMeasurableSpace`, `finiteSetRing_addContent_iUnion_eq_tsum` (`Summary.lean`); `IsStrictlyCoherent`, `isPartitionCoarser_iff_sUnion` (`JeffreyConditioning.lean`) | Finite ring/algebra of sets (`MeasureTheory.IsSetRing C`, `C.Finite`), finitely additive content (`MeasureTheory.AddContent ℝ≥0∞ C`), strict coherence, and countable measurable partitions `E, F`. | Proves every finite algebra of subsets is closed under countable unions and defines a `MeasurableSpace` (Note 1), every finitely additive content on a finite algebra is countably additive (Note 1), and equivalence of block inclusion with `⋃₀` representation for coarser partitions (Note 5); Notes 3 and 4 documented in `JeffreyConditioning.lean`. | `MeasureTheory.IsSetRing`, `MeasureTheory.AddContent`, `IsStrictlyCoherent`, `IsCountableMeasurablePartition`, `IsPartitionCoarser` | Directly uses Mathlib's `IsSetRing` and `AddContent` carriers; zero extra axioms. | FAITHFUL |
