# Exel-Pardo Algebras of Self-Similar $k$-Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hossein Larki, *Exel-Pardo algebras of self-similar $k$-graphs*
(`arXiv:2202.06906v2`).

## Source & Attribution

- **Title**: *Exel-Pardo algebras of self-similar $k$-graphs*
- **Author(s)**: Hossein Larki
- **Copyright**: Copyright © 2022 Hossein Larki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06906 (`arXiv:2202.06906v2`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All numbered definitions, lemmas, propositions, theorems, and corollaries in Sections 1–6 of the
compiled source (`main.tex`, lines 1–741) are formalized in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 6, the concluding Remark 6.9 (`main.tex:671-675`) claims without proof that the
groupoid $1$-cocycle $c : \mathcal{G}_{G, \Lambda} \to Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}}
\mathbb{Z}^k$ induces a $\Gamma$-grading on $A_R(\mathcal{G}_{G, \Lambda})$. As documented under
`## Formalization Notes` below, this fails for general pseudo-free self-similar $k$-graphs
(counterexample: the binary odometer, where $c$ is not continuous into discrete $\Gamma$), and
holds once continuity of $c$ is assumed. Both the counterexample
(`remark69_not_spanning_odometer`, `remark69_isEmpty_directSumDecomposition_odometer`), the joint
main-theorem non-vacuity witnesses (`instSingleVertexKGraphOdometer`,
`odometerSelfSimilar_phi_surjective`, `odometerSelfSimilar_isGAperiodic`,
`exists_joint_main_theorems_witness`), and the sharp repair
(`SteinbergAlgebra.gammaHomogSubmodule_directSumDecomposition_of_continuous`) are formalized in
`Papers/arxiv_2202_06906/Remark69Counterexample.lean`. All numbered results in the paper are
independent of Remark 6.9 and are proved faithfully (with `[Nontrivial R]` explicit in Lemma 2.8
and Theorem 6.8 where $1 \neq 0$ is required, the canonical `[pin13, Definition 3.1]`
orthogonality $s_\mu^* s_\nu = 0$ for $d(\mu) = d(\nu)$, $\mu \neq \nu$, the standard no-source
condition $v\Lambda^{e_i} \neq \emptyset$ for all $i$, and Theorem 3.6 mapping $u_g \mapsto
t_{(v_0, g)}$ as in `main.tex:330`).

## Module Structure

All declarations live inside `namespace Papers.arxiv_2202_06906` and are re-exported by
`Papers/arxiv_2202_06906.lean`.

| Module | Paper Section | Key Contents |
|---|---|---|
| `Defs.lean` | §1.1 | Degree monoid $\mathbb{N}^k$ / group $\mathbb{Z}^k$, row-finite $k$-graphs without sources (`KGraph`), $\Omega_k$, infinite paths $\Lambda^\infty$ (`KGraph.InfinitePath`), minimal extensions $\Lambda^{\mathrm{min}}(\mu, \nu)$. |
| `Families.lean` | §2.1 | Kumjian-Pask $\Lambda$-families (Def 2.1, `IsKumjianPaskFamily`), self-similar $k$-graphs (Def 2.2, `SelfSimilarKGraph`, Remarks 2.3–2.4), action $G \curvearrowright \Lambda^\infty$, Exel-Pardo families (Def 2.5, `IsExelPardoFamily`), Lemma 2.6. |
| `ExelPardoAlgebra.lean` | §2.2 | Formal symbols $S$, words $X = w(S)$, free $*$-algebra $\mathbb{F}_R(X)$, relation ideal $I$, universal Exel-Pardo $*$-algebra $\mathrm{EP}_R(G, \Lambda)$ (`ExelPardoAlgebra`), spanning set (Prop 2.7, `ExelPardoAlgebra.span_monomials_eq_top`). |
| `UnitalCase.lean` | §2.3 | Adjointable endomorphisms, infinite-path representation (`ExelPardoAlgebra.infinitePathRep`), non-degeneracy (`ExelPardoAlgebra.smul_s_ne_zero`, `ExelPardoAlgebra.smul_u_ne_zero`), unitality iff $\Lambda^0$ is finite (Lemma 2.8), finite-vertex presentation (Prop 2.9). |
| `BoundaryQuotient.lean` | §3 (Part 1) | Constructible right ideals $\mathcal{J}(S)$, foundation sets, boundary quotient $*$-algebra $\mathcal{Q}_R^{\mathrm{alg}}(S)$ (Def 3.1, `BoundaryQuotientAlgebra`), Zappa-Szép product $\Lambda \bowtie G$ (Def 3.2), Remark 3.3, Lemmas 3.4 & 3.5. |
| `ZappaSzep.lean` | §3 (Part 2) | $R$-algebra $*$-isomorphism $\mathrm{EP}_R(G, \Lambda) \simeq_\star \mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$ for single-vertex self-similar $k$-graphs with surjective $\varphi(\cdot, \mu)$ (Theorem 3.6, `exelPardoStarAlgEquivBoundaryQuotient`). |
| `GradedUniqueness.lean` | §4 | $\mathbb{Z}^k$-grading on $\mathrm{EP}_R(G, \Lambda)$ (Lemma 4.1, `ExelPardoAlgebra.directSumDecomposition`) and the Graded Uniqueness Theorem (Theorem 4.2, `ExelPardoAlgebra.graded_uniqueness`, `ExelPardoAlgebra.graded_uniqueness_of_decomposition`). |
| `SteinbergGroupoid.lean` | §5 (Part 1a) | Tail group $Q(\mathbb{N}^k, G)$, shift automorphisms $\mathcal{T}_z$, semidirect product $\Gamma = Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k$, pseudo-freeness (Def 5.1, `SelfSimilarKGraph.IsPseudoFree`), groupoid $\mathcal{G}_{G, \Lambda}$ (Def 5.2, `EPGroupoid`), basic bisection disjointness (Lemma 5.4). |
| `SteinbergTopology.lean` | §5 (Part 1b) | Cylinder topology on $\Lambda^\infty$, ample Hausdorff topology on $\mathcal{G}_{G, \Lambda}$, compactness via Tychonoff, clopen unit space, compact open bisections (`IsCompactOpenBisection`). |
| `SteinbergAlgebra.lean` | §5 (Part 1c), §6 | Steinberg $*$-algebra $A_R(\mathcal{G}_{G, \Lambda})$ (Def 5.3, `SteinbergAlgebra`), $\mathbb{Z}^k$-grading, $*$-isomorphism $\mathrm{EP}_R(G, \Lambda) \simeq_\star A_R(\mathcal{G}_{G, \Lambda})$ (Theorem 5.5, `exelPardoStarAlgEquivSteinberg`), conditional expectation $\mathcal{E}$ (`ExelPardoAlgebra.condExp`). |
| `KumjianPaskEmbedding.lean` | §5 (Part 2a) | Kumjian-Pask algebra $\mathrm{KP}_R(\Lambda)$ (`KumjianPaskAlgebra`), graded uniqueness (`KumjianPaskAlgebra.graded_uniqueness`), $*$-subalgebra embedding $\mathrm{KP}_R(\Lambda) \hookrightarrow \mathrm{EP}_R(G, \Lambda)$ (Corollary 5.7, `kpEmbed_injective`), enveloping $C^*$-algebra $\mathcal{O}_{G, \Lambda}$ (`ExelPardoCStarAlgebra`). |
| `CuntzKriegerUniqueness.lean` | §5 (Part 2b) | Left regular $*$-representation on $\ell^2(\mathcal{G}_{G, \Lambda})$, dense $*$-subalgebra embedding $\mathrm{EP}_{\mathbb{C}}(G, \Lambda) \hookrightarrow \mathcal{O}_{G, \Lambda}$ (Corollary 5.6, `epComplex_dense_subalgebra_of_cstarAlgebra`), topologically principal groupoids (Def 5.8), $G$-aperiodicity (Def 5.9), Steinberg uniqueness, Cuntz-Krieger Uniqueness Theorem (Theorem 5.10, `ExelPardoAlgebra.cuntzKrieger_uniqueness`). |
| `IdealPrelims.lean` | §6 (Part 1) | Two-sided self-adjoint ideals (`StarTwoSidedIdeal`), $\mathbb{Z}^k$-graded ideals and quotient gradings, $G$-hereditary and $G$-saturated vertex subsets (Def 6.2), complementary self-similar $k$-graph $(G, \Lambda \setminus \Lambda H)$ (Lemma 6.5). |
| `IdealStructure.lean` | §6 (Part 2) | Diagonal-invariant and basic ideals (Def 6.1), Lemmas 6.3, 6.4, and 6.6, quotient $*$-isomorphism $\mathrm{EP}_R(G, \Lambda \setminus \Lambda H) \simeq_\star \mathrm{EP}_R(G, \Lambda) / I_H$ (Prop 6.7, `complSubgraphEquivQuotient`), bijection between $G$-saturated $G$-hereditary subsets and basic, $\mathbb{Z}^k$-graded, diagonal-invariant ideals (Theorem 6.8, `idealBijection`). |
| `Remark69Counterexample.lean` | §6 (Remark 6.9) | Binary odometer counterexample (`odometerSelfSimilar_isPseudoFree`, `not_continuous_gammaCocycle_odometer`, `remark69_not_spanning_odometer`, `remark69_isEmpty_directSumDecomposition_odometer`), non-vacuity witnesses (`instSingleVertexKGraphOdometer`, `odometerSelfSimilar_phi_surjective`, `odometerSelfSimilar_isGAperiodic`), and sharp repair under continuity of $c$ (`SteinbergAlgebra.gammaHomogSubmodule_directSumDecomposition_of_continuous`). |
| `SourceDiscrepancies.lean` | §1.1 (v1), §2.1, §2.3 | Explicit counterexamples witnessing the literal formulation discrepancies in Definition 2.1 (`def21_literal_not_implies_ck3_orth`, `def21_literal_boundaryQuotient_orth`), Remark 2.4 (`remark24_literal_false`), Proposition 2.9 (`prop29_literal_not_implies_u_one`), and the v1-only Section 1.1 source-definition wording (`noSource_literal_collapses_kpFamily`, already fixed in `arXiv:2202.06906v2`). |

## Main Results Index

- **Lemma 2.6** (`main.tex:189`): `IsExelPardoFamily.source_eq_of_s_mul_u_mul_star_s_ne_zero`
- **Proposition 2.7** (`main.tex:209`): `ExelPardoAlgebra.span_monomials_eq_top`
- **Lemma 2.8** (`main.tex:236`): `ExelPardoAlgebra.isUnital_iff_finite_vertices`
- **Proposition 2.9** (`main.tex:246`): `ExelPardoAlgebra.isUnitalExelPardoFamily`, `ExelPardoAlgebra.liftUnital`
- **Lemma 3.4** (`main.tex:296`): `mem_constructibleRightIdeals_zappaSzep_iff`, `constructibleRightIdeals_zappaSzep_eq`, `isFoundationSet_zappaSzep_iff`
- **Lemma 3.5** (`main.tex:311`): `inter_cylinderUnion_eq`, `inter_cylinderUnion_eq_cylinderUnion`
- **Theorem 3.6** (`main.tex:324`): `exelPardoStarAlgEquivBoundaryQuotient`
- **Lemma 4.1** (`main.tex:386`): `ExelPardoAlgebra.directSumDecomposition`
- **Theorem 4.2 (Graded Uniqueness)** (`main.tex:398`): `ExelPardoAlgebra.graded_uniqueness`, `ExelPardoAlgebra.graded_uniqueness_of_decomposition`
- **Lemma 5.4** (`main.tex:483`): `SelfSimilarKGraph.IsPseudoFree.basicSet_disjoint_of_ne`
- **Theorem 5.5 (Steinberg Algebra Model)** (`main.tex:491`): `exelPardoStarAlgEquivSteinberg`
- **Corollary 5.6** (`main.tex:513`): `epComplex_dense_subalgebra_of_cstarAlgebra`
- **Corollary 5.7** (`main.tex:519`): `kpEmbed_injective`, `kpEmbedEquivRange`
- **Theorem 5.10 (Cuntz-Krieger Uniqueness)** (`main.tex:542`): `ExelPardoAlgebra.cuntzKrieger_uniqueness`
- **Lemma 6.3** (`main.tex:581`): `isGHereditary_verticesOfIdeal`, `isGSaturated_verticesOfIdeal`
- **Lemma 6.4** (`main.tex:589`): `idealOfVertices_eq_span`, `isGradedIdeal_idealOfVertices`, `isDiagonalInvariant_idealOfVertices`
- **Lemma 6.5** (`main.tex:607`): `SelfSimilarKGraph.IsPseudoFree.complSubgraph`
- **Lemma 6.6** (`main.tex:615`): `mem_iff_smul_s_mem_idealOfVertices`, `isBasicIdeal_idealOfVertices`
- **Proposition 6.7** (`main.tex:638`): `complSubgraphEquivQuotient`
- **Theorem 6.8 (Ideal Correspondence)** (`main.tex:654`): `idealBijection`
- **Remark 6.9 (Counterexample & Repair)** (`main.tex:671`): `remark69_not_spanning_odometer`, `SteinbergAlgebra.gammaHomogSubmodule_directSumDecomposition_of_continuous`

## Formalization Notes

### Remark 6.9 (`main.tex:671-675`, `arXiv:2202.06906v2`; also noted at `main.tex:102, 560`)

- **Claimed statement:** Let $(G, \Lambda)$ be a pseudo-free self-similar $k$-graph,
  $\mathcal{G}_{G, \Lambda}$ its associated ample groupoid, and
  $\Gamma := Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k$. Remark 6.9 defines the
  groupoid $1$-cocycle $c : \mathcal{G}_{G, \Lambda} \to \Gamma$ by $c(x; \gamma; y) := \gamma$,
  and states (citing Clark–Exel–Pardo `[cla18, Proposition 5.1]`) that $c$ induces a
  $\Gamma$-grading on $A_R(\mathcal{G}_{G, \Lambda}) \cong \mathrm{EP}_R(G, \Lambda)$ with
  homogeneous components
  $$A_\gamma := \mathrm{span}_R \{1_V : V \subseteq c^{-1}(\gamma) \text{ is a compact open bisection}\}.$$
- **Counterexample:** While $c : \mathcal{G}_{G, \Lambda} \to \Gamma$ is an algebraic groupoid
  $1$-cocycle (`Papers.arxiv_2202_06906.EPGroupoid.gammaCocycle_comp`), `[cla18, Proposition 5.1]`
  requires $c$ to be continuous into discrete $\Gamma$ (i.e., locally constant on
  $\mathcal{G}_{G, \Lambda}$). On the standard binary odometer ($k = 1$, $G = \mathbb{Z}$,
  $\Lambda = \{0, 1\}^*$ with single vertex $v$ and binary addition with carry:
  $1 \cdot 0 = 1$, $\varphi(1, 0) = 0$; $1 \cdot 1 = 0$, $\varphi(1, 1) = 1$), which is a
  pseudo-free self-similar $1$-graph (`Papers.arxiv_2202_06906.odometerSelfSimilar_isPseudoFree`),
  at $y = 1^\infty$ we have $\varphi(1, 1^n) = 1$ for all $n \in \mathbb{N}$, so
  $\alpha := (0^\infty;\, ([1], 0);\, 1^\infty) \in Z(v, 1, v)$ has $c(\alpha) = ([1], 0)$,
  whereas every basic open neighborhood of $\alpha$ contains points
  $\beta_N := (0^N 1 0^\infty;\, ([0], 0);\, 1^N 0^\infty)$ with
  $c(\beta_N) = ([0], 0) \neq c(\alpha)$. Hence $c$ is not continuous into discrete $\Gamma$
  (`Papers.arxiv_2202_06906.not_continuous_gammaCocycle_odometer`), no compact open bisection
  $V \subseteq c^{-1}(\gamma)$ contains $\alpha$, and for every nontrivial commutative $*$-ring $R$
  we have $1_{Z(v, 1, v)} \notin \bigvee_{\gamma \in \Gamma} A_\gamma$ and no
  `DirectSum.Decomposition` of $A_R(\mathcal{G}_{G, \Lambda})$ into $(A_\gamma)_{\gamma \in \Gamma}$
  exists (`Papers.arxiv_2202_06906.remark69_not_spanning_odometer`,
  `Papers.arxiv_2202_06906.remark69_iSup_ne_top_odometer`,
  `Papers.arxiv_2202_06906.remark69_isEmpty_directSumDecomposition_odometer`, with concrete
  $R = \mathbb{Z}$ witness
  `Papers.arxiv_2202_06906.exists_nontrivial_pseudoFree_counterexample_remark69`).
- **Sharp repair and scope impact:** Assuming continuity of $c : \mathcal{G}_{G, \Lambda} \to \Gamma$
  into discrete $\Gamma$ restores the $\Gamma$-grading: the submodules $A_\gamma$ form a
  `DirectSum.Decomposition` of $A_R(\mathcal{G}_{G, \Lambda})$
  (`Papers.arxiv_2202_06906.SteinbergAlgebra.gammaHomogSubmodule_directSumDecomposition_of_continuous`),
  realized e.g. on trivial-action self-similar $k$-graphs
  (`Papers.arxiv_2202_06906.trivialOdometer_gammaDirectSumDecomposition`). All numbered lemmas,
  propositions, theorems, and corollaries in Sections 1–6 (including Theorems 3.6, 4.2, 5.5, 5.10,
  and 6.8; joint non-vacuity witness in
  `Papers.arxiv_2202_06906.exists_joint_main_theorems_witness`) are independent of Remark 6.9 and
  hold as formalized.

### Minor Literal Formulation Repairs (`Papers/arxiv_2202_06906/SourceDiscrepancies.lean`)

1. **Definition 2.1 (`main.tex:123-131`, `arXiv:2202.06906v2`):**
   Item (KP3) prints only the diagonal relation $s_\mu^* s_\mu = s_{s(\mu)}$, omitting the
   off-diagonal orthogonality $s_\mu^* s_\nu = 0$ for distinct paths $\mu \neq \nu$ of equal degree
   $d(\mu) = d(\nu)$ from the cited `[pin13, Definition 3.1]` (which is then used at
   `main.tex:371, 419`). Over a general commutative $*$-ring (unlike $C^*$-algebras), the literal
   relations do not imply $s_\mu^* s_\nu = 0$, as witnessed on the single-vertex $3$-loop $1$-graph
   over $\mathbb{Z}/2\mathbb{Z}$ (`Papers.arxiv_2202_06906.def21_literal_not_implies_ck3_orth`,
   contrasted with boundary-quotient orthogonality in
   `Papers.arxiv_2202_06906.def21_literal_boundaryQuotient_orth`). The formalization includes the
   canonical `[pin13, Definition 3.1]` off-diagonal relation `IsKumjianPaskFamily.ck3_orth`.
2. **Proposition 2.9 (`main.tex:246-257`, `arXiv:2202.06906v2`):**
   In the finite-vertex presentation, the identity $u_{e_G} = \sum_{v \in \Lambda^0} s_v$ tying the
   group identity $u_{e_G}$ to the vertex projections is omitted from items (1)–(3). Without it, a
   unital $*$-algebra can realize $s_\mu = (0, 1)$ and $u_g = (1, 1)$ in $\mathbb{Z} \times
   \mathbb{Z}$ with $u_1 \neq \sum_v s_v$ and no induced homomorphism from $\mathrm{EP}_\mathbb{Z}$
   (`Papers.arxiv_2202_06906.prop29_literal_not_implies_u_one`). The formalization includes
   `IsUnitalExelPardoFamily.u_one : u 1 = ∑ v ∈ hfin.toFinset, s v`.
3. **Section 1.1 (`arXiv:2202.06906v1` only; already corrected in `arXiv:2202.06906v2`):**
   In `arXiv:2202.06906v1`, a source was defined as a vertex $v \in \Lambda^0$ with
   $v\Lambda^{e_i} = \emptyset$ for *all* $1 \le i \le k$ rather than for *some* $1 \le i \le k$;
   this has already been corrected to "for some $1 \le i \le k$" in `arXiv:2202.06906v2`
   (`main.tex:109`). For completeness, `SourceDiscrepancies.lean` retains the verification that the
   v1 wording would force every Kumjian-Pask family to vanish identically via (KP4) on the
   degenerate $2$-graph $\mathbb{N}$ with $d(m) = (m, 0)$
   (`Papers.arxiv_2202_06906.degenerateTwo_not_literal_source`,
   `Papers.arxiv_2202_06906.noSource_literal_collapses_kpFamily`). The formalization uses the
   standard Kumjian-Pask no-source condition $v\Lambda^n \neq \emptyset$ for all $v \in \Lambda^0$
   and $n \in \mathbb{N}^k$ (`KGraph.rowSlice_nonempty`), matching `arXiv:2202.06906v2`.
4. **Remark 2.4 (`main.tex:155-157`, `arXiv:2202.06906v2`):**
   The remark states $\varphi(g, \mu) \cdot v = g \cdot v$ for all $v \in \Lambda^0$ and
   $\mu \in \Lambda$ (citing `[li18, Lemma 3.5(ii)]`, where $|\Lambda^0| = 1$). On multi-vertex
   self-similar $k$-graphs, this holds at $v = s(\mu)$ (`SelfSimilarKGraph.phi_act_s`) but can fail
   at vertices $v \neq s(\mu)$ (`Papers.arxiv_2202_06906.remark24_literal_false`).
5. **Typographical slips fixed to match the paper's proofs:** Lemma 3.5 (`main.tex:313`) prints
   $\{\nu_i, \ldots, \nu_{l'}\}$ for $\{\nu_1, \ldots, \nu_{l'}\}$ (matching `main.tex:317-319`),
   and Theorem 3.6 (`main.tex:325`) prints $\pi(u_g) = q_{(v, g)}$ for $\pi(u_g) = t_{(v, g)}$
   (matching `main.tex:330, 345, 353`).
