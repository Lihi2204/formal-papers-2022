# Formalization of *Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry* (`arXiv:2201.09991v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hussin Albahboh, Harry Gingold, and Jocelyn Quaintance, *Arrow Spaces: An
Approach to Inner Product Spaces and Affine Geometry* (`arXiv:2201.09991v1`).

## Formalization Notes

The notes below record three compiled-source statement discrepancies encountered while formalizing
Hussin Albahboh, Harry Gingold, and Jocelyn Quaintance, *Arrow Spaces: An Approach to Inner Product
Spaces and Affine Geometry* (`arXiv:2201.09991v1`, `HarryJocelynHussin2ndpaper2.tex`). Each item
is accompanied by a compiling counterexample on the canonical two-dimensional Euclidean model
`EuclideanSpace ℝ (Fin 2)` (instantiating `ArrowSpace (EuclideanSpace ℝ (Fin 2))`) and by the
corresponding amended theorem proved under standard Lean axioms.

---

### 1. Section 6, Theorem 47 (Eq. (6.7)) and Corollary 49 (Eq. (6.15))

- **Source location**: `HarryJocelynHussin2ndpaper2.tex`,
  lines 2299–2355 (Theorem 47, Eq. (6.7)) and lines 2368–2387 (Corollary 49, Eq. (6.15)),
  `arXiv:2201.09991v1`.
- **Note**: Theorem 47 assumes $\overrightarrow{K_1 P_1} \;\Re\; \overrightarrow{K_2 P_2}$
  and $\overrightarrow{P_1 L_1} \;\Re\; \overrightarrow{P_2 L_2}$ with disjoint point sets
  $\{P_1, K_1, L_1\}$ and $\{P_2, K_2, L_2\}$, and asserts the normalized ratio identity
  $$\frac{\langle \overrightarrow{K_1 L_1}, \overrightarrow{K_2 L_2} \rangle_A}{\|\overrightarrow{K_1 L_1}\|_A \|\overrightarrow{K_2 L_2}\|_A} = 1.$$
  Those hypotheses allow $\overrightarrow{P_1 L_1} = -\overrightarrow{K_1 P_1}$ (i.e., $K_1 = L_1$
  with $K_1 \neq P_1$, and $K_2 = L_2$ with $K_2 \neq P_2$), which arises naturally when adding
  opposite vectors $[\overrightarrow{AB}] +_V [-\overrightarrow{AB}]$ in Section 7 (Theorem 55).
  When $K_1 = L_1$, Lemma 46 gives $\|\overrightarrow{K_1 L_1}\|_A = \|\overrightarrow{K_2 L_2}\|_A = 0$,
  so the denominator $\|\overrightarrow{K_1 L_1}\|_A \|\overrightarrow{K_2 L_2}\|_A$ vanishes and
  the equivalence step between Eq. (6.7) and the unnormalized product identity Eq. (6.11)
  ($\langle \overrightarrow{K_1 L_1}, \overrightarrow{K_2 L_2} \rangle_A = \|\overrightarrow{K_1 L_1}\|_A \|\overrightarrow{K_2 L_2}\|_A$)
  requires $K_1 \neq L_1$. Likewise, Corollary 49's proof invokes Eq. (6.7) at Eq. (6.15), whereas
  for $K_1 = L_1$ the equivalence $\overrightarrow{K_1 L_1} \;\Re\; \overrightarrow{K_2 L_2}$ holds
  via the first clause ($K_1 = L_1$ and $K_2 = L_2$) of Definition 41 rather than the
  normalized-ratio clause.
- **Counterexample in Lean**:
  `Papers.arxiv_2201_09991.exists_degenerate_sum_counterexample_thm47` in
  `Papers/arxiv-2201.09991/Equivalence.lean` exhibits $K_1 = L_1 = 0$, $P_1 = e_0$,
  $K_2 = L_2 = e_1$, and $P_2 = e_0 + e_1$ in `EuclideanSpace ℝ (Fin 2)`, where all four summand
  arrows are non-degenerate, $\{P_1, K_1, L_1\} \cap \{P_2, K_2, L_2\} = \emptyset$,
  $\overrightarrow{K_1 P_1} \;\Re\; \overrightarrow{K_2 P_2}$, and
  $\overrightarrow{P_1 L_1} \;\Re\; \overrightarrow{P_2 L_2}$, while
  $\|\overrightarrow{K_1 L_1}\|_A \|\overrightarrow{K_2 L_2}\|_A = 0$.
- **Amended statements in Lean**:
  - Unnormalized product identity Eq. (6.11) without $K_1 \neq L_1$ or endpoint disjointness:
    `Papers.arxiv_2201_09991.arrowInner_add_eq_mul_norm_of_arrowEquiv`.
  - Normalized ratio identity Eq. (6.7) under $K_1 \neq L_1$ (dropping endpoint disjointness):
    `Papers.arxiv_2201_09991.arrowInner_div_norm_eq_one_of_arrowEquiv`.
  - Corollary 49 without $K_1 \neq L_1$ or endpoint disjointness:
    `Papers.arxiv_2201_09991.arrowEquiv_add_of_arrowEquiv`.

---

### 2. Section 8, Theorem 59 (Eq. (8.1))

- **Source location**: `HarryJocelynHussin2ndpaper2.tex`,
  lines 2915–2961 (Theorem 59, Eq. (8.1)), `arXiv:2201.09991v1`.
- **Note**: Given distinct points $O \neq G$ and any point $P \notin l_{OG}$, Theorem 59
  asserts that there exists a *unique* point $W \in l_{OG}$ satisfying
  $$\langle \overrightarrow{WO}, \overrightarrow{WP} \rangle_A = 0.$$
  Writing $\overrightarrow{OW} = (t)\overrightarrow{OG}$, the proof reduces this equation to the
  quadratic $t^2 \langle \overrightarrow{OG}, \overrightarrow{OG} \rangle_A - t \langle \overrightarrow{OG}, \overrightarrow{OP} \rangle_A = 0$,
  which always has the root $t = 0$ ($W = O$, since $\overrightarrow{OO}$ is orthogonal to every
  arrow by Proposition 6) in addition to the orthogonal-projection root
  $t = \langle \overrightarrow{OG}, \overrightarrow{OP} \rangle_A / \langle \overrightarrow{OG}, \overrightarrow{OG} \rangle_A$
  ($W = W_{\mathrm{proj}}$). Whenever $\langle \overrightarrow{OG}, \overrightarrow{OP} \rangle_A \neq 0$,
  both $W = O$ and $W = W_{\mathrm{proj}}$ are distinct points on $l_{OG}$ satisfying
  $\langle \overrightarrow{WO}, \overrightarrow{WP} \rangle_A = 0$.
- **Counterexample in Lean**:
  `Papers.arxiv_2201_09991.exists_counterexample_thm59_uniqueness` in
  `Papers/arxiv-2201.09991/AffineApplications.lean` exhibits $O = 0$, $G = e_0$, and
  $P = e_0 + e_1$ in `EuclideanSpace ℝ (Fin 2)` with $O \neq G$ and $P \notin l_{OG}$, where both
  $W_1 = 0 \in l_{OG}$ and $W_2 = e_0 \in l_{OG}$ ($W_1 \neq W_2$) satisfy
  $\langle \overrightarrow{W_i O}, \overrightarrow{W_i P} \rangle_A = 0$.
- **Amended statements in Lean**:
  - Unique orthogonal projection on $l_{OG}$ with respect to the line direction $\overrightarrow{OG}$
    ($\langle \overrightarrow{OG}, \overrightarrow{WP} \rangle_A = 0$, valid for all $P$):
    `Papers.arxiv_2201_09991.existsUnique_mem_lineThrough_inner_dir_eq_zero`.
  - Complete two-root characterization ($\langle \overrightarrow{WO}, \overrightarrow{WP} \rangle_A = 0 \iff W = O \lor W = \mathrm{lineOrthProj}\;O\;G\;P$):
    `Papers.arxiv_2201_09991.mem_lineThrough_inner_origin_eq_zero_iff`.
  - Repaired uniqueness on $l_{OG} \setminus \{O\}$ when
    $\langle \overrightarrow{OG}, \overrightarrow{OP} \rangle_A \neq 0$, and full-line uniqueness
    characterization:
    `Papers.arxiv_2201_09991.existsUnique_mem_lineThrough_ne_origin_inner_eq_zero` and
    `Papers.arxiv_2201_09991.existsUnique_mem_lineThrough_inner_origin_eq_zero_iff`.

---

### 3. Section 8, Theorem 60 (Eq. (8.5), Equality Condition in Cauchy–Schwarz)

- **Source location**: `HarryJocelynHussin2ndpaper2.tex`,
  lines 2964–2974 (Theorem 60, Eq. (8.5)), `arXiv:2201.09991v1`.
- **Note**: Theorem 60 proves the arrow Cauchy–Schwarz inequality
  $$\langle \overrightarrow{OG}, \overrightarrow{AB} \rangle_A^2 \le \langle \overrightarrow{OG}, \overrightarrow{OG} \rangle_A \langle \overrightarrow{AB}, \overrightarrow{AB} \rangle_A$$
  and states that equality holds if and only if $\overrightarrow{AB} =_A (s)\overrightarrow{OG}$
  for some $s \in \mathbb{R}$. Two cases separate arrow equality from Cauchy–Schwarz equality:
  1. By Definition 9, $(s)\overrightarrow{OG}$ always has tail $O$, whereas $\overrightarrow{AB}$
     has tail $A$. When $A \neq O$ and $\overrightarrow{AB}$ is a non-degenerate parallel translate
     of $\overrightarrow{OG}$, equality holds in Cauchy–Schwarz while
     $\overrightarrow{AB} \neq_A (s)\overrightarrow{OG}$ for every $s \in \mathbb{R}$ (in the proof
     on line 2977, $\overrightarrow{AB}$ is first translated to $\overrightarrow{OP}$ with tail $O$
     satisfying $\overrightarrow{AB} \;\Re\; \overrightarrow{OP}$, yielding
     $\overrightarrow{OP} =_A (s)\overrightarrow{OG}$, i.e.,
     $\overrightarrow{AB} \;\Re\; (s)\overrightarrow{OG}$).
  2. When $O = G$ and $A \neq B$ (even with $A = O$), both sides of Cauchy–Schwarz vanish, whereas
     $(s)\overrightarrow{OO} =_A \overrightarrow{OO}$ is degenerate for every $s \in \mathbb{R}$.
- **Counterexamples in Lean**:
  - Distinct tails ($O = 0$, $G = e_0$, $A = e_1$, $B = e_0 + e_1$ in `EuclideanSpace ℝ (Fin 2)`):
    `Papers.arxiv_2201_09991.exists_counterexample_thm60_distinct_tails` in
    `Papers/arxiv-2201.09991/AffineApplications.lean`.
  - Degenerate first arrow with shared tail ($O = G = A = 0$, $B = e_0$ in
    `EuclideanSpace ℝ (Fin 2)`):
    `Papers.arxiv_2201_09991.exists_counterexample_thm60_degenerate_first` in
    `Papers/arxiv-2201.09991/AffineApplications.lean`.
- **Amended statements in Lean**:
  - General sharp equality characterization ($O = G$ or $\exists s \in \mathbb{R},\; \overrightarrow{AB} \;\Re\; (s)\overrightarrow{OG}$, and equivalently $[\overrightarrow{AB}] = s \cdot [\overrightarrow{OG}]$ in `ArrowVector P`):
    `Papers.arxiv_2201_09991.arrowInner_sq_eq_mul_self_iff` and
    `Papers.arxiv_2201_09991.arrowInner_sq_eq_mul_self_iff_vector`.
  - Non-degenerate first arrow ($O \neq G$):
    `Papers.arxiv_2201_09991.arrowInner_sq_eq_mul_self_iff_arrowEquiv_smul`.
  - Shared tail $A = O$ with $O \neq G$ ($\exists s \in \mathbb{R},\; \overrightarrow{OB} =_A (s)\overrightarrow{OG}$):
    `Papers.arxiv_2201_09991.arrowInner_sq_eq_mul_self_same_tail_iff`.

## Source & Attribution

- **Title**: *Arrow Spaces: An Approach to Inner Product Spaces and Affine Geometry*
- **Author(s)**: Hussin Albahboh, Harry Gingold, Jocelyn Quaintance
- **Copyright**: Copyright © 2022 Hussin Albahboh, Harry Gingold, Jocelyn Quaintance (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09991 (`arXiv:2201.09991v1`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, axioms, lemmas, propositions, theorems, and corollaries of Sections 1–8 of
`arXiv:2201.09991v1` are formalized inside `namespace Papers.arxiv_2201_09991` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized
pillars or open-conjecture assumptions:

- **Axiomatic arrow spaces & real inner-product-space models**: Starting from ordered point pairs
  `Arrow P` with head-to-tail partial addition (`Arrow.Composable`, `Arrow.add`, `Arrow.add?`),
  endpoint reversal (`Neg (Arrow P)`), pre-inner product (`PreArrowSpace P`), real scalar
  multiplication (`ScalarArrowSpace P`), and parallel-arrow equivalence and translation
  (`ArrowSpace P`), every real inner product space `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`
  is shown to instantiate `PreArrowSpace E`, `ScalarArrowSpace E`, and `ArrowSpace E`.
- **Lines and one-dimensional parallel postulate**: Parametric lines `lineThrough A B` satisfy a
  canonical coordinate bijection `lineEquivReal : ℝ ≃ ↥(lineThrough A B)` (deriving Axiom 3 of the
  preprint directly from `ScalarArrowSpace P`), unique line determination through any two distinct
  points, betweenness characterizations, and an induced `ArrowSpace ↥(lineThrough O Q)` structure
  in which Axioms 4 and 5 hold as theorems of `ScalarArrowSpace P`.
- **Canonical Mathlib vector, inner-product, and affine-torsor bridges**: Quotient equivalence
  classes `ArrowVector P` carry canonical `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`, and
  `InnerProductSpace ℝ` instances (`arrowVectorLinearIsometryEquiv : ArrowVector E ≃ₗᵢ[ℝ] E`), and
  the point space `ArrowAffineSpace P` carries `MetricSpace`, `AddTorsor (ArrowVector P)`, and
  `NormedAddTorsor (ArrowVector P)` instances identifying the paper's coordinate-free `barycenter`
  with Mathlib's `Finset.affineCombination`.
- **Statement repairs**: Three statement-level edge cases in Sections 6 and 8 (the zero-sum case
  $K_1 = L_1$ in the normalized ratio of Theorem 47, the extra origin root $W = O$ in Theorem 59,
  and distinct-tail / degenerate-arrow cases in the Cauchy–Schwarz equality condition of
  Theorem 60) are documented in `## Formalization Notes` with compiling counterexamples on
  `EuclideanSpace ℝ (Fin 2)` alongside sharp amended theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2201.09991v1`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Sections 1–2: Introduction & Arrow Spaces | `Papers/arxiv-2201.09991/Basic.lean` | `Arrow`, `Arrow.Composable`, `Arrow.add`, `Arrow.add?`, `PreArrowSpace`, `arrowNorm`, `ScalarArrowSpace`, `SameDirection`, `OppositeDirection`, `ArePerpendicular`, `eq_of_smul_eq_smul`, `instScalarArrowSpaceOfInner` |
| Sections 3–4: Comparisons & Similarities with Vector Spaces | `Papers/arxiv-2201.09991/Comparison.lean` | `neg_mkArrow_ne_neg_one_smul`, `not_forall_composable`, `add_mkArrow_ne_comm`, `some_smul_add_ne_smul_add?_smul`, `some_add_smul_eq_smul_add?_smul_iff`, `add?_assoc`, `eq_of_norm_eq_and_inner_div_eq_one`, `instMulActionRealArrow`, `existsUnique_left_add_id`, `existsUnique_right_add_inv` |
| Section 5: Lines in an Arrow Space | `Papers/arxiv-2201.09991/Lines.lean` | `lineThrough`, `IsLine`, `lineEquivReal`, `Between`, `between_iff_on_line`, `sameDirection_collinear_characterization`, `oppositeDirection_collinear_characterization`, `existsUnique_line_containing`, `instScalarArrowSpaceLine`, `LineArrowEquiv`, `equivalence_lineArrowEquiv`, `existsUnique_parallel_arrow_on_lineThrough` |
| Section 6: An Equivalence Relation on Arrow Space | `Papers/arxiv-2201.09991/Equivalence.lean` | `ArrowEquiv`, `ArrowSpace`, `equivalence_arrowEquiv`, `ArrowVector`, `translateFromTail`, `translateToHead`, `vectorAddAt`, `vectorAddAt_eq_vectorAddAt`, `arrowEquiv_add_of_arrowEquiv`, `ArrowEquiv.smul`, `instArrowSpaceOfInner`, `exists_degenerate_sum_counterexample_thm47` |
| Section 7: Equivalence Classes of Arrows as a Vector Space | `Papers/arxiv-2201.09991/VectorSpace.lean` | `instAddCommGroupArrowVector`, `instModuleRealArrowVector`, `instNormedAddCommGroupArrowVector`, `instInnerProductSpaceArrowVector`, `instArrowSpaceLine`, `arrowVectorLinearIsometryEquiv`, `ArrowAffineSpace`, `instNormedAddTorsorArrowAffineSpace` |
| Section 8: Applications to Affine Geometry | `Papers/arxiv-2201.09991/AffineApplications.lean` | `lineOrthProj`, `existsUnique_mem_lineThrough_inner_dir_eq_zero`, `mem_lineThrough_inner_origin_eq_zero_iff`, `arrowInner_sq_le_mul_self`, `arrowInner_sq_eq_mul_self_iff`, `existsUnique_barycenter_at_origin`, `barycenter_eq_of_sum_eq_one`, `barycenter`, `IsBarycentricCoords`, `toArrowAffine_barycenter_eq_affineCombination` |
| Umbrella Export | `Papers/arxiv-2201.09991.lean` | Re-exports all six modules of `Papers.arxiv_2201_09991` |
