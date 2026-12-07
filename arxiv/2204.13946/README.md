# Formalization of `arxiv-2204.13946`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Group equations with abelian predicates** by Laura Ciobanu and Albert
Garreta ([arXiv:2204.13946v1](https://arxiv.org/abs/2204.13946v1)).

## Formalization Notes

The notes below record every mathematical discrepancy identified between the informal source
`main__1_.tex` (*Group equations with abelian predicates*, Laura Ciobanu and Albert Garreta,
arXiv:2204.13946v1) and our machine-checked Lean 4 formalization under
`Papers/arxiv_2204_13946/`.

---

### Note 1 — Missing Alphabet Size Hypothesis in Büchi–Senger Theorem (Theorem 3.1)

1. **Source location**: Section 3, Theorem 3.1 (lines 555–557), stating that
   $\mathcal{DP}(\Sigma^*, \mathrm{ab})$ and $\mathcal{DP}(\Sigma^*, \{\|\cdot\|_i\}_i)$ are
   undecidable without restricting $|\Sigma|$.
2. **Counterexample explanation**: When $|\Sigma| = 0$ ($\Sigma = \mathtt{Empty}$),
   $\Sigma^* = \{1\}$ is trivial, so word equations with abelianisation or letter-count constraints
   are trivially decidable. Even when $|\Sigma| = 1$, $\Sigma^* \cong (\mathbb{N}, +)$ is
   commutative, the Parikh map $\mathrm{ab} : \Sigma^* \to \mathbb{N}$ is injective, and systems
   reduce to linear Diophantine feasibility / Presburger arithmetic. Thus $|\Sigma| \ge 2$ is
   necessary for undecidability.
3. **Lean counterexample**:
   - `Papers.arxiv_2204_13946.FreeMonoids.buchi1_erratum_disproof_empty` (explicit
     `ComputablePred` decidability witness for both abelianisation and letter-count constraints on
     `Empty`, i.e., $|\Sigma| = 0$);
   - `Papers.arxiv_2204_13946.FreeMonoids.buchi1_subsingleton_comm_and_ab_inj` (structural witness
     for any `Subsingleton A`, i.e., $|\Sigma| \le 1$, showing `FreeMonoid A` is commutative and
     the abelianisation map is injective),
   both in [`Papers/arxiv_2204_13946/FreeMonoids.lean`](Papers/arxiv_2204_13946/FreeMonoids.lean)
   (built on `PaperLib.GroupTheory.Equations.BuchiSenger`).
4. **Formalized statement**: `Papers.arxiv_2204_13946.FreeMonoids.buchi1_ab` and
   `Papers.arxiv_2204_13946.FreeMonoids.buchi1_count` in
   [`Papers/arxiv_2204_13946/FreeMonoids.lean`](Papers/arxiv_2204_13946/FreeMonoids.lean), adding
   `hcard : 2 ≤ Nat.card A`.

---

### Note 2 — Missing Complementary-Generator Hypothesis in Exponent-Sum Lemmas (Lemmas 2.4, 2.6, and 2.7)

1. **Source location**: Section 2, Lemma 2.4 (lines 247–256), Lemma 2.6 (lines 276–307), and
   Lemma 2.7 (lines 312–318), which assume only that $s \in S$ is abelian-primitive in
   $G = \langle S \rangle$ (`Papers.arxiv_2204_13946.IsAbelianPrimitive (P.val s)`), without requiring the
   complementary direct factor $H \le G^{\mathrm{ab}}$ to contain $\mathrm{ab}(S \setminus \{s\})$.
   (Additionally, line 295 inside the proof of Lemma 2.6 writes `$c_g \in G'$` as a minor typo for
   `$c_g \in G$`.)
2. **Counterexample explanation**: Let $G = (\mathbb{Z}, +)$ with generating set $S = \{1, 2\}$ and
   $s = 1$. Since $G^{\mathrm{ab}} = \mathbb{Z}$, $s = 1$ generates a $\mathbb{Z}$-factor
   ($H = \{0\}$) and is abelian-primitive. However:
   - For $g = 1$, both $w_1 = x_1$ and $w_2 = x_2 x_1^{-1}$ represent $g$ with minimal
     $|w|_s$-absolute value $1$, yet $|w_1|_s = 1 \neq -1 = |w_2|_s$ (violating Lemma 2.4).
   - For $g = 2$, the unique decomposition $g = 1^{t_g} \cdot c_g$ with $\mathrm{ab}(c_g) \in \{0\}$
     has $t_g = 2$, whereas the minimal-absolute-value preimage $x_2$ gives $|g|_s = 0 \neq 2$
     (violating Lemma 2.6).
   - For $g_1 = 1$, $|g_1|_s \in \{\pm 1\}$ while
     $|g_1 + g_1|_s = |2|_s = 0 \neq |g_1|_s + |g_1|_s$ (violating Lemma 2.7).
3. **Lean counterexample**: `Papers.arxiv_2204_13946.not_well_def_expSum_of_isAbelianPrimitive`,
   `Papers.arxiv_2204_13946.not_equivalences_of_isAbelianPrimitive`, and
   `Papers.arxiv_2204_13946.not_isHom_exponentSum_of_isAbelianPrimitive` in
   [`Papers/arxiv_2204_13946/Preliminaries.lean`](Papers/arxiv_2204_13946/Preliminaries.lean).
4. **Formalized statement**: `Papers.arxiv_2204_13946.expSum_eq_of_isAbelianPrimitiveGen`,
   `Papers.arxiv_2204_13946.existsUnique_decomp_of_isAbelianPrimitiveGen`, and
   `Papers.arxiv_2204_13946.exponentSumHom` / `Papers.arxiv_2204_13946.exponentSum_mul` in
   [`Papers/arxiv_2204_13946/Preliminaries.lean`](Papers/arxiv_2204_13946/Preliminaries.lean),
   assuming `Papers.arxiv_2204_13946.IsAbelianPrimitiveGen P s` (which additionally requires
   $\forall i \neq s,\ \mathrm{ab}(P.\mathrm{val}\ i) \in H$).

---

### Note 3 — Omitted Finite-Abelianisation Hypothesis in First Sentence of Theorem C

1. **Source location**: Section 1, Theorem C (lines 163–169), whose first sentence states: *"Let
   $G$ be a group where the $\mathcal{DP}$ with recognisable constraints is decidable. Then
   $\mathcal{DP}(G, \mathrm{ab})$ is decidable."*
2. **Counterexample explanation**: The free group $F_2 = F(\{a, b\})$ has decidable Diophantine
   problem with recognisable (even rational) constraints by Makanin / Schulz /
   Diekert–Gutiérrez–Hagenah, yet $\mathcal{DP}(F_2, \mathrm{ab})$ is undecidable (Theorem 3.3).
   The preceding prose (line 161) and Proposition 4.2 (lines 656–658) explicitly include the
   hypothesis that $G^{\mathrm{ab}}$ is finite.
3. **Lean counterexample**: `Papers.arxiv_2204_13946.FreeGroups.fin2_not_isDecidableDPAb` in
   [`Papers/arxiv_2204_13946/FreeGroups.lean`](Papers/arxiv_2204_13946/FreeGroups.lean) (for
   undecidability of $\mathcal{DP}(F_2, \mathrm{ab})$ despite decidability of
   $\mathcal{DP}(F_2, \mathrm{rec})$).
4. **Formalized statement**: `Papers.arxiv_2204_13946.FiniteAbelianization.thmC_finiteAb_reducible`
   in [`Papers/arxiv_2204_13946/FiniteAbelianization.lean`](Papers/arxiv_2204_13946/FiniteAbelianization.lean),
   carrying `[Finite (Abelianization G)]` faithfully matching Proposition 4.2.

---

### Note 4 — Biorthogonality Assumption in Lemmas 5.2 and 5.3

1. **Source location**: Section 5, Lemma 5.2 (lines 767–770) and Lemma 5.3 (lines 782–800), which
   take distinct abelian-primitive elements $s_1 \neq s_2$ (resp. $\{s_1, \dots, s_t\}$) and
   implicitly assume biorthogonality $|s_j|_{s_i} = \delta_{ij}$ so that $s_1 \in K_{s_2}$,
   $s_2 \in K_{s_1}$, and multiplication/powers satisfy $|s_1 s_2^{t_1}|_{s_1} = 1$,
   $|s_1 s_2^{t_1}|_{s_2} = t_1$.
2. **Counterexample explanation**: In $G = (\mathbb{Z}, +)$, the elements $s_1 = 1$ and $s_2 = -1$
   are distinct and individually abelian-primitive (with homomorphisms $\varphi_1(x) = x$ and
   $\varphi_2(x) = -x$). All definability hypotheses $R_{s_1}, R_{s_2}, R_{s_1, s_2}$ and Condition
   (2) (with $K_{\varphi_1} = \{0\}$) hold trivially, yet $\varphi_1(s_2) = -1 \neq 0$, violating
   $s_2 \in K_{s_1}$ and $|(s_1 s_2^t)^u|_{s_1} = u$.
3. **Lean counterexample**:
   `Papers.arxiv_2204_13946.Technical.not_biorthogonal_int_counterexample` in
   [`Papers/arxiv_2204_13946/TechnicalLemma.lean`](Papers/arxiv_2204_13946/TechnicalLemma.lean).
4. **Formalized statement**:
   `Papers.arxiv_2204_13946.Technical.isPEInterpretableRing_int_of_technical` and
   `Papers.arxiv_2204_13946.Technical.technical_lemma` in
   [`Papers/arxiv_2204_13946/TechnicalLemma.lean`](Papers/arxiv_2204_13946/TechnicalLemma.lean),
   making the biorthogonal homomorphisms `φ₁, φ₂ : G →* Multiplicative ℤ`
   (`φ₁ s₁ = 1, φ₁ s₂ = 0, φ₂ s₁ = 0, φ₂ s₂ = 1` additively) explicit.

---

### Note 5 — Root Generators in Servatius's RAAG Centralizer Theorem (Theorem 6.6)

1. **Source location**: Section 6, Theorem 6.6 (lines 906–911), printing
   $C_G(g) = \bigl(\prod_{i=1}^\ell \langle b_i^{t_i} \rangle \times \langle \mathrm{link}(b_1, \dots, b_\ell) \rangle\bigr)^{h^{-1}}$,
   where $g^h = b_1^{t_1} \cdots b_\ell^{t_\ell}$ is the block decomposition of a letter-level
   cyclically reduced conjugate $g^h$ (line 903).
2. **Counterexample explanation**: The cyclic factors in Servatius's centralizer theorem must be
   generated by the primitive root blocks $\langle b_i \rangle$, not $\langle b_i^{t_i} \rangle$.
   For $G = F_2 = A(\overline{K_2})$ with $g = a^2$ ($h = 1$, $\ell = 1$, $b_1 = a$, $t_1 = 2$,
   $\mathrm{link}(a) = \emptyset$), the generator $a$ lies in $C_G(a^2)$ yet
   $a \notin \langle a^2 \rangle$.
3. **Lean counterexample**: `Papers.arxiv_2204_13946.RAAGs.centralizer_zpow_needs_roots_witness`
   in [`Papers/arxiv_2204_13946/RAAGWeakModules.lean`](Papers/arxiv_2204_13946/RAAGWeakModules.lean)
   (wrapping
   `SimpleGraph.RightAngledArtinGroup.raagGen_mem_centralizer_zpow_notMem_zpowers_sup_parabolicSubgroup`
   in `PaperLib/GroupTheory/RightAngledArtin/Centralizer.lean`).
4. **Formalized statement**:
   - `Papers.arxiv_2204_13946.RAAGs.centralizer_raag_eq_map_conj_of_isLetterCyclicallyReduced`
     (full conjugated Theorem 6.6 under letter-level cyclic reduction
     `Papers.arxiv_2204_13946.RAAGs.IsLetterCyclicallyReduced`, together with
     `Papers.arxiv_2204_13946.RAAGs.isLetterCyclicallyReduced_aba_fin2` separating letter-level
     from syllable-level cyclic reduction on $aba \in F_2$);
   - `Papers.arxiv_2204_13946.RAAGs.centralizer_raag_eq_map_conj_closure_sup_parabolicSubgroup`,
     `Papers.arxiv_2204_13946.RAAGs.centralizer_raag_eq_closure_sup_parabolicSubgroup`, and
     `Papers.arxiv_2204_13946.RAAGs.exists_centralizer_raag_equiv_prod`,
   all in [`Papers/arxiv_2204_13946/RAAGWeakModules.lean`](Papers/arxiv_2204_13946/RAAGWeakModules.lean).

---

### Note 6 — Non-Commutativity Hypothesis in Lemma 6.9 Part 2

1. **Source location**: Section 6, Lemma 6.9 Part 2 (lines 967–968): *"In particular, if $G\Gamma$
   is not a nontrivial direct product, then $\Gamma$ has at least two distinct weak modules $S, T$
   such that no vertex in $S$ is adjacent to a vertex in $T$."*
2. **Counterexample explanation**: If $\Gamma$ is a single-vertex graph ($|V\Gamma| = 1$), then
   $A(\Gamma) \cong \mathbb{Z}$ is indecomposable (not a nontrivial direct product), yet $\Gamma$
   has only one vertex and hence only one weak module, not two distinct weak modules.
3. **Lean counterexample**:
   `Papers.arxiv_2204_13946.RAAGs.two_modules_unguarded_counterexample_fin_one` in
   [`Papers/arxiv_2204_13946/RAAGWeakModules.lean`](Papers/arxiv_2204_13946/RAAGWeakModules.lean).
4. **Formalized statement**:
   `Papers.arxiv_2204_13946.RAAGs.exists_two_disjoint_nonadj_weakModules_of_not_prod` and
   `Papers.arxiv_2204_13946.RAAGs.weakModules_or_join_split` in
   [`Papers/arxiv_2204_13946/RAAGWeakModules.lean`](Papers/arxiv_2204_13946/RAAGWeakModules.lean),
   requiring `¬ IsMulCommutative Γ.RightAngledArtinGroup` (equivalently $\ge 2$ non-adjacent
   vertices).

---

### Note 7 — Derived Subgroup Mismatch $G' \cap G_d \neq G_d'$ in Lemma 6.13(3) and Theorem 6.14

1. **Source location**: Section 6, Lemma 6.13 (lines 1010–1062, especially line 1015 and proof
   lines 1040, 1048–1060) and Theorem 6.14 (lines 1072–1136), which conclude that $R_{h_1},
   R_{h_2}, R_{h_1,h_2}$ are PE-definable in $(G_{\mathrm{diag}, S_1, S_2}, \mathrm{ab}_{G_d})$ and
   apply Lemma 5.3 directly inside $G_d = G_{\mathrm{diag}, S_1, S_2}$ using the identification
   $G' \cap G_d = G_d'$ (explicitly written at line 1040 and used at lines 1048–1060 and 1107).
2. **Counterexample explanation**: On the paper's own 4-vertex graph $\Gamma_2$ (`V = {a, b, c, d}`,
   edges `{a, c}, {b, c}, {c, d}`) with weak modules $S_1 = \{a, b\}$ and $S_2 = \{d\}$, let
   $G = A(\Gamma_2)$ and $G_d = G_{\mathrm{diag}, S_1, S_2} = \{g \in G \mid |g|_a = |g|_b\}$.
   Consider the commutator $x = [a, d] \in G'$. Since $|x|_a = 0 = |x|_b$, we have
   $x \in G' \cap G_d$. Constructing a homomorphism
   $f : G \to \mathrm{Perm}(\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$ that translates the
   $\mathbb{Z}$-coordinate by $\pm 1$ on $a, b$ and swaps $\{0\} \times \mathbb{Z}/2\mathbb{Z}$ on
   $d$, every element of $G_d$ fixes the first coordinate on
   $\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, so every commutator in $G_d'$ acts trivially on
   $\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$; meanwhile $f([a, d])$ swaps $(0, 0)$ to $(0, 1)$.
   Hence $[a, d] \in (G' \cap G_d) \setminus G_d'$, so $\mathrm{ab}_G|_{G_d} \neq \mathrm{ab}_{G_d}$
   (and in fact $G_d$ is not finitely generated, making $\mathcal{DP}(G_d, \mathrm{ab})$
   non-standard).
   Additionally, in Case (ii) of Theorem 6.14 (line 1103),
   $\mathrm{supp}((h_1 b)^{h_b}) \setminus S_1$ need not itself form a clique; one only needs that
   no vertex of $\mathrm{supp}((h_1 b)^{h_b}) \setminus S_1$ fails to commute with $S_1$, so every
   $v \in S_1$ is its own single-vertex block.
3. **Lean counterexample**: `Papers.arxiv_2204_13946.RAAGs.gamma2_diagSubgroup_commutator_witness`
   in [`Papers/arxiv_2204_13946/RAAGDiagSubgroup.lean`](Papers/arxiv_2204_13946/RAAGDiagSubgroup.lean).
4. **Formalized statement**:
   `Papers.arxiv_2204_13946.RAAGs.isPEDefinableIn_diagSubgroup_relElem_left`,
   `Papers.arxiv_2204_13946.RAAGs.isPEDefinableIn_diagSubgroup_relElem_right`,
   `Papers.arxiv_2204_13946.RAAGs.isPEDefinableIn_diagSubgroup_relPair` in
   [`Papers/arxiv_2204_13946/RAAGDiagSubgroup.lean`](Papers/arxiv_2204_13946/RAAGDiagSubgroup.lean),
   together with `Papers.arxiv_2204_13946.Technical.not_isDecidableDP_of_technical_subgroup`
   ([`TechnicalLemma.lean`](Papers/arxiv_2204_13946/TechnicalLemma.lean)) and
   `Papers.arxiv_2204_13946.RAAGs.not_isDecidableDPAb_of_noncommutative_raag`
   ([`RAAGs.lean`](Papers/arxiv_2204_13946/RAAGs.lean)), which PE-interpret
   $(\mathbb{Z}, +, \cdot)$ on domain $G_d$ directly inside the ambient $(A(\Gamma), \mathrm{ab}_G)$
   rather than passing to $(G_d, \mathrm{ab}_{G_d})$.

---

### Note 8 — Osin's Centralizer Theorem Requires Abelian-Primitive Rather Than Primitive (Lemma 7.7 Part 2)

1. **Source location**: Section 7.2, Lemma 7.7 (lines 1278–1280): *"If, additionally, $g$ is a
   primitive element, then the centraliser $C(g) = \langle g \rangle \times T_g$ for some finite
   group $T_g$."*
2. **Counterexample explanation**: Consider the word-hyperbolic group
   $G = \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ and the element $g = (2, 1)$. Clearly $g$ has
   infinite order and is primitive (if $h^k = (2, 1)$ then $|k| \mid 2$, and $k = \pm 2$ forces
   $h_2^k = 0 \neq 1$ in $\mathbb{Z}/2\mathbb{Z}$, so $k = \pm 1$). Yet $C_G(g) = G$, and for
   every finite subgroup $T \le G$ we have $T \subseteq \{0\} \times \mathbb{Z}/2\mathbb{Z}$, so
   $\langle g \rangle \cdot T \subseteq 2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \neq G$. (The
   same example refutes any claim that primitive elements are abelian-primitive, complementing
   Remark 7.6.) In the proof of Lemma 7.9, the elements to which Part 2 is applied are $s_1 g$
   where $s_1$ is abelian-primitive and $|g|_{s_1} = 0$, so $s_1 g$ is itself abelian-primitive,
   for which the splitting $C_G(g) = \langle g \rangle \times T_g$ genuinely holds.
3. **Lean counterexample**:
   `Papers.arxiv_2204_13946.HyperbolicGroups.erratum_primitive_centralizer_not_zpowers_sup_finite`
   and `Papers.arxiv_2204_13946.HyperbolicGroups.counterexample_primitive_not_isAbelianPrimitive`
   in [`Papers/arxiv_2204_13946/HyperbolicGroups.lean`](Papers/arxiv_2204_13946/HyperbolicGroups.lean)
   (wrapping `Group.counterexample_primitive_centralizer_not_zpowers_sup_finite` in
   `PaperLib/Geometry/Group/HyperbolicCentralizers.lean`).
4. **Formalized statement**:
   `Papers.arxiv_2204_13946.HyperbolicGroups.centralizer_eq_zpowers_sup_finite_of_isAbelianPrimitive`
   in [`Papers/arxiv_2204_13946/HyperbolicGroups.lean`](Papers/arxiv_2204_13946/HyperbolicGroups.lean).

---

### Note 9 — Non-Elementary Hypothesis in Infinite-Order Basis Lemma (Lemma 7.8)

1. **Source location**: Section 7.2, Lemma 7.8 (lines 1284–1286): *"Let $G$ be a hyperbolic group.
   Then there exists a basis $S$ of $G$ consisting entirely of loxodromic (infinite-order)
   elements."*
2. **Counterexample explanation**: Elementary word-hyperbolic groups need not admit any
   infinite-order generating set:
   - Any finite group such as $\mathbb{Z}/2\mathbb{Z}$ has no infinite-order elements at all.
   - The infinite dihedral group $D_\infty = \langle a, b \mid a^2 = b^2 = 1 \rangle$ is two-ended
     (elementary) word-hyperbolic, yet its infinite-order elements all lie in the index-2 subgroup
     $\langle ab \rangle \cong \mathbb{Z}$ and hence cannot generate $D_\infty$.
   Every word-hyperbolic group with $b_1(G) \ge 2$ is automatically non-elementary, so the theorem
   holds unconditionally once `IsNonElementaryWordHyperbolic G` is assumed (matching the
   Arzhantseva–Minasyan $P_{\mathrm{naive}}$ argument used in the proof).
3. **Lean counterexample**:
   `Papers.arxiv_2204_13946.HyperbolicGroups.erratum_wordHyperbolic_no_infiniteOrder_gens_zmod_two`
   and
   `Papers.arxiv_2204_13946.HyperbolicGroups.erratum_wordHyperbolic_no_infiniteOrder_gens_dihedral_zero`
   in [`Papers/arxiv_2204_13946/HyperbolicGroups.lean`](Papers/arxiv_2204_13946/HyperbolicGroups.lean).
4. **Formalized statement**:
   `Papers.arxiv_2204_13946.HyperbolicGroups.exists_generators_not_isOfFinOrder_of_isNonElementaryWordHyperbolic`
   in [`Papers/arxiv_2204_13946/HyperbolicGroups.lean`](Papers/arxiv_2204_13946/HyperbolicGroups.lean)
   (via $b_1(G) \ge 2 \implies \mathtt{IsNonElementaryWordHyperbolic}\ G$).

## Axioms

Verified via `lake exe axioms --root Papers`, all 1,037 declarations across the 11 modules of
`Papers.arxiv_2204_13946` depend only on the three standard Lean foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`) plus two allowlisted external `PaperLib`
megatheorems, each established in published literature:

1. `PaperLib.SimpleGraph.GraphProduct.diekertLohrey_computablePred_exists_solution_recognisable`
   (`PaperLib.GroupTheory.Geometric.GraphProduct.EquationsPillar`): Diekert–Lohrey decidability
   of finite graph-product equations over finite vertex groups with recognisable constraints
   (used for Theorem 4.6, Corollary 4.7, and Theorem C Item 2).
2. `TauCeti.IsWordHyperbolicGroup.computablePred_eqConstraintSatisfiable_qiRational`
   (`PaperLib.GroupTheory.Equations.HyperbolicPillar`): Dahmani–Guirardel decidability of
   equations with quasi-isometrically embeddable rational constraints in word-hyperbolic groups
   (used for Theorem 4.3 and Theorem C Item 1).

All other results—including free monoids (`FreeMonoids.lean`, with Büchi–Senger Theorem 3.1 via
Matiyasevich's Hilbert's 10th theorem in `TauCeti`), free groups (`FreeGroups.lean`), Cannon's
regular geodesic language theorem and quasi-isometrically embeddable rationality of recognisable
subsets (`PaperLib.GroupTheory.Equations.{GeodesicLanguage,HyperbolicPillar}`), finite-abelianisation
reductions (`FiniteAbelianization.lean`), the general technical lemma (`TechnicalLemma.lean`),
non-abelian Right-Angled Artin Groups (`RAAGWeakModules.lean`, `RAAGDiagSubgroup.lean`,
`RAAGs.lean`, including Servatius's centralizer theorem in
`PaperLib.GroupTheory.RightAngledArtin.Centralizer`), and Theorem B / hyperbolic groups with
$b_1(G) \ge 2$ (`HyperbolicPE.lean`, `HyperbolicGroups.lean`, including Segal's verbal ellipticity
theorem for virtually polycyclic groups proved in
`PaperLib.GroupTheory.SubgroupGrowth.VerbalEllipticity`)—are proved **100% under standard Lean
axioms**.

## Source & Attribution

- **Title**: *Group equations with abelian predicates*
- **Author(s)**: Laura Ciobanu, Albert Garreta
- **Source**: [https://arxiv.org/abs/2204.13946](https://arxiv.org/abs/2204.13946) (pinned version: [`arXiv:2204.13946v1`](https://arxiv.org/abs/2204.13946v1), 2022-04-29)
- **Copyright**: Copyright © 2022 Laura Ciobanu, Albert Garreta (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2204_13946/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope and Architecture

All mathematical objects are modeled directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Abelianization`, `FreeGroup`, `FreeMonoid`, `SimpleGraph.RightAngledArtinGroup`,
`PaperLib.SimpleGraph.GraphProduct`, `PaperLib.SimpleGraph.RightAngledCoxeterGroup`,
`TauCeti.IsWordHyperbolicGroup`, `Group.Generators`, `GroupEqFormula`, `IsPEInterpretableGroup`,
`IsPEInterpretableRing`, `ComputablePred`) without proxy wrappers or raw custom axioms.

### Reusable Infrastructure in `PaperLib`

* `PaperLib.Computability.Automata.Recognisable`: `FinDFA`, regular languages, group recognisable
  and rational subsets, Herbst–Thomas coset characterizations, and finite abelianisation
  recognisability.
* `PaperLib.GroupTheory.Equations.{DiophantineProblem,GroupWordCompiler,ConjunctCompiler,EquationReduction,RingTermCompiler,RingReduction,DirectProducts,FreeMonoidAbelianization,BuchiSenger,GeodesicLanguage,HyperbolicPillar}`:
  syntactic Diophantine problem $\mathcal{DP}(G, R)$ and $\mathcal{DP}(G, \mathrm{ab})$,
  PE-definability and PE-interpretability for groups and rings, equation reduction, direct-product
  undecidability transfer, Hilbert's 10th transfer to `FreeMonoid`, Büchi–Senger theorem, Cannon's
  cone-type regularity theorem for geodesic languages, and hyperbolic pillar interfaces.
* `PaperLib.GroupTheory.RightAngledArtin.{TraceMonoid,CyclicallyReduced,ConjugacyReduction,ConjugacyInvariance,BlockDecomposition,Centralizer}`:
  cyclically reduced trace normal forms, $\Gamma^c$-block decompositions, and Servatius's RAAG
  centralizer theorem.
* `PaperLib.GroupTheory.SubgroupGrowth.VerbalEllipticity`,
  `PaperLib.Geometry.Group.HyperbolicCentralizers`, and
  `PaperLib.GroupTheory.Geometric.GraphProduct.EquationsPillar`.

### Paper Modules (`Papers/arxiv_2204_13946/`)

All declarations across the 11 modules reside inside `namespace Papers.arxiv_2204_13946`:

* [`Preliminaries.lean`](Papers/arxiv_2204_13946/Preliminaries.lean): Section 2 — Example 2.1,
  abelian-primitive elements and generator-aligned exponent sums (Definition 2.2, Example 2.3,
  Lemma 2.4, Remark 2.5, Lemma 2.6, Lemma 2.7 + Note 2 disproofs), recognisability vs rationality
  (Definition 2.9), direct products (Lemma 2.11), PE-definability & PE-interpretability
  (Definition 2.12, Example 2.13, Definition 2.14, Proposition 2.15, Lemma 2.16).
* [`FreeMonoids.lean`](Papers/arxiv_2204_13946/FreeMonoids.lean),
  [`FreeGroups.lean`](Papers/arxiv_2204_13946/FreeGroups.lean), and
  [`FreeGroupsMonoids.lean`](Papers/arxiv_2204_13946/FreeGroupsMonoids.lean): Section 3 —
  Büchi–Senger (Theorem 3.1 + Note 1 disproofs), constraint equivalences including linear length
  constraints (Lemma 3.2), and undecidability of $\mathcal{DP}(F(\Sigma), \mathrm{ab})$ for
  $|\Sigma| \ge 2$ (Theorem 3.3, Remark 3.4, and $F_2$ witness).
* [`FiniteAbelianization.lean`](Papers/arxiv_2204_13946/FiniteAbelianization.lean): Section 4 &
  Theorem C — Herbst–Thomas recognisability (Remark 4.1), reduction to recognisable constraints
  (Proposition 4.2), q.i.-embeddable rational constraints & hyperbolic decidability (Definition 4.4,
  Theorem 4.3 + $W(C_5)$ witness), finite-vertex graph products & RACGs (Example 4.5, Theorem 4.6,
  Corollary 4.7, and Theorem C).
* [`TechnicalLemma.lean`](Papers/arxiv_2204_13946/TechnicalLemma.lean): Section 5 — exponent-sum
  relations (Definition 5.1), joint kernel subgroups (Lemma 5.2), general technical lemma
  (Lemma 5.3) and its subgroup-ambient formulation, plus Note 4 biorthogonality counterexample.
* [`RAAGWeakModules.lean`](Papers/arxiv_2204_13946/RAAGWeakModules.lean),
  [`RAAGDiagSubgroup.lean`](Papers/arxiv_2204_13946/RAAGDiagSubgroup.lean), and
  [`RAAGs.lean`](Papers/arxiv_2204_13946/RAAGs.lean): Section 6 & Theorem A — weak modules
  (Lemma 6.2), Servatius centralizers (Proposition 6.5, Theorem 6.6 + Note 5 root-generator and
  letter-level cyclic-reduction witnesses), PE-definability of $R_S$ (Lemma 6.8), two-modules
  dichotomy (Lemma 6.9 + Note 6 witness), centralizers of weak-module products (Lemma 6.10),
  $R_{\mathrm{diag}, S}$ (Lemma 6.12), $G_{\mathrm{diag}, S_1, S_2}$ (Lemma 6.13 + Note 7
  $\Gamma_2$ commutator witness), and Theorem A / Theorem 6.14.
* [`HyperbolicPE.lean`](Papers/arxiv_2204_13946/HyperbolicPE.lean) and
  [`HyperbolicGroups.lean`](Papers/arxiv_2204_13946/HyperbolicGroups.lean): Section 7 & Theorem B
  — finite-index PE-definability closure (Lemma 7.1), virtually polycyclic finite-index
  PE-definability via Segal's verbal ellipticity (Lemma 7.2), powers with virtually $\mathbb{Z}$
  centralizers (Lemma 7.3), PE-definability of $R_s$ and $R_{s, t}$ (Lemmas 7.4–7.5), primitivity
  vs abelian-primitivity (Remark 7.6), Osin centralizer splitting (Lemma 7.7 + Note 8 witness),
  infinite-order bases for non-elementary hyperbolic groups (Lemma 7.8 + Note 9 witnesses),
  uniform finite-subgroup bound and Condition (2) (Lemma 7.9), Theorem B / Theorem 7.10, and
  concrete $F_2$ non-vacuity witness.
