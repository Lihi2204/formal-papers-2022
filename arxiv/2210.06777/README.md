# Formalization of `arXiv:2210.06777`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`0` `sorry`, standard Lean axioms) of Yan-Li Qin, Binzhou Xia, and Sanming Zhou,
*Stability of graph pairs involving vertex-transitive graphs*, *Discrete Mathematics* **347**
(2024), 113856 (`arXiv:2210.06777v1`, `main.tex`).

- **Umbrella target**: `Papers.arxiv_2210_06777` ([`Papers/arxiv_2210_06777.lean`](Papers/arxiv_2210_06777/)).
- **Standing graph convention**: Finite simple graphs in `main.tex` are nonempty (`[Finite V] [Nonempty V]`, matching `main.tex:103–105` where `Aut(Γ) × Aut(Σ)` embeds into `Aut(Γ × Σ)`).
- **Open conjectures**: Conjecture 4.2 of the source paper is formalized as the `Prop` predicates `Papers.arxiv_2210_06777.CompleteGraphPairStabilityConjectureFor` and `Papers.arxiv_2210_06777.CompleteGraphPairStabilityConjecture` in [`Applications.lean`](Papers/arxiv_2210_06777/Applications.lean), together with an unconditional proof of its non-bipartite case `Papers.arxiv_2210_06777.completeGraphPairStabilityConjectureFor_of_not_isBipartite`. No open conjecture is assumed as a hypothesis on any proved theorem.
- **Formalization notes**: [Formalization Notes](#formalization-notes) documents 5 mathematical counterexamples on nonempty finite graphs in `main.tex` (`arXiv:2210.06777v1`) — including the $18$-vertex cubic bipartite asymmetric counterexample `(bipartite18Asymmetric, fin12Circulant)` refuting the literal statements of Theorem 1.6(b), Lemma 2.6, and Lemma 3.1 when `Γ` is bipartite and stable while `Σ` is vertex-transitive, non-bipartite, and unstable — each accompanied by compiling Lean disproofs and sharp repaired theorems. Theorem 1.6(a) holds unconditionally as stated in the paper, and Propositions 4.1 and 4.3 likewise hold unconditionally.

## Source & Attribution

- **Title**: *Stability of graph pairs involving vertex-transitive graphs*
- **Author(s)**: Yan-Li Qin, Binzhou Xia, Sanming Zhou
- **Copyright**: Copyright © 2022 Yan-Li Qin, Binzhou Xia, Sanming Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.06777 (`arXiv:2210.06777v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean module | Primary declaration(s) in `Papers.arxiv_2210_06777` |
| :--- | :--- | :--- |
| Definition 1.1 (L107–112) & $K_2$ bridge | `Papers.arxiv_2210_06777.Preliminaries` | `IsPairStable`, `IsGraphStable`, `pairStability_isPairStable_iff_mulEquiv`, `pairStability_graph_iff_k2` |
| Theorem 1.2 (L119–121; HIK Thm. 8.18) | `Papers.arxiv_2210_06777.Preliminaries` | `pairStability_hik_classic`, `pairStability_hik_classic_mulEquiv` |
| Theorem 1.3 (L127–129; see [Formalization Notes](#formalization-notes)) | `Papers.arxiv_2210_06777.Preliminaries` | `pairStability_triviallyStable_areCoprime`, `pairStability_triviallyStable_isTwinFree`, `pairStability_triviallyStable_connected_not_isBipartite`, `pairStability_triviallyStable`, `pairStability_triviallyStable_singleton_counterexample` |
| Definition 1.4 (L133–148) & coprimality criteria | `Papers.arxiv_2210_06777.Preliminaries` | `IsNontriviallyUnstable`, `IsTriviallyUnstable`, `IsGraphNontriviallyUnstable`, `IsGraphTriviallyUnstable`, `pairStability_nontrivial_trivial_k2_iff`, `pairStability_areCoprime_of_coprime_card`, `pairStability_areCoprime_of_regular_coprime`, `pairStability_disconnected_coprime_valency_counterexample` |
| Problem 1.5 (L151–153) | `Papers.arxiv_2210_06777.MainTheorem` | Solved for vertex-transitive `Σ` by `pairStability_thm1_a` and `pairStability_thm1_b_repaired` |
| Theorem 1.6 (L159–165; see [Formalization Notes](#formalization-notes)) | `Papers.arxiv_2210_06777.MainTheorem` | `pairStability_thm1_a` (unconditional), `pairStability_thm1_b_repaired`, `pairStability_thm1_b_of_not_connected_or_not_isTwinFree`, `pairStability_thm1_b_sharpness_iff`, `pairStability_thm1_b_counterexample`, plus joint witnesses `pairStability_thm1_a_joint_witness_{unstable,stable}` & `pairStability_thm1_b_repaired_{joint,bipartite_stable}_witness` |
| Definition 2.1 (L199–201) & Lemma 2.2 (L204–207; see [Formalization Notes](#formalization-notes)) | `Papers.arxiv_2210_06777.Preliminaries` | `IsTwoFoldAut`, `pairStability_twoFold_iff_repaired`, `pairStability_twoFold_sufficient`, `pairStability_tf_bipartite_counterexample`, `pairStability_tf_disconnected_counterexample` |
| Lemma 2.3 (L211–220) | `Papers.arxiv_2210_06777.Preliminaries` | `pairStability_rThick_a`, `pairStability_rThick_b`, `pairStability_rThick_c`, `pairStability_rThick_d` |
| Definition 2.4 (L244–246) & Lemma 2.5 (L249–252) | `Papers.arxiv_2210_06777.Preliminaries` | `IsSigmaAut`, `IsNonDiagonalSigmaAut`, `pairStability_unstable_of_nonDiagonal_isSigmaAut` |
| Lemma 2.6 (L256–259; see [Formalization Notes](#formalization-notes)) | `Papers.arxiv_2210_06777.Preliminaries` | `pairStability_coprime_lemma_repaired`, `pairStability_coprime_lemma_symm`, `pairStability_coprime_lemma_counterexample` |
| Lemma 3.1 (L265–267; see [Formalization Notes](#formalization-notes)) | `Papers.arxiv_2210_06777.MainTheorem` | `pairStability_thm0_repaired`, `pairStability_thm0_counterexample` |
| Lemma 3.2 (L308–315; see [Formalization Notes](#formalization-notes)) | `Papers.arxiv_2210_06777.MainTheorem` | `pairStability_cvn_a`, `pairStability_cvn_b_repaired`, `pairStability_cvn_b_counterexample_{nontrivial,connected}`, `pairStability_cvn_c_non_bipartite`, `pairStability_cvn_c_bipartite` |
| Proposition 4.1 (L357–370) | `Papers.arxiv_2210_06777.Applications` | `pairStability_K_m_a`, `pairStability_K_m_b`, `pairStability_K_m_nonCoprime_remark`, `pairStability_K_2_sharpness_general`, `pairStability_K_2_sharpness` |
| Conjecture 4.2 (L376–380) | `Papers.arxiv_2210_06777.Applications` | `CompleteGraphPairStabilityConjectureFor`, `CompleteGraphPairStabilityConjecture`, `completeGraphPairStabilityConjectureFor_of_not_isBipartite` |
| Proposition 4.3 (L382–397) | `Papers.arxiv_2210_06777.Applications` | `pairStability_C_m_a`, `pairStability_C_m_b`, `pairStability_C_m_c` |
| Questions 4.4 & 4.5 (L403–405, L411–413) | — | Open research questions posed at the end of Section 4 (even-valency `(Γ, C_m)` and non-vertex-transitive / non-coprime extensions) |

## Reusable Infrastructure (`PaperLib.Combinatorics.SimpleGraph.PairStability`)

The paper-independent foundations live in the leaf modules of `PaperLib/Combinatorics/SimpleGraph/PairStability/`:

- `PaperLib.Combinatorics.SimpleGraph.PairStability.SymmGraph`: symmetric graphs possibly with loops (`SymmGraph`), direct-product algebra, `AreCoprime`, and coprimality criteria.
- `PaperLib.Combinatorics.SimpleGraph.PairStability.Basic`: `canonicalProdAut`, `IsPairStable`, $K_2$ double-cover bridge, $R$-thickness criteria, and necessary conditions for pair stability.
- `PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn`: direct-product bipartiteness, twin-freeness, Weichsel connectivity and two-component decomposition, and $K_m$ / $C_m$ lemmas.
- `PaperLib.Combinatorics.SimpleGraph.PairStability.SigmaAut`: `IsSigmaAut`, product instability lift, non-bipartite rigidity, and the $5$-regular `fin12Circulant` witness.
- `PaperLib.Combinatorics.SimpleGraph.PairStability.BoxProductRefinement`: common refinement theorem for connected Cartesian product isomorphisms.
- `PaperLib.Combinatorics.SimpleGraph.PairStability.CartesianSkeleton`: Cartesian skeleton $S(G)$ and box-product factorization $S(G \times H) = S(G) \mathbin{\square} S(H)$.
- `PaperLib.Combinatorics.SimpleGraph.PairStability.BipartiteStability`: bipartite double cover decomposition, connected bipartite stability criterion, and the $18$-vertex cubic asymmetric bipartite witness `bipartite18Asymmetric`.
- `PaperLib.Combinatorics.SimpleGraph.PairStability.ProductStability`: proof of Hammack–Imrich–Klavžar Theorem 8.18 and coprime-valency bipartite automorphism decomposition under standard Lean axioms.

## Formalization Notes

Five statements on nonempty finite simple graphs in `main.tex` (`arXiv:2210.06777v1`) omit necessary mathematical hypotheses and are false literally as written (in addition to two minor typographical slips in Section 4). Each mathematical obstruction is documented below with its exact source location, counterexample, compiling standard-Lean-axioms Lean disproof in `Papers.arxiv_2210_06777`, and sharp repaired theorem.

Unconditional results requiring zero added hypotheses:
- **Theorem 1.6(a)** holds unconditionally as stated in the paper.
- **Proposition 4.1** holds unconditionally because $K_m$ ($m \ge 3$) is itself stable and therefore satisfies `¬ G.IsBipartite ∨ IsGraphStable H` automatically.
- **Proposition 4.3** holds unconditionally because odd cycles $C_m$ ($m \ge 3$) are themselves stable and therefore satisfy `¬ G.IsBipartite ∨ IsGraphStable H` automatically.

---

### 1. Theorem 1.6(b), Lemma 3.1, and Lemma 2.6: Bipartite Stable $\Gamma$ Paired with Vertex-Transitive Non-Bipartite Unstable $\Sigma$

1. **Exact source locations** (`main.tex`, `arXiv:2210.06777v1`):
   - **Theorem 1.6(b)** (`main.tex:159–165`): claims that for regular graphs $\Gamma$ and $\Sigma$ of coprime valencies with $\Sigma$ vertex-transitive, if $\Sigma$ is disconnected, or $R$-thick, or non-bipartite, then $(\Gamma, \Sigma)$ cannot be nontrivially unstable.
   - **Lemma 3.1** (`main.tex:265–267`): claims that if $\Gamma$ and $\Sigma$ are regular graphs of coprime valencies with $\Sigma$ vertex-transitive and $(\Gamma, \Sigma)$ is nontrivially unstable, then $\Gamma$ is unstable.
   - **Lemma 2.6** (`main.tex:256–259`, cited from `[QXZZ2021, Theorem 1.8]`): claims that if $\Gamma$ and $\Sigma$ are connected, $R$-thin, regular graphs of coprime valencies with $\Sigma$ vertex-transitive and at least one of $\Gamma$ or $\Sigma$ non-bipartite, then $(\Gamma, \Sigma)$ is nontrivially unstable if and only if at least one $\Sigma$-automorphism of $\Gamma$ is non-diagonal.

2. **Why the literal statements are mathematically false**:
   The proofs of Lemma 3.1 and Theorem 1.6(b) appeal to Lemma 2.6 (`[QXZZ2021, Theorem 1.8]`) in the case where $\Gamma$ is bipartite and $\Sigma$ is non-bipartite. However, when $\Gamma$ is connected, $R$-thin, regular, **bipartite**, and **asymmetric** ($\mathrm{Aut}(\Gamma) = 1$, hence $\Gamma$ is **stable** because $\Gamma \times K_2 \cong \Gamma \sqcup \Gamma$ has automorphism group $\mathbb{Z}/2\mathbb{Z} = \mathrm{Aut}_{\mathrm{can}}(\Gamma \times K_2)$), and $\Sigma$ is a connected, vertex-transitive, $R$-thin, **non-bipartite**, **nontrivially unstable** regular graph whose valency is coprime to that of $\Gamma$:
   - By Theorem 1.6(a) applied to the swapped pair $(\Sigma, \Gamma)$ (lifting a nontrivial two-fold automorphism $(g_1, g_2)$ of $\Sigma$ along the bipartition of $\Gamma$ to a non-diagonal $\Gamma$-automorphism of $\Sigma$), the pair $(\Gamma, \Sigma)$ **is nontrivially unstable**.
   - Yet $\Sigma$ is vertex-transitive and non-bipartite (refuting Theorem 1.6(b)), $\Gamma$ is stable (refuting Lemma 3.1), and because $\Sigma$ is connected and non-bipartite while $\Gamma$ is $R$-thin, **every** $\Sigma$-automorphism of $\Gamma$ is diagonal (refuting Lemma 2.6).

   Concretely, let $\Gamma = B_{18}$ (`SimpleGraph.bipartite18Asymmetric` on $\mathrm{Fin}\,9 \oplus \mathrm{Fin}\,9$, connected, $3$-regular, $R$-thin, bipartite, asymmetric, and stable) and $\Sigma = \mathrm{Cay}(\mathbb{Z}/12\mathbb{Z}, \{\pm 1, \pm 2, 6\})$ (`SimpleGraph.fin12Circulant` on $\mathrm{Fin}\,12$, connected, $5$-regular, vertex-transitive, $R$-thin, non-bipartite, and nontrivially unstable). Their valencies $(3, 5)$ are coprime, $\Gamma$ is stable, every $\Sigma$-automorphism of $\Gamma$ is diagonal, and $(\Gamma, \Sigma)$ is nontrivially unstable.

3. **Compiling Lean counterexamples** (`Papers.arxiv_2210_06777`):
   - `Papers.arxiv_2210_06777.pairStability_coprime_lemma_counterexample` in `Papers/arxiv_2210_06777/Preliminaries.lean` (refuting Lemma 2.6)
   - `Papers.arxiv_2210_06777.pairStability_thm0_counterexample` in `Papers/arxiv_2210_06777/MainTheorem.lean` (refuting Lemma 3.1)
   - `Papers.arxiv_2210_06777.pairStability_thm1_b_counterexample` in `Papers/arxiv_2210_06777/MainTheorem.lean` (refuting Theorem 1.6(b))

4. **Sharp repaired theorems** (`Papers.arxiv_2210_06777`):
   - `Papers.arxiv_2210_06777.pairStability_coprime_lemma_repaired` (requiring `¬ G.IsBipartite` for one-sided $\Sigma$-automorphisms) and `Papers.arxiv_2210_06777.pairStability_coprime_lemma_symm` (allowing a non-diagonal $H$-automorphism of $G$ or a non-diagonal $G$-automorphism of $H$) in `Papers/arxiv_2210_06777/Preliminaries.lean`.
   - `Papers.arxiv_2210_06777.pairStability_thm0_repaired` in `Papers/arxiv_2210_06777/MainTheorem.lean` (proving `¬ IsGraphStable G` under `¬ G.IsBipartite ∨ IsGraphStable H`).
   - `Papers.arxiv_2210_06777.pairStability_thm1_b_repaired` (proving `¬ IsNontriviallyUnstable G H` under `¬ G.IsBipartite ∨ IsGraphStable H`), `Papers.arxiv_2210_06777.pairStability_thm1_b_of_not_connected_or_not_isTwinFree` (unconditional when `H` is disconnected or `R`-thick), and `Papers.arxiv_2210_06777.pairStability_thm1_b_sharpness_iff` (exact equivalence `¬ IsNontriviallyUnstable G H ↔ ¬ G.IsBipartite ∨ IsGraphStable H` in the connected twin-free non-bipartite regime) in `Papers/arxiv_2210_06777/MainTheorem.lean`.

---

### 2. Lemma 2.2: Forward Direction Fails on Bipartite or Disconnected Unstable Graphs

1. **Exact source location**:
   `main.tex:204–207` (`arXiv:2210.06777v1`, Lemma 2.2): *"A graph is unstable if and only if it has a nontrivial two-fold automorphism."*

2. **Why the literal statement is mathematically false**:
   In `[MSZ1989, Proposition 4.2]`, graphs are assumed connected and non-bipartite so that $\Gamma \times K_2$ is connected. When $\Gamma$ is bipartite or disconnected, $\Gamma \times K_2$ is disconnected and can admit automorphisms mixing the two fibers on one connected component while fixing another, without admitting any nontrivial fiber-preserving (two-fold) automorphism:
   - **Bipartite case**: $\Gamma = K_2$ is connected, $R$-thin, and **unstable** ($|\mathrm{Aut}(K_2 \times K_2)| = 8 > 4 = |\mathrm{Aut}(K_2) \times \mathrm{Aut}(K_2)|$), yet every two-fold automorphism $(\alpha, \beta)$ of $K_2$ satisfies $\alpha = \beta$ because $u^\alpha \ne u^\beta$ would map the non-edge $\{u, u\}$ to the edge $\{u^\alpha, u^\beta\}$ in $K_2$.
   - **Disconnected non-bipartite case**: $\Gamma = K_3 \sqcup K_1$ is non-bipartite, $R$-thin, disconnected, and **unstable** (swapping the two copies of $K_1$ in $\Gamma \times K_2$ while fixing $K_3 \times K_2$), yet every two-fold automorphism $(\alpha, \beta)$ of $\Gamma$ must fix the unique isolated vertex in $K_1$ and therefore map $K_3$ to $K_3$ on both coordinates, forcing $\alpha = \beta$ by completeness of $K_3$.

3. **Compiling Lean counterexamples**:
   `Papers.arxiv_2210_06777.pairStability_tf_bipartite_counterexample` (witnessed by `completeGraph (Fin 2)`) and `Papers.arxiv_2210_06777.pairStability_tf_disconnected_counterexample` (witnessed by `completeGraph (Fin 3) ⊕g completeGraph (Fin 1)`) in `Papers/arxiv_2210_06777/Preliminaries.lean`.

4. **Sharp repaired theorems**:
   - `Papers.arxiv_2210_06777.pairStability_twoFold_iff_repaired` in `Papers/arxiv_2210_06777/Preliminaries.lean` proves `¬ IsGraphStable G ↔ ∃ g₁ g₂ : Equiv.Perm V, g₁ ≠ g₂ ∧ IsTwoFoldAut G g₁ g₂` for connected non-bipartite graphs `G` (used in Theorem 1.6(a), `main.tex:288`).
   - `Papers.arxiv_2210_06777.pairStability_twoFold_sufficient` proves the unconditional reverse direction on any graph `G`.

---

### 3. Theorem 1.3: Twin-Freeness Requires Order $\ge 2$ in the Opposite Factor

1. **Exact source location**:
   `main.tex:127–129` (`arXiv:2210.06777v1`, Theorem 1.3): *"Let $(\Gamma, \Sigma)$ be a stable pair of graphs. Then $\Gamma$ and $\Sigma$ are coprime $R$-thin graphs."*

2. **Why the literal statement is mathematically false**:
   When $|V(\Gamma)| = 1$ ($\Gamma = K_1$ on $\mathrm{Fin}\,1$) and $\Sigma = \overline{K_2}$ is the edgeless graph on $\mathrm{Fin}\,2$, we have $\Gamma \times \Sigma \cong \overline{K_2}$ with $\mathrm{Aut}(\Gamma) = 1$ and $\mathrm{Aut}(\Gamma \times \Sigma) \cong S_2 \cong \mathrm{Aut}(\Gamma) \times \mathrm{Aut}(\Sigma)$, so $(\Gamma, \Sigma)$ is stable, yet $\Sigma = \overline{K_2}$ is $R$-thick ($N_\Sigma(0) = \emptyset = N_\Sigma(1)$). Constructing a twin-swap automorphism on one fiber while acting as the identity on a distinct fiber requires at least two vertices in the opposite factor.

3. **Compiling Lean counterexample**:
   `Papers.arxiv_2210_06777.pairStability_triviallyStable_singleton_counterexample` in `Papers/arxiv_2210_06777/Preliminaries.lean` (witnessed by `⊥ : SimpleGraph (Fin 1)` and `⊥ : SimpleGraph (Fin 2)`).

4. **Sharp repaired theorems**:
   `Papers.arxiv_2210_06777.pairStability_triviallyStable_isTwinFree` and `Papers.arxiv_2210_06777.pairStability_triviallyStable` (`[Nontrivial V] [Nontrivial W]`) in `Papers/arxiv_2210_06777/Preliminaries.lean`.

---

### 4. Lemma 3.2(b): Twin-Freeness of $\Gamma \times \Sigma$ Fails in the Presence of Isolated Vertices

1. **Exact source location**:
   `main.tex:308–313` (`arXiv:2210.06777v1`, Lemma 3.2(b)): *"$\Gamma \times \Sigma$ is $R$-thin if and only if both $\Gamma$ and $\Sigma$ are $R$-thin (`[QXZ2019, Lemma 2.3]`)."*

2. **Why the literal statement is mathematically false**:
   If $\Gamma$ has an isolated vertex $u_0$ (at most one isolated vertex is compatible with $\Gamma$ being $R$-thin) and $|V(\Sigma)| \ge 2$, then $(u_0, w_1)$ and $(u_0, w_2)$ ($w_1 \ne w_2$) are distinct isolated vertices in $\Gamma \times \Sigma$ sharing empty neighborhood $\emptyset$, so $\Gamma \times \Sigma$ is $R$-thick even when both $\Gamma$ and $\Sigma$ are $R$-thin:
   - On graphs of order $\ge 2$: $\Gamma = K_2 \sqcup K_1$ (order $3$, $R$-thin) and $\Sigma = K_2$ (order $2$, $R$-thin) have $\Gamma \times \Sigma \cong (K_2 \sqcup K_2) \sqcup \overline{K_2}$, which is $R$-thick.
   - On connected graphs: $\Gamma = K_1$ and $\Sigma = K_2$ are both connected and $R$-thin, while $\Gamma \times \Sigma \cong \overline{K_2}$ is $R$-thick.

3. **Compiling Lean counterexamples**:
   `Papers.arxiv_2210_06777.pairStability_cvn_b_counterexample_nontrivial` and `Papers.arxiv_2210_06777.pairStability_cvn_b_counterexample_connected` in `Papers/arxiv_2210_06777/MainTheorem.lean`.

4. **Sharp repaired theorem**:
   `Papers.arxiv_2210_06777.pairStability_cvn_b_repaired` in `Papers/arxiv_2210_06777/MainTheorem.lean` proves `(G.tensorProd H).IsTwinFree ↔ G.IsTwinFree ∧ H.IsTwinFree` on nonempty graphs without isolated vertices (`∀ v, (G.neighborSet v).Nonempty` and `∀ w, (H.neighborSet w).Nonempty`).

---

### 5. Section 1 Coprime-Valency Remark: Connectedness Required

1. **Exact source location**:
   `main.tex:148` (`arXiv:2210.06777v1`): *"any two regular graphs of coprime valencies with at least one non-bipartite must be coprime."*

2. **Why the literal statement is mathematically false**:
   Without connectedness, let $\Gamma = K_3 \sqcup K_3$ ($2$-regular, non-bipartite) and $\Sigma = K_4 \sqcup K_4$ ($3$-regular, non-bipartite). Their valencies $2$ and $3$ are coprime, yet in the Hammack–Imrich–Klavžar category $\Gamma_0$ of symmetric graphs possibly with loops (`[HIK2011]`), both graphs factor through the $2$-vertex looped diagonal graph $\Delta_{\{0,1\}}^\circ$ ($\Gamma \cong K_3 \times \Delta_{\{0,1\}}^\circ$ and $\Sigma \cong K_4 \times \Delta_{\{0,1\}}^\circ$), so $\Gamma$ and $\Sigma$ are not coprime.

3. **Compiling Lean counterexample**:
   `Papers.arxiv_2210_06777.pairStability_disconnected_coprime_valency_counterexample` in `Papers/arxiv_2210_06777/Preliminaries.lean`.

4. **Sharp repaired theorem**:
   `Papers.arxiv_2210_06777.pairStability_areCoprime_of_regular_coprime` in `Papers/arxiv_2210_06777/Preliminaries.lean` proves `G.AreCoprime H` for finite **connected** regular graphs of coprime valencies with at least one non-bipartite factor.

---

### 6. Minor Typographical Notes in Section 4

- **`main.tex:370`**: Writes *"satisfy the assumption but not the conclusion of part (b) if $m=2$ in Proposition 4.1"*; a nontrivially unstable graph $\Gamma$ is connected and $R$-thin, so it satisfies the hypotheses of **part (a)** (for $m = 2$) and violates the conclusion of **part (a)** (pair stability of $(\Gamma, K_2)$), as formalized in `Papers.arxiv_2210_06777.pairStability_K_2_sharpness_general` and `Papers.arxiv_2210_06777.pairStability_K_2_sharpness`.
- **`main.tex:394`**: Writes *$(\Gamma,\Sigma)$* for *$(\Gamma,C_m)$* ($m = 4$) in the proof of Proposition 4.3(b).
