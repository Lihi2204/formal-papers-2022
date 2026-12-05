module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stewart Fabila-Carrasco, Chao Tan,
   Javier Escudero, "Multivariate permutation entropy, a Cartesian graph product approach",
   arXiv:2203.00550, https://arxiv.org/abs/2203.00550. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.PermutationEntropy.Graph

/-!
# Cartesian Box-Product Signal Digraphs and Graph-Product Multivariate Permutation Entropy

This module formalizes (under standard Lean axioms) the Cartesian box-product signal graph
construction and graph-product multivariate permutation entropy $\mathrm{MPE}_G$ introduced in
John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero, *Multivariate permutation entropy, a
Cartesian graph product approach* (`arXiv:2203.00550v1`):

1. **Cartesian box-product graph of a multivariate signal ($\mathcal{G}_{\mathbf{U}}$)**:
   the default complete loopless channel-interaction digraph `defaultChannelInteraction` ($K_p$),
   the general Cartesian box-product signal digraph `multivariateSignalDigraph`
   ($\vec{P}_n \square I_p$), and its complete-channel specialization
   `multivariateSignalDefaultDigraph` ($\vec{P}_n \square K_p$) with degree, arc-count, and
   active-vertex formulas, together with the concrete $n = 7, p = 4$ complete and path-channel
   examples (`example1_default_seven_four`, `pathChannelGraph`, `example1_noncomplete_seven_four`).
2. **Graph-product multivariate permutation entropy ($\mathrm{MPE}_G$)**:
   `multivariatePermEntropy`, undirected simple-graph specialization
   `multivariatePermEntropySimple`, and complete-channel default
   `multivariatePermEntropyDefault`, together with $[0, 1]$ bounds, positive affine invariance,
   constant-signal vanishing, channel-digraph isomorphism invariance, and channel-permutation
   symmetry.

## Main declarations

- `Papers.arxiv_2203_00550.defaultChannelInteraction`,
  `Papers.arxiv_2203_00550.outDegree_defaultChannelInteraction`,
  `Papers.arxiv_2203_00550.arcCount_defaultChannelInteraction`,
  `Papers.arxiv_2203_00550.multivariateSignalDigraph`,
  `Papers.arxiv_2203_00550.arcCount_multivariateSignalDigraph`,
  `Papers.arxiv_2203_00550.multivariateSignalDefaultDigraph`,
  `Papers.arxiv_2203_00550.arcCount_multivariateSignalDefaultDigraph`,
  `Papers.arxiv_2203_00550.graphActiveVertices_multivariateSignalDefaultDigraph_eq_univ`,
  `Papers.arxiv_2203_00550.example1_default_seven_four`,
  `Papers.arxiv_2203_00550.pathChannelGraph`,
  `Papers.arxiv_2203_00550.example1_noncomplete_seven_four`.
- `Papers.arxiv_2203_00550.multivariatePermEntropy`,
  `Papers.arxiv_2203_00550.multivariatePermEntropySimple`,
  `Papers.arxiv_2203_00550.multivariatePermEntropyDefault`,
  `Papers.arxiv_2203_00550.multivariatePermEntropy_nonneg`,
  `Papers.arxiv_2203_00550.multivariatePermEntropyDefault_nonneg`,
  `Papers.arxiv_2203_00550.multivariatePermEntropy_le_one`,
  `Papers.arxiv_2203_00550.multivariatePermEntropyDefault_le_one`,
  `Papers.arxiv_2203_00550.multivariatePermEntropy_affine_pos`,
  `Papers.arxiv_2203_00550.multivariatePermEntropyDefault_affine_pos`,
  `Papers.arxiv_2203_00550.multivariatePermEntropy_const`,
  `Papers.arxiv_2203_00550.multivariatePermEntropyDefault_const`,
  `Papers.arxiv_2203_00550.multivariatePermEntropy_channelIso`,
  `Papers.arxiv_2203_00550.multivariatePermEntropyDefault_perm_channels`.

## Source correspondence

In `Graph_product_Final.tex`:
- Section III (, Definition 1 , Example 1,
  , , lines 184–225):
  `defaultChannelInteraction`, `multivariateSignalDigraph`, `multivariateSignalDefaultDigraph`,
  `example1_default_seven_four`, `pathChannelGraph`, `example1_noncomplete_seven_four`.
- Section IV (, Definition 2 , Table I , lines 237–250
  and 286): `multivariatePermEntropy`, `multivariatePermEntropySimple`,
  `multivariatePermEntropyDefault`, and their general properties.

## Formalization Notes

- Section II-C (, line 173): on general graphs (including Cartesian box products
  $\vec{P}_n \square K_p$ for walk length $k L \ge 2$), the distinct-endpoint walk-neighborhood mean
  $|N_{k L}(i)|^{-1} \sum_{j \in N_{k L}(i)} x_j$ does not coincide with the walk-multiplicity
  formula $|N_{k L}(i)|^{-1} (A^{k L} \mathbf{X})_i$; `multivariatePermEntropy` builds on
  `InformationTheory.graphPermutationEntropy`, which uses the primary neighborhood-set mean.
- Section III (lines 187 and 205): line 187 writes $1 \le i \le k - 1$ for $1 \le i \le n - 1$ in
  describing the directed path $\vec{P}_n$, and line 205 writes $\mathbb{Z}_n \times \mathbb{Z}_p$
  as finite index notation for $\{1, \dots, n\} \times \{1, \dots, p\}$ without cyclic wraparound
  (modeled here on `Fin n × Fin p` via `Digraph.orientedPath n`).
-/

@[expose] public section

namespace Papers.arxiv_2203_00550

open PaperLib.InformationTheory Finset Function
open scoped BigOperators

/-! ### 1. Cartesian box-product graph associated with a multivariate signal -/

section MultivariateSignalDigraph

/-- Default prior-free channel-interaction digraph $K_p$ on `Fin p`, defined as the bidirected
complete simple graph `(⊤ : SimpleGraph (Fin p)).toDigraph` in which every pair of distinct
channels interacts bidirectionally. -/
def defaultChannelInteraction (p : ℕ) : Digraph (Fin p) :=
  (⊤ : SimpleGraph (Fin p)).toDigraph

/-- Definitional unfolding of `defaultChannelInteraction`. -/
lemma defaultChannelInteraction_def (p : ℕ) :
    defaultChannelInteraction p = (⊤ : SimpleGraph (Fin p)).toDigraph := rfl

@[simp, grind =]
theorem defaultChannelInteraction_adj (p : ℕ) (s₁ s₂ : Fin p) :
    (defaultChannelInteraction p).Adj s₁ s₂ ↔ s₁ ≠ s₂ := by
  simp [defaultChannelInteraction_def]

/-- `defaultChannelInteraction` is loopless for every $p$. -/
@[simp]
theorem isLoopless_defaultChannelInteraction (p : ℕ) :
    (defaultChannelInteraction p).IsLoopless :=
  SimpleGraph.isLoopless_toDigraph _

/-- `defaultChannelInteraction` is symmetric for every $p$. -/
@[simp]
theorem isSymmetric_defaultChannelInteraction (p : ℕ) :
    (defaultChannelInteraction p).IsSymmetric :=
  SimpleGraph.isSymmetric_toDigraph _

/-- Every channel in `defaultChannelInteraction p` has outdegree $p - 1$. -/
@[simp]
theorem outDegree_defaultChannelInteraction {p : ℕ} (s : Fin p) :
    (defaultChannelInteraction p).outDegree s = p - 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hflt : Finset.univ.filter (fun w : Fin p ↦ (defaultChannelInteraction p).Adj s w) =
      Finset.univ.erase s := by
    ext w
    simp [eq_comm]
  rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]

/-- The total number of directed arcs in `defaultChannelInteraction p` equals $p (p - 1)$. -/
@[simp]
theorem arcCount_defaultChannelInteraction (p : ℕ) :
    (defaultChannelInteraction p).arcCount = p * (p - 1) := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp [outDegree_defaultChannelInteraction]

/-- When $p \ge 2$, every channel in `defaultChannelInteraction p` has at least one outgoing
interaction arc. -/
theorem forall_exists_adj_defaultChannelInteraction {p : ℕ} (hp : 2 ≤ p) :
    ∀ s : Fin p, ∃ s' : Fin p, (defaultChannelInteraction p).Adj s s' := by
  intro s
  by_cases hs : s.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [defaultChannelInteraction_adj]
    intro h
    have hval : s.val = 1 := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [defaultChannelInteraction_adj]
    intro h
    have hval : s.val = 0 := congrArg Fin.val h
    exact hs hval

/-- Cartesian box-product digraph $\mathcal{G}_{\mathbf{U}} = \vec{P}_n \square I$ on
`Fin n × Fin p` associated with a $p$-channel multivariate signal of length $n$ and
channel-interaction digraph $I$. -/
def multivariateSignalDigraph (n : ℕ) {p : ℕ} (I : Digraph (Fin p)) :
    Digraph (Fin n × Fin p) :=
  (Digraph.orientedPath n).boxProd I

/-- Definitional unfolding of `multivariateSignalDigraph`. -/
lemma multivariateSignalDigraph_def (n : ℕ) {p : ℕ} (I : Digraph (Fin p)) :
    multivariateSignalDigraph n I = (Digraph.orientedPath n).boxProd I := rfl

@[simp, grind =]
theorem multivariateSignalDigraph_adj (n : ℕ) {p : ℕ} (I : Digraph (Fin p))
    (q₁ q₂ : Fin n × Fin p) :
    (multivariateSignalDigraph n I).Adj q₁ q₂ ↔
      (q₁.1.val + 1 = q₂.1.val ∧ q₁.2 = q₂.2) ∨ (q₁.1 = q₂.1 ∧ I.Adj q₁.2 q₂.2) := by
  simp [multivariateSignalDigraph_def]

/-- Whenever the channel-interaction digraph $I$ is loopless, `multivariateSignalDigraph n I` is
loopless. -/
theorem isLoopless_multivariateSignalDigraph (n : ℕ) {p : ℕ} {I : Digraph (Fin p)}
    (hI : I.IsLoopless) :
    (multivariateSignalDigraph n I).IsLoopless := by
  rw [multivariateSignalDigraph_def]
  exact (Digraph.isOriented_orientedPath n).isLoopless.boxProd hI

/-- Outdegree additivity at each sample-channel vertex $q = (t, s)$ in
`multivariateSignalDigraph n I` (unconditional in $I$ since $\vec{P}_n$ is loopless). -/
theorem outDegree_multivariateSignalDigraph (n : ℕ) {p : ℕ} (I : Digraph (Fin p))
    (q : Fin n × Fin p) :
    (multivariateSignalDigraph n I).outDegree q =
      (Digraph.orientedPath n).outDegree q.1 + I.outDegree q.2 := by
  rw [multivariateSignalDigraph_def]
  exact Digraph.outDegree_boxProd (.inl (Digraph.isOriented_orientedPath n).isLoopless) q

/-- Indegree additivity at each sample-channel vertex $q = (t, s)$ in
`multivariateSignalDigraph n I` (unconditional in $I$ since $\vec{P}_n$ is loopless). -/
theorem inDegree_multivariateSignalDigraph (n : ℕ) {p : ℕ} (I : Digraph (Fin p))
    (q : Fin n × Fin p) :
    (multivariateSignalDigraph n I).inDegree q =
      (Digraph.orientedPath n).inDegree q.1 + I.inDegree q.2 := by
  rw [multivariateSignalDigraph_def]
  exact Digraph.inDegree_boxProd (.inl (Digraph.isOriented_orientedPath n).isLoopless) q

/-- Exact total arc count of `multivariateSignalDigraph n I`:
$|\mathcal{E}(\vec{P}_n \square I)| = (n - 1) p + n |\mathcal{E}(I)|$. -/
@[simp]
theorem arcCount_multivariateSignalDigraph (n : ℕ) {p : ℕ} (I : Digraph (Fin p)) :
    (multivariateSignalDigraph n I).arcCount = (n - 1) * p + n * I.arcCount := by
  rw [multivariateSignalDigraph_def,
    Digraph.arcCount_boxProd (.inl (Digraph.isOriented_orientedPath n).isLoopless),
    Digraph.arcCount_orientedPath, Fintype.card_fin, Fintype.card_fin]

/-- Whenever every channel in $I$ has at least one outgoing interaction arc, every vertex in
`multivariateSignalDigraph n I` is active for all $m, L \in \mathbb{N}$ (including at the final
sample time $t = n - 1$). -/
theorem graphActiveVertices_multivariateSignalDigraph_eq_univ_of_forall_exists_adj
    (n : ℕ) {p : ℕ} {I : Digraph (Fin p)} (hI : ∀ s : Fin p, ∃ s' : Fin p, I.Adj s s')
    (m L : ℕ) :
    graphActiveVertices (multivariateSignalDigraph n I) m L = Finset.univ := by
  refine graphActiveVertices_eq_univ_of_forall_exists_adj fun q ↦ ?_
  obtain ⟨s', hs'⟩ := hI q.2
  exact ⟨(q.1, s'), (multivariateSignalDigraph_adj n I q (q.1, s')).mpr (.inr ⟨rfl, hs'⟩)⟩

/-- Default Cartesian box-product digraph $\vec{P}_n \square K_p$ associated with an $n$-sample,
$p$-channel multivariate signal without prior channel-interaction constraints. -/
def multivariateSignalDefaultDigraph (n p : ℕ) : Digraph (Fin n × Fin p) :=
  multivariateSignalDigraph n (defaultChannelInteraction p)

/-- Definitional unfolding of `multivariateSignalDefaultDigraph`. -/
lemma multivariateSignalDefaultDigraph_def (n p : ℕ) :
    multivariateSignalDefaultDigraph n p =
      multivariateSignalDigraph n (defaultChannelInteraction p) := rfl

@[simp, grind =]
theorem multivariateSignalDefaultDigraph_adj (n p : ℕ) (q₁ q₂ : Fin n × Fin p) :
    (multivariateSignalDefaultDigraph n p).Adj q₁ q₂ ↔
      (q₁.1.val + 1 = q₂.1.val ∧ q₁.2 = q₂.2) ∨ (q₁.1 = q₂.1 ∧ q₁.2 ≠ q₂.2) := by
  simp [multivariateSignalDefaultDigraph_def]

/-- `multivariateSignalDefaultDigraph` is loopless for all $n$ and $p$. -/
@[simp]
theorem isLoopless_multivariateSignalDefaultDigraph (n p : ℕ) :
    (multivariateSignalDefaultDigraph n p).IsLoopless :=
  isLoopless_multivariateSignalDigraph n (isLoopless_defaultChannelInteraction p)

/-- Exact total arc count of `multivariateSignalDefaultDigraph n p`:
$|\mathcal{E}(\vec{P}_n \square K_p)| = (n - 1) p + n (p (p - 1))$. -/
@[simp]
theorem arcCount_multivariateSignalDefaultDigraph (n p : ℕ) :
    (multivariateSignalDefaultDigraph n p).arcCount = (n - 1) * p + n * (p * (p - 1)) := by
  rw [multivariateSignalDefaultDigraph_def, arcCount_multivariateSignalDigraph,
    arcCount_defaultChannelInteraction]

/-- Whenever $p \ge 2$, every sample-channel vertex in `multivariateSignalDefaultDigraph n p` is
active for all $m, L \in \mathbb{N}$. -/
theorem graphActiveVertices_multivariateSignalDefaultDigraph_eq_univ
    (n : ℕ) {p : ℕ} (hp : 2 ≤ p) (m L : ℕ) :
    graphActiveVertices (multivariateSignalDefaultDigraph n p) m L = Finset.univ := by
  rw [multivariateSignalDefaultDigraph_def]
  exact graphActiveVertices_multivariateSignalDigraph_eq_univ_of_forall_exists_adj n
    (forall_exists_adj_defaultChannelInteraction hp) m L

/-- Concrete $n = 7, p = 4$ default complete-interaction graph $\vec{P}_7 \square K_4$:
$28$ vertices, $108$ directed arcs ($6 \cdot 4$ temporal arcs plus $7 \cdot 12$ cross-channel
arcs), and full active vertex set for every $(m, L)$. -/
theorem example1_default_seven_four :
    Fintype.card (Fin 7 × Fin 4) = 28 ∧
      (multivariateSignalDefaultDigraph 7 4).arcCount = 108 ∧
      ∀ m L, graphActiveVertices (multivariateSignalDefaultDigraph 7 4) m L = Finset.univ := by
  refine ⟨by simp, ?_, fun m L ↦
    graphActiveVertices_multivariateSignalDefaultDigraph_eq_univ 7 (by omega) m L⟩
  rw [arcCount_multivariateSignalDefaultDigraph]

/-- Undirected linear-chain (path) channel-interaction simple graph on `Fin p`, connecting channels
`s₁` and `s₂` when `s₁.val + 1 = s₂.val` or `s₂.val + 1 = s₁.val`. -/
def pathChannelGraph (p : ℕ) : SimpleGraph (Fin p) where
  Adj s₁ s₂ := s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of `pathChannelGraph`. -/
lemma pathChannelGraph_def (p : ℕ) :
    pathChannelGraph p =
      { Adj := fun s₁ s₂ ↦ s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := rfl

@[simp, grind =]
theorem pathChannelGraph_adj (p : ℕ) (s₁ s₂ : Fin p) :
    (pathChannelGraph p).Adj s₁ s₂ ↔ s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val := .rfl

/-- Concrete $n = 7, p = 4$ non-complete undirected path channel-interaction example
$\vec{P}_7 \square P_4$: `(pathChannelGraph 4).toDigraph` is symmetric and strictly sparser than
`defaultChannelInteraction 4`, gives $66$ directed arcs in $\vec{P}_7 \square P_4$ ($24$ temporal
arcs plus $7 \cdot 6$ cross-channel arcs), and retains full active vertex set for every
$(m, L)$. -/
theorem example1_noncomplete_seven_four :
    (pathChannelGraph 4).toDigraph ≠ defaultChannelInteraction 4 ∧
      (pathChannelGraph 4).toDigraph.IsSymmetric ∧
      (multivariateSignalDigraph 7 (pathChannelGraph 4).toDigraph).arcCount = 66 ∧
      ∀ m L,
        graphActiveVertices (multivariateSignalDigraph 7 (pathChannelGraph 4).toDigraph) m L =
          Finset.univ := by
  refine ⟨?_, SimpleGraph.isSymmetric_toDigraph _, ?_, ?_⟩
  · intro heq
    have hadj : (pathChannelGraph 4).toDigraph.Adj 0 2 ↔
        (defaultChannelInteraction 4).Adj 0 2 :=
      (congrArg (fun D : Digraph (Fin 4) ↦ D.Adj 0 2) heq).to_iff
    simp at hadj
  · classical
    have harc4 : (pathChannelGraph 4).toDigraph.arcCount = 6 := by
      rw [Digraph.arcCount_eq_card_filter]
      have hflt :
          Finset.univ.filter
            (fun q : Fin 4 × Fin 4 ↦ (pathChannelGraph 4).toDigraph.Adj q.1 q.2) =
            Finset.univ.filter
              (fun q : Fin 4 × Fin 4 ↦ q.1.val + 1 = q.2.val ∨ q.2.val + 1 = q.1.val) := by
        ext q
        simp
      rw [hflt]
      decide
    rw [arcCount_multivariateSignalDigraph, harc4]
  · intro m L
    refine graphActiveVertices_multivariateSignalDigraph_eq_univ_of_forall_exists_adj 7 ?_ m L
    intro s
    fin_cases s
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

end MultivariateSignalDigraph

/-! ### 2. Graph-product multivariate permutation entropy (`MPE_G`) -/

section MultivariatePermEntropy

/-- Fabila-Carrasco–Tan–Escudero graph-product multivariate permutation entropy
$\mathrm{MPE}_G(U, m, L)$ of a $p$-channel time series
$U : \mathrm{Fin}\,n \times \mathrm{Fin}\,p \to \mathbb{R}$ with channel-interaction digraph $I$,
defined as the graph-signal permutation entropy of $U$ on $\vec{P}_n \square I$. -/
noncomputable def multivariatePermEntropy {n p : ℕ} (I : Digraph (Fin p))
    (U : Fin n × Fin p → ℝ) (m L : ℕ) : ℝ :=
  graphPermutationEntropy (multivariateSignalDigraph n I) U m L

/-- Definitional unfolding of `multivariatePermEntropy`. -/
lemma multivariatePermEntropy_def {n p : ℕ} (I : Digraph (Fin p))
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariatePermEntropy I U m L =
      graphPermutationEntropy (multivariateSignalDigraph n I) U m L := rfl

/-- Graph-product multivariate permutation entropy of $U$ with respect to an undirected
channel-interaction simple graph $G$ on `Fin p`, viewing undirected edges as bidirected arcs via
`G.toDigraph`. -/
noncomputable def multivariatePermEntropySimple {n p : ℕ} (G : SimpleGraph (Fin p))
    (U : Fin n × Fin p → ℝ) (m L : ℕ) : ℝ :=
  multivariatePermEntropy G.toDigraph U m L

/-- Definitional unfolding of `multivariatePermEntropySimple`. -/
lemma multivariatePermEntropySimple_def {n p : ℕ} (G : SimpleGraph (Fin p))
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariatePermEntropySimple G U m L = multivariatePermEntropy G.toDigraph U m L := rfl

/-- Default (prior-free) graph-product multivariate permutation entropy of $U$, using the complete
loopless channel-interaction digraph `defaultChannelInteraction p` ($K_p$). -/
noncomputable def multivariatePermEntropyDefault {n p : ℕ}
    (U : Fin n × Fin p → ℝ) (m L : ℕ) : ℝ :=
  multivariatePermEntropy (defaultChannelInteraction p) U m L

/-- Definitional unfolding of `multivariatePermEntropyDefault`. -/
lemma multivariatePermEntropyDefault_def {n p : ℕ}
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariatePermEntropyDefault U m L =
      multivariatePermEntropy (defaultChannelInteraction p) U m L := rfl

/-- Graph-product multivariate permutation entropy is nonnegative for all $I$, $U$, $m$, and
$L$. -/
theorem multivariatePermEntropy_nonneg {n p : ℕ} (I : Digraph (Fin p))
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    0 ≤ multivariatePermEntropy I U m L := by
  rw [multivariatePermEntropy_def]
  exact graphPermutationEntropy_nonneg _ U m L

/-- Default graph-product multivariate permutation entropy is nonnegative for all $U$, $m$, and
$L$. -/
theorem multivariatePermEntropyDefault_nonneg {n p : ℕ}
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    0 ≤ multivariatePermEntropyDefault U m L := by
  rw [multivariatePermEntropyDefault_def]
  exact multivariatePermEntropy_nonneg _ U m L

/-- For $m \ge 2$ and nonempty active vertex set on $\vec{P}_n \square I$,
`multivariatePermEntropy I U m L ≤ 1`. -/
theorem multivariatePermEntropy_le_one {n p m L : ℕ} (I : Digraph (Fin p))
    (U : Fin n × Fin p → ℝ) (hm : 2 ≤ m)
    (hact : (graphActiveVertices (multivariateSignalDigraph n I) m L).Nonempty) :
    multivariatePermEntropy I U m L ≤ 1 := by
  rw [multivariatePermEntropy_def]
  exact graphPermutationEntropy_le_one _ U hm hact

/-- For $m \ge 2$, $n \ge 1$, and $p \ge 2$, default graph-product multivariate permutation entropy
is at most $1$. -/
theorem multivariatePermEntropyDefault_le_one {n p m L : ℕ}
    (U : Fin n × Fin p → ℝ) (hm : 2 ≤ m) (hn : 1 ≤ n) (hp : 2 ≤ p) :
    multivariatePermEntropyDefault U m L ≤ 1 := by
  rw [multivariatePermEntropyDefault_def]
  refine multivariatePermEntropy_le_one _ U hm ?_
  rw [← multivariateSignalDefaultDigraph_def,
    graphActiveVertices_multivariateSignalDefaultDigraph_eq_univ n hp m L]
  exact ⟨(⟨0, hn⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩

/-- Positive affine rescaling $u \mapsto a u + b$ ($a > 0$) leaves `multivariatePermEntropy`
invariant. -/
theorem multivariatePermEntropy_affine_pos {n p : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (I : Digraph (Fin p)) (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariatePermEntropy I (fun q ↦ a * U q + b) m L =
      multivariatePermEntropy I U m L := by
  rw [multivariatePermEntropy_def, multivariatePermEntropy_def,
    graphPermutationEntropy_affine_pos _ U m L ha b]

/-- Positive affine rescaling $u \mapsto a u + b$ ($a > 0$) leaves
`multivariatePermEntropyDefault` invariant. -/
theorem multivariatePermEntropyDefault_affine_pos {n p : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariatePermEntropyDefault (fun q ↦ a * U q + b) m L =
      multivariatePermEntropyDefault U m L := by
  rw [multivariatePermEntropyDefault_def, multivariatePermEntropyDefault_def,
    multivariatePermEntropy_affine_pos ha b]

/-- Every constant multivariate signal has zero `multivariatePermEntropy`. -/
@[simp]
theorem multivariatePermEntropy_const {n p : ℕ} (I : Digraph (Fin p)) (c : ℝ) (m L : ℕ) :
    multivariatePermEntropy I (fun _ : Fin n × Fin p ↦ c) m L = 0 := by
  rw [multivariatePermEntropy_def, graphPermutationEntropy_const]

/-- Every constant multivariate signal has zero `multivariatePermEntropyDefault`. -/
@[simp]
theorem multivariatePermEntropyDefault_const {n p : ℕ} (c : ℝ) (m L : ℕ) :
    multivariatePermEntropyDefault (fun _ : Fin n × Fin p ↦ c) m L = 0 := by
  rw [multivariatePermEntropyDefault_def, multivariatePermEntropy_const]

/-- **Channel-digraph isomorphism invariance of $\mathrm{MPE}_G$**: any digraph isomorphism
$\varphi : I_1 \xrightarrow{\sim} I_2$ between channel-interaction digraphs pulls
`multivariatePermEntropy` back along $(t, s) \mapsto U(t, \varphi(s))$. -/
theorem multivariatePermEntropy_channelIso {n p₁ p₂ : ℕ}
    {I₁ : Digraph (Fin p₁)} {I₂ : Digraph (Fin p₂)} (φ : I₁.Iso I₂)
    (U : Fin n × Fin p₂ → ℝ) (m L : ℕ) :
    multivariatePermEntropy I₂ U m L =
      multivariatePermEntropy I₁ (fun q ↦ U (q.1, φ q.2)) m L := by
  let ψ : ((Digraph.orientedPath n).boxProd I₁).Iso ((Digraph.orientedPath n).boxProd I₂) :=
    Digraph.Iso.boxProd (RelIso.refl (Digraph.orientedPath n).Adj) φ
  rw [multivariatePermEntropy_def, multivariatePermEntropy_def, multivariateSignalDigraph_def,
    multivariateSignalDigraph_def]
  exact graphPermutationEntropy_iso ψ U m L

/-- **Channel-permutation symmetry of default $\mathrm{MPE}_G$**: permuting channels by any
$\sigma \in \mathfrak{S}_p$ leaves `multivariatePermEntropyDefault` invariant. -/
theorem multivariatePermEntropyDefault_perm_channels {n p : ℕ} (σ : Equiv.Perm (Fin p))
    (U : Fin n × Fin p → ℝ) (m L : ℕ) :
    multivariatePermEntropyDefault (fun q ↦ U (q.1, σ q.2)) m L =
      multivariatePermEntropyDefault U m L := by
  let φ : (defaultChannelInteraction p).Iso (defaultChannelInteraction p) :=
    { toEquiv := σ
      map_rel_iff' := fun {s₁ s₂} ↦ by
        simp only [defaultChannelInteraction_adj, ne_eq, σ.injective.eq_iff] }
  rw [multivariatePermEntropyDefault_def, multivariatePermEntropyDefault_def]
  exact (multivariatePermEntropy_channelIso φ U m L).symm

end MultivariatePermEntropy

end Papers.arxiv_2203_00550
