module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lhouari Nourine, Simon Vilmin,
   "Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
   elements", arXiv:2202.05536, https://arxiv.org/abs/2202.05536, DOI:
   https://doi.org/10.1016/j.tcs.2023.114030. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ZeroOneCongruence
public import Papers.arxiv_2202_05536.Splits

/-!
# H-Factor Decompositions, Uniqueness of H-Factors, and Subdirect Irreducibility

This module formalizes irreducible H-factors, H-factor decomposition trees (`Σ`-trees into
H-factors), the recursive `H-BuildTree` algorithm, the uniqueness of H-factors across all
H-factor `Σ`-trees, the concrete H-factor example and its premise-component erratum, the
inclusion of every closure system in the direct product of its H-factors, and the comparison
with lattice-theoretic subdirect irreducibility of Lhouari Nourine and Simon Vilmin,
*"Hierarchical decompositions of implicational bases for the enumeration of meet-irreducible
elements"*, `arXiv:2202.05536` (`arXiv:2202.05536v2`, *Theoretical Computer Science*, 2023, staged
in `arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Irreducible H-factors and H-factor `Σ`-trees**: `ImplicationalBase.IsIrreducibleHFactor`,
  `HFactorNode`, `HFactorNode.ground`, `HFactorNode.numLeaves`, `HFactorNode.leafFactors`,
  `HFactorNode.leafFactorSet`, `HFactorTree`, `HFactorTree.numLeaves`, `HFactorTree.leafFactorSet`,
  `ImplicationalBase.IsHFactorNode`, `ImplicationalBase.IsHFactorTree`,
  `ImplicationalBase.hBuildNode`, `ImplicationalBase.hBuildTree`, and
  `ImplicationalBase.isHFactorTree_hBuildTree`.
- **Uniqueness of H-factors and concrete H-factor example**:
  `ImplicationalBase.IsHFactorNode.leafFactorSet_eq`,
  `ImplicationalBase.IsHFactorTree.leafFactorSet_eq`,
  `ImplicationalBase.IsHFactorTree.numLeaves_eq`,
  `ImplicationalBase.IsHFactorTree.leafRuleSets_eq`, `ImplicationalBase.exampleHFactorsBase`,
  `ImplicationalBase.exampleHFactorsBase_premiseComponents`,
  `ImplicationalBase.exampleHFactorsTree`, and
  `ImplicationalBase.isHFactorTree_exampleHFactorsTree`.
- **Direct product of H-factors and subdirect irreducibility**:
  `ImplicationalBase.hFactorProdClosureSystem`, `ImplicationalBase.hFactorProdOrderIso`,
  `ImplicationalBase.IsHFactorTree.closed_subset_hFactorProdClosureSystem`,
  `ImplicationalBase.IsHFactorTree.eq_biUnion_inter_leafFactorSet`,
  `ImplicationalBase.hFactorSubdirectEmbedding`, `ClosureSystem.IsSubdirectlyIrreducible`,
  `ClosureSystem.isSubdirectlyIrreducible_iff_infIrred_bot`,
  `ClosureSystem.isSubdirectlyIrreducible_of_isSimpleLattice`, `ImplicationalBase.exampleM3Base`,
  `ImplicationalBase.isSubdirectlyIrreducible_exampleM3Base`,
  `ImplicationalBase.exampleSubdirectFactorBBase`,
  `ImplicationalBase.isSubdirectlyIrreducible_exampleSubdirectFactorBBase`,
  `ImplicationalBase.exampleSubdirectFactorCBase`,
  `ImplicationalBase.isSubdirectlyIrreducible_exampleSubdirectFactorCBase`,
  `ImplicationalBase.exampleSubdirectSplitBase`, and
  `ImplicationalBase.isSubdirectlyIrreducible_exampleSubdirectSplitBase`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2202.05536v2`):

- Section 2.3, `alg:trad:build-tree-2`, `ex:trad:h-factors`, `fig:trad:h-factors`, and
  `prop:trad:leaves` (lines 1424–1533): `ImplicationalBase.IsIrreducibleHFactor`, `HFactorNode`,
  `HFactorTree`, `ImplicationalBase.IsHFactorNode`, `ImplicationalBase.IsHFactorTree`,
  `ImplicationalBase.hBuildTree`, `ImplicationalBase.isHFactorTree_hBuildTree`,
  `ImplicationalBase.IsHFactorTree.leafFactorSet_eq`,
  `ImplicationalBase.IsHFactorTree.numLeaves_eq`, `ImplicationalBase.IsHFactorTree.leafRuleSets_eq`,
  `ImplicationalBase.exampleHFactorsBase`, and `ImplicationalBase.exampleHFactorsTree`.
- Section 2.4, `fig:trad:h-factors-cs`, `fig:trad:subdirect-2`, `fig:trad:subdirect`, and
  `cor:trad:subdirect` (lines 1535–1560, 1705–1755): `ImplicationalBase.hFactorProdClosureSystem`,
  `ImplicationalBase.hFactorProdOrderIso`,
  `ImplicationalBase.IsHFactorTree.closed_subset_hFactorProdClosureSystem`,
  `ImplicationalBase.hFactorSubdirectEmbedding`, `ClosureSystem.IsSubdirectlyIrreducible`,
  `ImplicationalBase.exampleM3Base`, `ImplicationalBase.exampleSubdirectFactorBBase`,
  `ImplicationalBase.exampleSubdirectFactorCBase`, and
  `ImplicationalBase.exampleSubdirectSplitBase`.

## Formalization Notes

- **Typo `{3}` for `{6}` in the premise-connected components of `ex:trad:h-factors`**
  (`arXiv:2202.05536v2`, `arxiv.tex`, line 1478): For
  $\mathcal{U} = \{1, 2, 3, 4, 5, 6\}$ and
  $\Sigma = \{45 \to 1, 12 \to 3, 23 \to 1, 13 \to 2, 3 \to 6, 1 \to 4\}$, the text writes that the
  premise-connected components of $\Sigma$ are $\{4, 5\}$, $\{1, 2, 3\}$, and $\{3\}$. Since $3$
  already lies in $\{1, 2, 3\}$ while $6$ appears in no multi-element premise (and Figure 8 has
  leaf $6$), $\{3\}$ is not a premise-connected component and the third component is $\{6\}$. We
  verify `ImplicationalBase.IsStandardBase`, `ImplicationalBase.IsLoopFree`, and
  `ClosureSystem.IsStandard` for `ImplicationalBase.exampleHFactorsBase`, prove the counterexamples
  `ImplicationalBase.three_notMem_exampleHFactorsBase_premiseComponents` and
  `ImplicationalBase.exampleHFactorsBase_premiseComponents_ne`, and establish
  `ImplicationalBase.exampleHFactorsBase_premiseComponents`
  (`exampleHFactorsBase.premiseComponents = {{4, 5}, {1, 2, 3}, {6}}`).
-/

@[expose] public section

namespace Papers.arxiv_2202_05536

/-- Non-empty full rooted binary decomposition tree into H-factors over an element type `α`. -/
inductive HFactorNode (α : Type*) : Type _
  /-- Leaf H-factor with ground set `ground` and restricted rule set `rules`. -/
  | leaf (ground : Finset α) (rules : Finset (Implication α))
  /-- Interior split node with bipartite `rules` and `left` and `right` child subtrees. -/
  | node (rules : Finset (Implication α)) (left right : HFactorNode α)
  deriving DecidableEq

namespace HFactorNode
section Basic
variable {α : Type*}

/-- Ground set spanned by the leaves of an `HFactorNode`. -/
def ground [DecidableEq α] : HFactorNode α → Finset α
  | .leaf U _ => U
  | .node _ l r => l.ground ∪ r.ground
@[simp, grind =] theorem ground_leaf [DecidableEq α] (U : Finset α)
    (R : Finset (Implication α)) : (leaf U R).ground = U := rfl
@[simp, grind =] theorem ground_node [DecidableEq α] (S : Finset (Implication α))
    (l r : HFactorNode α) : (node S l r).ground = l.ground ∪ r.ground := rfl

/-- Number of leaves of an `HFactorNode`. -/
def numLeaves : HFactorNode α → ℕ
  | .leaf _ _ => 1
  | .node _ l r => l.numLeaves + r.numLeaves
@[simp, grind =] theorem numLeaves_leaf (U : Finset α) (R : Finset (Implication α)) :
    (leaf U R).numLeaves = 1 := rfl
@[simp, grind =] theorem numLeaves_node (S : Finset (Implication α)) (l r : HFactorNode α) :
    (node S l r).numLeaves = l.numLeaves + r.numLeaves := rfl
theorem numLeaves_pos (t : HFactorNode α) : 0 < t.numLeaves := by
  induction t with
  | leaf _ _ => simp
  | node _ _ _ ihl _ => simp only [numLeaves_node]; omega

/-- Ordered left-to-right list of leaf `(ground, rules)` pairs of an `HFactorNode`. -/
def leafFactors : HFactorNode α → List (Finset α × Finset (Implication α))
  | .leaf U R => [(U, R)]
  | .node _ l r => l.leafFactors ++ r.leafFactors
@[simp, grind =] theorem leafFactors_leaf (U : Finset α) (R : Finset (Implication α)) :
    (leaf U R).leafFactors = [(U, R)] := rfl
@[simp, grind =] theorem leafFactors_node (S : Finset (Implication α)) (l r : HFactorNode α) :
    (node S l r).leafFactors = l.leafFactors ++ r.leafFactors := rfl
@[simp, grind =] theorem length_leafFactors (t : HFactorNode α) :
    t.leafFactors.length = t.numLeaves := by
  induction t with | leaf _ _ => rfl | node _ _ _ ihl ihr => simp [ihl, ihr]

/-- Finite set of leaf `(ground, rules)` H-factor pairs of an `HFactorNode`. -/
def leafFactorSet [DecidableEq α] (t : HFactorNode α) :
    Finset (Finset α × Finset (Implication α)) := t.leafFactors.toFinset
theorem leafFactorSet_def [DecidableEq α] (t : HFactorNode α) :
    t.leafFactorSet = t.leafFactors.toFinset := rfl
@[simp, grind =] theorem mem_leafFactorSet_iff [DecidableEq α] {t : HFactorNode α}
    {p : Finset α × Finset (Implication α)} : p ∈ t.leafFactorSet ↔ p ∈ t.leafFactors :=
  List.mem_toFinset
@[simp, grind =] theorem leafFactorSet_leaf [DecidableEq α] (U : Finset α)
    (R : Finset (Implication α)) : (leaf U R).leafFactorSet = {(U, R)} := rfl
@[simp, grind =] theorem leafFactorSet_node [DecidableEq α] (S : Finset (Implication α))
    (l r : HFactorNode α) : (node S l r).leafFactorSet = l.leafFactorSet ∪ r.leafFactorSet := by
  simp [leafFactorSet_def]

end Basic
end HFactorNode

/-- Possibly empty rooted binary H-factor decomposition tree (`none` for an empty ground set). -/
abbrev HFactorTree (α : Type*) : Type _ := Option (HFactorNode α)

namespace HFactorTree
variable {α : Type*}

/-- Number of leaves of an `HFactorTree`. -/
def numLeaves : HFactorTree α → ℕ
  | none => 0
  | some t => t.numLeaves
@[simp, grind =] theorem numLeaves_none : numLeaves (α := α) none = 0 := rfl
@[simp, grind =] theorem numLeaves_some (t : HFactorNode α) : numLeaves (some t) = t.numLeaves :=
  rfl

/-- Finite set of leaf `(ground, rules)` H-factor pairs of an `HFactorTree`. -/
def leafFactorSet [DecidableEq α] : HFactorTree α → Finset (Finset α × Finset (Implication α))
  | none => ∅
  | some t => t.leafFactorSet
@[simp, grind =] theorem leafFactorSet_none [DecidableEq α] :
    leafFactorSet (α := α) none = ∅ := rfl
@[simp, grind =] theorem leafFactorSet_some [DecidableEq α] (t : HFactorNode α) :
    leafFactorSet (some t) = t.leafFactorSet := rfl

end HFactorTree

namespace ImplicationalBase
section HFactorTrees
variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- An implicational base `B` over `V` is an irreducible H-factor if `V` is non-empty and `B` is
premise-connected (equivalently, `B` admits no split). -/
def IsIrreducibleHFactor (B : ImplicationalBase V) : Prop := V.Nonempty ∧ B.IsPremiseConnected
theorem isIrreducibleHFactor_def (B : ImplicationalBase V) :
    B.IsIrreducibleHFactor = (V.Nonempty ∧ B.IsPremiseConnected) := rfl
theorem isIrreducibleHFactor_iff (B : ImplicationalBase V) :
    B.IsIrreducibleHFactor ↔ V.Nonempty ∧ B.IsPremiseConnected := Iff.rfl

/-- Decidability of `B.IsIrreducibleHFactor`. -/
instance instDecidableIsIrreducibleHFactor (B : ImplicationalBase V) :
    Decidable B.IsIrreducibleHFactor :=
  inferInstanceAs (Decidable (V.Nonempty ∧ B.IsPremiseConnected))

/-- Characterization of irreducible H-factors via absence of splits on a non-empty ground set. -/
theorem isIrreducibleHFactor_iff_not_hasSplit (B : ImplicationalBase V) :
    B.IsIrreducibleHFactor ↔ V.Nonempty ∧ ¬ B.HasSplit := by
  rw [isIrreducibleHFactor_iff, not_hasSplit_iff_isPremiseConnected]

/-- Validity predicate stating that `t : HFactorNode α` is a non-empty H-factor `Σ`-tree for `B`. -/
def IsHFactorNode {V : Finset α} (B : ImplicationalBase V) : HFactorNode α → Prop
  | .leaf U R => U = V ∧ V.Nonempty ∧ R = B.rules ∧ B.IsPremiseConnected
  | .node S l r =>
      B.IsSplit l.ground r.ground ∧
        S = B.rules \ ((B.restrict l.ground).rules ∪ (B.restrict r.ground).rules) ∧
        (B.restrict l.ground).IsHFactorNode l ∧ (B.restrict r.ground).IsHFactorNode r
@[simp, grind =] theorem isHFactorNode_leaf_iff (B : ImplicationalBase V) (U : Finset α)
    (R : Finset (Implication α)) :
    B.IsHFactorNode (.leaf U R) ↔ U = V ∧ V.Nonempty ∧ R = B.rules ∧ B.IsPremiseConnected :=
  Iff.rfl
@[simp, grind =] theorem isHFactorNode_node_iff (B : ImplicationalBase V)
    (S : Finset (Implication α)) (l r : HFactorNode α) :
    B.IsHFactorNode (.node S l r) ↔ B.IsSplit l.ground r.ground ∧
      S = B.rules \ ((B.restrict l.ground).rules ∪ (B.restrict r.ground).rules) ∧
      (B.restrict l.ground).IsHFactorNode l ∧ (B.restrict r.ground).IsHFactorNode r := Iff.rfl

/-- Decidability of `B.IsHFactorNode t`. -/
instance instDecidableIsHFactorNode {V : Finset α} (B : ImplicationalBase V) :
    (t : HFactorNode α) → Decidable (B.IsHFactorNode t)
  | .leaf U R =>
    inferInstanceAs (Decidable (U = V ∧ V.Nonempty ∧ R = B.rules ∧ B.IsPremiseConnected))
  | .node S l r =>
    let _ := instDecidableIsHFactorNode (B.restrict l.ground) l
    let _ := instDecidableIsHFactorNode (B.restrict r.ground) r
    inferInstanceAs (Decidable (B.IsSplit l.ground r.ground ∧
      S = B.rules \ ((B.restrict l.ground).rules ∪ (B.restrict r.ground).rules) ∧
      (B.restrict l.ground).IsHFactorNode l ∧ (B.restrict r.ground).IsHFactorNode r))

/-- Validity predicate stating that `T : HFactorTree α` is an H-factor `Σ`-tree for `B`. -/
def IsHFactorTree (B : ImplicationalBase V) : HFactorTree α → Prop
  | none => V = ∅
  | some t => B.IsHFactorNode t
@[simp, grind =] theorem isHFactorTree_none_iff (B : ImplicationalBase V) :
    B.IsHFactorTree none ↔ V = ∅ := Iff.rfl
@[simp, grind =] theorem isHFactorTree_some_iff (B : ImplicationalBase V) (t : HFactorNode α) :
    B.IsHFactorTree (some t) ↔ B.IsHFactorNode t := Iff.rfl

/-- Decidability of `B.IsHFactorTree T`. -/
instance instDecidableIsHFactorTree (B : ImplicationalBase V) :
    (T : HFactorTree α) → Decidable (B.IsHFactorTree T)
  | none => inferInstanceAs (Decidable (V = ∅))
  | some t => instDecidableIsHFactorNode B t

/-- Every valid `HFactorNode` for `B` over `V` spans `V`. -/
theorem IsHFactorNode.ground_eq {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) : t.ground = V := by
  cases t with | leaf _ _ => exact ht.1 | node _ _ _ => exact ht.1.isBipartition.union_eq

/-- If `B` admits a valid `HFactorNode`, its ground set `V` is non-empty. -/
theorem IsHFactorNode.ground_nonempty {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) : V.Nonempty := by
  cases t with
  | leaf _ _ => exact ht.2.1
  | node _ _ _ =>
    obtain ⟨x, hx⟩ := ht.1.isBipartition.left_nonempty
    exact ⟨x, ht.1.isBipartition.subset_left hx⟩

/-- Every leaf `(U, R)` of a valid `HFactorNode` for `B` has `U` non-empty, `U ⊆ V`,
`R = (B.restrict U).rules`, and `(B.restrict U).IsPremiseConnected`. -/
theorem IsHFactorNode.mem_leafFactors {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) {U : Finset α} {R : Finset (Implication α)}
    (hmem : (U, R) ∈ t.leafFactors) :
    U.Nonempty ∧ U ⊆ V ∧ R = (B.restrict U).rules ∧ (B.restrict U).IsPremiseConnected := by
  induction t generalizing V B with
  | leaf U₀ R₀ =>
    rcases List.mem_singleton.mp hmem with ⟨rfl, rfl⟩
    rcases ht with ⟨rfl, hne, rfl, hconn⟩
    rw [B.restrict_self]; exact ⟨hne, Finset.Subset.rfl, rfl, hconn⟩
  | node S l r ihl ihr =>
    rcases ht with ⟨hsplit, -, hl, hr⟩
    rcases List.mem_append.mp hmem with hmemL | hmemR
    · rcases ihl hl hmemL with ⟨hne, hsub, hR, hconn⟩
      rw [B.restrict_restrict hsub] at hR hconn
      exact ⟨hne, hsub.trans hsplit.isBipartition.subset_left, hR, hconn⟩
    · rcases ihr hr hmemR with ⟨hne, hsub, hR, hconn⟩
      rw [B.restrict_restrict hsub] at hR hconn
      exact ⟨hne, hsub.trans hsplit.isBipartition.subset_right, hR, hconn⟩

/-- Set-membership form of `IsHFactorNode.mem_leafFactors` for `t.leafFactorSet`. -/
theorem IsHFactorNode.mem_leafFactorSet {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) {U : Finset α} {R : Finset (Implication α)}
    (hmem : (U, R) ∈ t.leafFactorSet) :
    U.Nonempty ∧ U ⊆ V ∧ R = (B.restrict U).rules ∧ (B.restrict U).IsPremiseConnected :=
  ht.mem_leafFactors (HFactorNode.mem_leafFactorSet_iff.mp hmem)
/-- Every leaf `(U, R)` of a valid `HFactorNode` induces an irreducible H-factor `B.restrict U`. -/
theorem IsHFactorNode.isIrreducibleHFactor_of_mem_leafFactorSet {B : ImplicationalBase V}
    {t : HFactorNode α} (ht : B.IsHFactorNode t) {U : Finset α} {R : Finset (Implication α)}
    (hmem : (U, R) ∈ t.leafFactorSet) : (B.restrict U).IsIrreducibleHFactor := by
  rcases ht.mem_leafFactorSet hmem with ⟨hne, -, -, hconn⟩; exact ⟨hne, hconn⟩

/-- The leaf ground sets of a valid `HFactorNode` are list-pairwise disjoint. -/
theorem IsHFactorNode.pairwise_disjoint_leafFactors_fst {B : ImplicationalBase V}
    {t : HFactorNode α} (ht : B.IsHFactorNode t) :
    List.Pairwise Disjoint (t.leafFactors.map Prod.fst) := by
  induction t generalizing V B with
  | leaf _ _ => simp
  | node _ l r ihl ihr =>
    rcases ht with ⟨hsplit, -, hl, hr⟩
    rw [HFactorNode.leafFactors_node, List.map_append, List.pairwise_append]
    refine ⟨ihl hl, ihr hr, fun U₁ hU₁ U₂ hU₂ ↦ ?_⟩
    rcases List.mem_map.mp hU₁ with ⟨⟨U₁, R₁⟩, hm₁, rfl⟩
    rcases List.mem_map.mp hU₂ with ⟨⟨U₂, R₂⟩, hm₂, rfl⟩
    exact Disjoint.mono (hl.mem_leafFactors hm₁).2.1 (hr.mem_leafFactors hm₂).2.1
      hsplit.isBipartition.disjoint

omit [DecidableEq α] in
private lemma nodup_of_pairwise_disjoint {L : List (Finset α)} (hpw : List.Pairwise Disjoint L)
    (hne : ∀ U ∈ L, U.Nonempty) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons U Us ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw'⟩
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_,
      ih hpw' fun W hW ↦ hne W (List.mem_cons_of_mem U hW)⟩
    obtain ⟨x, hx⟩ := hne U List.mem_cons_self
    exact Finset.disjoint_left.mp (hdisj U hmem) hx hx

/-- The leaf ground sets of a valid `HFactorNode` have no duplicates. -/
theorem IsHFactorNode.nodup_leafFactors_fst {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) : (t.leafFactors.map Prod.fst).Nodup :=
  nodup_of_pairwise_disjoint ht.pairwise_disjoint_leafFactors_fst fun U hU ↦ by
    rcases List.mem_map.mp hU with ⟨⟨U, R⟩, hm, rfl⟩; exact (ht.mem_leafFactors hm).1
/-- The leaf list `t.leafFactors` of a valid `HFactorNode` has no duplicates. -/
theorem IsHFactorNode.nodup_leafFactors {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) : t.leafFactors.Nodup :=
  List.Nodup.of_map Prod.fst ht.nodup_leafFactors_fst
/-- For any valid `HFactorNode`, `(t.leafFactorSet).card = t.numLeaves`. -/
theorem IsHFactorNode.card_leafFactorSet {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) : t.leafFactorSet.card = t.numLeaves := by
  rw [HFactorNode.leafFactorSet_def, List.toFinset_card_of_nodup ht.nodup_leafFactors,
    HFactorNode.length_leafFactors]

/-- Distinct leaves in `t.leafFactorSet` of a valid `HFactorNode` have disjoint ground sets. -/
theorem IsHFactorNode.pairwiseDisjoint_leafFactorSet {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) :
    (t.leafFactorSet : Set (Finset α × Finset (Implication α))).PairwiseDisjoint Prod.fst := by
  induction t generalizing V B with
  | leaf _ _ => simp
  | node _ l r ihl ihr =>
    rcases ht with ⟨hsplit, -, hl, hr⟩
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, HFactorNode.leafFactorSet_node, Finset.mem_union] at hp₁ hp₂
    rcases hp₁ with hp₁ | hp₁ <;> rcases hp₂ with hp₂ | hp₂
    · exact ihl hl hp₁ hp₂ hne
    · exact Disjoint.mono (hl.mem_leafFactorSet hp₁).2.1 (hr.mem_leafFactorSet hp₂).2.1
        hsplit.isBipartition.disjoint
    · exact (Disjoint.mono (hl.mem_leafFactorSet hp₂).2.1 (hr.mem_leafFactorSet hp₁).2.1
        hsplit.isBipartition.disjoint).symm
    · exact ihr hr hp₁ hp₂ hne

/-- The union of the leaf ground sets of a valid `HFactorNode` equals `V`. -/
theorem IsHFactorNode.biUnion_leafFactorSet_fst {B : ImplicationalBase V} {t : HFactorNode α}
    (ht : B.IsHFactorNode t) : t.leafFactorSet.biUnion Prod.fst = V := by
  induction t generalizing V B with
  | leaf _ _ => simp [ht.1]
  | node _ l r ihl ihr =>
    rcases ht with ⟨hsplit, -, hl, hr⟩
    have hunion : (l.leafFactorSet ∪ r.leafFactorSet).biUnion Prod.fst =
        l.leafFactorSet.biUnion Prod.fst ∪ r.leafFactorSet.biUnion Prod.fst := by
      ext x; simp [Finset.mem_biUnion, or_and_right, exists_or]
    rw [HFactorNode.leafFactorSet_node, hunion, ihl hl, ihr hr, hsplit.isBipartition.union_eq]

/-- For any valid `HFactorTree`, `(leafFactorSet T).card = numLeaves T`. -/
theorem IsHFactorTree.card_leafFactorSet {B : ImplicationalBase V} {T : HFactorTree α}
    (hT : B.IsHFactorTree T) : (HFactorTree.leafFactorSet T).card = HFactorTree.numLeaves T := by
  cases T with | none => rfl | some _ => exact IsHFactorNode.card_leafFactorSet hT
/-- Every `(U, R) ∈ leafFactorSet T` of a valid `HFactorTree` satisfies `U.Nonempty`, `U ⊆ V`,
`R = (B.restrict U).rules`, and `(B.restrict U).IsPremiseConnected`. -/
theorem IsHFactorTree.mem_leafFactorSet {B : ImplicationalBase V} {T : HFactorTree α}
    (hT : B.IsHFactorTree T) {U : Finset α} {R : Finset (Implication α)}
    (hmem : (U, R) ∈ HFactorTree.leafFactorSet T) :
    U.Nonempty ∧ U ⊆ V ∧ R = (B.restrict U).rules ∧ (B.restrict U).IsPremiseConnected := by
  cases T with
  | none => exact False.elim (Finset.notMem_empty _ hmem)
  | some _ => exact IsHFactorNode.mem_leafFactorSet hT hmem
/-- Distinct leaves in `leafFactorSet T` of a valid `HFactorTree` have disjoint ground sets. -/
theorem IsHFactorTree.pairwiseDisjoint_leafFactorSet {B : ImplicationalBase V} {T : HFactorTree α}
    (hT : B.IsHFactorTree T) :
    (HFactorTree.leafFactorSet T :
      Set (Finset α × Finset (Implication α))).PairwiseDisjoint Prod.fst := by
  cases T with
  | none => intro _ hp₁; exact False.elim (Finset.notMem_empty _ hp₁)
  | some _ => exact IsHFactorNode.pairwiseDisjoint_leafFactorSet hT
/-- The union of the leaf ground sets of a valid `HFactorTree` equals `V`. -/
theorem IsHFactorTree.biUnion_leafFactorSet_fst {B : ImplicationalBase V} {T : HFactorTree α}
    (hT : B.IsHFactorTree T) : (HFactorTree.leafFactorSet T).biUnion Prod.fst = V := by
  cases T with
  | none => have hV : V = ∅ := hT; subst hV; rfl
  | some _ => exact IsHFactorNode.biUnion_leafFactorSet_fst hT

/-- Recursive construction of a non-empty H-factor `Σ`-tree node on `hV : V.Nonempty`, implementing
the non-empty branch of `H-BuildTree`. -/
noncomputable def hBuildNode {V : Finset α} (B : ImplicationalBase V) (hV : V.Nonempty) :
    HFactorNode α :=
  if _ : V.card = 1 then .leaf V B.rules
  else if hC : (B.premiseComponentOf hV.choose).card = V.card then .leaf V B.rules
  else
    let C := B.premiseComponentOf hV.choose
    have hCsub : C ⊆ V := B.premiseComponentOf_subset_ground hV.choose
    have hCne : C.Nonempty := B.premiseComponentOf_nonempty hV.choose_spec
    have hDiffNe : (V \ C).Nonempty := Finset.sdiff_nonempty.mpr fun hVsub ↦
      hC (congrArg Finset.card (Finset.Subset.antisymm hCsub hVsub))
    .node (B.rules \ ((B.restrict C).rules ∪ (B.restrict (V \ C)).rules))
      ((B.restrict C).hBuildNode hCne) ((B.restrict (V \ C)).hBuildNode hDiffNe)
termination_by V.card
decreasing_by
  · exact lt_of_le_of_ne (Finset.card_le_card hCsub) hC
  · have := Finset.card_pos.mpr hCne; have := Finset.card_sdiff_add_card_eq_card hCsub
    dsimp only [C] at *; omega

/-- Total `H-BuildTree` algorithm constructing an H-factor `Σ`-tree for any implicational base. -/
noncomputable def hBuildTree (B : ImplicationalBase V) : HFactorTree α :=
  if hV : V.Nonempty then some (B.hBuildNode hV) else none
theorem hBuildTree_def (B : ImplicationalBase V) :
    B.hBuildTree = if hV : V.Nonempty then some (B.hBuildNode hV) else none := rfl
@[simp] theorem hBuildTree_of_eq_empty {B : ImplicationalBase V} (hV : V = ∅) :
    B.hBuildTree = none := by subst hV; simp [hBuildTree_def]
theorem hBuildTree_of_nonempty {B : ImplicationalBase V} (hV : V.Nonempty) :
    B.hBuildTree = some (B.hBuildNode hV) := by simp [hBuildTree_def, hV]

/-- Correctness of `hBuildNode`: `B.hBuildNode hV` is a valid `HFactorNode` for `B`. -/
theorem isHFactorNode_hBuildNode {V : Finset α} (B : ImplicationalBase V) (hV : V.Nonempty) :
    B.IsHFactorNode (B.hBuildNode hV) := by
  rw [hBuildNode]; split_ifs with h1 hC
  · exact ⟨rfl, hV, rfl, B.isPremiseConnected_of_card_le_one (le_of_eq h1)⟩
  · have hEq : B.premiseComponentOf hV.choose = V :=
      Finset.eq_of_subset_of_card_le (B.premiseComponentOf_subset_ground hV.choose)
        (le_of_eq hC.symm)
    exact ⟨rfl, hV, rfl, (B.premiseComponentOf_eq_ground_iff hV.choose_spec).mp hEq⟩
  · dsimp only
    let C := B.premiseComponentOf hV.choose
    have hCsub : C ⊆ V := B.premiseComponentOf_subset_ground hV.choose
    have hCne : C.Nonempty := B.premiseComponentOf_nonempty hV.choose_spec
    have hDiffNe : (V \ C).Nonempty := Finset.sdiff_nonempty.mpr fun hVsub ↦
      hC (congrArg Finset.card (Finset.Subset.antisymm hCsub hVsub))
    have hl := isHFactorNode_hBuildNode (B.restrict C) hCne
    have hr := isHFactorNode_hBuildNode (B.restrict (V \ C)) hDiffNe
    have hsplit : B.IsSplit C (V \ C) :=
      B.isSplit_of_isPremiseComponent_ne (B.isPremiseComponent_premiseComponentOf hV.choose_spec)
        fun hEq ↦ hC (congrArg Finset.card hEq)
    rw [isHFactorNode_node_iff, hl.ground_eq, hr.ground_eq]
    exact ⟨hsplit, rfl, hl, hr⟩
termination_by V.card
decreasing_by
  · exact lt_of_le_of_ne (Finset.card_le_card hCsub) hC
  · have := Finset.card_pos.mpr hCne; have := Finset.card_sdiff_add_card_eq_card hCsub
    dsimp only [C] at *; omega

/-- Correctness of `H-BuildTree`: every implicational base admits a valid H-factor `Σ`-tree. -/
theorem isHFactorTree_hBuildTree (B : ImplicationalBase V) : B.IsHFactorTree B.hBuildTree := by
  rw [hBuildTree_def]; split_ifs with hV
  · exact B.isHFactorNode_hBuildNode hV
  · exact Finset.not_nonempty_iff_eq_empty.mp hV

end HFactorTrees

section UniquenessAndExample
variable {α : Type*} [DecidableEq α] {V : Finset α}

private lemma exists_mem_leafFactorSet_superset {V' : Finset α} {B' : ImplicationalBase V'}
    {t : HFactorNode α} (ht : B'.IsHFactorNode t) {U : Finset α}
    (hUV : U ⊆ V') (hconn : (B'.restrict U).IsPremiseConnected) :
    ∃ p ∈ t.leafFactorSet, U ⊆ p.1 := by
  induction t generalizing V' B' with
  | leaf U₂ R₂ => exact ⟨(U₂, R₂), by simp, ht.1 ▸ hUV⟩
  | node _ l r ihl ihr =>
    rcases ht with ⟨hsplit, -, hl, hr⟩
    rw [HFactorNode.leafFactorSet_node]
    by_cases hUl : U ⊆ l.ground
    · rcases ihl hl hUl (B'.restrict_restrict hUl ▸ hconn) with ⟨p, hp, hUp⟩
      exact ⟨p, Finset.mem_union_left _ hp, hUp⟩
    · by_cases hUr : U ⊆ r.ground
      · rcases ihr hr hUr (B'.restrict_restrict hUr ▸ hconn) with ⟨p, hp, hUp⟩
        exact ⟨p, Finset.mem_union_right _ hp, hUp⟩
      · obtain ⟨y, hyU, hyNotL⟩ := Finset.not_subset.mp hUl
        obtain ⟨x, hxU, hxNotR⟩ := Finset.not_subset.mp hUr
        have hyR : y ∈ r.ground :=
          (Finset.mem_union.mp (hsplit.isBipartition.union_eq ▸ hUV hyU)).resolve_left hyNotL
        have hxL : x ∈ l.ground :=
          (Finset.mem_union.mp (hsplit.isBipartition.union_eq ▸ hUV hxU)).resolve_right hxNotR
        exact False.elim ((HasSplit.not_isPremiseConnected ⟨_, _, hsplit.restrict hUV
          ⟨x, Finset.mem_inter.mpr ⟨hxU, hxL⟩⟩ ⟨y, Finset.mem_inter.mpr ⟨hyU, hyR⟩⟩⟩) hconn)

/-- Uniqueness of leaf H-factors on non-empty H-factor `Σ`-trees: any two valid `HFactorNode`
decompositions of `B` have identical leaf `(ground, rules)` H-factor sets. -/
theorem IsHFactorNode.leafFactorSet_eq {B : ImplicationalBase V} {t₁ t₂ : HFactorNode α}
    (h₁ : B.IsHFactorNode t₁) (h₂ : B.IsHFactorNode t₂) :
    t₁.leafFactorSet = t₂.leafFactorSet := by
  have hsub : ∀ {s₁ s₂ : HFactorNode α}, B.IsHFactorNode s₁ → B.IsHFactorNode s₂ →
      s₁.leafFactorSet ⊆ s₂.leafFactorSet := by
    rintro s₁ s₂ hs₁ hs₂ ⟨U₁, R₁⟩ hp₁
    rcases hs₁.mem_leafFactorSet hp₁ with ⟨hU₁ne, hU₁V, hR₁, hconn₁⟩
    rcases exists_mem_leafFactorSet_superset hs₂ hU₁V hconn₁ with ⟨⟨U₂, R₂⟩, hp₂, hU₁U₂⟩
    rcases hs₂.mem_leafFactorSet hp₂ with ⟨_, hU₂V, hR₂, hconn₂⟩
    rcases exists_mem_leafFactorSet_superset hs₁ hU₂V hconn₂ with ⟨⟨U₁', R₁'⟩, hp₁', hU₂U₁'⟩
    have hpEq : (U₁, R₁) = (U₁', R₁') := by
      by_contra hne; obtain ⟨u, hu⟩ := hU₁ne
      exact Finset.disjoint_left.mp (hs₁.pairwiseDisjoint_leafFactorSet hp₁ hp₁' hne)
        hu (hU₂U₁' (hU₁U₂ hu))
    rcases Prod.mk.inj hpEq with ⟨rfl, rfl⟩
    have hUEq : U₁ = U₂ := Finset.Subset.antisymm hU₁U₂ hU₂U₁'
    have hREq : R₁ = R₂ := by rw [hR₁, hUEq, hR₂]
    rwa [hUEq, hREq]
  exact Finset.Subset.antisymm (hsub h₁ h₂) (hsub h₂ h₁)

/-- Uniqueness of H-factors across all H-factor `Σ`-trees: any two valid `HFactorTree`
decompositions of `B` have the exact same set of leaf `(ground, rules)` H-factors. -/
theorem IsHFactorTree.leafFactorSet_eq {B : ImplicationalBase V} {T₁ T₂ : HFactorTree α}
    (h₁ : B.IsHFactorTree T₁) (h₂ : B.IsHFactorTree T₂) :
    HFactorTree.leafFactorSet T₁ = HFactorTree.leafFactorSet T₂ := by
  cases T₁ with
  | none =>
    cases T₂ with
    | none => rfl
    | some _ =>
      obtain ⟨x, hx⟩ := IsHFactorNode.ground_nonempty h₂
      exact False.elim (Finset.notMem_empty x ((h₁ : V = ∅) ▸ hx))
  | some _ =>
    cases T₂ with
    | none =>
      obtain ⟨x, hx⟩ := IsHFactorNode.ground_nonempty h₁
      exact False.elim (Finset.notMem_empty x ((h₂ : V = ∅) ▸ hx))
    | some _ => exact IsHFactorNode.leafFactorSet_eq h₁ h₂

/-- Any two valid H-factor `Σ`-trees of `B` have the same number of leaves. -/
theorem IsHFactorTree.numLeaves_eq {B : ImplicationalBase V} {T₁ T₂ : HFactorTree α}
    (h₁ : B.IsHFactorTree T₁) (h₂ : B.IsHFactorTree T₂) :
    HFactorTree.numLeaves T₁ = HFactorTree.numLeaves T₂ := by
  rw [← h₁.card_leafFactorSet, ← h₂.card_leafFactorSet, h₁.leafFactorSet_eq h₂]
/-- Any two valid H-factor `Σ`-trees of `B` induce the same family of leaf ground sets. -/
theorem IsHFactorTree.leafGrounds_eq {B : ImplicationalBase V} {T₁ T₂ : HFactorTree α}
    (h₁ : B.IsHFactorTree T₁) (h₂ : B.IsHFactorTree T₂) :
    (HFactorTree.leafFactorSet T₁).image Prod.fst =
      (HFactorTree.leafFactorSet T₂).image Prod.fst := by rw [h₁.leafFactorSet_eq h₂]
/-- Any two valid H-factor `Σ`-trees of `B` induce the same family of leaf H-factor rule sets. -/
theorem IsHFactorTree.leafRuleSets_eq {B : ImplicationalBase V} {T₁ T₂ : HFactorTree α}
    (h₁ : B.IsHFactorTree T₁) (h₂ : B.IsHFactorTree T₂) :
    (HFactorTree.leafFactorSet T₁).image Prod.snd =
      (HFactorTree.leafFactorSet T₂).image Prod.snd := by rw [h₁.leafFactorSet_eq h₂]

/-- Ground set `V = {1, 2, 3, 4, 5, 6} ⊂ ℕ` of the H-factor decomposition example. -/
def exampleHFactorsGround : Finset ℕ := {1, 2, 3, 4, 5, 6}
theorem exampleHFactorsGround_def : exampleHFactorsGround = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := rfl
/-- Rule set `{45 → 1, 12 → 3, 23 → 1, 13 → 2, 3 → 6, 1 → 4}` of the H-factor example. -/
def exampleHFactorsRules : Finset (Implication ℕ) :=
  {⟨{4, 5}, 1⟩, ⟨{1, 2}, 3⟩, ⟨{2, 3}, 1⟩, ⟨{1, 3}, 2⟩, ⟨{3}, 6⟩, ⟨{1}, 4⟩}
theorem exampleHFactorsRules_def : exampleHFactorsRules =
    ({⟨{4, 5}, 1⟩, ⟨{1, 2}, 3⟩, ⟨{2, 3}, 1⟩, ⟨{1, 3}, 2⟩, ⟨{3}, 6⟩, ⟨{1}, 4⟩} :
      Finset (Implication ℕ)) := rfl
/-- Implicational base `Σ = {45 → 1, 12 → 3, 23 → 1, 13 → 2, 3 → 6, 1 → 4}` over `{1..6}`. -/
def exampleHFactorsBase : ImplicationalBase exampleHFactorsGround where
  rules := exampleHFactorsRules
  subset_ground := by decide
theorem exampleHFactorsBase_def : exampleHFactorsBase.rules = exampleHFactorsRules := rfl

/-- `exampleHFactorsBase` has no empty-premise implications (`IsStandardBase`). -/
theorem exampleHFactorsBase_isStandardBase : exampleHFactorsBase.IsStandardBase := by decide
/-- `exampleHFactorsBase` is loop-free (`IsLoopFree`). -/
theorem exampleHFactorsBase_isLoopFree : exampleHFactorsBase.IsLoopFree := by decide
/-- The closure system of `exampleHFactorsBase` is standard (`ClosureSystem.IsStandard`). -/
theorem exampleHFactorsBase_closureSystem_isStandard :
    exampleHFactorsBase.closureSystem.IsStandard := by decide
/-- `exampleHFactorsBase` is not premise-connected. -/
theorem not_isPremiseConnected_exampleHFactorsBase :
    ¬ exampleHFactorsBase.IsPremiseConnected := by decide
/-- `{3}` is not a premise-connected component of `exampleHFactorsBase`. -/
theorem three_notMem_exampleHFactorsBase_premiseComponents :
    ({3} : Finset ℕ) ∉ exampleHFactorsBase.premiseComponents := by decide
/-- `{6}` is a premise-connected component of `exampleHFactorsBase`. -/
theorem six_mem_exampleHFactorsBase_premiseComponents :
    ({6} : Finset ℕ) ∈ exampleHFactorsBase.premiseComponents := by decide
/-- `{{4, 5}, {1, 2, 3}, {3}}` is not the premise-component family of `exampleHFactorsBase`. -/
theorem exampleHFactorsBase_premiseComponents_ne :
    exampleHFactorsBase.premiseComponents ≠ {{4, 5}, {1, 2, 3}, {3}} := by decide
/-- Exact family of premise-connected components of `exampleHFactorsBase`:
`{{4, 5}, {1, 2, 3}, {6}}`. -/
theorem exampleHFactorsBase_premiseComponents :
    exampleHFactorsBase.premiseComponents = {{4, 5}, {1, 2, 3}, {6}} := by decide

/-- Four-leaf H-factor decomposition node for `exampleHFactorsBase`. -/
def exampleHFactorsNode : HFactorNode ℕ :=
  .node {⟨{3}, 6⟩} (.leaf {6} ∅)
    (.node {⟨{4, 5}, 1⟩, ⟨{1}, 4⟩}
      (.leaf {1, 2, 3} {⟨{1, 2}, 3⟩, ⟨{2, 3}, 1⟩, ⟨{1, 3}, 2⟩})
      (.node ∅ (.leaf {4} ∅) (.leaf {5} ∅)))
theorem exampleHFactorsNode_def : exampleHFactorsNode =
    .node {⟨{3}, 6⟩} (.leaf {6} ∅)
      (.node {⟨{4, 5}, 1⟩, ⟨{1}, 4⟩}
        (.leaf {1, 2, 3} {⟨{1, 2}, 3⟩, ⟨{2, 3}, 1⟩, ⟨{1, 3}, 2⟩})
        (.node ∅ (.leaf {4} ∅) (.leaf {5} ∅))) := rfl
/-- Four-leaf H-factor `Σ`-tree `some exampleHFactorsNode` for `exampleHFactorsBase`. -/
def exampleHFactorsTree : HFactorTree ℕ := some exampleHFactorsNode
theorem exampleHFactorsTree_def : exampleHFactorsTree = some exampleHFactorsNode := rfl
/-- `exampleHFactorsTree` is a valid H-factor `Σ`-tree for `exampleHFactorsBase`. -/
theorem isHFactorTree_exampleHFactorsTree :
    exampleHFactorsBase.IsHFactorTree exampleHFactorsTree := by decide
/-- `exampleHFactorsTree` has four H-factor leaves: `{6}`, `{1, 2, 3}`, `{4}`, and `{5}`. -/
theorem exampleHFactorsTree_leafFactorSet :
    HFactorTree.leafFactorSet exampleHFactorsTree =
      {({6}, ∅), ({1, 2, 3}, {⟨{1, 2}, 3⟩, ⟨{2, 3}, 1⟩, ⟨{1, 3}, 2⟩}), ({4}, ∅), ({5}, ∅)} := by
  decide
/-- By H-factor uniqueness, `exampleHFactorsBase.hBuildTree` produces the exact same four leaf
H-factors as `exampleHFactorsTree`. -/
theorem exampleHFactorsBase_hBuildTree_leafFactorSet :
    HFactorTree.leafFactorSet exampleHFactorsBase.hBuildTree =
      {({6}, ∅), ({1, 2, 3}, {⟨{1, 2}, 3⟩, ⟨{2, 3}, 1⟩, ⟨{1, 3}, 2⟩}), ({4}, ∅), ({5}, ∅)} :=
  ((isHFactorTree_hBuildTree exampleHFactorsBase).leafFactorSet_eq
    isHFactorTree_exampleHFactorsTree).trans exampleHFactorsTree_leafFactorSet

end UniquenessAndExample

section HFactorDirectProduct
variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Direct product closure system over `V` of the H-factor closure systems
`(B.restrict U).closureSystem` indexed by `(U, R) ∈ leafFactorSet T` of a valid `T`. -/
def hFactorProdClosureSystem (B : ImplicationalBase V) (T : HFactorTree α)
    (hT : B.IsHFactorTree T) : ClosureSystem V where
  closed := V.powerset.filter fun X ↦
    ∀ p ∈ HFactorTree.leafFactorSet T, X ∩ p.1 ∈ (B.restrict p.1).closureSystem
  subset_ground _ hX := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  ground_mem := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, fun p hp ↦ by
    rw [Finset.inter_eq_right.mpr (hT.mem_leafFactorSet hp).2.1]
    exact (B.restrict p.1).closureSystem.ground_mem_self⟩
  inter_mem X hX Y hY := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr
      (Finset.inter_subset_left.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1)),
      fun p hp ↦ by
        have hEq : (X ∩ Y) ∩ p.1 = (X ∩ p.1) ∩ (Y ∩ p.1) := by
          ext z; simp only [Finset.mem_inter]; tauto
        rw [hEq]
        exact (B.restrict p.1).closureSystem.inter_mem_of_mem
          ((Finset.mem_filter.mp hX).2 p hp) ((Finset.mem_filter.mp hY).2 p hp)⟩
theorem hFactorProdClosureSystem_def (B : ImplicationalBase V) (T : HFactorTree α)
    (hT : B.IsHFactorTree T) :
    (B.hFactorProdClosureSystem T hT).closed = V.powerset.filter fun X ↦
      ∀ p ∈ HFactorTree.leafFactorSet T, X ∩ p.1 ∈ (B.restrict p.1).closureSystem := rfl
@[simp, grind =] theorem mem_hFactorProdClosureSystem_iff {B : ImplicationalBase V}
    {T : HFactorTree α} {hT : B.IsHFactorTree T} {X : Finset α} :
    X ∈ B.hFactorProdClosureSystem T hT ↔
      X ⊆ V ∧ ∀ p ∈ HFactorTree.leafFactorSet T, X ∩ p.1 ∈ (B.restrict p.1).closureSystem := by
  rw [← ClosureSystem.mem_closed_iff, hFactorProdClosureSystem_def, Finset.mem_filter,
    Finset.mem_powerset]

/-- The H-factor product closure system is independent of the choice of valid H-factor tree. -/
theorem hFactorProdClosureSystem_eq {B : ImplicationalBase V} {T₁ T₂ : HFactorTree α}
    (h₁ : B.IsHFactorTree T₁) (h₂ : B.IsHFactorTree T₂) :
    B.hFactorProdClosureSystem T₁ h₁ = B.hFactorProdClosureSystem T₂ h₂ := by
  apply ClosureSystem.ext_mem; intro X
  simp only [mem_hFactorProdClosureSystem_iff, h₁.leafFactorSet_eq h₂]
/-- Every subset `X ⊆ V` equals the disjoint union of its H-factor projections `X ∩ p.1`. -/
theorem IsHFactorTree.eq_biUnion_inter_leafFactorSet {B : ImplicationalBase V}
    {T : HFactorTree α} (hT : B.IsHFactorTree T) {X : Finset α} (hXV : X ⊆ V) :
    X = (HFactorTree.leafFactorSet T).biUnion fun p ↦ X ∩ p.1 := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
  refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  rcases Finset.mem_biUnion.mp (hT.biUnion_leafFactorSet_fst ▸ hXV hx) with ⟨p, hp, hxp⟩
  exact ⟨p, hp, hx, hxp⟩

/-- Coordinatewise recovery of a family of H-factor closed sets from their disjoint union. -/
theorem IsHFactorTree.attach_biUnion_inter_eq {B : ImplicationalBase V} {T : HFactorTree α}
    (hT : B.IsHFactorTree T)
    (g : ∀ p : ↥(HFactorTree.leafFactorSet T), (B.restrict p.1.1).closureSystem.Elem)
    (q : ↥(HFactorTree.leafFactorSet T)) :
    ((HFactorTree.leafFactorSet T).attach.biUnion fun p ↦ (g p).1) ∩ q.1.1 = (g q).1 := by
  ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and]
  refine ⟨fun ⟨⟨p, hx⟩, hxq⟩ ↦ ?_, fun hxq ↦
    ⟨⟨q, hxq⟩, (B.restrict q.1.1).closureSystem.subset_ground_of_mem (g q).2 hxq⟩⟩
  by_cases hpq : p = q
  · exact hpq ▸ hx
  · have hdisj := hT.pairwiseDisjoint_leafFactorSet p.2 q.2 fun hEq ↦ hpq (Subtype.ext hEq)
    exact False.elim (Finset.disjoint_left.mp hdisj
      ((B.restrict p.1.1).closureSystem.subset_ground_of_mem (g p).2 hx) hxq)

/-- Order isomorphism between `(B.hFactorProdClosureSystem T hT).Elem` and the direct product
`∀ p : ↥(leafFactorSet T), (B.restrict p.1.1).closureSystem.Elem` of H-factor closure lattices. -/
def hFactorProdOrderIso (B : ImplicationalBase V) (T : HFactorTree α) (hT : B.IsHFactorTree T) :
    (B.hFactorProdClosureSystem T hT).Elem ≃o
      ∀ p : ↥(HFactorTree.leafFactorSet T), (B.restrict p.1.1).closureSystem.Elem where
  toFun X p := ⟨X.1 ∩ p.1.1, (mem_hFactorProdClosureSystem_iff.mp X.2).2 p.1 p.2⟩
  invFun g := ⟨(HFactorTree.leafFactorSet T).attach.biUnion fun p ↦ (g p).1,
    mem_hFactorProdClosureSystem_iff.mpr ⟨fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨p, -, hxp⟩
      exact (hT.mem_leafFactorSet p.2).2.1
        ((B.restrict p.1.1).closureSystem.subset_ground_of_mem (g p).2 hxp),
      fun p hp ↦ (hT.attach_biUnion_inter_eq g ⟨p, hp⟩).symm ▸ (g ⟨p, hp⟩).2⟩⟩
  left_inv X := Subtype.ext <| by
    have hXV : X.1 ⊆ V := (mem_hFactorProdClosureSystem_iff.mp X.2).1
    ext x; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_inter]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    rcases Finset.mem_biUnion.mp (hT.eq_biUnion_inter_leafFactorSet hXV ▸ hx) with ⟨p, hp, hxp⟩
    exact ⟨⟨p, hp⟩, Finset.mem_inter.mp hxp⟩
  right_inv g := funext fun q ↦ Subtype.ext (hT.attach_biUnion_inter_eq g q)
  map_rel_iff' {X Y} := by
    refine ⟨fun h x hx ↦ ?_, fun h p x hx ↦
      Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
    have hXV : X.1 ⊆ V := (mem_hFactorProdClosureSystem_iff.mp X.2).1
    rcases Finset.mem_biUnion.mp (hT.eq_biUnion_inter_leafFactorSet hXV ▸ hx) with ⟨p, hp, hxp⟩
    exact (Finset.mem_inter.mp (h ⟨p, hp⟩ hxp)).1
@[simp, grind =] theorem hFactorProdOrderIso_apply_coe (B : ImplicationalBase V)
    (T : HFactorTree α) (hT : B.IsHFactorTree T) (X : (B.hFactorProdClosureSystem T hT).Elem)
    (p : ↥(HFactorTree.leafFactorSet T)) : (B.hFactorProdOrderIso T hT X p).1 = X.1 ∩ p.1.1 := rfl

/-- Tree-inductive projection property: for any valid `HFactorNode` `t` of `B`, intersecting any
closed set `X ∈ B.closureSystem` with any leaf ground set `p.1` yields a closed set of
`(B.restrict p.1).closureSystem`. -/
theorem IsHFactorNode.inter_mem_restrict_closureSystem {B : ImplicationalBase V}
    {t : HFactorNode α} (ht : B.IsHFactorNode t) {X : Finset α} (hX : X ∈ B.closureSystem)
    {p : Finset α × Finset (Implication α)} (hp : p ∈ t.leafFactorSet) :
    X ∩ p.1 ∈ (B.restrict p.1).closureSystem := by
  induction t generalizing V B X with
  | leaf U R =>
    rcases Finset.mem_singleton.mp hp with rfl
    rcases ht with ⟨rfl, -, -, -⟩
    rwa [B.restrict_self, Finset.inter_eq_left.mpr (B.closureSystem.subset_ground_of_mem hX)]
  | node S l r ihl ihr =>
    rcases ht with ⟨hsplit, -, hl, hr⟩
    rcases hsplit.inter_mem_restrict_closureSystem hX with ⟨hXl, hXr⟩
    rcases Finset.mem_union.mp (HFactorNode.leafFactorSet_node S l r ▸ hp) with hpl | hpr
    · have hsub : p.1 ⊆ l.ground := (hl.mem_leafFactorSet hpl).2.1
      have hmem := ihl hl hXl hpl
      rwa [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub, B.restrict_restrict hsub] at hmem
    · have hsub : p.1 ⊆ r.ground := (hr.mem_leafFactorSet hpr).2.1
      have hmem := ihr hr hXr hpr
      rwa [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub, B.restrict_restrict hsub] at hmem
/-- Every closed set `X ∈ B.closureSystem` projects into `(B.restrict p.1).closureSystem` on every
leaf H-factor `p ∈ leafFactorSet T` of any valid `HFactorTree` `T`. -/
theorem IsHFactorTree.inter_mem_restrict_closureSystem {B : ImplicationalBase V}
    {T : HFactorTree α} (hT : B.IsHFactorTree T) {X : Finset α} (hX : X ∈ B.closureSystem)
    {p : Finset α × Finset (Implication α)} (hp : p ∈ HFactorTree.leafFactorSet T) :
    X ∩ p.1 ∈ (B.restrict p.1).closureSystem := by
  cases T with
  | none => exact False.elim (Finset.notMem_empty _ hp)
  | some t => exact IsHFactorNode.inter_mem_restrict_closureSystem hT hX hp
/-- The closure system associated with an implicational base `B` is contained in the direct product
of its H-factor closure systems. -/
theorem IsHFactorTree.closed_subset_hFactorProdClosureSystem {B : ImplicationalBase V}
    {T : HFactorTree α} (hT : B.IsHFactorTree T) :
    B.closureSystem.closed ⊆ (B.hFactorProdClosureSystem T hT).closed := fun _ hX ↦ by
  rw [ClosureSystem.mem_closed_iff] at hX ⊢
  exact mem_hFactorProdClosureSystem_iff.mpr
    ⟨B.closureSystem.subset_ground_of_mem hX, fun _ hp ↦ hT.inter_mem_restrict_closureSystem hX hp⟩

/-- Canonical top- and meet-preserving (`InfTopHom`) embedding of `B.closureSystem.Elem` into the
direct product `∀ p : ↥(leafFactorSet T), (B.restrict p.1.1).closureSystem.Elem`. -/
def hFactorSubdirectEmbedding (B : ImplicationalBase V) (T : HFactorTree α)
    (hT : B.IsHFactorTree T) :
    InfTopHom B.closureSystem.Elem
      (∀ p : ↥(HFactorTree.leafFactorSet T), (B.restrict p.1.1).closureSystem.Elem) where
  toFun X p := ⟨X.1 ∩ p.1.1, hT.inter_mem_restrict_closureSystem X.2 p.2⟩
  map_top' := funext fun p ↦ Subtype.ext <|
    Finset.inter_eq_right.mpr (hT.mem_leafFactorSet p.2).2.1
  map_inf' X Y := funext fun p ↦ Subtype.ext <| by
    ext z; simp only [Pi.inf_apply, ClosureSystem.Elem.coe_inf, Finset.mem_inter]; tauto
theorem hFactorSubdirectEmbedding_apply (B : ImplicationalBase V) (T : HFactorTree α)
    (hT : B.IsHFactorTree T) (X : B.closureSystem.Elem) (p : ↥(HFactorTree.leafFactorSet T)) :
    B.hFactorSubdirectEmbedding T hT X p =
      ⟨X.1 ∩ p.1.1, hT.inter_mem_restrict_closureSystem X.2 p.2⟩ := rfl
@[simp, grind =] theorem hFactorSubdirectEmbedding_apply_coe (B : ImplicationalBase V)
    (T : HFactorTree α) (hT : B.IsHFactorTree T) (X : B.closureSystem.Elem)
    (p : ↥(HFactorTree.leafFactorSet T)) :
    (B.hFactorSubdirectEmbedding T hT X p).1 = X.1 ∩ p.1.1 := rfl
/-- Injectivity of `hFactorSubdirectEmbedding`: every closed set of `B` is uniquely determined by
its H-factor projections. -/
theorem hFactorSubdirectEmbedding_injective (B : ImplicationalBase V) (T : HFactorTree α)
    (hT : B.IsHFactorTree T) : Function.Injective (B.hFactorSubdirectEmbedding T hT) := by
  intro X Y hEq; apply Subtype.ext
  rw [hT.eq_biUnion_inter_leafFactorSet (B.closureSystem.subset_ground_of_mem X.2),
    hT.eq_biUnion_inter_leafFactorSet (B.closureSystem.subset_ground_of_mem Y.2)]
  exact Finset.biUnion_congr rfl fun p hp ↦ congrArg Subtype.val (congrFun hEq ⟨p, hp⟩)

end HFactorDirectProduct
end ImplicationalBase

namespace ClosureSystem
section SubdirectIrreducibility
variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- A closure system `C` is subdirectly irreducible if its closure lattice `C.Elem` possesses a
minimum non-trivial lattice congruence (monolith) `μ ≠ ⊥` contained in every `θ ≠ ⊥`. -/
def IsSubdirectlyIrreducible (C : ClosureSystem V) : Prop :=
  ∃ μ : LatticeCon C.Elem, μ ≠ ⊥ ∧ ∀ θ : LatticeCon C.Elem, θ ≠ ⊥ → μ ≤ θ
theorem isSubdirectlyIrreducible_def (C : ClosureSystem V) :
    C.IsSubdirectlyIrreducible =
      (∃ μ : LatticeCon C.Elem, μ ≠ ⊥ ∧ ∀ θ : LatticeCon C.Elem, θ ≠ ⊥ → μ ≤ θ) := rfl
theorem isSubdirectlyIrreducible_iff (C : ClosureSystem V) :
    C.IsSubdirectlyIrreducible ↔
      ∃ μ : LatticeCon C.Elem, μ ≠ ⊥ ∧ ∀ θ : LatticeCon C.Elem, θ ≠ ⊥ → μ ≤ θ := Iff.rfl

/-- If `C` is subdirectly irreducible, `C.Elem` admits no non-trivial subdirect lattice
decomposition: whenever `θ₁ ⊓ θ₂ = ⊥` in `LatticeCon C.Elem`, either `θ₁ = ⊥` or `θ₂ = ⊥`. -/
theorem IsSubdirectlyIrreducible.eq_bot_or_eq_bot_of_inf_eq_bot {C : ClosureSystem V}
    (h : C.IsSubdirectlyIrreducible) {θ₁ θ₂ : LatticeCon C.Elem} (hinf : θ₁ ⊓ θ₂ = ⊥) :
    θ₁ = ⊥ ∨ θ₂ = ⊥ := by
  rcases h with ⟨μ, hμ, hmin⟩
  by_contra hnot; push Not at hnot
  exact hμ (le_bot_iff.mp (hinf ▸ le_inf (hmin θ₁ hnot.1) (hmin θ₂ hnot.2)))

/-- Equivalence between `C.IsSubdirectlyIrreducible` and meet-irreducibility `InfIrred` of the
diagonal congruence `⊥ : LatticeCon C.Elem`. -/
theorem isSubdirectlyIrreducible_iff_infIrred_bot (C : ClosureSystem V) :
    C.IsSubdirectlyIrreducible ↔ InfIrred (⊥ : LatticeCon C.Elem) := by
  refine ⟨fun h ↦ ⟨fun hmax ↦ ?_, fun _ _ hinf ↦ h.eq_bot_or_eq_bot_of_inf_eq_bot hinf⟩, fun h ↦ ?_⟩
  · rcases h with ⟨μ, hμ, _⟩
    exact hμ (le_bot_iff.mp (hmax bot_le))
  · classical
    have htop_ne : (⊤ : LatticeCon C.Elem) ≠ ⊥ := fun hEq ↦ h.1 (hEq ▸ isMax_top)
    let relSet (θ : LatticeCon C.Elem) : Finset (C.Elem × C.Elem) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ θ p.1 p.2
    have hex : ∃ n : ℕ, ∃ θ : LatticeCon C.Elem, θ ≠ ⊥ ∧ (relSet θ).card = n :=
      ⟨(relSet ⊤).card, ⊤, htop_ne, rfl⟩
    rcases Nat.find_spec hex with ⟨μ, hμ, hμcard⟩
    refine ⟨μ, hμ, fun θ hθ x y hxy ↦ ?_⟩
    have hne : μ ⊓ θ ≠ ⊥ := fun hinf ↦ (h.2 hinf).elim hμ hθ
    have hmin_le : Nat.find hex ≤ (relSet (μ ⊓ θ)).card := Nat.find_min' hex ⟨μ ⊓ θ, hne, rfl⟩
    have hsub : relSet (μ ⊓ θ) ⊆ relSet μ := fun p hp ↦ by
      simp only [relSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        LatticeCon.inf_rel] at hp ⊢
      exact hp.1
    have hmem : (x, y) ∈ relSet μ := by simp [relSet, hxy]
    rw [← Finset.eq_of_subset_of_card_le hsub (hμcard ▸ hmin_le)] at hmem
    simp only [relSet, Finset.mem_filter, LatticeCon.inf_rel] at hmem
    exact hmem.2.2

/-- Every closure system `C` with a non-trivial simple closure lattice is subdirectly
irreducible. -/
theorem isSubdirectlyIrreducible_of_isSimpleLattice (C : ClosureSystem V) [Nontrivial C.Elem]
    (h : IsSimpleLattice C.Elem) : C.IsSubdirectlyIrreducible :=
  ⟨⊤, LatticeCon.bot_ne_top.symm, fun θ hθ ↦
    ((isSimpleLattice_iff.mp h θ).resolve_left hθ).symm.le⟩
/-- Every non-bottom congruence `θ ≠ ⊥` on `C.Elem` identifies at least one strict-inclusion pair
`u.1 ⊂ v.1` in `C`. -/
theorem exists_ssubset_of_latticeCon_ne_bot {C : ClosureSystem V} {θ : LatticeCon C.Elem}
    (hθ : θ ≠ ⊥) : ∃ u v : C.Elem, u.1 ⊂ v.1 ∧ θ u v := by
  have hex : ∃ a b : C.Elem, a ≠ b ∧ θ a b := by
    by_contra hall; push Not at hall
    exact hθ (LatticeCon.ext fun a b ↦ ⟨fun hab ↦ by by_contra hne; exact hall a b hne hab,
      fun hEq ↦ hEq ▸ θ.refl a⟩)
  rcases hex with ⟨a, b, hab, hθab⟩
  refine ⟨a ⊓ b, a ⊔ b, ssubset_of_subset_of_ne (show a ⊓ b ≤ a ⊔ b from inf_le_sup) fun hEq ↦ ?_,
    (LatticeCon.r_inf_sup_iff θ).mpr hθab⟩
  have hEqElem : (a ⊓ b : C.Elem) = a ⊔ b := Subtype.ext hEq
  exact hab (le_antisymm (le_sup_left.trans (hEqElem.symm.le.trans inf_le_right))
    (le_sup_right.trans (hEqElem.symm.le.trans inf_le_left)))

end SubdirectIrreducibility
end ClosureSystem

namespace ImplicationalBase
section SubdirectComparisonExamples
/-- Ground set `V = {1, 2, 3} ⊂ ℕ` for the three-element subdirect irreducibility examples. -/
def exampleM3Ground : Finset ℕ := {1, 2, 3}
theorem exampleM3Ground_def : exampleM3Ground = ({1, 2, 3} : Finset ℕ) := rfl
/-- Rule set `{12 → 3, 13 → 2, 23 → 1}` encoding the five-element diamond closure system `M₃`. -/
def exampleM3Rules : Finset (Implication ℕ) := {⟨{1, 2}, 3⟩, ⟨{1, 3}, 2⟩, ⟨{2, 3}, 1⟩}
theorem exampleM3Rules_def :
    exampleM3Rules = ({⟨{1, 2}, 3⟩, ⟨{1, 3}, 2⟩, ⟨{2, 3}, 1⟩} : Finset (Implication ℕ)) := rfl
/-- Implicational base `Σ = {12 → 3, 13 → 2, 23 → 1}` over `{1, 2, 3}` (diamond lattice `M₃`). -/
def exampleM3Base : ImplicationalBase exampleM3Ground where
  rules := exampleM3Rules
  subset_ground := by decide
theorem exampleM3Base_def : exampleM3Base.rules = exampleM3Rules := rfl
/-- `exampleM3Base` is an irreducible H-factor. -/
theorem exampleM3Base_isIrreducibleHFactor : exampleM3Base.IsIrreducibleHFactor := by decide
/-- Closed sets `{∅, {1}, {2}, {3}, {1, 2, 3}}` of `exampleM3Base.closureSystem` (`M₃`). -/
theorem exampleM3Base_closed :
    exampleM3Base.closureSystem.closed = {∅, {1}, {2}, {3}, {1, 2, 3}} := by decide

private lemma m3_sup_atoms {a b : exampleM3Base.closureSystem.Elem}
    (ha : a.1 ≠ ∅) (hab : a.1 ≠ b.1) (hb : b.1 ≠ ∅) :
    a ⊔ b = (⊤ : exampleM3Base.closureSystem.Elem) := by
  have hfin : ∀ A ∈ ({∅, {1}, {2}, {3}, {1, 2, 3}} : Finset (Finset ℕ)),
      ∀ B ∈ ({∅, {1}, {2}, {3}, {1, 2, 3}} : Finset (Finset ℕ)),
        ∀ Z ∈ ({∅, {1}, {2}, {3}, {1, 2, 3}} : Finset (Finset ℕ)),
          A ≠ ∅ → A ≠ B → B ≠ ∅ → A ⊆ Z → B ⊆ Z → Z = {1, 2, 3} := by decide
  exact Subtype.ext (hfin a.1 (exampleM3Base_closed ▸ a.2) b.1 (exampleM3Base_closed ▸ b.2)
    (a ⊔ b).1 (exampleM3Base_closed ▸ (a ⊔ b).2) ha hab hb
    (show a ≤ a ⊔ b from le_sup_left) (show b ≤ a ⊔ b from le_sup_right))

private lemma m3_atom_rel_top {θ : LatticeCon exampleM3Base.closureSystem.Elem}
    {x y z : exampleM3Base.closureSystem.Elem} (hrel : θ ⟨∅, by decide⟩ x)
    (hx : x.1 ≠ ∅ := by decide) (hy : y.1 ≠ ∅ := by decide) (hz : z.1 ≠ ∅ := by decide)
    (hxy : x.1 ≠ y.1 := by decide) (hxz : x.1 ≠ z.1 := by decide)
    (hyz : y.1 ∩ z.1 = ∅ := by decide) : θ ⟨∅, by decide⟩ ⊤ := by
  have hyTop : θ y ⊤ := by
    have h := θ.sup hrel (θ.refl y)
    rwa [sup_eq_right.mpr (Finset.empty_subset _), m3_sup_atoms hx hxy hy] at h
  have hzTop : θ z ⊤ := by
    have h := θ.sup hrel (θ.refl z)
    rwa [sup_eq_right.mpr (Finset.empty_subset _), m3_sup_atoms hx hxz hz] at h
  have h0z : θ ⟨∅, by decide⟩ z := by
    have h := θ.inf hyTop (θ.refl z)
    rwa [show y ⊓ z = ⟨∅, by decide⟩ from Subtype.ext hyz, top_inf_eq] at h
  exact θ.trans h0z hzTop

/-- The diamond closure lattice `exampleM3Base.closureSystem.Elem` (`M₃`) is a simple lattice. -/
theorem isSimpleLattice_exampleM3Base : IsSimpleLattice exampleM3Base.closureSystem.Elem := by
  rw [isSimpleLattice_iff]; intro θ; by_cases hθ : θ = ⊥
  · exact Or.inl hθ
  · refine Or.inr (LatticeCon.ext fun a b ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
    let e₀ : exampleM3Base.closureSystem.Elem := ⟨∅, by decide⟩
    let e₁ : exampleM3Base.closureSystem.Elem := ⟨{1}, by decide⟩
    let e₂ : exampleM3Base.closureSystem.Elem := ⟨{2}, by decide⟩
    let e₃ : exampleM3Base.closureSystem.Elem := ⟨{3}, by decide⟩
    obtain ⟨u, v, huv_ss, huv⟩ := ClosureSystem.exists_ssubset_of_latticeCon_ne_bot hθ
    have hfin : ∀ U ∈ ({∅, {1}, {2}, {3}, {1, 2, 3}} : Finset (Finset ℕ)),
        ∀ W ∈ ({∅, {1}, {2}, {3}, {1, 2, 3}} : Finset (Finset ℕ)), U ⊂ W →
          (U = ∅ ∧ W = {1, 2, 3}) ∨ (U = ∅ ∧ (W = {1} ∨ W = {2} ∨ W = {3})) ∨
          ((U = {1} ∨ U = {2} ∨ U = {3}) ∧ W = {1, 2, 3}) := by decide
    have h_top_atom {x y : exampleM3Base.closureSystem.Elem} (h : θ x ⊤)
        (hxy : x.1 ∩ y.1 = ∅ := by decide) : θ ⟨∅, by decide⟩ y := by
      have h' := θ.inf h (θ.refl y)
      rwa [show x ⊓ y = ⟨∅, by decide⟩ from Subtype.ext hxy, top_inf_eq] at h'
    have hbt : θ ⊥ ⊤ := by
      rw [show (⊥ : exampleM3Base.closureSystem.Elem) = e₀ from
        le_antisymm (Finset.empty_subset _) bot_le]
      rcases hfin u.1 (exampleM3Base_closed ▸ u.2) v.1 (exampleM3Base_closed ▸ v.2) huv_ss with
        ⟨hu, hv⟩ | ⟨hu, hv | hv | hv⟩ | ⟨hu | hu | hu, hv⟩
      · exact (Subtype.ext hu : u = e₀) ▸ (Subtype.ext hv : v = ⊤) ▸ huv
      · exact m3_atom_rel_top (x := e₁) (y := e₂) (z := e₃)
          ((Subtype.ext hu : u = ⟨∅, by decide⟩) ▸ (Subtype.ext hv : v = e₁) ▸ huv)
      · exact m3_atom_rel_top (x := e₂) (y := e₁) (z := e₃)
          ((Subtype.ext hu : u = ⟨∅, by decide⟩) ▸ (Subtype.ext hv : v = e₂) ▸ huv)
      · exact m3_atom_rel_top (x := e₃) (y := e₁) (z := e₂)
          ((Subtype.ext hu : u = ⟨∅, by decide⟩) ▸ (Subtype.ext hv : v = e₃) ▸ huv)
      · exact m3_atom_rel_top (x := e₂) (y := e₁) (z := e₃)
          (h_top_atom (x := e₁) ((Subtype.ext hu : u = e₁) ▸ (Subtype.ext hv : v = ⊤) ▸ huv))
      · exact m3_atom_rel_top (x := e₁) (y := e₂) (z := e₃)
          (h_top_atom (x := e₂) ((Subtype.ext hu : u = e₂) ▸ (Subtype.ext hv : v = ⊤) ▸ huv))
      · exact m3_atom_rel_top (x := e₁) (y := e₂) (z := e₃)
          (h_top_atom (x := e₃) ((Subtype.ext hu : u = e₃) ▸ (Subtype.ext hv : v = ⊤) ▸ huv))
    have ha : θ ⊥ a := by have h := θ.inf hbt (θ.refl a); rwa [bot_inf_eq, top_inf_eq] at h
    have hb : θ ⊥ b := by have h := θ.inf hbt (θ.refl b); rwa [bot_inf_eq, top_inf_eq] at h
    exact θ.trans (θ.symm ha) hb

/-- `exampleM3Base.closureSystem` (`M₃`) is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_exampleM3Base :
    exampleM3Base.closureSystem.IsSubdirectlyIrreducible := by
  have : Nontrivial exampleM3Base.closureSystem.Elem :=
    ⟨⟨∅, by decide⟩, ⟨{1, 2, 3}, by decide⟩, by decide⟩
  exact ClosureSystem.isSubdirectlyIrreducible_of_isSimpleLattice _ isSimpleLattice_exampleM3Base

/-- Rule set `{13 → 2, 23 → 1}` encoding the six-element subdirectly irreducible H-factor over
`{1, 2, 3}`. -/
def exampleSubdirectFactorBRules : Finset (Implication ℕ) := {⟨{1, 3}, 2⟩, ⟨{2, 3}, 1⟩}
theorem exampleSubdirectFactorBRules_def :
    exampleSubdirectFactorBRules = ({⟨{1, 3}, 2⟩, ⟨{2, 3}, 1⟩} : Finset (Implication ℕ)) := rfl
/-- Implicational base `Σ = {13 → 2, 23 → 1}` over `{1, 2, 3}`. -/
def exampleSubdirectFactorBBase : ImplicationalBase exampleM3Ground where
  rules := exampleSubdirectFactorBRules
  subset_ground := by decide
theorem exampleSubdirectFactorBBase_def :
    exampleSubdirectFactorBBase.rules = exampleSubdirectFactorBRules := rfl
/-- `exampleSubdirectFactorBBase` is an irreducible H-factor. -/
theorem exampleSubdirectFactorBBase_isIrreducibleHFactor :
    exampleSubdirectFactorBBase.IsIrreducibleHFactor := by decide
/-- Closed sets `{∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}}` of
`exampleSubdirectFactorBBase.closureSystem`. -/
theorem exampleSubdirectFactorBBase_closed :
    exampleSubdirectFactorBBase.closureSystem.closed =
      {∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}} := by decide

private def exampleSubdirectFactorBTraceHom :
    LatticeHom exampleSubdirectFactorBBase.closureSystem.Elem (Finset ℕ) where
  toFun x := x.1 ∩ ({3} : Finset ℕ)
  map_inf' x y := by ext z; simp only [ClosureSystem.Elem.coe_inf, Finset.mem_inter]; tauto
  map_sup' x y := by
    refine Finset.Subset.antisymm (fun z hz ↦ ?_) (Finset.union_subset
      (Finset.inter_subset_inter_right (show x ≤ x ⊔ y from le_sup_left))
      (Finset.inter_subset_inter_right (show y ≤ x ⊔ y from le_sup_right)))
    rcases Finset.mem_inter.mp hz with ⟨hz_sup, hz3⟩
    rcases Finset.mem_singleton.mp hz3 with rfl
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
    by_contra hnot; push Not at hnot
    have hno3 : ∀ X ∈ ({∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        3 ∉ X → X ⊆ {1, 2} := by decide
    have hle : x ⊔ y ≤ (⟨{1, 2}, by decide⟩ : exampleSubdirectFactorBBase.closureSystem.Elem) :=
      sup_le (hno3 x.1 (exampleSubdirectFactorBBase_closed ▸ x.2) fun h3 ↦ hnot.1 h3 (by decide))
        (hno3 y.1 (exampleSubdirectFactorBBase_closed ▸ y.2) fun h3 ↦ hnot.2 h3 (by decide))
    exact (by decide : (3 : ℕ) ∉ ({1, 2} : Finset ℕ)) (hle hz_sup)

/-- `exampleSubdirectFactorBBase.closureSystem` is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_exampleSubdirectFactorBBase :
    exampleSubdirectFactorBBase.closureSystem.IsSubdirectlyIrreducible := by
  let μ := LatticeCon.ker exampleSubdirectFactorBTraceHom
  let e₀ : exampleSubdirectFactorBBase.closureSystem.Elem := ⟨∅, by decide⟩
  let e₁ : exampleSubdirectFactorBBase.closureSystem.Elem := ⟨{1}, by decide⟩
  let e₂ : exampleSubdirectFactorBBase.closureSystem.Elem := ⟨{2}, by decide⟩
  let e₃ : exampleSubdirectFactorBBase.closureSystem.Elem := ⟨{3}, by decide⟩
  let e₁₂ : exampleSubdirectFactorBBase.closureSystem.Elem := ⟨{1, 2}, by decide⟩
  have h13_sup : e₁ ⊔ e₃ = ⊤ := by
    have hfin : ∀ Z ∈ ({∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        ({1} : Finset ℕ) ⊆ Z → ({3} : Finset ℕ) ⊆ Z → Z = {1, 2, 3} := by decide
    exact Subtype.ext (hfin (e₁ ⊔ e₃).1 (exampleSubdirectFactorBBase_closed ▸ (e₁ ⊔ e₃).2)
      (show e₁ ≤ e₁ ⊔ e₃ from le_sup_left) (show e₃ ≤ e₁ ⊔ e₃ from le_sup_right))
  have h23_sup : e₂ ⊔ e₃ = ⊤ := by
    have hfin : ∀ Z ∈ ({∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        ({2} : Finset ℕ) ⊆ Z → ({3} : Finset ℕ) ⊆ Z → Z = {1, 2, 3} := by decide
    exact Subtype.ext (hfin (e₂ ⊔ e₃).1 (exampleSubdirectFactorBBase_closed ▸ (e₂ ⊔ e₃).2)
      (show e₂ ≤ e₂ ⊔ e₃ from le_sup_left) (show e₃ ≤ e₂ ⊔ e₃ from le_sup_right))
  refine ⟨μ, fun hbot ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hrel : μ e₀ e₁₂ := by
      change (∅ : Finset ℕ) ∩ {3} = ({1, 2} : Finset ℕ) ∩ {3}; decide
    rw [hbot, LatticeCon.bot_apply] at hrel; exact (by decide : e₀ ≠ e₁₂) hrel
  · obtain ⟨u, v, huv_ss, huv⟩ := ClosureSystem.exists_ssubset_of_latticeCon_ne_bot hθ
    have from_0_1 : θ e₀ e₁ → θ e₃ ⊤ := fun h ↦ by
      have h' := θ.sup h (θ.refl e₃)
      rwa [sup_eq_right.mpr (Finset.empty_subset _), h13_sup] at h'
    have from_0_2 : θ e₀ e₂ → θ e₃ ⊤ := fun h ↦ by
      have h' := θ.sup h (θ.refl e₃)
      rwa [sup_eq_right.mpr (Finset.empty_subset _), h23_sup] at h'
    have from_0_3 : θ e₀ e₃ → θ e₃ ⊤ := fun h ↦ by
      have h1top : θ e₁ ⊤ := by
        have h' := θ.sup (θ.refl e₁) h
        rwa [sup_eq_left.mpr (Finset.empty_subset _), h13_sup] at h'
      have h02 : θ e₀ e₂ := by
        have h' := θ.inf h1top (θ.refl e₂)
        rwa [show e₁ ⊓ e₂ = e₀ from Subtype.ext (by decide), top_inf_eq] at h'
      exact from_0_2 h02
    have hfin : ∀ U ∈ ({∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        ∀ W ∈ ({∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)), U ⊂ W →
          (U ∩ {1} = ∅ ∧ W ∩ {1} = {1}) ∨ (U ∩ {2} = ∅ ∧ W ∩ {2} = {2}) ∨
          (U = ∅ ∧ W = {3}) ∨ (U = {1, 2} ∧ W = {1, 2, 3}) := by decide
    have h3top : θ e₃ ⊤ := by
      rcases hfin u.1 (exampleSubdirectFactorBBase_closed ▸ u.2)
          v.1 (exampleSubdirectFactorBBase_closed ▸ v.2) huv_ss with
        ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine from_0_1 ?_
        have h' := θ.inf huv (θ.refl e₁)
        rwa [show u ⊓ e₁ = e₀ from Subtype.ext hu1, show v ⊓ e₁ = e₁ from Subtype.ext hv1] at h'
      · refine from_0_2 ?_
        have h' := θ.inf huv (θ.refl e₂)
        rwa [show u ⊓ e₂ = e₀ from Subtype.ext hu2, show v ⊓ e₂ = e₂ from Subtype.ext hv2] at h'
      · exact from_0_3 ((Subtype.ext hu : u = e₀) ▸ (Subtype.ext hv : v = e₃) ▸ huv)
      · refine from_0_3 ?_
        have h' := θ.inf ((Subtype.ext hu : u = e₁₂) ▸ (Subtype.ext hv : v = ⊤) ▸ huv) (θ.refl e₃)
        rwa [show e₁₂ ⊓ e₃ = e₀ from Subtype.ext (by decide), top_inf_eq] at h'
    have h0_12 : θ e₀ e₁₂ := by
      have h' := θ.inf h3top (θ.refl e₁₂)
      rwa [show e₃ ⊓ e₁₂ = e₀ from Subtype.ext (by decide), top_inf_eq] at h'
    intro a b hab
    have hchar : ∀ A ∈ ({∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        ∀ B ∈ ({∅, {1}, {2}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
          A ∩ ({3} : Finset ℕ) = B ∩ ({3} : Finset ℕ) →
            (A ⊆ {1, 2} ∧ B ⊆ {1, 2}) ∨ A = B ∨
            (A = {3} ∧ B = {1, 2, 3}) ∨ (A = {1, 2, 3} ∧ B = {3}) := by decide
    rcases hchar a.1 (exampleSubdirectFactorBBase_closed ▸ a.2)
        b.1 (exampleSubdirectFactorBBase_closed ▸ b.2) hab with
      ⟨ha12, hb12⟩ | hEq | ⟨ha3, hbtop⟩ | ⟨hatop, hb3⟩
    · have ha0 : θ e₀ a := by
        have h' := θ.inf h0_12 (θ.refl a)
        rwa [show e₀ ⊓ a = e₀ from Subtype.ext (Finset.empty_inter _),
          show e₁₂ ⊓ a = a from inf_eq_right.mpr ha12] at h'
      have hb0 : θ e₀ b := by
        have h' := θ.inf h0_12 (θ.refl b)
        rwa [show e₀ ⊓ b = e₀ from Subtype.ext (Finset.empty_inter _),
          show e₁₂ ⊓ b = b from inf_eq_right.mpr hb12] at h'
      exact θ.trans (θ.symm ha0) hb0
    · exact Subtype.ext hEq ▸ θ.refl a
    · exact (Subtype.ext ha3 : a = e₃) ▸ (Subtype.ext hbtop : b = ⊤) ▸ h3top
    · exact (Subtype.ext hatop : a = ⊤) ▸ (Subtype.ext hb3 : b = e₃) ▸ θ.symm h3top

/-- Singleton ground set `V = {1} ⊂ ℕ` for the two-element chain H-factor example. -/
def exampleSingletonGround : Finset ℕ := {1}
theorem exampleSingletonGround_def : exampleSingletonGround = ({1} : Finset ℕ) := rfl
/-- Empty implicational base `Σ = ∅` over `{1}` encoding the two-element chain `{∅, {1}}`. -/
def exampleSubdirectFactorCBase : ImplicationalBase exampleSingletonGround where
  rules := ∅
  subset_ground := by decide
theorem exampleSubdirectFactorCBase_def : exampleSubdirectFactorCBase.rules = ∅ := rfl
/-- `exampleSubdirectFactorCBase` is an irreducible H-factor. -/
theorem exampleSubdirectFactorCBase_isIrreducibleHFactor :
    exampleSubdirectFactorCBase.IsIrreducibleHFactor := by decide
/-- Closed sets `{∅, {1}}` of `exampleSubdirectFactorCBase.closureSystem`. -/
theorem exampleSubdirectFactorCBase_closed :
    exampleSubdirectFactorCBase.closureSystem.closed = {∅, {1}} := by decide

/-- The two-element closure lattice `exampleSubdirectFactorCBase.closureSystem.Elem` is simple. -/
theorem isSimpleLattice_exampleSubdirectFactorCBase :
    IsSimpleLattice exampleSubdirectFactorCBase.closureSystem.Elem := by
  rw [isSimpleLattice_iff]; intro θ; by_cases hθ : θ = ⊥
  · exact Or.inl hθ
  · refine Or.inr (LatticeCon.ext fun a b ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
    obtain ⟨u, v, huv_ss, huv⟩ := ClosureSystem.exists_ssubset_of_latticeCon_ne_bot hθ
    have hfin : ∀ U ∈ ({∅, {1}} : Finset (Finset ℕ)),
        ∀ W ∈ ({∅, {1}} : Finset (Finset ℕ)), U ⊂ W → U = ∅ ∧ W = {1} := by decide
    rcases hfin u.1 (exampleSubdirectFactorCBase_closed ▸ u.2)
      v.1 (exampleSubdirectFactorCBase_closed ▸ v.2) huv_ss with ⟨hu, hv⟩
    have hbt : θ ⊥ ⊤ := by
      have he₀ : (⊥ : exampleSubdirectFactorCBase.closureSystem.Elem) = ⟨∅, by decide⟩ :=
        le_antisymm (Finset.empty_subset _) bot_le
      exact he₀.symm ▸ (Subtype.ext hu : u = ⟨∅, by decide⟩) ▸ (Subtype.ext hv : v = ⊤) ▸ huv
    have ha : θ ⊥ a := by have h := θ.inf hbt (θ.refl a); rwa [bot_inf_eq, top_inf_eq] at h
    have hb : θ ⊥ b := by have h := θ.inf hbt (θ.refl b); rwa [bot_inf_eq, top_inf_eq] at h
    exact θ.trans (θ.symm ha) hb

/-- `exampleSubdirectFactorCBase.closureSystem` is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_exampleSubdirectFactorCBase :
    exampleSubdirectFactorCBase.closureSystem.IsSubdirectlyIrreducible := by
  have : Nontrivial exampleSubdirectFactorCBase.closureSystem.Elem :=
    ⟨⟨∅, by decide⟩, ⟨{1}, by decide⟩, by decide⟩
  exact ClosureSystem.isSubdirectlyIrreducible_of_isSimpleLattice _
    isSimpleLattice_exampleSubdirectFactorCBase

/-- Ground set `V = {1, 2, 3} ⊂ ℕ` of the splittable subdirectly irreducible example. -/
def exampleSubdirectSplitGround : Finset ℕ := {1, 2, 3}
theorem exampleSubdirectSplitGround_def :
    exampleSubdirectSplitGround = ({1, 2, 3} : Finset ℕ) := rfl
/-- Rule set `{2 → 1, 13 → 2}` of the splittable subdirectly irreducible example. -/
def exampleSubdirectSplitRules : Finset (Implication ℕ) := {⟨{2}, 1⟩, ⟨{1, 3}, 2⟩}
theorem exampleSubdirectSplitRules_def :
    exampleSubdirectSplitRules = ({⟨{2}, 1⟩, ⟨{1, 3}, 2⟩} : Finset (Implication ℕ)) := rfl
/-- Implicational base `Σ = {2 → 1, 13 → 2}` over `{1, 2, 3}` (pentagon lattice `N₅`). -/
def exampleSubdirectSplitBase : ImplicationalBase exampleSubdirectSplitGround where
  rules := exampleSubdirectSplitRules
  subset_ground := by decide
theorem exampleSubdirectSplitBase_def :
    exampleSubdirectSplitBase.rules = exampleSubdirectSplitRules := rfl
/-- `exampleSubdirectSplitBase` is not premise-connected. -/
theorem not_isPremiseConnected_exampleSubdirectSplitBase :
    ¬ exampleSubdirectSplitBase.IsPremiseConnected := by decide

/-- `({1, 3}, {2})` is the unique split of `exampleSubdirectSplitBase` up to symmetry. -/
theorem exampleSubdirectSplitBase_isSplit_iff (V₁ V₂ : Finset ℕ) :
    exampleSubdirectSplitBase.IsSplit V₁ V₂ ↔
      (V₁ = {1, 3} ∧ V₂ = {2}) ∨ (V₁ = {2} ∧ V₂ = {1, 3}) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨h₁, h₂⟩ ↦ by subst h₁; subst h₂; decide)
    (fun ⟨h₁, h₂⟩ ↦ by subst h₁; subst h₂; decide)⟩
  have hpow : ∀ A ∈ exampleSubdirectSplitGround.powerset,
      ∀ B ∈ exampleSubdirectSplitGround.powerset, exampleSubdirectSplitBase.IsSplit A B →
        (A = {1, 3} ∧ B = {2}) ∨ (A = {2} ∧ B = {1, 3}) := by decide
  exact hpow V₁ (Finset.mem_powerset.mpr h.isBipartition.subset_left)
    V₂ (Finset.mem_powerset.mpr h.isBipartition.subset_right) h

/-- Closed sets `N₅ = {∅, {1}, {3}, {1, 2}, {1, 2, 3}}` of `exampleSubdirectSplitBase`. -/
theorem exampleSubdirectSplitBase_closed :
    exampleSubdirectSplitBase.closureSystem.closed = {∅, {1}, {3}, {1, 2}, {1, 2, 3}} := by decide
/-- Restricted factor closure systems on `{1, 3}` and `{2}` equal the traces of `C`. -/
theorem exampleSubdirectSplitBase_factors_and_traces :
    (exampleSubdirectSplitBase.restrict {1, 3}).closureSystem.closed = {∅, {1}, {3}, {1, 3}} ∧
      (exampleSubdirectSplitBase.restrict {2}).closureSystem.closed = {∅, {2}} ∧
      ClosureSystem.trace exampleSubdirectSplitBase.closureSystem.closed {1, 3} =
        (exampleSubdirectSplitBase.restrict {1, 3}).closureSystem.closed ∧
      ClosureSystem.trace exampleSubdirectSplitBase.closureSystem.closed {2} =
        (exampleSubdirectSplitBase.restrict {2}).closureSystem.closed := by decide
/-- `exampleSubdirectSplitBase.closureSystem` is not a join-sublattice of `C₁ × C₂`. -/
theorem exampleSubdirectSplitBase_not_join_preserved :
    ({1} : Finset ℕ) ∈ exampleSubdirectSplitBase.closureSystem ∧
      ({3} : Finset ℕ) ∈ exampleSubdirectSplitBase.closureSystem ∧
      ({1, 3} : Finset ℕ) ∈
        (exampleSubdirectSplitBase.restrict {1, 3}).closureSystem.prod (by decide)
          (exampleSubdirectSplitBase.restrict {2}).closureSystem ∧
      ({1, 3} : Finset ℕ) ∉ exampleSubdirectSplitBase.closureSystem ∧
      exampleSubdirectSplitBase.closureSystem.closure ({1} ∪ {3}) = {1, 2, 3} := by decide

private def exampleSubdirectSplitTraceHom :
    LatticeHom exampleSubdirectSplitBase.closureSystem.Elem (Finset ℕ) where
  toFun x := x.1 ∩ ({1, 3} : Finset ℕ)
  map_inf' x y := by ext z; simp only [ClosureSystem.Elem.coe_inf, Finset.mem_inter]; tauto
  map_sup' x y := by
    refine Finset.Subset.antisymm (fun z hz ↦ ?_) (Finset.union_subset
      (Finset.inter_subset_inter_right (show x ≤ x ⊔ y from le_sup_left))
      (Finset.inter_subset_inter_right (show y ≤ x ⊔ y from le_sup_right)))
    rcases Finset.mem_inter.mp hz with ⟨hz_sup, hz13⟩
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
    by_contra hnot; push Not at hnot
    have hno1 : ∀ X ∈ ({∅, {1}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        1 ∉ X → X ⊆ {3} := by decide
    have hno3 : ∀ X ∈ ({∅, {1}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        3 ∉ X → X ⊆ {1, 2} := by decide
    rcases Finset.mem_insert.mp hz13 with rfl | hz3
    · have hle : x ⊔ y ≤ (⟨{3}, by decide⟩ : exampleSubdirectSplitBase.closureSystem.Elem) :=
        sup_le (hno1 x.1 (exampleSubdirectSplitBase_closed ▸ x.2) fun h1 ↦ hnot.1 h1 (by decide))
          (hno1 y.1 (exampleSubdirectSplitBase_closed ▸ y.2) fun h1 ↦ hnot.2 h1 (by decide))
      exact (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)) (hle hz_sup)
    · rcases Finset.mem_singleton.mp hz3 with rfl
      have hle : x ⊔ y ≤ (⟨{1, 2}, by decide⟩ : exampleSubdirectSplitBase.closureSystem.Elem) :=
        sup_le (hno3 x.1 (exampleSubdirectSplitBase_closed ▸ x.2) fun h3 ↦ hnot.1 h3 (by decide))
          (hno3 y.1 (exampleSubdirectSplitBase_closed ▸ y.2) fun h3 ↦ hnot.2 h3 (by decide))
      exact (by decide : (3 : ℕ) ∉ ({1, 2} : Finset ℕ)) (hle hz_sup)

/-- `exampleSubdirectSplitBase.closureSystem` (`N₅`) is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_exampleSubdirectSplitBase :
    exampleSubdirectSplitBase.closureSystem.IsSubdirectlyIrreducible := by
  let μ := LatticeCon.ker exampleSubdirectSplitTraceHom
  let e₀ : exampleSubdirectSplitBase.closureSystem.Elem := ⟨∅, by decide⟩
  let e₁ : exampleSubdirectSplitBase.closureSystem.Elem := ⟨{1}, by decide⟩
  let e₃ : exampleSubdirectSplitBase.closureSystem.Elem := ⟨{3}, by decide⟩
  let e₁₂ : exampleSubdirectSplitBase.closureSystem.Elem := ⟨{1, 2}, by decide⟩
  have h13_sup : e₁ ⊔ e₃ = ⊤ := by
    have hfin : ∀ Z ∈ ({∅, {1}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        ({1} : Finset ℕ) ⊆ Z → ({3} : Finset ℕ) ⊆ Z → Z = {1, 2, 3} := by decide
    exact Subtype.ext (hfin (e₁ ⊔ e₃).1 (exampleSubdirectSplitBase_closed ▸ (e₁ ⊔ e₃).2)
      (show e₁ ≤ e₁ ⊔ e₃ from le_sup_left) (show e₃ ≤ e₁ ⊔ e₃ from le_sup_right))
  refine ⟨μ, fun hbot ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hrel : μ e₁ e₁₂ := by
      change ({1} : Finset ℕ) ∩ {1, 3} = ({1, 2} : Finset ℕ) ∩ {1, 3}; decide
    rw [hbot, LatticeCon.bot_apply] at hrel; exact (by decide : e₁ ≠ e₁₂) hrel
  · obtain ⟨u, v, huv_ss, huv⟩ := ClosureSystem.exists_ssubset_of_latticeCon_ne_bot hθ
    have hfin : ∀ U ∈ ({∅, {1}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        ∀ W ∈ ({∅, {1}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)), U ⊂ W →
          (U = {1} ∧ W = {1, 2}) ∨ (U = {1} ∧ W = {1, 2, 3}) ∨
          (U = ∅ ∧ W = {3}) ∨ (U = {1, 2} ∧ W = {1, 2, 3}) ∨
          (U = ∅ ∧ W = {1, 2}) ∨ (U = ∅ ∧ W = {1, 2, 3}) ∨
          (U = {3} ∧ W = {1, 2, 3}) ∨ (U = ∅ ∧ W = {1}) := by decide
    have inf_top {x y z : exampleSubdirectSplitBase.closureSystem.Elem} (h : θ x ⊤)
        (hxy : x.1 ∩ y.1 = z.1 := by decide) : θ z y := by
      have h' := θ.inf h (θ.refl y)
      rwa [show x ⊓ y = z from Subtype.ext hxy, top_inf_eq] at h'
    have from_1_top : θ e₁ ⊤ → θ e₁ e₁₂ := fun h ↦ inf_top h
    have from_0_3 : θ e₀ e₃ → θ e₁ e₁₂ := fun h ↦ from_1_top <| by
      have h' := θ.sup (θ.refl e₁) h
      rwa [sup_eq_left.mpr (Finset.empty_subset _), h13_sup] at h'
    have from_0_12 : θ e₀ e₁₂ → θ e₁ e₁₂ := fun h ↦ by
      have h' := θ.inf h (θ.refl e₁)
      rw [show e₀ ⊓ e₁ = e₀ from Subtype.ext (by decide),
        show e₁₂ ⊓ e₁ = e₁ from Subtype.ext (by decide)] at h'
      exact θ.trans (θ.symm h') h
    have from_3_top : θ e₃ ⊤ → θ e₁ e₁₂ := fun h ↦ from_0_12 (inf_top h)
    have h12 : θ e₁ e₁₂ := by
      rcases hfin u.1 (exampleSubdirectSplitBase_closed ▸ u.2)
          v.1 (exampleSubdirectSplitBase_closed ▸ v.2) huv_ss with
        ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact (Subtype.ext hu : u = e₁) ▸ (Subtype.ext hv : v = e₁₂) ▸ huv
      · exact from_1_top ((Subtype.ext hu : u = e₁) ▸ (Subtype.ext hv : v = ⊤) ▸ huv)
      · exact from_0_3 ((Subtype.ext hu : u = e₀) ▸ (Subtype.ext hv : v = e₃) ▸ huv)
      · exact from_0_3 (inf_top ((Subtype.ext hu : u = e₁₂) ▸ (Subtype.ext hv : v = ⊤) ▸ huv))
      · exact from_0_12 ((Subtype.ext hu : u = e₀) ▸ (Subtype.ext hv : v = e₁₂) ▸ huv)
      · exact from_0_12 (inf_top ((Subtype.ext hu : u = e₀) ▸ (Subtype.ext hv : v = ⊤) ▸ huv))
      · exact from_3_top ((Subtype.ext hu : u = e₃) ▸ (Subtype.ext hv : v = ⊤) ▸ huv)
      · refine from_3_top ?_
        have h' := θ.sup ((Subtype.ext hu : u = e₀) ▸ (Subtype.ext hv : v = e₁) ▸ huv) (θ.refl e₃)
        rwa [sup_eq_right.mpr (Finset.empty_subset _), h13_sup] at h'
    intro a b hab
    have hchar : ∀ A ∈ ({∅, {1}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
        ∀ B ∈ ({∅, {1}, {3}, {1, 2}, {1, 2, 3}} : Finset (Finset ℕ)),
          A ∩ ({1, 3} : Finset ℕ) = B ∩ ({1, 3} : Finset ℕ) →
            A = B ∨ (A = {1} ∧ B = {1, 2}) ∨ (A = {1, 2} ∧ B = {1}) := by decide
    rcases hchar a.1 (exampleSubdirectSplitBase_closed ▸ a.2)
        b.1 (exampleSubdirectSplitBase_closed ▸ b.2) hab with
      hEq | ⟨ha1, hb12⟩ | ⟨ha12, hb1⟩
    · exact Subtype.ext hEq ▸ θ.refl a
    · exact (Subtype.ext ha1 : a = e₁) ▸ (Subtype.ext hb12 : b = e₁₂) ▸ h12
    · exact (Subtype.ext ha12 : a = e₁₂) ▸ (Subtype.ext hb1 : b = e₁) ▸ θ.symm h12

end SubdirectComparisonExamples
end ImplicationalBase
end Papers.arxiv_2202_05536
