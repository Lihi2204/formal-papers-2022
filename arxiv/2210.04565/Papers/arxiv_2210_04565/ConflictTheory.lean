module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Data
   Synchronization: A Complete Theoretical Solution for Filesystems", arXiv:2210.04565 (v1),
   https://arxiv.org/abs/2210.04565. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2210_04565.Reconciler

/-!
# Conflict Theory, Disjoint Reduction, and Conflict-Graph Structure

This module formalizes Sections 6.1 and 6.3 (`prop:intersectionM`, the disjoint reduction of
Algorithm 1, `def:conflict`, the conflict graph, `prop:conflict-AB`, `prop:orel`, `prop:indep`,
`corr:termination`, constructor-cluster conflict invariance, and the Section 6.3 content-conflict
analysis) of Elod P. Csirmaz and Laszlo Csirmaz, *Data Synchronization: A Complete Theoretical
Solution for Filesystems* (`arXiv:2210.04565v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.04565».prop_intersectionM`: initial-segment and inclusion properties of
  `A ∩ B` inside `A`, `B`, and any merger `M` (`prop:intersectionM`).
- `Papers.«arxiv-2210.04565».disjoint_reduction_refluent`, `isMerger_sdiff_inter`,
  `isMerger_union_inter_of_sdiff`: disjoint reduction to `(A \ (A ∩ B), B \ (A ∩ B))`.
- `Papers.«arxiv-2210.04565».InConflict`, `conflictGraph`, `conflictGraph_isBipartiteWith`:
  conflict relation (`def:conflict`) and bipartite conflict graph on `↑A ⊕ ↑B`.
- `Papers.«arxiv-2210.04565».canonical_not_both_in_conflict`, `prop_conflict_AB`, `prop_orel`,
  `conflictFree`, `conflictSet`, `prop_indep`, `corr_termination`: fundamental conflict-graph
  propositions and termination.
- `Papers.«arxiv-2210.04565».inConflict_of_isAncEq_left`,
  `Papers.«arxiv-2210.04565».constructor_cluster_inConflict_iff`: ancestor upward conflict
  propagation and uniform conflicts across constructor clusters.
- `Papers.«arxiv-2210.04565».IsStructuralConflict`, `IsContentConflict`, `IsIsolatedEdge`,
  `not_contentConflict_isolated_edge`, `sameNode_contentConflict_isolated_edge`,
  `fileToFile_contentConflict_isolated_edge`: structural vs. content conflicts, counterexample
  refuting general isolation of content conflicts, and sharp repairs for same-node and
  file-to-file content conflicts.

## Source correspondence

- `prop:intersectionM` (`data-sync.tex:1394-1399`): `prop_intersectionM`.
- Disjoint reduction (`data-sync.tex:1417-1428, 1689-1696`): `disjoint_reduction_refluent`,
  `isCanonicalSet_union_inter`, `isMerger_sdiff_inter`, `isMerger_union_inter_of_sdiff`.
- `def:conflict` and conflict graph (`data-sync.tex:1430-1445`): `InConflict`, `conflictGraph`,
  `conflictGraph_isBipartiteWith`.
- `prop:conflict-AB` (`data-sync.tex:1530-1542`): `canonical_not_both_in_conflict`,
  `prop_conflict_AB`.
- `prop:orel` (`data-sync.tex:1544-1560`): `prop_orel`, `prop_orel_right`.
- `B^no_σ`, `B^yes_σ` (`data-sync.tex:1563-1576`): `conflictFree`, `conflictSet`,
  `conflictFree_subCanonical`, `conflictSet_mono_of_execOrder`.
- `prop:indep`, `corr:termination` (`data-sync.tex:1582-1607`): `prop_indep`, `prop_indep_right`,
  `corr_termination`.
- Section 6.3 (`data-sync.tex:1883-1917`): `inConflict_of_isAncEq_left`,
  `constructor_cluster_inConflict_iff`, `IsStructuralConflict`, `IsContentConflict`,
  `IsIsolatedEdge`, `not_contentConflict_isolated_edge`, `standing_hypotheses_inhabited`,
  `sameNode_contentConflict_isolated_edge`, `fileToFile_contentConflict_isolated_edge`.

## Formalization notes

Section 6.3 (`data-sync.tex:1890-1891`) states that all content conflicts (`σ.post.type =
τ.post.type`) form isolated edges in the conflict graph. Theorem
`not_contentConflict_isolated_edge` gives a three-node counterexample where a directory-to-file
replacement on the root conflicts with two sibling file creations. Theorems
`sameNode_contentConflict_isolated_edge` and `fileToFile_contentConflict_isolated_edge`
establish the sharp corrected statements: same-node content conflicts (`σ.node = τ.node` and
`σ.post.type = τ.post.type`), and in particular conflicts between file-to-file edits, always
form isolated edges.
-/

namespace Papers.arxiv_2210_04565

public section

variable {N F : Type*} (ns : Namespace N)

/-! ### 1. Common Intersection and Mergers (`prop:intersectionM`) -/

private theorem cmd_ext {σ τ : Cmd N F} (hn : σ.node = τ.node) (hpre : σ.pre = τ.pre)
    (hpost : σ.post = τ.post) : σ = τ := by cases σ; cases τ; subst hn hpre hpost; rfl

private theorem reflTransGen_mono {α : Type*} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head x y hxy _ ih => exact Relation.ReflTransGen.head (hrs x y hxy) ih

private theorem chainConnected_mono {S T : Set (Cmd N F)} (hST : S ⊆ T)
    {σ τ : Cmd N F} (h : ChainConnected ns S σ τ) : ChainConnected ns T σ τ := by
  rw [chainConnected_def] at h ⊢
  exact h.elim
    (fun h1 ↦ Or.inl (reflTransGen_mono (fun _ _ ⟨ha, hb, hex⟩ ↦ ⟨hST ha, hST hb, hex⟩) h1))
    (fun h1 ↦ Or.inr (reflTransGen_mono (fun _ _ ⟨ha, hb, hex⟩ ↦ ⟨hST ha, hST hb, hex⟩) h1))

private theorem reflTransGen_lift_closed {S T U : Set (Cmd N F)} (hSU : S ⊆ U)
    (hclosed : ∀ ⦃a b : Cmd N F⦄, a ∈ T → b ∈ S → ExecOrder ns a b → a ∈ S)
    {u v : Cmd N F} (hv : v ∈ S)
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ T ∧ b ∈ T ∧ ExecOrder ns a b) u v) :
    Relation.ReflTransGen (fun a b ↦ a ∈ U ∧ b ∈ U ∧ ExecOrder ns a b) u v := by
  have hS : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a w hstep _ ih =>
      have hwS : w ∈ S := by
        cases ih using Relation.ReflTransGen.head_induction_on with
        | refl => exact hv
        | @head _ _ hstep' _ => exact hstep'.1
      exact Relation.ReflTransGen.head ⟨hclosed hstep.1 hwS hstep.2.2, hwS, hstep.2.2⟩ ih
  exact reflTransGen_mono (fun _ _ h' ↦ ⟨hSU h'.1, hSU h'.2.1, h'.2.2⟩) hS

private theorem subCanonical_inter_left [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (href : Refluent ns A B) : SubCanonical ns (A ∩ B) A :=
  (prop5_subCanonical_iff ns hA Finset.inter_subset_left).mpr fun _ _ hσA hτAB hex ↦
    Finset.mem_inter.mpr ⟨hσA, prop_meet ns hB hA href.symm (Finset.mem_inter.mp hτAB).2
      (Finset.mem_union_right B hσA) hex⟩

private theorem subCanonical_inter_right [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (href : Refluent ns A B) : SubCanonical ns (A ∩ B) B :=
  (prop5_subCanonical_iff ns hB Finset.inter_subset_right).mpr fun _ _ hσB hτAB hex ↦
    Finset.mem_inter.mpr ⟨prop_meet ns hA hB href (Finset.mem_inter.mp hτAB).1
      (Finset.mem_union_right A hσB) hex, hσB⟩

/-- For refluent canonical sets `A, B` and a merger `M`, `A ∩ B` is an initial segment of `A`,
`B`, and `M`, and `A ∩ B ⊆ M`. -/
theorem prop_intersectionM [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    (hM : IsMerger ns A B M) :
    SubCanonical ns (A ∩ B) A ∧ SubCanonical ns (A ∩ B) B ∧
      A ∩ B ⊆ M ∧ SubCanonical ns (A ∩ B) M := by
  have hAB_A := subCanonical_inter_left ns hA hB href
  have hAB_B := subCanonical_inter_right ns hA hB href
  have hAB_can := (prop5_canonical_of_subCanonical ns hA hAB_A).1
  obtain ⟨hM_can, hM_sub, hM_max⟩ := (isMerger_def ns A B M).mp hM
  obtain ⟨hAnn, hAinj, _⟩ := (isCanonicalSet_def ns A).mp hA
  obtain ⟨_, hBinj, _⟩ := (isCanonicalSet_def ns B).mp hB
  obtain ⟨hMnn, hMinj, hMconn⟩ := (isCanonicalSet_def ns M).mp hM_can
  have hABconn := (execConnected_def ns _).mp ((isCanonicalSet_def ns (A ∩ B)).mp hAB_can).2.2
  rw [execConnected_def] at hMconn
  have hunion_can : IsCanonicalSet ns (M ∪ (A ∩ B)) := by
    rw [isCanonicalSet_def]
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ
      rcases Finset.mem_union.mp hσ with hσM | hσAB
      · exact hMnn σ hσM
      · exact hAnn σ (Finset.mem_inter.mp hσAB).1
    · intro σ hσ τ hτ hnode
      rcases Finset.mem_union.mp hσ with hσM | hσAB <;>
        rcases Finset.mem_union.mp hτ with hτM | hτAB
      · exact hMinj σ hσM τ hτM hnode
      · rcases Finset.mem_union.mp (hM_sub hσM) with h | h
        · exact hAinj σ h τ (Finset.mem_inter.mp hτAB).1 hnode
        · exact hBinj σ h τ (Finset.mem_inter.mp hτAB).2 hnode
      · rcases Finset.mem_union.mp (hM_sub hτM) with h | h
        · exact hAinj σ (Finset.mem_inter.mp hσAB).1 τ h hnode
        · exact hBinj σ (Finset.mem_inter.mp hσAB).2 τ h hnode
      · exact hAinj σ (Finset.mem_inter.mp hσAB).1 τ (Finset.mem_inter.mp hτAB).1 hnode
    · rw [execConnected_def]
      have hM_U : (M : Set (Cmd N F)) ⊆ (M ∪ (A ∩ B) : Finset (Cmd N F)) :=
        Finset.coe_subset.mpr Finset.subset_union_left
      have hAB_U : ((A ∩ B : Finset (Cmd N F)) : Set (Cmd N F)) ⊆
          (M ∪ (A ∩ B) : Finset (Cmd N F)) :=
        Finset.coe_subset.mpr Finset.subset_union_right
      have hside : ∀ {X : Finset (Cmd N F)}, IsCanonicalSet ns X → SubCanonical ns (A ∩ B) X →
          X ⊆ A ∪ B → ∀ {u v : Cmd N F}, u ∈ A ∩ B → v ∈ M → v ∈ X →
          ns.Comparable u.node v.node →
          ChainConnected ns (M ∪ (A ∩ B) : Finset (Cmd N F)) u v := by
        intro X hX hAB_X hX_sub u v huAB hvM hvX hcomp
        have hsubX := ((subCanonical_def ns (A ∩ B) X).mp hAB_X).1
        have hconnX := (execConnected_def ns _).mp ((isCanonicalSet_def ns X).mp hX).2.2
          (hsubX huAB) hvX hcomp
        rw [chainConnected_def] at hconnX ⊢
        rcases hconnX with h1 | h2
        · exact Or.inl (reflTransGen_lift_closed ns hM_U
            (fun a b ha hb hex ↦ prop_toM ns hA hB href hM hb (hX_sub ha) hex) hvM h1)
        · exact Or.inr (reflTransGen_lift_closed ns hAB_U
            ((prop5_subCanonical_iff ns hX hsubX).mp hAB_X) huAB h2)
      have hAB_M_conn : ∀ {u v : Cmd N F}, u ∈ A ∩ B → v ∈ M → ns.Comparable u.node v.node →
          ChainConnected ns (M ∪ (A ∩ B) : Finset (Cmd N F)) u v := by
        intro u v huAB hvM hcomp
        rcases Finset.mem_union.mp (hM_sub hvM) with hvA | hvB
        · exact hside hA hAB_A Finset.subset_union_left huAB hvM hvA hcomp
        · exact hside hB hAB_B Finset.subset_union_right huAB hvM hvB hcomp
      intro u v hu hv hcomp
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huM | huAB <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvM | hvAB
      · exact chainConnected_mono ns hM_U (hMconn huM hvM hcomp)
      · exact (hAB_M_conn hvAB huM (ns.comparable_symm hcomp)).symm
      · exact hAB_M_conn huAB hvM hcomp
      · exact chainConnected_mono ns hAB_U (hABconn huAB hvAB hcomp)
  have heq : M ∪ (A ∩ B) = M := hM_max (M ∪ (A ∩ B)) hunion_can
    (Finset.union_subset hM_sub (Finset.inter_subset_left.trans Finset.subset_union_left))
    Finset.subset_union_left
  have hAB_sub_M : A ∩ B ⊆ M := heq ▸ Finset.subset_union_right
  refine ⟨hAB_A, hAB_B, hAB_sub_M, (prop5_subCanonical_iff ns hM_can hAB_sub_M).mpr ?_⟩
  intro σ τ hσM hτAB hex
  exact Finset.mem_inter.mpr
    ⟨prop_meet ns hA hB href (Finset.mem_inter.mp hτAB).1 (hM_sub hσM) hex,
     prop_meet ns hB hA href.symm (Finset.mem_inter.mp hτAB).2
       (Finset.union_comm A B ▸ hM_sub hσM) hex⟩

/-! ### 2. Disjoint Reduction (`data-sync.tex:1417-1428, 1689-1696`) -/

private theorem exists_isMerger_superset [DecidableEq N] [DecidableEq F]
    (A B : Finset (Cmd N F)) :
    ∀ (n : Nat) (M₀ : Finset (Cmd N F)),
      IsCanonicalSet ns M₀ → M₀ ⊆ A ∪ B → ((A ∪ B) \ M₀).card ≤ n →
      ∃ M : Finset (Cmd N F), IsMerger ns A B M ∧ M₀ ⊆ M := by
  intro n
  induction n with
  | zero =>
    intro M₀ hcan hsub hcard
    have heq : M₀ = A ∪ B := Finset.Subset.antisymm hsub
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)))
    exact ⟨M₀, (isMerger_def ns A B M₀).mpr ⟨hcan, hsub, fun M' _ hsub' hM0' ↦
      Finset.Subset.antisymm (heq ▸ hsub') hM0'⟩, Finset.Subset.rfl⟩
  | succ n ih =>
    intro M₀ hcan hsub hcard
    by_cases hmax : ∃ M', IsCanonicalSet ns M' ∧ M' ⊆ A ∪ B ∧ M₀ ⊆ M' ∧ M' ≠ M₀
    · obtain ⟨M', hcan', hsub', hM0', hne⟩ := hmax
      obtain ⟨x, hxM', hxM0⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hM0', hne.symm⟩)
      have hssub : (A ∪ B) \ M' ⊂ (A ∪ B) \ M₀ :=
        (Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl hM0')).mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨hsub' hxM', hxM0⟩, fun hx ↦ (Finset.mem_sdiff.mp hx).2 hxM'⟩
      obtain ⟨M, hM, hM'⟩ := ih M' hcan' hsub' (by have := Finset.card_lt_card hssub; omega)
      exact ⟨M, hM, hM0'.trans hM'⟩
    · exact ⟨M₀, (isMerger_def ns A B M₀).mpr ⟨hcan, hsub, fun M' hcan' hsub' hM0' ↦
        by_contra fun hne ↦ hmax ⟨M', hcan', hsub', hM0', hne⟩⟩, Finset.Subset.rfl⟩

/-- Disjoint reduction of refluent canonical sets: executing `C = A ∩ B` on a common filesystem
`Φ` yields a filesystem `Ψ` to which the disjoint canonical sets `A \ C` and `B \ C` are
applicable. -/
theorem disjoint_reduction_refluent [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    {Φ : Filesystem ns F} (hΦA : SetApplicable ns A Φ) (hΦB : SetApplicable ns B Φ) :
    ∃ Ψ : Filesystem ns F,
      applySet ns (A ∩ B) Φ = some Ψ ∧
      IsCanonicalSet ns (A \ (A ∩ B)) ∧ IsCanonicalSet ns (B \ (A ∩ B)) ∧
      Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) ∧
      SetApplicable ns (A \ (A ∩ B)) Ψ ∧ SetApplicable ns (B \ (A ∩ B)) Ψ := by
  have href : Refluent ns A B := (refluent_def ns A B).mpr ⟨Φ, hΦA, hΦB⟩
  have hCA := subCanonical_inter_left ns hA hB href
  have hCB := subCanonical_inter_right ns hA hB href
  have hdisj : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Finset.mem_sdiff.mp hxA).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxA).1, (Finset.mem_sdiff.mp hxB).1⟩)
  obtain ⟨ΦA, hΦA_eq⟩ := (setApplicable_iff_exists ns A Φ).mp hΦA
  have hsplitA := applySet_subCanonical ns hA hCA Φ
  rw [hΦA_eq] at hsplitA
  obtain ⟨Ψ, hΨ, hΨA'⟩ := Option.bind_eq_some_iff.mp hsplitA.symm
  have hsplitB := applySet_subCanonical ns hB hCB Φ
  rw [hΨ, Option.bind_some] at hsplitB
  exact ⟨Ψ, hΨ, (prop5_canonical_of_subCanonical ns hA hCA).2,
    (prop5_canonical_of_subCanonical ns hB hCB).2, hdisj,
    (setApplicable_iff_exists ns _ Ψ).mpr ⟨ΦA, hΨA'⟩,
    by rw [setApplicable_def, ← hsplitB]; exact (setApplicable_def ns B Φ).mp hΦB⟩

/-- If `C = A ∩ B` maps `Φ` to `Ψ` and `M* ⊆ (A \ C) ∪ (B \ C)` is canonical and applicable to
`Ψ`, then `C ∪ M*` is canonical. -/
theorem isCanonicalSet_union_inter [DecidableEq N] [DecidableEq F]
    {A B M' : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (href : Refluent ns A B) (hM' : IsCanonicalSet ns M')
    (hsub : M' ⊆ (A \ (A ∩ B)) ∪ (B \ (A ∩ B)))
    {Φ Ψ : Filesystem ns F} (hΨ : applySet ns (A ∩ B) Φ = some Ψ)
    (hΨM' : SetApplicable ns M' Ψ) :
    IsCanonicalSet ns ((A ∩ B) ∪ M') := by
  let C := A ∩ B
  have hC_can := (prop5_canonical_of_subCanonical ns hA (subCanonical_inter_left ns hA hB href)).1
  obtain ⟨hC_nn, hC_nd, _⟩ := (isCanonicalSeq_def ns _).mp (isCanonicalSeq_execSort ns hC_can)
  obtain ⟨hM'_nn, hM'_nd, _⟩ := (isCanonicalSeq_def ns _).mp (isCanonicalSeq_execSort ns hM')
  have hAinj := ((isCanonicalSet_def ns A).mp hA).2.1
  have hBinj := ((isCanonicalSet_def ns B).mp hB).2.1
  have hseq_can : IsCanonicalSeq ns (execSort ns C ++ execSort ns M') := by
    rw [isCanonicalSeq_def]
    refine ⟨fun σ hσ ↦ (List.mem_append.mp hσ).elim (hC_nn σ) (hM'_nn σ), ?_, ?_⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨hC_nd, hM'_nd, fun n hnC m hmM' hnm ↦ ?_⟩
      subst hnm
      rw [List.mem_map] at hnC hmM'
      obtain ⟨σ, hσC, rfl⟩ := hnC
      obtain ⟨τ, hτM', hnode⟩ := hmM'
      rw [mem_execSort] at hσC hτM'
      rcases Finset.mem_union.mp (hsub hτM') with hτA | hτB
      · have hτ := Finset.mem_sdiff.mp hτA
        exact hτ.2 (hAinj σ (Finset.mem_inter.mp hσC).1 τ hτ.1 hnode.symm ▸ hσC)
      · have hτ := Finset.mem_sdiff.mp hτB
        exact hτ.2 (hBinj σ (Finset.mem_inter.mp hσC).2 τ hτ.1 hnode.symm ▸ hσC)
    · rw [nonBreaking_iff_exists_some]
      obtain ⟨ΨM', hΨM'_eq⟩ := (setApplicable_iff_exists ns M' Ψ).mp hΨM'
      exact ⟨Φ, ΨM', by rw [applySeq_append, ← applySet_def, hΨ, Option.bind_some,
        ← applySet_def, hΨM'_eq]⟩
  have htoFin := isCanonicalSet_of_isCanonicalSeq ns hseq_can
  have heq : (execSort ns C ++ execSort ns M').toFinset = C ∪ M' := by
    ext σ; simp only [List.mem_toFinset, List.mem_append, mem_execSort, Finset.mem_union]
  rwa [heq] at htoFin

/-- If `M` is a merger of refluent canonical sets `A` and `B`, then `M \ (A ∩ B)` is a merger of
`A \ (A ∩ B)` and `B \ (A ∩ B)`. -/
theorem isMerger_sdiff_inter [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    (hM : IsMerger ns A B M) :
    IsMerger ns (A \ (A ∩ B)) (B \ (A ∩ B)) (M \ (A ∩ B)) := by
  let C := A ∩ B
  obtain ⟨_, _, _, hC_M⟩ := prop_intersectionM ns hA hB href hM
  obtain ⟨hM_can, hM_sub, hM_max⟩ := (isMerger_def ns A B M).mp hM
  have hM'_sub : M \ C ⊆ (A \ C) ∪ (B \ C) := fun x hx ↦ by
    obtain ⟨hxM, hxC⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hM_sub hxM)).elim
      (fun h ↦ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hxC⟩))
      (fun h ↦ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hxC⟩))
  obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
  obtain ⟨Ψ, hΨ, hA'_can, hB'_can, _, hΨA', hΨB'⟩ :=
    disjoint_reduction_refluent ns hA hB hΦA hΦB
  rw [isMerger_def]
  refine ⟨(prop5_canonical_of_subCanonical ns hM_can hC_M).2, hM'_sub,
    fun Mstar hMstar_can hMstar_sub hM'_sub_star ↦ ?_⟩
  obtain ⟨Mss, hMss, hstar_sub_ss⟩ := exists_isMerger_superset ns (A \ C) (B \ C)
    (((A \ C) ∪ (B \ C)) \ Mstar).card Mstar hMstar_can hMstar_sub (Nat.le_refl _)
  obtain ⟨hMss_can, hMss_sub, _⟩ := (isMerger_def ns (A \ C) (B \ C) Mss).mp hMss
  have hunion_can := isCanonicalSet_union_inter ns hA hB href hMss_can hMss_sub hΨ
    (thm_merge_c ns hA'_can hB'_can hMss hΨA' hΨB').1
  have hunion_sub : C ∪ Mss ⊆ A ∪ B := Finset.union_subset
    (Finset.inter_subset_left.trans Finset.subset_union_left)
    (hMss_sub.trans (Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
      (Finset.sdiff_subset.trans Finset.subset_union_right)))
  have hM_sub_union : M ⊆ C ∪ Mss := fun x hxM ↦ if hxC : x ∈ C then Finset.mem_union_left _ hxC
    else Finset.mem_union_right _ (hstar_sub_ss (hM'_sub_star (Finset.mem_sdiff.mpr ⟨hxM, hxC⟩)))
  have heq : C ∪ Mss = M := hM_max (C ∪ Mss) hunion_can hunion_sub hM_sub_union
  have hss_eq_M' : Mss = M \ C := Finset.Subset.antisymm (fun x hx ↦
    Finset.mem_sdiff.mpr ⟨heq ▸ Finset.mem_union_right C hx, fun hxC ↦
      (Finset.mem_union.mp (hMss_sub hx)).elim
        (fun h ↦ (Finset.mem_sdiff.mp h).2 hxC) (fun h ↦ (Finset.mem_sdiff.mp h).2 hxC)⟩)
    (hM'_sub_star.trans hstar_sub_ss)
  exact Finset.Subset.antisymm (hss_eq_M' ▸ hstar_sub_ss) hM'_sub_star

/-- Conversely, if `M'` is a merger of `A \ (A ∩ B)` and `B \ (A ∩ B)`, then `(A ∩ B) ∪ M'` is
a merger of `A` and `B`. -/
theorem isMerger_union_inter_of_sdiff [DecidableEq N] [DecidableEq F] {A B M' : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    (hM' : IsMerger ns (A \ (A ∩ B)) (B \ (A ∩ B)) M') :
    IsMerger ns A B ((A ∩ B) ∪ M') := by
  let C := A ∩ B
  obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
  obtain ⟨Ψ, hΨ, hA'_can, hB'_can, _, hΨA', hΨB'⟩ :=
    disjoint_reduction_refluent ns hA hB hΦA hΦB
  obtain ⟨hM'_can, hM'_sub, hM'_max⟩ := (isMerger_def ns (A \ C) (B \ C) M').mp hM'
  have hunion_can := isCanonicalSet_union_inter ns hA hB href hM'_can hM'_sub hΨ
    (thm_merge_c ns hA'_can hB'_can hM' hΨA' hΨB').1
  have hunion_sub : C ∪ M' ⊆ A ∪ B := Finset.union_subset
    (Finset.inter_subset_left.trans Finset.subset_union_left)
    (hM'_sub.trans (Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
      (Finset.sdiff_subset.trans Finset.subset_union_right)))
  rw [isMerger_def]
  refine ⟨hunion_can, hunion_sub, fun Mstar hMstar_can hMstar_sub hunion_sub_star ↦ ?_⟩
  obtain ⟨Mss, hMss, hstar_sub_ss⟩ := exists_isMerger_superset ns A B
    ((A ∪ B) \ Mstar).card Mstar hMstar_can hMstar_sub (Nat.le_refl _)
  have hMss_sdiff := isMerger_sdiff_inter ns hA hB href hMss
  obtain ⟨hMss_sdiff_can, hMss_sdiff_sub, _⟩ :=
    (isMerger_def ns (A \ C) (B \ C) (Mss \ C)).mp hMss_sdiff
  have hM'_sub_sdiff : M' ⊆ Mss \ C := fun x hx ↦ Finset.mem_sdiff.mpr
    ⟨hstar_sub_ss (hunion_sub_star (Finset.mem_union_right C hx)), fun hxC ↦
      (Finset.mem_union.mp (hM'_sub hx)).elim
        (fun h ↦ (Finset.mem_sdiff.mp h).2 hxC) (fun h ↦ (Finset.mem_sdiff.mp h).2 hxC)⟩
  have heq_sdiff := hM'_max (Mss \ C) hMss_sdiff_can hMss_sdiff_sub hM'_sub_sdiff
  have hC_sub_Mss := (prop_intersectionM ns hA hB href hMss).2.2.1
  have heq_Mss : Mss = C ∪ M' := Finset.Subset.antisymm
    (fun x hx ↦ if hxC : x ∈ C then Finset.mem_union_left _ hxC
      else Finset.mem_union_right _ (heq_sdiff ▸ Finset.mem_sdiff.mpr ⟨hx, hxC⟩))
    (Finset.union_subset hC_sub_Mss (fun _ hx ↦ hstar_sub_ss (hunion_sub_star
      (Finset.mem_union_right C hx))))
  exact Finset.Subset.antisymm (heq_Mss ▸ hstar_sub_ss) hunion_sub_star

/-! ### 3. Conflicts and the Conflict Graph (`def:conflict`) -/

/-- Commands `σ` and `τ` are in conflict if their nodes are comparable (not independent). -/
def InConflict (σ τ : Cmd N F) : Prop :=
  ¬ ns.Incomp σ.node τ.node

theorem inConflict_def (σ τ : Cmd N F) :
    InConflict ns σ τ ↔ ¬ ns.Incomp σ.node τ.node := Iff.rfl

theorem inConflict_iff_comparable (σ τ : Cmd N F) :
    InConflict ns σ τ ↔ ns.Comparable σ.node τ.node := by
  rw [inConflict_def, Namespace.incomp_def, not_not]

theorem inConflict_symm {σ τ : Cmd N F} (h : InConflict ns σ τ) : InConflict ns τ σ :=
  (inConflict_iff_comparable ns τ σ).mpr
    (ns.comparable_symm ((inConflict_iff_comparable ns σ τ).mp h))

/-- The bipartite conflict graph on `↑A ⊕ ↑B`, with an edge between `σ ∈ A` and `τ ∈ B` whenever
`InConflict ns σ τ`. -/
def conflictGraph (A B : Finset (Cmd N F)) : SimpleGraph (↑A ⊕ ↑B) where
  Adj u v := match u, v with
    | Sum.inl σ, Sum.inr τ => InConflict ns σ.1 τ.1
    | Sum.inr τ, Sum.inl σ => InConflict ns σ.1 τ.1
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp] theorem conflictGraph_adj_inl_inr {A B : Finset (Cmd N F)} (u : ↑A) (v : ↑B) :
    (conflictGraph ns A B).Adj (Sum.inl u) (Sum.inr v) ↔ InConflict ns u.1 v.1 := Iff.rfl

@[simp] theorem conflictGraph_adj_inr_inl {A B : Finset (Cmd N F)} (v : ↑B) (u : ↑A) :
    (conflictGraph ns A B).Adj (Sum.inr v) (Sum.inl u) ↔ InConflict ns u.1 v.1 := Iff.rfl

@[simp] theorem conflictGraph_adj_inl_inl {A B : Finset (Cmd N F)} (u₁ u₂ : ↑A) :
    ¬ (conflictGraph ns A B).Adj (Sum.inl u₁) (Sum.inl u₂) := not_false

@[simp] theorem conflictGraph_adj_inr_inr {A B : Finset (Cmd N F)} (v₁ v₂ : ↑B) :
    ¬ (conflictGraph ns A B).Adj (Sum.inr v₁) (Sum.inr v₂) := not_false

/-- The conflict graph is bipartite with vertex classes `Set.range Sum.inl` (`A`) and
`Set.range Sum.inr` (`B`). -/
theorem conflictGraph_isBipartiteWith (A B : Finset (Cmd N F)) :
    (conflictGraph ns A B).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun u v hadj ↦ ?_⟩
  · rintro x ⟨a, rfl⟩ ⟨b, h⟩; cases h
  · cases u with
    | inl a => cases v with
      | inl _ => exact ((conflictGraph_adj_inl_inl ns a _) hadj).elim
      | inr b => exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    | inr b => cases v with
      | inl a => exact Or.inr ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
      | inr _ => exact ((conflictGraph_adj_inr_inr ns b _) hadj).elim

/-! ### 4. Conflict Theory Propositions (`prop:conflict-AB`, `prop:orel`, `prop:indep`) -/

private theorem mem_of_chain_meet [DecidableEq N] [DecidableEq F]
    {X Y M' : Finset (Cmd N F)} (hX : IsCanonicalSet ns X) (hY : IsCanonicalSet ns Y)
    (href : Refluent ns X Y) (hsub : M' ⊆ X ∪ Y) {u v : Cmd N F}
    (h : Relation.ReflTransGen
      (fun a b ↦ a ∈ (M' : Set (Cmd N F)) ∧ b ∈ (M' : Set (Cmd N F)) ∧ ExecOrder ns a b) u v)
    (hv : v ∈ X) : u ∈ X := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | @head a w hstep _ ih => exact prop_meet ns hX hY href ih (hsub hstep.1) hstep.2.2

/-- Any canonical subset `M' ⊆ A ∪ B` of disjoint refluent canonical sets `A, B` contains at most
one command from any conflicting pair `(σ, τ) ∈ A × B`. -/
theorem canonical_not_both_in_conflict [DecidableEq N] [DecidableEq F]
    {A B M' : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hdisj : Disjoint A B) (href : Refluent ns A B) (hM' : IsCanonicalSet ns M')
    (hsub : M' ⊆ A ∪ B) {σ τ : Cmd N F} (hσ : σ ∈ A) (hτ : τ ∈ B)
    (hconf : InConflict ns σ τ) :
    ¬ (σ ∈ M' ∧ τ ∈ M') := by
  rintro ⟨hσM', hτM'⟩
  have hconn := ((execConnected_def ns _).mp ((isCanonicalSet_def ns M').mp hM').2.2)
    hσM' hτM' ((inConflict_iff_comparable ns σ τ).mp hconf)
  rw [chainConnected_def] at hconn
  rcases hconn with h1 | h2
  · exact Finset.disjoint_left.mp hdisj hσ
      (mem_of_chain_meet ns hB hA href.symm (Finset.union_comm A B ▸ hsub) h1 hτ)
  · exact Finset.disjoint_left.mp hdisj (mem_of_chain_meet ns hA hB href hsub h2 hσ) hτ

/-- A merger `M` of disjoint refluent canonical sets `A, B` never contains both commands of a
conflict `(σ, τ)`. -/
theorem prop_conflict_AB [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) (hM : IsMerger ns A B M) {σ τ : Cmd N F}
    (hσ : σ ∈ A) (hτ : τ ∈ B) (hconf : InConflict ns σ τ) :
    ¬ (σ ∈ M ∧ τ ∈ M) :=
  let h := (isMerger_def ns A B M).mp hM
  canonical_not_both_in_conflict ns hA hB hdisj href h.1 h.2.1 hσ hτ hconf

/-- If `(σ, τ)` is a conflict with `σ, σ' ∈ A`, `τ ∈ B`, and `σ ≪ σ'`, then `(σ', τ)` is also a
conflict. -/
theorem prop_orel {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hdisj : Disjoint A B) (href : Refluent ns A B) {σ σ' τ : Cmd N F}
    (hσ : σ ∈ A) (hσ' : σ' ∈ A) (hτ : τ ∈ B) (hconf : InConflict ns σ τ)
    (hex : ExecOrder ns σ σ') :
    InConflict ns σ' τ := by
  rw [inConflict_iff_comparable] at hconf ⊢
  rcases ExecOrder.same_dir_or_destr ns hex with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
  · exact ns.comparable_of_isAncEq_of_comparable (ns.isAncEq_of_parent hp) hconf
  · rcases (Namespace.comparable_def ns _ _).mp hconf with hle | hge
    · by_cases heq : τ.node = σ.node
      · exact (Namespace.comparable_def ns _ _).mpr (Or.inr (heq ▸ ns.isAncEq_of_parent hp))
      · exfalso
        have hanc : ns.IsAnc σ.node τ.node :=
          (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hle, Ne.symm heq⟩
        obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
        obtain ⟨ΨA, hΨA⟩ := (setApplicable_iff_exists ns A Φ).mp hΦA
        obtain ⟨ΨB, hΨB⟩ := (setApplicable_iff_exists ns B Φ).mp hΦB
        have hA_vals := (applySet_node_val ns hA hΨA).1
        obtain ⟨hB_vals, hB_unchanged⟩ := applySet_node_val ns hB hΨB
        have ⟨hσ_pre_ne_dir, hσ'_pre⟩ : σ.pre ≠ .dir ∧ σ'.pre = .empty := by
          rw [execOrder_def] at hex
          rcases hex with ⟨hp', _⟩ | ⟨_, hσpre, _, hσ'pre, _⟩
          · exact (ns.isAnc_irrefl σ.node (ns.isAnc_trans (ns.isAnc_of_parent hp)
              (ns.isAnc_of_parent hp'))).elim
          · refine ⟨fun hdir ↦ ?_, by cases h' : σ'.pre <;> simp [h'] at hσ'pre ⊢⟩
            rcases hσpre with h | h <;> simp [hdir] at h
        have hσ'_post_ne : σ'.post ≠ .empty := fun hemp ↦ ((isCanonicalSet_def ns A).mp hA).1
          σ' hσ' ((Cmd.isNull_def σ').mpr (hσ'_pre.trans hemp.symm))
        have hσ_post_dir : σ.post = .dir := (hA_vals σ hσ).2.symm.trans
          (ΨA.tree_prop hp (by rw [(hA_vals σ' hσ').2]; exact hσ'_post_ne))
        have hΦσ : Φ.val σ.node ≠ .dir := by rw [(hA_vals σ hσ).1]; exact hσ_pre_ne_dir
        have hΦτ : Φ.val τ.node = .empty := Φ.val_eq_empty_of_isAnc_of_ne_dir hanc hΦσ
        have hτ_post_ne : τ.post ≠ .empty := fun hemp ↦ ((isCanonicalSet_def ns B).mp hB).1
          τ hτ ((Cmd.isNull_def τ).mpr ((hB_vals τ hτ).1.symm.trans (hΦτ.trans hemp.symm)))
        have hΨB_σ_dir : ΨB.val σ.node = .dir :=
          ΨB.val_eq_dir_of_isAnc hanc (by rw [(hB_vals τ hτ).2]; exact hτ_post_ne)
        have hex_B : ∃ ω ∈ B, ω.node = σ.node := by
          by_contra hno
          exact hΦσ ((hB_unchanged σ.node (fun ω hω heq' ↦ hno ⟨ω, hω, heq'⟩)).symm.trans
            hΨB_σ_dir)
        obtain ⟨ω, hωB, hω_node⟩ := hex_B
        obtain ⟨hω_pre, hω_post⟩ := hB_vals ω hωB
        exact Finset.disjoint_left.mp hdisj hσ ((cmd_ext hω_node
          (by rw [← hω_pre, hω_node, (hA_vals σ hσ).1])
          (by rw [← hω_post, hω_node, hΨB_σ_dir, hσ_post_dir])) ▸ hωB)
    · exact (Namespace.comparable_def ns _ _).mpr
        (Or.inr (ns.isAncEq_trans hge (ns.isAncEq_of_parent hp)))

/-- Symmetric version of `prop_orel` in the second set `B`. -/
theorem prop_orel_right {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hdisj : Disjoint A B) (href : Refluent ns A B) {σ τ τ' : Cmd N F}
    (hσ : σ ∈ A) (hτ : τ ∈ B) (hτ' : τ' ∈ B) (hconf : InConflict ns σ τ)
    (hex : ExecOrder ns τ τ') :
    InConflict ns σ τ' :=
  inConflict_symm ns (prop_orel ns hB hA hdisj.symm href.symm hτ hτ' hσ
    (inConflict_symm ns hconf) hex)

/-- Commands in `B` independent of `σ` (`B^no_σ`). -/
noncomputable def conflictFree (B : Finset (Cmd N F)) (σ : Cmd N F) : Finset (Cmd N F) := by
  classical
  exact B.filter (fun τ ↦ ns.Incomp σ.node τ.node)

@[simp] theorem mem_conflictFree {B : Finset (Cmd N F)} {σ τ : Cmd N F} :
    τ ∈ conflictFree ns B σ ↔ τ ∈ B ∧ ns.Incomp σ.node τ.node := by
  classical
  simp [conflictFree]

theorem conflictFree_subset (B : Finset (Cmd N F)) (σ : Cmd N F) :
    conflictFree ns B σ ⊆ B :=
  fun _ hτ ↦ ((mem_conflictFree ns).mp hτ).1

/-- Commands in `B` in conflict with `σ` (`B^yes_σ`). -/
noncomputable def conflictSet (B : Finset (Cmd N F)) (σ : Cmd N F) : Finset (Cmd N F) := by
  classical
  exact B.filter (fun τ ↦ InConflict ns σ τ)

@[simp] theorem mem_conflictSet {B : Finset (Cmd N F)} {σ τ : Cmd N F} :
    τ ∈ conflictSet ns B σ ↔ τ ∈ B ∧ InConflict ns σ τ := by
  classical
  simp [conflictSet]

theorem conflictSet_subset (B : Finset (Cmd N F)) (σ : Cmd N F) :
    conflictSet ns B σ ⊆ B :=
  fun _ hτ ↦ ((mem_conflictSet ns).mp hτ).1

/-- `B^no_σ` is an initial segment of `B` (`B^no_σ ⋐ B`). -/
theorem conflictFree_subCanonical [DecidableEq N] [DecidableEq F] {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) {σ : Cmd N F} (hσ : σ ∈ A) :
    SubCanonical ns (conflictFree ns B σ) B := by
  refine (prop5_subCanonical_iff ns hB (conflictFree_subset ns B σ)).mpr ?_
  intro τ₁ τ₂ hτ₁ hτ₂ hex
  rw [mem_conflictFree] at hτ₂ ⊢
  refine ⟨hτ₁, ?_⟩
  by_contra hnc
  exact (inConflict_def ns _ _).mp
    (prop_orel_right ns hA hB hdisj href hσ hτ₁ hτ₂.1 ((inConflict_def ns _ _).mpr hnc) hex)
    hτ₂.2

/-- Monotonicity of `B^yes_σ` along `≪`: `σ ≪ σ'` implies `B^yes_σ ⊆ B^yes_{σ'}`. -/
theorem conflictSet_mono_of_execOrder {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) {σ σ' : Cmd N F} (hσ : σ ∈ A) (hσ' : σ' ∈ A)
    (hex : ExecOrder ns σ σ') :
    conflictSet ns B σ ⊆ conflictSet ns B σ' := by
  intro τ hτ; rw [mem_conflictSet] at hτ ⊢
  exact ⟨hτ.1, prop_orel ns hA hB hdisj href hσ hσ' hτ.1 hτ.2 hex⟩

/-- If `σ ∈ A` has no conflicts in `B` (`B^yes_σ = ∅`), then `σ` belongs to every merger `M` of
`A` and `B`. -/
theorem prop_indep [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) (hM : IsMerger ns A B M) {σ : Cmd N F} (hσ : σ ∈ A)
    (hnone : conflictSet ns B σ = ∅) :
    σ ∈ M := by
  classical
  let FA : Finset (Cmd N F) := A.filter (fun ω ↦ conflictSet ns B ω = ∅)
  have hFA_incomp : ∀ {ω : Cmd N F}, ω ∈ FA → ∀ τ ∈ B, ns.Incomp ω.node τ.node := by
    intro ω hω τ hτ; by_contra hnc
    have hmem : τ ∈ conflictSet ns B ω :=
      (mem_conflictSet ns).mpr ⟨hτ, (inConflict_def ns _ _).mpr hnc⟩
    rw [(Finset.mem_filter.mp hω).2] at hmem; exact Finset.notMem_empty τ hmem
  have hFA_closed : ∀ ⦃a b : Cmd N F⦄, a ∈ A → b ∈ FA → ExecOrder ns a b → a ∈ FA := by
    intro a b ha hb hex
    obtain ⟨hbA, hbe⟩ := Finset.mem_filter.mp hb
    have hsub := conflictSet_mono_of_execOrder ns hA hB hdisj href ha hbA hex
    rw [hbe] at hsub
    exact Finset.mem_filter.mpr ⟨ha, Finset.subset_empty.mp hsub⟩
  obtain ⟨hM_can, hM_sub, hM_max⟩ := (isMerger_def ns A B M).mp hM
  obtain ⟨hAnn, hAinj, hAconn⟩ := (isCanonicalSet_def ns A).mp hA
  obtain ⟨hMnn, hMinj, hMconn⟩ := (isCanonicalSet_def ns M).mp hM_can
  rw [execConnected_def] at hAconn hMconn
  have hunion_can : IsCanonicalSet ns (M ∪ FA) := by
    rw [isCanonicalSet_def]
    refine ⟨?_, ?_, ?_⟩
    · intro ω hω; rcases Finset.mem_union.mp hω with h | h
      · exact hMnn ω h
      · exact hAnn ω (Finset.mem_filter.mp h).1
    · intro x hx y hy hnode
      rcases Finset.mem_union.mp hx with hxM | hxFA <;>
        rcases Finset.mem_union.mp hy with hyM | hyFA
      · exact hMinj x hxM y hyM hnode
      · rcases Finset.mem_union.mp (hM_sub hxM) with hxA | hxB
        · exact hAinj x hxA y (Finset.mem_filter.mp hyFA).1 hnode
        · exact (ns.incomp_ne (hFA_incomp hyFA x hxB) hnode.symm).elim
      · rcases Finset.mem_union.mp (hM_sub hyM) with hyA | hyB
        · exact hAinj x (Finset.mem_filter.mp hxFA).1 y hyA hnode
        · exact (ns.incomp_ne (hFA_incomp hxFA y hyB) hnode).elim
      · exact hAinj x (Finset.mem_filter.mp hxFA).1 y (Finset.mem_filter.mp hyFA).1 hnode
    · rw [execConnected_def]
      have hM_U : (M : Set (Cmd N F)) ⊆ (M ∪ FA : Finset (Cmd N F)) :=
        Finset.coe_subset.mpr Finset.subset_union_left
      have hFA_U : (FA : Set (Cmd N F)) ⊆ (M ∪ FA : Finset (Cmd N F)) :=
        Finset.coe_subset.mpr Finset.subset_union_right
      have hFA_M_conn : ∀ {u v : Cmd N F}, u ∈ FA → v ∈ M → ns.Comparable u.node v.node →
          ChainConnected ns (M ∪ FA : Finset (Cmd N F)) u v := by
        intro u v huFA hvM hcomp
        have hvA : v ∈ A := (Finset.mem_union.mp (hM_sub hvM)).elim id fun hvB ↦
          ((Namespace.incomp_def ns _ _).mp (hFA_incomp huFA v hvB) hcomp).elim
        have hconnA := hAconn (Finset.mem_filter.mp huFA).1 hvA hcomp
        rw [chainConnected_def] at hconnA ⊢
        rcases hconnA with h1 | h2
        · exact Or.inl (reflTransGen_lift_closed ns hM_U
            (fun a b ha hb hex ↦ prop_toM ns hA hB href hM hb (Finset.mem_union_left B ha) hex)
            hvM h1)
        · exact Or.inr (reflTransGen_lift_closed ns hFA_U hFA_closed huFA h2)
      intro u v hu hv hcomp
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huM | huFA <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvM | hvFA
      · exact chainConnected_mono ns hM_U (hMconn huM hvM hcomp)
      · exact (hFA_M_conn hvFA huM (ns.comparable_symm hcomp)).symm
      · exact hFA_M_conn huFA hvM hcomp
      · have hconnA := hAconn (Finset.mem_filter.mp huFA).1 (Finset.mem_filter.mp hvFA).1 hcomp
        rw [chainConnected_def] at hconnA ⊢
        rcases hconnA with h1 | h2
        · exact Or.inl (reflTransGen_lift_closed ns hFA_U hFA_closed hvFA h1)
        · exact Or.inr (reflTransGen_lift_closed ns hFA_U hFA_closed huFA h2)
  have heq : M ∪ FA = M := hM_max (M ∪ FA) hunion_can
    (Finset.union_subset hM_sub fun _ hx ↦ Finset.mem_union_left B (Finset.mem_filter.mp hx).1)
    Finset.subset_union_left
  exact heq ▸ Finset.mem_union_right M (Finset.mem_filter.mpr ⟨hσ, hnone⟩)

/-- Symmetric version of `prop_indep` for commands `τ ∈ B`. -/
theorem prop_indep_right [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) (hM : IsMerger ns A B M) {τ : Cmd N F} (hτ : τ ∈ B)
    (hnone : conflictSet ns A τ = ∅) :
    τ ∈ M :=
  prop_indep ns hB hA hdisj.symm href.symm hM.symm hτ hnone

/-- If disjoint refluent canonical sets `A, B` have no conflicts, then their unique merger is
`M = A ∪ B`. -/
theorem corr_termination [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) (hM : IsMerger ns A B M)
    (hnone : ∀ σ ∈ A, ∀ τ ∈ B, ¬ InConflict ns σ τ) :
    M = A ∪ B := by
  refine Finset.Subset.antisymm ((isMerger_def ns A B M).mp hM).2.1 (fun x hx ↦ ?_)
  rcases Finset.mem_union.mp hx with hxA | hxB
  · exact prop_indep ns hA hB hdisj href hM hxA
      (Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦
        hnone x hxA τ ((mem_conflictSet ns).mp hτ).1 ((mem_conflictSet ns).mp hτ).2)
  · exact prop_indep_right ns hA hB hdisj href hM hxB
      (Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦
        hnone σ ((mem_conflictSet ns).mp hσ).1 x hxB
          (inConflict_symm ns ((mem_conflictSet ns).mp hσ).2))

/-! ### 5. Section 6.3 Structural Properties, Discrepancy, and Sharp Repair -/

/-- If `(σ, τ)` is a conflict and `σ'` acts on an ancestor of `σ.node`, then `(σ', τ)` is also
a conflict (`data-sync.tex:1896-1898`). -/
theorem inConflict_of_isAncEq_left {σ σ' τ : Cmd N F}
    (hanc : ns.IsAncEq σ'.node σ.node) (hconf : InConflict ns σ τ) :
    InConflict ns σ' τ :=
  (inConflict_iff_comparable ns σ' τ).mpr
    (ns.comparable_of_isAncEq_of_comparable hanc ((inConflict_iff_comparable ns σ τ).mp hconf))

private theorem constructor_cluster_adj_inConflict {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) {C : (clusterGraph ns A).ConnectedComponent}
    (hcon : ∀ w ∈ C.supp, w.1.IsConstructor) {a b : ↑A}
    (hb : b ∈ C.supp) (hab : (clusterGraph ns A).Adj a b)
    {τ : Cmd N F} (hτ : τ ∈ B) (hconf : InConflict ns a.1 τ) :
    InConflict ns b.1 τ := by
  rcases (clusterGraph_adj ns a b).mp hab with hex | hex
  · exact prop_orel ns hA hB hdisj href a.2 b.2 hτ hconf hex
  · rcases ExecOrder.same_dir_or_destr ns hex with ⟨hd, _⟩ | ⟨_, _, hp⟩
    · have hc := hcon b hb
      rw [Cmd.isConstructor_def] at hc; rw [Cmd.isDestructor_def] at hd; omega
    · rw [inConflict_iff_comparable] at hconf ⊢
      exact ns.comparable_of_isAncEq_of_comparable (ns.isAncEq_of_parent hp) hconf

/-- Within any constructor cluster `C` of `A`, all commands are in conflict with the exact same
commands of `B`. -/
theorem constructor_cluster_inConflict_iff {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) {C : (clusterGraph ns A).ConnectedComponent}
    (hcon : ∀ w ∈ C.supp, w.1.IsConstructor) {u v : ↑A}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) {τ : Cmd N F} (hτ : τ ∈ B) :
    InConflict ns u.1 τ ↔ InConflict ns v.1 τ := by
  obtain ⟨w⟩ := C.reachable_of_mem_supp hu hv
  have walk_iff : ∀ {a b : ↑A}, (clusterGraph ns A).Walk a b → a ∈ C.supp →
      (InConflict ns a.1 τ ↔ InConflict ns b.1 τ) := by
    intro a b w' ha
    induction w' with
    | nil => exact Iff.rfl
    | @cons a x b hax _ ih =>
      have hx : x ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hax
      exact ⟨fun h ↦ (ih hx).mp
          (constructor_cluster_adj_inConflict ns hA hB hdisj href hcon hx hax hτ h),
        fun h ↦ constructor_cluster_adj_inConflict ns hA hB hdisj href hcon ha hax.symm hτ
          ((ih hx).mpr h)⟩
  exact walk_iff w hu

/-- A conflict `(σ, τ)` is structural if `σ` and `τ` produce different node types. -/
def IsStructuralConflict (σ τ : Cmd N F) : Prop :=
  InConflict ns σ τ ∧ σ.post.type ≠ τ.post.type

theorem isStructuralConflict_def (σ τ : Cmd N F) :
    IsStructuralConflict ns σ τ ↔ InConflict ns σ τ ∧ σ.post.type ≠ τ.post.type := Iff.rfl

/-- A conflict `(σ, τ)` is a content conflict if `σ` and `τ` produce the same node type. -/
def IsContentConflict (σ τ : Cmd N F) : Prop :=
  InConflict ns σ τ ∧ σ.post.type = τ.post.type

theorem isContentConflict_def (σ τ : Cmd N F) :
    IsContentConflict ns σ τ ↔ InConflict ns σ τ ∧ σ.post.type = τ.post.type := Iff.rfl

/-- An edge `{u, v}` in a simple graph `G` is isolated if `u` and `v` are adjacent and have no
other neighbors. -/
def IsIsolatedEdge {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w, (G.Adj u w → w = v) ∧ (G.Adj v w → w = u)

theorem isIsolatedEdge_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    IsIsolatedEdge G u v ↔ G.Adj u v ∧ ∀ w, (G.Adj u w → w = v) ∧ (G.Adj v w → w = u) :=
  Iff.rfl

private def ceParent (i : Fin 3) : Option (Fin 3) := if i = 0 then none else some 0

private theorem ceParent_lt {p c : Fin 3} (h : ceParent c = some p) : p.val < c.val := by
  dsimp [ceParent] at h; split_ifs at h with hc0; cases h
  have : c.val ≠ 0 := fun hv ↦ hc0 (Fin.ext hv); simp only [Fin.val_zero]; omega

private def ceNs : Namespace (Fin 3) where
  parent := ceParent
  wf := Subrelation.wf ceParent_lt (InvImage.wf Fin.val Nat.lt_wfRel.wf)

private def ceΦVal (i : Fin 3) : NodeVal Unit := if i = 0 then .dir else .empty

private def ceΦ : Filesystem ceNs Unit where
  val := ceΦVal
  tree_prop := fun {p c} hpc hc ↦ by
    dsimp [ceNs, ceParent] at hpc; split_ifs at hpc with hc0; cases hpc
    exact absurd (by simp [ceΦVal, hc0]) hc
  finite_support := Set.toFinite _

private def ceσ₀ : Cmd (Fin 3) Unit := ⟨0, .dir, .file ()⟩
private def ceτ₁ : Cmd (Fin 3) Unit := ⟨1, .empty, .file ()⟩
private def ceτ₂ : Cmd (Fin 3) Unit := ⟨2, .empty, .file ()⟩
private def ceA : Finset (Cmd (Fin 3) Unit) := {ceσ₀}
private def ceB : Finset (Cmd (Fin 3) Unit) := {ceτ₁, ceτ₂}

private theorem ceA_seq_can :
    IsCanonicalSeq ceNs [ceσ₀] ∧ ∃ ΨA, applySeq ceNs [ceσ₀] ceΦ = some ΨA := by
  have hσ₀_app : ceσ₀.Applicable ceNs ceΦ := by
    rw [Cmd.applicable_def]; refine ⟨rfl, fun p c hpc hc ↦ ?_⟩
    dsimp [ceNs, ceParent] at hpc; split_ifs at hpc with hc0; cases hpc
    exact hc.elim (fun h ↦ (hc0 h.1).elim) (fun h ↦ absurd (by simp [ceΦ, ceΦVal, hc0]) h.2)
  obtain ⟨ΨA, hΨA⟩ := applyCmd_of_applicable ceNs hσ₀_app
  have hseq : applySeq ceNs [ceσ₀] ceΦ = some ΨA := by rwa [applySeq_singleton]
  refine ⟨(isCanonicalSeq_def ceNs _).mpr ⟨fun ω hω ↦ ?_, by simp,
    (nonBreaking_iff_exists_some ceNs [ceσ₀]).mpr ⟨ceΦ, ΨA, hseq⟩⟩, ΨA, hseq⟩
  rw [List.mem_singleton] at hω; subst hω; rw [Cmd.isNull_def]; exact fun h ↦ by cases h

private theorem ceB_seq_can :
    IsCanonicalSeq ceNs [ceτ₁, ceτ₂] ∧ ∃ ΨB, applySeq ceNs [ceτ₁, ceτ₂] ceΦ = some ΨB := by
  have hτ₁_app : ceτ₁.Applicable ceNs ceΦ := by
    rw [Cmd.applicable_def]; refine ⟨rfl, fun p c hpc hc ↦ ?_⟩
    dsimp [ceNs, ceParent] at hpc; split_ifs at hpc with hc0; cases hpc
    exact if hc1 : c = 1 then Or.inr ⟨by decide, rfl⟩ else
      hc.elim (fun h ↦ (hc1 h.1).elim) (fun h ↦ absurd (by simp [ceΦ, ceΦVal, hc0]) h.2)
  obtain ⟨Φ₁, hΦ₁⟩ := applyCmd_of_applicable ceNs hτ₁_app
  have hτ₂_app : ceτ₂.Applicable ceNs Φ₁ := by
    rw [Cmd.applicable_def]
    have h0 : Φ₁.val 0 = .dir := applyCmd_val_ne ceNs hΦ₁ (by decide)
    refine ⟨applyCmd_val_ne ceNs hΦ₁ (by decide), fun p c hpc _ ↦ ?_⟩
    dsimp [ceNs, ceParent] at hpc; split_ifs at hpc; cases hpc; exact Or.inr ⟨by decide, h0⟩
  obtain ⟨ΨB, hΨB⟩ := applyCmd_of_applicable ceNs hτ₂_app
  have hseq : applySeq ceNs [ceτ₁, ceτ₂] ceΦ = some ΨB := by
    rw [applySeq_two, hΦ₁, Option.bind_some, hΨB]
  refine ⟨(isCanonicalSeq_def ceNs _).mpr ⟨fun ω hω ↦ ?_, by simp [ceτ₁, ceτ₂],
    (nonBreaking_iff_exists_some ceNs [ceτ₁, ceτ₂]).mpr ⟨ceΦ, ΨB, hseq⟩⟩, ΨB, hseq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hω
  rcases hω with rfl | rfl <;> rw [Cmd.isNull_def] <;> exact fun h ↦ by cases h

private theorem ceA_canonical : IsCanonicalSet ceNs ceA := by
  simpa [ceA] using isCanonicalSet_of_isCanonicalSeq ceNs ceA_seq_can.1

private theorem ceB_canonical : IsCanonicalSet ceNs ceB := by
  have heq : [ceτ₁, ceτ₂].toFinset = ceB := by ext x; simp [ceB]
  simpa [heq] using isCanonicalSet_of_isCanonicalSeq ceNs ceB_seq_can.1

private theorem ceAB_disjoint : Disjoint ceA ceB := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
  rw [ceA, Finset.mem_singleton] at hxA; subst hxA
  simp only [ceB, Finset.mem_insert, Finset.mem_singleton] at hxB
  rcases hxB with h | h <;> cases congrArg Cmd.node h

private theorem ceAB_refluent : Refluent ceNs ceA ceB := by
  obtain ⟨hcanA, ΨA, hseqA⟩ := ceA_seq_can
  obtain ⟨hcanB, ΨB, hseqB⟩ := ceB_seq_can
  refine (refluent_def ceNs ceA ceB).mpr ⟨ceΦ, ?_, ?_⟩
  · rw [setApplicable_iff_applySeq ceNs ceA_canonical hcanA (by simp [ceA]) ceΦ, hseqA]; rfl
  · rw [setApplicable_iff_applySeq ceNs ceB_canonical hcanB (by simp [ceB]) ceΦ, hseqB]; rfl

/-- Counterexample refuting the general claim that all content conflicts form isolated edges in
the conflict graph. -/
theorem not_contentConflict_isolated_edge :
    ¬ (∀ (N F : Type) [DecidableEq N] [DecidableEq F] (ns : Namespace N)
      (A B : Finset (Cmd N F)),
      IsCanonicalSet ns A → IsCanonicalSet ns B → Disjoint A B → Refluent ns A B →
      ∀ (σ : ↑A) (τ : ↑B), IsContentConflict ns σ.1 τ.1 →
        IsIsolatedEdge (conflictGraph ns A B) (Sum.inl σ) (Sum.inr τ)) := by
  intro hall
  let σ : ↑ceA := ⟨ceσ₀, Finset.mem_singleton_self ceσ₀⟩
  let τ₁ : ↑ceB := ⟨ceτ₁, Finset.mem_insert_self ceτ₁ {ceτ₂}⟩
  let τ₂ : ↑ceB := ⟨ceτ₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self ceτ₂)⟩
  have hiso := hall (Fin 3) Unit ceNs ceA ceB ceA_canonical ceB_canonical ceAB_disjoint
    ceAB_refluent σ τ₁ ⟨(inConflict_iff_comparable ceNs _ _).mpr
      (Namespace.comparable_def ceNs _ _ |>.mpr (Or.inl (ceNs.isAncEq_of_parent rfl))), rfl⟩
  have hadj2 : (conflictGraph ceNs ceA ceB).Adj (Sum.inl σ) (Sum.inr τ₂) :=
    (conflictGraph_adj_inl_inr ceNs σ τ₂).mpr ((inConflict_iff_comparable ceNs _ _).mpr
      (Namespace.comparable_def ceNs _ _ |>.mpr (Or.inl (ceNs.isAncEq_of_parent rfl))))
  cases congrArg (Cmd.node ∘ Subtype.val) (Sum.inr.inj ((hiso.2 (Sum.inr τ₂)).1 hadj2))

/-- Non-vacuity witness for the standing hypotheses (`IsCanonicalSet ns A`, `IsCanonicalSet ns B`,
`Disjoint A B`, `Refluent ns A B`) with non-empty `A`, `B` and at least one conflict. -/
theorem standing_hypotheses_inhabited :
    ∃ (N F : Type) (ns : Namespace N) (A B : Finset (Cmd N F)),
      IsCanonicalSet ns A ∧ IsCanonicalSet ns B ∧ Disjoint A B ∧ Refluent ns A B ∧
      A.Nonempty ∧ B.Nonempty ∧ ∃ σ ∈ A, ∃ τ ∈ B, InConflict ns σ τ :=
  ⟨Fin 3, Unit, ceNs, ceA, ceB, ceA_canonical, ceB_canonical,
    ceAB_disjoint, ceAB_refluent, ⟨ceσ₀, Finset.mem_singleton_self _⟩,
    ⟨ceτ₁, Finset.mem_insert_self _ _⟩, ceσ₀, Finset.mem_singleton_self _, ceτ₁,
    Finset.mem_insert_self _ _, (inConflict_iff_comparable ceNs _ _).mpr
      (Namespace.comparable_def ceNs _ _ |>.mpr (Or.inl (ceNs.isAncEq_of_parent rfl)))⟩

private theorem sameNode_contentConflict_no_other {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) {σ : ↑A} {τ : ↑B} (hnode : σ.1.node = τ.1.node)
    (hσ_file : σ.1.post.type = .file) (hτ_file : τ.1.post.type = .file)
    {τ' : ↑B} (hconf : InConflict ns σ.1 τ'.1) :
    τ' = τ := by
  by_contra hne
  classical
  obtain ⟨hBnn, hBinj, hBconn⟩ := (isCanonicalSet_def ns B).mp hB
  rw [execConnected_def] at hBconn
  have hnode_ne : τ'.1.node ≠ σ.1.node := fun h ↦
    hne (Subtype.ext (hBinj τ'.1 τ'.2 τ.1 τ.2 (h.trans hnode)))
  obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
  obtain ⟨ΨA, hΨA⟩ := (setApplicable_iff_exists ns A Φ).mp hΦA
  obtain ⟨ΨB, hΨB⟩ := (setApplicable_iff_exists ns B Φ).mp hΦB
  obtain ⟨hA_vals, hA_unchanged⟩ := applySet_node_val ns hA hΨA
  obtain ⟨hB_vals, hB_unchanged⟩ := applySet_node_val ns hB hΨB
  have hmem_diff : ∀ {X : Finset (Cmd N F)} {ΨX : Filesystem ns F} {k : N},
      (∀ k, (∀ ω ∈ X, ω.node ≠ k) → ΨX.val k = Φ.val k) →
      ΨX.val k ≠ Φ.val k → ∃ ω ∈ X, ω.node = k := fun {X ΨX k} hunch hne' ↦
    by_contra fun hno ↦ hne' (hunch k fun ω hω heq ↦ hno ⟨ω, hω, heq⟩)
  have hdisj_cmd : ∀ {k : N}, ΨA.val k = ΨB.val k →
      (∃ ωA ∈ A, ωA.node = k) → (∃ ωB ∈ B, ωB.node = k) → False := by
    rintro k hΨ ⟨ωA, hωA, rfl⟩ ⟨ωB, hωB, hωB_node⟩
    obtain ⟨hA1, hA2⟩ := hA_vals ωA hωA; obtain ⟨hB1, hB2⟩ := hB_vals ωB hωB
    exact Finset.disjoint_left.mp hdisj hωA ((cmd_ext hωB_node.symm
      (by rw [← hA1, ← hωB_node, hB1]) (by rw [← hA2, hΨ, ← hωB_node, hB2])) ▸ hωB)
  have hne_dir : ∀ {v : NodeVal F}, v.type = .file → v ≠ .dir := fun hv h ↦ by
    rw [h, NodeVal.type_dir] at hv; cases hv
  have hne_emp : ∀ {v : NodeVal F}, v.type = .file → v ≠ .empty := fun hv h ↦ by
    rw [h, NodeVal.type_empty] at hv; cases hv
  rcases (Namespace.comparable_def ns _ _).mp
      ((inConflict_iff_comparable ns σ.1 τ'.1).mp hconf) with hle | hge
  · obtain ⟨c, hpc, hcτ'⟩ := ns.isAnc_iff_exists_parent_top.mp
      ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hle, hnode_ne.symm⟩)
    have hΨAc : ΨA.val c = .empty := ΨA.val_eq_empty_of_isAnc_of_ne_dir
      (ns.isAnc_of_parent hpc) (by rw [(hA_vals σ.1 σ.2).2]; exact hne_dir hσ_file)
    have hΨBc : ΨB.val c = .empty := ΨB.val_eq_empty_of_isAnc_of_ne_dir
      (ns.isAnc_of_parent hpc) (by rw [hnode, (hB_vals τ.1 τ.2).2]; exact hne_dir hτ_file)
    obtain ⟨ωB, hωB, hωB_node⟩ : ∃ ωB ∈ B, ωB.node = c :=
      if hceq : c = τ'.1.node then ⟨τ'.1, τ'.2, hceq.symm⟩
      else chainConnected_between ns
        (hBconn τ.2 τ'.2 ((Namespace.comparable_def ns _ _).mpr (Or.inl (hnode ▸ hle))))
        (hnode ▸ ns.isAnc_of_parent hpc) ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hcτ', hceq⟩)
    obtain ⟨hωB_pre, hωB_post⟩ := hB_vals ωB hωB
    have hΦc_ne : Φ.val c ≠ .empty := fun hemp ↦ hBnn ωB hωB ((Cmd.isNull_def ωB).mpr
      (by rw [← hωB_pre, ← hωB_post, hωB_node, hemp, hΨBc]))
    exact hdisj_cmd (hΨAc.trans hΨBc.symm)
      (hmem_diff hA_unchanged (by rw [hΨAc]; exact hΦc_ne.symm)) ⟨ωB, hωB, hωB_node⟩
  · obtain ⟨p, hτ'p, hpσ⟩ := ns.isAnc_iff_exists_parent_bot.mp
      ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hge, hnode_ne⟩)
    have hΨAp : ΨA.val p = .dir :=
      ΨA.tree_prop hpσ (by rw [(hA_vals σ.1 σ.2).2]; exact hne_emp hσ_file)
    have hΨBp : ΨB.val p = .dir :=
      ΨB.tree_prop hpσ (by rw [hnode, (hB_vals τ.1 τ.2).2]; exact hne_emp hτ_file)
    by_cases hΦp : Φ.val p = .dir
    · obtain ⟨ωB, hωB, hωB_node⟩ : ∃ ωB ∈ B, ωB.node = p :=
        if hpeq : τ'.1.node = p then ⟨τ'.1, τ'.2, hpeq⟩
        else chainConnected_between ns
          (hBconn τ'.2 τ.2 ((Namespace.comparable_def ns _ _).mpr (Or.inl (hnode ▸ hge))))
          ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hτ'p, hpeq⟩) (hnode ▸ ns.isAnc_of_parent hpσ)
      obtain ⟨hωB_pre, hωB_post⟩ := hB_vals ωB hωB
      exact hBnn ωB hωB ((Cmd.isNull_def ωB).mpr
        (by rw [← hωB_pre, ← hωB_post, hωB_node, hΦp, hΨBp]))
    · exact hdisj_cmd (hΨAp.trans hΨBp.symm)
        (hmem_diff hA_unchanged (by rw [hΨAp]; exact Ne.symm hΦp))
        (hmem_diff hB_unchanged (by rw [hΨBp]; exact Ne.symm hΦp))

/-- Sharp repair: a same-node content conflict (`σ.node = τ.node` and
`σ.post.type = τ.post.type`) between disjoint refluent canonical sets `A, B` must produce files
on both sides and forms an isolated edge in the conflict graph. -/
theorem sameNode_contentConflict_isolated_edge {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) {σ : ↑A} {τ : ↑B}
    (hnode : σ.1.node = τ.1.node) (htype : σ.1.post.type = τ.1.post.type) :
    IsIsolatedEdge (conflictGraph ns A B) (Sum.inl σ) (Sum.inr τ) ∧
      σ.1.post.type = .file ∧ τ.1.post.type = .file := by
  obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
  obtain ⟨ΨA, hΨA⟩ := (setApplicable_iff_exists ns A Φ).mp hΦA
  obtain ⟨ΨB, hΨB⟩ := (setApplicable_iff_exists ns B Φ).mp hΦB
  have hpre_eq : σ.1.pre = τ.1.pre := by
    rw [← ((applySet_node_val ns hA hΨA).1 σ.1 σ.2).1, hnode,
      ((applySet_node_val ns hB hΨB).1 τ.1 τ.2).1]
  have hσ_file : σ.1.post.type = .file := by
    cases hσp : σ.1.post with
    | file _ => simp [NodeVal.type_file]
    | empty =>
      have hτp : τ.1.post = .empty := by cases h' : τ.1.post <;> simp [hσp, h'] at htype ⊢
      exact absurd (cmd_ext hnode hpre_eq (hσp.trans hτp.symm) ▸ τ.2)
        (Finset.disjoint_left.mp hdisj σ.2)
    | dir =>
      have hτp : τ.1.post = .dir := by cases h' : τ.1.post <;> simp [hσp, h'] at htype ⊢
      exact absurd (cmd_ext hnode hpre_eq (hσp.trans hτp.symm) ▸ τ.2)
        (Finset.disjoint_left.mp hdisj σ.2)
  have hτ_file : τ.1.post.type = .file := htype.symm.trans hσ_file
  refine ⟨⟨(inConflict_iff_comparable ns _ _).mpr (hnode ▸ ns.comparable_refl _),
    fun w ↦ ⟨?_, ?_⟩⟩, hσ_file, hτ_file⟩
  · intro hadj; cases w with
    | inl σ' => exact ((conflictGraph_adj_inl_inl ns σ σ') hadj).elim
    | inr τ' => exact congrArg Sum.inr (sameNode_contentConflict_no_other ns hA hB hdisj href
        hnode hσ_file hτ_file ((conflictGraph_adj_inl_inr ns σ τ').mp hadj))
  · intro hadj; cases w with
    | inl σ' => exact congrArg Sum.inl (sameNode_contentConflict_no_other ns hB hA hdisj.symm
        href.symm hnode.symm hτ_file hσ_file (inConflict_symm ns
          ((conflictGraph_adj_inr_inl ns τ σ').mp hadj)))
    | inr τ' => exact ((conflictGraph_adj_inr_inr ns τ τ') hadj).elim

/-- Sharp repair (editor/file-to-file case): any conflict between two file-to-file commands
`σ ∈ A` and `τ ∈ B` (`σ.pre.type = .file`, `τ.pre.type = .file`) necessarily acts on the same
node and forms an isolated edge in the conflict graph. -/
theorem fileToFile_contentConflict_isolated_edge {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hdisj : Disjoint A B)
    (href : Refluent ns A B) {σ : ↑A} {τ : ↑B}
    (hconf : InConflict ns σ.1 τ.1) (hσ_pre : σ.1.pre.type = .file)
    (hτ_pre : τ.1.pre.type = .file) (htype : σ.1.post.type = τ.1.post.type) :
    σ.1.node = τ.1.node ∧
      IsIsolatedEdge (conflictGraph ns A B) (Sum.inl σ) (Sum.inr τ) := by
  obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
  obtain ⟨ΨA, hΨA⟩ := (setApplicable_iff_exists ns A Φ).mp hΦA
  obtain ⟨ΨB, hΨB⟩ := (setApplicable_iff_exists ns B Φ).mp hΦB
  have hΦσ : Φ.val σ.1.node ≠ .dir := by
    rw [((applySet_node_val ns hA hΨA).1 σ.1 σ.2).1]
    intro hdir; rw [hdir, NodeVal.type_dir] at hσ_pre; cases hσ_pre
  have hΦτ : Φ.val τ.1.node ≠ .dir := by
    rw [((applySet_node_val ns hB hΨB).1 τ.1 τ.2).1]
    intro hdir; rw [hdir, NodeVal.type_dir] at hτ_pre; cases hτ_pre
  have hΦσ_ne : Φ.val σ.1.node ≠ .empty := by
    rw [((applySet_node_val ns hA hΨA).1 σ.1 σ.2).1]
    intro hemp; rw [hemp, NodeVal.type_empty] at hσ_pre; cases hσ_pre
  have hΦτ_ne : Φ.val τ.1.node ≠ .empty := by
    rw [((applySet_node_val ns hB hΨB).1 τ.1 τ.2).1]
    intro hemp; rw [hemp, NodeVal.type_empty] at hτ_pre; cases hτ_pre
  have hnode : σ.1.node = τ.1.node := by
    rcases (Namespace.comparable_def ns _ _).mp
        ((inConflict_iff_comparable ns σ.1 τ.1).mp hconf) with hle | hge
    · by_contra hne
      exact hΦσ (Φ.val_eq_dir_of_isAnc
        ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hle, hne⟩) hΦτ_ne)
    · by_contra hne
      exact hΦτ (Φ.val_eq_dir_of_isAnc
        ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hge, Ne.symm hne⟩) hΦσ_ne)
  exact ⟨hnode, (sameNode_contentConflict_isolated_edge ns hA hB hdisj href hnode htype).1⟩

end

end Papers.arxiv_2210_04565
