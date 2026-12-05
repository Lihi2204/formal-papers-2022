module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "Heuristic computation of
   exact treewidth", arXiv:2202.07793, https://arxiv.org/abs/2202.07793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Papers.arxiv_2202_07793.TreeSeparation

import PaperLib.Combinatorics.GraphMinor.CliqueSum
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Minimal Triangulations, Parra–Scheffler, and Potential Maximal Cliques (`arXiv:2202.07793`)

This module proves the minimal-triangulation, junction-tree, Parra–Scheffler, and potential
maximal clique (PMC) structural theorems used across Sections 1–4 of Hisao Tamaki, *Heuristic
computation of exact treewidth* (`arXiv:2202.07793`):

## Main definitions

* `cliqueUnionGraph`: gluing two simple graphs on covering vertex subsets `A, B` along a common
  clique overlap `A ∩ B`, isomorphic to `SimpleGraph.cliqueSum`.

## Main results

* **Optimal minimal triangulations and Bouchitté–Todinca optimality** (`main.tex:164-166, 330-347`):
  `exists_isMinimalTriangulation_le`, `exists_isMinimalTriangulation_treewidth_eq`,
  `admitsTreeDecompositionOfWidthLe_potentialMaximalCliques`,
  `treewidthWRT_potentialMaximalCliques_eq`, and
  `treewidth_le_iff_treewidthWRT_potentialMaximalCliquesLe`.
* **Parra–Scheffler theorem & junction-tree adhesion minimality**:
  `isComponentOf_iff_of_isMinimalTriangulation_isClique`,
  `openNeighborSet_eq_of_isMinimalTriangulation_isClique`,
  `isMinimalSep_of_isMinimalTriangulation`, and `isMinimalSep_adhesion_of_isJunctionTree`.
* **PMC structural characterization**: `IsPotentialMaximalClique.not_exists_fullComponent`,
  `IsPotentialMaximalClique.isMinimalSep_openNeighborSet`, `IsPotentialMaximalClique.cliquish`,
  `IsPotentialMaximalClique.not_ssubset`, and
  `admitsTreeDecompositionOfWidthLe_iff_exists_isMinimalTriangulation`.
-/

public section

namespace Papers.arxiv_2202_07793

open SimpleGraph

/-! ### 1. Clique-Union Gluing Helper -/

section CliqueUnion

variable {V : Type*}

/-- Gluing two simple graphs `G₁` on `A` and `G₂` on `B` whose overlap `A ∩ B` is a clique in both
yields a simple graph on `V` when `A ∪ B = Set.univ`. -/
def cliqueUnionGraph {A B : Set V} (G₁ : SimpleGraph A) (G₂ : SimpleGraph B) :
    SimpleGraph V where
  Adj x y :=
    (∃ (hx : x ∈ A) (hy : y ∈ A), G₁.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (∃ (hx : x ∈ B) (hy : y ∈ B), G₂.Adj ⟨x, hx⟩ ⟨y, hy⟩)
  symm := ⟨fun _ _ h ↦ h.elim
    (fun ⟨hx, hy, hadj⟩ ↦ Or.inl ⟨hy, hx, hadj.symm⟩)
    (fun ⟨hx, hy, hadj⟩ ↦ Or.inr ⟨hy, hx, hadj.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim
    (fun ⟨_, _, hadj⟩ ↦ hadj.ne rfl)
    (fun ⟨_, _, hadj⟩ ↦ hadj.ne rfl)⟩

/-- Adjacency characterization for `cliqueUnionGraph`. -/
theorem cliqueUnionGraph_adj_iff {A B : Set V} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    {x y : V} :
    (cliqueUnionGraph G₁ G₂).Adj x y ↔
      (∃ (hx : x ∈ A) (hy : y ∈ A), G₁.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (∃ (hx : x ∈ B) (hy : y ∈ B), G₂.Adj ⟨x, hx⟩ ⟨y, hy⟩) := Iff.rfl

/-- Restricting `cliqueUnionGraph G₁ G₂` to `A` recovers `G₁` when `A ∩ B` is a clique in `G₁`. -/
theorem cliqueUnionGraph_induce_left {A B : Set V} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (hcl₁ : G₁.IsClique {x : A | x.1 ∈ B}) :
    (cliqueUnionGraph G₁ G₂).induce A = G₁ := by
  ext x y
  constructor
  · rintro (⟨_, _, h⟩ | ⟨hxB, hyB, h⟩)
    · exact h
    · exact hcl₁ hxB hyB fun heq ↦ h.ne (Subtype.ext (congrArg (Subtype.val : A → V) heq))
  · intro h
    exact Or.inl ⟨x.2, y.2, h⟩

/-- Restricting `cliqueUnionGraph G₁ G₂` to `B` recovers `G₂` when `A ∩ B` is a clique in `G₂`. -/
theorem cliqueUnionGraph_induce_right {A B : Set V} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (hcl₂ : G₂.IsClique {y : B | y.1 ∈ A}) :
    (cliqueUnionGraph G₁ G₂).induce B = G₂ := by
  ext x y
  constructor
  · rintro (⟨hxA, hyA, h⟩ | ⟨_, _, h⟩)
    · exact hcl₂ hxA hyA fun heq ↦ h.ne (Subtype.ext (congrArg (Subtype.val : B → V) heq))
    · exact h
  · intro h
    exact Or.inr ⟨x.2, y.2, h⟩

/-- No edge of `cliqueUnionGraph G₁ G₂` crosses between `A \ B` and `B \ A`. -/
theorem cliqueUnionGraph_not_adj_across {A B : Set V} {G₁ : SimpleGraph A}
    {G₂ : SimpleGraph B} {x y : V} (hx : x ∈ A \ B) (hy : y ∈ B \ A) :
    ¬ (cliqueUnionGraph G₁ G₂).Adj x y := by
  rintro (⟨_, hyA, _⟩ | ⟨hxB, _, _⟩)
  · exact hy.2 hyA
  · exact hx.2 hxB

/-- Canonical isomorphism between `cliqueSum` of `G₁` and `G₂` along `A ∩ B` and
`cliqueUnionGraph G₁ G₂`. -/
private noncomputable def isoCliqueSumOfCliqueUnion {A B : Set V}
    (G₁ : SimpleGraph A) (G₂ : SimpleGraph B)
    (hcov : A ∪ B = Set.univ)
    (hcl₁ : G₁.IsClique {x : A | x.1 ∈ B})
    (hcl₂ : G₂.IsClique {y : B | y.1 ∈ A}) :
    let g₁ : Copy (completeGraph (A ∩ B : Set V)) G₁ :=
      { toHom :=
          { toFun := fun s ↦ ⟨s.1, s.2.1⟩
            map_rel' := fun {a b} hab ↦ hcl₁ a.2.2 b.2.2 fun heq ↦
              hab (Subtype.ext (congrArg (Subtype.val : A → V) heq)) }
        injective' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : A → V) h) }
    let g₂ : Copy (completeGraph (A ∩ B : Set V)) G₂ :=
      { toHom :=
          { toFun := fun s ↦ ⟨s.1, s.2.2⟩
            map_rel' := fun {a b} hab ↦ hcl₂ a.2.1 b.2.1 fun heq ↦
              hab (Subtype.ext (congrArg (Subtype.val : B → V) heq)) }
        injective' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → V) h) }
    SimpleGraph.cliqueSum g₁ g₂ ≃g cliqueUnionGraph G₁ G₂ := by
  classical
  intro g₁ g₂
  let toV : Quotient (amalgSetoid g₁ g₂) → V :=
    Quotient.lift (Sum.elim Subtype.val Subtype.val) fun p q hpq ↦ by
      rcases (amalgSetoid_rel_iff_of_injective g₁.injective g₂.injective).mp hpq with
        rfl | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
      · rfl
      · rfl
      · rfl
  let fromV : V → Quotient (amalgSetoid g₁ g₂) := fun v ↦
    if hv : v ∈ A then amalgInl g₁ g₂ ⟨v, hv⟩
    else amalgInr g₁ g₂ ⟨v, (Set.mem_union v A B |>.mp (hcov ▸ Set.mem_univ v)).resolve_left hv⟩
  have hto_inl : ∀ x : A, toV (amalgInl g₁ g₂ x) = x.1 := fun _ ↦ by rw [amalgInl_def]; rfl
  have hto_inr : ∀ y : B, toV (amalgInr g₁ g₂ y) = y.1 := fun _ ↦ by rw [amalgInr_def]; rfl
  have hleft : Function.LeftInverse fromV toV := by
    intro q
    rcases exists_amalgInl_or_amalgInr q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp only [hto_inl, fromV, x.2, ↓reduceDIte]
    · simp only [hto_inr, fromV]
      split_ifs with hyA
      · exact amalgInl_apply_f₁_eq_amalgInr g₁ g₂ ⟨y.1, hyA, y.2⟩
      · rfl
  have hright : Function.RightInverse fromV toV := by
    intro v
    dsimp only [fromV]
    split_ifs with hvA
    · exact hto_inl ⟨v, hvA⟩
    · exact hto_inr _
  let eqv : Quotient (amalgSetoid g₁ g₂) ≃ V :=
    { toFun := toV, invFun := fromV, left_inv := hleft, right_inv := hright }
  refine { toEquiv := eqv, map_rel_iff' := fun {q₁ q₂} ↦ ?_ }
  change (cliqueUnionGraph G₁ G₂).Adj (toV q₁) (toV q₂) ↔ (SimpleGraph.cliqueSum g₁ g₂).Adj q₁ q₂
  constructor
  · rintro (⟨h1A, h2A, hadj⟩ | ⟨h1B, h2B, hadj⟩)
    · have hq1 : q₁ = amalgInl g₁ g₂ ⟨toV q₁, h1A⟩ :=
        eqv.injective (by simp [eqv, hto_inl])
      have hq2 : q₂ = amalgInl g₁ g₂ ⟨toV q₂, h2A⟩ :=
        eqv.injective (by simp [eqv, hto_inl])
      rw [hq1, hq2]
      exact hSum_adj_iff.mpr (Or.inl ⟨_, _, hadj, rfl, rfl⟩)
    · have hq1 : q₁ = amalgInr g₁ g₂ ⟨toV q₁, h1B⟩ :=
        eqv.injective (by simp [eqv, hto_inr])
      have hq2 : q₂ = amalgInr g₁ g₂ ⟨toV q₂, h2B⟩ :=
        eqv.injective (by simp [eqv, hto_inr])
      rw [hq1, hq2]
      exact hSum_adj_iff.mpr (Or.inr ⟨_, _, hadj, rfl, rfl⟩)
  · intro hadj
    rcases hSum_adj_iff.mp hadj with ⟨x₁, x₂, hx, rfl, rfl⟩ | ⟨y₁, y₂, hy, rfl, rfl⟩
    · rw [hto_inl, hto_inl]; exact Or.inl ⟨x₁.2, x₂.2, hx⟩
    · rw [hto_inr, hto_inr]; exact Or.inr ⟨y₁.2, y₂.2, hy⟩

/-- Chordality of `cliqueUnionGraph G₁ G₂`. -/
theorem isChordal_cliqueUnionGraph {A B : Set V} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (hcov : A ∪ B = Set.univ) (h₁ : G₁.IsChordal) (h₂ : G₂.IsChordal)
    (hcl₁ : G₁.IsClique {x : A | x.1 ∈ B}) (hcl₂ : G₂.IsClique {y : B | y.1 ∈ A}) :
    (cliqueUnionGraph G₁ G₂).IsChordal := by
  let e := isoCliqueSumOfCliqueUnion G₁ G₂ hcov hcl₁ hcl₂
  exact e.isChordal_iff.mp (IsChordal.cliqueSum h₁ h₂ _ _)

/-- Treewidth formula for `cliqueUnionGraph G₁ G₂` on finite vertex types. -/
theorem treewidth_cliqueUnionGraph [Finite V] {A B : Set V}
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (hcov : A ∪ B = Set.univ)
    (hcl₁ : G₁.IsClique {x : A | x.1 ∈ B}) (hcl₂ : G₂.IsClique {y : B | y.1 ∈ A}) :
    (cliqueUnionGraph G₁ G₂).treewidth = max G₁.treewidth G₂.treewidth := by
  let e := isoCliqueSumOfCliqueUnion G₁ G₂ hcov hcl₁ hcl₂
  have : Finite (Quotient (amalgSetoid _ _)) := e.symm.toEquiv.finite_iff.mp inferInstance
  rw [← e.treewidth_eq]
  exact treewidth_cliqueSum _ _

/-- Every clique of `cliqueUnionGraph G₁ G₂` lies inside `A` or inside `B`. -/
theorem isClique_subset_left_or_right_cliqueUnionGraph {A B : Set V}
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} {K : Set V}
    (hcov : A ∪ B = Set.univ) (hK : (cliqueUnionGraph G₁ G₂).IsClique K) :
    K ⊆ A ∨ K ⊆ B := by
  by_contra h
  obtain ⟨hnA, hnB⟩ := not_or.mp h
  obtain ⟨x, hxK, hxA⟩ := Set.not_subset.mp hnA
  obtain ⟨y, hyK, hyB⟩ := Set.not_subset.mp hnB
  have hxB : x ∈ B := (Set.mem_union x A B |>.mp (hcov ▸ Set.mem_univ x)).resolve_left hxA
  have hyA : y ∈ A := (Set.mem_union y A B |>.mp (hcov ▸ Set.mem_univ y)).resolve_right hyB
  have hne : x ≠ y := fun heq ↦ hxA (heq ▸ hyA)
  exact cliqueUnionGraph_not_adj_across ⟨hyA, hyB⟩ ⟨hxB, hxA⟩ (hK hyK hxK hne.symm)

end CliqueUnion

/-! ### 2. Minimal Triangulations and Bouchitté–Todinca Optimality -/

section MinimalTriangulationAndBT

variable {V I : Type*}

/-- Every triangulation `H` of a finite graph `G` contains a minimal triangulation `M ≤ H`. -/
theorem exists_isMinimalTriangulation_le [Finite V] {G H : SimpleGraph V}
    (hH : IsTriangulation G H) :
    ∃ M : SimpleGraph V, IsMinimalTriangulation G M ∧ M ≤ H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let adjCard : SimpleGraph V → ℕ := fun M ↦
    (Finset.univ.filter fun p : V × V ↦ M.Adj p.1 p.2).card
  let P : ℕ → Prop := fun n ↦ ∃ M : SimpleGraph V, IsTriangulation G M ∧ M ≤ H ∧ adjCard M = n
  have hPne : ∃ n, P n := ⟨adjCard H, H, hH, le_rfl, rfl⟩
  let n₀ := Nat.find hPne
  obtain ⟨M, hMtri, hMle, hMcard⟩ := Nat.find_spec hPne
  refine ⟨M, isMinimalTriangulation_iff.mpr ⟨hMtri, fun M' hM'tri hM'le ↦ ?_⟩, hMle⟩
  have hsub : (Finset.univ.filter fun p : V × V ↦ M'.Adj p.1 p.2) ⊆
      (Finset.univ.filter fun p : V × V ↦ M.Adj p.1 p.2) := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'le (Finset.mem_filter.mp hp).2⟩
  have hcard_ge : n₀ ≤ adjCard M' :=
    Nat.find_min' hPne ⟨M', hM'tri, hM'le.trans hMle, rfl⟩
  have hcard_eq : adjCard M' = adjCard M :=
    le_antisymm (Finset.card_le_card hsub) (hMcard ▸ hcard_ge)
  have heq_set : (Finset.univ.filter fun p : V × V ↦ M'.Adj p.1 p.2) =
      (Finset.univ.filter fun p : V × V ↦ M.Adj p.1 p.2) :=
    Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  ext u v
  constructor
  · intro huv
    have hmem : (u, v) ∈ Finset.univ.filter fun p : V × V ↦ M'.Adj p.1 p.2 :=
      heq_set.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    exact (Finset.mem_filter.mp hmem).2
  · exact fun huv ↦ hM'le huv

/-- Every finite graph `G` admits a minimal triangulation `H` with `H.treewidth = G.treewidth`
(Section 2, `main.tex:330-332`). -/
theorem exists_isMinimalTriangulation_treewidth_eq [Finite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ H.treewidth = G.treewidth := by
  obtain ⟨H₀, hGH₀, hH₀ch, hH₀cl⟩ :=
    treewidth_le_iff_exists_isChordal_supergraph.mp (le_refl G.treewidth)
  obtain ⟨H, hHmin, hHH₀⟩ :=
    exists_isMinimalTriangulation_le (isTriangulation_iff.mpr ⟨hH₀ch, hGH₀⟩)
  have hle₁ : G.treewidth ≤ H.treewidth := (IsMinor.of_le hHmin.le).treewidth_le
  have hle₂ : H.treewidth ≤ H₀.treewidth := (IsMinor.of_le hHH₀).treewidth_le
  have hle₃ : H₀.treewidth ≤ G.treewidth := by
    rw [hH₀ch.treewidth_eq_cliqueNum_sub_one]
    omega
  exact ⟨H, hHmin, le_antisymm (hle₂.trans hle₃) hle₁⟩

/-- Every finite graph `G` admits an optimal tree-decomposition whose bags all belong to `Π(G)`
(Section 1 & 2, `main.tex:164-166, 332-333`). -/
theorem admitsTreeDecompositionOfWidthLe_potentialMaximalCliques [Finite V] (G : SimpleGraph V) :
    AdmitsTreeDecompositionOfWidthLe G (potentialMaximalCliques G) G.treewidth := by
  classical
  obtain ⟨H, hHmin, hHtw⟩ := exists_isMinimalTriangulation_treewidth_eq G
  obtain ⟨n, T, bag, hJT⟩ := hHmin.isChordal.exists_isJunctionTree
  have hHhas : H.HasTreewidthLe G.treewidth := treewidth_le_iff.mp hHtw.le
  refine admitsTreeDecompositionOfWidthLe_iff.mpr
    ⟨n, T, bag, ⟨hJT.isTreeDecomposition.anti hHmin.le, fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · refine ⟨Set.toFinite _, ?_⟩
    have hcl : H.IsClique ((Set.toFinite (bag t)).toFinset : Set V) := by
      simpa [Set.Finite.coe_toFinset] using hJT.bag_isClique t
    have hcard := hHhas.card_le_of_isClique hcl
    rwa [Set.ncard_eq_toFinset_card (bag t) (Set.toFinite _)]
  · exact mem_potentialMaximalCliques_iff.mpr
      (isPotentialMaximalClique_iff.mpr ⟨H, hHmin, hJT.bag_maximal_isClique t⟩)

/-- `tw_{Π(G)}(G) = tw(G)` for every finite graph `G` (Section 1 & 2,
`main.tex:164-166, 332-333`). -/
theorem treewidthWRT_potentialMaximalCliques_eq [Finite V] (G : SimpleGraph V) :
    treewidthWRT G (potentialMaximalCliques G) = G.treewidth :=
  le_antisymm
    (treewidthWRT_le_coe_iff.mpr (admitsTreeDecompositionOfWidthLe_potentialMaximalCliques G))
    (coe_treewidth_le_treewidthWRT G (potentialMaximalCliques G))

/-- For every finite graph `G` and `k : ℕ`, `tw(G) ≤ k` iff `Π_{k+1}(G)` admits a
tree-decomposition of width at most `k` (Section 2, `main.tex:345-347`). -/
theorem treewidth_le_iff_treewidthWRT_potentialMaximalCliquesLe [Finite V] (G : SimpleGraph V)
    (k : ℕ) :
    G.treewidth ≤ k ↔ treewidthWRT G (potentialMaximalCliquesLe G (k + 1)) ≤ k := by
  rw [treewidthWRT_le_coe_iff]
  constructor
  · intro hk
    obtain ⟨n, T, bag, ⟨hTD, hbags⟩, hPMC⟩ := admitsTreeDecompositionOfWidthLe_iff.mp
      ((admitsTreeDecompositionOfWidthLe_potentialMaximalCliques G).mono hk)
    exact admitsTreeDecompositionOfWidthLe_iff.mpr
      ⟨n, T, bag, ⟨hTD, hbags⟩, fun t ↦ mem_potentialMaximalCliquesLe_iff.mpr
        ⟨mem_potentialMaximalCliques_iff.mp (hPMC t), (hbags t).1, (hbags t).2⟩⟩
  · intro hadm
    exact treewidth_le_iff.mpr hadm.hasTreewidthLe

end MinimalTriangulationAndBT

/-! ### 3. Parra–Scheffler Theorem and Junction-Tree Adhesion Minimality -/

section ParraScheffler

variable {V I : Type*}

private lemma exists_adj_across_partition_of_connected {H : SimpleGraph V} {C C₁ : Set V}
    (hconn : (H.induce C).Connected) (hsub : C₁ ⊆ C) (h1 : C₁.Nonempty)
    (h2 : (C \ C₁).Nonempty) :
    ∃ x ∈ C₁, ∃ y ∈ C \ C₁, H.Adj x y := by
  obtain ⟨x₀, hx₀⟩ := h1
  obtain ⟨y₀, hy₀⟩ := h2
  obtain ⟨p⟩ := hconn.preconnected ⟨x₀, hsub hx₀⟩ ⟨y₀, hy₀.1⟩
  have hstep : ∀ {a b : C} (q : (H.induce C).Walk a b), a.1 ∈ C₁ → b.1 ∉ C₁ →
      ∃ x ∈ C₁, ∃ y ∈ C \ C₁, H.Adj x y := by
    intro a b q ha hb
    induction q with
    | nil => exact (hb ha).elim
    | @cons u v _ huv _ ih =>
      classical
      by_cases hv : v.1 ∈ C₁
      · exact ih hv hb
      · exact ⟨u.1, ha, v.1, ⟨v.2, hv⟩, huv⟩
  exact hstep p hx₀ hy₀.2

/-- **Parra–Scheffler component theorem**: if `H` is a minimal triangulation of `G` and `S` is any
clique of `H`, then every connected component `C` of `H \ S` is also a connected component of
`G \ S`. -/
theorem isComponentOf_of_isMinimalTriangulation_isClique {G H : SimpleGraph V} {S C : Set V}
    (hH : IsMinimalTriangulation G H) (hS : H.IsClique S) (hC : IsComponentOf H Sᶜ C) :
    IsComponentOf G Sᶜ C := by
  classical
  refine isComponentOf_iff.mpr ⟨hC.subset, ?_, fun x hx y hy hxy ↦ hC.not_adj hx hy (hH.le hxy)⟩
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  let C₁ : Set V := componentOf G C x₀ hx₀
  have hC₁ : IsComponentOf G C C₁ := isComponentOf_componentOf G C hx₀
  have hC₁eq : C₁ = C := by
    by_contra hne
    have hdiff : (C \ C₁).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hne (Set.Subset.antisymm hC₁.subset hempty)
    let A : Set V := C₁ ∪ S
    let B : Set V := C₁ᶜ
    have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun v ↦
      if hv : v ∈ C₁ then Or.inl (Or.inl hv) else Or.inr hv
    have hdisj_C₁S : Disjoint C₁ S :=
      Set.disjoint_left.mpr fun z hzC₁ hzS ↦ hC.subset (hC₁.subset hzC₁) hzS
    have hcl₁ : (H.induce A).IsClique {z : A | z.1 ∈ B} := fun a ha b hb hne' ↦ by
      have haS : a.1 ∈ S := a.2.resolve_left ha
      have hbS : b.1 ∈ S := b.2.resolve_left hb
      exact hS haS hbS (Subtype.coe_ne_coe.mpr hne')
    have hcl₂ : (H.induce B).IsClique {z : B | z.1 ∈ A} := fun a ha b hb hne' ↦ by
      have haS : a.1 ∈ S := ha.resolve_left a.2
      have hbS : b.1 ∈ S := hb.resolve_left b.2
      exact hS haS hbS (Subtype.coe_ne_coe.mpr hne')
    let M : SimpleGraph V := cliqueUnionGraph (H.induce A) (H.induce B)
    have hMle : M ≤ H := fun _ _ h ↦ h.elim (fun ⟨_, _, hadj⟩ ↦ hadj) (fun ⟨_, _, hadj⟩ ↦ hadj)
    have hGno_cross : ∀ u ∈ C₁, ∀ v ∉ A, ¬ G.Adj u v := fun u hu v hvA huv ↦ by
      have hvS : v ∉ S := fun hvS ↦ hvA (Or.inr hvS)
      have hvC₁ : v ∉ C₁ := fun hvC₁ ↦ hvA (Or.inl hvC₁)
      by_cases hvC : v ∈ C
      · exact hC₁.not_adj hu ⟨hvC, hvC₁⟩ huv
      · exact hC.not_adj (hC₁.subset hu) ⟨hvS, hvC⟩ (hH.le huv)
    have hGM : G ≤ M := fun u v huv ↦ by
      by_cases hu : u ∈ C₁
      · by_cases hvA : v ∈ A
        · exact Or.inl ⟨Or.inl hu, hvA, hH.le huv⟩
        · exact (hGno_cross u hu v hvA huv).elim
      · by_cases hv : v ∈ C₁
        · by_cases huA : u ∈ A
          · exact Or.inl ⟨huA, Or.inl hv, hH.le huv⟩
          · exact (hGno_cross v hv u huA huv.symm).elim
        · exact Or.inr ⟨hu, hv, hH.le huv⟩
    have hMch : M.IsChordal :=
      isChordal_cliqueUnionGraph hcov (hH.isChordal.induce A) (hH.isChordal.induce B) hcl₁ hcl₂
    have hHM : H = M :=
      (isMinimalTriangulation_iff.mp hH).2 (isTriangulation_iff.mpr ⟨hMch, hGM⟩) hMle
    obtain ⟨x, hxC₁, y, hyDiff, hxy⟩ :=
      exists_adj_across_partition_of_connected hC.connected hC₁.subset
        ⟨x₀, self_mem_componentOf G C hx₀⟩ hdiff
    have hyA : y ∉ A := by
      rintro (hyC₁ | hyS)
      · exact hyDiff.2 hyC₁
      · exact hC.subset hyDiff.1 hyS
    exact cliqueUnionGraph_not_adj_across ⟨Or.inl hxC₁, not_not.mpr hxC₁⟩ ⟨hyDiff.2, hyA⟩
      (hHM ▸ hxy)
  exact hC₁eq ▸ hC₁.connected

/-- **Parra–Scheffler component bijection**: for any clique `S` of a minimal triangulation `H` of
`G`, the connected components of `G \ S` coincide with those of `H \ S`. -/
theorem isComponentOf_iff_of_isMinimalTriangulation_isClique {G H : SimpleGraph V} {S C : Set V}
    (hH : IsMinimalTriangulation G H) (hS : H.IsClique S) :
    IsComponentOf G Sᶜ C ↔ IsComponentOf H Sᶜ C := by
  constructor
  · intro hC
    obtain ⟨x, hx⟩ := hC.nonempty
    let D := componentOf H Sᶜ x (hC.subset hx)
    have hDH : IsComponentOf H Sᶜ D := isComponentOf_componentOf H Sᶜ (hC.subset hx)
    have hDG : IsComponentOf G Sᶜ D := isComponentOf_of_isMinimalTriangulation_isClique hH hS hDH
    have hCD : C = D := hC.eq_of_mem hDG hx (self_mem_componentOf H Sᶜ (hC.subset hx))
    exact hCD ▸ hDH
  · exact isComponentOf_of_isMinimalTriangulation_isClique hH hS

/-- **Parra–Scheffler neighborhood theorem**: for any clique `S` of a minimal triangulation `H` of
`G` and any connected component `C` of `H \ S`, `N_G(C) = N_H(C)`. -/
theorem openNeighborSet_eq_of_isMinimalTriangulation_isClique {G H : SimpleGraph V} {S C : Set V}
    (hH : IsMinimalTriangulation G H) (hS : H.IsClique S) (hC : IsComponentOf H Sᶜ C) :
    openNeighborSet G C = openNeighborSet H C := by
  classical
  refine Set.Subset.antisymm (fun v hv ↦ by
    obtain ⟨hvC, u, huC, huv⟩ := mem_openNeighborSet_iff.mp hv
    exact mem_openNeighborSet_iff.mpr ⟨hvC, u, huC, hH.le huv⟩) fun s hsH ↦ ?_
  by_contra hsG
  have hsS : s ∈ S := hC.openNeighborSet_subset hsH
  have hnoG : ∀ c ∈ C, ¬ G.Adj c s := fun c hc hcs ↦
    hsG (mem_openNeighborSet_iff.mpr ⟨(mem_openNeighborSet_iff.mp hsH).1, c, hc, hcs⟩)
  let S' : Set V := S \ {s}
  let A : Set V := C ∪ S'
  let B : Set V := Cᶜ
  have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun v ↦
    if hv : v ∈ C then Or.inl (Or.inl hv) else Or.inr hv
  have hcl₁ : (H.induce A).IsClique {z : A | z.1 ∈ B} := fun a ha b hb hne ↦
    hS (a.2.resolve_left ha).1 (b.2.resolve_left hb).1 (Subtype.coe_ne_coe.mpr hne)
  have hcl₂ : (H.induce B).IsClique {z : B | z.1 ∈ A} := fun a ha b hb hne ↦
    hS (ha.resolve_left a.2).1 (hb.resolve_left b.2).1 (Subtype.coe_ne_coe.mpr hne)
  let M : SimpleGraph V := cliqueUnionGraph (H.induce A) (H.induce B)
  have hMle : M ≤ H := fun _ _ h ↦ h.elim (fun ⟨_, _, hadj⟩ ↦ hadj) (fun ⟨_, _, hadj⟩ ↦ hadj)
  have hGno_cross : ∀ u ∈ C, ∀ v ∉ A, ¬ G.Adj u v := fun u hu v hvA huv ↦ by
    have hvC : v ∉ C := fun hvC ↦ hvA (Or.inl hvC)
    by_cases hvs : v = s
    · exact hnoG u hu (hvs ▸ huv)
    · have hvS : v ∉ S := fun hvS ↦ hvA (Or.inr ⟨hvS, hvs⟩)
      exact hC.not_adj hu ⟨hvS, hvC⟩ (hH.le huv)
  have hGM : G ≤ M := fun u v huv ↦ by
    by_cases hu : u ∈ C
    · by_cases hvA : v ∈ A
      · exact Or.inl ⟨Or.inl hu, hvA, hH.le huv⟩
      · exact (hGno_cross u hu v hvA huv).elim
    · by_cases hv : v ∈ C
      · by_cases huA : u ∈ A
        · exact Or.inl ⟨huA, Or.inl hv, hH.le huv⟩
        · exact (hGno_cross v hv u huA huv.symm).elim
      · exact Or.inr ⟨hu, hv, hH.le huv⟩
  have hMch : M.IsChordal :=
    isChordal_cliqueUnionGraph hcov (hH.isChordal.induce A) (hH.isChordal.induce B) hcl₁ hcl₂
  have hHM : H = M :=
    (isMinimalTriangulation_iff.mp hH).2 (isTriangulation_iff.mpr ⟨hMch, hGM⟩) hMle
  obtain ⟨hsC, c, hcC, hcs⟩ := mem_openNeighborSet_iff.mp hsH
  have hsA : s ∉ A := by
    rintro (h | ⟨_, hne⟩)
    · exact hsC h
    · exact hne rfl
  exact cliqueUnionGraph_not_adj_across ⟨Or.inl hcC, not_not.mpr hcC⟩ ⟨hsC, hsA⟩ (hHM ▸ hcs)

/-- **Parra–Scheffler theorem**: every minimal `a`–`b` separator of a minimal triangulation `H` of
`G` is a minimal `a`–`b` separator of `G`. -/
theorem isMinVertexSep_of_isMinimalTriangulation {G H : SimpleGraph V} {a b : V} {S : Set V}
    (hH : IsMinimalTriangulation G H) (hsep : H.IsMinVertexSep a b S) :
    G.IsMinVertexSep a b S := by
  have hS : H.IsClique S := hH.isChordal.isClique_of_isMinVertexSep hsep
  obtain ⟨Ca, Cb, hCa, hCb, hdisj, ha, hb⟩ := isMinVertexSep_iff_exists_fullComponents.mp hsep
  refine isMinVertexSep_iff_exists_fullComponents.mpr ⟨Ca, Cb, ?_, ?_, hdisj, ha, hb⟩
  · exact isFullComponent_iff.mpr
      ⟨isComponentOf_of_isMinimalTriangulation_isClique hH hS hCa.isComponentOf,
        (openNeighborSet_eq_of_isMinimalTriangulation_isClique hH hS hCa.isComponentOf).trans
          hCa.openNeighborSet_eq⟩
  · exact isFullComponent_iff.mpr
      ⟨isComponentOf_of_isMinimalTriangulation_isClique hH hS hCb.isComponentOf,
        (openNeighborSet_eq_of_isMinimalTriangulation_isClique hH hS hCb.isComponentOf).trans
          hCb.openNeighborSet_eq⟩

/-- Every minimal separator of a minimal triangulation `H` of `G` is a minimal separator of `G`. -/
theorem isMinimalSep_of_isMinimalTriangulation {G H : SimpleGraph V} {S : Set V}
    (hH : IsMinimalTriangulation G H) (hS : IsMinimalSep H S) : IsMinimalSep G S := by
  rcases isMinimalSep_iff.mp hS with ⟨a, b, hsep⟩
  exact isMinimalSep_iff.mpr ⟨a, b, isMinVertexSep_of_isMinimalTriangulation hH hsep⟩

/-- Every edge adhesion `bag i ∩ bag j` (`T.Adj i j`) of a junction tree `(T, bag)` of `H` is a
minimal separator of `H`. -/
theorem isMinimalSep_adhesion_of_isJunctionTree {H : SimpleGraph V} {T : SimpleGraph I}
    {bag : I → Set V} (hJT : H.IsJunctionTree T bag) {i j : I} (hij : T.Adj i j) :
    IsMinimalSep H (bag i ∩ bag j) := by
  have hne : bag i ≠ bag j := fun heq ↦ hij.ne (hJT.bag_injective heq)
  have hnot_sub₁ : ¬ bag i ⊆ bag j := fun hsub ↦
    hne (Set.Subset.antisymm hsub ((hJT.bag_maximal_isClique i).le_of_ge (hJT.bag_isClique j) hsub))
  have hnot_sub₂ : ¬ bag j ⊆ bag i := fun hsub ↦
    hne (Set.Subset.antisymm ((hJT.bag_maximal_isClique j).le_of_ge (hJT.bag_isClique i) hsub) hsub)
  obtain ⟨a, ha_i, ha_j⟩ := Set.not_subset.mp hnot_sub₁
  obtain ⟨b, hb_j, hb_i⟩ := Set.not_subset.mp hnot_sub₂
  let S : Set V := bag i ∩ bag j
  have haS : a ∉ S := fun h ↦ ha_j h.2
  have hbS : b ∉ S := fun h ↦ hb_i h.1
  have hsep : H.IsVertexSep a b S :=
    isVertexSep_inter_of_adj hJT.isTreeDecomposition hij
      ⟨Set.mem_biUnion (self_mem_treeSide T i j) ha_i, haS⟩
      ⟨Set.mem_biUnion (self_mem_treeSide T j i) hb_j, hbS⟩
  let Ca := componentOf H Sᶜ a haS
  let Cb := componentOf H Sᶜ b hbS
  have hCa := isComponentOf_componentOf H Sᶜ haS
  have hCb := isComponentOf_componentOf H Sᶜ hbS
  have hdisj : Disjoint Ca Cb := by
    obtain ⟨_, _, hnotR⟩ := isVertexSep_iff_not_reachable_induce_compl.mp hsep
    exact Set.disjoint_left.mpr fun _ hxa hxb ↦ hnotR
      ((mem_componentOf_iff haS).mp hxa |>.2.trans ((mem_componentOf_iff hbS).mp hxb).2.symm)
  have hfull_a : openNeighborSet H Ca = S :=
    Set.Subset.antisymm hCa.openNeighborSet_subset fun s hsS ↦
      mem_openNeighborSet_iff.mpr ⟨fun hsC ↦ hCa.subset hsC hsS, a,
        self_mem_componentOf H Sᶜ haS,
        hJT.bag_isClique i ha_i hsS.1 fun heq ↦ haS (heq ▸ hsS)⟩
  have hfull_b : openNeighborSet H Cb = S :=
    Set.Subset.antisymm hCb.openNeighborSet_subset fun s hsS ↦
      mem_openNeighborSet_iff.mpr ⟨fun hsC ↦ hCb.subset hsC hsS, b,
        self_mem_componentOf H Sᶜ hbS,
        hJT.bag_isClique j hb_j hsS.2 fun heq ↦ hbS (heq ▸ hsS)⟩
  exact isMinimalSep_iff.mpr ⟨a, b, isMinVertexSep_iff_exists_fullComponents.mpr
    ⟨Ca, Cb, isFullComponent_iff.mpr ⟨hCa, hfull_a⟩, isFullComponent_iff.mpr ⟨hCb, hfull_b⟩,
      hdisj, self_mem_componentOf H Sᶜ haS, self_mem_componentOf H Sᶜ hbS⟩⟩

end ParraScheffler

/-! ### 4. Structural Characterization of Potential Maximal Cliques -/

section PMCStructure

variable {V : Type*}

/-- **Bouchitté–Todinca property 1 (no full component)**: a potential maximal clique `X` of a
finite graph `G` admits no `X`-full component in `G \ X`. -/
theorem IsPotentialMaximalClique.not_exists_fullComponent [Finite V] {G : SimpleGraph V}
    {X : Set V} (hX : IsPotentialMaximalClique G X) :
    ¬ ∃ C : Set V, IsFullComponent G X C := by
  rintro ⟨C, hfull⟩
  obtain ⟨hCG, hNG⟩ := isFullComponent_iff.mp hfull
  obtain ⟨H, hHmin, hXmax⟩ := isPotentialMaximalClique_iff.mp hX
  have hCH : IsComponentOf H Xᶜ C :=
    (isComponentOf_iff_of_isMinimalTriangulation_isClique hHmin hXmax.prop).mp hCG
  have hNH : openNeighborSet H C = X :=
    (openNeighborSet_eq_of_isMinimalTriangulation_isClique hHmin hXmax.prop hCH).symm.trans hNG
  obtain ⟨n, T, bag, hJT⟩ := hHmin.isChordal.exists_isJunctionTree
  obtain ⟨i, hi⟩ := hJT.exists_bag_eq_of_maximal_isClique hXmax
  obtain ⟨j, hij, hsub⟩ :=
    exists_adj_openNeighborSet_subset hJT.isTreeDecomposition i (hi.symm ▸ hCH)
  have hXsub : X ⊆ bag j := fun x hx ↦ (hsub (hNH.symm ▸ hx)).2
  have heq : bag i = bag j :=
    Set.Subset.antisymm (hi.symm ▸ hXsub)
      ((hJT.bag_maximal_isClique i).le_of_ge (hJT.bag_isClique j) (hi.symm ▸ hXsub))
  exact hij.ne (hJT.bag_injective heq)

/-- Every connected component `C` of `G \ X` for a PMC `X` of a finite graph `G` satisfies
`N_G(C) ⊂ X` and `N_G(C)` is a minimal separator of `G`. -/
theorem IsPotentialMaximalClique.isMinimalSep_openNeighborSet [Finite V] {G : SimpleGraph V}
    {X C : Set V} (hX : IsPotentialMaximalClique G X) (hC : IsComponentOf G Xᶜ C) :
    openNeighborSet G C ⊂ X ∧ IsMinimalSep G (openNeighborSet G C) := by
  have hssub : openNeighborSet G C ⊂ X :=
    lt_of_le_of_ne hC.openNeighborSet_subset fun heq ↦
      hX.not_exists_fullComponent ⟨C, isFullComponent_iff.mpr ⟨hC, heq⟩⟩
  refine ⟨hssub, ?_⟩
  obtain ⟨H, hHmin, hXmax⟩ := isPotentialMaximalClique_iff.mp hX
  have hCH : IsComponentOf H Xᶜ C :=
    (isComponentOf_iff_of_isMinimalTriangulation_isClique hHmin hXmax.prop).mp hC
  have hNeq : openNeighborSet G C = openNeighborSet H C :=
    openNeighborSet_eq_of_isMinimalTriangulation_isClique hHmin hXmax.prop hCH
  let S : Set V := openNeighborSet H C
  obtain ⟨x, hxX, hxS⟩ := Set.exists_of_ssubset (hNeq ▸ hssub)
  have hCS : IsComponentOf H Sᶜ C := isComponentOf_iff.mpr
    ⟨hCH.subset.trans (Set.compl_subset_compl.mpr hCH.openNeighborSet_subset),
      hCH.connected, fun c hc y hy hcy ↦ hy.1 (mem_openNeighborSet_iff.mpr ⟨hy.2, c, hc, hcy⟩)⟩
  let Cx := componentOf H Sᶜ x hxS
  have hCx := isComponentOf_componentOf H Sᶜ hxS
  have hdisj : Disjoint C Cx :=
    (hCS.eq_or_disjoint hCx).resolve_left fun heq ↦
      hCH.subset (heq.symm ▸ self_mem_componentOf H Sᶜ hxS) hxX
  have hfull_x : openNeighborSet H Cx = S :=
    Set.Subset.antisymm hCx.openNeighborSet_subset fun s hsS ↦
      mem_openNeighborSet_iff.mpr ⟨fun hsCx ↦ hCx.subset hsCx hsS, x,
        self_mem_componentOf H Sᶜ hxS,
        hXmax.prop hxX (hCH.openNeighborSet_subset hsS) fun heq ↦ hxS (heq ▸ hsS)⟩
  have hminH : IsMinimalSep H S :=
    isMinimalSep_iff_exists_two_fullComponents.mpr
      ⟨C, Cx, isFullComponent_iff.mpr ⟨hCS, rfl⟩, isFullComponent_iff.mpr ⟨hCx, hfull_x⟩, hdisj⟩
  exact hNeq.symm ▸ isMinimalSep_of_isMinimalTriangulation hHmin hminH

/-- **Bouchitté–Todinca property 2 (cliquishness)**: for every potential maximal clique `X` of `G`
and any distinct `x, y ∈ X`, either `G.Adj x y` or some connected component `C` of `G \ X` has
both `x ∈ N_G(C)` and `y ∈ N_G(C)`. -/
theorem IsPotentialMaximalClique.cliquish {G : SimpleGraph V} {X : Set V}
    (hX : IsPotentialMaximalClique G X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    G.Adj x y ∨
      ∃ C : Set V, IsComponentOf G Xᶜ C ∧
        x ∈ openNeighborSet G C ∧ y ∈ openNeighborSet G C := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hnadj, hnoC⟩ := h
  obtain ⟨H, hHmin, hXmax⟩ := isPotentialMaximalClique_iff.mp hX
  have hnoH : ∀ C : Set V, IsComponentOf H Xᶜ C →
      ¬ (x ∈ openNeighborSet H C ∧ y ∈ openNeighborSet H C) := by
    intro C hCH ⟨hxH, hyH⟩
    have hCG := isComponentOf_of_isMinimalTriangulation_isClique hHmin hXmax.prop hCH
    have hNeq := openNeighborSet_eq_of_isMinimalTriangulation_isClique hHmin hXmax.prop hCH
    exact hnoC C hCG (hNeq ▸ hxH) (hNeq ▸ hyH)
  let Xcomp : Set V :=
    {v | v = x ∨ ∃ C : Set V, IsComponentOf H Xᶜ C ∧ v ∈ C ∧ x ∈ openNeighborSet H C}
  let A : Set V := Xcomp ∪ (X \ {x, y})
  let B : Set V := Xcompᶜ
  have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun v ↦
    if hv : v ∈ Xcomp then Or.inl (Or.inl hv) else Or.inr hv
  have hcl₁ : (H.induce A).IsClique {z : A | z.1 ∈ B} := fun a ha b hb hne' ↦
    hXmax.prop (a.2.resolve_left ha).1 (b.2.resolve_left hb).1 (Subtype.coe_ne_coe.mpr hne')
  have hcl₂ : (H.induce B).IsClique {z : B | z.1 ∈ A} := fun a ha b hb hne' ↦
    hXmax.prop (ha.resolve_left a.2).1 (hb.resolve_left b.2).1 (Subtype.coe_ne_coe.mpr hne')
  let M : SimpleGraph V := cliqueUnionGraph (H.induce A) (H.induce B)
  have hMle : M ≤ H := fun _ _ h ↦ h.elim (fun ⟨_, _, hadj⟩ ↦ hadj) (fun ⟨_, _, hadj⟩ ↦ hadj)
  have hGno_cross : ∀ u ∈ Xcomp, ∀ v ∉ A, ¬ G.Adj u v := fun u hu v hvA huv ↦ by
    have hvXc : v ∉ Xcomp := fun h' ↦ hvA (Or.inl h')
    have hHuv : H.Adj u v := hHmin.le huv
    rcases hu with rfl | ⟨C, hCH, huC, hxN⟩
    · by_cases hvX : v ∈ X
      · have hvy : v = y := by
          by_contra hvy
          have hvu : v ≠ u := fun h ↦ hvXc (Or.inl h)
          exact hvA (Or.inr ⟨hvX, by simp [hvu, hvy]⟩)
        exact hnadj (hvy ▸ huv)
      · let C := componentOf H Xᶜ v hvX
        have hCH := isComponentOf_componentOf H Xᶜ hvX
        have hxN : u ∈ openNeighborSet H C := mem_openNeighborSet_iff.mpr
          ⟨fun hxC ↦ hCH.subset hxC hx, v, self_mem_componentOf H Xᶜ hvX, hHuv.symm⟩
        exact hvXc (Or.inr ⟨C, hCH, self_mem_componentOf H Xᶜ hvX, hxN⟩)
    · by_cases hvX : v ∈ X
      · have hvy : v = y := by
          by_contra hvy
          have hvx : v ≠ x := fun h ↦ hvXc (Or.inl h)
          exact hvA (Or.inr ⟨hvX, by simp [hvx, hvy]⟩)
        have hyN : y ∈ openNeighborSet H C := mem_openNeighborSet_iff.mpr
          ⟨fun hyC ↦ hCH.subset hyC hy, u, huC, hvy ▸ hHuv⟩
        exact hnoH C hCH ⟨hxN, hyN⟩
      · by_cases hvC : v ∈ C
        · exact hvXc (Or.inr ⟨C, hCH, hvC, hxN⟩)
        · exact hCH.not_adj huC ⟨hvX, hvC⟩ hHuv
  have hGM : G ≤ M := fun u v huv ↦ by
    by_cases hu : u ∈ Xcomp
    · by_cases hvA : v ∈ A
      · exact Or.inl ⟨Or.inl hu, hvA, hHmin.le huv⟩
      · exact (hGno_cross u hu v hvA huv).elim
    · by_cases hv : v ∈ Xcomp
      · by_cases huA : u ∈ A
        · exact Or.inl ⟨huA, Or.inl hv, hHmin.le huv⟩
        · exact (hGno_cross v hv u huA huv.symm).elim
      · exact Or.inr ⟨hu, hv, hHmin.le huv⟩
  have hMch : M.IsChordal :=
    isChordal_cliqueUnionGraph hcov (hHmin.isChordal.induce A) (hHmin.isChordal.induce B) hcl₁ hcl₂
  have hHM : H = M :=
    (isMinimalTriangulation_iff.mp hHmin).2 (isTriangulation_iff.mpr ⟨hMch, hGM⟩) hMle
  have hyXc : y ∉ Xcomp := by
    rintro (hyx | ⟨C, hCH, hyC, _⟩)
    · exact hne hyx.symm
    · exact hCH.subset hyC hy
  have hyA : y ∉ A := by
    rintro (hyXc' | ⟨_, hne'⟩)
    · exact hyXc hyXc'
    · exact hne' (Or.inr rfl)
  exact cliqueUnionGraph_not_adj_across ⟨Or.inl (Or.inl rfl), not_not.mpr (Or.inl rfl)⟩
    ⟨hyXc, hyA⟩ (hHM ▸ hXmax.prop hx hy hne)

/-- Potential maximal cliques of a finite graph form an antichain under set inclusion. -/
theorem IsPotentialMaximalClique.not_ssubset [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hX : IsPotentialMaximalClique G X) (hY : IsPotentialMaximalClique G Y) :
    ¬ X ⊂ Y := by
  intro hssub
  obtain ⟨y, hyY, hyX⟩ := Set.exists_of_ssubset hssub
  let C := componentOf G Xᶜ y hyX
  have hC := isComponentOf_componentOf G Xᶜ hyX
  have hNssub : openNeighborSet G C ⊂ X := (hX.isMinimalSep_openNeighborSet hC).1
  obtain ⟨x, hxX, hxN⟩ := Set.exists_of_ssubset hNssub
  have hxy_ne : x ≠ y := fun h ↦ hyX (h ▸ hxX)
  rcases hY.cliquish (hssub.subset hxX) hyY hxy_ne with hxy | ⟨D, hD, hxD, hyD⟩
  · exact hxN (mem_openNeighborSet_iff.mpr
      ⟨fun hxC ↦ hC.subset hxC hxX, y, self_mem_componentOf G Xᶜ hyX, hxy.symm⟩)
  · obtain ⟨_, d₁, hd₁D, hd₁x⟩ := mem_openNeighborSet_iff.mp hxD
    obtain ⟨_, d₂, hd₂D, hd₂y⟩ := mem_openNeighborSet_iff.mp hyD
    have hDsubX : D ⊆ Xᶜ := hD.subset.trans (Set.compl_subset_compl.mpr hssub.subset)
    have hd₂C : d₂ ∈ C := by
      by_contra hd₂notC
      exact hC.not_adj (self_mem_componentOf G Xᶜ hyX) ⟨hDsubX hd₂D, hd₂notC⟩ hd₂y.symm
    have hDsubC : D ⊆ C := hC.subset_of_connected hD.connected hDsubX ⟨d₂, hd₂C, hd₂D⟩
    exact hxN (mem_openNeighborSet_iff.mpr ⟨fun hxC ↦ hC.subset hxC hxX, d₁, hDsubC hd₁D, hd₁x⟩)

/-- Equality from inclusion for potential maximal cliques of a finite graph. -/
theorem IsPotentialMaximalClique.eq_of_subset [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hX : IsPotentialMaximalClique G X) (hY : IsPotentialMaximalClique G Y) (hsub : X ⊆ Y) :
    X = Y := by
  by_contra hne
  exact hX.not_ssubset hY (lt_of_le_of_ne hsub hne)

/-- A family `B ⊆ Π(G)` of potential maximal cliques admits a width-`≤ k` tree-decomposition of `G`
if and only if `G` has a minimal triangulation `H` of treewidth at most `k` all of whose maximal
cliques belong to `B`. -/
theorem admitsTreeDecompositionOfWidthLe_iff_exists_isMinimalTriangulation [Finite V]
    {G : SimpleGraph V} {B : Set (Set V)} (hB : B ⊆ potentialMaximalCliques G) (k : ℕ) :
    AdmitsTreeDecompositionOfWidthLe G B k ↔
      ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ H.treewidth ≤ k ∧
        ∀ K : Set V, Maximal H.IsClique K → K ∈ B := by
  classical
  constructor
  · intro hadm
    obtain ⟨n, T, X, ⟨hTD, hbags⟩, hXin⟩ := admitsTreeDecompositionOfWidthLe_iff.mp hadm
    let H₀ : SimpleGraph V :=
      { Adj := fun u v ↦ u ≠ v ∧ ∃ t : Fin n, u ∈ X t ∧ v ∈ X t
        symm := ⟨fun _ _ ⟨hne, t, hu, hv⟩ ↦ ⟨hne.symm, t, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    have hGH₀ : G ≤ H₀ := fun u v huv ↦ ⟨huv.ne, hTD.exists_bag_of_adj huv⟩
    have hTD₀ : H₀.IsTreeDecomposition T X :=
      ⟨hTD.isTree, hTD.iUnion_eq_univ, fun _ _ ⟨_, t, hu, hv⟩ ↦ ⟨t, hu, hv⟩, hTD.preconnected_fiber⟩
    have hH₀ch : H₀.IsChordal :=
      hTD₀.isChordal_of_forall_isClique fun t _ hu _ hv hne ↦ ⟨hne, t, hu, hv⟩
    have hH₀tw : H₀.treewidth ≤ k := treewidth_le_iff.mpr ⟨n, T, X, hTD₀, hbags⟩
    obtain ⟨H, hHmin, hHH₀⟩ :=
    exists_isMinimalTriangulation_le (isTriangulation_iff.mpr ⟨hH₀ch, hGH₀⟩)
    refine ⟨H, hHmin, (IsMinor.of_le hHH₀).treewidth_le.trans hH₀tw, fun K hK ↦ ?_⟩
    have hKcl₀ : H₀.IsClique K := fun u hu v hv hne ↦ hHH₀ (hK.prop hu hv hne)
    obtain ⟨t, hKt⟩ := hTD₀.exists_subset_bag_of_isClique (Set.toFinite K) hKcl₀
    have hKeq : K = X t := IsPotentialMaximalClique.eq_of_subset
      (isPotentialMaximalClique_iff.mpr ⟨H, hHmin, hK⟩)
      (mem_potentialMaximalCliques_iff.mp (hB (hXin t))) hKt
    exact hKeq ▸ hXin t
  · rintro ⟨H, hHmin, hHtw, hHbags⟩
    obtain ⟨n, T, bag, hJT⟩ := hHmin.isChordal.exists_isJunctionTree
    have hHhas : H.HasTreewidthLe k := treewidth_le_iff.mp hHtw
    refine admitsTreeDecompositionOfWidthLe_iff.mpr
      ⟨n, T, bag, ⟨hJT.isTreeDecomposition.anti hHmin.le, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩,
        fun t ↦ hHbags (bag t) (hJT.bag_maximal_isClique t)⟩
    have hcl : H.IsClique ((Set.toFinite (bag t)).toFinset : Set V) := by
      simpa [Set.Finite.coe_toFinset] using hJT.bag_isClique t
    have hcard := hHhas.card_le_of_isClique hcl
    rwa [Set.ncard_eq_toFinset_card (bag t) (Set.toFinite _)]

end PMCStructure

end Papers.arxiv_2202_07793
