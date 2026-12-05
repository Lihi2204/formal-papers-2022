module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Oliver Janzer, "Rational
   exponents near two", arXiv:2203.03375, https://arxiv.org/abs/2203.03375, DOI:
   https://doi.org/10.19086/aic.2022.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03375.Defs
public import Papers.arxiv_2203_03375.HeavyStars

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rich Copies of $F_{r,s}$ and $T_{r,s,s'}$

Formalizes Lemma 2.6 and Lemma 2.7
and their Section 3 generalizations for $T_{r,s,s'}$ from David Conlon and Oliver Janzer,
*Rational Exponents Near Two* (`arXiv:2203.03375`, *Advances in Combinatorics* 2022:9):

* `fPower_isContained_tPower`, `richTCopies`, `mem_richTCopies_iff`, `richCopies`,
  `mem_richCopies_iff`
* `exists_richTCopy_of_fixed_leaves`, `exists_richCopy_of_fixed_leaves`
* `exists_many_nice_richTCopies`, `exists_many_nice_richCopies`

Proved under standard Lean axioms. Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2203_03375

open Finset SimpleGraph

/-! ### 1. Subgraph Containment $F_{r,s}^t \sqsubseteq T_{r,s,s'}^t$ and Rich-Copy Finsets -/

/-- Decidability of `IsNiceTCopy`. -/
instance instDecidableIsNiceTCopy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s s' : ℕ} (M : ℕ)
    (φ : LabelledTCopy G r s s') : Decidable (IsNiceTCopy G M φ) :=
  decidable_of_iff (∀ i : Fin r, IsLightStar G s M (φ (.mid i)) (branchLeafSetT φ i))
    (isNiceTCopy_iff G).symm

/-- Decidability of `IsNiceCopy`. -/
instance instDecidableIsNiceCopy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ} (M : ℕ)
    (φ : LabelledFCopy G r s) : Decidable (IsNiceCopy G M φ) :=
  decidable_of_iff (∀ i : Fin r, IsLightStar G s M (φ (.mid i)) (branchLeafSet φ i))
    (isNiceCopy_iff G).symm

/-- Classical decidability of `IsRichCopyWithExtra`. -/
noncomputable instance instDecidableIsRichCopyWithExtra {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s s' : ℕ} (M : ℕ) (c : ℝ) (k : Fin r)
    (φ : LabelledTCopy G r s s') : Decidable (IsRichCopyWithExtra G M c k φ) :=
  Classical.propDecidable _

/-- Classical decidability of `IsRichCopy`. -/
noncomputable instance instDecidableIsRichCopy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ} (M : ℕ) (c : ℝ) (k : Fin r)
    (φ : LabelledFCopy G r s) : Decidable (IsRichCopy G M c k φ) :=
  Classical.propDecidable _

private def fVertexToTVertex {r s s' : ℕ} : TreeRootedVertex r s 0 → TreeRootedVertex r s s'
  | .center => .center | .mid i => .mid i | .leaf i j => .leaf i j | .extra m => Fin.elim0 m

private lemma fVertexToTVertex_injective {r s s' : ℕ} :
    Function.Injective (fVertexToTVertex (r := r) (s := s) (s' := s')) := by
  intro x y h; cases x <;> cases y <;> try exact Fin.elim0 ‹_›
  all_goals simp_all [fVertexToTVertex]

private lemma fVertexToTVertex_mem_rootSet_iff {r s s' : ℕ} (x : TreeRootedVertex r s 0) :
    fVertexToTVertex (s' := s') x ∈ treeRootSet r s s' ↔ x ∈ fRootSet r s := by
  cases x with
  | center | mid _ | leaf _ _ => simp [fVertexToTVertex]
  | extra m => exact Fin.elim0 m

private lemma fVertexToTVertex_map_adj {r s s' : ℕ} {x y : TreeRootedVertex r s 0}
    (h : (fGraph r s).Adj x y) :
    (treeRootedGraph r s s').Adj (fVertexToTVertex x) (fVertexToTVertex y) := by
  cases x <;> cases y <;> try exact Fin.elim0 ‹_›
  all_goals trivial

private def fPowerToTPowerCopy (r s s' t : ℕ) : (fPower r s t).Copy (tPower r s s' t) := by
  let toFun : RootedPowerVertex (fRootSet r s) t → RootedPowerVertex (treeRootSet r s s') t
    | .inl ⟨x, hx⟩ => .inl ⟨fVertexToTVertex x, (fVertexToTVertex_mem_rootSet_iff x).mpr hx⟩
    | .inr (k, ⟨x, hx⟩) =>
        .inr (k, ⟨fVertexToTVertex x, fun h ↦ hx ((fVertexToTVertex_mem_rootSet_iff x).mp h)⟩)
  have hinj : Function.Injective toFun := by
    intro a b h; rcases a with ⟨x, hx⟩ | ⟨k₁, ⟨x, hx⟩⟩ <;> rcases b with ⟨y, hy⟩ | ⟨k₂, ⟨y, hy⟩⟩
    · simp only [toFun, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inl (Subtype.ext (fVertexToTVertex_injective h))
    · simp [toFun] at h
    · simp [toFun] at h
    · simp only [toFun, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h; obtain ⟨rfl, hxy⟩ := h
      exact congrArg (fun z ↦ Sum.inr (k₁, z)) (Subtype.ext (fVertexToTVertex_injective hxy))
  have hhom : ∀ {a b}, (fPower r s t).Adj a b → (tPower r s s' t).Adj (toFun a) (toFun b) := by
    intro a b hadj; rcases a with ⟨x, hx⟩ | ⟨k₁, ⟨x, hx⟩⟩ <;> rcases b with ⟨y, hy⟩ | ⟨k₂, ⟨y, hy⟩⟩
    · rw [rootedPower_adj_inl_inl] at hadj ⊢; exact fVertexToTVertex_map_adj hadj
    · rw [rootedPower_adj_inl_inr] at hadj ⊢; exact fVertexToTVertex_map_adj hadj
    · rw [rootedPower_adj_inr_inl] at hadj ⊢; exact fVertexToTVertex_map_adj hadj
    · rw [rootedPower_adj_inr_inr] at hadj ⊢; exact ⟨hadj.1, fVertexToTVertex_map_adj hadj.2⟩
  exact ⟨⟨toFun, @hhom⟩, hinj⟩

/-- For all `r, s, s', t : ℕ`, the rooted power $F_{r,s}^t$ is a subgraph of $T_{r,s,s'}^t$. -/
theorem fPower_isContained_tPower (r s s' t : ℕ) : fPower r s t ⊑ tPower r s s' t :=
  ⟨fPowerToTPowerCopy r s s' t⟩

/-- The `Finset` of all `(c, k)`-rich labelled copies of $T_{r,s,s'}$ in `G` with niceness
threshold `M`. -/
noncomputable def richTCopies {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s s' : ℕ}
    (M : ℕ) (c : ℝ) (k : Fin r) : Finset (LabelledTCopy G r s s') := by
  classical let _ := Fintype.ofFinite (LabelledTCopy G r s s')
  exact Finset.univ.filter fun φ ↦ IsRichCopyWithExtra G M c k φ

/-- Membership characterization for `richTCopies`. -/
@[simp]
lemma mem_richTCopies_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s s' : ℕ}
    {M : ℕ} {c : ℝ} {k : Fin r} {φ : LabelledTCopy G r s s'} :
    φ ∈ richTCopies G M c k ↔ IsRichCopyWithExtra G M c k φ := by
  classical simp [richTCopies]

/-- The `Finset` of all `(c, k)`-rich labelled copies of $F_{r,s}$ in `G` with niceness
threshold `M`. -/
noncomputable def richCopies {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ}
    (M : ℕ) (c : ℝ) (k : Fin r) : Finset (LabelledFCopy G r s) := by
  classical let _ := Fintype.ofFinite (LabelledFCopy G r s)
  exact Finset.univ.filter fun φ ↦ IsRichCopy G M c k φ

/-- Membership characterization for `richCopies`. -/
@[simp]
lemma mem_richCopies_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ}
    {M : ℕ} {c : ℝ} {k : Fin r} {φ : LabelledFCopy G r s} :
    φ ∈ richCopies G M c k ↔ IsRichCopy G M c k φ := by
  classical simp [richCopies]

/-! ### 2. Compatibility at $s' = 0$ -/

private lemma isNiceCopy_iff_isNiceTCopy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s M : ℕ} (φ : LabelledFCopy G r s) :
    IsNiceCopy G M φ ↔ IsNiceTCopy G M φ := by
  rw [isNiceCopy_iff, isNiceTCopy_iff]; simp only [branchLeafSet_eq]

private lemma niceCopiesWithSameLeaves_eq_niceTCopiesWithSameLeaves
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s M : ℕ} (φ : LabelledFCopy G r s) :
    niceCopiesWithSameLeaves G M φ = niceTCopiesWithSameLeaves G M φ := by
  ext ψ; rw [mem_niceCopiesWithSameLeaves_iff, mem_niceTCopiesWithSameLeaves_iff,
    isNiceCopy_iff_isNiceTCopy]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun m ↦ m.elim0⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩

private lemma commonBranchLocus_eq_commonBranchLocusWithExtra_zero
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (x : Fin (r - 1) × Fin s → V) (w : Fin 0 → V) :
    commonBranchLocus G x = commonBranchLocusWithExtra G x w := by
  ext u; rw [mem_commonBranchLocus_iff, mem_commonBranchLocusWithExtra_iff]
  exact ⟨fun ⟨v, h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨fun m ↦ m.elim0, v, h1, h2, h3, h4, fun _ m ↦ m.elim0, h5, h6⟩,
    fun ⟨_, v, h1, h2, h3, h4, _, h5, h6⟩ ↦ ⟨v, h1, h2, h3, h4, h5, h6⟩⟩

private lemma isRichCopy_iff_isRichCopyWithExtra_zero
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s M : ℕ} {c : ℝ} {k : Fin r} (φ : LabelledFCopy G r s) :
    IsRichCopy G M c k φ ↔ IsRichCopyWithExtra G M c k φ := by
  rw [isRichCopy_iff, isRichCopyWithExtra_iff, isNiceCopy_iff_isNiceTCopy,
    niceCopiesWithSameLeaves_eq_niceTCopiesWithSameLeaves]
  have homit : omitBranchLeaves φ k = omitBranchLeavesT φ k :=
    funext fun p ↦ by rw [omitBranchLeaves_apply, omitBranchLeavesT_apply]
  rw [homit, commonBranchLocus_eq_commonBranchLocusWithExtra_zero _ (extraLeaves φ)]

private lemma richCopies_eq_richTCopies_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ} (M : ℕ) (c : ℝ) (k : Fin r) :
    richCopies (s := s) G M c k = richTCopies (s := s) (s' := 0) G M c k := by
  ext φ; rw [mem_richCopies_iff, mem_richTCopies_iff, isRichCopy_iff_isRichCopyWithExtra_zero]

/-! ### 3. Rich Copies Among Nice Copies With Fixed Leaves -/

private def nonRootImage {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') : Finset V :=
  (Finset.univ \ treeRootSet r s s').image φ

private lemma mem_nonRootImage_center {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') : φ .center ∈ nonRootImage φ :=
  Finset.mem_image.mpr ⟨.center, by simp, rfl⟩

private lemma card_nonRootImage {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') : #(nonRootImage φ) = r + 1 := by
  have hinj : Function.Injective (φ : TreeRootedVertex r s s' → V) := φ.injective
  rw [nonRootImage, Finset.card_image_of_injective _ hinj, card_univ_sdiff_treeRootSet]

private def nonRootVertex {r s s' : ℕ} : Option (Fin r) → TreeRootedVertex r s s'
  | none => .center | some k => .mid k

private lemma exists_nonRootVertex_eq_of_mem_nonRootImage
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s s' : ℕ}
    {φ : LabelledTCopy G r s s'} {v : V} (hv : v ∈ nonRootImage φ) :
    ∃ idx : Option (Fin r), φ (nonRootVertex idx) = v := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  rw [univ_sdiff_treeRootSet_eq, Finset.mem_insert, Finset.mem_image] at hu
  rcases hu with rfl | ⟨k, _, rfl⟩; exacts [⟨none, rfl⟩, ⟨some k, rfl⟩]

private lemma tPower_isContained_of_pairwiseDisjoint_nonRootImage
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r s s' ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {x : Fin r × Fin s → V} {w : Fin s' → V} (f : Fin ℓ → LabelledTCopy G r s s')
    (hx : ∀ (a : Fin ℓ) (i : Fin r) (j : Fin s), f a (.leaf i j) = x (i, j))
    (hw : ∀ (a : Fin ℓ) (m : Fin s'), f a (.extra m) = w m)
    (hdisj : ∀ a₁ a₂ : Fin ℓ, a₁ ≠ a₂ → Disjoint (nonRootImage (f a₁)) (nonRootImage (f a₂))) :
    tPower r s s' ℓ ⊑ G := by
  let a₀ : Fin ℓ := ⟨0, hℓ⟩
  have hroot_eq : ∀ (a : Fin ℓ) {u}, u ∈ treeRootSet r s s' → f a u = f a₀ u := fun a u hu ↦ by
    cases u with
    | center => exact absurd hu mem_treeRootSet_center
    | mid i => exact absurd hu (mem_treeRootSet_mid i)
    | leaf i j => rw [hx a i j, hx a₀ i j]
    | extra m => rw [hw a m, hw a₀ m]
  let toV : RootedPowerVertex (treeRootSet r s s') ℓ → V
    | .inl ⟨u, _⟩ => f a₀ u | .inr (a, ⟨u, _⟩) => f a u
  have hinj : Function.Injective toV := by
    intro z₁ z₂ h
    rcases z₁ with ⟨u₁, hu₁⟩ | ⟨a₁, ⟨u₁, hu₁⟩⟩ <;> rcases z₂ with ⟨u₂, hu₂⟩ | ⟨a₂, ⟨u₂, hu₂⟩⟩
    · exact congrArg Sum.inl (Subtype.ext ((f a₀).injective h))
    · dsimp only [toV] at h; rw [← hroot_eq a₂ hu₁] at h
      exact absurd hu₁ ((f a₂).injective h ▸ hu₂)
    · dsimp only [toV] at h; rw [← hroot_eq a₁ hu₂] at h
      exact absurd hu₂ ((f a₁).injective h ▸ hu₁)
    · dsimp only [toV] at h; by_cases ha : a₁ = a₂
      · subst ha; exact congrArg (fun z ↦ Sum.inr (a₁, z)) (Subtype.ext ((f a₁).injective h))
      · have hm₁ : f a₁ u₁ ∈ nonRootImage (f a₁) :=
          Finset.mem_image.mpr ⟨u₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁⟩, rfl⟩
        have hm₂ : f a₂ u₂ ∈ nonRootImage (f a₂) :=
          Finset.mem_image.mpr ⟨u₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₂⟩, rfl⟩
        rw [h] at hm₁; exact absurd hm₂ (Finset.disjoint_left.mp (hdisj a₁ a₂ ha) hm₁)
  have hhom : ∀ {z₁ z₂}, (tPower r s s' ℓ).Adj z₁ z₂ → G.Adj (toV z₁) (toV z₂) := by
    intro z₁ z₂ hadj
    rcases z₁ with ⟨u₁, hu₁⟩ | ⟨a₁, ⟨u₁, hu₁⟩⟩ <;> rcases z₂ with ⟨u₂, hu₂⟩ | ⟨a₂, ⟨u₂, hu₂⟩⟩
    · rw [rootedPower_adj_inl_inl] at hadj; exact (f a₀).toHom.map_adj hadj
    · rw [rootedPower_adj_inl_inr] at hadj; dsimp only [toV]
      rw [← hroot_eq a₂ hu₁]; exact (f a₂).toHom.map_adj hadj
    · rw [rootedPower_adj_inr_inl] at hadj; dsimp only [toV]
      rw [← hroot_eq a₁ hu₂]; exact (f a₁).toHom.map_adj hadj
    · rw [rootedPower_adj_inr_inr] at hadj; obtain ⟨rfl, hadj⟩ := hadj
      exact (f a₁).toHom.map_adj hadj
  exact ⟨⟨⟨toV, @hhom⟩, hinj⟩⟩

private lemma exists_nonRootCover_of_tPower_free {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r s s' t : ℕ} (ht2 : 2 ≤ t) (hfree : (tPower r s s' t).Free G)
    {x : Fin r × Fin s → V} {w : Fin s' → V} (ℱ : Finset (LabelledTCopy G r s s'))
    (hx : ∀ φ ∈ ℱ, ∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j))
    (hw : ∀ φ ∈ ℱ, ∀ m : Fin s', φ (.extra m) = w m) :
    ∃ R : Finset V, #R ≤ (t - 1) * (r + 1) ∧ ∀ φ ∈ ℱ, ¬ Disjoint (nonRootImage φ) R := by
  classical
  let PSet : Finset (Finset (LabelledTCopy G r s s')) :=
    ℱ.powerset.filter fun ℒ ↦ (ℒ : Set (LabelledTCopy G r s s')).PairwiseDisjoint nonRootImage
  have hPSet_ne : PSet.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset ℱ, by rw [Finset.coe_empty]; exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨ℒ, hℒ_mem, hℒ_max⟩ := Finset.exists_max_image PSet Finset.card hPSet_ne
  obtain ⟨hℒ_sub, hℒ_disj⟩ := Finset.mem_filter.mp hℒ_mem; rw [Finset.mem_powerset] at hℒ_sub
  have hℒ_card_le : #ℒ ≤ t - 1 := by
    by_contra hlt; have htℒ : t ≤ #ℒ := by omega
    let eL : Fin #ℒ ≃ ℒ := (Finset.equivFin ℒ).symm
    let f (a : Fin t) : LabelledTCopy G r s s' := (eL (Fin.castLE htℒ a)).1
    have hf_mem : ∀ a : Fin t, f a ∈ ℒ := fun a ↦ (eL (Fin.castLE htℒ a)).2
    exact hfree (tPower_isContained_of_pairwiseDisjoint_nonRootImage (by omega) f
      (fun a ↦ hx (f a) (hℒ_sub (hf_mem a))) (fun a ↦ hw (f a) (hℒ_sub (hf_mem a)))
      (fun a₁ a₂ hne ↦ hℒ_disj (hf_mem a₁) (hf_mem a₂) fun heq ↦
        hne (Fin.castLE_injective htℒ (eL.injective (Subtype.ext heq)))))
  refine ⟨ℒ.biUnion nonRootImage, ?_, fun φ hφ hdisj ↦ ?_⟩
  · exact Finset.card_biUnion_le.trans
      ((Finset.sum_congr rfl fun ψ _ ↦ card_nonRootImage ψ).trans_le
        (by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hℒ_card_le))
  · have hφ_not_ℒ : φ ∉ ℒ := fun hφℒ ↦ Finset.disjoint_left.mp hdisj (mem_nonRootImage_center φ)
      (Finset.mem_biUnion.mpr ⟨φ, hφℒ, mem_nonRootImage_center φ⟩)
    have hins_mem : insert φ ℒ ∈ PSet := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hφ, hℒ_sub⟩), by
        rw [Finset.coe_insert]; exact hℒ_disj.insert fun ψ hψ _ ↦
          Disjoint.mono_right (Finset.subset_biUnion_of_mem nonRootImage hψ) hdisj⟩
    have hle := hℒ_max (insert φ ℒ) hins_mem
    rw [Finset.card_insert_of_notMem hφ_not_ℒ] at hle; omega

private lemma card_filter_center_eq_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s s' M : ℕ} {x : Fin r × Fin s → V}
    {w : Fin s' → V} (ℱ : Finset (LabelledTCopy G r s s'))
    (hℱ : ∀ φ ∈ ℱ, IsNiceTCopy G M φ ∧ (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j)) ∧
      (∀ m : Fin s', φ (.extra m) = w m)) (u : V) :
    #(ℱ.filter fun φ ↦ φ .center = u) ≤ M ^ r := by
  let ℱu := ℱ.filter fun φ ↦ φ .center = u; change #ℱu ≤ M ^ r
  by_cases hne : ℱu.Nonempty
  · obtain ⟨φ₀, hφ₀⟩ := hne
    let S (i : Fin r) : Finset V := insert u (Finset.univ.image fun j : Fin s ↦ x (i, j))
    have hbranch_eq : ∀ φ ∈ ℱu, ∀ i : Fin r, branchLeafSetT φ i = S i := fun φ hφ i ↦ by
      obtain ⟨hφ_mem, hφ_cen⟩ := Finset.mem_filter.mp hφ
      change insert (φ .center) (Finset.univ.image fun j : Fin s ↦ φ (.leaf i j)) = S i
      simp only [S, hφ_cen, (hℱ φ hφ_mem).2.1]
    have hS_lt : ∀ i : Fin r, #(commonNeighbors G (S i)) ≤ M := fun i ↦ by
      have hlight := (isNiceTCopy_iff G).mp (hℱ φ₀ (Finset.mem_filter.mp hφ₀).1).1 i
      rw [hbranch_eq φ₀ hφ₀ i, isLightStar_iff] at hlight; exact hlight.2.2.le
    let midTuple (φ : LabelledTCopy G r s s') : Fin r → V := fun i ↦ φ (.mid i)
    have hmaps : ∀ φ ∈ ℱu, midTuple φ ∈ Fintype.piFinset fun i ↦ commonNeighbors G (S i) :=
      fun φ hφ ↦ Fintype.mem_piFinset.mpr fun i ↦ by
        rw [← hbranch_eq φ hφ i, mem_commonNeighbors_iff]
        exact fun z hz ↦ (G.mem_neighborFinset _ _).mp (branchLeafSetT_subset_neighborFinset φ i hz)
    have hinj : (ℱu : Set (LabelledTCopy G r s s')).InjOn midTuple := fun φ₁ hφ₁ φ₂ hφ₂ h ↦ by
      obtain ⟨h₁_mem, h₁_cen⟩ := Finset.mem_filter.mp hφ₁
      obtain ⟨h₂_mem, h₂_cen⟩ := Finset.mem_filter.mp hφ₂
      ext z; cases z with
      | center => rw [h₁_cen, h₂_cen] | mid i => exact congrFun h i
      | leaf i j => rw [(hℱ φ₁ h₁_mem).2.1 i j, (hℱ φ₂ h₂_mem).2.1 i j]
      | extra m => rw [(hℱ φ₁ h₁_mem).2.2 m, (hℱ φ₂ h₂_mem).2.2 m]
    exact (Finset.card_le_card_of_injOn midTuple hmaps hinj).trans
      ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ M fun i _ ↦ hS_lt i).trans_eq (by simp)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

private lemma center_image_subset_commonBranchLocusWithExtra
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' M : ℕ} {x : Fin r × Fin s → V} {w : Fin s' → V} (ℱ : Finset (LabelledTCopy G r s s'))
    (hℱ : ∀ φ ∈ ℱ, IsNiceTCopy G M φ ∧ (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j)) ∧
      (∀ m : Fin s', φ (.extra m) = w m))
    {v : V} {k : Fin r} {φ : LabelledTCopy G r s s'} (hφ_mem : φ ∈ ℱ) (hφ_mid : φ (.mid k) = v) :
    ((ℱ.filter fun ψ ↦ ψ (.mid k) = v).image fun ψ ↦ ψ .center) ⊆
      (commonBranchLocusWithExtra G (omitBranchLeavesT φ k) (extraLeaves φ)).filter
        fun u ↦ G.Adj (φ (.mid k)) u := by
  obtain ⟨_, hφ_x, hφ_w⟩ := hℱ φ hφ_mem
  intro u hu; obtain ⟨ψ, hψ_filt, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hψ_mem, hψ_mid⟩ := Finset.mem_filter.mp hψ_filt; obtain ⟨_, hψ_x, hψ_w⟩ := hℱ ψ hψ_mem
  rw [Finset.mem_filter, hφ_mid, ← hψ_mid]
  refine ⟨(mem_commonBranchLocusWithExtra_iff G).mpr
    ⟨fun m ↦ ?_, fun i ↦ ψ (.mid (skipBranch k i)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ψ.toHom.map_adj (treeRootedGraph_adj_mid_center k)⟩
  · rw [extraLeaves_apply, hφ_w m, ← hψ_w m]
    exact ⟨fun h ↦ absurd (ψ.injective h) (by simp),
      ψ.toHom.map_adj (treeRootedGraph_adj_center_extra m)⟩
  · exact fun _ _ h ↦ skipBranch_injective k (TreeRootedVertex.mid.inj (ψ.injective h))
  · exact fun _ h ↦ absurd (ψ.injective h) (by simp)
  · intro p h; rw [omitBranchLeavesT_apply, hφ_x, ← hψ_x] at h
    exact absurd (ψ.injective h) (by simp)
  · intro i p h; rw [omitBranchLeavesT_apply, hφ_x, ← hψ_x] at h
    exact absurd (ψ.injective h) (by simp)
  · intro i m h; rw [extraLeaves_apply, hφ_w m, ← hψ_w m] at h
    exact absurd (ψ.injective h) (by simp)
  · exact fun _ ↦ ψ.toHom.map_adj (treeRootedGraph_adj_center_mid _)
  · intro i j; rw [omitBranchLeavesT_apply, hφ_x, ← hψ_x]
    exact ψ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf _ _ j).mpr rfl)

/-- If a $T_{r,s,s'}^t$-free graph `G` has at least `C` nice labelled copies of $T_{r,s,s'}$
mapping all leaves to fixed vertices `(x, w)`, then for some branch index `k : Fin r`, at least a
`c`-fraction of those copies are `(c, k)`-rich. -/
theorem exists_richTCopy_of_fixed_leaves
    {r s t : ℕ} (s' : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (tPower r s s' t).Free G → ∀ (x : Fin r × Fin s → V) (w : Fin s' → V),
          let M := Fintype.card (RootedPowerVertex (treeRootSet r s s') t)
          let ℱ : Finset (LabelledTCopy G r s s') := by
            classical let _ := Fintype.ofFinite (LabelledTCopy G r s s')
            exact Finset.univ.filter fun φ : LabelledTCopy G r s s' ↦ IsNiceTCopy G M φ ∧
              (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j)) ∧
              (∀ m : Fin s', φ (.extra m) = w m)
          C ≤ (#ℱ : ℝ) → ∃ k : Fin r,
            c * (#ℱ : ℝ) ≤ (#(ℱ.filter fun φ ↦ IsRichCopyWithExtra G M c k φ) : ℝ) := by
  let _ := hs; let M₀ := Fintype.card (RootedPowerVertex (treeRootSet r s s') t)
  have hM₀_pos : 0 < M₀ :=
    Fintype.card_pos_iff.mpr ⟨.inr (⟨0, ht⟩, ⟨.center, mem_treeRootSet_center⟩)⟩
  let D : ℕ := max 1 (t - 1) * (r + 1) ^ 2 * M₀ ^ r
  have hD_pos : 0 < D := by
    have : 0 < max 1 (t - 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _); positivity
  let c : ℝ := 1 / (D : ℝ); let C : ℝ := (D : ℝ) + 1
  refine ⟨c, by positivity, C, by positivity, fun {V} _ _ G _ hfree x w ↦ ?_⟩
  intro M ℱ hC; have hM_eq : M = M₀ := rfl
  have hℱ_mem : ∀ φ, φ ∈ ℱ ↔ IsNiceTCopy G M φ ∧
      (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j)) ∧
      (∀ m : Fin s', φ (.extra m) = w m) := fun φ ↦ by classical simp [ℱ]
  have hℱ_prop : ∀ φ ∈ ℱ, IsNiceTCopy G M φ ∧
      (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j)) ∧
      (∀ m : Fin s', φ (.extra m) = w m) := fun φ hφ ↦ (hℱ_mem φ).mp hφ
  have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp
    (by exact_mod_cast (show (1 : ℝ) ≤ (#ℱ : ℝ) by linarith [show (0 : ℝ) ≤ D by positivity]))
  by_cases ht1 : t = 1
  · obtain ⟨φ₀, hφ₀⟩ := hℱ_ne; obtain ⟨_, hx₀, hw₀⟩ := hℱ_prop φ₀ hφ₀; subst ht1
    exact False.elim (hfree (tPower_isContained_of_pairwiseDisjoint_nonRootImage le_rfl
      (fun _ ↦ φ₀) (fun _ ↦ hx₀) (fun _ ↦ hw₀)
      (fun a₁ a₂ hne ↦ absurd (Subsingleton.elim a₁ a₂) hne)))
  · have hD_eq : D = (t - 1) * (r + 1) ^ 2 * M ^ r := by
      rw [hM_eq]; dsimp only [D]; rw [max_eq_right (by omega)]
    obtain ⟨R, hR_card, hhit⟩ := exists_nonRootCover_of_tPower_free (by omega) hfree ℱ
      (fun φ hφ ↦ (hℱ_prop φ hφ).2.1) (fun φ hφ ↦ (hℱ_prop φ hφ).2.2)
    let IdxSet : Finset (V × Option (Fin r)) := R ×ˢ Finset.univ
    have hIdx_card : #IdxSet ≤ (t - 1) * (r + 1) ^ 2 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ hR_card).trans_eq (by ring)
    have hℱ_sub_biUnion :
        ℱ ⊆ IdxSet.biUnion fun p ↦ ℱ.filter fun φ ↦ φ (nonRootVertex p.2) = p.1 := fun φ hφ ↦ by
      obtain ⟨v, hv_non, hvR⟩ := Finset.not_disjoint_iff.mp (hhit φ hφ)
      obtain ⟨idx, hidx⟩ := exists_nonRootVertex_eq_of_mem_nonRootImage hv_non
      exact Finset.mem_biUnion.mpr ⟨(v, idx), Finset.mem_product.mpr ⟨hvR, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨hφ, hidx⟩⟩
    have hIdx_ne : IdxSet.Nonempty := by
      obtain ⟨φ₀, hφ₀⟩ := hℱ_ne; obtain ⟨p, hp, _⟩ := Finset.mem_biUnion.mp (hℱ_sub_biUnion hφ₀)
      exact ⟨p, hp⟩
    obtain ⟨p₀, _, hp₀_max⟩ := Finset.exists_max_image IdxSet
      (fun p ↦ #(ℱ.filter fun φ ↦ φ (nonRootVertex p.2) = p.1)) hIdx_ne
    have hℱ_le_p₀ :
        #ℱ ≤ (t - 1) * (r + 1) ^ 2 * #(ℱ.filter fun φ ↦ φ (nonRootVertex p₀.2) = p₀.1) :=
      (Finset.card_le_card hℱ_sub_biUnion).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun p hp ↦ hp₀_max p hp).trans
          (by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hIdx_card)))
    rcases hp₀ : p₀.2 with _ | k
    · rw [hp₀] at hℱ_le_p₀
      have hℱ_le_DR : (#ℱ : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (by
        rw [hD_eq]; exact hℱ_le_p₀.trans
          (Nat.mul_le_mul_left _ (card_filter_center_eq_le ℱ hℱ_prop p₀.1)))
      linarith [show C = (D : ℝ) + 1 from rfl]
    · rw [hp₀] at hℱ_le_p₀; refine ⟨k, ?_⟩
      let ℱvk := ℱ.filter fun φ ↦ φ (.mid k) = p₀.1; let U := ℱvk.image fun φ ↦ φ .center
      have hℱvk_sub : ℱvk ⊆ U.biUnion fun u ↦ ℱ.filter fun φ ↦ φ .center = u := fun φ hφ ↦
        Finset.mem_biUnion.mpr ⟨φ .center, Finset.mem_image_of_mem _ hφ,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hφ).1, rfl⟩⟩
      have hℱvk_le : #ℱvk ≤ #U * M ^ r :=
        (Finset.card_le_card hℱvk_sub).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun u _ ↦ card_filter_center_eq_le ℱ hℱ_prop u).trans_eq (by simp)))
      have hℱ_le_DU : #ℱ ≤ D * #U :=
        hℱ_le_p₀.trans ((Nat.mul_le_mul_left _ hℱvk_le).trans_eq (by rw [hD_eq]; ring))
      have hcℱ_le_U : c * (#ℱ : ℝ) ≤ (#U : ℝ) := by
        dsimp only [c]; rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hD_pos), mul_comm]
        exact_mod_cast hℱ_le_DU
      have hℱvk_rich : ℱvk ⊆ ℱ.filter fun φ ↦ IsRichCopyWithExtra G M c k φ := fun φ hφ ↦ by
        obtain ⟨hφ_mem, hφ_mid⟩ := Finset.mem_filter.mp hφ
        obtain ⟨hφ_nice, hφ_x, hφ_w⟩ := hℱ_prop φ hφ_mem
        refine Finset.mem_filter.mpr ⟨hφ_mem, (isRichCopyWithExtra_iff G).mpr ⟨hφ_nice, ?_⟩⟩
        have hsame_eq : niceTCopiesWithSameLeaves G M φ = ℱ := by
          ext ψ; rw [mem_niceTCopiesWithSameLeaves_iff, hℱ_mem]; simp only [hφ_x, hφ_w]
        rw [hsame_eq]; exact hcℱ_le_U.trans (Nat.cast_le.mpr (Finset.card_le_card
          (center_image_subset_commonBranchLocusWithExtra ℱ hℱ_prop hφ_mem hφ_mid)))
      exact (hcℱ_le_U.trans (Nat.cast_le.mpr Finset.card_image_le)).trans
        (Nat.cast_le.mpr (Finset.card_le_card hℱvk_rich))

/-- If an $F_{r,s}^t$-free graph `G` has at least `C` nice labelled copies of $F_{r,s}$ mapping
all leaves to fixed vertices `x`, then for some branch index `k : Fin r`, at least a `c`-fraction
of those copies are `(c, k)`-rich. -/
theorem exists_richCopy_of_fixed_leaves
    {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (fPower r s t).Free G → ∀ (x : Fin r × Fin s → V),
          let M := Fintype.card (RootedPowerVertex (fRootSet r s) t)
          let ℱ : Finset (LabelledFCopy G r s) := by
            classical let _ := Fintype.ofFinite (LabelledFCopy G r s)
            exact Finset.univ.filter fun φ : LabelledFCopy G r s ↦
              IsNiceCopy G M φ ∧ ∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j)
          C ≤ (#ℱ : ℝ) →
          ∃ k : Fin r,
            c * (#ℱ : ℝ) ≤ (#(ℱ.filter fun φ ↦ IsRichCopy G M c k φ) : ℝ) := by
  obtain ⟨c, hc, C, hC, hT⟩ := exists_richTCopy_of_fixed_leaves 0 hr hs ht
  refine ⟨c, hc, C, hC, fun {V} _ _ G _ hfree x ↦ ?_⟩
  intro M ℱ hCℱ
  let ℱT : Finset (LabelledTCopy G r s 0) := by
    classical let _ := Fintype.ofFinite (LabelledTCopy G r s 0)
    exact Finset.univ.filter fun φ : LabelledTCopy G r s 0 ↦
      IsNiceTCopy G M φ ∧ (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j)) ∧
        (∀ m : Fin 0, φ (.extra m) = Fin.elim0 m)
  have hℱ_eq : ℱ = ℱT := by
    classical ext φ
    simp only [ℱ, ℱT, Finset.mem_filter, Finset.mem_univ, true_and, isNiceCopy_iff_isNiceTCopy]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun m ↦ m.elim0⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  have hT_inst : C ≤ (#ℱT : ℝ) →
      ∃ k : Fin r, c * (#ℱT : ℝ) ≤ (#(ℱT.filter fun φ ↦ IsRichCopyWithExtra G M c k φ) : ℝ) :=
    hT G hfree x Fin.elim0
  obtain ⟨k, hk⟩ := hT_inst (by rwa [← hℱ_eq])
  refine ⟨k, ?_⟩
  rwa [show (ℱ.filter fun φ ↦ IsRichCopy G M c k φ) =
      (ℱT.filter fun φ ↦ IsRichCopyWithExtra G M c k φ) by
    rw [hℱ_eq]; exact Finset.filter_congr fun φ _ ↦ isRichCopy_iff_isRichCopyWithExtra_zero φ,
    hℱ_eq]

/-! ### 4. Branch-Swap Symmetry and Partition of Labelled Copies -/

private lemma one_sub_mul_le_pow_aux {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
      have hmul :=
        mul_le_mul_of_nonneg_right (one_sub_mul_le_pow_aux hx0 hx1 m) (sub_nonneg.mpr hx1)
      have hid : (1 - (m : ℝ) * x) * (1 - x) = 1 - ((m : ℝ) + 1) * x + (m : ℝ) * x ^ 2 := by ring
      rw [pow_succ]; push_cast; linarith [hmul, hid, show 0 ≤ (m : ℝ) * x ^ 2 by positivity]

private lemma nat_choose_le_pow_aux (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h := Nat.descFactorial_le_pow n k; rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact (le_mul_of_one_le_left (Nat.zero_le _) (Nat.factorial_pos k)).trans h

private lemma choose_le_rpow_aux {n k : ℕ} {B : ℝ} (h : (n : ℝ) ≤ B) : (n.choose k : ℝ) ≤ B ^ k :=
  (by exact_mod_cast nat_choose_le_pow_aux n k : (n.choose k : ℝ) ≤ (n : ℝ) ^ k).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h k)

private def unskipBranch {r : ℕ} (hr : 1 ≤ r) (k a : Fin r) (ha : a ≠ k) : Fin (r - 1) :=
  ⟨if a.1 < k.1 then a.1 else a.1 - 1, by
    let _ := hr; have := a.isLt; have := k.isLt; have : a.1 ≠ k.1 := fun h ↦ ha (Fin.ext h)
    split_ifs <;> omega⟩

private lemma skipBranch_unskipBranch {r : ℕ} (hr : 1 ≤ r) (k a : Fin r) (ha : a ≠ k) :
    skipBranch k (unskipBranch hr k a ha) = a := by
  ext; change (if (if a.1 < k.1 then a.1 else a.1 - 1) < k.1 then
    (if a.1 < k.1 then a.1 else a.1 - 1) else (if a.1 < k.1 then a.1 else a.1 - 1) + 1) = a.1
  have := a.isLt; have := k.isLt; have : a.1 ≠ k.1 := fun h ↦ ha (Fin.ext h); split_ifs <;> omega

private lemma unskipBranch_skipBranch {r : ℕ} (hr : 1 ≤ r) (k : Fin r) (i : Fin (r - 1)) :
    unskipBranch hr k (skipBranch k i) (skipBranch_ne k i) = i := by
  ext; change (if (if i.1 < k.1 then i.1 else i.1 + 1) < k.1 then
    (if i.1 < k.1 then i.1 else i.1 + 1) else (if i.1 < k.1 then i.1 else i.1 + 1) - 1) = i.1
  have := i.isLt; have := k.isLt; split_ifs <;> omega

private lemma swap_skipBranch_ne {r : ℕ} (k₁ k₂ : Fin r) (i : Fin (r - 1)) :
    Equiv.swap k₁ k₂ (skipBranch k₂ i) ≠ k₁ := fun h ↦ by
  have h2 := congrArg (Equiv.swap k₁ k₂) h
  rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h2; exact skipBranch_ne k₂ i h2

private lemma unskipBranch_eq_of_eq_skipBranch {r : ℕ} (hr : 1 ≤ r) {k a : Fin r} (ha : a ≠ k)
    {i : Fin (r - 1)} (he : a = skipBranch k i) : unskipBranch hr k a ha = i := by
  subst he; exact unskipBranch_skipBranch hr k i

private lemma unskip_swap_invol {r : ℕ} (hr : 1 ≤ r) (k₁ k₂ : Fin r) (i : Fin (r - 1)) :
    unskipBranch hr k₂ (Equiv.swap k₂ k₁ (skipBranch k₁
      (unskipBranch hr k₁ (Equiv.swap k₁ k₂ (skipBranch k₂ i)) (swap_skipBranch_ne k₁ k₂ i))))
      (swap_skipBranch_ne k₂ k₁ _) = i :=
  unskipBranch_eq_of_eq_skipBranch hr _
    (by rw [skipBranch_unskipBranch, Equiv.swap_comm k₂ k₁, Equiv.swap_apply_self])

private def branchPerm {r : ℕ} (hr : 1 ≤ r) (k₁ k₂ : Fin r) : Fin (r - 1) ≃ Fin (r - 1) where
  toFun i := unskipBranch hr k₁ (Equiv.swap k₁ k₂ (skipBranch k₂ i)) (swap_skipBranch_ne k₁ k₂ i)
  invFun i := unskipBranch hr k₂ (Equiv.swap k₂ k₁ (skipBranch k₁ i)) (swap_skipBranch_ne k₂ k₁ i)
  left_inv i := unskip_swap_invol hr k₁ k₂ i
  right_inv i := unskip_swap_invol hr k₂ k₁ i

private lemma skipBranch_branchPerm {r : ℕ} (hr : 1 ≤ r) (k₁ k₂ : Fin r) (i : Fin (r - 1)) :
    skipBranch k₁ (branchPerm hr k₁ k₂ i) = Equiv.swap k₁ k₂ (skipBranch k₂ i) :=
  skipBranch_unskipBranch hr k₁ _ (swap_skipBranch_ne k₁ k₂ i)

private lemma commonBranchLocusWithExtra_perm
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' : ℕ} (π : Fin (r - 1) ≃ Fin (r - 1)) (x : Fin (r - 1) × Fin s → V) (w : Fin s' → V) :
    commonBranchLocusWithExtra G (fun p ↦ x (π p.1, p.2)) w = commonBranchLocusWithExtra G x w := by
  have hsub : ∀ (σ : Fin (r - 1) ≃ Fin (r - 1)) (y : Fin (r - 1) × Fin s → V),
      commonBranchLocusWithExtra G y w ⊆
        commonBranchLocusWithExtra G (fun p ↦ y (σ p.1, p.2)) w := fun σ y u hu ↦ by
    rw [mem_commonBranchLocusWithExtra_iff] at hu ⊢
    rcases hu with ⟨hwu, v, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩
    exact ⟨hwu, v ∘ σ, hv1.comp σ.injective, fun i ↦ hv2 (σ i), fun p ↦ hv3 (σ p.1, p.2),
      fun i p ↦ hv4 (σ i) (σ p.1, p.2), fun i m ↦ hv5 (σ i) m, fun i ↦ hv6 (σ i),
      fun i j ↦ hv7 (σ i) j⟩
  exact Finset.Subset.antisymm (by simpa using hsub π.symm (fun p ↦ x (π p.1, p.2))) (hsub π x)

private def swapTreeVertex {r s s' : ℕ} (k₁ k₂ : Fin r) :
    TreeRootedVertex r s s' → TreeRootedVertex r s s'
  | .center => .center | .mid i => .mid (Equiv.swap k₁ k₂ i)
  | .leaf i j => .leaf (Equiv.swap k₁ k₂ i) j | .extra m => .extra m

private lemma swapTreeVertex_invol {r s s' : ℕ} (k₁ k₂ : Fin r) (u : TreeRootedVertex r s s') :
    swapTreeVertex k₁ k₂ (swapTreeVertex k₁ k₂ u) = u := by cases u <;> simp [swapTreeVertex]

private lemma swapTreeVertex_map_adj {r s s' : ℕ} (k₁ k₂ : Fin r)
    {u v : TreeRootedVertex r s s'} (h : (treeRootedGraph r s s').Adj u v) :
    (treeRootedGraph r s s').Adj (swapTreeVertex k₁ k₂ u) (swapTreeVertex k₁ k₂ v) := by
  cases u <;> cases v <;> first | trivial | exact congrArg (Equiv.swap k₁ k₂) h

private def swapBranchesTCopy {V : Type*} {G : SimpleGraph V} {r s s' : ℕ}
    (k₁ k₂ : Fin r) (φ : LabelledTCopy G r s s') : LabelledTCopy G r s s' where
  toHom :=
    { toFun := fun u ↦ φ (swapTreeVertex k₁ k₂ u)
      map_rel' := fun hadj ↦ φ.toHom.map_adj (swapTreeVertex_map_adj k₁ k₂ hadj) }
  injective' u v h := by
    rw [← swapTreeVertex_invol k₁ k₂ u, ← swapTreeVertex_invol k₁ k₂ v, φ.injective h]

@[simp]
private lemma swapBranchesTCopy_apply {V : Type*} {G : SimpleGraph V} {r s s' : ℕ}
    (k₁ k₂ : Fin r) (φ : LabelledTCopy G r s s') (u : TreeRootedVertex r s s') :
    swapBranchesTCopy k₁ k₂ φ u = φ (swapTreeVertex k₁ k₂ u) := rfl

private lemma swapBranchesTCopy_invol {V : Type*} {G : SimpleGraph V} {r s s' : ℕ}
    (k₁ k₂ : Fin r) (φ : LabelledTCopy G r s s') :
    swapBranchesTCopy k₁ k₂ (swapBranchesTCopy k₁ k₂ φ) = φ := by
  ext u; simp [swapTreeVertex_invol]

private lemma swapBranchesTCopy_inj {V : Type*} {G : SimpleGraph V} {r s s' : ℕ}
    (k₁ k₂ : Fin r) {φ₁ φ₂ : LabelledTCopy G r s s'}
    (h : swapBranchesTCopy k₁ k₂ φ₁ = swapBranchesTCopy k₁ k₂ φ₂) : φ₁ = φ₂ := by
  simpa only [swapBranchesTCopy_invol] using congrArg (swapBranchesTCopy k₁ k₂) h

private lemma branchLeafSetT_swapBranchesTCopy {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {r s s' : ℕ} (k₁ k₂ : Fin r) (φ : LabelledTCopy G r s s') (i : Fin r) :
    branchLeafSetT (swapBranchesTCopy k₁ k₂ φ) i = branchLeafSetT φ (Equiv.swap k₁ k₂ i) := by
  change insert (swapBranchesTCopy k₁ k₂ φ .center)
      (Finset.univ.image fun j : Fin s ↦ swapBranchesTCopy k₁ k₂ φ (.leaf i j)) =
    insert (φ .center) (Finset.univ.image fun j : Fin s ↦ φ (.leaf (Equiv.swap k₁ k₂ i) j))
  simp [swapTreeVertex]

private lemma isNiceTCopy_swapBranchesTCopy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s s' M : ℕ}
    (k₁ k₂ : Fin r) (φ : LabelledTCopy G r s s') :
    IsNiceTCopy G M (swapBranchesTCopy k₁ k₂ φ) ↔ IsNiceTCopy G M φ := by
  have hdir : ∀ ψ : LabelledTCopy G r s s',
      IsNiceTCopy G M ψ → IsNiceTCopy G M (swapBranchesTCopy k₁ k₂ ψ) := fun ψ h ↦
    (isNiceTCopy_iff G).mpr fun i ↦ by
      rw [branchLeafSetT_swapBranchesTCopy, swapBranchesTCopy_apply, swapTreeVertex]
      exact (isNiceTCopy_iff G).mp h (Equiv.swap k₁ k₂ i)
  exact ⟨fun h ↦ by simpa only [swapBranchesTCopy_invol] using hdir _ h, hdir φ⟩

private lemma card_niceTCopiesWithSameLeaves_swapBranchesTCopy
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' M : ℕ} (k₁ k₂ : Fin r) (φ : LabelledTCopy G r s s') :
    #(niceTCopiesWithSameLeaves G M (swapBranchesTCopy k₁ k₂ φ)) =
      #(niceTCopiesWithSameLeaves G M φ) := by
  symm; refine Finset.card_bij (fun ψ _ ↦ swapBranchesTCopy k₁ k₂ ψ) ?_
    (fun _ _ _ _ ↦ swapBranchesTCopy_inj k₁ k₂) ?_
  · intro ψ hψ; rw [mem_niceTCopiesWithSameLeaves_iff] at hψ ⊢
    exact ⟨(isNiceTCopy_swapBranchesTCopy k₁ k₂ ψ).mpr hψ.1,
      fun i j ↦ by simp only [swapBranchesTCopy_apply, swapTreeVertex]; exact hψ.2.1 _ j,
      fun m ↦ by simp only [swapBranchesTCopy_apply, swapTreeVertex]; exact hψ.2.2 m⟩
  · intro ψ hψ; refine ⟨swapBranchesTCopy k₁ k₂ ψ, ?_, swapBranchesTCopy_invol k₁ k₂ ψ⟩
    rw [mem_niceTCopiesWithSameLeaves_iff] at hψ ⊢
    exact ⟨(isNiceTCopy_swapBranchesTCopy k₁ k₂ ψ).mpr hψ.1,
      fun i j ↦ by simpa [swapTreeVertex] using hψ.2.1 (Equiv.swap k₁ k₂ i) j,
      fun m ↦ by simpa [swapTreeVertex] using hψ.2.2 m⟩

private lemma isRichCopyWithExtra_swapBranchesTCopy
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' M : ℕ} (hr : 1 ≤ r) {c : ℝ} (k₁ k₂ : Fin r) (φ : LabelledTCopy G r s s') :
    IsRichCopyWithExtra G M c k₂ (swapBranchesTCopy k₁ k₂ φ) ↔
      IsRichCopyWithExtra G M c k₁ φ := by
  rw [isRichCopyWithExtra_iff, isRichCopyWithExtra_iff,
    isNiceTCopy_swapBranchesTCopy, card_niceTCopiesWithSameLeaves_swapBranchesTCopy]
  have homit : omitBranchLeavesT (swapBranchesTCopy k₁ k₂ φ) k₂ =
      fun p ↦ omitBranchLeavesT φ k₁ (branchPerm hr k₁ k₂ p.1, p.2) := funext fun p ↦ by
    rw [omitBranchLeavesT_apply, omitBranchLeavesT_apply, swapBranchesTCopy_apply,
      swapTreeVertex, skipBranch_branchPerm]
  have hextra : extraLeaves (swapBranchesTCopy k₁ k₂ φ) = extraLeaves φ := funext fun m ↦ by
    rw [extraLeaves_apply, extraLeaves_apply, swapBranchesTCopy_apply, swapTreeVertex]
  rw [homit, hextra, commonBranchLocusWithExtra_perm (branchPerm hr k₁ k₂),
    show swapBranchesTCopy k₁ k₂ φ (.mid k₂) = φ (.mid k₁) by simp [swapTreeVertex]]

private lemma card_richTCopies_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s s' : ℕ} (hr : 1 ≤ r) (M : ℕ) (c : ℝ)
    (k₁ k₂ : Fin r) :
    #(richTCopies (s := s) (s' := s') G M c k₁) = #(richTCopies (s := s) (s' := s') G M c k₂) := by
  refine Finset.card_bij (fun φ _ ↦ swapBranchesTCopy k₁ k₂ φ) ?_
    (fun _ _ _ _ ↦ swapBranchesTCopy_inj k₁ k₂) ?_
  · intro φ hφ; rw [mem_richTCopies_iff] at hφ ⊢
    exact (isRichCopyWithExtra_swapBranchesTCopy hr k₁ k₂ φ).mpr hφ
  · intro ψ hψ; refine ⟨swapBranchesTCopy k₁ k₂ ψ, ?_, swapBranchesTCopy_invol k₁ k₂ ψ⟩
    rw [mem_richTCopies_iff] at hψ ⊢
    exact (isRichCopyWithExtra_swapBranchesTCopy hr k₁ k₂ _).mp (by rwa [swapBranchesTCopy_invol])

private noncomputable def allTCopies {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r s s' : ℕ) : Finset (LabelledTCopy G r s s') := by
  classical let _ := Fintype.ofFinite (LabelledTCopy G r s s'); exact Finset.univ

private lemma mem_allTCopies {V : Type*} [Fintype V] {G : SimpleGraph V} {r s s' : ℕ}
    (φ : LabelledTCopy G r s s') : φ ∈ allTCopies G r s s' := by classical simp [allTCopies]

private noncomputable def niceTCopies {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r s s' M : ℕ) : Finset (LabelledTCopy G r s s') :=
  (allTCopies G r s s').filter fun φ ↦ IsNiceTCopy G M φ

private noncomputable def badBranchTCopies {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r s s' M : ℕ) (k : Fin r) :
    Finset (LabelledTCopy G r s s') :=
  (allTCopies G r s s').filter fun φ ↦ IsHeavyStar G s M (φ (.mid k)) (branchLeafSetT φ k)

private lemma card_badBranchTCopies_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s s' M : ℕ} (k₁ k₂ : Fin r) :
    #(badBranchTCopies G r s s' M k₁) = #(badBranchTCopies G r s s' M k₂) := by
  refine Finset.card_bij (fun φ _ ↦ swapBranchesTCopy k₁ k₂ φ) ?_
    (fun _ _ _ _ ↦ swapBranchesTCopy_inj k₁ k₂) ?_
  · intro φ hφ; refine Finset.mem_filter.mpr ⟨mem_allTCopies _, ?_⟩
    simpa [branchLeafSetT_swapBranchesTCopy, swapTreeVertex] using (Finset.mem_filter.mp hφ).2
  · intro ψ hψ; refine ⟨swapBranchesTCopy k₁ k₂ ψ, Finset.mem_filter.mpr ⟨mem_allTCopies _, ?_⟩,
      swapBranchesTCopy_invol k₁ k₂ ψ⟩
    simpa [branchLeafSetT_swapBranchesTCopy, swapTreeVertex] using (Finset.mem_filter.mp hψ).2

private lemma card_allTCopies_le_nice_add_bad {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s s' M : ℕ} (hr : 1 ≤ r) :
    #(allTCopies G r s s') ≤
      #(niceTCopies G r s s' M) + r * #(badBranchTCopies G r s s' M ⟨0, hr⟩) := by
  have hsub : allTCopies G r s s' ⊆
      niceTCopies G r s s' M ∪ Finset.univ.biUnion (badBranchTCopies G r s s' M) := fun φ hφ ↦ by
    by_cases hnice : IsNiceTCopy G M φ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hφ, hnice⟩)
    · rw [isNiceTCopy_iff] at hnice; push Not at hnice; obtain ⟨k, hk⟩ := hnice
      rw [isLightStar_iff] at hk
      have h1 := branchLeafSetT_subset_neighborFinset φ k; have h2 := card_branchLeafSetT φ k
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
        Finset.mem_filter.mpr ⟨hφ, (isHeavyStar_iff G).mpr ⟨h1, h2, by
          by_contra hlt; exact hk ⟨h1, h2, Nat.lt_of_not_ge hlt⟩⟩⟩⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left Finset.card_biUnion_le _).trans_eq (by
      rw [Finset.sum_congr rfl fun k _ ↦ card_badBranchTCopies_eq G k ⟨0, hr⟩]; simp)))

/-! ### 5. Lower Bound on All Labelled Copies of $T_{r,s,s'}$ -/

private lemma card_sdiff_ge_real {V : Type*} [DecidableEq V] (S A : Finset V) :
    (#S : ℝ) - (#A : ℝ) ≤ (#(S \ A) : ℝ) := by
  have h1R : (#(S \ A) : ℝ) + (#(S ∩ A) : ℝ) = (#S : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter S A
  have h2R : (#(S ∩ A) : ℝ) ≤ (#A : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  linarith

private noncomputable def injDepPiFinset {V : Type*} [DecidableEq V] {m : ℕ}
    (S : Fin m → Finset V) : Finset (Fin m → V) := by
  classical exact (Fintype.piFinset S).filter Function.Injective

private lemma mem_injDepPiFinset {V : Type*} [DecidableEq V] {m : ℕ}
    {S : Fin m → Finset V} {f : Fin m → V} :
    f ∈ injDepPiFinset S ↔ (∀ i : Fin m, f i ∈ S i) ∧ Function.Injective f := by
  classical simp [injDepPiFinset, Fintype.mem_piFinset]

private lemma card_injDepPiFinset_ge {V : Type*} [DecidableEq V] :
    ∀ {m : ℕ} (S : Fin m → Finset V) {d : ℝ},
      0 ≤ d → (∀ i : Fin m, d + (m : ℝ) ≤ (#(S i) : ℝ)) → d ^ m ≤ (#(injDepPiFinset S) : ℝ)
  | 0, S, _, _, _ => by
      simp only [pow_zero]; exact_mod_cast Finset.card_pos.mpr
        ⟨Fin.elim0, mem_injDepPiFinset.mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | m + 1, S, d, hd0, hS => by
      let S_init : Fin m → Finset V := fun i ↦ S i.castSucc
      have ih := card_injDepPiFinset_ge S_init hd0 fun i ↦ by
        have hi := hS i.castSucc; push_cast at hi; linarith
      let σ := (injDepPiFinset S_init).sigma fun f ↦ S (Fin.last m) \ Finset.univ.image f
      have hσ_le : #σ ≤ #(injDepPiFinset S) := by
        refine Finset.card_le_card_of_injOn (fun fv ↦ Fin.snoc fv.1 fv.2) ?_ ?_
        · rintro ⟨f, v⟩ hfv; obtain ⟨hf, hv⟩ := Finset.mem_sigma.mp hfv
          obtain ⟨hf_mem, hf_inj⟩ := mem_injDepPiFinset.mp hf
          obtain ⟨hvS, hv_not⟩ := Finset.mem_sdiff.mp hv
          refine mem_injDepPiFinset.mpr
            ⟨fun i ↦ Fin.lastCases (by simpa only [Fin.snoc_last] using hvS)
              (fun j ↦ by simpa only [Fin.snoc_castSucc] using hf_mem j) i, fun i₁ i₂ ↦ ?_⟩
          refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;>
            refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ <;> intro h <;> dsimp only at h
          · rfl
          · rw [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact False.elim (hv_not (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, h.symm⟩))
          · rw [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact False.elim (hv_not (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, h⟩))
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
            exact congrArg Fin.castSucc (hf_inj h)
        · rintro ⟨f₁, v₁⟩ _ ⟨f₂, v₂⟩ _ h
          have hf : f₁ = f₂ := funext fun j ↦ by
            simpa only [Fin.snoc_castSucc] using congrFun h j.castSucc
          have hv : v₁ = v₂ := by simpa only [Fin.snoc_last] using congrFun h (Fin.last m)
          subst hf hv; rfl
      have hfib : ∀ f ∈ injDepPiFinset S_init,
          d ≤ (#(S (Fin.last m) \ Finset.univ.image f) : ℝ) := fun f _ ↦ by
        have himg : (#(Finset.univ.image f) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (Finset.card_image_le.trans (by simp))
        have hsdiff := card_sdiff_ge_real (S (Fin.last m)) (Finset.univ.image f)
        have hlast := hS (Fin.last m); push_cast at hlast; linarith
      calc
        d ^ (m + 1) = d ^ m * d := pow_succ d m
        _ ≤ (#(injDepPiFinset S_init) : ℝ) * d := mul_le_mul_of_nonneg_right ih hd0
        _ = ∑ _f ∈ injDepPiFinset S_init, d := by simp
        _ ≤ ∑ f ∈ injDepPiFinset S_init, (#(S (Fin.last m) \ Finset.univ.image f) : ℝ) :=
            Finset.sum_le_sum hfib
        _ = (#σ : ℝ) := by simp [σ, Finset.card_sigma]
        _ ≤ (#(injDepPiFinset S) : ℝ) := by exact_mod_cast hσ_le

private lemma card_allTCopies_ge
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {δ : ℝ} (hdeg : ∀ v : V, δ ≤ (G.degree v : ℝ))
    (hδ_large : 2 * ((r * s + r + s' : ℕ) : ℝ) * ((1 + r + r * s + s' : ℕ) : ℝ) ≤ δ) :
    (1 / 2 : ℝ) * (Fintype.card V : ℝ) * δ ^ (r * s + r + s') ≤ (#(allTCopies G r s s') : ℝ) := by
  classical
  let V_tree : ℕ := 1 + r + r * s + s'
  let e_edges : ℕ := r * s + r + s'
  have he_ge : 2 ≤ e_edges := by dsimp only [e_edges]; nlinarith
  have hV_pos : 0 < V_tree := by dsimp only [V_tree]; omega
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_large
  let d : ℝ := δ - (V_tree : ℝ)
  have hd0 : 0 ≤ d := by
    have : (2 : ℝ) ≤ (e_edges : ℝ) := by exact_mod_cast he_ge
    have : 1 * (V_tree : ℝ) ≤ 2 * (e_edges : ℝ) * (V_tree : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    dsimp only [d]; linarith
  let zwSet (y : V) : Finset (Fin (r + s') → V) :=
    injDepPiFinset fun _ : Fin (r + s') ↦ G.neighborFinset y
  let leafSet (y : V) (zw : Fin (r + s') → V) : Finset (Fin (r * s) → V) :=
    injDepPiFinset fun q : Fin (r * s) ↦
      G.neighborFinset (zw (Fin.castAdd s' (finProdFinEquiv.symm q).1)) \
        insert y (Finset.univ.image zw)
  let Tuples := (Finset.univ : Finset V).sigma fun y ↦ (zwSet y).sigma (leafSet y)
  have hTuples_ge : (Fintype.card V : ℝ) * d ^ e_edges ≤ (#Tuples : ℝ) := by
    have hzw_ge : ∀ y : V, d ^ (r + s') ≤ (#(zwSet y) : ℝ) := fun y ↦
      card_injDepPiFinset_ge _ hd0 fun _ ↦ by
        rw [card_neighborFinset_eq_degree]
        have hrV : ((r + s' : ℕ) : ℝ) ≤ (V_tree : ℝ) :=
          Nat.cast_le.mpr (by dsimp only [V_tree]; omega)
        dsimp only [d]; linarith [hdeg y]
    have hleaf_ge : ∀ y zw, d ^ (r * s) ≤ (#(leafSet y zw) : ℝ) := fun y zw ↦
      card_injDepPiFinset_ge _ hd0 fun q ↦ by
        let u := zw (Fin.castAdd s' (finProdFinEquiv.symm q).1)
        have hsdiff := card_sdiff_ge_real (G.neighborFinset u) (insert y (Finset.univ.image zw))
        rw [card_neighborFinset_eq_degree] at hsdiff
        have hexcl : #(insert y (Finset.univ.image zw)) ≤ 1 + (r + s') := by
          have h1 := Finset.card_insert_le y (Finset.univ.image zw)
          have h2 : #(Finset.univ.image zw) ≤ r + s' := Finset.card_image_le.trans (by simp)
          omega
        have hexclR : (#(insert y (Finset.univ.image zw)) : ℝ) ≤ ((1 + (r + s') : ℕ) : ℝ) :=
          Nat.cast_le.mpr hexcl
        have hV_eq : (V_tree : ℝ) = ((1 + (r + s') : ℕ) : ℝ) + ((r * s : ℕ) : ℝ) := by
          dsimp only [V_tree]; push_cast; ring
        dsimp only [d]; linarith [hdeg u]
    have hstep_y : ∀ y : V, d ^ (r + s') * d ^ (r * s) ≤ ∑ zw ∈ zwSet y, (#(leafSet y zw) : ℝ) :=
      fun y ↦ calc
        d ^ (r + s') * d ^ (r * s) ≤ (#(zwSet y) : ℝ) * d ^ (r * s) :=
          mul_le_mul_of_nonneg_right (hzw_ge y) (by positivity)
        _ = ∑ _zw ∈ zwSet y, d ^ (r * s) := by simp
        _ ≤ ∑ zw ∈ zwSet y, (#(leafSet y zw) : ℝ) := Finset.sum_le_sum fun zw _ ↦ hleaf_ge y zw
    rw [show (#Tuples : ℝ) = ∑ y : V, ∑ zw ∈ zwSet y, (#(leafSet y zw) : ℝ) by
      simp [Tuples, Finset.card_sigma, Nat.cast_sum]]
    calc
      (Fintype.card V : ℝ) * d ^ e_edges
        = ∑ _y : V, (d ^ (r + s') * d ^ (r * s)) := by
            rw [show e_edges = (r + s') + r * s by dsimp only [e_edges]; ring, pow_add]; simp
      _ ≤ ∑ y : V, ∑ zw ∈ zwSet y, (#(leafSet y zw) : ℝ) := Finset.sum_le_sum fun y _ ↦ hstep_y y
  have hTuples_le_all : #Tuples ≤ #(allTCopies G r s s') := by
    let mkCopy (t : {t // t ∈ Tuples}) : LabelledTCopy G r s s' := by
      rcases t with ⟨⟨y, zw, xf⟩, ht⟩
      obtain ⟨_, hzwx⟩ := Finset.mem_sigma.mp ht; obtain ⟨hzw, hxf⟩ := Finset.mem_sigma.mp hzwx
      obtain ⟨hzw_mem, hzw_inj⟩ := mem_injDepPiFinset.mp hzw
      obtain ⟨hxf_mem, hxf_inj⟩ := mem_injDepPiFinset.mp hxf
      have hy_zw : ∀ a, G.Adj y (zw a) := fun a ↦ (G.mem_neighborFinset _ _).mp (hzw_mem a)
      have hxf_prop : ∀ (i : Fin r) (j : Fin s),
          G.Adj (zw (Fin.castAdd s' i)) (xf (finProdFinEquiv (i, j))) ∧
          xf (finProdFinEquiv (i, j)) ≠ y ∧ ∀ a, xf (finProdFinEquiv (i, j)) ≠ zw a := fun i j ↦ by
        obtain ⟨hN, hnot⟩ := Finset.mem_sdiff.mp (hxf_mem (finProdFinEquiv (i, j)))
        rw [Equiv.symm_apply_apply] at hN; rw [Finset.mem_insert, not_or] at hnot
        exact ⟨(G.mem_neighborFinset _ _).mp hN, hnot.1, fun a ha ↦
          hnot.2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩)⟩
      let f : TreeRootedVertex r s s' → V
        | .center => y | .mid i => zw (Fin.castAdd s' i)
        | .leaf i j => xf (finProdFinEquiv (i, j)) | .extra m => zw (Fin.natAdd r m)
      have hcast_ne_nat : ∀ (i : Fin r) (m : Fin s'), Fin.castAdd s' i ≠ Fin.natAdd r m := by
        intro i m h; have hv := congrArg Fin.val h; simp at hv; omega
      have hf_hom : ∀ {u v}, (treeRootedGraph r s s').Adj u v → G.Adj (f u) (f v) := by
        intro u v hadj; cases u <;> cases v <;> try exact False.elim hadj
        all_goals first
          | exact hy_zw _
          | exact (hy_zw _).symm
          | (change _ = _ at hadj; subst hadj; exact (hxf_prop _ _).1)
          | (change _ = _ at hadj; subst hadj; exact (hxf_prop _ _).1.symm)
      have hf_inj : Function.Injective f := by
        intro u v h; cases u <;> cases v <;> dsimp only [f] at h
        all_goals first
          | rfl
          | exact False.elim (G.ne_of_adj (hy_zw _) h)
          | exact False.elim (G.ne_of_adj (hy_zw _) h.symm)
          | exact False.elim ((hxf_prop _ _).2.1 h)
          | exact False.elim ((hxf_prop _ _).2.1 h.symm)
          | exact False.elim ((hxf_prop _ _).2.2 _ h)
          | exact False.elim ((hxf_prop _ _).2.2 _ h.symm)
          | exact False.elim (hcast_ne_nat _ _ (hzw_inj h))
          | exact False.elim (hcast_ne_nat _ _ (hzw_inj h).symm)
          | exact congrArg TreeRootedVertex.mid (Fin.castAdd_injective _ _ (hzw_inj h))
          | exact congrArg TreeRootedVertex.extra (Fin.natAdd_injective _ _ (hzw_inj h))
          | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective (hxf_inj h)); rfl)
      exact ⟨⟨f, @hf_hom⟩, hf_inj⟩
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn mkCopy (fun _ _ ↦ mem_allTCopies _) ?_
    rintro ⟨⟨y₁, zw₁, xf₁⟩, _⟩ _ ⟨⟨y₂, zw₂, xf₂⟩, _⟩ _ h
    obtain rfl : y₁ = y₂ := congrArg (fun φ : LabelledTCopy G r s s' ↦ φ .center) h
    obtain rfl : zw₁ = zw₂ := funext fun a ↦ by
      by_cases ha : a.1 < r
      · rw [show a = Fin.castAdd s' ⟨a.1, ha⟩ by ext; simp]
        exact congrArg (fun φ : LabelledTCopy G r s s' ↦ φ (.mid ⟨a.1, ha⟩)) h
      · rw [show a = Fin.natAdd r ⟨a.1 - r, by have := a.isLt; omega⟩ by ext; simp; omega]
        exact congrArg
          (fun φ : LabelledTCopy G r s s' ↦ φ (.extra ⟨a.1 - r, by have := a.isLt; omega⟩)) h
    obtain rfl : xf₁ = xf₂ := funext fun q ↦ by
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective q
      exact congrArg (fun φ : LabelledTCopy G r s s' ↦ φ (.leaf i j)) h
    rfl
  have hd_pow : (1 / 2 : ℝ) * δ ^ e_edges ≤ d ^ e_edges := by
    let x := (V_tree : ℝ) / δ
    have hx0 : 0 ≤ x := by positivity
    have hx_small : (e_edges : ℝ) * x ≤ 1 / 2 := by
      dsimp only [x]; rw [← mul_div_assoc, div_le_iff₀ hδ_pos]; linarith
    have hx1 : x ≤ 1 := by
      have : 1 * x ≤ (e_edges : ℝ) * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ e_edges by omega)) hx0
      linarith
    have hbern := one_sub_mul_le_pow_aux hx0 hx1 e_edges
    rw [show d = δ * (1 - x) by dsimp only [d, x]; field_simp [hδ_pos.ne'],
      mul_pow, mul_comm (δ ^ e_edges)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc
    (1 / 2 : ℝ) * (Fintype.card V : ℝ) * δ ^ e_edges
      = (Fintype.card V : ℝ) * ((1 / 2 : ℝ) * δ ^ e_edges) := by ring
    _ ≤ (Fintype.card V : ℝ) * d ^ e_edges := mul_le_mul_of_nonneg_left hd_pow (Nat.cast_nonneg _)
    _ ≤ (#Tuples : ℝ) := hTuples_ge
    _ ≤ (#(allTCopies G r s s') : ℝ) := by exact_mod_cast hTuples_le_all

/-! ### 6. Upper Bound on Non-Nice Copies and Proof of Rich-Copy Abundance -/

private lemma card_badBranchTCopies_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s s' M : ℕ} (hr : 1 ≤ r) {K δ ε : ℝ} (hKδ : 0 ≤ K * δ)
    (hmax : ∀ v : V, (G.degree v : ℝ) ≤ K * δ)
    (hHStars : (∑ u : V, (#(((G.neighborFinset u).powersetCard (s + 1)).filter fun S ↦
        IsHeavyStar G s M u S) : ℝ)) ≤ ε * (Fintype.card V : ℝ) * (K * δ) ^ (s + 1)) :
    (#(badBranchTCopies G r s s' M ⟨0, hr⟩) : ℝ) ≤
      ε * (((s + 1 : ℕ) : ℝ) ^ (s + 1)) * (Fintype.card V : ℝ) * (K * δ) ^ (r * s + r + s') := by
  let _ := hKδ; let k₀ : Fin r := ⟨0, hr⟩
  let HStars := (Finset.univ : Finset V).sigma fun u ↦
    ((G.neighborFinset u).powersetCard (s + 1)).filter fun S ↦ IsHeavyStar G s M u S
  let BranchExt (y : V) :=
    (G.neighborFinset y).sigma fun v ↦ Fintype.piFinset fun _ : Fin s ↦ G.neighborFinset v
  let Fib (uS : Σ _ : V, Finset V) :=
    (Fintype.piFinset fun _ : Option (Fin s) ↦ uS.2).sigma fun f0 ↦
      (Fintype.piFinset fun _ : Fin s' ↦ G.neighborFinset (f0 none)) ×ˢ
        (Fintype.piFinset fun _ : Fin (r - 1) ↦ BranchExt (f0 none))
  let Container := HStars.sigma Fib
  let enc (φ : LabelledTCopy G r s s') :
      Σ _ : Σ _ : V, Finset V,
        Σ _ : Option (Fin s) → V, (Fin s' → V) × (Fin (r - 1) → Σ _ : V, Fin s → V) :=
    ⟨⟨φ (.mid k₀), branchLeafSetT φ k₀⟩,
      ⟨fun o ↦ match o with | none => φ .center | some j => φ (.leaf k₀ j),
        (fun m ↦ φ (.extra m),
          fun i ↦ ⟨φ (.mid (skipBranch k₀ i)), fun j ↦ φ (.leaf (skipBranch k₀ i) j)⟩)⟩⟩
  have hmaps : ∀ φ ∈ badBranchTCopies G r s s' M k₀, enc φ ∈ Container := fun φ hφ ↦ by
    refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨branchLeafSetT_subset_neighborFinset φ k₀, card_branchLeafSetT φ k₀⟩,
        (Finset.mem_filter.mp hφ).2⟩⟩,
      Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr ?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
    · rintro (_ | j)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · exact Fintype.mem_piFinset.mpr fun m ↦
        (G.mem_neighborFinset _ _).mpr (φ.toHom.map_adj (treeRootedGraph_adj_center_extra m))
    · exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_sigma.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (φ.toHom.map_adj (treeRootedGraph_adj_center_mid _)),
         Fintype.mem_piFinset.mpr fun j ↦ (G.mem_neighborFinset _ _).mpr
           (φ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf _ _ j).mpr rfl))⟩
  have hinj : (badBranchTCopies G r s s' M k₀ : Set (LabelledTCopy G r s s')).InjOn enc := by
    intro φ₁ _ φ₂ _ h; dsimp only [enc] at h
    rcases Sigma.mk.inj_iff.mp h with ⟨huS, hrest⟩
    rcases Sigma.mk.inj_iff.mp (eq_of_heq hrest) with ⟨hf0, hpair⟩
    obtain ⟨hextra, hother⟩ := Prod.mk.inj (eq_of_heq hpair)
    ext z; cases z with
    | center => exact congrFun hf0 none
    | mid i =>
        by_cases hi : i = k₀
        · subst hi; exact (Sigma.mk.inj_iff.mp huS).1
        · rw [← skipBranch_unskipBranch hr k₀ i hi]
          exact (Sigma.mk.inj_iff.mp (congrFun hother (unskipBranch hr k₀ i hi))).1
    | leaf i j =>
        by_cases hi : i = k₀
        · subst hi; exact congrFun hf0 (some j)
        · rw [← skipBranch_unskipBranch hr k₀ i hi]
          exact congrFun (eq_of_heq
            (Sigma.mk.inj_iff.mp (congrFun hother (unskipBranch hr k₀ i hi))).2) j
    | extra m => exact congrFun hextra m
  have hbad_le : #(badBranchTCopies G r s s' M k₀) ≤ #Container :=
    Finset.card_le_card_of_injOn enc hmaps hinj
  have hBranchExt_le : ∀ y : V, (#(BranchExt y) : ℝ) ≤ (K * δ) ^ (s + 1) := fun y ↦ by
    rw [show (#(BranchExt y) : ℝ) = ∑ v ∈ G.neighborFinset y, ((G.degree v : ℝ) ^ s) by
      simp [BranchExt, Finset.card_sigma, card_neighborFinset_eq_degree], pow_succ']
    exact (Finset.sum_le_sum fun v _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax v) s).trans
      (by rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hmax y) (by positivity))
  have hprod_le : ∀ y : V,
      (#((Fintype.piFinset fun _ : Fin s' ↦ G.neighborFinset y) ×ˢ
          (Fintype.piFinset fun _ : Fin (r - 1) ↦ BranchExt y)) : ℝ) ≤
        (K * δ) ^ (s' + (s + 1) * (r - 1)) := fun y ↦ by
    rw [Finset.card_product, Nat.cast_mul, Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_neighborFinset_eq_degree, Nat.cast_pow]
    rw [pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax y) s')
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hBranchExt_le y) (r - 1))
      (by positivity) (by positivity)
  have hContainer_le : (#Container : ℝ) ≤
      (#HStars : ℝ) * (((s + 1 : ℕ) : ℝ) ^ (s + 1) * (K * δ) ^ (s' + (s + 1) * (r - 1))) := by
    have hfib_uS : ∀ uS ∈ HStars, (#(Fib uS) : ℝ) ≤
        ((s + 1 : ℕ) : ℝ) ^ (s + 1) * (K * δ) ^ (s' + (s + 1) * (r - 1)) := fun uS huS ↦ by
      have huS_card : #uS.2 = s + 1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp huS).2).1).2
      have hpi_card : #(Fintype.piFinset fun _ : Option (Fin s) ↦ uS.2) = (s + 1) ^ (s + 1) := by
        rw [Fintype.card_piFinset]; simp [huS_card]
      dsimp only [Fib]; rw [Finset.card_sigma, Nat.cast_sum]
      exact (Finset.sum_le_sum fun f0 _ ↦ hprod_le (f0 none)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hpi_card, Nat.cast_pow])
    rw [show (#Container : ℝ) = ∑ uS ∈ HStars, (#(Fib uS) : ℝ) by
      simp [Container, Finset.card_sigma]]
    exact (Finset.sum_le_sum hfib_uS).trans_eq (by simp)
  have hexp_eq : (s + 1) + (s' + (s + 1) * (r - 1)) = r * s + r + s' := by
    calc (s + 1) + (s' + (s + 1) * (r - 1)) = (s + 1) * (1 + (r - 1)) + s' := by ring
      _ = r * s + r + s' := by rw [show 1 + (r - 1) = r by omega]; ring
  calc
    (#(badBranchTCopies G r s s' M k₀) : ℝ) ≤ (#Container : ℝ) := by exact_mod_cast hbad_le
    _ ≤ (#HStars : ℝ) * (((s + 1 : ℕ) : ℝ) ^ (s + 1) * (K * δ) ^ (s' + (s + 1) * (r - 1))) :=
        hContainer_le
    _ ≤ (ε * (Fintype.card V : ℝ) * (K * δ) ^ (s + 1)) *
          (((s + 1 : ℕ) : ℝ) ^ (s + 1) * (K * δ) ^ (s' + (s + 1) * (r - 1))) := by
        rw [show (#HStars : ℝ) = ∑ u : V, (#(((G.neighborFinset u).powersetCard (s + 1)).filter
          fun S ↦ IsHeavyStar G s M u S) : ℝ) by simp [HStars, Finset.card_sigma]]
        exact mul_le_mul_of_nonneg_right hHStars (by positivity)
    _ = ε * (((s + 1 : ℕ) : ℝ) ^ (s + 1)) * (Fintype.card V : ℝ) *
          (K * δ) ^ (r * s + r + s') := by rw [← hexp_eq, pow_add]; ring

private lemma sum_card_filter_comm {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    ∑ a ∈ A, #(B.filter (R a)) = ∑ b ∈ B, #(A.filter fun a ↦ R a b) := by
  simp only [Finset.card_filter]; exact Finset.sum_comm

private lemma card_le_filter_injW_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {s' : ℕ} (hs' : 0 < s') (A : Finset V) (hA : s' ≤ #A) :
    #A ≤ #((injDepPiFinset fun _ : Fin s' ↦ (Finset.univ : Finset V)).filter
      fun w ↦ ∀ m : Fin s', w m ∈ A) := by
  classical
  let m₀ : Fin s' := ⟨0, hs'⟩
  let e0 : Fin s' → V := fun m ↦ ((Finset.equivFin A).symm (Fin.castLE hA m)).1
  have he0_mem : ∀ m : Fin s', e0 m ∈ A := fun m ↦ ((Finset.equivFin A).symm _).2
  have he0_inj : Function.Injective e0 := fun m₁ m₂ h ↦
    Fin.castLE_injective hA (((Finset.equivFin A).symm).injective (Subtype.ext h))
  let g (a : V) (m : Fin s') : V :=
    if ha : ∃ k : Fin s', e0 k = a then e0 (Equiv.swap m₀ ha.choose m)
    else if m = m₀ then a else e0 m
  have hg_at : ∀ a : V, g a m₀ = a := fun a ↦ by
    dsimp only [g]; split_ifs with ha h0
    · rw [Equiv.swap_apply_left]; exact ha.choose_spec
    · rfl
    · exact False.elim (h0 rfl)
  refine Finset.card_le_card_of_injOn g (fun a haA ↦ ?_)
    (fun a₁ _ a₂ _ h ↦ by rw [← hg_at a₁, ← hg_at a₂, congrFun h m₀])
  refine Finset.mem_filter.mpr ⟨mem_injDepPiFinset.mpr ⟨fun _ ↦ Finset.mem_univ _, ?_⟩, ?_⟩
  · by_cases ha : ∃ k : Fin s', e0 k = a
    · have hg_eq : g a = fun m ↦ e0 (Equiv.swap m₀ ha.choose m) := by
        ext m; dsimp only [g]; split_ifs; rfl
      rw [hg_eq]; exact he0_inj.comp (Equiv.injective _)
    · have hg_eq : g a = fun m ↦ if m = m₀ then a else e0 m := by
        ext m; dsimp only [g]; split_ifs <;> simp_all
      rw [hg_eq]; intro m₁ m₂ hm
      by_cases h1 : m₁ = m₀ <;> by_cases h2 : m₂ = m₀ <;> simp only [h1, h2, ↓reduceIte] at hm
      exacts [h1.trans h2.symm, False.elim (ha ⟨m₂, hm.symm⟩),
        False.elim (ha ⟨m₁, hm⟩), he0_inj hm]
  · intro m; dsimp only [g]; split_ifs with ha h0
    exacts [he0_mem _, haA, he0_mem m]

private lemma card_filter_injW_le_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {s' M : ℕ} (hs' : 0 < s') (A : Finset V) (hA : #A ≤ M) :
    #((injDepPiFinset fun _ : Fin s' ↦ (Finset.univ : Finset V)).filter
      fun w ↦ ∀ m : Fin s', w m ∈ A) ≤ M ^ (s' - 1) * #A := by
  have hsub : (injDepPiFinset fun _ : Fin s' ↦ (Finset.univ : Finset V)).filter
      (fun w ↦ ∀ m : Fin s', w m ∈ A) ⊆ Fintype.piFinset fun _ : Fin s' ↦ A := fun w hw ↦
    Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hw).2
  exact (Finset.card_le_card hsub).trans
    ((by simp [Fintype.card_piFinset] : _ = (#A) ^ s').trans_le
      (by rw [← Nat.sub_add_cancel hs', pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA _)))

private lemma exists_sum_heavyStars_tPower_le
    {r s s' t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) (hs' : s' ≤ s + 1)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C_star > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V → (tPower r s s' t).Free G → G.IsBipartite → ∀ δ : ℝ,
          (∀ v : V, δ ≤ (G.degree v : ℝ)) → (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
          C_star * (Fintype.card V : ℝ) ^
              ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) ≤ δ →
          (∑ u : V, (#(((G.neighborFinset u).powersetCard (s + 1)).filter fun S ↦
              IsHeavyStar G s (Fintype.card (RootedPowerVertex (treeRootSet r s s') t)) u S) :
                ℝ)) ≤ ε * (Fintype.card V : ℝ) * (K * δ) ^ (s + 1) := by
  rcases Nat.eq_zero_or_pos s' with rfl | hs'_pos
  · obtain ⟨C_f, _, hbound⟩ := exists_sum_heavy_stars_fPower_le hr hs ht hε
    let C_star : ℝ := max 1 C_f
    have hC_pos : 0 < C_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C_star, hC_pos, fun {V} _ _ G _ _ hfree hbip δ hmin hmax hδ ↦ ?_⟩
    classical
    have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    have hexp0 :
        0 ≤ (1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + ((0 : ℕ) : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast (show r + 1 ≤ r * s + r + 0 by nlinarith)
    have hCf_le_δ : C_f ≤ δ := (le_max_right 1 C_f).trans ((mul_one C_star).symm.le.trans
      ((mul_le_mul_of_nonneg_left (Real.one_le_rpow hn1 hexp0) hC_pos.le).trans hδ))
    obtain ⟨sSet, tSet, hbipST⟩ := hbip.exists_isBipartiteWith
    let A : Finset V := Finset.univ.filter fun v ↦ v ∈ sSet
    let B : Finset V := Finset.univ \ A
    have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
    have hunionAB : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hbipAB : G.IsBipartiteWith (A : Set V) (B : Set V) := by
      refine ⟨by exact_mod_cast hdisjAB, fun v w hadj ↦ ?_⟩
      rcases hbipST.mem_of_adj hadj with ⟨hvs, hwt⟩ | ⟨hvt, hws⟩
      · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvs⟩),
          Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
            fun hwA ↦ Set.disjoint_right.mp hbipST.disjoint hwt (Finset.mem_filter.mp hwA).2⟩)⟩
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
            fun hvA ↦ Set.disjoint_right.mp hbipST.disjoint hvt (Finset.mem_filter.mp hvA).2⟩),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hws⟩)⟩
    have hsumB := hbound G A B hfree hbipAB (fun y _ ↦ hCf_le_δ.trans (hmin y))
    have hsumA := hbound G B A hfree hbipAB.symm (fun y _ ↦ hCf_le_δ.trans (hmin y))
    calc
      ∑ u : V, _ = (∑ y ∈ A, _) + (∑ y ∈ B, _) := by rw [← hunionAB, Finset.sum_union hdisjAB]
      _ ≤ ε * ∑ u : V, ((G.degree u).choose (s + 1) : ℝ) :=
          (add_le_add hsumA hsumB).trans_eq
            (by rw [← mul_add, ← Finset.sum_union hdisjAB, hunionAB])
      _ ≤ ε * ∑ _u : V, (K * δ) ^ (s + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ choose_le_rpow_aux (hmax u)) hε.le
      _ = ε * (Fintype.card V : ℝ) * (K * δ) ^ (s + 1) := by simp [mul_assoc]
  · let M := Fintype.card (RootedPowerVertex (treeRootSet r s s') t)
    have hs'_le_M : s' ≤ M := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun m : Fin s' ↦ (Sum.inl ⟨.extra m, mem_treeRootSet_extra m⟩ :
          RootedPowerVertex (treeRootSet r s s') t))
        (fun _ _ h ↦ TreeRootedVertex.extra.inj (Subtype.mk.inj (Sum.inl.inj h)))
    have hM_pos : 0 < M := lt_of_lt_of_le hs'_pos hs'_le_M
    let ε₀ : ℝ := min (1 / 2) (ε / (4 * (M : ℝ) ^ (s' - 1)))
    have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
    have hε₀_half : ε₀ ≤ 1 / 2 := min_le_left _ _
    have hε₀_M : 2 * ε₀ * (M : ℝ) ^ (s' - 1) ≤ ε / 2 := by
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (4 * (M : ℝ) ^ (s' - 1))))
        (show 0 ≤ 2 * (M : ℝ) ^ (s' - 1) by positivity)
      have hM_ne : (M : ℝ) ^ (s' - 1) ≠ 0 := by positivity
      exact (by ring : 2 * ε₀ * (M : ℝ) ^ (s' - 1) = ε₀ * (2 * (M : ℝ) ^ (s' - 1))).trans_le
        (h2.trans_eq (by field_simp [hM_ne]; ring))
    obtain ⟨C_sub, hC_sub, hsub⟩ := exists_heavy_stars_in_subset_le s' hr hs ht hε₀_pos
    let C_star : ℝ := max 1 (4 * C_sub ^ (s + 1) / (ε * K ^ (s + 1)))
    have hC_ge1 : 1 ≤ C_star := le_max_left _ _
    have hC_pos : 0 < C_star := lt_of_lt_of_le zero_lt_one hC_ge1
    refine ⟨C_star, hC_pos, fun {V} _ _ G _ _ hfree _ δ hmin hmax hδ ↦ ?_⟩
    classical
    let n : ℕ := Fintype.card V
    have hnR_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let exp : ℝ := (1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))
    have hs'R_pos : (0 : ℝ) < (s' : ℝ) := by positivity
    have heR_pos : 0 < (r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ) := by positivity
    have hexp_ge : 1 - 1 / (s' : ℝ) ≤ exp := by
      dsimp only [exp]; rw [sub_le_sub_iff_left, div_le_div_iff₀ heR_pos hs'R_pos]
      nlinarith [show (s' : ℝ) ≤ (s : ℝ) + 1 by exact_mod_cast hs',
        show (0 : ℝ) ≤ (r : ℝ) by positivity]
    have hexp0_s' : 0 ≤ 1 - 1 / (s' : ℝ) := by
      rw [sub_nonneg, div_le_one hs'R_pos]; exact_mod_cast hs'_pos
    have hδ_ge_s' : C_star * (n : ℝ) ^ (1 - 1 / (s' : ℝ)) ≤ δ :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnR_one hexp_ge) hC_pos.le).trans hδ
    have hδ_ge1 : 1 ≤ δ := hC_ge1.trans ((mul_one C_star).symm.le.trans
      ((mul_le_mul_of_nonneg_left (Real.one_le_rpow hnR_one hexp0_s') hC_pos.le).trans hδ_ge_s'))
    have hsmall_term :
        2 * C_sub ^ (s + 1) * (n : ℝ) ^ s' ≤ (ε / 2) * (n : ℝ) * (K * δ) ^ (s + 1) := by
      have hpow := pow_le_pow_left₀ (by positivity) hδ_ge_s' s'
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR_pos.le] at hpow
      have h_id : (n : ℝ) * (n : ℝ) ^ ((1 - 1 / (s' : ℝ)) * (s' : ℝ)) = (n : ℝ) ^ s' := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR_pos, show (1 : ℝ) + (1 - 1 / (s' : ℝ)) * (s' : ℝ) = (s' : ℝ) by
          field_simp [hs'R_pos.ne']; ring, Real.rpow_natCast]
      have hCn_le : C_star * (n : ℝ) ^ s' ≤ (n : ℝ) * δ ^ (s + 1) :=
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hC_ge1 hs'_pos.ne') (by positivity)).trans
          ((by rw [← h_id]; ring : C_star ^ s' * (n : ℝ) ^ s' =
              (n : ℝ) * (C_star ^ s' * (n : ℝ) ^ ((1 - 1 / (s' : ℝ)) * (s' : ℝ)))).trans_le
            ((mul_le_mul_of_nonneg_left hpow hnR_pos.le).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hδ_ge1 hs') hnR_pos.le)))
      have hC_bound : 4 * C_sub ^ (s + 1) ≤ ε * K ^ (s + 1) * C_star := by
        have h1 : 4 * C_sub ^ (s + 1) / (ε * K ^ (s + 1)) ≤ C_star := le_max_right _ _
        rwa [div_le_iff₀ (by positivity), mul_comm C_star] at h1
      calc
        2 * C_sub ^ (s + 1) * (n : ℝ) ^ s'
          ≤ (1 / 2 : ℝ) * (ε * K ^ (s + 1) * C_star) * (n : ℝ) ^ s' := by
            nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ s' by positivity]
        _ = (ε / 2) * K ^ (s + 1) * (C_star * (n : ℝ) ^ s') := by ring
        _ ≤ (ε / 2) * K ^ (s + 1) * ((n : ℝ) * δ ^ (s + 1)) :=
            mul_le_mul_of_nonneg_left hCn_le (by positivity)
        _ = (ε / 2) * (n : ℝ) * (K * δ) ^ (s + 1) := by rw [mul_pow]; ring
    let AllS : Finset (Finset V) := (Finset.univ : Finset V).powersetCard (s + 1)
    let HeavyS : Finset (Finset V) := AllS.filter fun S ↦ M ≤ #(commonNeighbors G S)
    let LightS : Finset (Finset V) := AllS.filter fun S ↦ ¬ M ≤ #(commonNeighbors G S)
    let InjW : Finset (Fin s' → V) := injDepPiFinset fun _ : Fin s' ↦ (Finset.univ : Finset V)
    let UOf (w : Fin s' → V) : Finset V := commonNeighbors G (Finset.univ.image w)
    let rel (w : Fin s' → V) (S : Finset V) : Prop := ∀ m : Fin s', w m ∈ commonNeighbors G S
    have hsub_iff : ∀ (w : Fin s' → V) (S : Finset V), S ⊆ UOf w ↔ rel w S := fun w S ↦
      ⟨fun h m ↦ (mem_commonNeighbors_iff G).mpr fun x hx ↦
        ((mem_commonNeighbors_iff G).mp (h hx) (w m)
          (Finset.mem_image_of_mem w (Finset.mem_univ m))).symm,
       fun h x hx ↦ (mem_commonNeighbors_iff G).mpr fun z hz ↦ by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
        exact ((mem_commonNeighbors_iff G).mp (h m) x hx).symm⟩
    have hAllS_rel : ∀ w, AllS.filter (rel w) = (UOf w).powersetCard (s + 1) := fun w ↦ by
      ext S; simp only [AllS, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, ← hsub_iff]; exact and_comm
    have hHeavyS_rel : ∀ w, HeavyS.filter (rel w) =
        ((UOf w).powersetCard (s + 1)).filter fun S ↦ M ≤ #(commonNeighbors G S) := fun w ↦ by
      ext S; simp only [HeavyS, AllS, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, ← hsub_iff]
      exact ⟨fun ⟨⟨hc, hM⟩, hU⟩ ↦ ⟨⟨hU, hc⟩, hM⟩, fun ⟨⟨hU, hc⟩, hM⟩ ↦ ⟨⟨hc, hM⟩, hU⟩⟩
    let wCnt (S : Finset V) : ℝ := (#(InjW.filter fun w ↦ rel w S) : ℝ)
    let sumH : ℝ := ∑ S ∈ HeavyS, wCnt S
    let sumL : ℝ := ∑ S ∈ LightS, wCnt S
    have hsum_all : ∑ w ∈ InjW, (#((UOf w).powersetCard (s + 1)) : ℝ) = sumH + sumL := by
      have h2 : (∑ w ∈ InjW, (#((UOf w).powersetCard (s + 1)) : ℝ)) = ∑ S ∈ AllS, wCnt S := by
        simp only [← hAllS_rel, ← Nat.cast_sum, sum_card_filter_comm InjW AllS rel, wCnt]
      exact h2.trans (Finset.sum_filter_add_sum_filter_not AllS
        (fun S ↦ M ≤ #(commonNeighbors G S)) wCnt).symm
    have hsumH_eq : sumH = ∑ w ∈ InjW, (#(HeavyS.filter (rel w)) : ℝ) := by
      simp only [sumH, wCnt, ← Nat.cast_sum, sum_card_filter_comm InjW HeavyS rel]
    let LargeW := InjW.filter fun w ↦ C_sub ≤ (#(UOf w) : ℝ)
    let SmallW := InjW.filter fun w ↦ ¬ C_sub ≤ (#(UOf w) : ℝ)
    have hLarge_le : ∑ w ∈ LargeW, (#(HeavyS.filter (rel w)) : ℝ) ≤ ε₀ * (sumH + sumL) := by
      have hstep : ∀ w ∈ LargeW,
          (#(HeavyS.filter (rel w)) : ℝ) ≤ ε₀ * (#((UOf w).powersetCard (s + 1)) : ℝ) := by
        intro w hw; obtain ⟨hw_mem, hw_ge⟩ := Finset.mem_filter.mp hw
        rw [hHeavyS_rel w, Finset.card_powersetCard]
        exact hsub G w (mem_injDepPiFinset.mp hw_mem).2 (UOf w) hfree Finset.Subset.rfl hw_ge
      exact (Finset.sum_le_sum hstep).trans ((Finset.mul_sum _ _ _).symm.le.trans
        ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _) hε₀_pos.le).trans_eq
            (by rw [hsum_all])))
    have hSmall_le :
        ∑ w ∈ SmallW, (#(HeavyS.filter (rel w)) : ℝ) ≤ C_sub ^ (s + 1) * (n : ℝ) ^ s' := by
      have hstep : ∀ w ∈ SmallW, (#(HeavyS.filter (rel w)) : ℝ) ≤ C_sub ^ (s + 1) := fun w hw ↦ by
        have hw_lt : (#(UOf w) : ℝ) ≤ C_sub := le_of_not_ge (Finset.mem_filter.mp hw).2
        have hc1 : (#(HeavyS.filter (rel w)) : ℝ) ≤ ((#(UOf w)).choose (s + 1) : ℝ) := by
          rw [hHeavyS_rel]; exact_mod_cast (Finset.card_filter_le _ _).trans_eq
            (Finset.card_powersetCard _ _)
        exact hc1.trans (choose_le_rpow_aux hw_lt)
      have hSmall_card : (#SmallW : ℝ) ≤ (n : ℝ) ^ s' := by
        exact_mod_cast (Finset.card_le_univ SmallW).trans_eq (by simp [n])
      exact (Finset.sum_le_sum hstep).trans
        ((by rw [Finset.sum_const, nsmul_eq_mul] :
            (∑ _w ∈ SmallW, C_sub ^ (s + 1)) = (#SmallW : ℝ) * C_sub ^ (s + 1)).trans_le
          ((mul_le_mul_of_nonneg_right hSmall_card (by positivity)).trans_eq (mul_comm _ _)))
    have hsumH_bound : sumH ≤ 2 * ε₀ * sumL + 2 * C_sub ^ (s + 1) * (n : ℝ) ^ s' := by
      have hsplit := Finset.sum_filter_add_sum_filter_not InjW
        (fun w ↦ C_sub ≤ (#(UOf w) : ℝ)) (fun w ↦ (#(HeavyS.filter (rel w)) : ℝ))
      change (∑ w ∈ LargeW, _) + (∑ w ∈ SmallW, _) = ∑ w ∈ InjW, _ at hsplit
      nlinarith [hsumH_eq, hLarge_le, hSmall_le, hε₀_half,
        show 0 ≤ sumH from Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _]
    have hLHS_le_sumH : (∑ u : V, (#(((G.neighborFinset u).powersetCard (s + 1)).filter fun S ↦
        IsHeavyStar G s M u S) : ℝ)) ≤ sumH := by
      have hu_eq : ∀ u : V,
          ((G.neighborFinset u).powersetCard (s + 1)).filter (fun S ↦ IsHeavyStar G s M u S) =
            HeavyS.filter (fun S ↦ u ∈ commonNeighbors G S) := fun u ↦ by
        ext S; simp only [HeavyS, AllS, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, mem_commonNeighbors_iff, isHeavyStar_iff]
        simp only [Finset.subset_iff, mem_neighborFinset]
        exact ⟨fun ⟨⟨hu, hc⟩, _, _, hM⟩ ↦ ⟨⟨hc, hM⟩, hu⟩,
          fun ⟨⟨hc, hM⟩, hu⟩ ↦ ⟨⟨hu, hc⟩, hu, hc, hM⟩⟩
      have hcomm := sum_card_filter_comm (Finset.univ : Finset V) HeavyS
        (fun u S ↦ u ∈ commonNeighbors G S)
      rw [show (∑ u : V, (#(((G.neighborFinset u).powersetCard (s + 1)).filter fun S ↦
          IsHeavyStar G s M u S) : ℝ)) = ∑ S ∈ HeavyS, (#(commonNeighbors G S) : ℝ) by
        simp only [hu_eq, ← Nat.cast_sum, hcomm, Finset.filter_univ_mem]]
      exact Finset.sum_le_sum fun S hS ↦ Nat.cast_le.mpr (card_le_filter_injW_of_le hs'_pos _
        (hs'_le_M.trans (Finset.mem_filter.mp hS).2))
    have hsumL_le : sumL ≤ (M : ℝ) ^ (s' - 1) * ((n : ℝ) * (K * δ) ^ (s + 1)) := by
      have hstepL : ∀ S ∈ LightS, wCnt S ≤ (M : ℝ) ^ (s' - 1) * (#(commonNeighbors G S) : ℝ) :=
        fun S hS ↦ by
          dsimp only [wCnt]; exact_mod_cast card_filter_injW_le_of_le hs'_pos _
            (le_of_not_ge (Finset.mem_filter.mp hS).2)
      have hu_all : ∀ u : V, AllS.filter (fun S ↦ u ∈ commonNeighbors G S) =
          (G.neighborFinset u).powersetCard (s + 1) := fun u ↦ by
        ext S; simp only [AllS, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, mem_commonNeighbors_iff]
        simp only [Finset.subset_iff, mem_neighborFinset]; exact and_comm
      have hcomm := sum_card_filter_comm (Finset.univ : Finset V) AllS
        (fun u S ↦ u ∈ commonNeighbors G S)
      have hAll_sum : ∑ S ∈ AllS, (#(commonNeighbors G S) : ℝ) ≤ (n : ℝ) * (K * δ) ^ (s + 1) := by
        rw [show ∑ S ∈ AllS, (#(commonNeighbors G S) : ℝ) =
            ∑ u : V, (#((G.neighborFinset u).powersetCard (s + 1)) : ℝ) by
          simp only [← hu_all, ← Nat.cast_sum]
          exact_mod_cast (hcomm.trans (Finset.sum_congr rfl fun S _ ↦ by
            rw [Finset.filter_univ_mem])).symm]
        exact (Finset.sum_le_sum (g := fun _ ↦ (K * δ) ^ (s + 1)) fun u _ ↦ by
          rw [Finset.card_powersetCard, card_neighborFinset_eq_degree]
          exact choose_le_rpow_aux (hmax u)).trans_eq (by simp [n])
      exact (Finset.sum_le_sum hstepL).trans ((Finset.mul_sum _ _ _).symm.le.trans
        ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hAll_sum (by positivity))))
    have hfirst_term : 2 * ε₀ * sumL ≤ (ε / 2) * (n : ℝ) * (K * δ) ^ (s + 1) :=
      (mul_le_mul_of_nonneg_left hsumL_le (by positivity)).trans
        ((by ring : 2 * ε₀ * ((M : ℝ) ^ (s' - 1) * ((n : ℝ) * (K * δ) ^ (s + 1))) =
            (2 * ε₀ * (M : ℝ) ^ (s' - 1)) * ((n : ℝ) * (K * δ) ^ (s + 1))).trans_le
          ((mul_le_mul_of_nonneg_right hε₀_M (by positivity)).trans_eq (by ring)))
    linarith [hLHS_le_sumH, hsumH_bound, hfirst_term, hsmall_term]

/-- There exists `c > 0` such that for every `K > 0`, there is `C > 0` for which every
$T_{r,s,s'}^t$-free `K`-almost-regular bipartite graph on `V` (`s' ≤ s + 1`) with minimum degree
`δ ≥ C * (Fintype.card V) ^ (1 - (r + 1) / (r * s + r + s'))` contains at least
`c * (Fintype.card V) * δ ^ (r * s + r + s')` `(c, k)`-rich labelled copies of $T_{r,s,s'}$. -/
theorem exists_many_nice_richTCopies
    {r s t : ℕ} (s' : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) (hs' : s' ≤ s + 1) :
    ∃ c > (0 : ℝ), ∀ {K : ℝ}, 0 < K → ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (tPower r s s' t).Free G → G.IsBipartite → ∀ δ : ℝ,
          (∀ v : V, δ ≤ (G.degree v : ℝ)) → (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
          C * (Fintype.card V : ℝ) ^
              ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) ≤ δ →
          ∀ k : Fin r,
            c * (Fintype.card V : ℝ) * δ ^ (r * s + r + s') ≤
              (#(richTCopies (s := s) (s' := s') G
                (Fintype.card (RootedPowerVertex (treeRootSet r s s') t)) c k) : ℝ) := by
  let e_edges : ℕ := r * s + r + s'
  let V_tree : ℕ := 1 + r + r * s + s'
  let M_T : ℕ := Fintype.card (RootedPowerVertex (treeRootSet r s s') t)
  obtain ⟨c₀, hc₀, C₀, hC₀, hfixed⟩ := exists_richTCopy_of_fixed_leaves s' hr hs ht
  let c : ℝ := c₀ / (8 * (r : ℝ))
  have hc_le : c ≤ c₀ := by
    dsimp only [c]; rw [div_le_iff₀ (by positivity)]
    nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]
  refine ⟨c, by positivity, fun {K} hK ↦ ?_⟩
  let ε : ℝ := 1 / (4 * (r : ℝ) * (((s + 1 : ℕ) : ℝ) ^ (s + 1)) * K ^ e_edges)
  obtain ⟨C_star, _, hheavy_bound⟩ :=
    exists_sum_heavyStars_tPower_le hr hs ht hs' hK (by positivity : 0 < ε)
  let C : ℝ := max (max 1 C_star) (max (2 * (e_edges : ℝ) * (V_tree : ℝ)) (8 * C₀))
  have hC_ge_one : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  refine ⟨C, hC_pos, fun {V} _ _ G _ hfree hbip δ hmin hmax hδ k₀ ↦ ?_⟩
  by_cases hV : IsEmpty V
  · rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul]; exact Nat.cast_nonneg _
  · rw [not_isEmpty_iff] at hV; classical
    let n : ℕ := Fintype.card V
    have hnR_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr hV
    have hnR_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hnR_one
    let eR : ℝ := (r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ)
    have heR_eq : eR = (e_edges : ℝ) := by dsimp only [eR, e_edges]; push_cast; ring
    have he_pos : 1 ≤ e_edges := by dsimp only [e_edges]; nlinarith
    have heR_pos : 0 < eR := by rw [heR_eq]; positivity
    let exp : ℝ := (1 : ℝ) - ((r : ℝ) + 1) / eR
    have hexp_nonneg : 0 ≤ exp := by
      dsimp only [exp]; rw [sub_nonneg, div_le_one heR_pos, heR_eq]
      exact_mod_cast (show r + 1 ≤ e_edges by dsimp only [e_edges]; nlinarith)
    have hC_le_δ : C ≤ δ := (mul_one C).symm.le.trans
      ((mul_le_mul_of_nonneg_left (Real.one_le_rpow hnR_one hexp_nonneg) hC_pos.le).trans hδ)
    have hδ_pos : 0 < δ := lt_of_lt_of_le hC_pos hC_le_δ
    have hCn_le_nδ : C ^ e_edges * (n : ℝ) ^ (r * s + s') ≤ (n : ℝ) * δ ^ e_edges := by
      have hpow := pow_le_pow_left₀ (by positivity) hδ e_edges
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ exp), ← Real.rpow_mul hnR_pos.le] at hpow
      have h_id : (n : ℝ) * (n : ℝ) ^ (exp * (e_edges : ℝ)) = (n : ℝ) ^ (r * s + s') := by
        rw [show exp * (e_edges : ℝ) = eR - ((r : ℝ) + 1) by
          dsimp only [exp]; rw [← heR_eq, sub_mul, div_mul_cancel₀ _ heR_pos.ne', one_mul]]
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR_pos,
          show (1 : ℝ) + (eR - ((r : ℝ) + 1)) = ((r * s + s' : ℕ) : ℝ) by
            dsimp only [eR]; push_cast; ring, Real.rpow_natCast]
      exact (by rw [← h_id]; ring : C ^ e_edges * (n : ℝ) ^ (r * s + s') =
        (n : ℝ) * (C ^ e_edges * (n : ℝ) ^ (exp * (e_edges : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_left hpow hnR_pos.le)
    have hall_ge : (1 / 2 : ℝ) * (n : ℝ) * δ ^ e_edges ≤ (#(allTCopies G r s s') : ℝ) :=
      card_allTCopies_ge hr hs hmin ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hC_le_δ)
    have hHStars_T := hheavy_bound G hV hfree hbip δ hmin hmax
      ((mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
        (by positivity)).trans hδ)
    have hbad_le : (r : ℝ) * (#(badBranchTCopies G r s s' M_T ⟨0, hr⟩) : ℝ) ≤
        (1 / 4 : ℝ) * (n : ℝ) * δ ^ e_edges := by
      have hbad0 := card_badBranchTCopies_le (s' := s') hr (by positivity) hmax hHStars_T
      have hε_cancel : (r : ℝ) * (((s + 1 : ℕ) : ℝ) ^ (s + 1)) * K ^ e_edges * ε = 1 / 4 := by
        dsimp only [ε]; have hr_ne : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr_ne, hK.ne']
      exact (mul_le_mul_of_nonneg_left hbad0 (Nat.cast_nonneg _)).trans_eq
        (by rw [mul_pow, show (r : ℝ) * (ε * ((s + 1 : ℕ) : ℝ) ^ (s + 1) * n * (K ^ e_edges *
              δ ^ e_edges)) = ((r : ℝ) * ((s + 1 : ℕ) : ℝ) ^ (s + 1) * K ^ e_edges * ε) *
              n * δ ^ e_edges by ring, hε_cancel])
    have hnice_ge : (1 / 4 : ℝ) * (n : ℝ) * δ ^ e_edges ≤ (#(niceTCopies G r s s' M_T) : ℝ) := by
      have hpart : (#(allTCopies G r s s') : ℝ) ≤ (#(niceTCopies G r s s' M_T) : ℝ) +
          (r : ℝ) * (#(badBranchTCopies G r s s' M_T ⟨0, hr⟩) : ℝ) := by
        exact_mod_cast card_allTCopies_le_nice_add_bad G hr
      linarith
    let LeafType := (Fin r × Fin s → V) × (Fin s' → V)
    let leafOf (φ : LabelledTCopy G r s s') : LeafType :=
      (fun p ↦ φ (.leaf p.1 p.2), fun m ↦ φ (.extra m))
    let ℱfib (lw : LeafType) := (niceTCopies G r s s' M_T).filter fun φ ↦ leafOf φ = lw
    have hnice_sum : (#(niceTCopies G r s s' M_T) : ℝ) = ∑ lw : LeafType, (#(ℱfib lw) : ℝ) := by
      rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)]
    let largeFibers : Finset LeafType := Finset.univ.filter fun lw ↦ C₀ ≤ (#(ℱfib lw) : ℝ)
    let smallFibers : Finset LeafType := Finset.univ.filter fun lw ↦ ¬ C₀ ≤ (#(ℱfib lw) : ℝ)
    have hsmall_le :
        ∑ lw ∈ smallFibers, (#(ℱfib lw) : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) * δ ^ e_edges := by
      have hLeaf_card : (Fintype.card LeafType : ℝ) = (n : ℝ) ^ (r * s + s') := by
        exact_mod_cast (show Fintype.card LeafType = n ^ (r * s + s') by
          simp only [LeafType, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rw [pow_add])
      have h8C₀_le : 8 * C₀ ≤ C ^ e_edges :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans (le_self_pow₀ hC_ge_one (by omega))
      have hsmall_card : (#smallFibers : ℝ) ≤ (Fintype.card LeafType : ℝ) := by
        exact_mod_cast Finset.card_le_univ smallFibers
      calc
        ∑ lw ∈ smallFibers, (#(ℱfib lw) : ℝ)
          ≤ (#smallFibers : ℝ) * C₀ :=
            (Finset.sum_le_sum fun lw hlw ↦ le_of_not_ge (Finset.mem_filter.mp hlw).2).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (1 / 8 : ℝ) * ((8 * C₀) * (n : ℝ) ^ (r * s + s')) :=
            (mul_le_mul_of_nonneg_right hsmall_card hC₀.le).trans_eq (by rw [hLeaf_card]; ring)
        _ ≤ (1 / 8 : ℝ) * (C ^ e_edges * (n : ℝ) ^ (r * s + s')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8C₀_le (by positivity))
              (by positivity)
        _ ≤ (1 / 8 : ℝ) * (n : ℝ) * δ ^ e_edges := by linarith
    have hlarge_ge :
        (1 / 8 : ℝ) * (n : ℝ) * δ ^ e_edges ≤ ∑ lw ∈ largeFibers, (#(ℱfib lw) : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset LeafType)
        (fun lw ↦ C₀ ≤ (#(ℱfib lw) : ℝ)) (fun lw ↦ (#(ℱfib lw) : ℝ))
      change (∑ lw ∈ largeFibers, _) + (∑ lw ∈ smallFibers, _) = ∑ lw : LeafType, _ at hsplit
      linarith
    have hfib_rich : ∀ lw ∈ largeFibers, c₀ * (#(ℱfib lw) : ℝ) ≤
        ∑ k : Fin r, (#((ℱfib lw).filter fun φ ↦ IsRichCopyWithExtra G M_T c k φ) : ℝ) := by
      rintro ⟨x, w⟩ hlw
      let ℱ_std : Finset (LabelledTCopy G r s s') := by
        let _ := Fintype.ofFinite (LabelledTCopy G r s s')
        exact Finset.univ.filter fun φ : LabelledTCopy G r s s' ↦ IsNiceTCopy G M_T φ ∧
          (∀ (i : Fin r) (j : Fin s), φ (.leaf i j) = x (i, j)) ∧ (∀ m : Fin s', φ (.extra m) = w m)
      have hfib_eq : ℱfib (x, w) = ℱ_std := by
        ext φ; dsimp only [ℱfib, ℱ_std, leafOf, LeafType]
        simp only [niceTCopies, Finset.mem_filter, mem_allTCopies, Finset.mem_univ, true_and,
          Prod.mk.injEq]
        exact ⟨fun ⟨hn, hx, hw⟩ ↦ ⟨hn, fun i j ↦ congrFun hx (i, j), fun m ↦ congrFun hw m⟩,
          fun ⟨hn, hx, hw⟩ ↦ ⟨hn, funext fun p ↦ hx p.1 p.2, funext hw⟩⟩
      have hfixed_inst : C₀ ≤ (#ℱ_std : ℝ) → ∃ k : Fin r,
          c₀ * (#ℱ_std : ℝ) ≤ (#(ℱ_std.filter fun φ ↦ IsRichCopyWithExtra G M_T c₀ k φ) : ℝ) :=
        hfixed G hfree x w
      obtain ⟨k_lw, hk_lw⟩ := hfixed_inst (by rw [← hfib_eq]; exact (Finset.mem_filter.mp hlw).2)
      rw [← hfib_eq] at hk_lw
      have hmono : (#((ℱfib (x, w)).filter fun φ ↦ IsRichCopyWithExtra G M_T c₀ k_lw φ) : ℝ) ≤
          (#((ℱfib (x, w)).filter fun φ ↦ IsRichCopyWithExtra G M_T c k_lw φ) : ℝ) := by
        exact_mod_cast Finset.card_le_card fun φ hφ ↦ by
          obtain ⟨hφ_mem, hrich⟩ := Finset.mem_filter.mp hφ; rw [isRichCopyWithExtra_iff] at hrich
          exact Finset.mem_filter.mpr ⟨hφ_mem, (isRichCopyWithExtra_iff G).mpr
            ⟨hrich.1, (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)).trans hrich.2⟩⟩
      exact (hk_lw.trans hmono).trans (Finset.single_le_sum
        (f := fun k : Fin r ↦ (#((ℱfib (x, w)).filter fun φ ↦ IsRichCopyWithExtra G M_T c k φ) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ k_lw))
    have hsum_rich_k : ∀ k : Fin r,
        (∑ lw ∈ largeFibers, (#((ℱfib lw).filter fun φ ↦ IsRichCopyWithExtra G M_T c k φ) : ℝ)) ≤
          (#(richTCopies (s := s) (s' := s') G M_T c k) : ℝ) := fun k ↦ by
      have hdisj_fib : (largeFibers : Set LeafType).PairwiseDisjoint
          (fun lw ↦ (ℱfib lw).filter fun φ ↦ IsRichCopyWithExtra G M_T c k φ) :=
        fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun φ h₁ h₂ ↦
          hne (((Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2).symm.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2)
      rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj_fib]
      exact_mod_cast Finset.card_le_card fun φ hφ ↦ by
        obtain ⟨_, _, hφ_filt⟩ := Finset.mem_biUnion.mp hφ
        exact mem_richTCopies_iff.mpr (Finset.mem_filter.mp hφ_filt).2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ hr_pos]
    calc
      (r : ℝ) * (c * (n : ℝ) * δ ^ e_edges)
        = c₀ * ((1 / 8 : ℝ) * (n : ℝ) * δ ^ e_edges) := by dsimp only [c]; field_simp [hr_pos.ne']
      _ ≤ ∑ lw ∈ largeFibers, c₀ * (#(ℱfib lw) : ℝ) :=
          (mul_le_mul_of_nonneg_left hlarge_ge hc₀.le).trans_eq (Finset.mul_sum _ _ _)
      _ ≤ ∑ k : Fin r, ∑ lw ∈ largeFibers,
            (#((ℱfib lw).filter fun φ ↦ IsRichCopyWithExtra G M_T c k φ) : ℝ) :=
          (Finset.sum_le_sum hfib_rich).trans_eq Finset.sum_comm
      _ ≤ ∑ k : Fin r, (#(richTCopies (s := s) (s' := s') G M_T c k) : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hsum_rich_k k
      _ = (r : ℝ) * (#(richTCopies (s := s) (s' := s') G M_T c k₀) : ℝ) := by
          rw [Finset.sum_congr rfl fun k _ ↦
            Nat.cast_inj.mpr (card_richTCopies_eq G hr M_T c k k₀)]; simp

/-- There exists `c > 0` such that for every `K > 0`, there is `C > 0` for which every
$F_{r,s}^t$-free `K`-almost-regular bipartite graph on `V` with minimum degree
`δ ≥ C * (Fintype.card V) ^ (1 - (r + 1) / (r * s + r))` contains at least
`c * (Fintype.card V) * δ ^ (r * s + r)` `(c, k)`-rich labelled copies of $F_{r,s}$. -/
theorem exists_many_nice_richCopies
    {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ c > (0 : ℝ), ∀ {K : ℝ}, 0 < K → ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (fPower r s t).Free G → G.IsBipartite → ∀ δ : ℝ,
          (∀ v : V, δ ≤ (G.degree v : ℝ)) → (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
          C * (Fintype.card V : ℝ) ^ ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) ≤
            δ →
          ∀ k : Fin r,
            c * (Fintype.card V : ℝ) * δ ^ (r * s + r) ≤
              (#(richCopies (s := s) G
                (Fintype.card (RootedPowerVertex (fRootSet r s) t)) c k) : ℝ) := by
  obtain ⟨c, hc, hT⟩ :=
    exists_many_nice_richTCopies (r := r) (s := s) (t := t) 0 hr hs ht (Nat.zero_le _)
  refine ⟨c, hc, fun hK ↦ (hT hK).imp fun C ⟨hC, hTK⟩ ↦
    ⟨hC, fun {V} _ _ G _ hfree hbip δ hmin hmax hδ k ↦ ?_⟩⟩
  have hk := hTK G hfree hbip δ hmin hmax (by simpa using hδ) k
  rw [richCopies_eq_richTCopies_zero]; simpa using hk

end Papers.arxiv_2203_03375
