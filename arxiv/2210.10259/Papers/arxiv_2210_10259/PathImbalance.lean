module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Enrico Celestino Colón, John Urschel, "Hamilton Powers of Eulerian Digraphs",
   arXiv:2210.10259, https://arxiv.org/abs/2210.10259, DOI: https://doi.org/10.37236/11905.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.MinimallyEulerian
public import Papers.arxiv_2210_10259.NumericBounds

import PaperLib.Combinatorics.Digraph.Kernel
import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Path Imbalance, Acyclic Path Decomposition, and Size Bounds

This module formalizes the digraph path-imbalance parameter `p_#(D)` and the two structural
arc-count upper bounds from Section 1 of Colón and Urschel (`arXiv:2210.10259`):

1. **Digraph path imbalance (`imbalanceCount`)**: definition
   `p_#(D) = (1 / 2) ∑_u |d⁺(u) - d⁻(u)|`, parity identity `2 * imbalanceCount D = ∑_u |...|`,
   positive/negative excess identities `imbalanceCount D = ∑_u (d⁺(u) - d⁻(u))`, balanced
   characterization, subadditivity under arc-disjoint suprema, and `imbalanceCount D ≤ D.arcCount`.
2. **Arc-disjoint dipath and dicycle decompositions (`exists_acyclic_path_decomposition`,
   `exists_dipath_dicycle_decomposition`, `imbalanceCount_le_dipath_dicycle_decomposition`)**:
   every finite digraph decomposes into `imbalanceCount D` arc-disjoint simple directed paths of
   positive length and pairwise arc-disjoint simple directed cycles (with zero cycles when `D` is
   acyclic), `imbalanceCount D` is the minimum number of dipaths in any arc-disjoint decomposition
   into dipaths and dicycles, and acyclic digraphs satisfy
   `D.arcCount ≤ imbalanceCount D * (Fintype.card V - 1)`.
3. **Acyclic digraph size bound (`acyclic_arcCount_le_sqrt_imbalance`)**: proof of
   `D.arcCount ≤ √(2 * imbalanceCount D) * Fintype.card V` via topological block partitioning.
4. **Minimally Eulerian size bound (`isMinimallyEulerian_arcCount_le`)**: proof of
   `D.arcCount ≤ √(2 * (Fintype.card V - 1)) * Fintype.card V + (Fintype.card V - 1)` by
   removing a spanning rooted tree `T ≤ D` and applying the acyclic bound to `D \ T`.

## Main declarations

- `imbalanceCount`, `imbalanceCount_def`, `two_mul_imbalanceCount`, `imbalanceCount_eq_sum_pos`,
  `imbalanceCount_eq_sum_neg`, `imbalanceCount_reverse`, `imbalanceCount_eq_zero_iff_isBalanced`,
  `imbalanceCount_bot`, `imbalanceCount_le_add_of_disjoint`, `imbalanceCount_le_arcCount`,
  `imbalanceCount_sdiff_eq_of_isBalanced`
- `exists_acyclic_path_decomposition`, `imbalanceCount_le_length_of_disjoint_walk_cover`,
  `acyclic_arcCount_le_imbalance_mul_card_sub_one`, `exists_dipath_dicycle_decomposition`,
  `imbalanceCount_le_dipath_dicycle_decomposition`
- `acyclic_arcCount_le_sqrt_imbalance`
- `isMinimallyEulerian_arcCount_le`

## Source correspondence

- `main.tex` (`arXiv:2210.10259`):
  - Section 1.1 (`p_#(G)`, lines 108–110): `imbalanceCount`, `exists_acyclic_path_decomposition`,
    `imbalanceCount_le_length_of_disjoint_walk_cover`,
    `acyclic_arcCount_le_imbalance_mul_card_sub_one`, `exists_dipath_dicycle_decomposition`,
    `imbalanceCount_le_dipath_dicycle_decomposition`.
  -  (lines 111–128): `acyclic_arcCount_le_sqrt_imbalance`.
  -  (lines 133–140): `isMinimallyEulerian_arcCount_le`.

## Formalization Notes

None. All results in this module are proved under standard Lean axioms.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2210_10259

section ImbalanceCount
variable {V : Type*} [Fintype V]

/-- The path-imbalance count `p_#(D) = (1 / 2) ∑_u |d⁺(u) - d⁻(u)|` of a finite digraph `D`. -/
noncomputable def imbalanceCount (D : Digraph V) : ℕ :=
  (∑ u : V, Int.natAbs ((D.outDegree u : ℤ) - (D.inDegree u : ℤ))) / 2

/-- Definitional unfolding of `imbalanceCount`. -/
lemma imbalanceCount_def (D : Digraph V) :
    imbalanceCount D =
      (∑ u : V, Int.natAbs ((D.outDegree u : ℤ) - (D.inDegree u : ℤ))) / 2 := by rfl

private lemma sum_out_sub_in_eq_sum_in_sub_out (D : Digraph V) :
    ∑ u : V, (D.outDegree u - D.inDegree u) = ∑ u : V, (D.inDegree u - D.outDegree u) := by
  have h1 : ∑ u : V, (D.outDegree u : ℤ) = ∑ u : V, (D.inDegree u : ℤ) := by
    exact_mod_cast D.sum_outDegree_eq_sum_inDegree
  have h2 : ∑ u : V, ((D.outDegree u : ℤ) - (D.inDegree u : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, h1, sub_self]
  have h3 : ∑ u : V, ((D.outDegree u : ℤ) - (D.inDegree u : ℤ)) =
      ((∑ u : V, (D.outDegree u - D.inDegree u) : ℕ) : ℤ) -
        ((∑ u : V, (D.inDegree u - D.outDegree u) : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    omega
  rw [h3] at h2
  exact_mod_cast sub_eq_zero.mp h2

private lemma sum_natAbs_eq_two_mul_sum_pos (D : Digraph V) :
    ∑ u : V, Int.natAbs ((D.outDegree u : ℤ) - (D.inDegree u : ℤ)) =
      2 * ∑ u : V, (D.outDegree u - D.inDegree u) := by
  have hpt : ∀ u : V, Int.natAbs ((D.outDegree u : ℤ) - (D.inDegree u : ℤ)) =
      (D.outDegree u - D.inDegree u) + (D.inDegree u - D.outDegree u) := fun u ↦ by omega
  rw [Finset.sum_congr rfl fun u _ ↦ hpt u, Finset.sum_add_distrib,
    ← sum_out_sub_in_eq_sum_in_sub_out D, two_mul]

/-- The sum of vertex imbalances is even, so `2 * imbalanceCount D` equals
`∑ u, |(D.outDegree u : ℤ) - (D.inDegree u : ℤ)|`. -/
theorem two_mul_imbalanceCount (D : Digraph V) :
    2 * imbalanceCount D = ∑ u : V, Int.natAbs ((D.outDegree u : ℤ) - (D.inDegree u : ℤ)) := by
  rw [imbalanceCount_def, sum_natAbs_eq_two_mul_sum_pos, Nat.mul_div_cancel_left _ (by decide)]

/-- `imbalanceCount D` equals the total positive out-degree excess `∑ u, (d⁺(u) - d⁻(u))`. -/
theorem imbalanceCount_eq_sum_pos (D : Digraph V) :
    imbalanceCount D = ∑ u : V, (D.outDegree u - D.inDegree u) := by
  rw [imbalanceCount_def, sum_natAbs_eq_two_mul_sum_pos, Nat.mul_div_cancel_left _ (by decide)]

/-- `imbalanceCount D` equals the total positive in-degree excess `∑ u, (d⁻(u) - d⁺(u))`. -/
theorem imbalanceCount_eq_sum_neg (D : Digraph V) :
    imbalanceCount D = ∑ u : V, (D.inDegree u - D.outDegree u) := by
  rw [imbalanceCount_eq_sum_pos, sum_out_sub_in_eq_sum_in_sub_out]

/-- Reversing all arcs preserves `imbalanceCount`. -/
@[simp] theorem imbalanceCount_reverse (D : Digraph V) :
    imbalanceCount D.reverse = imbalanceCount D := by
  rw [imbalanceCount_eq_sum_pos, imbalanceCount_eq_sum_neg]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Digraph.outDegree_reverse, Digraph.inDegree_reverse]

/-- A finite digraph has `imbalanceCount D = 0` if and only if it is balanced. -/
theorem imbalanceCount_eq_zero_iff_isBalanced {D : Digraph V} :
    imbalanceCount D = 0 ↔ D.IsBalanced := by
  rw [← mul_eq_zero_iff_left (by decide : (2 : ℕ) ≠ 0), two_mul_imbalanceCount,
    Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj,
    Digraph.isBalanced_iff]
  exact forall_congr' fun _ ↦ eq_comm

/-- The empty digraph `⊥` has zero path imbalance. -/
@[simp] theorem imbalanceCount_bot : imbalanceCount (⊥ : Digraph V) = 0 :=
  imbalanceCount_eq_zero_iff_isBalanced.mpr Digraph.isBalanced_bot

private lemma outDegree_sup_of_disjoint {D₁ D₂ : Digraph V} (hdisj : Disjoint D₁ D₂) (v : V) :
    (D₁ ⊔ D₂).outDegree v = D₁.outDegree v + D₂.outDegree v := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
    show (D₁ ⊔ D₂).outNeighborSet v = D₁.outNeighborSet v ∪ D₂.outNeighborSet v by ext; simp]
  refine Set.ncard_union_eq (Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_)
    (Set.toFinite _) (Set.toFinite _)
  have hbot : (D₁ ⊓ D₂).Adj v w := ⟨hw₁, hw₂⟩
  rwa [disjoint_iff.mp hdisj] at hbot

private lemma inDegree_sup_of_disjoint {D₁ D₂ : Digraph V} (hdisj : Disjoint D₁ D₂) (v : V) :
    (D₁ ⊔ D₂).inDegree v = D₁.inDegree v + D₂.inDegree v := by
  have hdisj_rev : Disjoint D₁.reverse D₂.reverse := by
    rw [disjoint_iff, ← Digraph.reverse_inf, disjoint_iff.mp hdisj, Digraph.reverse_bot]
  rw [← Digraph.outDegree_reverse, Digraph.reverse_sup, outDegree_sup_of_disjoint hdisj_rev,
    Digraph.outDegree_reverse, Digraph.outDegree_reverse]

/-- `imbalanceCount` is subadditive under arc-disjoint digraph suprema. -/
theorem imbalanceCount_le_add_of_disjoint {D₁ D₂ : Digraph V} (hdisj : Disjoint D₁ D₂) :
    imbalanceCount (D₁ ⊔ D₂) ≤ imbalanceCount D₁ + imbalanceCount D₂ := by
  rw [imbalanceCount_eq_sum_pos, imbalanceCount_eq_sum_pos, imbalanceCount_eq_sum_pos,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [outDegree_sup_of_disjoint hdisj u, inDegree_sup_of_disjoint hdisj u]
  omega

/-- The path imbalance of `D` never exceeds its arc count. -/
theorem imbalanceCount_le_arcCount (D : Digraph V) : imbalanceCount D ≤ D.arcCount := by
  rw [imbalanceCount_eq_sum_pos, ← D.sum_outDegree_eq_arcCount]
  exact Finset.sum_le_sum fun u _ ↦ Nat.sub_le _ _

private lemma outDegree_sdiff_add_of_le {D T : Digraph V} (hTD : T ≤ D) (v : V) :
    (D \ T).outDegree v + T.outDegree v = D.outDegree v := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard]
  have hunion : (D \ T).outNeighborSet v ∪ T.outNeighborSet v = D.outNeighborSet v := by
    ext w
    simp only [Set.mem_union, Digraph.mem_outNeighborSet_iff, Digraph.sdiff_adj]
    exact ⟨fun h ↦ h.elim And.left (@hTD v w),
      fun h ↦ by by_cases hT : T.Adj v w; exacts [.inr hT, .inl ⟨h, hT⟩]⟩
  have hdisj : Disjoint ((D \ T).outNeighborSet v) (T.outNeighborSet v) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂
  rw [← hunion]
  exact (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm

private lemma inDegree_sdiff_add_of_le {D T : Digraph V} (hTD : T ≤ D) (v : V) :
    (D \ T).inDegree v + T.inDegree v = D.inDegree v := by
  rw [← Digraph.outDegree_reverse, Digraph.reverse_sdiff,
    ← Digraph.outDegree_reverse (D := T), ← Digraph.outDegree_reverse (D := D)]
  exact outDegree_sdiff_add_of_le (Digraph.reverse_mono hTD) v

/-- Removing a subdigraph `T ≤ D` from a balanced digraph `D` preserves `imbalanceCount`:
`imbalanceCount (D \ T) = imbalanceCount T`. -/
theorem imbalanceCount_sdiff_eq_of_isBalanced {D T : Digraph V}
    (hD : D.IsBalanced) (hTD : T ≤ D) : imbalanceCount (D \ T) = imbalanceCount T := by
  rw [imbalanceCount_eq_sum_pos, imbalanceCount_eq_sum_neg]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hout := outDegree_sdiff_add_of_le hTD u
  have hin := inDegree_sdiff_add_of_le hTD u
  have hbal := hD u
  omega

private lemma imbalanceCount_sdiff_le_card_sub_one_of_isBalanced_of_isRootedTree {D T : Digraph V}
    (hD : D.IsBalanced) (hTD : T ≤ D) (hT : T.IsRootedTree) :
    imbalanceCount (D \ T) ≤ Fintype.card V - 1 := by
  rw [imbalanceCount_sdiff_eq_of_isBalanced hD hTD]
  have hle := imbalanceCount_le_arcCount T
  have harc := hT.arcCount_add_one_eq_card
  omega

end ImbalanceCount

section AcyclicPathDecomposition

private lemma count_fst_arrows_add_ite_eq {U : Type*} [DecidableEq U] {Q : U → U → Type*}
    {s t : U} (p : TauCeti.ArrowWalk Q s t) (u : U) :
    (p.arrows.map (·.1)).count u + (if t = u then 1 else 0) =
      (p.arrows.map (·.2.1)).count u + (if s = u then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    simp only [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      List.count_append, List.count_singleton, beq_iff_eq]
    omega

private lemma card_filter_toFinset_eq_count {α V : Type*} [DecidableEq α] [DecidableEq V]
    (L : List α) (hL : L.Nodup) (f : α → V) (u : V) :
    #(L.toFinset.filter fun a ↦ f a = u) = (L.map f).count u := by
  have hfeq : L.toFinset.filter (fun a ↦ f a = u) = (L.filter fun a ↦ f a == u).toFinset := by
    ext a
    simp [beq_iff_eq]
  have hlen : ∀ l : List α, (l.filter fun a ↦ f a == u).length = (l.map f).count u := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      split_ifs <;> simp [List.length_cons, ih]
  rw [hfeq, List.toFinset_card_of_nodup (hL.filter _), hlen L]

private lemma nodup_flatMap_walk_arrows {V : Type*} {D : Digraph V}
    {Ps : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t)}
    (hnodup : ∀ p ∈ Ps, p.2.2.arrows.Nodup)
    (hdisj : Ps.Pairwise (fun p₁ p₂ ↦ p₁.2.2.arrows.Disjoint p₂.2.2.arrows)) :
    (Ps.flatMap (·.2.2.arrows)).Nodup := by
  induction Ps with
  | nil => exact List.nodup_nil
  | cons p Ps ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatMap_cons]
    refine (hnodup p List.mem_cons_self).append
      (ih (fun q hq ↦ hnodup q (List.mem_cons_of_mem p hq)) hdisj.2) fun a ha₁ ha₂ ↦ ?_
    obtain ⟨q, hq, ha'⟩ := List.mem_flatMap.mp ha₂
    exact hdisj.1 q hq ha₁ ha'

private lemma flatMap_out_sub_in_le {V : Type*} [DecidableEq V] {D : Digraph V}
    (Ps : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t)) (u : V) :
    ((Ps.flatMap (·.2.2.arrows)).map (·.1)).count u ≤
      ((Ps.flatMap (·.2.2.arrows)).map (·.2.1)).count u + (Ps.filter (·.1 == u)).length := by
  induction Ps with
  | nil => simp
  | cons p Ps ih =>
    have htel := count_fst_arrows_add_ite_eq p.2.2 u
    simp only [List.flatMap_cons, List.map_append, List.count_append, List.filter_cons]
    by_cases hpu : p.1 = u
    · have h1 : (if p.1 = u then 1 else 0) = 1 := by simp [hpu]
      have h2 : (p.1 == u) = true := beq_iff_eq.mpr hpu
      rw [h2]
      simp only [↓reduceIte, List.length_cons]
      omega
    · have h1 : (if p.1 = u then 1 else 0) = 0 := by simp [hpu]
      have h2 : (p.1 == u) = false := beq_false_of_ne hpu
      rw [h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

private def liftArrow {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (a : Σ x y, D₁.AdjHom x y) : Σ x y, D₂.AdjHom x y :=
  ⟨a.1, a.2.1, ⟨hle a.2.2.down⟩⟩

private lemma liftArrow_injective {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    Injective (liftArrow hle) := by
  rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
  obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hy)
  simp [Subsingleton.elim e₁ e₂]

private lemma liftDeletedArrow_notMem {V : Type*} {D : Digraph V} {F : Set (Σ x y, D.AdjHom x y)}
    (hRle : D.deleteArrows F ≤ D) (a : Σ x y, (D.deleteArrows F).AdjHom x y) :
    liftArrow hRle a ∉ F := by
  obtain ⟨e, he⟩ := Digraph.deleteArrows_adj.mp a.2.2.down
  simpa [liftArrow, Subsingleton.elim _ e] using he

private lemma arrows_mapArrowWalk_id {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {s t : V} (p : TauCeti.ArrowWalk D₁.AdjHom s t) :
    (Digraph.Hom.mapArrowWalk (D := D₁) (E := D₂) ⟨id, @hle⟩ p).arrows =
      p.arrows.map (liftArrow hle) :=
  Digraph.Hom.arrows_mapArrowWalk (D := D₁) (E := D₂) ⟨id, @hle⟩ p

variable {V : Type*} [Fintype V]

private lemma outDegree_eq_deleteArrows_add_count [DecidableEq V] (D : Digraph V)
    (L : List (Σ x y, D.AdjHom x y)) (hL : L.Nodup) (u : V) :
    D.outDegree u = (D.deleteArrows {a | a ∈ L}).outDegree u + (L.map (·.1)).count u := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  let Sw : Finset V := (L.toFinset.filter fun a ↦ a.1 = u).image (·.2.1)
  have hinj : Set.InjOn (·.2.1 : (Σ x y, D.AdjHom x y) → V) ↑(L.toFinset.filter (·.1 = u)) :=
    fun ⟨_, _, e₁⟩ h₁ ⟨_, _, e₂⟩ h₂ (hy : _ = _) ↦ by
      obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.mp h₁).2.symm, (Finset.mem_filter.mp h₂).2.symm
      cases hy
      simp [Subsingleton.elim e₁ e₂]
  rw [← (Finset.card_image_of_injOn hinj).trans (card_filter_toFinset_eq_count L hL (·.1) u)]
  have hdisj :
      Disjoint (Finset.univ.filter fun w ↦ (D.deleteArrows {a | a ∈ L}).Adj u w) Sw :=
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨e₁, he₁⟩ := Digraph.deleteArrows_adj.mp (Finset.mem_filter.mp hw₁).2
      obtain ⟨⟨_, _, e₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hw₂
      obtain ⟨he₂L, rfl⟩ := Finset.mem_filter.mp hmem
      exact he₁ (by simpa [Subsingleton.elim e₁ e₂] using List.mem_toFinset.mp he₂L)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Digraph.deleteArrows_adj, Set.mem_ofPred_eq, Sw, Finset.mem_image, List.mem_toFinset]
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · by_cases hmem : (⟨u, w, ⟨hadj⟩⟩ : Σ x y, D.AdjHom x y) ∈ L
    exacts [.inr ⟨⟨u, w, ⟨hadj⟩⟩, ⟨hmem, rfl⟩, rfl⟩, .inl ⟨⟨hadj⟩, hmem⟩]
  · rcases h with ⟨e, _⟩ | ⟨⟨_, _, e⟩, ⟨_, rfl⟩, rfl⟩ <;> exact e.down

private lemma inDegree_eq_deleteArrows_add_count [DecidableEq V] (D : Digraph V)
    (L : List (Σ x y, D.AdjHom x y)) (hL : L.Nodup) (u : V) :
    D.inDegree u = (D.deleteArrows {a | a ∈ L}).inDegree u + (L.map (·.2.1)).count u := by
  let rev (a : Σ x y, D.AdjHom x y) : Σ x y, D.reverse.AdjHom x y := ⟨a.2.1, a.1, ⟨a.2.2.down⟩⟩
  have hrev_inj : Injective rev := fun ⟨_, _, e₁⟩ ⟨_, _, e₂⟩ h ↦ by
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.mp h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hx)
    simp [Subsingleton.elim e₁ e₂]
  have hdel : (D.deleteArrows {a | a ∈ L}).reverse =
      D.reverse.deleteArrows {b | b ∈ L.map rev} := by
    ext x y
    simp only [Digraph.reverse_adj, Digraph.deleteArrows_adj, Set.mem_ofPred_eq, List.mem_map]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨⟨e.down⟩, fun ⟨⟨ax, ay, ae⟩, ha, hab⟩ ↦ he ?_⟩,
      fun ⟨e, he⟩ ↦ ⟨⟨e.down⟩, fun ha ↦
        he ⟨⟨y, x, ⟨e.down⟩⟩, by simpa [Subsingleton.elim _ e], rfl⟩⟩⟩
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.mp hab
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hx)
    simpa [Subsingleton.elim ae e] using ha
  calc
    D.inDegree u = D.reverse.outDegree u := (Digraph.outDegree_reverse D u).symm
    _ = (D.reverse.deleteArrows {b | b ∈ L.map rev}).outDegree u +
          ((L.map rev).map (·.1)).count u :=
        outDegree_eq_deleteArrows_add_count D.reverse (L.map rev) (hL.map hrev_inj) u
    _ = (D.deleteArrows {a | a ∈ L}).inDegree u + (L.map (·.2.1)).count u := by
        rw [← hdel, Digraph.outDegree_reverse, List.map_map]
        rfl

private lemma arcCount_eq_deleteArrows_add_length (D : Digraph V)
    (L : List (Σ x y, D.AdjHom x y)) (hL : L.Nodup) :
    D.arcCount = (D.deleteArrows {a | a ∈ L}).arcCount + L.length := by
  classical
  have hsum : ∀ l : List V, ∑ u : V, l.count u = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp_rw [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]
      simp [beq_iff_eq]
  rw [← D.sum_outDegree_eq_arcCount, ← (D.deleteArrows {a | a ∈ L}).sum_outDegree_eq_arcCount]
  simp_rw [outDegree_eq_deleteArrows_add_count D L hL, Finset.sum_add_distrib, hsum,
    List.length_map]

private lemma imbalanceCount_deleteArrows_of_degrees {D : Digraph V} {s t : V}
    (hs : D.inDegree s < D.outDegree s) (ht : D.outDegree t < D.inDegree t)
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hp : p.arrows.Nodup) :
    imbalanceCount (D.deleteArrows {a | a ∈ p.arrows}) + 1 = imbalanceCount D := by
  classical
  let D' := D.deleteArrows {a | a ∈ p.arrows}
  have hst : s ≠ t := by rintro rfl; omega
  have hpt : ∀ u : V,
      (D'.outDegree u - D'.inDegree u) + (if u = s then 1 else 0) =
        D.outDegree u - D.inDegree u := by
    intro u
    by_cases hus : u = s
    · subst u
      have hout := outDegree_eq_deleteArrows_add_count D p.arrows hp s
      have hin := inDegree_eq_deleteArrows_add_count D p.arrows hp s
      have htel := count_fst_arrows_add_ite_eq p s
      have h1 : (if t = s then 1 else 0) = 0 := by simp [hst.symm]
      have h2 : (if s = s then 1 else 0) = 1 := by simp
      dsimp only [D'] at hout hin ⊢
      omega
    · by_cases hut : u = t
      · subst u
        have hout := outDegree_eq_deleteArrows_add_count D p.arrows hp t
        have hin := inDegree_eq_deleteArrows_add_count D p.arrows hp t
        have htel := count_fst_arrows_add_ite_eq p t
        have h1 : (if t = t then 1 else 0) = 1 := by simp
        have h2 : (if s = t then 1 else 0) = 0 := by simp [hst]
        have h3 : (if t = s then 1 else 0) = 0 := by simp [hus]
        dsimp only [D'] at hout hin ⊢
        omega
      · have hout := outDegree_eq_deleteArrows_add_count D p.arrows hp u
        have hin := inDegree_eq_deleteArrows_add_count D p.arrows hp u
        have htel := count_fst_arrows_add_ite_eq p u
        have h1 : (if t = u then 1 else 0) = 0 := by simp [Ne.symm hut]
        have h2 : (if s = u then 1 else 0) = 0 := by simp [Ne.symm hus]
        have h3 : (if u = s then 1 else 0) = 0 := by simp [hus]
        dsimp only [D'] at hout hin ⊢
        omega
  have h1 : ∑ u : V, (if u = s then (1 : ℕ) else 0) = 1 := by simp
  calc
    imbalanceCount D' + 1
        = (∑ u : V, (D'.outDegree u - D'.inDegree u)) +
            ∑ u : V, (if u = s then 1 else 0) := by
          rw [imbalanceCount_eq_sum_pos, h1]
    _ = ∑ u : V, ((D'.outDegree u - D'.inDegree u) + if u = s then 1 else 0) :=
          Finset.sum_add_distrib.symm
    _ = ∑ u : V, (D.outDegree u - D.inDegree u) :=
          Finset.sum_congr rfl fun u _ ↦ hpt u
    _ = imbalanceCount D := (imbalanceCount_eq_sum_pos D).symm

private lemma exists_path_reducing_imbalance {D : Digraph V} (hD : D.IsAcyclic) (hne : D ≠ ⊥) :
    ∃ (s t : V) (p : TauCeti.ArrowWalk D.AdjHom s t),
      0 < p.length ∧ p.IsPath ∧
        imbalanceCount (D.deleteArrows {a | a ∈ p.arrows}) + 1 = imbalanceCount D := by
  classical
  have hnbal : ¬ D.IsBalanced := by
    intro hbal
    obtain ⟨u, w, huw⟩ := Digraph.arcCount_pos_iff.mp
      (Nat.pos_of_ne_zero (mt Digraph.arcCount_eq_zero_iff.mp hne))
    exact hD u (TransGen.head' huw (hbal.reflTransGen_of_adj huw))
  have hex_s : ∃ s : V, D.inDegree s < D.outDegree s := by
    by_contra hnone
    push Not at hnone
    have heq : ∀ v ∈ (Finset.univ : Finset V), D.outDegree v = D.inDegree v :=
      (Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hnone v)).mp D.sum_outDegree_eq_sum_inDegree
    exact hnbal fun v ↦ (heq v (Finset.mem_univ v)).symm
  obtain ⟨s, hs⟩ := hex_s
  let S : Finset V := Finset.univ.filter fun v ↦ ReflTransGen D.Adj s v
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
  have hout_zero : D.outCutArcCount S = 0 := by
    rw [Digraph.outCutArcCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨x, y⟩ _ ⟨hxS, hyS, hxy⟩
    exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hxS).2.tail hxy⟩)
  have hcut := D.sum_outDegree_add_inCutArcCount_eq S
  rw [hout_zero, add_zero] at hcut
  have hex_t : ∃ t ∈ S, D.outDegree t < D.inDegree t := by
    by_contra hnone
    push Not at hnone
    have hlt := Finset.sum_lt_sum (f := D.inDegree) (g := D.outDegree) (fun v hv ↦ hnone v hv)
      ⟨s, hsS, hs⟩
    omega
  obtain ⟨t, htS, ht⟩ := hex_t
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (Finset.mem_filter.mp htS).2
  have hst : s ≠ t := by rintro rfl; omega
  have hplen : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦
    hst (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ s t p h0)
  have hpath : p.IsPath := hD.isPath_arrowWalk p
  exact ⟨s, t, p, hplen, hpath, imbalanceCount_deleteArrows_of_degrees hs ht p hpath.nodup_arrows⟩

private lemma exists_acyclic_path_decomposition_aux :
    ∀ (m : ℕ) (D : Digraph V), D.arcCount = m → D.IsAcyclic →
      ∃ Ps : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t),
        Ps.length = imbalanceCount D ∧
        (∀ p ∈ Ps, 0 < p.2.2.length ∧ p.2.2.IsPath) ∧
        Ps.Pairwise (fun p₁ p₂ ↦ p₁.2.2.arrows.Disjoint p₂.2.2.arrows) ∧
        ∀ a : Σ x y, D.AdjHom x y, ∃ p ∈ Ps, a ∈ p.2.2.arrows := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hm hD
    by_cases hzero : D.arcCount = 0
    · have hbot : D = ⊥ := Digraph.arcCount_eq_zero_iff.mp hzero
      subst hbot
      exact ⟨[], by simp, by simp, List.Pairwise.nil, fun a ↦ a.2.2.down.elim⟩
    · have hne : D ≠ ⊥ := mt (fun h ↦ h ▸ Digraph.arcCount_bot) hzero
      obtain ⟨s, t, p, hplen, hpath, himb⟩ := exists_path_reducing_imbalance hD hne
      let F : Set (Σ x y, D.AdjHom x y) := {a | a ∈ p.arrows}
      let R := D.deleteArrows F
      have harc : m = R.arcCount + p.arrows.length := by
        rw [← hm, arcCount_eq_deleteArrows_add_length D p.arrows hpath.nodup_arrows]
      have hRlt : R.arcCount < m := by
        have hp_pos : 0 < p.arrows.length := p.length_arrows ▸ hplen
        omega
      have hRle : R ≤ D := fun _ _ hadj ↦ (Digraph.deleteArrows_adj.mp hadj).choose.down
      have hRAcyc : R.IsAcyclic := hD.anti hRle
      obtain ⟨Ps', hlen', hmem', hdisj', hcov'⟩ := ih R.arcCount hRlt R rfl hRAcyc
      let ι : R.Hom D := ⟨id, @hRle⟩
      let liftPath (q : Σ a b : V, TauCeti.ArrowWalk R.AdjHom a b) :
          Σ a b : V, TauCeti.ArrowWalk D.AdjHom a b := ⟨q.1, q.2.1, ι.mapArrowWalk q.2.2⟩
      refine ⟨⟨s, t, p⟩ :: Ps'.map liftPath, ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons, List.length_map, hlen']
        exact himb
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hplen, hpath⟩
        · obtain ⟨q', hq'mem, rfl⟩ := List.mem_map.mp hq'
          have hq'spec := hmem' q' hq'mem
          refine ⟨by simpa [liftPath] using hq'spec.1, ?_⟩
          rw [TauCeti.ArrowWalk.isPath_def, ι.vertices_mapArrowWalk]
          exact ((TauCeti.ArrowWalk.isPath_def _).mp hq'spec.2).map Function.injective_id
      · rw [List.pairwise_cons, List.pairwise_map]
        refine ⟨fun q hq a ha₀ ha ↦ ?_, hdisj'.imp fun hd a ha₁ ha₂ ↦ ?_⟩
        · obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
          rw [arrows_mapArrowWalk_id hRle] at ha
          obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
          exact liftDeletedArrow_notMem hRle a' ha₀
        · rw [arrows_mapArrowWalk_id hRle] at ha₁ ha₂
          obtain ⟨a₁, ha₁', h₁⟩ := List.mem_map.mp ha₁
          obtain ⟨a₂, ha₂', h₂⟩ := List.mem_map.mp ha₂
          exact hd (liftArrow_injective hRle (h₁.trans h₂.symm) ▸ ha₁') ha₂'
      · intro a
        by_cases ha : a ∈ p.arrows
        · exact ⟨⟨s, t, p⟩, List.mem_cons_self, ha⟩
        · have hRadj : R.Adj a.1 a.2.1 := Digraph.deleteArrows_adj.mpr ⟨a.2.2, ha⟩
          obtain ⟨q', hq', ha'⟩ := hcov' ⟨a.1, a.2.1, ⟨hRadj⟩⟩
          have heq : liftArrow hRle ⟨a.1, a.2.1, ⟨hRadj⟩⟩ = a := by
            rcases a with ⟨x, y, e⟩
            simp [liftArrow, Subsingleton.elim _ e]
          refine ⟨liftPath q', List.mem_cons_of_mem _ (List.mem_map_of_mem hq'), ?_⟩
          rw [arrows_mapArrowWalk_id hRle]
          exact heq ▸ List.mem_map_of_mem ha'

/-- **Acyclic path decomposition**: every finite acyclic digraph `D` decomposes into
`imbalanceCount D` arc-disjoint simple directed paths of positive length covering all arcs of `D`.
-/
theorem exists_acyclic_path_decomposition {D : Digraph V} (hD : D.IsAcyclic) :
    ∃ Ps : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t),
      Ps.length = imbalanceCount D ∧
      (∀ p ∈ Ps, 0 < p.2.2.length ∧ p.2.2.IsPath) ∧
      Ps.Pairwise (fun p₁ p₂ ↦ p₁.2.2.arrows.Disjoint p₂.2.2.arrows) ∧
      ∀ a : Σ x y, D.AdjHom x y, ∃ p ∈ Ps, a ∈ p.2.2.arrows :=
  exists_acyclic_path_decomposition_aux D.arcCount D rfl hD

private lemma degrees_eq_count_of_forall_mem [DecidableEq V] (D : Digraph V)
    (L : List (Σ x y, D.AdjHom x y)) (hL : L.Nodup) (hall : ∀ a, a ∈ L) (u : V) :
    D.outDegree u = (L.map (·.1)).count u ∧ D.inDegree u = (L.map (·.2.1)).count u := by
  have huniv : {a : Σ x y, D.AdjHom x y | a ∈ L} = Set.univ := Set.eq_univ_of_forall hall
  have hout := outDegree_eq_deleteArrows_add_count D L hL u
  have hin := inDegree_eq_deleteArrows_add_count D L hL u
  rw [huniv, Digraph.deleteArrows_univ, Digraph.outDegree_bot, zero_add] at hout
  rw [huniv, Digraph.deleteArrows_univ, Digraph.inDegree_bot, zero_add] at hin
  exact ⟨hout, hin⟩

private lemma sum_filter_eq_length [DecidableEq V] {α : Type*} (L : List α) (f : α → V) :
    ∑ u : V, (L.filter fun x ↦ f x == u).length = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 : ∀ u : V, ((a :: L).filter fun x ↦ f x == u).length =
        (L.filter fun x ↦ f x == u).length + if f a = u then 1 else 0 := fun u ↦ by
      by_cases h : f a = u <;> simp [h]
    have h2 : ∑ u : V, (if f a = u then (1 : ℕ) else 0) = 1 := by simp
    simp_rw [h1, Finset.sum_add_distrib, ih, h2, List.length_cons]

/-- **Optimality of path decomposition**: any arc-disjoint walk family covering `D` uses at least
`imbalanceCount D` walks. -/
theorem imbalanceCount_le_length_of_disjoint_walk_cover {D : Digraph V}
    {Ps : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t)}
    (hnodup : ∀ p ∈ Ps, p.2.2.arrows.Nodup)
    (hdisj : Ps.Pairwise (fun p₁ p₂ ↦ p₁.2.2.arrows.Disjoint p₂.2.2.arrows))
    (hcov : ∀ a : Σ x y, D.AdjHom x y, ∃ p ∈ Ps, a ∈ p.2.2.arrows) :
    imbalanceCount D ≤ Ps.length := by
  classical
  let L := Ps.flatMap (·.2.2.arrows)
  have hLnd : L.Nodup := nodup_flatMap_walk_arrows hnodup hdisj
  have hLcov : ∀ a, a ∈ L := fun a ↦ List.mem_flatMap.mpr (hcov a)
  rw [imbalanceCount_eq_sum_pos]
  calc
    ∑ u : V, (D.outDegree u - D.inDegree u)
        ≤ ∑ u : V, (Ps.filter (·.1 == u)).length := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          obtain ⟨hout, hin⟩ := degrees_eq_count_of_forall_mem D L hLnd hLcov u
          dsimp only [L] at hout hin
          have hle := flatMap_out_sub_in_le Ps u
          rw [hout, hin]
          omega
    _ = Ps.length := sum_filter_eq_length Ps (·.1)

/-- Immediate upper bound on the arc count of an acyclic digraph:
`D.arcCount ≤ imbalanceCount D * (Fintype.card V - 1)`. -/
theorem acyclic_arcCount_le_imbalance_mul_card_sub_one {D : Digraph V} (hD : D.IsAcyclic) :
    D.arcCount ≤ imbalanceCount D * (Fintype.card V - 1) := by
  classical
  obtain ⟨Ps, hlen, hmem, hdisj, hcov⟩ := exists_acyclic_path_decomposition hD
  let L := Ps.flatMap (·.2.2.arrows)
  have hLnd : L.Nodup := nodup_flatMap_walk_arrows (fun p hp ↦ (hmem p hp).2.nodup_arrows) hdisj
  have hLuniv : L.toFinset = Finset.univ := by
    ext a
    simp [L, List.mem_flatMap, hcov a]
  have harc : D.arcCount = (Ps.map (fun p ↦ p.2.2.length)).sum := by
    rw [Digraph.arcCount_eq_card_sigmaAdjHom, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← hLuniv, List.toFinset_card_of_nodup hLnd]
    simp [L, List.length_flatMap]
  have hle_sum : (Ps.map (fun p ↦ p.2.2.length)).sum ≤ Ps.length * (Fintype.card V - 1) := by
    have hpt : ∀ p ∈ Ps, p.2.2.length ≤ Fintype.card V - 1 := by
      intro p hp
      have hlen_v : p.2.2.length + 1 = p.2.2.vertices.length := by
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
          List.length_map, TauCeti.ArrowWalk.length_arrows]
      have hnd_v : p.2.2.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p.2.2).mp (hmem p hp).2
      have hcard := hnd_v.length_le_card
      omega
    calc
      (Ps.map (fun p ↦ p.2.2.length)).sum
          ≤ (Ps.map (fun _ ↦ Fintype.card V - 1)).sum :=
            List.sum_le_sum fun p hp ↦ hpt p hp
      _ = Ps.length * (Fintype.card V - 1) := by simp
  rw [harc, ← hlen]
  exact hle_sum

private lemma flatMap_closed_fst_eq_snd {U : Type*} [DecidableEq U] {D : Digraph U}
    (Cs : List (Σ v : U, TauCeti.ArrowWalk D.AdjHom v v)) (u : U) :
    ((Cs.flatMap (·.2.arrows)).map (·.1)).count u =
      ((Cs.flatMap (·.2.arrows)).map (·.2.1)).count u := by
  induction Cs with
  | nil => simp
  | cons c Cs ih =>
    have hc := count_fst_arrows_add_ite_eq c.2 u
    simp only [List.flatMap_cons, List.map_append, List.count_append]
    omega

private lemma imbalanceCount_deleteArrows_closed {D : Digraph V} {v : V}
    (c : TauCeti.ArrowWalk D.AdjHom v v) (hc : c.arrows.Nodup) :
    imbalanceCount (D.deleteArrows {a | a ∈ c.arrows}) = imbalanceCount D := by
  classical
  rw [imbalanceCount_eq_sum_pos, imbalanceCount_eq_sum_pos]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hout := outDegree_eq_deleteArrows_add_count D c.arrows hc u
  have hin := inDegree_eq_deleteArrows_add_count D c.arrows hc u
  have htel := count_fst_arrows_add_ite_eq c u
  omega

private lemma exists_dipath_dicycle_decomposition_aux :
    ∀ (m : ℕ) (D : Digraph V), D.arcCount = m →
      ∃ (Ps : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t))
        (Cs : List (Σ v : V, TauCeti.ArrowWalk D.AdjHom v v)),
        Ps.length = imbalanceCount D ∧
        (∀ p ∈ Ps, 0 < p.2.2.length ∧ p.2.2.IsPath) ∧
        (∀ c ∈ Cs, c.2.IsCycle) ∧
        Ps.Pairwise (fun p₁ p₂ ↦ p₁.2.2.arrows.Disjoint p₂.2.2.arrows) ∧
        Cs.Pairwise (fun c₁ c₂ ↦ c₁.2.arrows.Disjoint c₂.2.arrows) ∧
        (∀ p ∈ Ps, ∀ c ∈ Cs, p.2.2.arrows.Disjoint c.2.arrows) ∧
        ∀ a : Σ x y, D.AdjHom x y,
          (∃ p ∈ Ps, a ∈ p.2.2.arrows) ∨ (∃ c ∈ Cs, a ∈ c.2.arrows) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hm
    by_cases hA : D.IsAcyclic
    · obtain ⟨Ps, hlen, hmem, hdisj, hcov⟩ := exists_acyclic_path_decomposition hA
      exact ⟨Ps, [], hlen, hmem, by simp, hdisj, List.Pairwise.nil, by simp,
        fun a ↦ .inl (hcov a)⟩
    · classical
      rw [Digraph.isAcyclic_iff_not_exists_isCycle] at hA
      push Not at hA
      obtain ⟨v, c, hc⟩ := hA
      let F : Set (Σ x y, D.AdjHom x y) := {a | a ∈ c.arrows}
      let R := D.deleteArrows F
      have harc : m = R.arcCount + c.arrows.length := by
        rw [← hm, arcCount_eq_deleteArrows_add_length D c.arrows hc.nodup_arrows]
      have hRlt : R.arcCount < m := by
        have hc_pos : 0 < c.arrows.length :=
          c.length_arrows ▸ (TauCeti.ArrowWalk.isCycle_def c |>.mp hc).1
        omega
      have hRle : R ≤ D := fun _ _ hadj ↦ (Digraph.deleteArrows_adj.mp hadj).choose.down
      obtain ⟨Ps', Cs', hlen', hPmem', hCmem', hPdisj', hCdisj', hPCdisj', hcov'⟩ :=
        ih R.arcCount hRlt R rfl
      let ι : R.Hom D := ⟨id, @hRle⟩
      let liftP (q : Σ a b : V, TauCeti.ArrowWalk R.AdjHom a b) :
          Σ a b : V, TauCeti.ArrowWalk D.AdjHom a b := ⟨q.1, q.2.1, ι.mapArrowWalk q.2.2⟩
      let liftC (q : Σ w : V, TauCeti.ArrowWalk R.AdjHom w w) :
          Σ w : V, TauCeti.ArrowWalk D.AdjHom w w := ⟨q.1, ι.mapArrowWalk q.2⟩
      refine ⟨Ps'.map liftP, ⟨v, c⟩ :: Cs'.map liftC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_map, hlen', imbalanceCount_deleteArrows_closed c hc.nodup_arrows]
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hqs := hPmem' q hq
        refine ⟨by simpa [liftP] using hqs.1, ?_⟩
        rw [TauCeti.ArrowWalk.isPath_def, ι.vertices_mapArrowWalk]
        exact ((TauCeti.ArrowWalk.isPath_def _).mp hqs.2).map Function.injective_id
      · intro cy hcy
        rcases List.mem_cons.mp hcy with rfl | hcy'
        · exact hc
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcy'
          have hqs := (TauCeti.ArrowWalk.isCycle_def _).mp (hCmem' q hq)
          rw [TauCeti.ArrowWalk.isCycle_def, ι.length_mapArrowWalk, ι.vertices_mapArrowWalk,
            ← List.map_tail]
          exact ⟨hqs.1, hqs.2.map Function.injective_id⟩
      · rw [List.pairwise_map]
        refine hPdisj'.imp fun hd a ha₁ ha₂ ↦ ?_
        rw [arrows_mapArrowWalk_id hRle] at ha₁ ha₂
        obtain ⟨a₁, ha₁', h₁⟩ := List.mem_map.mp ha₁
        obtain ⟨a₂, ha₂', h₂⟩ := List.mem_map.mp ha₂
        exact hd (liftArrow_injective hRle (h₁.trans h₂.symm) ▸ ha₁') ha₂'
      · rw [List.pairwise_cons, List.pairwise_map]
        refine ⟨fun cy hcy a ha₀ ha ↦ ?_, hCdisj'.imp fun hd a ha₁ ha₂ ↦ ?_⟩
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hcy
          rw [arrows_mapArrowWalk_id hRle] at ha
          obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
          exact liftDeletedArrow_notMem hRle a' ha₀
        · rw [arrows_mapArrowWalk_id hRle] at ha₁ ha₂
          obtain ⟨a₁, ha₁', h₁⟩ := List.mem_map.mp ha₁
          obtain ⟨a₂, ha₂', h₂⟩ := List.mem_map.mp ha₂
          exact hd (liftArrow_injective hRle (h₁.trans h₂.symm) ▸ ha₁') ha₂'
      · intro p hp cy hcy a hap hacy
        obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hp
        rw [arrows_mapArrowWalk_id hRle] at hap
        obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.mp hap
        rcases List.mem_cons.mp hcy with rfl | hcy'
        · exact liftDeletedArrow_notMem hRle a₁ hacy
        · obtain ⟨qc, hqc, rfl⟩ := List.mem_map.mp hcy'
          rw [arrows_mapArrowWalk_id hRle] at hacy
          obtain ⟨a₂, ha₂, hEq⟩ := List.mem_map.mp hacy
          exact hPCdisj' qp hqp qc hqc (liftArrow_injective hRle hEq.symm ▸ ha₁) ha₂
      · intro a
        by_cases ha : a ∈ c.arrows
        · exact .inr ⟨⟨v, c⟩, List.mem_cons_self, ha⟩
        · have hRadj : R.Adj a.1 a.2.1 := Digraph.deleteArrows_adj.mpr ⟨a.2.2, ha⟩
          have heq : liftArrow hRle ⟨a.1, a.2.1, ⟨hRadj⟩⟩ = a := by
            rcases a with ⟨x, y, e⟩
            simp [liftArrow, Subsingleton.elim _ e]
          rcases hcov' ⟨a.1, a.2.1, ⟨hRadj⟩⟩ with ⟨qp, hqp, hap⟩ | ⟨qc, hqc, hac⟩
          · refine .inl ⟨liftP qp, List.mem_map_of_mem hqp, ?_⟩
            rw [arrows_mapArrowWalk_id hRle]
            exact heq ▸ List.mem_map_of_mem hap
          · refine .inr ⟨liftC qc, List.mem_cons_of_mem _ (List.mem_map_of_mem hqc), ?_⟩
            rw [arrows_mapArrowWalk_id hRle]
            exact heq ▸ List.mem_map_of_mem hac

/-- **General dipath and dicycle decomposition**: every finite digraph `D` admits an arc-disjoint
decomposition into `imbalanceCount D` positive-length simple directed paths and a family of simple
directed cycles. -/
theorem exists_dipath_dicycle_decomposition (D : Digraph V) :
    ∃ (Ps : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t))
      (Cs : List (Σ v : V, TauCeti.ArrowWalk D.AdjHom v v)),
      Ps.length = imbalanceCount D ∧
      (∀ p ∈ Ps, 0 < p.2.2.length ∧ p.2.2.IsPath) ∧
      (∀ c ∈ Cs, c.2.IsCycle) ∧
      Ps.Pairwise (fun p₁ p₂ ↦ p₁.2.2.arrows.Disjoint p₂.2.2.arrows) ∧
      Cs.Pairwise (fun c₁ c₂ ↦ c₁.2.arrows.Disjoint c₂.2.arrows) ∧
      (∀ p ∈ Ps, ∀ c ∈ Cs, p.2.2.arrows.Disjoint c.2.arrows) ∧
      ∀ a : Σ x y, D.AdjHom x y,
        (∃ p ∈ Ps, a ∈ p.2.2.arrows) ∨ (∃ c ∈ Cs, a ∈ c.2.arrows) :=
  exists_dipath_dicycle_decomposition_aux D.arcCount D rfl

/-- **Minimality of `imbalanceCount D` among dipath-and-dicycle decompositions**: any arc-disjoint
decomposition of `D` into open trails `Ps` and closed trails `Cs` requires at least
`imbalanceCount D` open trails (`imbalanceCount D ≤ Ps.length`). -/
theorem imbalanceCount_le_dipath_dicycle_decomposition {D : Digraph V}
    {Ps : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t)}
    {Cs : List (Σ v : V, TauCeti.ArrowWalk D.AdjHom v v)}
    (hP_nodup : ∀ p ∈ Ps, p.2.2.arrows.Nodup)
    (hC_nodup : ∀ c ∈ Cs, c.2.arrows.Nodup)
    (hP_disj : Ps.Pairwise (fun p₁ p₂ ↦ p₁.2.2.arrows.Disjoint p₂.2.2.arrows))
    (hC_disj : Cs.Pairwise (fun c₁ c₂ ↦ c₁.2.arrows.Disjoint c₂.2.arrows))
    (hPC_disj : ∀ p ∈ Ps, ∀ c ∈ Cs, p.2.2.arrows.Disjoint c.2.arrows)
    (hcov : ∀ a : Σ x y, D.AdjHom x y,
      (∃ p ∈ Ps, a ∈ p.2.2.arrows) ∨ (∃ c ∈ Cs, a ∈ c.2.arrows)) :
    imbalanceCount D ≤ Ps.length := by
  classical
  let LP := Ps.flatMap (·.2.2.arrows)
  let Cs' : List (Σ s t : V, TauCeti.ArrowWalk D.AdjHom s t) :=
    Cs.map fun c ↦ ⟨c.1, c.1, c.2⟩
  let LC := Cs.flatMap (·.2.arrows)
  have hLC_eq : LC = Cs'.flatMap (·.2.2.arrows) := by
    simp [LC, Cs', List.flatMap_map]
  have hLP_nd : LP.Nodup := nodup_flatMap_walk_arrows hP_nodup hP_disj
  have hLC_nd : LC.Nodup := by
    rw [hLC_eq]
    refine nodup_flatMap_walk_arrows ?_ (List.pairwise_map.mpr hC_disj)
    intro q hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    exact hC_nodup c hc
  have hL_nd : (LP ++ LC).Nodup := by
    refine hLP_nd.append hLC_nd fun a haP haC ↦ ?_
    obtain ⟨p, hp, ha₁⟩ := List.mem_flatMap.mp haP
    obtain ⟨c, hc, ha₂⟩ := List.mem_flatMap.mp haC
    exact hPC_disj p hp c hc ha₁ ha₂
  have hL_cov : ∀ a, a ∈ LP ++ LC := fun a ↦ by
    rw [List.mem_append]
    exact (hcov a).imp List.mem_flatMap.mpr List.mem_flatMap.mpr
  rw [imbalanceCount_eq_sum_pos]
  calc
    ∑ u : V, (D.outDegree u - D.inDegree u)
        ≤ ∑ u : V, (Ps.filter (·.1 == u)).length := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          obtain ⟨hout, hin⟩ := degrees_eq_count_of_forall_mem D (LP ++ LC) hL_nd hL_cov u
          simp only [List.map_append, List.count_append] at hout hin
          have hclosed := flatMap_closed_fst_eq_snd Cs u
          have hopen := flatMap_out_sub_in_le Ps u
          dsimp only [LP, LC] at hout hin
          omega
    _ = Ps.length := sum_filter_eq_length Ps (·.1)

end AcyclicPathDecomposition

section PropAcyclic

private lemma block_add_inter_count_le {V : Type*} {D : Digraph V} {n k : ℕ}
    (σ : V ≃ Fin n) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    {s : V} : ∀ {t : V} (p : TauCeti.ArrowWalk D.AdjHom s t),
    (σ s).val / k +
      (p.arrows.filter (fun a ↦ decide ((σ a.1).val / k < (σ a.2.1).val / k))).length ≤
    (σ t).val / k := by
  intro t p
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    have hxy : (σ x).val < (σ y).val := hσ e.down
    have hdiv : (σ x).val / k ≤ (σ y).val / k := Nat.div_le_div_right hxy.le
    have hsing :
        ([⟨x, y, e⟩].filter
          (fun a : Σ a b, D.AdjHom a b ↦ decide ((σ a.1).val / k < (σ a.2.1).val / k))).length =
          if (σ x).val / k < (σ y).val / k then 1 else 0 := by
      by_cases hlt : (σ x).val / k < (σ y).val / k <;> simp [hlt]
    rw [TauCeti.ArrowWalk.arrows_cons, List.filter_append, List.length_append, hsing]
    split_ifs <;> omega

private lemma card_lt_pairs_eq_choose_two {n : ℕ} (S : Finset (Fin n)) :
    #((S ×ˢ S).filter fun p ↦ p.1 < p.2) = S.card.choose 2 := by
  let A := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  let B := (S ×ˢ S).filter fun p ↦ p.2 < p.1
  have hBA : B.card = A.card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by
        simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, Prod.swap_swap p⟩)
  have hdisj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
  have hunion : A ∪ B = S.offDiag := by
    ext ⟨x, y⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨⟨hx, hy⟩, hlt⟩)
      exacts [⟨hx, hy, ne_of_lt hlt⟩, ⟨hx, hy, ne_of_gt hlt⟩]
    · rintro ⟨hx, hy, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      exacts [.inl ⟨⟨hx, hy⟩, hlt⟩, .inr ⟨⟨hx, hy⟩, hgt⟩]
  have hcard_off : 2 * A.card = S.card * (S.card - 1) := by
    calc
      2 * A.card = A.card + B.card := by rw [two_mul, hBA]
      _ = #(A ∪ B) := (Finset.card_union_of_disjoint hdisj).symm
      _ = #S.offDiag := by rw [hunion]
      _ = S.card * S.card - S.card := S.offDiag_card
      _ = S.card * (S.card - 1) := by rw [Nat.mul_sub, mul_one]
  rw [Nat.choose_two_right, ← hcard_off, Nat.mul_div_cancel_left _ (by decide)]

private lemma block_card_le {n k : ℕ} (hk : 0 < k) (i : ℕ) :
    #(Finset.univ.filter fun x : Fin n ↦ x.val / k = i) ≤ k := by
  let B := Finset.univ.filter fun x : Fin n ↦ x.val / k = i
  have hinj : Set.InjOn (fun x : Fin n ↦ (⟨x.val % k, Nat.mod_lt _ hk⟩ : Fin k)) ↑B := by
    intro x hx y hy hxy
    have hx' : x.val / k = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : y.val / k = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hmod : x.val % k = y.val % k := Fin.mk.inj hxy
    exact Fin.ext (by rw [← Nat.div_add_mod x.val k, ← Nat.div_add_mod y.val k, hx', hy', hmod])
  exact (Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
    (Fintype.card_fin k)

private lemma last_block_card_le {n k l : ℕ} :
    #(Finset.univ.filter fun x : Fin n ↦ x.val / k = l - 1) ≤ n - k * (l - 1) := by
  let B := Finset.univ.filter fun x : Fin n ↦ x.val / k = l - 1
  have hlt_sub : ∀ x ∈ B, k * (l - 1) ≤ x.val ∧ x.val - k * (l - 1) < n - k * (l - 1) := by
    intro x hx
    have hdiv : x.val / k = l - 1 := (Finset.mem_filter.mp hx).2
    have hle : k * (l - 1) ≤ x.val := by rw [← hdiv]; exact Nat.mul_div_le x.val k
    have hxlt := x.isLt
    exact ⟨hle, by omega⟩
  have hinj : Set.InjOn (fun x : Fin n ↦ x.val - k * (l - 1)) ↑B := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx1 := (hlt_sub x (Finset.mem_coe.mp hx)).1
    have hy1 := (hlt_sub y (Finset.mem_coe.mp hy)).1
    exact Fin.ext (by omega)
  exact (Finset.card_le_card_of_injOn (fun x : Fin n ↦ x.val - k * (l - 1))
    (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt_sub x hx).2)) hinj).trans_eq
    (Finset.card_range _)

variable {V : Type*} [Fintype V]

private lemma intra_block_arcCount_le {D : Digraph V} [DecidableRel D.Adj] {n k l : ℕ}
    (σ : V ≃ Fin n) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    (hk : 0 < k) (hl : 1 ≤ l) (hnl : n ≤ l * k) :
    #(Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2 ∧ (σ e.1).val / k = (σ e.2).val / k) ≤
      (l - 1) * k.choose 2 + (n - k * (l - 1)).choose 2 := by
  let E_in := Finset.univ.filter fun e : V × V ↦
    D.Adj e.1 e.2 ∧ (σ e.1).val / k = (σ e.2).val / k
  let P_in := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ p.1.val / k = p.2.val / k
  have hE_le : E_in.card ≤ P_in.card := by
    refine Finset.card_le_card_of_injOn (fun e ↦ (σ e.1, σ e.2)) (fun e he ↦ ?_) ?_
    · have he' := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      simp only [P_in, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hσ he'.1, he'.2⟩
    · intro e₁ _ e₂ _ h
      exact Prod.ext (σ.injective (Prod.ext_iff.mp h).1) (σ.injective (Prod.ext_iff.mp h).2)
  let B : ℕ → Finset (Fin n) := fun i ↦ Finset.univ.filter fun x : Fin n ↦ x.val / k = i
  have hP_sub : P_in ⊆ (Finset.range l).biUnion fun i ↦ (B i ×ˢ B i).filter fun p ↦ p.1 < p.2 := by
    intro p hp
    simp only [P_in, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_biUnion.mpr ⟨p.1.val / k, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le p.1.isLt (mul_comm l k ▸ hnl))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.symm⟩⟩, hp.1⟩
  have hP_le : P_in.card ≤ ∑ i ∈ Finset.range l, (B i).card.choose 2 := by
    calc
      P_in.card ≤ ((Finset.range l).biUnion
            fun i ↦ (B i ×ˢ B i).filter fun p ↦ p.1 < p.2).card := Finset.card_le_card hP_sub
      _ ≤ ∑ i ∈ Finset.range l, #((B i ×ˢ B i).filter fun p ↦ p.1 < p.2) :=
            Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range l, (B i).card.choose 2 :=
            Finset.sum_congr rfl fun i _ ↦ card_lt_pairs_eq_choose_two (B i)
  have hsum_split : ∑ i ∈ Finset.range l, (B i).card.choose 2 =
      (∑ i ∈ Finset.range (l - 1), (B i).card.choose 2) + (B (l - 1)).card.choose 2 := by
    conv_lhs => rw [show l = (l - 1) + 1 from (Nat.sub_add_cancel hl).symm, Finset.sum_range_succ]
  have hprefix : ∑ i ∈ Finset.range (l - 1), (B i).card.choose 2 ≤ (l - 1) * k.choose 2 := by
    calc
      ∑ i ∈ Finset.range (l - 1), (B i).card.choose 2
          ≤ ∑ _i ∈ Finset.range (l - 1), k.choose 2 :=
            Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose 2 (block_card_le hk i)
      _ = (l - 1) * k.choose 2 := by simp
  have hlast : (B (l - 1)).card.choose 2 ≤ (n - k * (l - 1)).choose 2 :=
    Nat.choose_le_choose 2 last_block_card_le
  change E_in.card ≤ _
  omega

private lemma inter_block_arcCount_le {D : Digraph V} [DecidableRel D.Adj] {n k l : ℕ}
    (σ : V ≃ Fin n) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    (hD : D.IsAcyclic) (hnl : n ≤ l * k) :
    #(Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2 ∧ (σ e.1).val / k ≠ (σ e.2).val / k) ≤
      (l - 1) * imbalanceCount D := by
  classical
  obtain ⟨Ps, hlen, _, _, hcov⟩ := exists_acyclic_path_decomposition hD
  let E_ex := Finset.univ.filter fun e : V × V ↦
    D.Adj e.1 e.2 ∧ (σ e.1).val / k ≠ (σ e.2).val / k
  let f : (Σ x y, D.AdjHom x y) → Bool := fun a ↦ decide ((σ a.1).val / k < (σ a.2.1).val / k)
  let L_ex := Ps.flatMap fun p ↦ p.2.2.arrows.filter f
  have hsub : E_ex ⊆ (L_ex.map fun a ↦ (a.1, a.2.1)).toFinset := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2
    rw [List.mem_toFinset, List.mem_map]
    obtain ⟨p, hp, ha⟩ := hcov ⟨e.1, e.2, ⟨he'.1⟩⟩
    refine ⟨⟨e.1, e.2, ⟨he'.1⟩⟩, List.mem_flatMap.mpr ⟨p, hp, List.mem_filter.mpr ⟨ha, ?_⟩⟩, rfl⟩
    have hdiv : (σ e.1).val / k ≤ (σ e.2).val / k := Nat.div_le_div_right (hσ he'.1).le
    exact decide_eq_true_eq.mpr (lt_of_le_of_ne hdiv he'.2)
  have hcard : E_ex.card ≤ L_ex.length := by
    calc
      E_ex.card ≤ #((L_ex.map fun a ↦ (a.1, a.2.1)).toFinset) := Finset.card_le_card hsub
      _ ≤ (L_ex.map fun a ↦ (a.1, a.2.1)).length := List.toFinset_card_le _
      _ = L_ex.length := List.length_map _
  have hL_le : L_ex.length ≤ Ps.length * (l - 1) := by
    have hpt : ∀ p ∈ Ps, (p.2.2.arrows.filter f).length ≤ l - 1 := by
      intro p _
      have hwalk := block_add_inter_count_le (k := k) σ hσ p.2.2
      have hlt_l : (σ p.2.1).val / k < l :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le (σ p.2.1).isLt (mul_comm l k ▸ hnl))
      have htop : (σ p.2.1).val / k ≤ l - 1 := Nat.le_sub_one_of_lt hlt_l
      exact Nat.le_of_add_left_le (hwalk.trans htop)
    calc
      L_ex.length = (Ps.map fun p ↦ (p.2.2.arrows.filter f).length).sum := by
        simp [L_ex, List.length_flatMap]
      _ ≤ (Ps.map fun _ ↦ l - 1).sum := List.sum_le_sum fun p hp ↦ hpt p hp
      _ = Ps.length * (l - 1) := by simp
  rw [hlen, mul_comm] at hL_le
  exact hcard.trans hL_le

private lemma acyclic_block_arcCount_le {D : Digraph V} (hD : D.IsAcyclic) {k l : ℕ}
    (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    (hk : 0 < k) (hl : 1 ≤ l) (hnl : Fintype.card V ≤ l * k) :
    D.arcCount ≤ (l - 1) * (k.choose 2 + imbalanceCount D) +
      (Fintype.card V - k * (l - 1)).choose 2 := by
  classical
  have harc_split : D.arcCount =
      #(Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2 ∧ (σ e.1).val / k = (σ e.2).val / k) +
      #(Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2 ∧ (σ e.1).val / k ≠ (σ e.2).val / k) := by
    rw [D.arcCount_eq_card_filter, ← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
  have h_intra := intra_block_arcCount_le σ hσ hk hl hnl
  have h_inter := inter_block_arcCount_le σ hσ hD hnl
  calc
    D.arcCount ≤ (l - 1) * k.choose 2 + (Fintype.card V - k * (l - 1)).choose 2 +
        (l - 1) * imbalanceCount D := by omega
    _ = (l - 1) * (k.choose 2 + imbalanceCount D) +
        (Fintype.card V - k * (l - 1)).choose 2 := by ring

private lemma choose_two_add_pred_eq_sq (k : ℕ) (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) + ((k - 1).choose 2 : ℝ) = ((k : ℝ) - 1) ^ 2 := by
  have hk2 : ∀ m : ℕ, (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp
    · rw [Nat.choose_two_right,
        Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num),
        Nat.cast_mul, Nat.cast_sub hm]
      norm_num
  rw [hk2 k, hk2 (k - 1), Nat.cast_sub hk, Nat.cast_one]
  ring

private lemma choose_two_le_sq_div {k n l r : ℕ} (hk : 3 ≤ k) (hr : r ≤ k)
    (hn : k * (l - 1) + r = n) :
    k * ((l - 1) * (k - 1) ^ 2 + r.choose 2) ≤ n * (k - 1) ^ 2 := by
  have h2r : 2 * r.choose 2 = r * (r - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
  have hkr : k * r.choose 2 ≤ r * (k - 1) ^ 2 := by
    have h2le : 2 * (k * r.choose 2) ≤ 2 * (r * (k - 1) ^ 2) := by
      calc
        2 * (k * r.choose 2) = k * (r * (r - 1)) := by rw [← h2r]; ring
        _ ≤ k * (r * (k - 1)) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left r (by omega))
        _ ≤ (2 * (k - 1)) * (r * (k - 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (r * (k - 1) ^ 2) := by ring
    omega
  rw [← hn]
  nlinarith

private lemma acyclic_real_algebra_step {k n l r p a : ℕ} (hk : 3 ≤ k) (hr : r ≤ k)
    (hn : k * (l - 1) + r = n) (hB_lt : (k - 1).choose 2 < p) (hp_le : p ≤ k.choose 2)
    (ha : a ≤ (l - 1) * (k.choose 2 + p) + r.choose 2) :
    (a : ℝ) ≤ Real.sqrt (2 * (p : ℝ)) * (n : ℝ) := by
  let B : ℕ := (k - 1).choose 2
  have hB_pos_nat : 0 < B := by
    dsimp [B]
    rw [Nat.choose_two_right, show k - 1 - 1 = k - 2 by omega]
    have hmul : 2 * 1 ≤ (k - 1) * (k - 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp_pos_nat : 0 < p := lt_trans hB_pos_nat hB_lt
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB_pos_nat
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pos_nat
  have hBp : (B : ℝ) < p := by exact_mod_cast hB_lt
  have hpA : (p : ℝ) ≤ k.choose 2 := by exact_mod_cast hp_le
  have hsqB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hsqp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsum_id : (k.choose 2 : ℝ) + B = ((k : ℝ) - 1) ^ 2 :=
    choose_two_add_pred_eq_sq k (by omega)
  have hmain_p :
      (k.choose 2 : ℝ) / Real.sqrt p + Real.sqrt p ≤ ((k : ℝ) - 1) ^ 2 / Real.sqrt B := by
    rw [← hsum_id]
    have hdiff :
        ((k.choose 2 : ℝ) + B) / Real.sqrt B - ((k.choose 2 : ℝ) / Real.sqrt p + Real.sqrt p) =
        (Real.sqrt p - Real.sqrt B) * ((k.choose 2 : ℝ) - Real.sqrt B * Real.sqrt p) /
          (Real.sqrt B * Real.sqrt p) := by
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
      have hsqp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
      field_simp [hsqB_pos.ne', hsqp_pos.ne']
      nlinarith [hsqB, hsqp]
    have hnum1 : 0 ≤ Real.sqrt p - Real.sqrt B := sub_nonneg.mpr (Real.sqrt_le_sqrt hBp.le)
    have hnum2 : 0 ≤ (k.choose 2 : ℝ) - Real.sqrt B * Real.sqrt p := by
      have hprod_sq : (Real.sqrt B * Real.sqrt p) ^ 2 ≤ (k.choose 2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB_pos.le, Real.sq_sqrt hp_pos.le]
        nlinarith
      nlinarith [mul_nonneg hsqB_pos.le hsqp_pos.le,
        show (0 : ℝ) ≤ k.choose 2 from Nat.cast_nonneg _]
    have hnonneg :
        0 ≤ ((k.choose 2 : ℝ) + B) / Real.sqrt B -
          ((k.choose 2 : ℝ) / Real.sqrt p + Real.sqrt p) := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg hnum1 hnum2) (mul_pos hsqB_pos hsqp_pos).le
    linarith
  have hinv_le : (1 : ℝ) / Real.sqrt p ≤ 1 / Real.sqrt B :=
    one_div_le_one_div_of_le hsqB_pos (Real.sqrt_le_sqrt hBp.le)
  have ha_real : (a : ℝ) ≤ ((l - 1 : ℕ) : ℝ) * ((k.choose 2 : ℝ) + p) + (r.choose 2 : ℝ) := by
    exact_mod_cast ha
  have hdiv_p : (a : ℝ) / Real.sqrt p ≤
      (((l - 1 : ℕ) : ℝ) * ((k : ℝ) - 1) ^ 2 + (r.choose 2 : ℝ)) / Real.sqrt B := by
    calc
      (a : ℝ) / Real.sqrt p
          ≤ (((l - 1 : ℕ) : ℝ) * ((k.choose 2 : ℝ) + p) + (r.choose 2 : ℝ)) / Real.sqrt p :=
            div_le_div_of_nonneg_right ha_real hsqp_pos.le
      _ = ((l - 1 : ℕ) : ℝ) * ((k.choose 2 : ℝ) / Real.sqrt p + Real.sqrt p) +
            (r.choose 2 : ℝ) * (1 / Real.sqrt p) := by
          have hsqp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
          field_simp [hsqp_pos.ne']
          rw [hsqp]
      _ ≤ ((l - 1 : ℕ) : ℝ) * (((k : ℝ) - 1) ^ 2 / Real.sqrt B) +
            (r.choose 2 : ℝ) * (1 / Real.sqrt B) := by
          gcongr
      _ = (((l - 1 : ℕ) : ℝ) * ((k : ℝ) - 1) ^ 2 + (r.choose 2 : ℝ)) / Real.sqrt B := by
          ring
  have hquad_real :
      ((l - 1 : ℕ) : ℝ) * ((k : ℝ) - 1) ^ 2 + (r.choose 2 : ℝ) ≤
        (n : ℝ) * ((k : ℝ) - 1) ^ 2 / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [le_div_iff₀ hk_pos]
    have hcast :
        (k : ℝ) * (((l - 1 : ℕ) : ℝ) * ((k : ℝ) - 1) ^ 2 + (r.choose 2 : ℝ)) ≤
          (n : ℝ) * ((k : ℝ) - 1) ^ 2 := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hk1]
      exact_mod_cast choose_two_le_sq_div hk hr hn
    linarith
  have hdiv_step : (a : ℝ) / Real.sqrt p ≤ (n : ℝ) * Real.sqrt 2 := by
    calc
      (a : ℝ) / Real.sqrt p
          ≤ ((n : ℝ) * ((k : ℝ) - 1) ^ 2 / (k : ℝ)) / Real.sqrt B :=
            hdiv_p.trans (div_le_div_of_nonneg_right hquad_real hsqB_pos.le)
      _ = (n : ℝ) * (((k : ℝ) - 1) ^ 2 / ((k : ℝ) * Real.sqrt B)) := by ring
      _ ≤ (n : ℝ) * Real.sqrt 2 := by
            gcongr
            exact acyclic_coeff_le_sqrt_two hk
  rw [div_le_iff₀ hsqp_pos] at hdiv_step
  rw [Real.sqrt_mul (by norm_num) (p : ℝ)]
  linarith

/-- Every finite acyclic digraph `D` satisfies
`D.arcCount ≤ √(2 * imbalanceCount D) * Fintype.card V`. -/
theorem acyclic_arcCount_le_sqrt_imbalance {D : Digraph V} (hD : D.IsAcyclic) :
    (D.arcCount : ℝ) ≤ Real.sqrt (2 * (imbalanceCount D : ℝ)) * (Fintype.card V : ℝ) := by
  by_cases hn : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have hbot : D = ⊥ := by ext u; exact isEmptyElim u
    simp [hbot]
  have hn_pos : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn
  by_cases hp : imbalanceCount D ≤ 2
  · have harc_le := acyclic_arcCount_le_imbalance_mul_card_sub_one hD
    have hreal : (D.arcCount : ℝ) ≤ (imbalanceCount D : ℝ) * (Fintype.card V : ℝ) := by
      have h1 : imbalanceCount D * (Fintype.card V - 1) ≤ imbalanceCount D * Fintype.card V :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast harc_le.trans h1
    rcases Nat.le_succ_iff.mp hp with hp1 | hp2
    · rcases Nat.le_succ_iff.mp hp1 with hp0 | hp1'
      · have hp0' : imbalanceCount D = 0 := Nat.le_zero.mp hp0
        rw [hp0'] at hreal ⊢
        simpa using hreal
      · have hp1'' : imbalanceCount D = 1 := by omega
        have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        simp only [hp1'', Nat.cast_one, one_mul, mul_one] at hreal ⊢
        exact hreal.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hsq)
    · have hp2' : imbalanceCount D = 2 := by omega
      have h2 : (2 : ℝ) = Real.sqrt (2 * (2 : ℕ)) := by
        rw [Nat.cast_ofNat, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simpa [hp2', ← h2] using hreal
  · have hp_gt : 2 < imbalanceCount D := Nat.lt_of_not_le hp
    have hex_k : ∃ k : ℕ, imbalanceCount D ≤ k.choose 2 := by
      refine ⟨imbalanceCount D + 2, ?_⟩
      rw [Nat.choose_two_right, show imbalanceCount D + 2 - 1 = imbalanceCount D + 1 by omega]
      have hm : 2 * imbalanceCount D ≤ (imbalanceCount D + 2) * (imbalanceCount D + 1) := by
        nlinarith
      omega
    classical
    let k := Nat.find hex_k
    have hk_le : imbalanceCount D ≤ k.choose 2 := Nat.find_spec hex_k
    have hk_ge3 : 3 ≤ k := by
      by_contra hlt
      have hk2 : k ≤ 2 := by omega
      have hc : k.choose 2 ≤ 1 := by interval_cases k <;> decide
      omega
    have hk_pred : (k - 1).choose 2 < imbalanceCount D := by
      have hlt : k - 1 < k := Nat.sub_lt (by omega) zero_lt_one
      exact lt_of_not_ge (Nat.find_min hex_k hlt)
    let n := Fintype.card V
    let l := (n + k - 1) / k
    have hl_ge1 : 1 ≤ l := by
      dsimp [l]
      rw [Nat.le_div_iff_mul_le (by omega), one_mul]
      omega
    have hdiv_eq : k * l + (n + k - 1) % k = n + k - 1 := Nat.div_add_mod (n + k - 1) k
    have hmod_lt : (n + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hnl : n ≤ l * k := by rw [mul_comm l k]; omega
    have hln : k * (l - 1) < n := by
      have hmul : k * (l - 1) + k = k * l := by
        rw [← mul_add_one, Nat.sub_add_cancel hl_ge1]
      omega
    let r := n - k * (l - 1)
    have hr_le : r ≤ k := by
      have hmul : k * (l - 1) + k = k * l := by
        rw [← mul_add_one, Nat.sub_add_cancel hl_ge1]
      omega
    have hn_decomp : k * (l - 1) + r = n := Nat.add_sub_cancel' hln.le
    obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
    have ha_bound := acyclic_block_arcCount_le hD σ hσ (by omega : 0 < k) hl_ge1 hnl
    exact acyclic_real_algebra_step hk_ge3 hr_le hn_decomp hk_pred hk_le ha_bound

end PropAcyclic

section PropMinEulerianSize
variable {V : Type*} [Fintype V]

private lemma isAcyclic_sdiff_of_isMinimallyEulerian_of_isRootedTree {D T : Digraph V}
    (hD : D.IsMinimallyEulerian) (hTD : T ≤ D) (hT : T.IsRootedTree) :
    (D \ T).IsAcyclic := by
  classical
  rw [Digraph.isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  let ι : (D \ T).Hom D := ⟨id, fun h ↦ h.1⟩
  let cD := ι.mapArrowWalk c
  have hcD : cD.IsCycle := by
    rw [TauCeti.ArrowWalk.isCycle_def] at hc ⊢
    refine ⟨by rw [ι.length_mapArrowWalk]; exact hc.1, ?_⟩
    rw [ι.vertices_mapArrowWalk, ← List.map_tail]
    exact hc.2.map Function.injective_id
  have hT_le : T ≤ D.deleteArrows {a | a ∈ cD.arrows} := by
    intro x y hxy
    rw [Digraph.deleteArrows_adj]
    refine ⟨⟨hTD hxy⟩, fun hmem ↦ ?_⟩
    change ⟨x, y, ⟨hTD hxy⟩⟩ ∈ cD.arrows at hmem
    rw [ι.arrows_mapArrowWalk, List.mem_map] at hmem
    obtain ⟨⟨x', y', e'⟩, -, hEq⟩ := hmem
    obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp hEq
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hy)
    exact e'.down.2 hxy
  have hTconn : T.toSimpleGraphInclusive.Connected :=
    hT.isOrientedTree.connected_toSimpleGraphInclusive
  have hdel_conn : (D.deleteArrows {a | a ∈ cD.arrows}).toSimpleGraphInclusive.Connected :=
    hTconn.mono (Digraph.toSimpleGraphInclusive_mono hT_le)
  exact (Digraph.isMinimallyEulerian_iff_forall_isCycle_not_connected.mp hD).2.2 v cD hcD hdel_conn

private lemma arcCount_eq_sdiff_add_of_le {D T : Digraph V} (hTD : T ≤ D) :
    D.arcCount = (D \ T).arcCount + T.arcCount := by
  classical
  rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter,
    Digraph.arcCount_eq_card_filter, ← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Digraph.sdiff_adj]
    exact ⟨fun h ↦ by by_cases hT : T.Adj x y; exacts [.inr hT, .inl ⟨h, hT⟩],
      fun h ↦ h.elim And.left (@hTD x y)⟩
  · exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.2 h₂

/-- Every minimally Eulerian digraph `D` on `n` vertices satisfies
`D.arcCount ≤ √(2 * (n - 1)) * n + (n - 1)`. -/
theorem isMinimallyEulerian_arcCount_le {D : Digraph V} (hD : D.IsMinimallyEulerian) :
    (D.arcCount : ℝ) ≤
      Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) * (Fintype.card V : ℝ) +
        ((Fintype.card V : ℝ) - 1) := by
  have hne : Nonempty V := hD.nonempty
  obtain ⟨T, hTD, hT⟩ := hD.isStronglyConnected.exists_isRootedTree_le
  have hAcyc : (D \ T).IsAcyclic := isAcyclic_sdiff_of_isMinimallyEulerian_of_isRootedTree hD hTD hT
  have himb : imbalanceCount (D \ T) ≤ Fintype.card V - 1 :=
    imbalanceCount_sdiff_le_card_sub_one_of_isBalanced_of_isRootedTree hD.isBalanced hTD hT
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have harc_T : (T.arcCount : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have h1 := hT.arcCount_add_one_eq_card
    have h2 : T.arcCount = Fintype.card V - 1 := by omega
    rw [h2, Nat.cast_sub hcard1, Nat.cast_one]
  have hsdiff_le : ((D \ T).arcCount : ℝ) ≤
      Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) * (Fintype.card V : ℝ) := by
    have h1 := acyclic_arcCount_le_sqrt_imbalance hAcyc
    have himb_real : (imbalanceCount (D \ T) : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [Nat.cast_sub hcard1, Nat.cast_one]
      exact hcast ▸ (Nat.cast_le.mpr himb)
    have hsq : Real.sqrt (2 * (imbalanceCount (D \ T) : ℝ)) ≤
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (2 * (imbalanceCount (D \ T) : ℝ)) * (Fintype.card V : ℝ) ≤
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
    exact h1.trans h2
  have harc_split : (D.arcCount : ℝ) = ((D \ T).arcCount : ℝ) + (T.arcCount : ℝ) := by
    exact_mod_cast arcCount_eq_sdiff_add_of_le hTD
  linarith

end PropMinEulerianSize

end Papers.arxiv_2210_10259
