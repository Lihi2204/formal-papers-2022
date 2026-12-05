module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaser Rowshan, "The $m$-bipartite Ramsey
   number of the $K_{2,2}$ versus $K_{6,6}$", arXiv:2202.13167,
   https://arxiv.org/abs/2202.13167. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13167.Defs

/-!
# The $7$-Bipartite Ramsey Number of $K_{2,2}$ versus $K_{6,6}$

This module formalizes the $m = 7$ determination $BR_7(K_{2,2}, K_{6,6}) = 57$ from Yaser Rowshan,
*The $m$-bipartite Ramsey number of the $K_{2,2}$ versus $K_{6,6}$* (`arXiv:2202.13167`), under
standard Lean axioms.

## Main declarations

- `isTwoColorableTo_completeBipartiteGraph_seven_fiftysix`,
  `not_isEdgeRamsey₂_completeBipartiteGraph_seven_fiftysix`: explicit $11$-regular $K_{2,2}$-free
  bipartite subgraph of $K_{7,56}$ whose relative complement avoids $K_{6,6}$, establishing
  $K_{7,56} \to (K_{2,2}, K_{6,6})$.
- `k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_nine`: complement $K_{6,6}$-forcing
  in $K_{7,57}$ when $\Delta(G_X) = 9$.
- `k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_ten`: complement $K_{6,6}$-forcing
  in $K_{7,57}$ when $\Delta(G_X) = 10$.
- `k66_bipartiteCompl_of_seven_card_eleven_disj_or_eq`: complement $K_{6,6}$-forcing when a
  degree-$11$ left vertex shares $0$ neighbors with another vertex or identical intersections with
  two distinct left vertices.
- `isEdgeRamsey₂_completeBipartiteGraph_seven_fiftyseven`: upper Ramsey arrow
  $K_{7,57} \not\to (K_{2,2}, K_{6,6})$.
- `mBipartiteRamseyNumber₂_seven_k22_k66`: exact value $BR_7(K_{2,2}, K_{6,6}) = 57$.

## Source correspondence

Source file: `BI.tex` (`arXiv:2202.13167`, lines 180–222):

- Section 2, Theorem 2.3 (, lines 181–222):
  `isTwoColorableTo_completeBipartiteGraph_seven_fiftysix`,
  `not_isEdgeRamsey₂_completeBipartiteGraph_seven_fiftysix`,
  `isEdgeRamsey₂_completeBipartiteGraph_seven_fiftyseven`, and
  `mBipartiteRamseyNumber₂_seven_k22_k66`.
- Section 2, Claim 2.4 (, lines 199–204):
  `k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_nine`.
- Section 2, Claim 2.5 (, lines 205–210):
  `k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_ten`.
- Section 2, Claim 2.6 (, lines 213–218):
  `k66_bipartiteCompl_of_seven_card_eleven_disj_or_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_13167

open Finset
open scoped SimpleGraph

/-! ### 1. Explicit Lower Bound Witness on $K_{7,56}$ -/

section LowerBound

private abbrev WitnessRight : Type :=
  ↥((Finset.univ : Finset (Fin 7)).powersetCard 2) ⊕ (Fin 7 × Fin 5)

private lemma card_witnessRight : Fintype.card WitnessRight = 56 := by
  rw [Fintype.card_sum, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  decide

private noncomputable def witnessEquiv : WitnessRight ≃ Fin 56 :=
  Fintype.equivFinOfCardEq card_witnessRight

private def witnessRightSet : WitnessRight → Finset (Fin 7)
  | Sum.inl P => P.1
  | Sum.inr (x, _) => {x}

private noncomputable def witnessGraph : SimpleGraph (Fin 7 ⊕ Fin 56) :=
  graphOfRightSets fun y ↦ witnessRightSet (witnessEquiv.symm y)

private lemma witnessGraph_le : witnessGraph ≤ completeBipartiteGraph (Fin 7) (Fin 56) :=
  graphOfRightSets_le_completeBipartiteGraph _

private lemma not_k22_witnessGraph :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ witnessGraph) := by
  rw [not_k22_isContained_iff_forall_card_inter_right_le_one witnessGraph_le]
  intro y₁ y₂ hy
  simp only [witnessGraph, rightNeighborFinset_graphOfRightSets]
  have hw : witnessEquiv.symm y₁ ≠ witnessEquiv.symm y₂ := witnessEquiv.symm.injective.ne hy
  cases h₁ : witnessEquiv.symm y₁ with
  | inl P₁ =>
    cases h₂ : witnessEquiv.symm y₂ with
    | inl P₂ =>
      have hP : P₁.1 ≠ P₂.1 := fun hEq ↦ hw (h₁ ▸ h₂ ▸ congrArg Sum.inl (Subtype.ext hEq))
      have hc₁ : P₁.1.card = 2 := (Finset.mem_powersetCard.mp P₁.2).2
      have hc₂ : P₂.1.card = 2 := (Finset.mem_powersetCard.mp P₂.2).2
      change (P₁.1 ∩ P₂.1).card ≤ 1
      by_contra! hgt
      have hsub₁ : P₁.1 ⊆ P₂.1 := by
        have hEq : P₁.1 ∩ P₂.1 = P₁.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact hEq ▸ Finset.inter_subset_right
      exact hP (Finset.eq_of_subset_of_card_le hsub₁ (by omega))
    | inr p₂ =>
      calc
        (witnessRightSet (Sum.inl P₁) ∩ witnessRightSet (Sum.inr p₂)).card
          ≤ ({p₂.1} : Finset (Fin 7)).card := Finset.card_le_card Finset.inter_subset_right
        _ = 1 := Finset.card_singleton _
  | inr p₁ =>
    calc
      (witnessRightSet (Sum.inr p₁) ∩ witnessRightSet (witnessEquiv.symm y₂)).card
        ≤ ({p₁.1} : Finset (Fin 7)).card := Finset.card_le_card Finset.inter_subset_left
      _ = 1 := Finset.card_singleton _

private lemma not_k66_bipartiteCompl_witnessGraph :
    ¬ (completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl witnessGraph) := by
  rw [completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_disjoint_card_ge]
  rintro ⟨A, hA, hle⟩
  have hcomp_card : (Finset.univ \ A).card = 1 := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ, Fintype.card_fin, hA] at hadd
    omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcomp_card
  have hnotA : ∀ x : Fin 7, x ∉ A → x = x₀ := fun x hx ↦ by
    have hx' : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hx₀, Finset.mem_singleton] at hx'
    exact hx'
  let emb : Fin 5 ↪ Fin 56 :=
    ⟨fun r ↦ witnessEquiv (Sum.inr (x₀, r)), fun r₁ r₂ hEq ↦ by
      have h1 := witnessEquiv.injective hEq
      cases h1
      rfl⟩
  have hsub : (Finset.univ.filter fun y : Fin 56 ↦
      Disjoint (rightNeighborFinset witnessGraph y) A) ⊆
      (Finset.univ : Finset (Fin 5)).map emb := by
    intro y hy
    have hdisj : Disjoint (witnessRightSet (witnessEquiv.symm y)) A := by
      simpa [witnessGraph, rightNeighborFinset_graphOfRightSets] using (Finset.mem_filter.mp hy).2
    cases hw : witnessEquiv.symm y with
    | inl P =>
      rw [hw] at hdisj
      have hPsub : P.1 ⊆ Finset.univ \ A := fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
      have hc := Finset.card_le_card hPsub
      have hcP : P.1.card = 2 := (Finset.mem_powersetCard.mp P.2).2
      rw [hcomp_card, hcP] at hc
      omega
    | inr p =>
      rcases p with ⟨x, r⟩
      rw [hw] at hdisj
      have hxnot : x ∉ A := Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self x)
      have hxeq : x = x₀ := hnotA x hxnot
      refine Finset.mem_map.mpr ⟨r, Finset.mem_univ r, ?_⟩
      change witnessEquiv (Sum.inr (x₀, r)) = y
      rw [← hxeq, ← hw, witnessEquiv.apply_symm_apply]
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard_le
  omega

/-- Two-colorability witness at $m = 7$, $b = 56$: $K_{7,56} \to (K_{2,2}, K_{6,6})$. -/
theorem isTwoColorableTo_completeBipartiteGraph_seven_fiftysix :
    IsTwoColorableTo (completeBipartiteGraph (Fin 7) (Fin 56))
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 6) (Fin 6)) := by
  rw [isTwoColorableTo_def]
  exact ⟨witnessGraph, witnessGraph_le, not_k22_witnessGraph,
    by rw [← bipartiteCompl_def]; exact not_k66_bipartiteCompl_witnessGraph⟩

/-- Negative edge-Ramsey witness at $m = 7$, $b = 56$: `completeBipartiteGraph (Fin 7) (Fin 56)`
is not edge-Ramsey for $(K_{2,2}, K_{6,6})$. -/
theorem not_isEdgeRamsey₂_completeBipartiteGraph_seven_fiftysix :
    ¬ (completeBipartiteGraph (Fin 7) (Fin 56)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 6) (Fin 6)) :=
  isTwoColorableTo_iff_not_isEdgeRamsey₂.mp isTwoColorableTo_completeBipartiteGraph_seven_fiftysix

end LowerBound

/-! ### 2. Structural Counting Helpers -/

section Helpers

private lemma card_sdiff_le_sub_one {Y : Type*} [DecidableEq Y] {N W : Finset Y} {d : ℕ}
    (hN : N.card ≤ d) (hne : (N ∩ W).Nonempty) : (N \ W).card ≤ d - 1 := by
  have hadd := Finset.card_sdiff_add_card_inter N W
  have hpos : 1 ≤ (N ∩ W).card := Finset.card_pos.mpr hne
  omega

private lemma card_inter_biUnion_le_filter_card {X Y : Type*} [DecidableEq Y]
    (N : X → Finset Y) (W : Finset Y) (A : Finset X)
    (h1 : ∀ x ∈ A, (W ∩ N x).card ≤ 1) :
    (W ∩ A.biUnion N).card ≤ (A.filter fun x ↦ (N x ∩ W).Nonempty).card := by
  classical
  let S := A.filter fun x ↦ (N x ∩ W).Nonempty
  have hsub : W ∩ A.biUnion N ⊆ S.biUnion fun x ↦ W ∩ N x := by
    intro y hy
    obtain ⟨hyW, hyU⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hxA, hyNx⟩ := Finset.mem_biUnion.mp hyU
    refine Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hxA, ⟨y, Finset.mem_inter.mpr ⟨hyNx, hyW⟩⟩⟩,
        Finset.mem_inter.mpr ⟨hyW, hyNx⟩⟩
  calc
    (W ∩ A.biUnion N).card ≤ (S.biUnion fun x ↦ W ∩ N x).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (W ∩ N x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, 1 := Finset.sum_le_sum fun x hx ↦ h1 x (Finset.mem_filter.mp hx).1
    _ = S.card := by simp

private lemma k66_bipartiteCompl_of_four_special_nine {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph (X ⊕ Y)} {W : Finset Y} (hW : W.card = 9)
    {A : Finset X} (hA : A.card = 6)
    (h1 : ∀ v ∈ A, (W ∩ leftNeighborFinset G v).card ≤ 1)
    {a₁ a₂ a₃ a₄ : X} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄)
    (hz₁ : W ∩ leftNeighborFinset G a₁ = ∅) (hz₂ : W ∩ leftNeighborFinset G a₂ = ∅)
    {z : Y} (hz₃ : W ∩ leftNeighborFinset G a₃ ⊆ {z})
    (hz₄ : W ∩ leftNeighborFinset G a₄ ⊆ {z}) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  let A' := (((A.erase a₁).erase a₂).erase a₃).erase a₄
  have ha₂' : a₂ ∈ A.erase a₁ := Finset.mem_erase.mpr ⟨h12.symm, ha₂⟩
  have ha₃' : a₃ ∈ (A.erase a₁).erase a₂ :=
    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, ha₃⟩⟩
  have ha₄' : a₄ ∈ ((A.erase a₁).erase a₂).erase a₃ :=
    Finset.mem_erase.mpr ⟨h34.symm,
      Finset.mem_erase.mpr ⟨h24.symm, Finset.mem_erase.mpr ⟨h14.symm, ha₄⟩⟩⟩
  have hA'card : A'.card = 2 := by
    dsimp [A']
    rw [Finset.card_erase_of_mem ha₄', Finset.card_erase_of_mem ha₃',
      Finset.card_erase_of_mem ha₂', Finset.card_erase_of_mem ha₁, hA]
  have hsub : W ∩ A.biUnion (leftNeighborFinset G) ⊆
      {z} ∪ A'.biUnion (fun v ↦ W ∩ leftNeighborFinset G v) := by
    intro y hy
    obtain ⟨hyW, hyU⟩ := Finset.mem_inter.mp hy
    obtain ⟨v, hvA, hyv⟩ := Finset.mem_biUnion.mp hyU
    have hyWv : y ∈ W ∩ leftNeighborFinset G v := Finset.mem_inter.mpr ⟨hyW, hyv⟩
    by_cases hv1 : v = a₁
    · subst hv1; rw [hz₁] at hyWv; exact (Finset.notMem_empty y hyWv).elim
    · by_cases hv2 : v = a₂
      · subst hv2; rw [hz₂] at hyWv; exact (Finset.notMem_empty y hyWv).elim
      · by_cases hv3 : v = a₃
        · subst hv3; exact Finset.mem_union_left _ (hz₃ hyWv)
        · by_cases hv4 : v = a₄
          · subst hv4; exact Finset.mem_union_left _ (hz₄ hyWv)
          · have hvA' : v ∈ A' := Finset.mem_erase.mpr ⟨hv4,
              Finset.mem_erase.mpr ⟨hv3, Finset.mem_erase.mpr ⟨hv2,
                Finset.mem_erase.mpr ⟨hv1, hvA⟩⟩⟩⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvA', hyWv⟩)
  have hle : (W ∩ A.biUnion (leftNeighborFinset G)).card ≤ 3 := by
    calc
      (W ∩ A.biUnion (leftNeighborFinset G)).card
        ≤ ({z} ∪ A'.biUnion (fun v ↦ W ∩ leftNeighborFinset G v)).card :=
          Finset.card_le_card hsub
      _ ≤ ({z} : Finset Y).card + (A'.biUnion (fun v ↦ W ∩ leftNeighborFinset G v)).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + ∑ v ∈ A', (W ∩ leftNeighborFinset G v).card := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _v ∈ A', 1 := Nat.add_le_add_left (Finset.sum_le_sum fun v hv ↦ by
          have hvA : v ∈ A :=
            Finset.erase_subset _ _ (Finset.erase_subset _ _
              (Finset.erase_subset _ _ (Finset.erase_subset _ _ hv)))
          exact h1 v hvA) 1
      _ = 3 := by simp [hA'card]
  exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
    hA (by omega : _ + 6 ≤ W.card)

private lemma k66_bipartiteCompl_of_three_empty_nine {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph (X ⊕ Y)} {W : Finset Y} (hW : W.card = 9)
    {A : Finset X} (hA : A.card = 6)
    (h1 : ∀ v ∈ A, (W ∩ leftNeighborFinset G v).card ≤ 1)
    {a₁ a₂ a₃ : X} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hz₁ : W ∩ leftNeighborFinset G a₁ = ∅) (hz₂ : W ∩ leftNeighborFinset G a₂ = ∅)
    (hz₃ : W ∩ leftNeighborFinset G a₃ = ∅) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  let A' := ((A.erase a₁).erase a₂).erase a₃
  have ha₂' : a₂ ∈ A.erase a₁ := Finset.mem_erase.mpr ⟨h12.symm, ha₂⟩
  have ha₃' : a₃ ∈ (A.erase a₁).erase a₂ :=
    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, ha₃⟩⟩
  have hA'card : A'.card = 3 := by
    dsimp [A']
    rw [Finset.card_erase_of_mem ha₃', Finset.card_erase_of_mem ha₂',
      Finset.card_erase_of_mem ha₁, hA]
  have hsub : W ∩ A.biUnion (leftNeighborFinset G) ⊆
      A'.biUnion (fun v ↦ W ∩ leftNeighborFinset G v) := by
    intro y hy
    obtain ⟨hyW, hyU⟩ := Finset.mem_inter.mp hy
    obtain ⟨v, hvA, hyv⟩ := Finset.mem_biUnion.mp hyU
    have hyWv : y ∈ W ∩ leftNeighborFinset G v := Finset.mem_inter.mpr ⟨hyW, hyv⟩
    by_cases hv1 : v = a₁
    · subst hv1; rw [hz₁] at hyWv; exact (Finset.notMem_empty y hyWv).elim
    · by_cases hv2 : v = a₂
      · subst hv2; rw [hz₂] at hyWv; exact (Finset.notMem_empty y hyWv).elim
      · by_cases hv3 : v = a₃
        · subst hv3; rw [hz₃] at hyWv; exact (Finset.notMem_empty y hyWv).elim
        · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hv3,
            Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hvA⟩⟩⟩, hyWv⟩
  have hle : (W ∩ A.biUnion (leftNeighborFinset G)).card ≤ 3 := by
    calc
      (W ∩ A.biUnion (leftNeighborFinset G)).card
        ≤ (A'.biUnion (fun v ↦ W ∩ leftNeighborFinset G v)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ A', (W ∩ leftNeighborFinset G v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A', 1 := Finset.sum_le_sum fun v hv ↦ by
          have hvA : v ∈ A :=
            Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hv))
          exact h1 v hvA
      _ = 3 := by simp [hA'card]
  exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
    hA (by omega : _ + 6 ≤ W.card)

end Helpers

/-! ### 3. Claims for $\Delta(G_X) \in \{9, 10, 11\}$ in $K_{7,57}$ -/

section Claims

/-- When $G \le K_{7,57}$ is $K_{2,2}$-free and has $\Delta(G_X) = 9$, the relative bipartite
complement $\overline{G}$ contains $K_{6,6}$. -/
theorem k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_nine {X Y : Type*}
    [Fintype X] [Fintype Y] (hX : Fintype.card X = 7) (hY : Fintype.card Y = 57)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)) (hΔ : maxDegreeLeft G = 9) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  have hneX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₁, hx₁⟩ := exists_card_leftNeighborFinset_eq_maxDegreeLeft G
  let N := leftNeighborFinset G
  let Y₁ := N x₁
  have hY₁ : Y₁.card = 9 := hx₁.trans hΔ
  have hdeg : ∀ x : X, (N x).card ≤ 9 := maxDegreeLeft_le_iff.mp hΔ.le
  have hinter := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  let X' := Finset.univ.erase x₁
  have hX' : X'.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
  let S := X'.filter fun x ↦ (N x ∩ Y₁).Nonempty
  by_cases hS : S.card ≤ 3
  · have hinter_le : (Y₁ ∩ X'.biUnion N).card ≤ 3 :=
      (card_inter_biUnion_le_filter_card N Y₁ X' fun x hx ↦
        hinter x₁ x (Finset.mem_erase.mp hx).1.symm).trans hS
    exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
      (W := Y₁) hX' (by dsimp only [N, Y₁] at hinter_le hY₁ ⊢; omega)
  · have hS4 : 4 ≤ S.card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hS4
    have hTX' : T ⊆ X' := hTsub.trans (Finset.filter_subset _ X')
    have hsdiff : 0 < (X' \ T).card := by
      have hadd := Finset.card_sdiff_add_card_eq_card hTX'
      omega
    obtain ⟨x₆, hx₆⟩ := Finset.card_pos.mp hsdiff
    obtain ⟨hx₆X', hx₆T⟩ := Finset.mem_sdiff.mp hx₆
    have hx₁T : x₁ ∉ T := fun h ↦ (Finset.mem_erase.mp (hTX' h)).1 rfl
    have hx₆x₁ : x₆ ≠ x₁ := (Finset.mem_erase.mp hx₆X').1
    let A := insert x₆ (insert x₁ T)
    have hA : A.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hx₆x₁, hx₆T]),
        Finset.card_insert_of_notMem hx₁T, hTcard]
    have hUsub : A.biUnion N ⊆ Y₁ ∪ N x₆ ∪ T.biUnion (fun x ↦ N x \ Y₁) := by
      intro y hy
      obtain ⟨x, hxA, hyx⟩ := Finset.mem_biUnion.mp hy
      rcases Finset.mem_insert.mp hxA with rfl | hxA'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hyx)
      · rcases Finset.mem_insert.mp hxA' with rfl | hxT
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyx)
        · by_cases hy₁ : y ∈ Y₁
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy₁)
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_sdiff.mpr ⟨hyx, hy₁⟩⟩)
    have hUcard : (A.biUnion N).card ≤ 50 := by
      calc
        (A.biUnion N).card
          ≤ (Y₁ ∪ N x₆ ∪ T.biUnion (fun x ↦ N x \ Y₁)).card := Finset.card_le_card hUsub
        _ ≤ (Y₁ ∪ N x₆).card + (T.biUnion (fun x ↦ N x \ Y₁)).card := Finset.card_union_le _ _
        _ ≤ Y₁.card + (N x₆).card + ∑ x ∈ T, (N x \ Y₁).card := by
            gcongr
            · exact Finset.card_union_le _ _
            · exact Finset.card_biUnion_le
        _ ≤ 9 + 9 + ∑ _x ∈ T, 8 := by
            have hTle : ∑ x ∈ T, (N x \ Y₁).card ≤ ∑ _x ∈ T, 8 :=
              Finset.sum_le_sum fun x hx ↦
                card_sdiff_le_sub_one (hdeg x) (Finset.mem_filter.mp (hTsub hx)).2
            have h6le := hdeg x₆
            omega
        _ = 50 := by simp [hTcard]
    exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le
      hA (by dsimp only [N] at hUcard; omega)

/-- When $G \le K_{7,57}$ is $K_{2,2}$-free and has $\Delta(G_X) = 10$, the relative bipartite
complement $\overline{G}$ contains $K_{6,6}$. -/
theorem k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_ten {X Y : Type*}
    [Fintype X] [Fintype Y] (hX : Fintype.card X = 7) (hY : Fintype.card Y = 57)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)) (hΔ : maxDegreeLeft G = 10) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  have hneX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₁, hx₁⟩ := exists_card_leftNeighborFinset_eq_maxDegreeLeft G
  let N := leftNeighborFinset G
  let Y₁ := N x₁
  have hY₁ : Y₁.card = 10 := hx₁.trans hΔ
  have hdeg : ∀ x : X, (N x).card ≤ 10 := maxDegreeLeft_le_iff.mp hΔ.le
  have hinter := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  let X' := Finset.univ.erase x₁
  have hX' : X'.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
  let S := X'.filter fun x ↦ (N x ∩ Y₁).Nonempty
  by_cases hS : S.card ≤ 4
  · have hinter_le : (Y₁ ∩ X'.biUnion N).card ≤ 4 :=
      (card_inter_biUnion_le_filter_card N Y₁ X' fun x hx ↦
        hinter x₁ x (Finset.mem_erase.mp hx).1.symm).trans hS
    exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
      (W := Y₁) hX' (by dsimp only [N, Y₁] at hinter_le hY₁ ⊢; omega)
  · have hS5 : 5 ≤ S.card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hS5
    have hTX' : T ⊆ X' := hTsub.trans (Finset.filter_subset _ X')
    have hx₁T : x₁ ∉ T := fun h ↦ (Finset.mem_erase.mp (hTX' h)).1 rfl
    have hTdiff_le : ∀ x ∈ T, (N x \ Y₁).card ≤ 9 := fun x hx ↦
      card_sdiff_le_sub_one (hdeg x) (Finset.mem_filter.mp (hTsub hx)).2
    let H := T.filter fun x ↦ (N x \ Y₁).card = 9
    by_cases hH : H.card ≤ 1
    · have hsum_split := Finset.sum_sdiff (f := fun x ↦ (N x \ Y₁).card)
        (Finset.filter_subset (fun x ↦ (N x \ Y₁).card = 9) T)
      have hHsum : ∑ x ∈ H, (N x \ Y₁).card ≤ H.card * 9 := by
        calc
          ∑ x ∈ H, (N x \ Y₁).card ≤ ∑ _x ∈ H, 9 :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.le
          _ = H.card * 9 := by simp
      have hTHsum : ∑ x ∈ T \ H, (N x \ Y₁).card ≤ (T \ H).card * 8 := by
        calc
          ∑ x ∈ T \ H, (N x \ Y₁).card ≤ ∑ _x ∈ T \ H, 8 :=
            Finset.sum_le_sum fun x hx ↦ by
              obtain ⟨hxT, hxH⟩ := Finset.mem_sdiff.mp hx
              have hle := hTdiff_le x hxT
              have hne : (N x \ Y₁).card ≠ 9 := fun hEq ↦
                hxH (Finset.mem_filter.mpr ⟨hxT, hEq⟩)
              omega
          _ = (T \ H).card * 8 := by simp
      have hcard_split : (T \ H).card + H.card = 5 := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T), hTcard]
      let A := insert x₁ T
      have hA : A.card = 6 := by rw [Finset.card_insert_of_notMem hx₁T, hTcard]
      have hUsub : A.biUnion N ⊆ Y₁ ∪ T.biUnion (fun x ↦ N x \ Y₁) := by
        intro y hy
        obtain ⟨x, hxA, hyx⟩ := Finset.mem_biUnion.mp hy
        rcases Finset.mem_insert.mp hxA with rfl | hxT
        · exact Finset.mem_union_left _ hyx
        · by_cases hy₁ : y ∈ Y₁
          · exact Finset.mem_union_left _ hy₁
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_sdiff.mpr ⟨hyx, hy₁⟩⟩)
      have hUcard : (A.biUnion N).card ≤ 51 := by
        calc
          (A.biUnion N).card
            ≤ (Y₁ ∪ T.biUnion (fun x ↦ N x \ Y₁)).card := Finset.card_le_card hUsub
          _ ≤ Y₁.card + (T.biUnion (fun x ↦ N x \ Y₁)).card := Finset.card_union_le _ _
          _ ≤ 10 + ∑ x ∈ T, (N x \ Y₁).card := by
              rw [hY₁]
              exact Nat.add_le_add_left Finset.card_biUnion_le 10
          _ ≤ 51 := by dsimp only [H] at hH hHsum hTHsum hcard_split; omega
      exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le
        hA (by dsimp only [N] at hUcard; omega)
    · have hH2 : 2 ≤ H.card := by omega
      obtain ⟨H₂, hH₂sub, hH₂card⟩ := Finset.exists_subset_card_eq hH2
      obtain ⟨x₂, x₃, hx₂₃, rfl⟩ := Finset.card_eq_two.mp hH₂card
      have hx₂H : x₂ ∈ H := hH₂sub (by simp)
      have hx₃H : x₃ ∈ H := hH₂sub (by simp)
      have hx₂T : x₂ ∈ T := (Finset.mem_filter.mp hx₂H).1
      have hx₃T : x₃ ∈ T := (Finset.mem_filter.mp hx₃H).1
      have hx₂₁ : x₂ ≠ x₁ := (Finset.mem_erase.mp (hTX' hx₂T)).1
      have hx₃₁ : x₃ ≠ x₁ := (Finset.mem_erase.mp (hTX' hx₃T)).1
      let Y₂ := N x₂ \ Y₁
      let Y₃ := N x₃ \ Y₁
      have hY₂ : Y₂.card = 9 := (Finset.mem_filter.mp hx₂H).2
      have hY₃ : Y₃.card = 9 := (Finset.mem_filter.mp hx₃H).2
      have hY₂₃_le : (Y₂ ∩ Y₃).card ≤ 1 :=
        (Finset.card_le_card (Finset.inter_subset_inter
          Finset.sdiff_subset Finset.sdiff_subset)).trans (hinter x₂ x₃ hx₂₃)
      let T₃ := (T.erase x₂).erase x₃
      have hT₃card : T₃.card = 3 := by
        have hx₃' : x₃ ∈ T.erase x₂ := Finset.mem_erase.mpr ⟨hx₂₃.symm, hx₃T⟩
        dsimp [T₃]
        rw [Finset.card_erase_of_mem hx₃', Finset.card_erase_of_mem hx₂T, hTcard]
      have hT₃T : T₃ ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hDisj₁₂ : Disjoint Y₁ Y₂ :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
      have hDisj₁₃ : Disjoint Y₁ Y₃ :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
      have hY₂x₁ : Y₂ ∩ N x₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hDisj₁₂.symm
      have hY₃x₁ : Y₃ ∩ N x₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hDisj₁₃.symm
      by_cases h0 : (Y₂ ∩ Y₃).card = 0
      · have hDisj₂₃ : Disjoint Y₂ Y₃ := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp h0)
        have hY₂x₃ : Y₂ ∩ N x₃ = ∅ := by
          ext y
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hy₂ hy₃
          have hyY₁ : y ∉ Y₁ := (Finset.mem_sdiff.mp hy₂).2
          exact Finset.disjoint_left.mp hDisj₂₃ hy₂ (Finset.mem_sdiff.mpr ⟨hy₃, hyY₁⟩)
        have hY₃x₂ : Y₃ ∩ N x₂ = ∅ := by
          ext y
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hy₃ hy₂
          have hyY₁ : y ∉ Y₁ := (Finset.mem_sdiff.mp hy₃).2
          exact Finset.disjoint_left.mp hDisj₂₃ (Finset.mem_sdiff.mpr ⟨hy₂, hyY₁⟩) hy₃
        by_cases hmiss₂ : ∃ x₄ ∈ T₃, ¬ (N x₄ ∩ Y₂).Nonempty
        · obtain ⟨x₄, hx₄, hmx₄⟩ := hmiss₂
          have hx₄T : x₄ ∈ T := hT₃T hx₄
          have hx₄₁ : x₄ ≠ x₁ := fun h ↦ hx₁T (h ▸ hx₄T)
          have hx₄₂ : x₄ ≠ x₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx₄).2).1 h
          have hx₄₃ : x₄ ≠ x₃ := (Finset.mem_erase.mp hx₄).1
          let A₂ := Finset.univ.erase x₂
          have hA₂ : A₂.card = 6 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x₂), Finset.card_univ, hX]
          have hY₂x₄ : Y₂ ∩ N x₄ = ∅ := by
            rw [Finset.inter_comm]
            exact Finset.not_nonempty_iff_eq_empty.mp hmx₄
          have hY₂_1 : ∀ v ∈ A₂, (Y₂ ∩ leftNeighborFinset G v).card ≤ 1 := fun v hv ↦
            (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)).trans
              (hinter x₂ v (Finset.mem_erase.mp hv).1.symm)
          exact k66_bipartiteCompl_of_three_empty_nine hY₂ hA₂ hY₂_1
            (Finset.mem_erase.mpr ⟨hx₂₁.symm, Finset.mem_univ x₁⟩)
            (Finset.mem_erase.mpr ⟨hx₂₃.symm, Finset.mem_univ x₃⟩)
            (Finset.mem_erase.mpr ⟨hx₄₂, Finset.mem_univ x₄⟩)
            hx₃₁.symm hx₄₁.symm hx₄₃.symm hY₂x₁ hY₂x₃ hY₂x₄
        · by_cases hmiss₃ : ∃ x₄ ∈ T₃, ¬ (N x₄ ∩ Y₃).Nonempty
          · obtain ⟨x₄, hx₄, hmx₄⟩ := hmiss₃
            have hx₄T : x₄ ∈ T := hT₃T hx₄
            have hx₄₁ : x₄ ≠ x₁ := fun h ↦ hx₁T (h ▸ hx₄T)
            have hx₄₂ : x₄ ≠ x₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx₄).2).1 h
            have hx₄₃ : x₄ ≠ x₃ := (Finset.mem_erase.mp hx₄).1
            let A₃ := Finset.univ.erase x₃
            have hA₃ : A₃.card = 6 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₃), Finset.card_univ, hX]
            have hY₃x₄ : Y₃ ∩ N x₄ = ∅ := by
              rw [Finset.inter_comm]
              exact Finset.not_nonempty_iff_eq_empty.mp hmx₄
            have hY₃_1 : ∀ v ∈ A₃, (Y₃ ∩ leftNeighborFinset G v).card ≤ 1 := fun v hv ↦
              (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)).trans
                (hinter x₃ v (Finset.mem_erase.mp hv).1.symm)
            exact k66_bipartiteCompl_of_three_empty_nine hY₃ hA₃ hY₃_1
              (Finset.mem_erase.mpr ⟨hx₃₁.symm, Finset.mem_univ x₁⟩)
              (Finset.mem_erase.mpr ⟨hx₂₃, Finset.mem_univ x₂⟩)
              (Finset.mem_erase.mpr ⟨hx₄₃, Finset.mem_univ x₄⟩)
              hx₂₁.symm hx₄₁.symm hx₄₂.symm hY₃x₁ hY₃x₂ hY₃x₄
          · push Not at hmiss₂ hmiss₃
            let Y₁₂₃ := Y₁ ∪ Y₂ ∪ Y₃
            have hY₁₂₃ : Y₁₂₃.card = 28 := by
              have hDisj₁_₂₃ : Disjoint Y₁ (Y₂ ∪ Y₃) :=
                Finset.disjoint_union_right.mpr ⟨hDisj₁₂, hDisj₁₃⟩
              have h1 : (Y₁ ∪ (Y₂ ∪ Y₃)).card = Y₁.card + (Y₂ ∪ Y₃).card :=
                Finset.card_union_of_disjoint hDisj₁_₂₃
              have h2 : (Y₂ ∪ Y₃).card = Y₂.card + Y₃.card :=
                Finset.card_union_of_disjoint hDisj₂₃
              dsimp only [Y₁₂₃]
              rw [Finset.union_assoc]
              omega
            have hT₃diff : ∀ x ∈ T₃, (N x \ Y₁₂₃).card ≤ 7 := fun x hx ↦ by
              obtain ⟨y₁, hy₁⟩ := (Finset.mem_filter.mp (hTsub (hT₃T hx))).2
              obtain ⟨y₂, hy₂⟩ := hmiss₂ x hx
              obtain ⟨y₃, hy₃⟩ := hmiss₃ x hx
              obtain ⟨hy₁N, hy₁Y⟩ := Finset.mem_inter.mp hy₁
              obtain ⟨hy₂N, hy₂Y⟩ := Finset.mem_inter.mp hy₂
              obtain ⟨hy₃N, hy₃Y⟩ := Finset.mem_inter.mp hy₃
              have h12 : y₁ ≠ y₂ := fun h ↦ Finset.disjoint_left.mp hDisj₁₂ hy₁Y (h ▸ hy₂Y)
              have h13 : y₁ ≠ y₃ := fun h ↦ Finset.disjoint_left.mp hDisj₁₃ hy₁Y (h ▸ hy₃Y)
              have h23 : y₂ ≠ y₃ := fun h ↦ Finset.disjoint_left.mp hDisj₂₃ hy₂Y (h ▸ hy₃Y)
              have hsub : {y₁, y₂, y₃} ⊆ N x ∩ Y₁₂₃ := by
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact Finset.mem_inter.mpr ⟨hy₁N,
                    Finset.mem_union_left _ (Finset.mem_union_left _ hy₁Y)⟩
                · rcases Finset.mem_insert.mp hy' with rfl | hy''
                  · exact Finset.mem_inter.mpr ⟨hy₂N,
                      Finset.mem_union_left _ (Finset.mem_union_right _ hy₂Y)⟩
                  · rw [Finset.mem_singleton.mp hy'']
                    exact Finset.mem_inter.mpr ⟨hy₃N, Finset.mem_union_right _ hy₃Y⟩
              have hcard3 : ({y₁, y₂, y₃} : Finset Y).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
                  Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
              have h3 : 3 ≤ (N x ∩ Y₁₂₃).card := hcard3 ▸ Finset.card_le_card hsub
              have hadd := Finset.card_sdiff_add_card_inter (N x) Y₁₂₃
              have hdx := hdeg x
              omega
            let A := insert x₁ T
            have hA : A.card = 6 := by rw [Finset.card_insert_of_notMem hx₁T, hTcard]
            have hUsub : A.biUnion N ⊆ Y₁₂₃ ∪ T₃.biUnion (fun x ↦ N x \ Y₁₂₃) := by
              intro y hy
              obtain ⟨x, hxA, hyx⟩ := Finset.mem_biUnion.mp hy
              rcases Finset.mem_insert.mp hxA with rfl | hxT
              · exact Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _ hyx))
              · by_cases hx₂ : x = x₂
                · subst hx₂
                  by_cases hy₁ : y ∈ Y₁
                  · exact Finset.mem_union_left _
                      (Finset.mem_union_left _ (Finset.mem_union_left _ hy₁))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyx, hy₁⟩)))
                · by_cases hx₃ : x = x₃
                  · subst hx₃
                    by_cases hy₁ : y ∈ Y₁
                    · exact Finset.mem_union_left _
                        (Finset.mem_union_left _ (Finset.mem_union_left _ hy₁))
                    · exact Finset.mem_union_left _
                        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyx, hy₁⟩))
                  · have hxT₃ : x ∈ T₃ :=
                      Finset.mem_erase.mpr ⟨hx₃, Finset.mem_erase.mpr ⟨hx₂, hxT⟩⟩
                    by_cases hyU : y ∈ Y₁₂₃
                    · exact Finset.mem_union_left _ hyU
                    · exact Finset.mem_union_right _
                        (Finset.mem_biUnion.mpr ⟨x, hxT₃, Finset.mem_sdiff.mpr ⟨hyx, hyU⟩⟩)
            have hUcard : (A.biUnion N).card ≤ 49 := by
              calc
                (A.biUnion N).card
                  ≤ (Y₁₂₃ ∪ T₃.biUnion (fun x ↦ N x \ Y₁₂₃)).card := Finset.card_le_card hUsub
                _ ≤ Y₁₂₃.card + (T₃.biUnion (fun x ↦ N x \ Y₁₂₃)).card := Finset.card_union_le _ _
                _ ≤ 28 + ∑ x ∈ T₃, (N x \ Y₁₂₃).card := by
                    rw [hY₁₂₃]
                    exact Nat.add_le_add_left Finset.card_biUnion_le 28
                _ ≤ 28 + ∑ _x ∈ T₃, 7 :=
                    Nat.add_le_add_left (Finset.sum_le_sum hT₃diff) 28
                _ = 49 := by simp [hT₃card]
            exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le
              hA (by dsimp only [N] at hUcard; omega)
      · have h1 : (Y₂ ∩ Y₃).card = 1 := by omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        let Y₁₂₃ := Y₁ ∪ Y₂ ∪ Y₃
        have hY₁₂₃ : Y₁₂₃.card = 27 := by
          have hDisj₁_₂₃ : Disjoint Y₁ (Y₂ ∪ Y₃) :=
            Finset.disjoint_union_right.mpr ⟨hDisj₁₂, hDisj₁₃⟩
          have hu1 : (Y₁ ∪ (Y₂ ∪ Y₃)).card = Y₁.card + (Y₂ ∪ Y₃).card :=
            Finset.card_union_of_disjoint hDisj₁_₂₃
          have hu2 := Finset.card_union_add_card_inter Y₂ Y₃
          dsimp only [Y₁₂₃]
          rw [Finset.union_assoc]
          omega
        by_cases hall : ∀ x ∈ T₃, (N x ∩ (Y₂ ∪ Y₃)).Nonempty
        · have hT₃diff : ∀ x ∈ T₃, (N x \ Y₁₂₃).card ≤ 8 := fun x hx ↦ by
            obtain ⟨y₁, hy₁⟩ := (Finset.mem_filter.mp (hTsub (hT₃T hx))).2
            obtain ⟨y₂, hy₂⟩ := hall x hx
            obtain ⟨hy₁N, hy₁Y⟩ := Finset.mem_inter.mp hy₁
            obtain ⟨hy₂N, hy₂Y⟩ := Finset.mem_inter.mp hy₂
            have h12 : y₁ ≠ y₂ := fun h ↦
              Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨hDisj₁₂, hDisj₁₃⟩)
                hy₁Y (h ▸ hy₂Y)
            have hsub : {y₁, y₂} ⊆ N x ∩ Y₁₂₃ := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact Finset.mem_inter.mpr ⟨hy₁N,
                  Finset.mem_union_left _ (Finset.mem_union_left _ hy₁Y)⟩
              · rw [Finset.mem_singleton.mp hy']
                rcases Finset.mem_union.mp hy₂Y with hy₂₂ | hy₂₃
                · exact Finset.mem_inter.mpr ⟨hy₂N,
                    Finset.mem_union_left _ (Finset.mem_union_right _ hy₂₂)⟩
                · exact Finset.mem_inter.mpr ⟨hy₂N, Finset.mem_union_right _ hy₂₃⟩
            have h2 : 2 ≤ (N x ∩ Y₁₂₃).card := by
              simpa [Finset.card_pair h12] using Finset.card_le_card hsub
            have hadd := Finset.card_sdiff_add_card_inter (N x) Y₁₂₃
            have hdx := hdeg x
            omega
          let A := insert x₁ T
          have hA : A.card = 6 := by rw [Finset.card_insert_of_notMem hx₁T, hTcard]
          have hUsub : A.biUnion N ⊆ Y₁₂₃ ∪ T₃.biUnion (fun x ↦ N x \ Y₁₂₃) := by
            intro y hy
            obtain ⟨x, hxA, hyx⟩ := Finset.mem_biUnion.mp hy
            rcases Finset.mem_insert.mp hxA with rfl | hxT
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hyx))
            · by_cases hx₂ : x = x₂
              · subst hx₂
                by_cases hy₁ : y ∈ Y₁
                · exact Finset.mem_union_left _
                    (Finset.mem_union_left _ (Finset.mem_union_left _ hy₁))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyx, hy₁⟩)))
              · by_cases hx₃ : x = x₃
                · subst hx₃
                  by_cases hy₁ : y ∈ Y₁
                  · exact Finset.mem_union_left _
                      (Finset.mem_union_left _ (Finset.mem_union_left _ hy₁))
                  · exact Finset.mem_union_left _
                      (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyx, hy₁⟩))
                · have hxT₃ : x ∈ T₃ :=
                    Finset.mem_erase.mpr ⟨hx₃, Finset.mem_erase.mpr ⟨hx₂, hxT⟩⟩
                  by_cases hyU : y ∈ Y₁₂₃
                  · exact Finset.mem_union_left _ hyU
                  · exact Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨x, hxT₃, Finset.mem_sdiff.mpr ⟨hyx, hyU⟩⟩)
          have hUcard : (A.biUnion N).card ≤ 51 := by
            calc
              (A.biUnion N).card
                ≤ (Y₁₂₃ ∪ T₃.biUnion (fun x ↦ N x \ Y₁₂₃)).card := Finset.card_le_card hUsub
              _ ≤ Y₁₂₃.card + (T₃.biUnion (fun x ↦ N x \ Y₁₂₃)).card := Finset.card_union_le _ _
              _ ≤ 27 + ∑ x ∈ T₃, (N x \ Y₁₂₃).card := by
                  rw [hY₁₂₃]
                  exact Nat.add_le_add_left Finset.card_biUnion_le 27
              _ ≤ 27 + ∑ _x ∈ T₃, 8 :=
                  Nat.add_le_add_left (Finset.sum_le_sum hT₃diff) 27
              _ = 51 := by simp [hT₃card]
          exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le
            hA (by dsimp only [N] at hUcard; omega)
        · push Not at hall
          obtain ⟨x₄, hx₄, hx₄miss⟩ := hall
          have hx₄T : x₄ ∈ T := hT₃T hx₄
          have hx₄₁ : x₄ ≠ x₁ := fun h ↦ hx₁T (h ▸ hx₄T)
          have hx₄₂ : x₄ ≠ x₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx₄).2).1 h
          have hx₄₃ : x₄ ≠ x₃ := (Finset.mem_erase.mp hx₄).1
          have hY₂x₄ : Y₂ ∩ N x₄ = ∅ := by
            ext y
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hy₂ hy₄
            have hy_mem : y ∈ N x₄ ∩ (Y₂ ∪ Y₃) :=
              Finset.mem_inter.mpr ⟨hy₄, Finset.mem_union_left _ hy₂⟩
            rw [hx₄miss] at hy_mem
            exact Finset.notMem_empty y hy_mem
          have hY₃x₄ : Y₃ ∩ N x₄ = ∅ := by
            ext y
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hy₃ hy₄
            have hy_mem : y ∈ N x₄ ∩ (Y₂ ∪ Y₃) :=
              Finset.mem_inter.mpr ⟨hy₄, Finset.mem_union_right _ hy₃⟩
            rw [hx₄miss] at hy_mem
            exact Finset.notMem_empty y hy_mem
          have hY₂x₃ : Y₂ ∩ N x₃ ⊆ {z} := by
            intro y hy
            obtain ⟨hy₂, hy₃⟩ := Finset.mem_inter.mp hy
            have hyY₁ : y ∉ Y₁ := (Finset.mem_sdiff.mp hy₂).2
            rw [← hz]
            exact Finset.mem_inter.mpr ⟨hy₂, Finset.mem_sdiff.mpr ⟨hy₃, hyY₁⟩⟩
          have hY₃x₂ : Y₃ ∩ N x₂ ⊆ {z} := by
            intro y hy
            obtain ⟨hy₃, hy₂⟩ := Finset.mem_inter.mp hy
            have hyY₁ : y ∉ Y₁ := (Finset.mem_sdiff.mp hy₃).2
            rw [← hz]
            exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy₂, hyY₁⟩, hy₃⟩
          let T₂ := T₃.erase x₄
          have hT₂card : T₂.card = 2 := by
            dsimp [T₂]
            rw [Finset.card_erase_of_mem hx₄, hT₃card]
          by_cases hhit₂ : ∃ x ∈ T₂, Y₂ ∩ N x ⊆ {z}
          · obtain ⟨x, hx, hsubx⟩ := hhit₂
            have hxT₃ : x ∈ T₃ := Finset.erase_subset _ _ hx
            have hxT : x ∈ T := hT₃T hxT₃
            have hxx₁ : x ≠ x₁ := fun h ↦ hx₁T (h ▸ hxT)
            have hxx₂ : x ≠ x₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hxT₃).2).1 h
            have hxx₃ : x ≠ x₃ := (Finset.mem_erase.mp hxT₃).1
            have hxx₄ : x ≠ x₄ := (Finset.mem_erase.mp hx).1
            let A₂ := Finset.univ.erase x₂
            have hA₂ : A₂.card = 6 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₂), Finset.card_univ, hX]
            have hY₂_1 : ∀ v ∈ A₂, (Y₂ ∩ leftNeighborFinset G v).card ≤ 1 := fun v hv ↦
              (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)).trans
                (hinter x₂ v (Finset.mem_erase.mp hv).1.symm)
            exact k66_bipartiteCompl_of_four_special_nine hY₂ hA₂ hY₂_1
              (Finset.mem_erase.mpr ⟨hx₂₁.symm, Finset.mem_univ x₁⟩)
              (Finset.mem_erase.mpr ⟨hx₄₂, Finset.mem_univ x₄⟩)
              (Finset.mem_erase.mpr ⟨hx₂₃.symm, Finset.mem_univ x₃⟩)
              (Finset.mem_erase.mpr ⟨hxx₂, Finset.mem_univ x⟩)
              hx₄₁.symm hx₃₁.symm hxx₁.symm hx₄₃ hxx₄.symm hxx₃.symm
              hY₂x₁ hY₂x₄ hY₂x₃ hsubx
          · by_cases hhit₃ : ∃ x ∈ T₂, Y₃ ∩ N x ⊆ {z}
            · obtain ⟨x, hx, hsubx⟩ := hhit₃
              have hxT₃ : x ∈ T₃ := Finset.erase_subset _ _ hx
              have hxT : x ∈ T := hT₃T hxT₃
              have hxx₁ : x ≠ x₁ := fun h ↦ hx₁T (h ▸ hxT)
              have hxx₂ : x ≠ x₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hxT₃).2).1 h
              have hxx₃ : x ≠ x₃ := (Finset.mem_erase.mp hxT₃).1
              have hxx₄ : x ≠ x₄ := (Finset.mem_erase.mp hx).1
              let A₃ := Finset.univ.erase x₃
              have hA₃ : A₃.card = 6 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ x₃), Finset.card_univ, hX]
              have hY₃_1 : ∀ v ∈ A₃, (Y₃ ∩ leftNeighborFinset G v).card ≤ 1 := fun v hv ↦
                (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)).trans
                  (hinter x₃ v (Finset.mem_erase.mp hv).1.symm)
              exact k66_bipartiteCompl_of_four_special_nine hY₃ hA₃ hY₃_1
                (Finset.mem_erase.mpr ⟨hx₃₁.symm, Finset.mem_univ x₁⟩)
                (Finset.mem_erase.mpr ⟨hx₄₃, Finset.mem_univ x₄⟩)
                (Finset.mem_erase.mpr ⟨hx₂₃, Finset.mem_univ x₂⟩)
                (Finset.mem_erase.mpr ⟨hxx₃, Finset.mem_univ x⟩)
                hx₄₁.symm hx₂₁.symm hxx₁.symm hx₄₂ hxx₄.symm hxx₂.symm
                hY₃x₁ hY₃x₄ hY₃x₂ hsubx
            · push Not at hhit₂ hhit₃
              have hT₂diff : ∀ x ∈ T₂, (N x \ Y₁₂₃).card ≤ 7 := fun x hx ↦ by
                have hxT : x ∈ T := hT₃T (Finset.erase_subset _ _ hx)
                obtain ⟨y₁, hy₁⟩ := (Finset.mem_filter.mp (hTsub hxT)).2
                obtain ⟨hy₁N, hy₁Y⟩ := Finset.mem_inter.mp hy₁
                obtain ⟨y₂, hy₂in, hy₂ne⟩ := Finset.not_subset.mp (hhit₂ x hx)
                obtain ⟨y₃, hy₃in, hy₃ne⟩ := Finset.not_subset.mp (hhit₃ x hx)
                obtain ⟨hy₂Y, hy₂N⟩ := Finset.mem_inter.mp hy₂in
                obtain ⟨hy₃Y, hy₃N⟩ := Finset.mem_inter.mp hy₃in
                have hy₂z : y₂ ≠ z := by simpa using hy₂ne
                have hy₃z : y₃ ≠ z := by simpa using hy₃ne
                have h12 : y₁ ≠ y₂ := fun h ↦ Finset.disjoint_left.mp hDisj₁₂ hy₁Y (h ▸ hy₂Y)
                have h13 : y₁ ≠ y₃ := fun h ↦ Finset.disjoint_left.mp hDisj₁₃ hy₁Y (h ▸ hy₃Y)
                have h23 : y₂ ≠ y₃ := fun h ↦ by
                  have hyz : y₂ ∈ Y₂ ∩ Y₃ := Finset.mem_inter.mpr ⟨hy₂Y, h ▸ hy₃Y⟩
                  rw [hz, Finset.mem_singleton] at hyz
                  exact hy₂z hyz
                have hsub : {y₁, y₂, y₃} ⊆ N x ∩ Y₁₂₃ := by
                  intro y hy
                  rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact Finset.mem_inter.mpr ⟨hy₁N,
                      Finset.mem_union_left _ (Finset.mem_union_left _ hy₁Y)⟩
                  · rcases Finset.mem_insert.mp hy' with rfl | hy''
                    · exact Finset.mem_inter.mpr ⟨hy₂N,
                        Finset.mem_union_left _ (Finset.mem_union_right _ hy₂Y)⟩
                    · rw [Finset.mem_singleton.mp hy'']
                      exact Finset.mem_inter.mpr ⟨hy₃N, Finset.mem_union_right _ hy₃Y⟩
                have hcard3 : ({y₁, y₂, y₃} : Finset Y).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
                    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
                have h3 : 3 ≤ (N x ∩ Y₁₂₃).card := hcard3 ▸ Finset.card_le_card hsub
                have hadd := Finset.card_sdiff_add_card_inter (N x) Y₁₂₃
                have hdx := hdeg x
                omega
              have hx₄diff : (N x₄ \ Y₁₂₃).card ≤ 9 := by
                have hsub : N x₄ \ Y₁₂₃ ⊆ N x₄ \ Y₁ :=
                  Finset.sdiff_subset_sdiff Subset.rfl
                    (Finset.subset_union_left.trans Finset.subset_union_left)
                exact (Finset.card_le_card hsub).trans (hTdiff_le x₄ hx₄T)
              let A := insert x₁ T
              have hA : A.card = 6 := by rw [Finset.card_insert_of_notMem hx₁T, hTcard]
              have hUsub : A.biUnion N ⊆
                  Y₁₂₃ ∪ (N x₄ \ Y₁₂₃) ∪ T₂.biUnion (fun x ↦ N x \ Y₁₂₃) := by
                intro y hy
                obtain ⟨x, hxA, hyx⟩ := Finset.mem_biUnion.mp hy
                rcases Finset.mem_insert.mp hxA with rfl | hxT
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_left _ (Finset.mem_union_left _ hyx)))
                · by_cases hx₂ : x = x₂
                  · subst hx₂
                    by_cases hy₁ : y ∈ Y₁
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_left _ (Finset.mem_union_left _ hy₁)))
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_left _ (Finset.mem_union_right _
                          (Finset.mem_sdiff.mpr ⟨hyx, hy₁⟩))))
                  · by_cases hx₃ : x = x₃
                    · subst hx₃
                      by_cases hy₁ : y ∈ Y₁
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_union_left _ (Finset.mem_union_left _ hy₁)))
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyx, hy₁⟩)))
                    · have hxT₃ : x ∈ T₃ :=
                        Finset.mem_erase.mpr ⟨hx₃, Finset.mem_erase.mpr ⟨hx₂, hxT⟩⟩
                      by_cases hyU : y ∈ Y₁₂₃
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyU)
                      · by_cases hx₄' : x = x₄
                        · subst hx₄'
                          exact Finset.mem_union_left _
                            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyx, hyU⟩))
                        · have hxT₂ : x ∈ T₂ := Finset.mem_erase.mpr ⟨hx₄', hxT₃⟩
                          exact Finset.mem_union_right _
                            (Finset.mem_biUnion.mpr ⟨x, hxT₂, Finset.mem_sdiff.mpr ⟨hyx, hyU⟩⟩)
              have hUcard : (A.biUnion N).card ≤ 50 := by
                calc
                  (A.biUnion N).card
                    ≤ (Y₁₂₃ ∪ (N x₄ \ Y₁₂₃) ∪ T₂.biUnion (fun x ↦ N x \ Y₁₂₃)).card :=
                      Finset.card_le_card hUsub
                  _ ≤ (Y₁₂₃ ∪ (N x₄ \ Y₁₂₃)).card +
                        (T₂.biUnion (fun x ↦ N x \ Y₁₂₃)).card := Finset.card_union_le _ _
                  _ ≤ Y₁₂₃.card + (N x₄ \ Y₁₂₃).card + ∑ x ∈ T₂, (N x \ Y₁₂₃).card := by
                      gcongr
                      · exact Finset.card_union_le _ _
                      · exact Finset.card_biUnion_le
                  _ ≤ 27 + 9 + ∑ _x ∈ T₂, 7 := by
                      have hsum := Finset.sum_le_sum hT₂diff
                      omega
                  _ = 50 := by simp [hT₂card]
              exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le
                hA (by dsimp only [N] at hUcard; omega)

/-- When $X$ has cardinality $7$, $G \le K_{X,Y}$ is $K_{2,2}$-free, and $x_1 \in X$ has
$|N_G(x_1)| = 11$, if either some $x \neq x_1$ is disjoint from $N_G(x_1)$ or two distinct
vertices $x, x' \neq x_1$ have equal intersections with $N_G(x_1)$, then $K_{6,6} \subseteq
\overline{G}$. -/
theorem k66_bipartiteCompl_of_seven_card_eleven_disj_or_eq {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (hX : Fintype.card X = 7) {G : SimpleGraph (X ⊕ Y)}
    (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)) {x₁ : X}
    (hx₁ : (leftNeighborFinset G x₁).card = 11)
    (h : (∃ x ≠ x₁, (leftNeighborFinset G x ∩ leftNeighborFinset G x₁).card = 0) ∨
      (∃ x ≠ x₁, ∃ x' ≠ x₁, x ≠ x' ∧
        leftNeighborFinset G x ∩ leftNeighborFinset G x₁ =
          leftNeighborFinset G x' ∩ leftNeighborFinset G x₁)) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  let N := leftNeighborFinset G
  let Y₁ := N x₁
  have hinter := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  let A := Finset.univ.erase x₁
  have hA : A.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
  suffices hle : (Y₁ ∩ A.biUnion N).card ≤ 5 from
    completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
      (W := Y₁) hA (by dsimp only [N, Y₁] at hle ⊢; omega)
  rcases h with ⟨x, hxne, hdisj⟩ | ⟨x, hxne, x', hx'ne, hxx', heq⟩
  · have hxA : x ∈ A := Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩
    have hsub : Y₁ ∩ A.biUnion N ⊆ (A.erase x).biUnion (fun u ↦ Y₁ ∩ N u) := by
      intro y hy
      obtain ⟨hyY₁, hyU⟩ := Finset.mem_inter.mp hy
      obtain ⟨u, huA, hyu⟩ := Finset.mem_biUnion.mp hyU
      have hux : u ≠ x := by
        intro hEq
        subst hEq
        have hy0 : y ∈ N u ∩ Y₁ := Finset.mem_inter.mpr ⟨hyu, hyY₁⟩
        rw [Finset.card_eq_zero.mp hdisj] at hy0
        exact Finset.notMem_empty y hy0
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hux, huA⟩,
        Finset.mem_inter.mpr ⟨hyY₁, hyu⟩⟩
    calc
      (Y₁ ∩ A.biUnion N).card
        ≤ ((A.erase x).biUnion (fun u ↦ Y₁ ∩ N u)).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ A.erase x, (Y₁ ∩ N u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ A.erase x, 1 := Finset.sum_le_sum fun u hu ↦
          hinter x₁ u (Finset.mem_erase.mp (Finset.erase_subset _ _ hu)).1.symm
      _ = (A.erase x).card := by simp
      _ = 5 := by rw [Finset.card_erase_of_mem hxA, hA]
  · have hxA : x ∈ A := Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩
    have hx'A : x' ∈ A.erase x :=
      Finset.mem_erase.mpr ⟨hxx'.symm, Finset.mem_erase.mpr ⟨hx'ne, Finset.mem_univ x'⟩⟩
    have hsub : Y₁ ∩ A.biUnion N ⊆ (A.erase x).biUnion (fun u ↦ Y₁ ∩ N u) := by
      intro y hy
      obtain ⟨hyY₁, hyU⟩ := Finset.mem_inter.mp hy
      obtain ⟨u, huA, hyu⟩ := Finset.mem_biUnion.mp hyU
      by_cases hux : u = x
      · subst hux
        have hyx' : y ∈ N x' ∩ Y₁ := by
          rw [← heq]
          exact Finset.mem_inter.mpr ⟨hyu, hyY₁⟩
        exact Finset.mem_biUnion.mpr ⟨x', hx'A,
          Finset.mem_inter.mpr ⟨hyY₁, (Finset.mem_inter.mp hyx').1⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hux, huA⟩,
          Finset.mem_inter.mpr ⟨hyY₁, hyu⟩⟩
    calc
      (Y₁ ∩ A.biUnion N).card
        ≤ ((A.erase x).biUnion (fun u ↦ Y₁ ∩ N u)).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ A.erase x, (Y₁ ∩ N u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ A.erase x, 1 := Finset.sum_le_sum fun u hu ↦
          hinter x₁ u (Finset.mem_erase.mp (Finset.erase_subset _ _ hu)).1.symm
      _ = (A.erase x).card := by simp
      _ = 5 := by rw [Finset.card_erase_of_mem hxA, hA]

end Claims

/-! ### 4. Upper Bound on $K_{7,57}$ and Theorem $BR_7(K_{2,2}, K_{6,6}) = 57$ -/

section UpperBoundAndMain

private lemma k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_eleven {X Y : Type*}
    [Fintype X] [Fintype Y] (hX : Fintype.card X = 7) (hY : Fintype.card Y = 57)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)) (hΔ : maxDegreeLeft G = 11) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  have hneX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₁, hx₁'⟩ := exists_card_leftNeighborFinset_eq_maxDegreeLeft G
  have hx₁ : (leftNeighborFinset G x₁).card = 11 := hx₁'.trans hΔ
  by_cases hc3 :
      (∃ x ≠ x₁, (leftNeighborFinset G x ∩ leftNeighborFinset G x₁).card = 0) ∨
        (∃ x ≠ x₁, ∃ x' ≠ x₁, x ≠ x' ∧
          leftNeighborFinset G x ∩ leftNeighborFinset G x₁ =
            leftNeighborFinset G x' ∩ leftNeighborFinset G x₁)
  · exact k66_bipartiteCompl_of_seven_card_eleven_disj_or_eq hX hG hk22 hx₁ hc3
  · push Not at hc3
    obtain ⟨hno0, hnoeq⟩ := hc3
    let N := leftNeighborFinset G
    let Y₁ := N x₁
    let A₁ := Finset.univ.erase x₁
    have hA₁ : A₁.card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
    have hinter := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
    have hinter_one : ∀ x ∈ A₁, (N x ∩ Y₁).card = 1 := fun x hx ↦ by
      have hxne : x ≠ x₁ := (Finset.mem_erase.mp hx).1
      have hle1 : (N x ∩ Y₁).card ≤ 1 := hinter x x₁ hxne
      have hne0 : (N x ∩ Y₁).card ≠ 0 := hno0 x hxne
      omega
    have hdisj_int : Set.PairwiseDisjoint (A₁ : Set X) (fun x ↦ N x ∩ Y₁) := by
      intro x hx x' hx' hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_iff_ne]
      intro y hy y' hy' rfl
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hinter_one x hx)
      obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp (hinter_one x' hx')
      have hyz : y = z := by simpa [hz] using hy
      have hyz' : y = z' := by simpa [hz'] using hy'
      have hEq : N x ∩ Y₁ = N x' ∩ Y₁ := by rw [hz, hz', ← hyz, ← hyz']
      exact hnoeq x (Finset.mem_erase.mp hx).1 x' (Finset.mem_erase.mp hx').1 hne hEq
    let Q₁ := A₁.biUnion (fun x ↦ N x ∩ Y₁)
    have hQ₁sub : Q₁ ⊆ Y₁ := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
    have hQ₁card : Q₁.card = 6 := by
      rw [Finset.card_biUnion hdisj_int]
      calc
        ∑ x ∈ A₁, (N x ∩ Y₁).card = ∑ _x ∈ A₁, 1 := Finset.sum_congr rfl hinter_one
        _ = A₁.card := by simp
        _ = 6 := hA₁
    have hY₁card : Y₁.card = 11 := hx₁
    let P₁ := Y₁ \ Q₁
    have hP₁card : P₁.card = 5 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hQ₁sub
      dsimp only [P₁]
      omega
    have hP₁right : ∀ y ∈ P₁, rightNeighborFinset G y ⊆ {x₁} := by
      intro y hy x hx
      obtain ⟨hyY₁, hyQ₁⟩ := Finset.mem_sdiff.mp hy
      by_contra hne
      have hxA₁ : x ∈ A₁ := Finset.mem_erase.mpr ⟨by simpa using hne, Finset.mem_univ x⟩
      have hyNx : y ∈ N x := mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mp hx
      exact hyQ₁ (Finset.mem_biUnion.mpr ⟨x, hxA₁, Finset.mem_inter.mpr ⟨hyNx, hyY₁⟩⟩)
    have hQ₁ge2 : ∀ y ∈ Q₁, 2 ≤ (rightNeighborFinset G y).card := fun y hy ↦ by
      obtain ⟨x, hxA₁, hyx⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hyNx, hyY₁⟩ := Finset.mem_inter.mp hyx
      have hxne : x ≠ x₁ := (Finset.mem_erase.mp hxA₁).1
      have hsub : {x, x₁} ⊆ rightNeighborFinset G y := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mpr hyNx
        · rw [Finset.mem_singleton.mp hu']
          exact mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mpr hyY₁
      simpa [Finset.card_pair hxne] using Finset.card_le_card hsub
    have hsum_all : ∑ y : Y, (rightNeighborFinset G y).card.choose 2 ≤ 21 := by
      have hbound := sum_choose_card_rightNeighborFinset_le (s := 2) hG hk22
      rw [hX] at hbound
      exact hbound.trans (by decide)
    have hQ₁sum : 6 ≤ ∑ y ∈ Q₁, (rightNeighborFinset G y).card.choose 2 := by
      calc
        6 = ∑ _y ∈ Q₁, 1 := by simp [hQ₁card]
        _ ≤ ∑ y ∈ Q₁, (rightNeighborFinset G y).card.choose 2 :=
          Finset.sum_le_sum fun y hy ↦ by
            have hge := hQ₁ge2 y hy
            have := Nat.choose_le_choose 2 hge
            simpa using this
    let Yrest := Finset.univ \ Y₁
    have hYrest_card : Yrest.card = 46 := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y₁)
      rw [Finset.card_univ, hY, hY₁card] at hadd
      dsimp only [Yrest]
      omega
    have hDisj_Q₁_rest : Disjoint Q₁ Yrest :=
      Finset.disjoint_left.mpr fun y hyQ hyR ↦ (Finset.mem_sdiff.mp hyR).2 (hQ₁sub hyQ)
    have hrest_sum : ∑ y ∈ Yrest, (rightNeighborFinset G y).card.choose 2 ≤ 15 := by
      have hsub : Q₁ ∪ Yrest ⊆ Finset.univ := Finset.subset_univ _
      have hle_univ : ∑ y ∈ Q₁ ∪ Yrest, (rightNeighborFinset G y).card.choose 2 ≤
          ∑ y : Y, (rightNeighborFinset G y).card.choose 2 :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_union hDisj_Q₁_rest] at hle_univ
      omega
    let R := Yrest.filter fun y ↦ (rightNeighborFinset G y).card ≤ 1
    let R₂ := Yrest.filter fun y ↦ 2 ≤ (rightNeighborFinset G y).card
    have hR₂_card : R₂.card ≤ 15 := by
      calc
        R₂.card = ∑ _y ∈ R₂, 1 := by simp
        _ ≤ ∑ y ∈ R₂, (rightNeighborFinset G y).card.choose 2 :=
          Finset.sum_le_sum fun y hy ↦ by
            have hge := (Finset.mem_filter.mp hy).2
            have := Nat.choose_le_choose 2 hge
            simpa using this
        _ ≤ ∑ y ∈ Yrest, (rightNeighborFinset G y).card.choose 2 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ Yrest)
        _ ≤ 15 := hrest_sum
    have hR_card : 31 ≤ R.card := by
      have hpart : R ∪ R₂ = Yrest := by
        ext y
        simp only [R, R₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        · intro hy
          by_cases h1 : (rightNeighborFinset G y).card ≤ 1
          · exact Or.inl ⟨hy, h1⟩
          · exact Or.inr ⟨hy, by omega⟩
      have hdisjR : Disjoint R R₂ := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have a1 := (Finset.mem_filter.mp hy1).2
        have a2 := (Finset.mem_filter.mp hy2).2
        omega
      have hu := Finset.card_union_of_disjoint hdisjR
      rw [hpart, hYrest_card] at hu
      omega
    rw [completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_disjoint_card_ge]
    by_cases hExt : ∃ y₀ ∈ R, rightNeighborFinset G y₀ ⊆ {x₁}
    · obtain ⟨y₀, hy₀R, hy₀sub⟩ := hExt
      have hy₀P₁ : y₀ ∉ P₁ := fun hy₀P₁ ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₀R).1).2 (Finset.sdiff_subset hy₀P₁)
      let B := insert y₀ P₁
      have hBcard : B.card = 6 := by rw [Finset.card_insert_of_notMem hy₀P₁, hP₁card]
      have hBsub : B ⊆ Finset.univ.filter fun y : Y ↦ Disjoint (rightNeighborFinset G y) A₁ := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        have hyx₁ : rightNeighborFinset G y ⊆ {x₁} := by
          rcases Finset.mem_insert.mp hy with rfl | hyP
          · exact hy₀sub
          · exact hP₁right y hyP
        rw [Finset.disjoint_right]
        intro x hxA₁ hxy
        exact (Finset.mem_erase.mp hxA₁).1 (Finset.mem_singleton.mp (hyx₁ hxy))
      exact ⟨A₁, hA₁, hBcard ▸ Finset.card_le_card hBsub⟩
    · push Not at hExt
      have hRsub : R ⊆ A₁.biUnion fun x₀ ↦
          Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ {x₀} := by
        intro y hyR
        have hycard : (rightNeighborFinset G y).card ≤ 1 := (Finset.mem_filter.mp hyR).2
        have hne : (rightNeighborFinset G y).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact hExt y hyR (hempty ▸ Finset.empty_subset _)
        obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (by
          have := Finset.card_pos.mpr hne
          omega : (rightNeighborFinset G y).card = 1)
        have hx₀ne : x₀ ≠ x₁ := fun hEq ↦ hExt y hyR (by rw [hx₀, hEq])
        refine Finset.mem_biUnion.mpr ⟨x₀, Finset.mem_erase.mpr ⟨hx₀ne, Finset.mem_univ x₀⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, by rw [hx₀]⟩⟩
      have hex_big : ∃ x₀ ∈ A₁,
          6 ≤ (Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ {x₀}).card := by
        by_contra! hsmall
        have hle : R.card ≤ 30 := by
          calc
            R.card ≤ (A₁.biUnion fun x₀ ↦
                Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ {x₀}).card :=
              Finset.card_le_card hRsub
            _ ≤ ∑ x₀ ∈ A₁,
                (Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ {x₀}).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _x₀ ∈ A₁, 5 := Finset.sum_le_sum fun x₀ hx₀ ↦ Nat.lt_succ_iff.mp (hsmall x₀ hx₀)
            _ = 30 := by simp [hA₁]
        omega
      obtain ⟨x₀, _, hx₀card⟩ := hex_big
      let A₀ := Finset.univ.erase x₀
      have hA₀ : A₀.card = 6 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hX]
      have hsub : (Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ {x₀}) ⊆
          Finset.univ.filter fun y : Y ↦ Disjoint (rightNeighborFinset G y) A₀ := by
        intro y hy
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ y, Finset.disjoint_right.mpr fun x hxA₀ hxy ↦ ?_⟩
        exact (Finset.mem_erase.mp hxA₀).1
          (Finset.mem_singleton.mp ((Finset.mem_filter.mp hy).2 hxy))
      exact ⟨A₀, hA₀, hx₀card.trans (Finset.card_le_card hsub)⟩

/-- Upper Ramsey arrow at $m = 7$, $b = 57$: `completeBipartiteGraph (Fin 7) (Fin 57)` is
edge-Ramsey for $(K_{2,2}, K_{6,6})$. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_seven_fiftyseven :
    (completeBipartiteGraph (Fin 7) (Fin 57)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 6) (Fin 6)) := by
  classical
  rw [isEdgeRamsey₂_iff_forall_le]
  intro G hG
  by_cases hk22 : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G
  · exact Or.inl hk22
  · right
    rw [← bipartiteCompl_def]
    have hX : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
    have hY : Fintype.card (Fin 57) = 57 := Fintype.card_fin 57
    by_cases h12 : 12 ≤ maxDegreeLeft G
    · exact (k22_or_k66_bipartiteCompl_of_maxDegreeLeft_ge_twelve
        (by omega) hG h12).resolve_left hk22
    · by_cases h11 : maxDegreeLeft G = 11
      · exact k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_eleven hX hY hG hk22 h11
      · by_cases h10 : maxDegreeLeft G = 10
        · exact k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_ten hX hY hG hk22 h10
        · by_cases h9 : maxDegreeLeft G = 9
          · exact k66_bipartiteCompl_of_seven_fiftyseven_maxDegreeLeft_eq_nine hX hY hG hk22 h9
          · have h8 : maxDegreeLeft G ≤ 8 := by omega
            have hdeg8 : ∀ x : Fin 7, (leftNeighborFinset G x).card ≤ 8 :=
              maxDegreeLeft_le_iff.mp h8
            obtain ⟨A, _, hA⟩ :=
              Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 7))) (by simp : 6 ≤ _)
            have hU : (A.biUnion (leftNeighborFinset G)).card ≤ 48 := by
              calc
                (A.biUnion (leftNeighborFinset G)).card
                  ≤ ∑ x ∈ A, (leftNeighborFinset G x).card := Finset.card_biUnion_le
                _ ≤ ∑ _x ∈ A, 8 := Finset.sum_le_sum fun x _ ↦ hdeg8 x
                _ = 48 := by simp [hA]
            exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_biUnion_add_le
              hA (by rw [hY]; omega)

/-- Exact $7$-bipartite Ramsey number $BR_7(K_{2,2}, K_{6,6}) = 57$. -/
theorem mBipartiteRamseyNumber₂_seven_k22_k66 :
    mBipartiteRamseyNumber₂ 7 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) = 57 := by
  change mBipartiteRamseyNumber₂ 7 (completeBipartiteGraph (Fin 2) (Fin 2))
    (completeBipartiteGraph (Fin 6) (Fin 6)) = ((57 : ℕ) : ℕ∞)
  rw [mBipartiteRamseyNumber₂_eq_coe_iff_of_one_le (by decide)]
  exact ⟨isEdgeRamsey₂_completeBipartiteGraph_seven_fiftyseven,
    not_isEdgeRamsey₂_completeBipartiteGraph_seven_fiftysix⟩

end UpperBoundAndMain

end Papers.arxiv_2202_13167
