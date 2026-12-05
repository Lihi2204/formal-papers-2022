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
# Exact $8$-Bipartite Ramsey Number $BR_8(K_{2,2}, K_{6,6}) = 45$

This module formalizes the $m = 8$ lower bound on $K_{8,44}$, all eight structural claims for
$K_{8,45}$, the upper bound on $K_{8,45}$, and the exact value $BR_8(K_{2,2}, K_{6,6}) = 45$ from
Section 2 of Yaser Rowshan, *The $m$-bipartite Ramsey number of the $K_{2,2}$ versus $K_{6,6}$*
(`arXiv:2202.13167`), under standard Lean axioms.

## Main declarations

- `eightFortyfourGraph`, `eightFortyfourGraph_le`, `card_leftNeighborFinset_eightFortyfourGraph`,
  `card_inter_leftNeighborFinset_eightFortyfourGraph`,
  `card_biUnion_leftNeighborFinset_eightFortyfourGraph`,
  `isTwoColorableTo_completeBipartiteGraph_eight_fortyfour`,
  `not_isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfour`: explicit $9$-regular $K_{2,2}$-free
  witness in $K_{8,44}$ whose bipartite complement is $K_{6,6}$-free, proving
  $K_{8,44} \to (K_{2,2}, K_{6,6})$.
- `k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_eq_eleven`,
  `k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le`,
  `k66_bipartiteCompl_of_eight_card_nine_inter_eq_zero`,
  `k66_bipartiteCompl_of_eight_card_nine_triple_inter_eq_one`,
  `k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_nine_card_eq_four`,
  `k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_nine_card_eq_three`,
  `k66_bipartiteCompl_of_eight_card_ten_sdiff_seven`,
  `k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_ten_card_seven_ne_zero`: structural claims
  forcing $K_{6,6} \subseteq \overline{G}$ for $K_{2,2}$-free subgraphs of $K_{8,45}$.
- `isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfive`: upper bound showing every two-coloring of
  $K_{8,45}$ contains a red $K_{2,2}$ or blue $K_{6,6}$.
- `mBipartiteRamseyNumber₂_eight_k22_k66`: exact determination $BR_8(K_{2,2}, K_{6,6}) = 45$.

## Source correspondence

Source file: `BI.tex` (`arXiv:2202.13167`):

- Section 2, lower-bound witness on $K_{8,44}$ (`BI.tex` lines 228–247, `(B1)–(B8)` and
  `(C1)–(C2)`): `eightFortyfourGraph`, `eightFortyfourGraph_le`,
  `card_leftNeighborFinset_eightFortyfourGraph`,
  `card_inter_leftNeighborFinset_eightFortyfourGraph`,
  `card_biUnion_leftNeighborFinset_eightFortyfourGraph`,
  `isTwoColorableTo_completeBipartiteGraph_eight_fortyfour`,
  `not_isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfour`.
- Section 2, Claim  (`BI.tex` lines 252–257):
  `k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_eq_eleven`.
- Section 2, Claim  (`BI.tex` lines 259–265):
  `k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le`.
- Section 2, Claim  (`BI.tex` lines 276–278):
  `k66_bipartiteCompl_of_eight_card_nine_inter_eq_zero`.
- Section 2, Claim  (`BI.tex` lines 280–285):
  `k66_bipartiteCompl_of_eight_card_nine_triple_inter_eq_one`.
- Section 2, Claim  (`BI.tex` lines 287–294):
  `k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_nine_card_eq_four`.
- Section 2, Claim  (`BI.tex` lines 295–302):
  `k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_nine_card_eq_three`.
- Section 2, Claim  (`BI.tex` lines 310–315):
  `k66_bipartiteCompl_of_eight_card_ten_sdiff_seven`.
- Section 2, Claim  (`BI.tex` lines 319–327):
  `k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_ten_card_seven_ne_zero`.
- Section 2, Theorem 2.4 (, `BI.tex` lines 224–331):
  `isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfive`, `mBipartiteRamseyNumber₂_eight_k22_k66`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_13167

open Finset
open scoped SimpleGraph

/-! ### 1. Counting and Inclusion–Exclusion Helpers -/

section Helpers

private lemma card_inter_biUnion_le_mul {X Y : Type*} [DecidableEq Y] (S : Finset X)
    (W : Finset Y) (f : X → Finset Y) {c : ℕ} (hc : ∀ x ∈ S, (W ∩ f x).card ≤ c) :
    (W ∩ S.biUnion f).card ≤ S.card * c := by
  rw [Finset.inter_biUnion]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum hc).trans (by simp))

private lemma card_inter_biUnion_le_card_of_subset {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph (X ⊕ Y)} (hk : ∀ x₁ x₂ : X, x₁ ≠ x₂ →
      (leftNeighborFinset G x₁ ∩ leftNeighborFinset G x₂).card ≤ 1)
    (S : Finset X) {x : X} (hx : x ∉ S) {W : Finset Y} (hW : W ⊆ leftNeighborFinset G x) :
    (W ∩ S.biUnion (leftNeighborFinset G)).card ≤ S.card := by
  calc
    (W ∩ S.biUnion (leftNeighborFinset G)).card
      ≤ S.card * 1 := card_inter_biUnion_le_mul S W (leftNeighborFinset G) fun z hz ↦
          (Finset.card_le_card (Finset.inter_subset_inter hW Finset.Subset.rfl)).trans
            (hk x z (fun h ↦ hx (h ▸ hz)))
    _ = S.card := mul_one _

private lemma card_biUnion_le_sum_card {X Y : Type*} [DecidableEq Y] (S : Finset X)
    (f : X → Finset Y) {c : ℕ} (hc : ∀ x ∈ S, (f x).card ≤ c) :
    (S.biUnion f).card ≤ S.card * c :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum hc).trans (by simp))

private lemma biUnion_insert_sdiff {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Finset Y) (x₁ : X) (S : Finset X) :
    (insert x₁ S).biUnion f = f x₁ ∪ S.biUnion fun x ↦ f x \ f x₁ := by
  ext y
  simp only [Finset.biUnion_insert, mem_union, mem_biUnion, mem_sdiff]
  tauto

private lemma sum_card_le_card_biUnion_add_choose_two {X Y : Type*} [DecidableEq Y]
    (S : Finset X) (f : X → Finset Y)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (f x ∩ f y).card ≤ 1) :
    ∑ x ∈ S, (f x).card ≤ (S.biUnion f).card + S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih' := ih fun x hx y hy hxy ↦ hpair x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
    have hinter : (f a ∩ s.biUnion f).card ≤ s.card := by
      rw [Finset.inter_biUnion]
      have hsum : ∑ b ∈ s, (f a ∩ f b).card ≤ ∑ _b ∈ s, 1 := Finset.sum_le_sum fun b hb ↦
        hpair a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
      exact Finset.card_biUnion_le.trans (hsum.trans (by simp))
    have huni := Finset.card_union_add_card_inter (f a) (s.biUnion f)
    have hch : (s.card + 1).choose 2 = s.card.choose 2 + s.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha, hch]
    omega

private lemma card_biUnion_add_choose_two_eq {X Y : Type*} [DecidableEq Y]
    (S : Finset X) (f : X → Finset Y) {d : ℕ}
    (hd : ∀ x ∈ S, (f x).card = d)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (f x ∩ f y).card = 1)
    (htriple : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → x ≠ z → y ≠ z → (f x ∩ f y ∩ f z).card = 0) :
    (S.biUnion f).card + S.card.choose 2 = d * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih' := ih (fun x hx ↦ hd x (mem_insert_of_mem hx))
      (fun x hx y hy hxy ↦ hpair x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
      (fun x hx y hy z hz h₁ h₂ h₃ ↦ htriple x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
        z (mem_insert_of_mem hz) h₁ h₂ h₃)
    have hdisj : Set.PairwiseDisjoint (s : Set X) fun b ↦ f a ∩ f b := by
      intro b₁ hb₁ b₂ hb₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have hinter_eq : (f a ∩ f b₁) ∩ (f a ∩ f b₂) = f a ∩ f b₁ ∩ f b₂ := by
        ext y; simp only [mem_inter]; tauto
      rw [hinter_eq]
      exact htriple a (mem_insert_self a s) b₁ (mem_insert_of_mem hb₁) b₂ (mem_insert_of_mem hb₂)
        (fun h ↦ ha (h ▸ hb₁)) (fun h ↦ ha (h ▸ hb₂)) hne
    have hinter : (f a ∩ s.biUnion f).card = s.card := by
      rw [Finset.inter_biUnion, Finset.card_biUnion hdisj]
      calc
        ∑ b ∈ s, (f a ∩ f b).card
          = ∑ _b ∈ s, 1 := Finset.sum_congr rfl fun b hb ↦
              hpair a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
        _ = s.card := by simp
    have huni := Finset.card_union_add_card_inter (f a) (s.biUnion f)
    have hfa := hd a (mem_insert_self a s)
    have hch : (s.card + 1).choose 2 = s.card.choose 2 + s.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, hch, Nat.mul_add, Nat.mul_one]
    omega

end Helpers

/-! ### 2. Lower Bound Witness on $K_{8, 44}$ -/

section LowerBound

private abbrev WitnessIndex : Type :=
  ↥((Finset.univ : Finset (Fin 8)).powersetCard 2) ⊕ (Fin 8 × Fin 2)

private lemma card_witnessIndex : Fintype.card WitnessIndex = 44 := by
  rw [Fintype.card_sum, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  decide

private noncomputable def witnessEquiv : WitnessIndex ≃ Fin 44 :=
  Fintype.equivFinOfCardEq card_witnessIndex

private def witnessRightSet (z : WitnessIndex) : Finset (Fin 8) :=
  Sum.elim (fun P ↦ P.1) (fun xr ↦ {xr.1}) z

/-- Explicit $9$-regular $K_{2,2}$-free subgraph of $K_{8,44}$ whose bipartite complement is
$K_{6,6}$-free: $28$ right vertices correspond to the $2$-subsets of `Fin 8` and $16$ right
vertices provide two private neighbors for each vertex in `Fin 8`. -/
noncomputable def eightFortyfourGraph : SimpleGraph (Fin 8 ⊕ Fin 44) :=
  graphOfRightSets fun y ↦ witnessRightSet (witnessEquiv.symm y)

/-- `eightFortyfourGraph` is a subgraph of `completeBipartiteGraph (Fin 8) (Fin 44)`. -/
theorem eightFortyfourGraph_le :
    eightFortyfourGraph ≤ completeBipartiteGraph (Fin 8) (Fin 44) :=
  graphOfRightSets_le_completeBipartiteGraph _

private lemma mem_leftNeighborFinset_eightFortyfourGraph {x : Fin 8} {y : Fin 44} :
    y ∈ leftNeighborFinset eightFortyfourGraph x ↔ x ∈ witnessRightSet (witnessEquiv.symm y) := by
  rw [mem_leftNeighborFinset, ← mem_rightNeighborFinset, eightFortyfourGraph,
    rightNeighborFinset_graphOfRightSets]

/-- Every left vertex of `eightFortyfourGraph` has degree $9$. -/
theorem card_leftNeighborFinset_eightFortyfourGraph (x : Fin 8) :
    (leftNeighborFinset eightFortyfourGraph x).card = 9 := by
  classical
  have himg : (leftNeighborFinset eightFortyfourGraph x).image witnessEquiv.symm =
      Finset.univ.filter fun z : WitnessIndex ↦ x ∈ witnessRightSet z := by
    ext z
    simp only [mem_image, mem_filter, mem_univ, true_and,
      mem_leftNeighborFinset_eightFortyfourGraph]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy, fun hz ↦
      ⟨witnessEquiv z, by simpa using hz, witnessEquiv.symm_apply_apply z⟩⟩
  rw [← Finset.card_image_of_injective _ witnessEquiv.symm.injective, himg]
  let S₁ : Finset ↥((Finset.univ : Finset (Fin 8)).powersetCard 2) :=
    Finset.univ.filter fun P ↦ x ∈ P.1
  let S₂ : Finset (Fin 8 × Fin 2) := Finset.univ.filter fun xr ↦ xr.1 = x
  have heq : (Finset.univ.filter fun z : WitnessIndex ↦ x ∈ witnessRightSet z) = S₁.disjSum S₂ := by
    ext z
    cases z with
    | inl P => rw [Finset.mem_filter, Finset.mem_disjSum]; simp [S₁, witnessRightSet]
    | inr xr =>
      rw [Finset.mem_filter, Finset.mem_disjSum]; simp [S₂, witnessRightSet, eq_comm]
  have hS₁ : (Finset.univ.erase x).card = S₁.card := by
    refine Finset.card_bij
      (fun x' hx' ↦ ⟨{x, x'}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair (Finset.ne_of_mem_erase hx').symm⟩⟩)
      (fun x' hx' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun a ha b hb hEq ↦ ?_)
      (fun P hP ↦ ?_)
    · have hset : ({x, a} : Finset (Fin 8)) = {x, b} := congrArg Subtype.val hEq
      have ha_mem : a ∈ ({x, b} : Finset (Fin 8)) := hset ▸ (by simp)
      simpa [Finset.ne_of_mem_erase ha] using ha_mem
    · have hxP : x ∈ P.1 := (Finset.mem_filter.mp hP).2
      have hPcard : P.1.card = 2 := (Finset.mem_powersetCard.mp P.2).2
      have hcard1 : (P.1.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxP, hPcard]
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp hcard1
      have hx'ne : x' ≠ x := by
        intro h
        have hmem : x' ∈ P.1.erase x := by rw [hx']; simp
        exact Finset.notMem_erase x P.1 (h ▸ hmem)
      refine ⟨x', Finset.mem_erase.mpr ⟨hx'ne, Finset.mem_univ x'⟩, Subtype.ext ?_⟩
      rw [← Finset.insert_erase hxP, hx']
  have hS₂ : S₂ = ({x} : Finset (Fin 8)) ×ˢ (Finset.univ : Finset (Fin 2)) := by
    ext ⟨a, r⟩
    simp [S₂, eq_comm]
  rw [heq, Finset.card_disjSum, ← hS₁, hS₂, Finset.card_product, Finset.card_singleton,
    Finset.card_erase_of_mem (Finset.mem_univ x)]
  simp

/-- Every two distinct left vertices of `eightFortyfourGraph` share a unique right neighbor. -/
theorem card_inter_leftNeighborFinset_eightFortyfourGraph {x₁ x₂ : Fin 8} (hne : x₁ ≠ x₂) :
    (leftNeighborFinset eightFortyfourGraph x₁ ∩
      leftNeighborFinset eightFortyfourGraph x₂).card = 1 := by
  classical
  let p : Finset (Fin 8) := {x₁, x₂}
  have hp : p ∈ (Finset.univ : Finset (Fin 8)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
  let y₀ : Fin 44 := witnessEquiv (Sum.inl ⟨p, hp⟩)
  have hset : leftNeighborFinset eightFortyfourGraph x₁ ∩
      leftNeighborFinset eightFortyfourGraph x₂ = {y₀} := by
    ext y
    simp only [mem_inter, mem_leftNeighborFinset_eightFortyfourGraph, mem_singleton]
    refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, fun hy ↦ ?_⟩
    · cases hzy : witnessEquiv.symm y with
      | inl P =>
        rw [hzy] at hy₁ hy₂
        have hsub : p ⊆ P.1 := fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha₂
          · exact hy₁
          · rw [Finset.mem_singleton.mp ha₂]; exact hy₂
        have hPcard : P.1.card = 2 := (Finset.mem_powersetCard.mp P.2).2
        have hpcard : p.card = 2 := Finset.card_pair hne
        have hEq : P.1 = p := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        exact witnessEquiv.symm.injective
          ((hzy.trans (congrArg Sum.inl (Subtype.ext hEq))).trans
            (witnessEquiv.symm_apply_apply _).symm)
      | inr xr =>
        rw [hzy] at hy₁ hy₂
        simp [witnessRightSet] at hy₁ hy₂
        exact (hne (hy₁.trans hy₂.symm)).elim
    · subst hy
      simp [y₀, witnessRightSet, p]
  rw [hset, Finset.card_singleton]

/-- Every $6$-element subset of the left part of `eightFortyfourGraph` has neighborhood union of
cardinality $39$ in the $44$-element right part. -/
theorem card_biUnion_leftNeighborFinset_eightFortyfourGraph {A : Finset (Fin 8)}
    (hA : A.card = 6) :
    (A.biUnion (leftNeighborFinset eightFortyfourGraph)).card = 39 := by
  classical
  let D : Finset (Fin 44) :=
    Finset.univ.filter fun y : Fin 44 ↦ Disjoint (rightNeighborFinset eightFortyfourGraph y) A
  have hD_eq : D = Finset.univ \ A.biUnion (leftNeighborFinset eightFortyfourGraph) := by
    ext y; simp [D, Finset.disjoint_right]
  have hadd : D.card + (A.biUnion (leftNeighborFinset eightFortyfourGraph)).card = 44 := by
    rw [hD_eq]
    simpa using Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (A.biUnion (leftNeighborFinset eightFortyfourGraph)))
  have himg : D.image witnessEquiv.symm =
      Finset.univ.filter fun z : WitnessIndex ↦ Disjoint (witnessRightSet z) A := by
    ext z
    simp only [D, mem_image, mem_filter, mem_univ, true_and, eightFortyfourGraph,
      rightNeighborFinset_graphOfRightSets]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy, fun hz ↦
      ⟨witnessEquiv z, by simpa using hz, witnessEquiv.symm_apply_apply z⟩⟩
  let B : Finset (Fin 8) := Finset.univ \ A
  have hBcard : B.card = 2 := by
    have hBadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp only [Finset.card_univ, Fintype.card_fin] at hBadd
    change B.card + A.card = 8 at hBadd
    omega
  have hBmem : B ∈ (Finset.univ : Finset (Fin 8)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBcard⟩
  let S₁ : Finset ↥((Finset.univ : Finset (Fin 8)).powersetCard 2) := {⟨B, hBmem⟩}
  let S₂ : Finset (Fin 8 × Fin 2) := B ×ˢ (Finset.univ : Finset (Fin 2))
  have hfilt_eq : (Finset.univ.filter fun z : WitnessIndex ↦ Disjoint (witnessRightSet z) A) =
      S₁.disjSum S₂ := by
    ext z
    cases z with
    | inl P =>
      rw [Finset.mem_filter, Finset.mem_disjSum]
      have hmemL : (Sum.inl P ∈ (Finset.univ : Finset WitnessIndex) ∧
          Disjoint (witnessRightSet (Sum.inl P)) A) ↔ Disjoint P.1 A := by simp [witnessRightSet]
      have hmemR : ((∃ a ∈ S₁, (Sum.inl a : WitnessIndex) = Sum.inl P) ∨
          ∃ b ∈ S₂, (Sum.inr b : WitnessIndex) = Sum.inl P) ↔ P = ⟨B, hBmem⟩ := by
        simp [S₁, eq_comm]
      rw [hmemL, hmemR]
      refine ⟨fun hdisj ↦ Subtype.ext (Finset.eq_of_subset_of_card_le
        (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj⟩) ?_),
        fun hP ↦ hP ▸ Finset.sdiff_disjoint⟩
      have hPcard : P.1.card = 2 := (Finset.mem_powersetCard.mp P.2).2
      change B.card ≤ P.1.card
      omega
    | inr xr =>
      rw [Finset.mem_filter, Finset.mem_disjSum]
      have hmemL : (Sum.inr xr ∈ (Finset.univ : Finset WitnessIndex) ∧
          Disjoint (witnessRightSet (Sum.inr xr)) A) ↔ xr.1 ∉ A := by simp [witnessRightSet]
      have hmemR : ((∃ a ∈ S₁, (Sum.inl a : WitnessIndex) = Sum.inr xr) ∨
          ∃ b ∈ S₂, (Sum.inr b : WitnessIndex) = Sum.inr xr) ↔ xr.1 ∈ B := by simp [S₂]
      rw [hmemL, hmemR]
      simp [B]
  have hDcard : D.card = 5 := by
    rw [← Finset.card_image_of_injective _ witnessEquiv.symm.injective, himg, hfilt_eq,
      Finset.card_disjSum]
    simp [S₁, S₂, hBcard]
  omega

/-- The complete bipartite graph $K_{8,44}$ is $2$-colorable to $(K_{2,2}, K_{6,6})$. -/
theorem isTwoColorableTo_completeBipartiteGraph_eight_fortyfour :
    IsTwoColorableTo (completeBipartiteGraph (Fin 8) (Fin 44))
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 6) (Fin 6)) := by
  rw [isTwoColorableTo_def]
  refine ⟨eightFortyfourGraph, eightFortyfourGraph_le, ?_, ?_⟩
  · rw [not_k22_isContained_iff_forall_card_inter_le_one eightFortyfourGraph_le]
    intro x₁ x₂ hne
    rw [card_inter_leftNeighborFinset_eightFortyfourGraph hne]
  · rw [← bipartiteCompl_def,
      completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_card_biUnion_add_le]
    rintro ⟨A, hA, hle⟩
    rw [card_biUnion_leftNeighborFinset_eightFortyfourGraph hA, Fintype.card_fin] at hle
    omega

/-- The complete bipartite graph $K_{8,44}$ is not edge-Ramsey for $(K_{2,2}, K_{6,6})$. -/
theorem not_isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfour :
    ¬ (completeBipartiteGraph (Fin 8) (Fin 44)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 6) (Fin 6)) :=
  isTwoColorableTo_iff_not_isEdgeRamsey₂.mp isTwoColorableTo_completeBipartiteGraph_eight_fortyfour

end LowerBound

/-! ### 3. Structural Claims for $K_{8, 45}$ -/

section StructuralClaims

/-- If `|X| = 8`, `|Y| = 45`, `G ≤ K_{X,Y}` is $K_{2,2}$-free, and `maxDegreeLeft G = 11`, then
$K_{6,6} \subseteq \overline{G}$. -/
theorem k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_eq_eleven {X Y : Type*}
    [Fintype X] [Fintype Y] (hX : Fintype.card X = 8) (hY : Fintype.card Y = 45)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    (hΔ : maxDegreeLeft G = 11) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  have hneX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₁, hx₁_eq⟩ := exists_card_leftNeighborFinset_eq_maxDegreeLeft G
  let Y₁ : Finset Y := leftNeighborFinset G x₁
  have hY₁card : Y₁.card = 11 := hx₁_eq.trans hΔ
  let X₁ : Finset X := Finset.univ.erase x₁
  have hX₁card : X₁.card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
  let Y₂ : Finset Y := Finset.univ \ Y₁
  have hY₂card : Y₂.card = 34 := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y₁)
    rw [Finset.card_univ, hY] at hadd
    change Y₂.card + Y₁.card = 45 at hadd
    omega
  by_cases hy : ∃ y ∈ Y₂, (rightNeighborFinset G y ∩ X₁).card ≤ 1
  · obtain ⟨y, hyY₂, hycard⟩ := hy
    have hynotY₁ : y ∉ Y₁ := (Finset.mem_sdiff.mp hyY₂).2
    have hex : ∃ x ∈ X₁, rightNeighborFinset G y ∩ X₁ ⊆ {x} := by
      by_cases h0 : (rightNeighborFinset G y ∩ X₁).card = 0
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X₁.card)
        exact ⟨x, hx, by simp [Finset.card_eq_zero.mp h0]⟩
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
          (by omega : (rightNeighborFinset G y ∩ X₁).card = 1)
        exact ⟨x, (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2, by rw [hx]⟩
    obtain ⟨x, hxX₁, hsubx⟩ := hex
    let A : Finset X := X₁.erase x
    have hAcard : A.card = 6 := by rw [Finset.card_erase_of_mem hxX₁, hX₁card]
    let W : Finset Y := insert y Y₁
    have hWcard : W.card = 12 := by rw [Finset.card_insert_of_notMem hynotY₁, hY₁card]
    have hy_not_bi : y ∉ A.biUnion (leftNeighborFinset G) := by
      intro hymem
      obtain ⟨z, hzA, hzy⟩ := Finset.mem_biUnion.mp hymem
      exact Finset.ne_of_mem_erase hzA (Finset.mem_singleton.mp (hsubx (Finset.mem_inter.mpr
        ⟨mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mpr hzy,
          Finset.mem_of_mem_erase hzA⟩)))
    have hWinter : W ∩ A.biUnion (leftNeighborFinset G) =
        Y₁ ∩ A.biUnion (leftNeighborFinset G) := by
      ext v
      simp only [W, mem_inter, mem_insert]
      refine ⟨fun ⟨hv, hvbi⟩ ↦ ⟨?_, hvbi⟩, fun ⟨hv, hvbi⟩ ↦ ⟨Or.inr hv, hvbi⟩⟩
      rcases hv with rfl | hvY₁
      · exact (hy_not_bi hvbi).elim
      · exact hvY₁
    have hle6 : (W ∩ A.biUnion (leftNeighborFinset G)).card ≤ 6 := by
      rw [hWinter]
      have hx₁notA : x₁ ∉ A := fun h ↦ Finset.notMem_erase x₁ _ (Finset.mem_of_mem_erase h)
      exact (card_inter_biUnion_le_card_of_subset hk A hx₁notA Finset.Subset.rfl).trans hAcard.le
    exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
      (W := W) hAcard (by omega)
  · push Not at hy
    have hsum_ge : 68 ≤ ∑ x ∈ X₁, (leftNeighborFinset G x ∩ Y₂).card := by
      rw [sum_card_leftNeighborFinset_inter_eq_sum_card_rightNeighborFinset_inter]
      calc
        68 = ∑ _y ∈ Y₂, 2 := by simp [hY₂card]
        _ ≤ ∑ y ∈ Y₂, (rightNeighborFinset G y ∩ X₁).card := Finset.sum_le_sum hy
    have hex_ge : ∃ x₂ ∈ X₁, 10 ≤ (leftNeighborFinset G x₂ ∩ Y₂).card := by
      by_contra! hlt
      have hsum_le : ∑ x ∈ X₁, (leftNeighborFinset G x ∩ Y₂).card ≤ 63 := by
        calc
          ∑ x ∈ X₁, (leftNeighborFinset G x ∩ Y₂).card
            ≤ ∑ _x ∈ X₁, 9 := Finset.sum_le_sum fun x hx ↦ Nat.lt_succ_iff.mp (hlt x hx)
          _ = 63 := by simp [hX₁card]
      omega
    obtain ⟨x₂, hx₂X₁, hx₂ge⟩ := hex_ge
    let U : Finset Y := leftNeighborFinset G x₂ ∩ Y₂
    let A : Finset X := X₁.erase x₂
    have hAcard : A.card = 6 := by rw [Finset.card_erase_of_mem hx₂X₁, hX₁card]
    have hdisj : Disjoint Y₁ U := Finset.disjoint_left.mpr fun y hyY₁ hyU ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hyU).2).2 hyY₁
    let W : Finset Y := Y₁ ∪ U
    have hUcard : 10 ≤ U.card := hx₂ge
    have hWcard : 21 ≤ W.card := by
      rw [Finset.card_union_of_disjoint hdisj]
      omega
    have hx₁notA : x₁ ∉ A := fun h ↦ Finset.notMem_erase x₁ _ (Finset.mem_of_mem_erase h)
    have hx₂notA : x₂ ∉ A := Finset.notMem_erase x₂ X₁
    have hY₁inter : (Y₁ ∩ A.biUnion (leftNeighborFinset G)).card ≤ 6 :=
      (card_inter_biUnion_le_card_of_subset hk A hx₁notA Finset.Subset.rfl).trans hAcard.le
    have hUinter : (U ∩ A.biUnion (leftNeighborFinset G)).card ≤ 6 :=
      (card_inter_biUnion_le_card_of_subset hk A hx₂notA Finset.inter_subset_left).trans hAcard.le
    have hWinter : (W ∩ A.biUnion (leftNeighborFinset G)).card ≤ 12 := by
      rw [Finset.union_inter_distrib_right]
      exact (Finset.card_union_le _ _).trans (by omega)
    exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
      (W := W) hAcard (by omega)

/-- If `|X| = 8`, `|Y| = 45`, `G ≤ K_{X,Y}` is $K_{2,2}$-free, and some $5$-element subset
$V \subseteq X$ has neighborhood union of cardinality at most $35$, then
$K_{6,6} \subseteq \overline{G}$. -/
theorem k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (hX : Fintype.card X = 8) (hY : Fintype.card Y = 45)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    (hV : ∃ V : Finset X, V.card = 5 ∧ (V.biUnion (leftNeighborFinset G)).card ≤ 35) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  obtain ⟨V, hVcard, hY'le⟩ := hV
  let Y' : Finset Y := V.biUnion (leftNeighborFinset G)
  let R : Finset Y := Finset.univ \ Y'
  have hRcard : 10 ≤ R.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y')
    rw [Finset.card_univ, hY] at hadd; change R.card + Y'.card = 45 at hadd
    change Y'.card ≤ 35 at hY'le; omega
  let X' : Finset X := Finset.univ \ V
  have hX'card : X'.card = 3 := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V)
    rw [Finset.card_univ, hX] at hadd; change X'.card + V.card = 8 at hadd; omega
  by_cases hex : ∃ x ∈ X', (leftNeighborFinset G x ∩ R).card + 6 ≤ R.card
  · obtain ⟨x, hxX', hxR⟩ := hex
    let A : Finset X := insert x V
    have hAcard : A.card = 6 := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hxX').2 ▸ by omega
    have hRinter : R ∩ A.biUnion (leftNeighborFinset G) = leftNeighborFinset G x ∩ R := by
      ext y; simp only [A, R, Y', Finset.biUnion_insert, mem_inter, mem_union, mem_sdiff]; tauto
    exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
      (W := R) hAcard (by rw [hRinter]; exact hxR)
  · push Not at hex
    have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
    have hbonf := sum_card_le_card_biUnion_add_choose_two X'
      (fun x ↦ leftNeighborFinset G x ∩ R) fun a _ b _ hab ↦
        (Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left
          Finset.inter_subset_left)).trans (hk a b hab)
    have hbiR : (X'.biUnion fun x ↦ leftNeighborFinset G x ∩ R).card ≤ R.card :=
      Finset.card_le_card fun y hy ↦ by
        obtain ⟨_, _, hyR⟩ := Finset.mem_biUnion.mp hy
        exact (Finset.mem_inter.mp hyR).2
    rw [hX'card, (by decide : Nat.choose 3 2 = 3)] at hbonf
    have hsum_ge : 3 * R.card ≤ ∑ x ∈ X', (leftNeighborFinset G x ∩ R).card + 15 :=
      (by simp [hX'card] : 3 * R.card = ∑ _x ∈ X', R.card).trans_le
        ((Finset.sum_le_sum (g := fun x ↦ (leftNeighborFinset G x ∩ R).card + 5) fun x hx ↦ by
          have := hex x hx; omega).trans (by rw [Finset.sum_add_distrib]; simp [hX'card]))
    omega

/-- If `|X| = 8`, `G ≤ K_{X,Y}` is $K_{2,2}$-free, and two left vertices `x, x'` of degree $9$
have disjoint neighborhoods, then $K_{6,6} \subseteq \overline{G}$. -/
theorem k66_bipartiteCompl_of_eight_card_nine_inter_eq_zero {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y] (hX : Fintype.card X = 8)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    {x x' : X} (hx : (leftNeighborFinset G x).card = 9)
    (hx' : (leftNeighborFinset G x').card = 9)
    (hinter : (leftNeighborFinset G x ∩ leftNeighborFinset G x').card = 0) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  have hne : x ≠ x' := by intro h; subst h; simp [hx] at hinter
  let A : Finset X := (Finset.univ.erase x).erase x'
  have hAcard : A.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hX]
  let W : Finset Y := leftNeighborFinset G x ∪ leftNeighborFinset G x'
  have hWcard : W.card = 18 := by
    have huni := Finset.card_union_add_card_inter (leftNeighborFinset G x) (leftNeighborFinset G x')
    change W.card + (leftNeighborFinset G x ∩ leftNeighborFinset G x').card = _ at huni
    omega
  have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  have hxnotA : x ∉ A := fun h ↦ Finset.notMem_erase x _ (Finset.mem_of_mem_erase h)
  have hx'notA : x' ∉ A := Finset.notMem_erase x' _
  have hix : (leftNeighborFinset G x ∩ A.biUnion (leftNeighborFinset G)).card ≤ 6 :=
    (card_inter_biUnion_le_card_of_subset hk A hxnotA Finset.Subset.rfl).trans hAcard.le
  have hix' : (leftNeighborFinset G x' ∩ A.biUnion (leftNeighborFinset G)).card ≤ 6 :=
    (card_inter_biUnion_le_card_of_subset hk A hx'notA Finset.Subset.rfl).trans hAcard.le
  have hWinter : (W ∩ A.biUnion (leftNeighborFinset G)).card ≤ 12 := by
    rw [Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (by omega)
  exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
    (W := W) hAcard (by omega)

private lemma triple_erase_sdiff_card_ge_three {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)) (hX : Fintype.card X = 8)
    {x x' x'' : X} (hxx' : x ≠ x') (hxx'' : x ≠ x'') (hx'x'' : x' ≠ x'')
    (hx : (leftNeighborFinset G x).card = 9) (hx' : (leftNeighborFinset G x').card = 9)
    (hx'' : (leftNeighborFinset G x'').card = 9) {y₁ : Y}
    (hy₁ : y₁ ∈ leftNeighborFinset G x ∩ leftNeighborFinset G x' ∩ leftNeighborFinset G x'') :
    ∀ z ∈ ({x, x', x''} : Finset X),
      3 ≤ ((leftNeighborFinset G z).erase y₁ \
        (((Finset.univ.erase x).erase x').erase x'').biUnion (leftNeighborFinset G)).card := by
  have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  let S : Finset X := ((Finset.univ.erase x).erase x').erase x''
  have hScard : S.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'x''.symm,
      Finset.mem_erase.mpr ⟨hxx''.symm, Finset.mem_univ x''⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.symm, Finset.mem_univ x'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hX]
  have hhelper : ∀ (z : X), (leftNeighborFinset G z).card = 9 → y₁ ∈ leftNeighborFinset G z →
      z ∉ S → 3 ≤ ((leftNeighborFinset G z).erase y₁ \ S.biUnion (leftNeighborFinset G)).card := by
    intro z hzcard hy₁z hznotS
    have hYzcard : ((leftNeighborFinset G z).erase y₁).card = 8 := by
      rw [Finset.card_erase_of_mem hy₁z, hzcard]
    have hadd := Finset.card_sdiff_add_card_inter ((leftNeighborFinset G z).erase y₁)
      (S.biUnion (leftNeighborFinset G))
    have hle5 := (card_inter_biUnion_le_card_of_subset hk S hznotS
      (Finset.erase_subset y₁ (leftNeighborFinset G z))).trans hScard.le
    omega
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact hhelper z hx (Finset.mem_inter.mp (Finset.mem_inter.mp hy₁).1).1
      (fun h ↦ Finset.notMem_erase z _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  · rcases Finset.mem_insert.mp hz' with rfl | hz''
    · exact hhelper z hx' (Finset.mem_inter.mp (Finset.mem_inter.mp hy₁).1).2
        (fun h ↦ Finset.notMem_erase z _ (Finset.mem_of_mem_erase h))
    · rw [Finset.mem_singleton.mp hz'']
      exact hhelper x'' hx'' (Finset.mem_inter.mp hy₁).2 (Finset.notMem_erase x'' _)

/-- If `|X| = 8`, `G ≤ K_{X,Y}` is $K_{2,2}$-free, and three distinct left vertices
`x, x', x''` of degree $9$ share a common neighbor, then $K_{6,6} \subseteq \overline{G}$. -/
theorem k66_bipartiteCompl_of_eight_card_nine_triple_inter_eq_one {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y] (hX : Fintype.card X = 8)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    {x x' x'' : X} (hxx' : x ≠ x') (hxx'' : x ≠ x'') (hx'x'' : x' ≠ x'')
    (hx : (leftNeighborFinset G x).card = 9)
    (hx' : (leftNeighborFinset G x').card = 9)
    (hx'' : (leftNeighborFinset G x'').card = 9)
    (hinter : (leftNeighborFinset G x ∩ leftNeighborFinset G x' ∩
      leftNeighborFinset G x'').card = 1) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp hinter
  have hy₁ : y₁ ∈ leftNeighborFinset G x ∩ leftNeighborFinset G x' ∩ leftNeighborFinset G x'' :=
    hy₁_eq ▸ Finset.mem_singleton_self y₁
  have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  let S : Finset X := ((Finset.univ.erase x).erase x').erase x''
  have hK53 := triple_erase_sdiff_card_ge_three hG hk22 hX hxx' hxx'' hx'x'' hx hx' hx'' hy₁
  let B₁ : Finset Y := (leftNeighborFinset G x).erase y₁ \ S.biUnion (leftNeighborFinset G)
  let B₂ : Finset Y := (leftNeighborFinset G x').erase y₁ \ S.biUnion (leftNeighborFinset G)
  have hB₁ : 3 ≤ B₁.card := hK53 x (by simp)
  have hB₂ : 3 ≤ B₂.card := hK53 x' (by simp)
  have hy₁x : y₁ ∈ leftNeighborFinset G x := (Finset.mem_inter.mp (Finset.mem_inter.mp hy₁).1).1
  have hy₁x' : y₁ ∈ leftNeighborFinset G x' := (Finset.mem_inter.mp (Finset.mem_inter.mp hy₁).1).2
  have hy₁x'' : y₁ ∈ leftNeighborFinset G x'' := (Finset.mem_inter.mp hy₁).2
  have hpair_miss : ∀ {u v : X}, u ≠ v → y₁ ∈ leftNeighborFinset G u → y₁ ∈ leftNeighborFinset G v →
      ∀ y ∈ (leftNeighborFinset G u).erase y₁, y ∉ leftNeighborFinset G v := by
    intro u v huv hyu hyv y hyu' hyv'
    have hne : y ≠ y₁ := Finset.ne_of_mem_erase hyu'
    have hsub : ({y, y₁} : Finset Y) ⊆ leftNeighborFinset G u ∩ leftNeighborFinset G v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hyu', hyv'⟩
      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨hyu, hyv⟩
    have hcard := (Finset.card_le_card hsub).trans (hk u v huv)
    rw [Finset.card_pair hne] at hcard
    omega
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun y hy₁' hy₂' ↦
    hpair_miss hxx' hy₁x hy₁x' y (Finset.mem_sdiff.mp hy₁').1
      (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy₂').1)
  let A : Finset X := (Finset.univ.erase x).erase x'
  have hAcard : A.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx'.symm, Finset.mem_univ x'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hX]
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_union_of_disjoint hdisj]; omega : 6 ≤ (B₁ ∪ B₂).card)
  rw [completeBipartiteGraph_same_isContained_bipartiteCompl_iff]
  refine ⟨A, B, hAcard, hBcard, fun a ha b hb hadj ↦ ?_⟩
  have hbU : b ∈ B₁ ∪ B₂ := hBsub hb
  by_cases hax'' : a = x''
  · subst hax''
    rcases Finset.mem_union.mp hbU with hbB₁ | hbB₂
    · exact hpair_miss hxx'' hy₁x hy₁x'' b (Finset.mem_sdiff.mp hbB₁).1
        (mem_leftNeighborFinset.mpr hadj)
    · exact hpair_miss hx'x'' hy₁x' hy₁x'' b (Finset.mem_sdiff.mp hbB₂).1
        (mem_leftNeighborFinset.mpr hadj)
  · have hmemS : b ∈ S.biUnion (leftNeighborFinset G) :=
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hax'', ha⟩, mem_leftNeighborFinset.mpr hadj⟩
    rcases Finset.mem_union.mp hbU with hbB₁ | hbB₂
    · exact (Finset.mem_sdiff.mp hbB₁).2 hmemS
    · exact (Finset.mem_sdiff.mp hbB₂).2 hmemS

private lemma k66_or_card_biUnion_nine {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (hX : Fintype.card X = 8)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    (S : Finset X) (hS : ∀ x ∈ S, (leftNeighborFinset G x).card = 9) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G ∨
      ((S.biUnion (leftNeighborFinset G)).card + S.card.choose 2 = 9 * S.card ∧
        ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
          (leftNeighborFinset G u ∩ leftNeighborFinset G v ∩ leftNeighborFinset G w).card = 0) := by
  classical
  by_cases hc6 : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      (leftNeighborFinset G u ∩ leftNeighborFinset G v).card = 0
  · obtain ⟨u, hu, v, hv, _, hinter⟩ := hc6
    exact Or.inl (k66_bipartiteCompl_of_eight_card_nine_inter_eq_zero hX hG hk22
      (hS u hu) (hS v hv) hinter)
  · by_cases hc7 : ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        (leftNeighborFinset G u ∩ leftNeighborFinset G v ∩ leftNeighborFinset G w).card = 1
    · obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, hinter⟩ := hc7
      exact Or.inl (k66_bipartiteCompl_of_eight_card_nine_triple_inter_eq_one hX hG hk22
        huv huw hvw (hS u hu) (hS v hv) (hS w hw) hinter)
    · right
      push Not at hc6 hc7
      have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
      have hpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          (leftNeighborFinset G u ∩ leftNeighborFinset G v).card = 1 := fun u hu v hv huv ↦ by
        have := hk u v huv; have := hc6 u hu v hv huv; omega
      have htriple : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
          (leftNeighborFinset G u ∩ leftNeighborFinset G v ∩ leftNeighborFinset G w).card = 0 :=
        fun u hu v hv w hw huv huw hvw ↦ by
          have := (Finset.card_le_card (Finset.inter_subset_left
            (s₂ := leftNeighborFinset G w))).trans (hk u v huv)
          have := hc7 u hu v hv w hw huv huw hvw
          omega
      exact ⟨card_biUnion_add_choose_two_eq S (leftNeighborFinset G) hS hpair htriple, htriple⟩

private lemma card_le_eight_of_not_mem_filter_nine {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} (hΔ : maxDegreeLeft G = 9) {x : X}
    (hx : x ∉ Finset.univ.filter fun z : X ↦ (leftNeighborFinset G z).card = 9) :
    (leftNeighborFinset G x).card ≤ 8 := by
  have hle9 := (card_leftNeighborFinset_le_maxDegreeLeft G x).trans hΔ.le
  have hne9 : (leftNeighborFinset G x).card ≠ 9 := fun h ↦
    hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
  omega

/-- If `|X| = 8`, `|Y| = 45`, `G ≤ K_{X,Y}` is $K_{2,2}$-free, `maxDegreeLeft G = 9`, and
exactly four vertices of `X` have degree $9$, then $K_{6,6} \subseteq \overline{G}$. -/
theorem k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_nine_card_eq_four {X Y : Type*}
    [Fintype X] [Fintype Y] (hX : Fintype.card X = 8) (hY : Fintype.card Y = 45)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    (hΔ : maxDegreeLeft G = 9)
    (hA : (Finset.univ.filter fun x : X ↦ (leftNeighborFinset G x).card = 9).card = 4) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  let A : Finset X := Finset.univ.filter fun x : X ↦ (leftNeighborFinset G x).card = 9
  have hAmem : ∀ x ∈ A, (leftNeighborFinset G x).card = 9 := fun x hx ↦ (Finset.mem_filter.mp hx).2
  rcases k66_or_card_biUnion_nine hX hG hk22 A hAmem with hk66 | ⟨hY'eq, htriple⟩
  · exact hk66
  · have hAcard : A.card = 4 := by convert hA
    have hY'card : (A.biUnion (leftNeighborFinset G)).card = 30 := by
      rw [hAcard, (by decide : Nat.choose 4 2 = 6)] at hY'eq; omega
    let Y' : Finset Y := A.biUnion (leftNeighborFinset G)
    let X' : Finset X := Finset.univ \ A
    have hX'card : X'.card = 4 := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [Finset.card_univ, hX] at hadd; change X'.card + A.card = 8 at hadd; omega
    by_cases h3 : ∃ x ∈ X', 3 ≤ (leftNeighborFinset G x ∩ Y').card
    · obtain ⟨x, hxX', hx3⟩ := h3
      have hxnotA : x ∉ A := (Finset.mem_sdiff.mp hxX').2
      let V : Finset X := insert x A
      have hVcard : V.card = 5 := Finset.card_insert_of_notMem hxnotA ▸ by omega
      have hsdiff_le5 : (leftNeighborFinset G x \ Y').card ≤ 5 := by
        have hadd := Finset.card_sdiff_add_card_inter (leftNeighborFinset G x) Y'
        have hx8 := card_le_eight_of_not_mem_filter_nine hΔ hxnotA
        omega
      have hY'card' : Y'.card = 30 := hY'card
      have hVbi : (V.biUnion (leftNeighborFinset G)).card ≤ 35 := by
        have huni : leftNeighborFinset G x ∪ Y' = Y' ∪ (leftNeighborFinset G x \ Y') := by
          ext y; simp only [mem_union, mem_sdiff]; tauto
        change (V.biUnion (leftNeighborFinset G)).card ≤ 35
        rw [Finset.biUnion_insert]
        change (leftNeighborFinset G x ∪ Y').card ≤ 35
        rw [huni]
        exact (Finset.card_union_le _ _).trans (by omega)
      exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
        hX hY hG hk22 ⟨V, hVcard, hVbi⟩
    · push Not at h3
      let Y'' : Finset Y := Y' \ X'.biUnion (leftNeighborFinset G)
      have hY'card' : Y'.card = 30 := hY'card
      have hY''ge : 22 ≤ Y''.card := by
        have hadd := Finset.card_sdiff_add_card_inter Y' (X'.biUnion (leftNeighborFinset G))
        have hle8 : (Y' ∩ X'.biUnion (leftNeighborFinset G)).card ≤ 8 :=
          (card_inter_biUnion_le_mul X' Y' (leftNeighborFinset G) fun x hx ↦ by
            rw [Finset.inter_comm]; exact Nat.lt_succ_iff.mp (h3 x hx)).trans (by rw [hX'card])
        change Y''.card + (Y' ∩ X'.biUnion (leftNeighborFinset G)).card = Y'.card at hadd; omega
      let P2 : Finset (Finset X) := A.powersetCard 2
      have hP2card : P2.card = 6 := by rw [Finset.card_powersetCard, hAcard]; decide
      have hdegA_le2 : ∀ y ∈ Y'', (rightNeighborFinset G y ∩ A).card ≤ 2 := by
        intro y _
        by_contra! hge3
        obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hge3
        have hpos : 0 < (leftNeighborFinset G u ∩ leftNeighborFinset G v ∩
            leftNeighborFinset G w).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
            ⟨mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mp (Finset.mem_inter.mp hu).1,
              mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mp (Finset.mem_inter.mp hv).1⟩,
            mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mp (Finset.mem_inter.mp hw).1⟩⟩
        rw [htriple u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
          w (Finset.mem_inter.mp hw).2 huv huw hvw] at hpos
        omega
      let S₂ : Finset Y := Y''.filter fun y ↦ (rightNeighborFinset G y ∩ A).card = 2
      have hS₂le : S₂.card ≤ 6 := by
        have hk_right := (not_k22_isContained_iff_forall_card_inter_right_le_one hG).mp hk22
        calc
          S₂.card ≤ P2.card := by
            refine Finset.card_le_card_of_injOn (fun y ↦ rightNeighborFinset G y ∩ A)
              (fun y hy ↦ Finset.mem_powersetCard.mpr
                ⟨Finset.inter_subset_right, (Finset.mem_filter.mp hy).2⟩)
              (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_)
            by_contra hne
            have hcard := (Finset.mem_filter.mp hy₁).2
            have hEq' : rightNeighborFinset G y₁ ∩ A = rightNeighborFinset G y₂ ∩ A := hEq
            have hsub : rightNeighborFinset G y₁ ∩ A ⊆
                rightNeighborFinset G y₁ ∩ rightNeighborFinset G y₂ := fun a ha ↦ by
              have ha2 : a ∈ rightNeighborFinset G y₂ ∩ A := hEq' ▸ ha
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha2).1⟩
            have hle1 := (Finset.card_le_card hsub).trans (hk_right y₁ y₂ hne)
            omega
          _ = 6 := hP2card
      have hsum_eq : ∑ P ∈ P2, (Y'' ∩ P.biUnion (leftNeighborFinset G)).card =
          ∑ y ∈ Y'', (P2.filter fun P ↦ ¬ Disjoint P (rightNeighborFinset G y ∩ A)).card := by
        have hlhs : ∀ P ∈ P2, (Y'' ∩ P.biUnion (leftNeighborFinset G)).card =
            (Y''.filter fun y ↦ ¬ Disjoint P (rightNeighborFinset G y ∩ A)).card := by
          intro P hP
          have hPA : P ⊆ A := (Finset.mem_powersetCard.mp hP).1
          congr 1; ext y
          simp only [mem_inter, mem_filter, mem_biUnion, Finset.not_disjoint_iff]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨x, hxP, hxy⟩ ↦ ⟨x, hxP,
              mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mpr hxy, hPA hxP⟩,
              fun ⟨x, hxP, hxR⟩ ↦ ⟨x, hxP,
                mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mp hxR.1⟩⟩
        rw [Finset.sum_congr rfl hlhs]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
      have hpoint : ∀ y ∈ Y'',
          (P2.filter fun P ↦ ¬ Disjoint P (rightNeighborFinset G y ∩ A)).card ≤
            3 + (if y ∈ S₂ then 3 else 0) := by
        intro y hy
        have hle2 := hdegA_le2 y hy
        have hge1 : 1 ≤ (rightNeighborFinset G y ∩ A).card := by
          obtain ⟨u, huA, huy⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hy).1
          exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
            ⟨mem_rightNeighborFinset_iff_mem_leftNeighborFinset.mpr huy, huA⟩⟩
        by_cases hy2 : (rightNeighborFinset G y ∩ A).card = 2
        · have hyS₂ : y ∈ S₂ := Finset.mem_filter.mpr ⟨hy, hy2⟩
          simp only [hyS₂, ↓reduceIte]
          exact (Finset.card_filter_le _ _).trans hP2card.le
        · have hy1 : (rightNeighborFinset G y ∩ A).card = 1 := by omega
          have hynotS₂ : y ∉ S₂ := fun h ↦ hy2 (Finset.mem_filter.mp h).2
          simp only [hynotS₂, ↓reduceIte, add_zero]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hy1
          have huA : u ∈ A := (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
          calc
            (P2.filter fun P ↦ ¬ Disjoint P (rightNeighborFinset G y ∩ A)).card
              ≤ ((A.erase u).powersetCard 1).card := by
                refine Finset.card_le_card_of_injOn (fun P ↦ P.erase u)
                  (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ hEq ↦ ?_)
                · obtain ⟨hPP2, hnotd⟩ := Finset.mem_filter.mp hP
                  obtain ⟨hPA, hPcard⟩ := Finset.mem_powersetCard.mp hPP2
                  rw [hu_eq, Finset.disjoint_singleton_right, not_not] at hnotd
                  exact Finset.mem_powersetCard.mpr
                    ⟨Finset.erase_subset_erase u hPA,
                      by rw [Finset.card_erase_of_mem hnotd, hPcard]⟩
                · have hu₁ : u ∈ P₁ := by
                    have hnotd := (Finset.mem_filter.mp hP₁).2
                    rwa [hu_eq, Finset.disjoint_singleton_right, not_not] at hnotd
                  have hu₂ : u ∈ P₂ := by
                    have hnotd := (Finset.mem_filter.mp hP₂).2
                    rwa [hu_eq, Finset.disjoint_singleton_right, not_not] at hnotd
                  have hEq' : P₁.erase u = P₂.erase u := hEq
                  rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, hEq']
            _ = 3 := by
                rw [Finset.card_powersetCard, Finset.card_erase_of_mem huA, hAcard]; decide
      have hsum_le : ∑ P ∈ P2, (Y'' ∩ P.biUnion (leftNeighborFinset G)).card ≤
          3 * Y''.card + 18 := by
        rw [hsum_eq]
        calc
          ∑ y ∈ Y'', (P2.filter fun P ↦ ¬ Disjoint P (rightNeighborFinset G y ∩ A)).card
            ≤ ∑ y ∈ Y'', (3 + if y ∈ S₂ then 3 else 0) := Finset.sum_le_sum hpoint
          _ = 3 * Y''.card + 3 * S₂.card := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
            simp [S₂, Nat.mul_comm]
          _ ≤ 3 * Y''.card + 18 := by omega
      have hexP : ∃ P ∈ P2, (Y'' ∩ P.biUnion (leftNeighborFinset G)).card + 6 ≤ Y''.card := by
        by_contra! hgt
        have hsum_ge : 6 * (Y''.card - 5) ≤
            ∑ P ∈ P2, (Y'' ∩ P.biUnion (leftNeighborFinset G)).card :=
          (by simp [hP2card] : 6 * (Y''.card - 5) = ∑ _P ∈ P2, (Y''.card - 5)).trans_le
            (Finset.sum_le_sum fun P hP ↦ by have := hgt P hP; omega)
        omega
      obtain ⟨P, hPP2, hPinter⟩ := hexP
      obtain ⟨hPA, hPcard⟩ := Finset.mem_powersetCard.mp hPP2
      let Q : Finset X := X' ∪ P
      have hQcard : Q.card = 6 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxX' hxP ↦
          (Finset.mem_sdiff.mp hxX').2 (hPA hxP)), hX'card, hPcard]
      have hQinter : Y'' ∩ Q.biUnion (leftNeighborFinset G) =
          Y'' ∩ P.biUnion (leftNeighborFinset G) := by
        change Y'' ∩ (X' ∪ P).biUnion (leftNeighborFinset G) =
          Y'' ∩ P.biUnion (leftNeighborFinset G)
        rw [Finset.union_biUnion]
        ext y; simp only [mem_inter, mem_union]
        refine ⟨fun ⟨hyY'', hyunion⟩ ↦ ⟨hyY'', ?_⟩, fun ⟨hyY'', hyP⟩ ↦ ⟨hyY'', Or.inr hyP⟩⟩
        rcases hyunion with hyX' | hyP
        · exact ((Finset.mem_sdiff.mp hyY'').2 hyX').elim
        · exact hyP
      exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
        (W := Y'') hQcard (by rw [hQinter]; exact hPinter)

/-- If `|X| = 8`, `|Y| = 45`, `G ≤ K_{X,Y}` is $K_{2,2}$-free, `maxDegreeLeft G = 9`, and
exactly three vertices of `X` have degree $9$, then $K_{6,6} \subseteq \overline{G}$. -/
theorem k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_nine_card_eq_three {X Y : Type*}
    [Fintype X] [Fintype Y] (hX : Fintype.card X = 8) (hY : Fintype.card Y = 45)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    (hΔ : maxDegreeLeft G = 9)
    (hA : (Finset.univ.filter fun x : X ↦ (leftNeighborFinset G x).card = 9).card = 3) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  let A : Finset X := Finset.univ.filter fun x : X ↦ (leftNeighborFinset G x).card = 9
  have hAmem : ∀ x ∈ A, (leftNeighborFinset G x).card = 9 := fun x hx ↦ (Finset.mem_filter.mp hx).2
  rcases k66_or_card_biUnion_nine hX hG hk22 A hAmem with hk66 | ⟨hY'eq, _⟩
  · exact hk66
  · have hAcard : A.card = 3 := by convert hA
    have hY'card : (A.biUnion (leftNeighborFinset G)).card = 24 := by
      rw [hAcard, (by decide : Nat.choose 3 2 = 3)] at hY'eq; omega
    let Y' : Finset Y := A.biUnion (leftNeighborFinset G)
    let X₀ : Finset X := Finset.univ \ A
    have hX₀card : X₀.card = 5 := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [Finset.card_univ, hX] at hadd; change X₀.card + A.card = 8 at hadd; omega
    by_cases h2 : ∃ x₄ ∈ X₀, 2 ≤ (leftNeighborFinset G x₄ ∩ Y').card
    · obtain ⟨x₄, hx₄X₀, hx₄ge2⟩ := h2
      have hx₄notA : x₄ ∉ A := (Finset.mem_sdiff.mp hx₄X₀).2
      let A₄ : Finset X := insert x₄ A
      have hA₄card : A₄.card = 4 := Finset.card_insert_of_notMem hx₄notA ▸ by omega
      let U : Finset Y := A₄.biUnion (leftNeighborFinset G)
      have hY'card' : Y'.card = 24 := hY'card
      have hUle30 : U.card ≤ 30 := by
        have hsdiff : (leftNeighborFinset G x₄ \ Y').card ≤ 6 := by
          have hadd := Finset.card_sdiff_add_card_inter (leftNeighborFinset G x₄) Y'
          have hx₈ := card_le_eight_of_not_mem_filter_nine hΔ hx₄notA
          omega
        have huni : leftNeighborFinset G x₄ ∪ Y' = Y' ∪ (leftNeighborFinset G x₄ \ Y') := by
          ext y; simp only [mem_union, mem_sdiff]; tauto
        change (A₄.biUnion (leftNeighborFinset G)).card ≤ 30
        rw [Finset.biUnion_insert]
        change (leftNeighborFinset G x₄ ∪ Y').card ≤ 30
        rw [huni]
        exact (Finset.card_union_le _ _).trans (by omega)
      let X' : Finset X := Finset.univ \ A₄
      have hX'card : X'.card = 4 := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₄)
        rw [Finset.card_univ, hX] at hadd; change X'.card + A₄.card = 8 at hadd; omega
      by_cases hUle27 : U.card ≤ 27
      · obtain ⟨x, hxX'⟩ := Finset.card_pos.mp (by omega : 0 < X'.card)
        have hxnotA₄ : x ∉ A₄ := (Finset.mem_sdiff.mp hxX').2
        let V : Finset X := insert x A₄
        have hVcard : V.card = 5 := Finset.card_insert_of_notMem hxnotA₄ ▸ by omega
        have hVbi : (V.biUnion (leftNeighborFinset G)).card ≤ 35 := by
          change ((insert x A₄).biUnion (leftNeighborFinset G)).card ≤ 35
          rw [Finset.biUnion_insert]
          change (leftNeighborFinset G x ∪ U).card ≤ 35
          exact (Finset.card_union_le _ _).trans (by
            have := card_le_eight_of_not_mem_filter_nine hΔ
              (fun h ↦ hxnotA₄ (Finset.mem_insert_of_mem h))
            omega)
        exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
          hX hY hG hk22 ⟨V, hVcard, hVbi⟩
      · let R : Finset Y := Finset.univ \ U
        have hRle17 : R.card ≤ 17 := by
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
          rw [Finset.card_univ, hY] at hadd; change R.card + U.card = 45 at hadd; omega
        by_cases hex5 : ∃ x ∈ X', (leftNeighborFinset G x ∩ R).card ≤ 5
        · obtain ⟨x, hxX', hx5⟩ := hex5
          let V : Finset X := insert x A₄
          have hVcard : V.card = 5 :=
            Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hxX').2 ▸ by omega
          have hVbi : (V.biUnion (leftNeighborFinset G)).card ≤ 35 := by
            have huni : leftNeighborFinset G x ∪ U = U ∪ (leftNeighborFinset G x ∩ R) := by
              ext y; simp only [R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
            change (V.biUnion (leftNeighborFinset G)).card ≤ 35
            rw [Finset.biUnion_insert]
            change (leftNeighborFinset G x ∪ U).card ≤ 35
            rw [huni]
            exact (Finset.card_union_le _ _).trans (by omega)
          exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
            hX hY hG hk22 ⟨V, hVcard, hVbi⟩
        · push Not at hex5
          exfalso
          have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
          have hbonf := sum_card_le_card_biUnion_add_choose_two X'
            (fun x ↦ leftNeighborFinset G x ∩ R) fun a _ b _ hab ↦
              (Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left
                Finset.inter_subset_left)).trans (hk a b hab)
          have hbiR : (X'.biUnion fun x ↦ leftNeighborFinset G x ∩ R).card ≤ R.card :=
            Finset.card_le_card fun y hy ↦ by
              obtain ⟨_, _, hyR⟩ := Finset.mem_biUnion.mp hy
              exact (Finset.mem_inter.mp hyR).2
          rw [hX'card, (by decide : Nat.choose 4 2 = 6)] at hbonf
          have hsum_ge : 24 ≤ ∑ x ∈ X', (leftNeighborFinset G x ∩ R).card :=
            (by simp [hX'card] : 24 = ∑ _x ∈ X', 6).trans_le (Finset.sum_le_sum hex5)
          omega
    · push Not at h2
      let Y'' : Finset Y := Y' \ X₀.biUnion (leftNeighborFinset G)
      have hY'card' : Y'.card = 24 := hY'card
      have hY''ge : 19 ≤ Y''.card := by
        have hadd := Finset.card_sdiff_add_card_inter Y' (X₀.biUnion (leftNeighborFinset G))
        have hle5 : (Y' ∩ X₀.biUnion (leftNeighborFinset G)).card ≤ 5 :=
          (card_inter_biUnion_le_mul X₀ Y' (leftNeighborFinset G) fun x hx ↦ by
            rw [Finset.inter_comm]
            exact Nat.lt_succ_iff.mp (h2 x hx)).trans (by rw [hX₀card, mul_one])
        change Y''.card + (Y' ∩ X₀.biUnion (leftNeighborFinset G)).card = Y'.card at hadd; omega
      obtain ⟨x₁, hx₁A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      let Q : Finset X := insert x₁ X₀
      have hQcard : Q.card = 6 := by
        have hadd := Finset.card_insert_of_notMem (s := X₀)
          (fun h ↦ (Finset.mem_sdiff.mp h).2 hx₁A)
        change Q.card = X₀.card + 1 at hadd
        omega
      have hQinter : Y'' ∩ Q.biUnion (leftNeighborFinset G) =
          Y'' ∩ leftNeighborFinset G x₁ := by
        ext y
        simp only [Q, Finset.biUnion_insert, mem_inter, mem_union]
        refine ⟨fun ⟨hyY'', hyQ⟩ ↦ ⟨hyY'', ?_⟩, fun ⟨hyY'', hyx₁⟩ ↦ ⟨hyY'', Or.inl hyx₁⟩⟩
        rcases hyQ with hyx₁ | hyX₀
        · exact hyx₁
        · exact ((Finset.mem_sdiff.mp hyY'').2 hyX₀).elim
      have hle9 : (Y'' ∩ Q.biUnion (leftNeighborFinset G)).card ≤ 9 := by
        rw [hQinter]
        exact (Finset.card_le_card Finset.inter_subset_right).trans (hAmem x₁ hx₁A).le
      exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
        (W := Y'') hQcard (by omega)

/-- If `|X| = 8`, `G ≤ K_{X,Y}` is $K_{2,2}$-free, `x ≠ x₁`, `|N_G(x₁)| = 10`,
`|N_G(x) \ N_G(x₁)| = 7`, and either some vertex of `X \ {x₁, x}` misses `N_G(x) \ N_G(x₁)` or
two distinct vertices of `X \ {x₁, x}` share a neighbor in `N_G(x) \ N_G(x₁)`, then
$K_{6,6} \subseteq \overline{G}$. -/
theorem k66_bipartiteCompl_of_eight_card_ten_sdiff_seven {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hX : Fintype.card X = 8)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    {x₁ x : X} (hxne : x ≠ x₁)
    (hx₁ : (leftNeighborFinset G x₁).card = 10)
    (hx : (leftNeighborFinset G x \ leftNeighborFinset G x₁).card = 7)
    (hcase :
      (∃ x' ∈ (Finset.univ.erase x₁).erase x,
        (leftNeighborFinset G x' ∩ (leftNeighborFinset G x \ leftNeighborFinset G x₁)).card = 0) ∨
      (∃ x' ∈ (Finset.univ.erase x₁).erase x,
        ∃ x'' ∈ ((Finset.univ.erase x₁).erase x).erase x',
          (leftNeighborFinset G x' ∩ leftNeighborFinset G x'' ∩
            (leftNeighborFinset G x \ leftNeighborFinset G x₁)).card = 1)) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  let Y₁ : Finset Y := leftNeighborFinset G x₁
  have hY₁card : Y₁.card = 10 := hx₁
  let Y' : Finset Y := leftNeighborFinset G x \ Y₁
  have hY'card : Y'.card = 7 := hx
  let S : Finset X := (Finset.univ.erase x₁).erase x
  have hScard : S.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
  let W : Finset Y := Y₁ ∪ Y'
  have hWcard : W.card = 17 := by
    rw [Finset.card_union_of_disjoint Finset.sdiff_disjoint.symm]
    change Y₁.card + Y'.card = 17; omega
  have hx₁notS : x₁ ∉ S := fun h ↦ Finset.notMem_erase x₁ _ (Finset.mem_of_mem_erase h)
  have hY₁inter : (Y₁ ∩ S.biUnion (leftNeighborFinset G)).card ≤ 6 :=
    (card_inter_biUnion_le_card_of_subset hk S hx₁notS Finset.Subset.rfl).trans hScard.le
  have hY'inter : (Y' ∩ S.biUnion (leftNeighborFinset G)).card ≤ 5 := by
    rcases hcase with ⟨x', hx'S, hx'0⟩ | ⟨x', hx'S, x'', hx''S, hx'x''1⟩
    · let S' : Finset X := S.erase x'
      have hS'card : S'.card = 5 := by rw [Finset.card_erase_of_mem hx'S, hScard]
      have hxnotS' : x ∉ S' := fun h ↦ Finset.notMem_erase x _ (Finset.mem_of_mem_erase h)
      have hinter_eq : Y' ∩ S.biUnion (leftNeighborFinset G) =
          Y' ∩ S'.biUnion (leftNeighborFinset G) := by
        ext y
        simp only [S', mem_inter, mem_biUnion]
        refine ⟨fun ⟨hyY', ⟨z, hzS, hzy⟩⟩ ↦ ⟨hyY', ?_⟩,
          fun ⟨hyY', ⟨z, hzS', hzy⟩⟩ ↦ ⟨hyY', z, Finset.mem_of_mem_erase hzS', hzy⟩⟩
        by_cases hzx' : z = x'
        · subst hzx'
          have hmem : y ∈ leftNeighborFinset G z ∩ Y' := Finset.mem_inter.mpr ⟨hzy, hyY'⟩
          rw [Finset.card_eq_zero.mp hx'0] at hmem
          exact (Finset.notMem_empty y hmem).elim
        · exact ⟨z, Finset.mem_erase.mpr ⟨hzx', hzS⟩, hzy⟩
      rw [hinter_eq]
      exact (card_inter_biUnion_le_card_of_subset hk S' hxnotS'
        Finset.sdiff_subset).trans hS'card.le
    · let S'' : Finset X := (S.erase x').erase x''
      have hS''card : S''.card = 4 := by
        rw [Finset.card_erase_of_mem hx''S, Finset.card_erase_of_mem hx'S, hScard]
      have hS_eq : insert x' (insert x'' S'') = S := by
        dsimp only [S'']
        rw [Finset.insert_erase hx''S, Finset.insert_erase hx'S]
      have hbi_eq : S.biUnion (leftNeighborFinset G) =
          (leftNeighborFinset G x' ∪ leftNeighborFinset G x'') ∪
            S''.biUnion (leftNeighborFinset G) := by
        rw [← hS_eq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
      have hpair_le1 : (Y' ∩ (leftNeighborFinset G x' ∪ leftNeighborFinset G x'')).card ≤ 1 := by
        have hdisj_eq : Y' ∩ (leftNeighborFinset G x' ∪ leftNeighborFinset G x'') =
            (leftNeighborFinset G x' ∩ Y') ∪ (leftNeighborFinset G x'' ∩ Y') := by
          ext y; simp only [mem_inter, mem_union]; tauto
        rw [hdisj_eq]
        have huni := Finset.card_union_add_card_inter
          (leftNeighborFinset G x' ∩ Y') (leftNeighborFinset G x'' ∩ Y')
        have hY'sub : Y' ⊆ leftNeighborFinset G x := Finset.sdiff_subset
        have hx'le1 := (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl
          hY'sub)).trans (hk x' x (Finset.ne_of_mem_erase hx'S))
        have hx''le1 := (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl
          hY'sub)).trans (hk x'' x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx''S)))
        have hinter_eq : (leftNeighborFinset G x' ∩ Y') ∩ (leftNeighborFinset G x'' ∩ Y') =
            leftNeighborFinset G x' ∩ leftNeighborFinset G x'' ∩ Y' := by
          ext y; simp only [mem_inter]; tauto
        rw [hinter_eq, hx'x''1] at huni
        omega
      have hxnotS'' : x ∉ S'' := fun h ↦
        Finset.notMem_erase x _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hS''_le4 : (Y' ∩ S''.biUnion (leftNeighborFinset G)).card ≤ 4 :=
        (card_inter_biUnion_le_card_of_subset hk S'' hxnotS'' Finset.sdiff_subset).trans hS''card.le
      rw [hbi_eq, Finset.inter_union_distrib_left]
      exact (Finset.card_union_le _ _).trans (by omega)
  have hWinter : (W ∩ S.biUnion (leftNeighborFinset G)).card ≤ 11 := by
    rw [Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (by omega)
  exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
    (W := W) hScard (by omega)

private lemma k66_bipartiteCompl_of_eight_card_ten_sdiff_ge_eight {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (hX : Fintype.card X = 8)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    {x₁ x₂ : X} (hx₂ne : x₂ ≠ x₁)
    (hx₁ : (leftNeighborFinset G x₁).card = 10)
    (hx₂ge : 8 ≤ (leftNeighborFinset G x₂ \ leftNeighborFinset G x₁).card) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  let Y₁ : Finset Y := leftNeighborFinset G x₁
  have hY₁card : Y₁.card = 10 := hx₁
  let Y₂ : Finset Y := leftNeighborFinset G x₂ \ Y₁
  have hY₂ge : 8 ≤ Y₂.card := hx₂ge
  let S : Finset X := (Finset.univ.erase x₁).erase x₂
  have hScard : S.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₂ne, Finset.mem_univ x₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
  let W : Finset Y := Y₁ ∪ Y₂
  have hWge18 : 18 ≤ W.card := by
    rw [Finset.card_union_of_disjoint Finset.sdiff_disjoint.symm]
    change 18 ≤ Y₁.card + Y₂.card; omega
  have hx₁notS : x₁ ∉ S := fun h ↦ Finset.notMem_erase x₁ _ (Finset.mem_of_mem_erase h)
  have hx₂notS : x₂ ∉ S := Finset.notMem_erase x₂ _
  have hY₁inter : (Y₁ ∩ S.biUnion (leftNeighborFinset G)).card ≤ 6 :=
    (card_inter_biUnion_le_card_of_subset hk S hx₁notS Finset.Subset.rfl).trans hScard.le
  have hY₂inter : (Y₂ ∩ S.biUnion (leftNeighborFinset G)).card ≤ 6 :=
    (card_inter_biUnion_le_card_of_subset hk S hx₂notS Finset.sdiff_subset).trans hScard.le
  have hWinter : (W ∩ S.biUnion (leftNeighborFinset G)).card ≤ 12 := by
    rw [Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (by omega)
  exact completeBipartiteGraph_same_isContained_bipartiteCompl_of_card_inter_add_le
    (W := W) hScard (by omega)

/-- If `|X| = 8`, `|Y| = 45`, `G ≤ K_{X,Y}` is $K_{2,2}$-free, `maxDegreeLeft G = 10`, vertex
`x₁` has degree $10$, and at least one vertex `x ≠ x₁` satisfies `|N_G(x) \ N_G(x₁)| = 7`, then
$K_{6,6} \subseteq \overline{G}$. -/
theorem k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_ten_card_seven_ne_zero {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hX : Fintype.card X = 8) (hY : Fintype.card Y = 45)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G))
    (hΔ : maxDegreeLeft G = 10)
    {x₁ : X} (hx₁ : (leftNeighborFinset G x₁).card = 10)
    (hM : ((Finset.univ.erase x₁).filter fun x ↦
      (leftNeighborFinset G x \ leftNeighborFinset G x₁).card = 7).card ≠ 0) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  have hk := (not_k22_isContained_iff_forall_card_inter_le_one hG).mp hk22
  let Y₁ : Finset Y := leftNeighborFinset G x₁
  have hY₁card : Y₁.card = 10 := hx₁
  let M : Finset X := (Finset.univ.erase x₁).filter fun x ↦ (leftNeighborFinset G x \ Y₁).card = 7
  have hMcard_ne : M.card ≠ 0 := hM
  have hX₁card : (Finset.univ.erase x₁).card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]
  by_cases h8 : ∃ x₂ ∈ Finset.univ.erase x₁, 8 ≤ (leftNeighborFinset G x₂ \ Y₁).card
  · obtain ⟨x₂, hx₂, hx₂ge⟩ := h8
    have hx₂le10 : (leftNeighborFinset G x₂ \ Y₁).card ≤ 10 :=
      (Finset.card_le_card Finset.sdiff_subset).trans
        ((card_leftNeighborFinset_le_maxDegreeLeft G x₂).trans hΔ.le)
    have hcases : (leftNeighborFinset G x₂ \ Y₁).card = 8 ∨
        (leftNeighborFinset G x₂ \ Y₁).card = 9 ∨
        (leftNeighborFinset G x₂ \ Y₁).card = 10 := by omega
    clear hx₂ge
    dsimp only [Y₁] at hcases
    rcases hcases with hk8 | hk9 | hk10 <;>
      exact k66_bipartiteCompl_of_eight_card_ten_sdiff_ge_eight hX hG hk22
        (Finset.ne_of_mem_erase hx₂) hx₁ (by omega)
  · push Not at h8
    let N' : X → Finset Y := fun x ↦ leftNeighborFinset G x \ Y₁
    have hMsub : M ⊆ Finset.univ.erase x₁ := Finset.filter_subset _ _
    let R : Finset X := Finset.univ.erase x₁ \ M
    have hRle6 : ∀ x ∈ R, (N' x).card ≤ 6 := fun x hxR ↦ by
      have hxX₁ : x ∈ Finset.univ.erase x₁ := (Finset.mem_sdiff.mp hxR).1
      have hlt8 : (N' x).card < 8 := h8 x hxX₁
      have hne7 : (N' x).card ≠ 7 := fun h ↦
        (Finset.mem_sdiff.mp hxR).2 (Finset.mem_filter.mpr ⟨hxX₁, h⟩)
      omega
    have hM7 : ∀ x ∈ M, (N' x).card = 7 := fun x hxM ↦ (Finset.mem_filter.mp hxM).2
    by_cases hMle2 : M.card ≤ 2
    · obtain ⟨x₂, hx₂M⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hMcard_ne)
      have hRcard : 5 ≤ R.card := by
        have hadd := Finset.card_sdiff_add_card_eq_card hMsub
        change R.card + M.card = (Finset.univ.erase x₁).card at hadd
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ R.card)
      have hx₁notT : x₁ ∉ insert x₂ T := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hx₁T
        · exact Finset.ne_of_mem_erase (hMsub hx₂M) rfl
        · exact Finset.ne_of_mem_erase (Finset.mem_sdiff.mp (hTsub hx₁T)).1 rfl
      have hx₂notT : x₂ ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTsub h)).2 hx₂M
      let V : Finset X := insert x₁ (insert x₂ T)
      have hVcard : V.card = 5 := by
        rw [Finset.card_insert_of_notMem hx₁notT, Finset.card_insert_of_notMem hx₂notT, hTcard]
      have hVbi : (V.biUnion (leftNeighborFinset G)).card ≤ 35 := by
        change ((insert x₁ (insert x₂ T)).biUnion (leftNeighborFinset G)).card ≤ 35
        rw [biUnion_insert_sdiff (leftNeighborFinset G) x₁ (insert x₂ T), Finset.biUnion_insert]
        have hTle : (T.biUnion N').card ≤ 18 :=
          (card_biUnion_le_sum_card T N' fun t ht ↦ hRle6 t (hTsub ht)).trans (by rw [hTcard])
        have hx₂7 := hM7 x₂ hx₂M
        exact (Finset.card_union_le _ _).trans (by
          have := Finset.card_union_le (N' x₂) (T.biUnion N')
          change Y₁.card + (N' x₂ ∪ T.biUnion N').card ≤ 35
          omega)
      exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
        hX hY hG hk22 ⟨V, hVcard, hVbi⟩
    · by_cases hc10_0 : ∃ x ∈ M, ∃ x' ∈ (Finset.univ.erase x₁).erase x,
          (leftNeighborFinset G x' ∩ N' x).card = 0
      · obtain ⟨x, hxM, x', hx', hx'0⟩ := hc10_0
        exact k66_bipartiteCompl_of_eight_card_ten_sdiff_seven hX hG hk22
          (Finset.ne_of_mem_erase (hMsub hxM)) hx₁ (hM7 x hxM) (Or.inl ⟨x', hx', hx'0⟩)
      · by_cases hc10_1 : ∃ x ∈ M, ∃ x' ∈ (Finset.univ.erase x₁).erase x,
            ∃ x'' ∈ ((Finset.univ.erase x₁).erase x).erase x',
              (leftNeighborFinset G x' ∩ leftNeighborFinset G x'' ∩ N' x).card = 1
        · obtain ⟨x, hxM, x', hx', x'', hx'', hx'x''1⟩ := hc10_1
          exact k66_bipartiteCompl_of_eight_card_ten_sdiff_seven hX hG hk22
            (Finset.ne_of_mem_erase (hMsub hxM)) hx₁ (hM7 x hxM)
            (Or.inr ⟨x', hx', x'', hx'', hx'x''1⟩)
        · push Not at hc10_0 hc10_1
          have hpair : ∀ x ∈ M, ∀ x' ∈ M, x ≠ x' → (N' x ∩ N' x').card = 1 := by
            intro x hxM x' hx'M hne
            have hinter_eq : N' x ∩ N' x' = leftNeighborFinset G x' ∩ N' x := by
              ext y; simp only [N', mem_inter, mem_sdiff]; tauto
            have hle1 : (N' x ∩ N' x').card ≤ 1 := (Finset.card_le_card
              (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)).trans
                (hk x x' hne)
            have hne0 := hc10_0 x hxM x' (Finset.mem_erase.mpr ⟨hne.symm, hMsub hx'M⟩)
            rw [hinter_eq] at hle1 ⊢; omega
          have htriple : ∀ x ∈ M, ∀ x' ∈ M, ∀ x'' ∈ M,
              x ≠ x' → x ≠ x'' → x' ≠ x'' → (N' x ∩ N' x' ∩ N' x'').card = 0 := by
            intro x hxM x' hx'M x'' hx''M hxx' hxx'' hx'x''
            have hinter_eq : N' x ∩ N' x' ∩ N' x'' =
                leftNeighborFinset G x' ∩ leftNeighborFinset G x'' ∩ N' x := by
              ext y; simp only [N', mem_inter, mem_sdiff]; tauto
            have hle1 : (N' x ∩ N' x' ∩ N' x'').card ≤ 1 := (Finset.card_le_card
              (Finset.inter_subset_left.trans (Finset.inter_subset_inter
                Finset.sdiff_subset Finset.sdiff_subset))).trans (hk x x' hxx')
            have hne1 := hc10_1 x hxM x' (Finset.mem_erase.mpr ⟨hxx'.symm, hMsub hx'M⟩) x''
              (Finset.mem_erase.mpr ⟨hx'x''.symm, Finset.mem_erase.mpr ⟨hxx''.symm, hMsub hx''M⟩⟩)
            rw [hinter_eq] at hle1 ⊢; omega
          by_cases hM3 : M.card = 3
          · have hRcard : R.card = 4 := by
              have hadd := Finset.card_sdiff_add_card_eq_card hMsub
              change R.card + M.card = (Finset.univ.erase x₁).card at hadd; omega
            obtain ⟨z, hzR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
            have hznotM : z ∉ M := (Finset.mem_sdiff.mp hzR).2
            have hx₁notins : x₁ ∉ insert z M := fun h ↦ by
              rcases Finset.mem_insert.mp h with rfl | hx₁M
              · exact Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hzR).1 rfl
              · exact Finset.ne_of_mem_erase (hMsub hx₁M) rfl
            let V : Finset X := insert x₁ (insert z M)
            have hVcard : V.card = 5 := by
              rw [Finset.card_insert_of_notMem hx₁notins, Finset.card_insert_of_notMem hznotM, hM3]
            have hMeq := card_biUnion_add_choose_two_eq M N' hM7 hpair htriple
            rw [hM3, (by decide : Nat.choose 3 2 = 3)] at hMeq
            have hVbi : (V.biUnion (leftNeighborFinset G)).card ≤ 35 := by
              change ((insert x₁ (insert z M)).biUnion (leftNeighborFinset G)).card ≤ 35
              rw [biUnion_insert_sdiff (leftNeighborFinset G) x₁ (insert z M),
                Finset.biUnion_insert]
              exact (Finset.card_union_le _ _).trans (by
                have := Finset.card_union_le (N' z) (M.biUnion N')
                have := hRle6 z hzR
                change Y₁.card + (N' z ∪ M.biUnion N').card ≤ 35; omega)
            exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
              hX hY hG hk22 ⟨V, hVcard, hVbi⟩
          · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ M.card)
            let V : Finset X := insert x₁ S
            have hVcard : V.card = 5 := Finset.card_insert_of_notMem
              (fun h ↦ Finset.ne_of_mem_erase (hMsub (hSsub h)) rfl) ▸ by omega
            have hSeq := card_biUnion_add_choose_two_eq S N' (fun x hx ↦ hM7 x (hSsub hx))
              (fun x hx x' hx' hne ↦ hpair x (hSsub hx) x' (hSsub hx') hne)
              (fun x hx x' hx' x'' hx'' h₁ h₂ h₃ ↦
                htriple x (hSsub hx) x' (hSsub hx') x'' (hSsub hx'') h₁ h₂ h₃)
            rw [hScard, (by decide : Nat.choose 4 2 = 6)] at hSeq
            have hVbi : (V.biUnion (leftNeighborFinset G)).card ≤ 35 := by
              change ((insert x₁ S).biUnion (leftNeighborFinset G)).card ≤ 35
              rw [biUnion_insert_sdiff (leftNeighborFinset G) x₁ S]
              exact (Finset.card_union_le _ _).trans (by
                change Y₁.card + (S.biUnion N').card ≤ 35; omega)
            exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
              hX hY hG hk22 ⟨V, hVcard, hVbi⟩

end StructuralClaims

/-! ### 4. Upper Bound on $K_{8, 45}$ and Exact Value $BR_8(K_{2,2}, K_{6,6}) = 45$ -/

section MainResult

private lemma k66_bipartiteCompl_of_eight_fortyfive_right_counting {X Y : Type*}
    [Fintype X] [Fintype Y] (hX : Fintype.card X = 8) (hY : Fintype.card Y = 45)
    {G : SimpleGraph (X ⊕ Y)} (hG : G ≤ completeBipartiteGraph X Y)
    (hk22 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)) :
    completeBipartiteGraph (Fin 6) (Fin 6) ⊑ bipartiteCompl G := by
  classical
  by_contra hk66
  have hsum_choose : ∑ y : Y, (rightNeighborFinset G y).card.choose 2 ≤ 28 := by
    have hle := sum_choose_card_rightNeighborFinset_le hG hk22
    rw [hX, (by decide : (2 - 1) * Nat.choose 8 2 = 28)] at hle; exact hle
  let P2 : Finset (Finset X) := Finset.univ.powersetCard 2
  have hP2card : P2.card = 28 := by
    rw [Finset.card_powersetCard, Finset.card_univ, hX]; decide
  have hforT : ∀ T ∈ P2, (Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ T).card ≤ 5 := by
    intro T hT
    obtain ⟨_, hTcard⟩ := Finset.mem_powersetCard.mp hT
    let A : Finset X := Finset.univ \ T
    have hAcard : A.card = 6 := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      rw [Finset.card_univ, hX] at hadd; change A.card + T.card = 8 at hadd; omega
    have hnot_ge6 :
        ¬ (6 ≤ (Finset.univ.filter fun y : Y ↦ Disjoint (rightNeighborFinset G y) A).card) := by
      intro hge6
      apply hk66
      rw [completeBipartiteGraph_same_isContained_bipartiteCompl_iff_exists_disjoint_card_ge]
      exact ⟨A, hAcard, hge6⟩
    have hfilt_eq : (Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ T) =
        Finset.univ.filter fun y : Y ↦ Disjoint (rightNeighborFinset G y) A := by
      ext y; simp only [A, mem_filter, mem_univ, true_and]
      exact ⟨fun hsub ↦ Finset.disjoint_left.mpr fun x hx hA ↦ (Finset.mem_sdiff.mp hA).2 (hsub hx),
        fun hdisj x hx ↦ by
          by_contra hxnot
          exact Finset.disjoint_left.mp hdisj hx
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnot⟩)⟩
    rw [hfilt_eq]; omega
  have hsum_T_le : ∑ T ∈ P2, (Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ T).card ≤
      140 :=
    (Finset.sum_le_sum hforT).trans (by simp [hP2card])
  have hswap : ∑ T ∈ P2, (Finset.univ.filter fun y : Y ↦ rightNeighborFinset G y ⊆ T).card =
      ∑ y : Y, (P2.filter fun T ↦ rightNeighborFinset G y ⊆ T).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hpoint : ∀ y : Y,
      7 ≤ (P2.filter fun T ↦ rightNeighborFinset G y ⊆ T).card +
        6 * (rightNeighborFinset G y).card.choose 2 := by
    intro y
    let B : Finset X := rightNeighborFinset G y
    change 7 ≤ (P2.filter fun T ↦ B ⊆ T).card + 6 * B.card.choose 2
    by_cases h0 : B.card = 0
    · have hfilt : P2.filter (fun T ↦ B ⊆ T) = P2 := by ext T; simp [Finset.card_eq_zero.mp h0]
      rw [hfilt, hP2card]; omega
    · by_cases h1 : B.card = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have h7 : 7 ≤ (P2.filter fun T ↦ B ⊆ T).card := by
          calc
            7 = (Finset.univ.erase x).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hX]
            _ ≤ (P2.filter fun T ↦ B ⊆ T).card := by
              refine Finset.card_le_card_of_injOn (fun x' ↦ ({x, x'} : Finset X))
                (fun x' hx' ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨Finset.subset_univ _, Finset.card_pair (Finset.ne_of_mem_erase hx').symm⟩,
                  by rw [hx]; simp⟩)
                (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
                  have hEq' : ({x, x₁} : Finset X) = {x, x₂} := hEq
                  have hmem : x₁ ∈ ({x, x₂} : Finset X) := by rw [← hEq']; simp
                  simpa [Finset.ne_of_mem_erase hx₁] using hmem)
        omega
      · by_cases h2 : B.card = 2
        · have h1pos : 1 ≤ (P2.filter fun T ↦ B ⊆ T).card := Finset.card_pos.mpr
            ⟨B, Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩, Finset.Subset.rfl⟩⟩
          rw [h2, (by decide : Nat.choose 2 2 = 1)]; omega
        · have hch3 : 3 ≤ B.card.choose 2 := by
            rw [Nat.choose_two_right]
            have := Nat.mul_le_mul (by omega : 3 ≤ B.card) (by omega : 2 ≤ B.card - 1)
            omega
          omega
  have htotal : 315 ≤ (∑ y : Y, (P2.filter fun T ↦ rightNeighborFinset G y ⊆ T).card) +
      6 * ∑ y : Y, (rightNeighborFinset G y).card.choose 2 :=
    (by simp [hY] : 315 = ∑ _y : Y, 7).trans_le
      ((Finset.sum_le_sum fun y _ ↦ hpoint y).trans
        (by rw [Finset.sum_add_distrib, Finset.mul_sum]))
  omega

/-- Every two-coloring of $K_{8,45}$ contains a monochromatic $K_{2,2}$ in the first color or a
monochromatic $K_{6,6}$ in the second color. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfive :
    (completeBipartiteGraph (Fin 8) (Fin 45)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2)) (completeBipartiteGraph (Fin 6) (Fin 6)) := by
  classical
  rw [isEdgeRamsey₂_iff_forall_le]
  intro G hG
  by_cases hk22 : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G
  · exact Or.inl hk22
  · right
    rw [← bipartiteCompl_def]
    have hX : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
    have hY : Fintype.card (Fin 45) = 45 := Fintype.card_fin 45
    by_cases h12 : 12 ≤ maxDegreeLeft G
    · exact (k22_or_k66_bipartiteCompl_of_maxDegreeLeft_ge_twelve (by decide) hG h12).resolve_left
        hk22
    · by_cases h11 : maxDegreeLeft G = 11
      · exact k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_eq_eleven hX hY hG hk22 h11
      · by_cases h10 : maxDegreeLeft G = 10
        · obtain ⟨x₁, hx₁_eq⟩ := exists_card_leftNeighborFinset_eq_maxDegreeLeft G
          have hx₁ : (leftNeighborFinset G x₁).card = 10 := hx₁_eq.trans h10
          let Y₁ : Finset (Fin 45) := leftNeighborFinset G x₁
          have hY₁card : Y₁.card = 10 := hx₁
          let M : Finset (Fin 8) :=
            (Finset.univ.erase x₁).filter fun x ↦ (leftNeighborFinset G x \ Y₁).card = 7
          by_cases hM : M.card ≠ 0
          · exact k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_ten_card_seven_ne_zero
              hX hY hG hk22 h10 hx₁ hM
          · push Not at hM
            by_cases h8 : ∃ x₂ ∈ Finset.univ.erase x₁, 8 ≤ (leftNeighborFinset G x₂ \ Y₁).card
            · obtain ⟨x₂, hx₂, hx₂ge⟩ := h8
              exact k66_bipartiteCompl_of_eight_card_ten_sdiff_ge_eight hX hG hk22
                (Finset.ne_of_mem_erase hx₂) hx₁ hx₂ge
            · push Not at h8
              have hle6 : ∀ x ∈ Finset.univ.erase x₁, (leftNeighborFinset G x \ Y₁).card ≤ 6 := by
                intro x hx
                have hxnotM : x ∉ M := by rw [Finset.card_eq_zero.mp hM]; simp
                have hlt8 := h8 x hx
                have hne7 : (leftNeighborFinset G x \ Y₁).card ≠ 7 := fun h ↦
                  hxnotM (Finset.mem_filter.mpr ⟨hx, h⟩)
                omega
              have herase4 : 4 ≤ (Finset.univ.erase x₁).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, hX]; decide
              obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq herase4
              let V : Finset (Fin 8) := insert x₁ T
              have hVcard : V.card = 5 :=
                Finset.card_insert_of_notMem (fun h ↦ Finset.ne_of_mem_erase (hTsub h) rfl) ▸ by
                  omega
              have hVbi : (V.biUnion (leftNeighborFinset G)).card ≤ 35 := by
                change ((insert x₁ T).biUnion (leftNeighborFinset G)).card ≤ 35
                rw [biUnion_insert_sdiff (leftNeighborFinset G) x₁ T]
                have hTle : (T.biUnion fun x ↦ leftNeighborFinset G x \ Y₁).card ≤ 24 :=
                  (card_biUnion_le_sum_card T (fun x ↦ leftNeighborFinset G x \ Y₁)
                    fun t ht ↦ hle6 t (hTsub ht)).trans (by rw [hTcard])
                exact (Finset.card_union_le _ _).trans (by
                  change Y₁.card + (T.biUnion fun x ↦ leftNeighborFinset G x \ Y₁).card ≤ 35
                  omega)
              exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
                hX hY hG hk22 ⟨V, hVcard, hVbi⟩
        · by_cases h9 : maxDegreeLeft G = 9
          · let A : Finset (Fin 8) := Finset.univ.filter fun x : Fin 8 ↦
              (leftNeighborFinset G x).card = 9
            by_cases hA5 : 5 ≤ A.card
            · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hA5
              rcases k66_or_card_biUnion_nine hX hG hk22 S fun x hx ↦
                  (Finset.mem_filter.mp (hSsub hx)).2 with hk66 | ⟨hSeq, _⟩
              · exact hk66
              · rw [hScard, (by decide : Nat.choose 5 2 = 10)] at hSeq
                exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
                  hX hY hG hk22 ⟨S, hScard, by omega⟩
            · by_cases hA4 : A.card = 4
              · exact k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_nine_card_eq_four
                  hX hY hG hk22 h9 hA4
              · by_cases hA3 : A.card = 3
                · exact k66_bipartiteCompl_of_eight_fortyfive_maxDegreeLeft_nine_card_eq_three
                    hX hY hG hk22 h9 hA3
                · exact k66_bipartiteCompl_of_eight_fortyfive_right_counting hX hY hG hk22
          · by_cases h7 : maxDegreeLeft G ≤ 7
            · obtain ⟨V, _, hVcard⟩ := Finset.exists_subset_card_eq (by decide :
                5 ≤ (Finset.univ : Finset (Fin 8)).card)
              have hVbi : (V.biUnion (leftNeighborFinset G)).card ≤ 35 :=
                (card_biUnion_le_sum_card V (leftNeighborFinset G) fun x _ ↦
                  (card_leftNeighborFinset_le_maxDegreeLeft G x).trans h7).trans (by rw [hVcard])
              exact k66_bipartiteCompl_of_eight_fortyfive_exists_card_five_biUnion_le
                hX hY hG hk22 ⟨V, hVcard, hVbi⟩
            · exact k66_bipartiteCompl_of_eight_fortyfive_right_counting hX hY hG hk22

/-- Exact $8$-bipartite Ramsey number $BR_8(K_{2,2}, K_{6,6}) = 45$. -/
theorem mBipartiteRamseyNumber₂_eight_k22_k66 :
    mBipartiteRamseyNumber₂ 8 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) = 45 := by
  change mBipartiteRamseyNumber₂ 8 (completeBipartiteGraph (Fin 2) (Fin 2))
    (completeBipartiteGraph (Fin 6) (Fin 6)) = ((45 : ℕ) : ℕ∞)
  rw [mBipartiteRamseyNumber₂_eq_coe_iff_of_one_le (by decide : 1 ≤ 45)]
  exact ⟨isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfive,
    not_isEdgeRamsey₂_completeBipartiteGraph_eight_fortyfour⟩

end MainResult

end Papers.arxiv_2202_13167
