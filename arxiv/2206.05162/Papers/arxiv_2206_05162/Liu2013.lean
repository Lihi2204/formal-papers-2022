module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.MainTheorem

import Papers.arxiv_2206_05162.DecompositionFamily
import Mathlib.Tactic.NormNum

/-!
# Liu (2013) §1 Results and Counterexample for `arXiv:2206.05162`

This module formalizes the Section 1 prior-work results of Liu (2013) discussed in Cheng Chi and
Long-Tu Yuan's paper (`arXiv:2206.05162`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Liu (2013), Part 1 (`liu2013_part1`, `liu2013_part1_hypotheses_nonempty`)**: for a finite
   tree `T` with covering bipartition `(A, B)` satisfying `A.ncard ≤ B.ncard`,
   `T.minDegreeOn A = 1`, and `T.indepNum = B.ncard`, and for any `p ≥ 3`, sufficiently large `n`
   satisfy `extremalNumber n (T.edgeBlowUp (p + 1)) = turanApexEdgeCount n p A.ncard`, and the
   extremal graphs are precisely those isomorphic to `turanApexJoin n p A.ncard`.
2. **Liu (2013), Part 2 counterexample (`liu2013_part2_counterexample`)**: the literal claim of
   Liu (2013) bullet 2 (`main.tex:259-262`) fails on the star $K_{1,3}$ for all `p ≥ 3` and
   `n ≥ 2 * p + 1`, where embedding $K_3$ in one Turán class yields
   `turanApexEdgeCount n p 1 + 3 ≤ extremalNumber n (K13.edgeBlowUp (p + 1))`.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-! ### 1. Liu (2013), Part 1 -/

private theorem nontrivial_of_minDegreeOn_eq_one {W : Type*} {T : SimpleGraph W} {A : Set W}
    (hmin : T.minDegreeOn A = 1) : A.Nonempty ∧ Nontrivial W := by
  have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, minDegreeOn_empty] at hmin
    exact absurd hmin (by decide)
  obtain ⟨u₀, _, hdeg₀⟩ := exists_mem_ncard_neighborSet_eq_minDegreeOn T hA_ne
  rw [hmin] at hdeg₀
  obtain ⟨v₀, hv₀⟩ := Set.ncard_eq_one.mp hdeg₀
  have huv₀ : T.Adj u₀ v₀ := by
    rw [← mem_neighborSet, hv₀]
    exact Set.mem_singleton v₀
  exact ⟨hA_ne, ⟨⟨u₀, v₀, huv₀.ne⟩⟩⟩

private theorem isFamilyExtremal_singleton_completeGraph_iff {q : ℕ} (hq : 1 ≤ q)
    {Q : SimpleGraph (Fin (q - 1))} :
    IsFamilyExtremal (singletonFamily (completeGraph (Fin q))) Q ↔ Q = ⊤ := by
  have htop_free : (completeGraph (Fin q)).Free (⊤ : SimpleGraph (Fin (q - 1))) := by
    intro ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle
    omega
  have htop_fam :
      FamilyFree (singletonFamily (completeGraph (Fin q)))
        (⊤ : SimpleGraph (Fin (q - 1))) :=
    (familyFree_singletonFamily _ _).mpr htop_free
  have hex_eq :
      familyExtremalNum (q - 1) (singletonFamily (completeGraph (Fin q))) =
        #(⊤ : SimpleGraph (Fin (q - 1))).edgeFinset := by
    apply le_antisymm
    · obtain ⟨G, instG, _, hG_card⟩ :=
        exists_familyFree_card_edgeFinset_eq ⟨⊤, htop_fam⟩
      rw [← hG_card, ← Set.ncard_coe_finset, coe_edgeFinset,
        ← Set.ncard_coe_finset (⊤ : SimpleGraph (Fin (q - 1))).edgeFinset, coe_edgeFinset]
      exact Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)
    · simpa using card_edgeFinset_le_familyExtremalNum htop_fam
  let _ : DecidableRel Q.Adj := Classical.decRel Q.Adj
  rw [isFamilyExtremal_iff_card_edgeFinset, Fintype.card_fin, hex_eq]
  constructor
  · rintro ⟨_, hcard⟩
    have hcard_le : #(⊤ : SimpleGraph (Fin (q - 1))).edgeFinset ≤ #Q.edgeFinset := hcard.ge
    have hset_eq : Q.edgeSet = (⊤ : SimpleGraph (Fin (q - 1))).edgeSet := by
      have hfin : Q.edgeFinset = (⊤ : SimpleGraph (Fin (q - 1))).edgeFinset := by
        classical
        apply Finset.eq_of_subset_of_card_le
        · intro e he
          rw [mem_edgeFinset] at he ⊢
          exact edgeSet_mono le_top he
        · convert hcard_le
      rw [← coe_edgeFinset Q, ← coe_edgeFinset (⊤ : SimpleGraph (Fin (q - 1))), hfin]
    ext u v
    by_cases huv : u = v
    · simp [huv]
    · have hmem : s(u, v) ∈ (⊤ : SimpleGraph (Fin (q - 1))).edgeSet := by simp [huv]
      rw [← hset_eq, mem_edgeSet] at hmem
      simpa [huv] using hmem
  · rintro rfl
    exact ⟨htop_fam, by convert rfl⟩

private theorem familyExtremalNum_singleton_completeGraph {q : ℕ} (hq : 1 ≤ q) :
    familyExtremalNum (q - 1) (singletonFamily (completeGraph (Fin q))) =
      (q - 1).choose 2 := by
  have htop_ext :
      IsFamilyExtremal (singletonFamily (completeGraph (Fin q)))
        (⊤ : SimpleGraph (Fin (q - 1))) :=
    (isFamilyExtremal_singleton_completeGraph_iff hq).mpr rfl
  have hcard := (isFamilyExtremal_iff_card_edgeFinset.mp htop_ext).2
  rw [Fintype.card_fin, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hcard
  exact hcard.symm

/-- **Liu (2013), Part 1 (`main.tex:251-257`)**: for a finite tree `T` with covering bipartition
`(A, B)` satisfying `A.ncard ≤ B.ncard`, `T.minDegreeOn A = 1`, and `T.indepNum = B.ncard`, and
for every `p ≥ 3`, all sufficiently large `n` satisfy
`extremalNumber n (T.edgeBlowUp (p + 1)) = turanApexEdgeCount n p A.ncard`, and a graph `L` on
`n` vertices is `(T.edgeBlowUp (p + 1))`-free extremal if and only if
`L ≃g turanApexJoin n p A.ncard`. -/
theorem liu2013_part1 {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {p : ℕ} (hp : 3 ≤ p) {A B : Set W} (hAB : T.IsBipartiteWith A B)
    (hcov : A ∪ B = Set.univ) (hle : A.ncard ≤ B.ncard)
    (hmin : T.minDegreeOn A = 1) (hind : T.indepNum = B.ncard) :
    ∃ N : ℕ, ∀ n ≥ N,
      extremalNumber n (T.edgeBlowUp (p + 1)) = turanApexEdgeCount n p A.ncard ∧
      ∀ {V : Type*} [Fintype V], Fintype.card V = n →
        ∀ (L : SimpleGraph V) [DecidableRel L.Adj],
          L.IsExtremal (T.edgeBlowUp (p + 1)).Free ↔
            Nonempty (L ≃g turanApexJoin n p A.ncard) := by
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨hA_ne, hnt⟩ := nontrivial_of_minDegreeOn_eq_one hmin
  have hT_ne : T ≠ ⊥ := isTree_ne_bot hT
  have hA_pos : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr hA_ne
  have hsum_AB : A.ncard + B.ncard = Fintype.card W := by
    rw [← Set.ncard_union_eq hAB.disjoint (Set.toFinite A) (Set.toFinite B), hcov,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have hgallai := vertexCoverNumNat_add_indepNum T
  have hvc_T : vertexCoverNumNat T = A.ncard := by omega
  have hdecomp_eq : treeBlowUpDecompFamily T p = vertexSplitFamily T :=
    treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isTree hT hp
  have hvc_mem : ∀ P ∈ treeBlowUpDecompFamily T p, A.ncard ≤ vertexCoverNumNat P.2 := by
    intro P hP
    rw [hdecomp_eq, mem_vertexSplitFamily_iff] at hP
    obtain ⟨U, ⟨e⟩⟩ := hP
    have hvc_le := vertexCoverNumNat_le_vertexCoverNumNat_vertexSplit T U
    rw [← vertexCoverNumNat_congr e] at hvc_le
    omega
  have hq_eq : treeBlowUpParamQ T p = A.ncard := by
    apply le_antisymm
    · let PT := finModelOfFinite T
      let isoT : PT.2 ≃g T := finModelIso T
      have hPT_mem : PT ∈ treeBlowUpDecompFamily T p := by
        rw [hdecomp_eq]
        exact singletonFamily_subset_vertexSplitFamily T
          (mem_singletonFamily_iff.mpr ⟨isoT⟩)
      have hPT_bip : PT.2.IsBipartite := hT.isBipartite.of_hom isoT.toHom
      have hle_q := familyIndepCoverNum_le_of_mem hPT_mem hPT_bip
      rw [← treeBlowUpParamQ_def, Iso.indepCoveringNumber_eq isoT,
        IsTree.indepCoveringNumber_eq_ncard hT hAB hcov hle] at hle_q
      exact hle_q
    · obtain ⟨P₀, hP₀_mem, hP₀_bip, hP₀_q⟩ :=
        exists_mem_bipartite_indepCoveringNumber_eq
          (exists_mem_treeBlowUpDecompFamily_isBipartite hAB.isBipartite hT_ne hp)
      rw [← treeBlowUpParamQ_def] at hP₀_q
      have hle_vc : A.ncard ≤ vertexCoverNumNat P₀.2 := hvc_mem P₀ hP₀_mem
      have hvc_ic : vertexCoverNumNat P₀.2 ≤ indepCoveringNumber P₀.2 :=
        vertexCoverNumNat_le_indepCoveringNumber hP₀_bip
      omega
  have hq_pos : 1 ≤ treeBlowUpParamQ T p := hq_eq ▸ hA_pos
  have hbdy : boundaryFamily T p =
      singletonFamily (completeGraph (Fin (treeBlowUpParamQ T p))) :=
    boundaryFamily_of_forall hq_pos fun P hP ↦ hq_eq ▸ hvc_mem P hP
  obtain ⟨N₀, hN₀⟩ := main_theorem hT hp hAB hcov hle hmin
  refine ⟨max N₀ (A.ncard - 1), fun n hn ↦ ?_⟩
  obtain ⟨heq_ex, hequiv⟩ := hN₀ n ((le_max_left _ _).trans hn)
  have hqn : treeBlowUpParamQ T p - 1 ≤ n := by
    have := (le_max_right N₀ (A.ncard - 1)).trans hn
    omega
  refine ⟨?_, ?_⟩
  · rw [heq_ex, hbdy, familyExtremalNum_singleton_completeGraph hq_pos, hq_eq,
      turanApexEdgeCount_eq_turanIndepEdgeCount_add]
  · intro V _ hV L _
    rw [hequiv hV L, isInExtremalBlowUpFamily_iff]
    constructor
    · rintro ⟨_, Q, hQ_ext, ⟨iso⟩⟩
      rw [hbdy, isFamilyExtremal_singleton_completeGraph_iff hq_pos] at hQ_ext
      subst hQ_ext
      have hiso' : Nonempty (L ≃g turanApexJoin n p (treeBlowUpParamQ T p)) := by
        rw [turanApexJoin_def]
        exact ⟨iso⟩
      rwa [hq_eq] at hiso'
    · intro hiso
      have hiso' : Nonempty (L ≃g turanApexJoin n p (treeBlowUpParamQ T p)) := by
        rwa [hq_eq]
      obtain ⟨iso⟩ := hiso'
      rw [turanApexJoin_def] at iso
      refine ⟨hqn, ⊤, ?_, ⟨iso⟩⟩
      rw [hbdy, isFamilyExtremal_singleton_completeGraph_iff hq_pos]

/-- Joint non-vacuity witness for `liu2013_part1`: the four-vertex path `pathGraph 4` with the
covering bipartition `A = {0, 2}`, `B = {1, 3}` satisfies all tree and bipartition hypotheses of
`liu2013_part1` jointly (together with any `p ≥ 3`). -/
theorem liu2013_part1_hypotheses_nonempty :
    ∃ A B : Set (Fin 4),
      (pathGraph 4).IsTree ∧
      (pathGraph 4).IsBipartiteWith A B ∧
      A ∪ B = Set.univ ∧
      A.ncard ≤ B.ncard ∧
      (pathGraph 4).minDegreeOn A = 1 ∧
      (pathGraph 4).indepNum = B.ncard := by
  let A : Set (Fin 4) := {0, 2}
  let B : Set (Fin 4) := {1, 3}
  have hAB : (pathGraph 4).IsBipartiteWith A B := by
    refine ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
      simp only [A, B, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff] at hxA hxB
      omega
    · intro v w hvw
      rw [pathGraph_adj] at hvw
      have hv := v.isLt
      have hw := w.isLt
      simp only [A, B, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
      dsimp
      omega
  have hcov : A ∪ B = Set.univ := by
    ext x
    have hx := x.isLt
    simp only [A, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true, Fin.ext_iff]
    dsimp
    omega
  have hA_card : A.ncard = 2 := Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2)
  have hB_card : B.ncard = 2 := Set.ncard_pair (by decide : (1 : Fin 4) ≠ 3)
  have hmin : (pathGraph 4).minDegreeOn A = 1 := by
    have h0_mem : (0 : Fin 4) ∈ A := by simp [A]
    have hnbr0 : (pathGraph 4).neighborSet 0 = {1} := by
      ext x
      have hx := x.isLt
      simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff]
      dsimp
      omega
    have hle1 : (pathGraph 4).minDegreeOn A ≤ 1 := by
      have hcard0 : ((pathGraph 4).neighborSet 0).ncard = 1 := by
        rw [hnbr0, Set.ncard_singleton]
      exact (minDegreeOn_le_ncard_neighborSet (pathGraph 4) h0_mem).trans_eq hcard0
    obtain ⟨v, hvA, hv_deg⟩ :=
      exists_mem_ncard_neighborSet_eq_minDegreeOn (pathGraph 4) ⟨0, h0_mem⟩
    have h1_mem : (1 : Fin 4) ∈ (pathGraph 4).neighborSet v := by
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hvA
      rcases hvA with rfl | rfl <;> simp [mem_neighborSet, pathGraph_adj]
    have hge1 : 1 ≤ ((pathGraph 4).neighborSet v).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, h1_mem⟩
    omega
  have hind : (pathGraph 4).indepNum = B.ncard := by
    let sB : Finset (Fin 4) := {1, 3}
    have hsB_indep : (pathGraph 4).IsIndepSet (sB : Set (Fin 4)) := by
      intro x hx y hy hne hadj
      rw [Finset.mem_coe] at hx hy
      simp only [sB, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx hy
      rw [pathGraph_adj] at hadj
      have hne' : x.1 ≠ y.1 := fun h ↦ hne (Fin.ext h)
      dsimp at hx hy
      omega
    have hsB_card : #sB = 2 := by decide
    have h2_le : 2 ≤ (pathGraph 4).indepNum := hsB_card ▸ hsB_indep.card_le_indepNum
    obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := pathGraph 4)
    let f : s → Fin 2 := fun x ↦ ⟨x.1.1 / 2, by omega⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun heq ↦ hne (Subtype.ext heq)
      have hdiv : x.1.1 / 2 = y.1.1 / 2 := Fin.mk.inj hxy
      have hadj : (pathGraph 4).Adj x.1 y.1 := by
        rw [pathGraph_adj]
        have hx := x.1.isLt
        have hy := y.1.isLt
        have hne_val : x.1.1 ≠ y.1.1 := fun h ↦ hne' (Fin.ext h)
        omega
      exact hs.isIndepSet x.2 y.2 hne' hadj
    have hcard_le : #s ≤ 2 := by simpa using Fintype.card_le_of_injective f hf_inj
    have hind_le2 : (pathGraph 4).indepNum ≤ 2 := hs.card_eq ▸ hcard_le
    omega
  exact ⟨A, B, isTree_pathGraph_add_one 3, hAB, hcov, by omega, hmin, hind⟩

/-! ### 2. Liu (2013), Part 2 Counterexample on `K_{1, 3}` -/

private def cliqueOn {V : Type*} (S : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem cliqueOn_adj {V : Type*} {S : Set V} {u v : V} :
    (cliqueOn S).Adj u v ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S :=
  Iff.rfl

private theorem ncard_edgeSet_turanGraph_sup_cliqueOn (n : ℕ) {p : ℕ} (hp : 3 ≤ p)
    (hn : 2 * p + 1 ≤ n) :
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨p, by omega⟩
    let v₂ : Fin n := ⟨2 * p, by omega⟩
    let S : Finset (Fin n) := {v₀, v₁, v₂}
    (turanGraph n p ⊔ cliqueOn (S : Set (Fin n))).edgeSet.ncard = turanNumber n p + 3 := by
  intro v₀ v₁ v₂ S
  let G : SimpleGraph (Fin n) := turanGraph n p ⊔ cliqueOn (S : Set (Fin n))
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let triEdges : Finset (Sym2 (Fin n)) := {s(v₀, v₁), s(v₀, v₂), s(v₁, v₂)}
  have hv01 : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]; omega
  have hv02 : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]; omega
  have hv12 : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]; omega
  have he01_02 : s(v₀, v₁) ≠ s(v₀, v₂) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hv12 h2
    · exact hv02 h1
  have he01_12 : s(v₀, v₁) ≠ s(v₁, v₂) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hv01 h1
    · exact hv02 h1
  have he02_12 : s(v₀, v₂) ≠ s(v₁, v₂) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hv01 h1
    · exact hv02 h1
  have htri_card : #triEdges = 3 := by
    dsimp only [triEdges]
    rw [Finset.card_insert_of_notMem, Finset.card_pair he02_12]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨he01_02, he01_12⟩
  have hG_edges : G.edgeFinset = (turanGraph n p).edgeFinset ∪ triEdges := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union]
      dsimp only [G]
      rw [sup_adj, cliqueOn_adj]
      constructor
      · rintro (ht | ⟨hxy, hxS, hyS⟩)
        · exact Or.inl ht
        · right
          dsimp only [S] at hxS hyS
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hxS hyS
          rcases hxS with rfl | rfl | rfl <;> rcases hyS with rfl | rfl | rfl
          · exact False.elim (hxy rfl)
          · simp [triEdges]
          · simp [triEdges]
          · simp [triEdges, Sym2.eq_swap]
          · exact False.elim (hxy rfl)
          · simp [triEdges]
          · simp [triEdges, Sym2.eq_swap]
          · simp [triEdges, Sym2.eq_swap]
          · exact False.elim (hxy rfl)
      · rintro (ht | htri)
        · exact Or.inl ht
        · right
          dsimp only [triEdges] at htri
          simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at htri
          rcases htri with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
              (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hv01, by simp [S], by simp [S]⟩
          · exact ⟨hv01.symm, by simp [S], by simp [S]⟩
          · exact ⟨hv02, by simp [S], by simp [S]⟩
          · exact ⟨hv02.symm, by simp [S], by simp [S]⟩
          · exact ⟨hv12, by simp [S], by simp [S]⟩
          · exact ⟨hv12.symm, by simp [S], by simp [S]⟩
  have hdisj : Disjoint (turanGraph n p).edgeFinset triEdges := by
    rw [Finset.disjoint_left]
    intro e he ht
    have hv0_mod : v₀.1 % p = 0 := by simp [v₀]
    have hv1_mod : v₁.1 % p = 0 := by simp [v₁]
    have hv2_mod : v₂.1 % p = 0 := by simp [v₂, Nat.mul_mod_left]
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> rw [mem_edgeFinset, mem_edgeSet, turanGraph_adj] at he
    · exact he (hv0_mod.trans hv1_mod.symm)
    · exact he (hv0_mod.trans hv2_mod.symm)
    · exact he (hv1_mod.trans hv2_mod.symm)
  rw [← coe_edgeFinset G, Set.ncard_coe_finset, hG_edges, Finset.card_union_of_disjoint hdisj,
    htri_card]

private theorem two_le_card_inter_of_isNClique {n p : ℕ} (hp : 3 ≤ p)
    {S C : Finset (Fin n)} (hS_mod : ∀ s ∈ S, s.1 % p = 0)
    (hC : (turanGraph n p ⊔ cliqueOn (S : Set (Fin n))).IsNClique (p + 1) C) :
    2 ≤ #(C ∩ S) := by
  by_contra! hlt
  have hle1 : #(C ∩ S) ≤ 1 := by omega
  have hC_sdiff : p ≤ #(C \ S) := by
    have hsplit := Finset.card_inter_add_card_sdiff C S
    have hcard := hC.card_eq
    omega
  by_cases hCS_empty : (C ∩ S) = ∅
  · have hC_sub : C ⊆ C \ S := by
      intro x hx
      rw [Finset.mem_sdiff]
      exact ⟨hx, fun hxS ↦ Finset.notMem_empty x (hCS_empty ▸ Finset.mem_inter.mpr ⟨hx, hxS⟩)⟩
    have hcard_sdiff : p + 1 ≤ #(C \ S) := hC.card_eq ▸ Finset.card_le_card hC_sub
    let f : ↥(C \ S) → Fin p := fun x ↦ ⟨x.1.1 % p, Nat.mod_lt _ (by omega)⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun heq ↦ hne (Subtype.ext heq)
      have hx_mem := Finset.mem_sdiff.mp x.2
      have hy_mem := Finset.mem_sdiff.mp y.2
      have hadj := hC.isClique hx_mem.1 hy_mem.1 hne'
      rw [sup_adj, cliqueOn_adj] at hadj
      rcases hadj with ht | ⟨_, hxS, _⟩
      · rw [turanGraph_adj] at ht
        exact ht (Fin.mk.inj hxy)
      · exact hx_mem.2 hxS
    have hle_p := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe, Fintype.card_fin] at hle_p
    omega
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hCS_empty
    have hsC : s ∈ C := (Finset.mem_inter.mp hs).1
    have hsS : s ∈ S := (Finset.mem_inter.mp hs).2
    have hs0 : s.1 % p = 0 := hS_mod s hsS
    let f : ↥(C \ S) → Fin (p - 1) := fun x ↦
      have hx := Finset.mem_sdiff.mp x.2
      have hadj := hC.isClique hx.1 hsC (fun heq ↦ hx.2 (heq ▸ hsS))
      have ht : (turanGraph n p).Adj x.1 s := by
        rw [sup_adj, cliqueOn_adj] at hadj
        exact hadj.resolve_right fun h ↦ hx.2 h.2.1
      have hmod_ne : x.1.1 % p ≠ 0 := by
        rw [turanGraph_adj, hs0] at ht
        exact ht
      have hmod_lt : x.1.1 % p < p := Nat.mod_lt _ (by omega)
      ⟨x.1.1 % p - 1, by omega⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun heq ↦ hne (Subtype.ext heq)
      have hx := Finset.mem_sdiff.mp x.2
      have hy := Finset.mem_sdiff.mp y.2
      have hadj := hC.isClique hx.1 hy.1 hne'
      rw [sup_adj, cliqueOn_adj] at hadj
      have ht : (turanGraph n p).Adj x.1 y.1 := hadj.resolve_right fun h ↦ hx.2 h.2.1
      rw [turanGraph_adj] at ht
      have hxm : x.1.1 % p ≠ 0 := by
        have hxs := hC.isClique hx.1 hsC (fun heq ↦ hx.2 (heq ▸ hsS))
        rw [sup_adj, cliqueOn_adj] at hxs
        have hts := hxs.resolve_right fun h ↦ hx.2 h.2.1
        rwa [turanGraph_adj, hs0] at hts
      have hym : y.1.1 % p ≠ 0 := by
        have hys := hC.isClique hy.1 hsC (fun heq ↦ hy.2 (heq ▸ hsS))
        rw [sup_adj, cliqueOn_adj] at hys
        have hts := hys.resolve_right fun h ↦ hy.2 h.2.1
        rwa [turanGraph_adj, hs0] at hts
      have hval := Fin.mk.inj hxy
      omega
    have hle_p := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe, Fintype.card_fin] at hle_p
    omega

private theorem k13_blowUp_branch_cliques {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ} (hp : 1 ≤ p)
    (f : ((completeBipartiteGraph (Fin 1) (Fin 3)).edgeBlowUp (p + 1)).Copy G) :
    ∃ (c : V) (rest : Fin 3 → Finset V),
      (∀ b, c ∉ rest b) ∧
      (∀ b, G.IsNClique (p + 1) (insert c (rest b))) ∧
      (Pairwise fun b₁ b₂ ↦ Disjoint (rest b₁) (rest b₂)) := by
  classical
  let K13 := completeBipartiteGraph (Fin 1) (Fin 3)
  let c : V := f (.inl (.inl 0))
  let hadj : ∀ b : Fin 3, K13.Adj (.inl 0) (.inr b) := fun b ↦ by simp [K13]
  let e_of : Fin 3 → K13.edgeSet := fun b ↦ ⟨s(.inl 0, .inr b), hadj b⟩
  let rest : Fin 3 → Finset V := fun b ↦
    insert (f (.inl (.inr b)))
      (Finset.univ.image fun i : Fin (p + 1 - 2) ↦ f (.inr (e_of b, i)))
  have he_inj : Function.Injective e_of := by
    intro b₁ b₂ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hb⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj hb
    · cases h1
  have hc_not_rest : ∀ b : Fin 3, c ∉ rest b := by
    intro b hc_mem
    simp only [rest, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hc_mem
    rcases hc_mem with h1 | ⟨i, hi⟩
    · cases f.injective h1
    · cases f.injective hi
  have hrest_card : ∀ b : Fin 3, #(rest b) = p := by
    intro b
    have hnot : f (.inl (.inr b)) ∉
        Finset.univ.image (fun i : Fin (p + 1 - 2) ↦ f (.inr (e_of b, i))) := by
      intro hm
      rw [Finset.mem_image] at hm
      obtain ⟨i, _, hi⟩ := hm
      cases f.injective hi
    dsimp only [rest]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_fin]
      omega
    · intro i₁ i₂ h
      exact (Prod.mk.inj (Sum.inr.inj (f.injective h))).2
  have hC_clique : ∀ b : Fin 3, G.IsNClique (p + 1) (insert c (rest b)) := by
    intro b
    refine ⟨?_, by rw [Finset.card_insert_of_notMem (hc_not_rest b), hrest_card b]⟩
    intro x hx y hy hxy
    have hpre : ∀ z ∈ insert c (rest b),
        ∃ u : (Fin 1 ⊕ Fin 3) ⊕ (K13.edgeSet × Fin (p + 1 - 2)),
          f u = z ∧
            (u = .inl (.inl 0) ∨ u = .inl (.inr b) ∨
              ∃ i : Fin (p + 1 - 2), u = .inr (e_of b, i)) := by
      intro z hz
      simp only [rest, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨_, rfl, Or.inl rfl⟩
      · exact ⟨_, rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨_, rfl, Or.inr (Or.inr ⟨i, rfl⟩)⟩
    obtain ⟨ux, rfl, hux⟩ := hpre x (Finset.mem_coe.mp hx)
    obtain ⟨uy, rfl, huy⟩ := hpre y (Finset.mem_coe.mp hy)
    have hune : ux ≠ uy := fun h ↦ hxy (congrArg f h)
    apply f.toHom.map_rel
    rcases hux with rfl | rfl | ⟨i, rfl⟩ <;> rcases huy with rfl | rfl | ⟨j, rfl⟩
    · exact False.elim (hune rfl)
    · exact edgeBlowUp_adj_inl_inl.mpr (hadj b)
    · exact edgeBlowUp_adj_inl_inr.mpr (Sym2.mem_mk_left _ _)
    · exact edgeBlowUp_adj_inl_inl.mpr (hadj b).symm
    · exact False.elim (hune rfl)
    · exact edgeBlowUp_adj_inl_inr.mpr (Sym2.mem_mk_right _ _)
    · exact edgeBlowUp_adj_inr_inl.mpr (Sym2.mem_mk_left _ _)
    · exact edgeBlowUp_adj_inr_inl.mpr (Sym2.mem_mk_right _ _)
    · rw [edgeBlowUp_adj_inr_inr]
      refine ⟨rfl, fun hij ↦ hune ?_⟩
      rw [hij]
  have hrest_disj : Pairwise fun b₁ b₂ ↦ Disjoint (rest b₁) (rest b₂) := by
    intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [rest, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz₁ hz₂
    rcases hz₁ with rfl | ⟨i₁, rfl⟩ <;> rcases hz₂ with h2 | ⟨i₂, h2⟩
    · exact hne (Sum.inr.inj (Sum.inl.inj (f.injective h2)))
    · cases f.injective h2
    · cases f.injective h2
    · exact hne (he_inj (Prod.mk.inj (Sum.inr.inj (f.injective h2))).1).symm
  exact ⟨c, rest, hc_not_rest, hC_clique, hrest_disj⟩

private theorem k13_blowUp_free_turan_sup_clique (n : ℕ) {p : ℕ} (hp : 3 ≤ p)
    (hn : 2 * p + 1 ≤ n) :
    let K13 := completeBipartiteGraph (Fin 1) (Fin 3)
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨p, by omega⟩
    let v₂ : Fin n := ⟨2 * p, by omega⟩
    let S : Finset (Fin n) := {v₀, v₁, v₂}
    let G : SimpleGraph (Fin n) := turanGraph n p ⊔ cliqueOn (S : Set (Fin n))
    (K13.edgeBlowUp (p + 1)).Free G := by
  classical
  intro K13 v₀ v₁ v₂ S G ⟨f⟩
  obtain ⟨c, rest, hc_not_rest, hC_clique, hrest_disj⟩ :=
    k13_blowUp_branch_cliques (by omega) f
  let C : Fin 3 → Finset (Fin n) := fun b ↦ insert c (rest b)
  have hS_mod : ∀ s ∈ S, s.1 % p = 0 := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simp [v₀]
    · simp [v₁]
    · simp [v₂, Nat.mul_mod_left]
  have hC_inter : ∀ b : Fin 3, 2 ≤ #(C b ∩ S) := fun b ↦
    two_le_card_inter_of_isNClique hp hS_mod (hC_clique b)
  have hS_card : #S ≤ 3 := by
    dsimp only [S]
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hsum_disj : ∑ b : Fin 3, #(rest b ∩ S) ≤ #(S) := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    · intro b₁ _ b₂ _ hne
      exact (hrest_disj hne).mono Finset.inter_subset_left Finset.inter_subset_left
  by_cases hcS : c ∈ S
  · have hrest_ge1 : ∀ b : Fin 3, 1 ≤ #(rest b ∩ S) := by
      intro b
      have h2 := hC_inter b
      have hsub : C b ∩ S = insert c (rest b ∩ S) := by
        dsimp only [C]
        rw [Finset.insert_inter_of_mem hcS]
      have hnot : c ∉ rest b ∩ S := fun h ↦ hc_not_rest b (Finset.mem_inter.mp h).1
      rw [hsub, Finset.card_insert_of_notMem hnot] at h2
      omega
    have hdisj_c :
        Disjoint ({c} : Finset (Fin n)) (Finset.univ.biUnion fun b : Fin 3 ↦ rest b ∩ S) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
      rintro ⟨b, _, hb⟩
      exact hc_not_rest b (Finset.mem_inter.mp hb).1
    have hcard_union :
        #({c} ∪ Finset.univ.biUnion fun b : Fin 3 ↦ rest b ∩ S) ≤ #S := by
      refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · exact Finset.singleton_subset_iff.mpr hcS
      · exact Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
    rw [Finset.card_union_of_disjoint hdisj_c, Finset.card_singleton,
      Finset.card_biUnion] at hcard_union
    · have hsum3 : 3 ≤ ∑ b : Fin 3, #(rest b ∩ S) := by
        calc
          3 = ∑ _b : Fin 3, 1 := by simp
          _ ≤ ∑ b : Fin 3, #(rest b ∩ S) := Finset.sum_le_sum fun b _ ↦ hrest_ge1 b
      omega
    · intro b₁ _ b₂ _ hne
      exact (hrest_disj hne).mono Finset.inter_subset_left Finset.inter_subset_left
  · have hrest_ge2 : ∀ b : Fin 3, 2 ≤ #(rest b ∩ S) := by
      intro b
      have h2 := hC_inter b
      have hsub : C b ∩ S = rest b ∩ S := by
        dsimp only [C]
        rw [Finset.insert_inter_of_notMem hcS]
      rwa [hsub] at h2
    have hsum6 : 6 ≤ ∑ b : Fin 3, #(rest b ∩ S) := by
      calc
        6 = ∑ _b : Fin 3, 2 := by simp
        _ ≤ ∑ b : Fin 3, #(rest b ∩ S) := Finset.sum_le_sum fun b _ ↦ hrest_ge2 b
    omega

/-- **Liu (2013), Part 2 counterexample (`main.tex:259-262`)**: the star `K_{1, 3}` is a tree with
covering bipartition `(A13, B13)` satisfying `A13.ncard ≤ B13.ncard` and
`2 ≤ K13.minDegreeOn A13`, yet for every `p ≥ 3` and every `n ≥ 2 * p + 1`,
`turanApexEdgeCount n p A13.ncard + 3 ≤ extremalNumber n (K13.edgeBlowUp (p + 1))`, refuting the
literal claim `extremalNumber n (K13.edgeBlowUp (p + 1)) = turanApexEdgeCount n p A13.ncard + 1`
for all sufficiently large `n`. -/
theorem liu2013_part2_counterexample :
    let K13 := completeBipartiteGraph (Fin 1) (Fin 3)
    let A13 : Set (Fin 1 ⊕ Fin 3) := Set.range Sum.inl
    let B13 : Set (Fin 1 ⊕ Fin 3) := Set.range Sum.inr
    K13.IsTree ∧
    K13.IsBipartiteWith A13 B13 ∧
    A13 ∪ B13 = Set.univ ∧
    A13.ncard ≤ B13.ncard ∧
    2 ≤ K13.minDegreeOn A13 ∧
    ∀ p : ℕ, 3 ≤ p →
      (∀ n : ℕ, 2 * p + 1 ≤ n →
        turanApexEdgeCount n p A13.ncard + 3 ≤ extremalNumber n (K13.edgeBlowUp (p + 1))) ∧
      ¬ ∃ N : ℕ, ∀ n ≥ N,
        extremalNumber n (K13.edgeBlowUp (p + 1)) = turanApexEdgeCount n p A13.ncard + 1 := by
  intro K13 A13 B13
  have hA13_eq : A13 = {.inl 0} := by
    ext x
    rcases x with i | j
    · simp [A13, Fin.eq_zero i]
    · simp [A13]
  have hA13_card : A13.ncard = 1 := by
    rw [hA13_eq, Set.ncard_singleton]
  have hB13_card : B13.ncard = 3 := by
    rw [← Nat.card_coe_set_eq,
      ← Nat.card_congr (Equiv.ofInjective (Sum.inr : Fin 3 → _) Sum.inr_injective),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hnbr_inl0 : K13.neighborSet (.inl 0) = B13 := by
    ext x
    rcases x with i | j <;> simp [K13, B13, mem_neighborSet]
  refine ⟨?_, IsBipartiteWith.completeBipartiteGraph _ _, ?_, ?_, ?_, ?_⟩
  · rw [isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have hreach : ∀ x : Fin 1 ⊕ Fin 3, K13.Reachable (.inl 0) x := by
        rintro (i | j)
        · rw [Fin.eq_zero i]
        · exact Adj.reachable (by simp [K13])
      have _ : Nonempty (Fin 1 ⊕ Fin 3) := ⟨.inl 0⟩
      exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
    · have henc : K13.edgeSet.encard = 3 := by
        rw [show K13 = completeBipartiteGraph (Fin 1) (Fin 3) from rfl,
          encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_fintype_card,
          ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin]
        norm_num
      have hcardE : Nat.card K13.edgeSet = 3 := by
        rw [Nat.card_coe_set_eq]
        have hcast : (K13.edgeSet.ncard : ℕ∞) = 3 := by
          rw [Set.Finite.cast_ncard_eq (Set.toFinite _), henc]
        exact Nat.cast_injective hcast
      rw [hcardE, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  · ext x
    rcases x with i | j <;> simp [A13, B13]
  · omega
  · rw [hA13_eq, minDegreeOn_singleton, hnbr_inl0, hB13_card]
    decide
  · intro p hp
    have hlb : ∀ n : ℕ, 2 * p + 1 ≤ n →
        turanApexEdgeCount n p A13.ncard + 3 ≤ extremalNumber n (K13.edgeBlowUp (p + 1)) := by
      classical
      intro n hn
      rw [hA13_card, turanApexEdgeCount_def]
      simp only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
      have hch : Nat.choose 0 2 = 0 := by decide
      rw [hch, Nat.zero_add]
      let v₀ : Fin n := ⟨0, by omega⟩
      let v₁ : Fin n := ⟨p, by omega⟩
      let v₂ : Fin n := ⟨2 * p, by omega⟩
      let S : Finset (Fin n) := {v₀, v₁, v₂}
      let G : SimpleGraph (Fin n) := turanGraph n p ⊔ cliqueOn (S : Set (Fin n))
      have hfree : (K13.edgeBlowUp (p + 1)).Free G :=
        k13_blowUp_free_turan_sup_clique n hp hn
      have hncard := ncard_edgeSet_turanGraph_sup_cliqueOn n hp hn
      have hle := card_edgeFinset_le_extremalNumber hfree
      rw [Fintype.card_fin, ← Set.ncard_coe_finset, coe_edgeFinset, hncard] at hle
      exact hle
    refine ⟨hlb, ?_⟩
    rintro ⟨N, hN⟩
    have h1 := hlb (max N (2 * p + 1)) (le_max_right _ _)
    have h2 := hN (max N (2 * p + 1)) (le_max_left _ _)
    omega

end Papers.arxiv_2206_05162
