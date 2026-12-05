module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import Papers.arxiv_2208_01953.Defs
public import Papers.arxiv_2208_01953.Section4_CrossCompDefs
public import Papers.arxiv_2208_01953.Section4_PPTReduction

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Section 4: No Polynomial Compression Parameterized by Vertex Cover (Theorem 3)

Formalizes Section 4 (`main.tex:859-885`) of `arXiv:2208.01953`:

* **Correctness of OR-cross-composition** (`satListToMaxMinVC_mem_iff`) from `SAT` into `MaxMinVC`
  parameterized by `vc(G)`, composed with `pptToMaxMinFVS` (`Section4_PPTReduction`) to obtain
  `orCrossComposes_SAT_MaxMinFVS`.
* **Theorem 3** (`pptGMDA`, `main.tex:861-866`): `MaxMinFVS` parameterized by `vc(G)` admits no
  polynomial compression (and hence no polynomial kernel) unless `coNP ⊆ NP/poly` (equivalently
  `NP ⊆ coNP/poly`, collapsing `PH = Σ₃`), proved unconditionally on standard Lean axioms via
  `Cslib.Complexity.CookLevin.SAT_npHard` and
  `Cslib.Complexity.not_hasPolyCompression_of_orCrossComposes`.

## Main results

* `Papers.arxiv_2208_01953.satListToMaxMinVC_mem_iff`: correctness of the cross-composition.
* `Papers.arxiv_2208_01953.orCrossComposes_SAT_MaxMinVC`,
  `Papers.arxiv_2208_01953.orCrossComposes_SAT_MaxMinFVS`: OR-cross-compositions into
  `(MaxMinVC, vc)` and `(MaxMinFVS, vc)`.
* `Papers.arxiv_2208_01953.theorem_3_coNP_subset_NPPoly_of_hasPolyCompression_MaxMinFVS`,
  `Papers.arxiv_2208_01953.theorem_3_NP_subset_coNPPoly_of_hasPolyCompression_MaxMinFVS`,
  `Papers.arxiv_2208_01953.theorem_3_not_hasPolyCompression_MaxMinFVS`,
  `Papers.arxiv_2208_01953.theorem_3_not_hasPolyKernel_MaxMinFVS`,
  `Papers.arxiv_2208_01953.theorem_3_not_hasPolyCompression_of_PH_ne_SigmaP_three`: Theorem 3
  (`main.tex:861-866`).
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Correctness of the OR-cross-composition from `SAT` into `(MaxMinVC, vc)` -/

section ORCrossComposition

private lemma graph_induced_adj_iff {G : Graph} {u v : {x // x ∈ G.vertices}} :
    G.induced.Adj u v ↔
      u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges) :=
  Iff.rfl

/-- Correctness of `satListToMaxMinVC` on a nonempty list of CNF formulas having the same number
of distinct variables. -/
theorem satListToMaxMinVC_mem_iff {l : List (CNF ℕ)} (hne : l ≠ [])
    (heq : ∀ φ ∈ l, ∀ ψ ∈ l, φ.numVars = ψ.numVars) :
    satListToMaxMinVC l ∈ MaxMinVC ↔ ∃ φ ∈ l, φ ∈ SAT := by
  have ht : 1 ≤ l.length := List.length_pos_of_ne_nil hne
  have hpb := pow2CeilPair_spec ht
  set t := l.length
  set n := (l.headD []).numVars
  set pb := pow2CeilPair t
  set N := pb.1
  set b := pb.2
  let pick : ℕ → CNF ℕ := fun r => if r < t then l.getD r [] else l.getD 0 []
  set clauseList := satListClauses l
  set m := clauseList.length
  have hpick_mem : ∀ r, pick r ∈ l := by
    intro r
    dsimp only [pick]
    split_ifs with hr
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact List.getElem_mem hr
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      exact List.getElem_mem ht
  have hpick_numVars : ∀ r, (pick r).numVars = n := by
    intro r
    have hhd : l.headD [] ∈ l := by
      cases hl : l with
      | nil => exact (hne hl).elim
      | cons φ _ => simp
    exact heq (pick r) (hpick_mem r) (l.headD []) hhd
  let G := (satListToMaxMinVC l).graph
  have hcard_univ : (Finset.univ : Finset {v // v ∈ G.vertices}).card = 4 * n + 4 * b + m := by
    have hbij : (Finset.univ : Finset {v // v ∈ G.vertices}).card = G.vertices.toFinset.card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x _; exact List.mem_toFinset.mpr x.2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy; exact ⟨⟨y, List.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup (satList_nodup_verts hne)]
    exact satList_length_verts hne
  have hV_ti : ∀ i < n, 9 * i ∈ G.vertices := fun i hi =>
    (satList_mem_verts_iff hne _).mpr (Or.inl ⟨i, hi, Or.inl rfl⟩)
  have hV_fi : ∀ i < n, 9 * i + 1 ∈ G.vertices := fun i hi =>
    (satList_mem_verts_iff hne _).mpr (Or.inl ⟨i, hi, Or.inr (Or.inl rfl)⟩)
  have hV_pi0 : ∀ i < n, 9 * i + 2 ∈ G.vertices := fun i hi =>
    (satList_mem_verts_iff hne _).mpr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩)
  have hV_pi1 : ∀ i < n, 9 * i + 3 ∈ G.vertices := fun i hi =>
    (satList_mem_verts_iff hne _).mpr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr rfl))⟩)
  have hV_bj0 : ∀ j < b, 9 * j + 4 ∈ G.vertices := fun j hj =>
    (satList_mem_verts_iff hne _).mpr (Or.inr (Or.inl ⟨j, hj, Or.inl rfl⟩))
  have hV_bj1 : ∀ j < b, 9 * j + 5 ∈ G.vertices := fun j hj =>
    (satList_mem_verts_iff hne _).mpr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩))
  have hV_gj0 : ∀ j < b, 9 * j + 6 ∈ G.vertices := fun j hj =>
    (satList_mem_verts_iff hne _).mpr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inl rfl))⟩))
  have hV_gj1 : ∀ j < b, 9 * j + 7 ∈ G.vertices := fun j hj =>
    (satList_mem_verts_iff hne _).mpr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inr rfl))⟩))
  have hV_cl : ∀ idx < m, 9 * idx + 8 ∈ G.vertices := fun idx hidx =>
    (satList_mem_verts_iff hne _).mpr (Or.inr (Or.inr ⟨idx, hidx, rfl⟩))
  have hG_edges_var : ∀ i < n,
      (9 * i, 9 * i + 1) ∈ G.edges ∧
      (9 * i + 2, 9 * i) ∈ G.edges ∧ (9 * i + 2, 9 * i + 1) ∈ G.edges ∧
      (9 * i + 3, 9 * i) ∈ G.edges ∧ (9 * i + 3, 9 * i + 1) ∈ G.edges := by
    intro i hi
    refine ⟨(satList_mem_edges_iff hne _ _).mpr (Or.inl (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)),
      (satList_mem_edges_iff hne _ _).mpr (Or.inl (Or.inl ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)),
      (satList_mem_edges_iff hne _ _).mpr
        (Or.inl (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)),
      (satList_mem_edges_iff hne _ _).mpr
        (Or.inl (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)),
      (satList_mem_edges_iff hne _ _).mpr
        (Or.inl (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))⟩
  have hG_edges_bit : ∀ j < b,
      (9 * j + 4, 9 * j + 5) ∈ G.edges ∧
      (9 * j + 6, 9 * j + 4) ∈ G.edges ∧ (9 * j + 6, 9 * j + 5) ∈ G.edges ∧
      (9 * j + 7, 9 * j + 4) ∈ G.edges ∧ (9 * j + 7, 9 * j + 5) ∈ G.edges := by
    intro j hj
    refine ⟨(satList_mem_edges_iff hne _ _).mpr (Or.inl (Or.inr ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩)),
      (satList_mem_edges_iff hne _ _).mpr (Or.inl (Or.inr ⟨j, hj, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)),
      (satList_mem_edges_iff hne _ _).mpr
        (Or.inl (Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)),
      (satList_mem_edges_iff hne _ _).mpr
        (Or.inl (Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)),
      (satList_mem_edges_iff hne _ _).mpr
        (Or.inl (Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))⟩
  have hguard_var_nbrs : ∀ i < n, ∀ d ∈ ({2, 3} : Finset ℕ),
      ∀ w : {v // v ∈ G.vertices},
      (9 * i + d, w.1) ∈ G.edges ∨ (w.1, 9 * i + d) ∈ G.edges →
      w.1 = 9 * i ∨ w.1 = 9 * i + 1 := by
    intro i _ d hd w h
    have hd23 : d = 2 ∨ d = 3 := by simpa using hd
    have hdir : ∀ x y, (x, y) ∈ G.edges →
        (x = 9 * i + d → y = 9 * i ∨ y = 9 * i + 1) ∧
        (y = 9 * i + d → x = 9 * i ∨ x = 9 * i + 1) := by
      intro x y hxy
      rw [satList_mem_edges_iff hne] at hxy
      rcases hd23 with rfl | rfl <;>
        (rcases hxy with (⟨i', _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨j', _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
            ⟨entry, _, ⟨j', _, hbit⟩ | ⟨lit, _, hlit⟩⟩ <;>
          first
          | exact ⟨fun h => by omega, fun h => by omega⟩
          | (split_ifs at hbit <;>
              (obtain ⟨rfl, rfl⟩ := hbit; exact ⟨fun h => by omega, fun h => by omega⟩))
          | (split_ifs at hlit <;>
              (obtain ⟨rfl, rfl⟩ := hlit; exact ⟨fun h => by omega, fun h => by omega⟩)))
    rcases h with h | h
    · exact (hdir _ _ h).1 rfl
    · exact (hdir _ _ h).2 rfl
  have hguard_bit_nbrs : ∀ j < b, ∀ d ∈ ({6, 7} : Finset ℕ),
      ∀ w : {v // v ∈ G.vertices},
      (9 * j + d, w.1) ∈ G.edges ∨ (w.1, 9 * j + d) ∈ G.edges →
      w.1 = 9 * j + 4 ∨ w.1 = 9 * j + 5 := by
    intro j _ d hd w h
    have hd67 : d = 6 ∨ d = 7 := by simpa using hd
    have hdir : ∀ x y, (x, y) ∈ G.edges →
        (x = 9 * j + d → y = 9 * j + 4 ∨ y = 9 * j + 5) ∧
        (y = 9 * j + d → x = 9 * j + 4 ∨ x = 9 * j + 5) := by
      intro x y hxy
      rw [satList_mem_edges_iff hne] at hxy
      rcases hd67 with rfl | rfl <;>
        (rcases hxy with (⟨i', _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨j', _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
            ⟨entry, _, ⟨j', _, hbit⟩ | ⟨lit, _, hlit⟩⟩ <;>
          first
          | exact ⟨fun h => by omega, fun h => by omega⟩
          | (split_ifs at hbit <;>
              (obtain ⟨rfl, rfl⟩ := hbit; exact ⟨fun h => by omega, fun h => by omega⟩))
          | (split_ifs at hlit <;>
              (obtain ⟨rfl, rfl⟩ := hlit; exact ⟨fun h => by omega, fun h => by omega⟩)))
    rcases h with h | h
    · exact (hdir _ _ h).1 rfl
    · exact (hdir _ _ h).2 rfl
  rw [mem_MaxMinVC_iff]
  constructor
  · rintro ⟨C, hC, hCcard⟩
    have hCmin := isMinimalVertexCover_iff_private_edge.mp hC
    let I : Finset {v // v ∈ G.vertices} := Finset.univ \ C
    have hIcard : I.card ≤ n + b := by
      have hsum : I.card + C.card = (Finset.univ : Finset {v // v ∈ G.vertices}).card := by
        have hu : I ∪ C = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ C)
        have hd : Disjoint I C := disjoint_sdiff_self_left
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hk : (satListToMaxMinVC l).k = 3 * n + 3 * b + m :=
        satListToMaxMinVC_k_of_ne_nil hne
      omega
    have hmemI : ∀ v : {u // u ∈ G.vertices}, v ∈ I ↔ v ∉ C := fun v => by simp [I]
    have hI_dom : ∀ v : {u // u ∈ G.vertices}, v ∉ I → ∃ w ∈ I, G.induced.Adj v w := by
      intro v hv
      have hvC : v ∈ C := by simpa [I] using hv
      obtain ⟨w, hwC, hvw⟩ := hCmin.2 v hvC
      exact ⟨w, (hmemI w).mpr hwC, hvw⟩
    have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.induced.Adj u v := by
      intro u hu v hv hadj
      rcases hCmin.1 hadj with huC | hvC
      · exact ((hmemI u).mp hu) huC
      · exact ((hmemI v).mp hv) hvC
    let varBlock : ℕ → Finset {v // v ∈ G.vertices} := fun i =>
      if hi : i < n then
        {⟨9 * i, hV_ti i hi⟩, ⟨9 * i + 1, hV_fi i hi⟩,
          ⟨9 * i + 2, hV_pi0 i hi⟩, ⟨9 * i + 3, hV_pi1 i hi⟩}
      else ∅
    let bitBlock : ℕ → Finset {v // v ∈ G.vertices} := fun j =>
      if hj : j < b then
        {⟨9 * j + 4, hV_bj0 j hj⟩, ⟨9 * j + 5, hV_bj1 j hj⟩,
          ⟨9 * j + 6, hV_gj0 j hj⟩, ⟨9 * j + 7, hV_gj1 j hj⟩}
      else ∅
    have hvar_ge : ∀ i (hi : i < n), 1 ≤ (I ∩ varBlock i).card ∧
        ((⟨9 * i, hV_ti i hi⟩ ∉ I ∧ ⟨9 * i + 1, hV_fi i hi⟩ ∉ I) →
          2 ≤ (I ∩ varBlock i).card) := by
      intro i hi
      by_cases htf : (⟨9 * i, hV_ti i hi⟩ : {v // v ∈ G.vertices}) ∈ I ∨
          (⟨9 * i + 1, hV_fi i hi⟩ : {v // v ∈ G.vertices}) ∈ I
      · refine ⟨?_, fun h => by tauto⟩
        rcases htf with htI | hfI
        · exact Finset.one_le_card.mpr ⟨⟨9 * i, hV_ti i hi⟩,
            Finset.mem_inter.mpr ⟨htI, by simp [varBlock, hi]⟩⟩
        · exact Finset.one_le_card.mpr ⟨⟨9 * i + 1, hV_fi i hi⟩,
            Finset.mem_inter.mpr ⟨hfI, by simp [varBlock, hi]⟩⟩
      · push Not at htf
        have hp0 : (⟨9 * i + 2, hV_pi0 i hi⟩ : {v // v ∈ G.vertices}) ∈ I := by
          by_contra hnot
          obtain ⟨w, hwI, hadj⟩ := hI_dom _ hnot
          rcases hguard_var_nbrs i hi 2 (by simp) w hadj.2 with hw0 | hw1
          · exact htf.1 ((show w = ⟨9 * i, hV_ti i hi⟩ from Subtype.ext hw0) ▸ hwI)
          · exact htf.2 ((show w = ⟨9 * i + 1, hV_fi i hi⟩ from Subtype.ext hw1) ▸ hwI)
        have hp1 : (⟨9 * i + 3, hV_pi1 i hi⟩ : {v // v ∈ G.vertices}) ∈ I := by
          by_contra hnot
          obtain ⟨w, hwI, hadj⟩ := hI_dom _ hnot
          rcases hguard_var_nbrs i hi 3 (by simp) w hadj.2 with hw0 | hw1
          · exact htf.1 ((show w = ⟨9 * i, hV_ti i hi⟩ from Subtype.ext hw0) ▸ hwI)
          · exact htf.2 ((show w = ⟨9 * i + 1, hV_fi i hi⟩ from Subtype.ext hw1) ▸ hwI)
        have hpair : ({⟨9 * i + 2, hV_pi0 i hi⟩, ⟨9 * i + 3, hV_pi1 i hi⟩} :
            Finset {v // v ∈ G.vertices}) ⊆ I ∩ varBlock i := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨hp0, by simp [varBlock, hi]⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_inter.mpr ⟨hp1, by simp [varBlock, hi]⟩
        have h2 : 2 ≤ (I ∩ varBlock i).card := by
          have := Finset.card_le_card hpair
          rw [Finset.card_pair (by intro h; have h' := congrArg Subtype.val h; dsimp at h'; omega)]
            at this
          exact this
        exact ⟨by omega, fun _ => h2⟩
    have hbit_ge : ∀ j (hj : j < b), 1 ≤ (I ∩ bitBlock j).card ∧
        ((⟨9 * j + 4, hV_bj0 j hj⟩ ∉ I ∧ ⟨9 * j + 5, hV_bj1 j hj⟩ ∉ I) →
          2 ≤ (I ∩ bitBlock j).card) := by
      intro j hj
      by_cases h01 : (⟨9 * j + 4, hV_bj0 j hj⟩ : {v // v ∈ G.vertices}) ∈ I ∨
          (⟨9 * j + 5, hV_bj1 j hj⟩ : {v // v ∈ G.vertices}) ∈ I
      · refine ⟨?_, fun h => by tauto⟩
        rcases h01 with h0I | h1I
        · exact Finset.one_le_card.mpr ⟨⟨9 * j + 4, hV_bj0 j hj⟩,
            Finset.mem_inter.mpr ⟨h0I, by simp [bitBlock, hj]⟩⟩
        · exact Finset.one_le_card.mpr ⟨⟨9 * j + 5, hV_bj1 j hj⟩,
            Finset.mem_inter.mpr ⟨h1I, by simp [bitBlock, hj]⟩⟩
      · push Not at h01
        have hg0 : (⟨9 * j + 6, hV_gj0 j hj⟩ : {v // v ∈ G.vertices}) ∈ I := by
          by_contra hnot
          obtain ⟨w, hwI, hadj⟩ := hI_dom _ hnot
          rcases hguard_bit_nbrs j hj 6 (by simp) w hadj.2 with hw4 | hw5
          · exact h01.1 ((show w = ⟨9 * j + 4, hV_bj0 j hj⟩ from Subtype.ext hw4) ▸ hwI)
          · exact h01.2 ((show w = ⟨9 * j + 5, hV_bj1 j hj⟩ from Subtype.ext hw5) ▸ hwI)
        have hg1 : (⟨9 * j + 7, hV_gj1 j hj⟩ : {v // v ∈ G.vertices}) ∈ I := by
          by_contra hnot
          obtain ⟨w, hwI, hadj⟩ := hI_dom _ hnot
          rcases hguard_bit_nbrs j hj 7 (by simp) w hadj.2 with hw4 | hw5
          · exact h01.1 ((show w = ⟨9 * j + 4, hV_bj0 j hj⟩ from Subtype.ext hw4) ▸ hwI)
          · exact h01.2 ((show w = ⟨9 * j + 5, hV_bj1 j hj⟩ from Subtype.ext hw5) ▸ hwI)
        have hpair : ({⟨9 * j + 6, hV_gj0 j hj⟩, ⟨9 * j + 7, hV_gj1 j hj⟩} :
            Finset {v // v ∈ G.vertices}) ⊆ I ∩ bitBlock j := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨hg0, by simp [bitBlock, hj]⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_inter.mpr ⟨hg1, by simp [bitBlock, hj]⟩
        have h2 : 2 ≤ (I ∩ bitBlock j).card := by
          have := Finset.card_le_card hpair
          rw [Finset.card_pair (by intro h; have h' := congrArg Subtype.val h; dsimp at h'; omega)]
            at this
          exact this
        exact ⟨by omega, fun _ => h2⟩
    let VBlocks := (Finset.range n).biUnion fun i => I ∩ varBlock i
    let BBlocks := (Finset.range b).biUnion fun j => I ∩ bitBlock j
    have hV_disj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) fun i => I ∩ varBlock i := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwi hwj
      have h1 := (Finset.mem_inter.mp hwi).2
      have h2 := (Finset.mem_inter.mp hwj).2
      simp only [varBlock, Finset.mem_range.mp hi, Finset.mem_range.mp hj, ↓reduceDIte,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h1 h2
      omega
    have hB_disj : Set.PairwiseDisjoint (Finset.range b : Set ℕ) fun j => I ∩ bitBlock j := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwi hwj
      have h1 := (Finset.mem_inter.mp hwi).2
      have h2 := (Finset.mem_inter.mp hwj).2
      simp only [bitBlock, Finset.mem_range.mp hi, Finset.mem_range.mp hj, ↓reduceDIte,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h1 h2
      omega
    have hVB_disj : Disjoint VBlocks BBlocks := by
      rw [Finset.disjoint_left]
      intro w hwV hwB
      obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hwV
      obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hwB
      have h1 := (Finset.mem_inter.mp hwi).2
      have h2 := (Finset.mem_inter.mp hwj).2
      simp only [varBlock, bitBlock, Finset.mem_range.mp hi, Finset.mem_range.mp hj, ↓reduceDIte,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h1 h2
      omega
    have hV_sum : VBlocks.card = ∑ i ∈ Finset.range n, (I ∩ varBlock i).card :=
      Finset.card_biUnion hV_disj
    have hB_sum : BBlocks.card = ∑ j ∈ Finset.range b, (I ∩ bitBlock j).card :=
      Finset.card_biUnion hB_disj
    have hV_ge_n : n ≤ VBlocks.card := by
      rw [hV_sum]
      calc n = ∑ _i ∈ Finset.range n, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range n, (I ∩ varBlock i).card :=
          Finset.sum_le_sum fun i hi => (hvar_ge i (Finset.mem_range.mp hi)).1
    have hB_ge_b : b ≤ BBlocks.card := by
      rw [hB_sum]
      calc b = ∑ _j ∈ Finset.range b, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range b, (I ∩ bitBlock j).card :=
          Finset.sum_le_sum fun j hj => (hbit_ge j (Finset.mem_range.mp hj)).1
    have hVB_sub : VBlocks ∪ BBlocks ⊆ I := by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_inter.mp hw').1
      · obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_inter.mp hw').1
    have hVB_eq_I : VBlocks ∪ BBlocks = I := by
      apply Finset.eq_of_subset_of_card_le hVB_sub
      rw [Finset.card_union_of_disjoint hVB_disj]
      omega
    have hV_eq_n : VBlocks.card = n := by
      have := Finset.card_union_of_disjoint hVB_disj
      rw [hVB_eq_I] at this; omega
    have hB_eq_b : BBlocks.card = b := by
      have := Finset.card_union_of_disjoint hVB_disj
      rw [hVB_eq_I] at this; omega
    have hvar_pick : ∀ i (hi : i < n),
        ((⟨9 * i, hV_ti i hi⟩ : {v // v ∈ G.vertices}) ∈ I ∧
          (⟨9 * i + 1, hV_fi i hi⟩ : {v // v ∈ G.vertices}) ∉ I) ∨
        ((⟨9 * i, hV_ti i hi⟩ : {v // v ∈ G.vertices}) ∉ I ∧
          (⟨9 * i + 1, hV_fi i hi⟩ : {v // v ∈ G.vertices}) ∈ I) := by
      intro i hi
      have hcard1 : (I ∩ varBlock i).card = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ (I ∩ varBlock i).card := by have := (hvar_ge i hi).1; omega
        have hsum_gt : n < ∑ k ∈ Finset.range n, (I ∩ varBlock k).card := by
          have h1 := Finset.sum_le_sum (s := (Finset.range n).erase i)
            (f := fun _ => 1) (g := fun k => (I ∩ varBlock k).card)
            fun k hk => (hvar_ge k (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)).1
          have h2 := Finset.add_sum_erase (Finset.range n) (fun k => (I ∩ varBlock k).card)
            (Finset.mem_range.mpr hi)
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hi),
            Finset.card_range, smul_eq_mul, mul_one] at h1
          omega
        omega
      have hor : (⟨9 * i, hV_ti i hi⟩ : {v // v ∈ G.vertices}) ∈ I ∨
          (⟨9 * i + 1, hV_fi i hi⟩ : {v // v ∈ G.vertices}) ∈ I := by
        by_contra h; push Not at h
        have := (hvar_ge i hi).2 h; omega
      have hnot_both : ¬ ((⟨9 * i, hV_ti i hi⟩ : {v // v ∈ G.vertices}) ∈ I ∧
          (⟨9 * i + 1, hV_fi i hi⟩ : {v // v ∈ G.vertices}) ∈ I) := by
        rintro ⟨htI, hfI⟩
        exact hI_indep _ htI _ hfI
          (graph_induced_adj_iff.mpr ⟨by dsimp only; omega, Or.inl (hG_edges_var i hi).1⟩)
      tauto
    have hbit_pick : ∀ j (hj : j < b),
        ((⟨9 * j + 4, hV_bj0 j hj⟩ : {v // v ∈ G.vertices}) ∈ I ∧
          (⟨9 * j + 5, hV_bj1 j hj⟩ : {v // v ∈ G.vertices}) ∉ I) ∨
        ((⟨9 * j + 4, hV_bj0 j hj⟩ : {v // v ∈ G.vertices}) ∉ I ∧
          (⟨9 * j + 5, hV_bj1 j hj⟩ : {v // v ∈ G.vertices}) ∈ I) := by
      intro j hj
      have hcard1 : (I ∩ bitBlock j).card = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ (I ∩ bitBlock j).card := by have := (hbit_ge j hj).1; omega
        have hsum_gt : b < ∑ k ∈ Finset.range b, (I ∩ bitBlock k).card := by
          have h1 := Finset.sum_le_sum (s := (Finset.range b).erase j)
            (f := fun _ => 1) (g := fun k => (I ∩ bitBlock k).card)
            fun k hk => (hbit_ge k (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)).1
          have h2 := Finset.add_sum_erase (Finset.range b) (fun k => (I ∩ bitBlock k).card)
            (Finset.mem_range.mpr hj)
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hj),
            Finset.card_range, smul_eq_mul, mul_one] at h1
          omega
        omega
      have hor : (⟨9 * j + 4, hV_bj0 j hj⟩ : {v // v ∈ G.vertices}) ∈ I ∨
          (⟨9 * j + 5, hV_bj1 j hj⟩ : {v // v ∈ G.vertices}) ∈ I := by
        by_contra h; push Not at h
        have := (hbit_ge j hj).2 h; omega
      have hnot_both : ¬ ((⟨9 * j + 4, hV_bj0 j hj⟩ : {v // v ∈ G.vertices}) ∈ I ∧
          (⟨9 * j + 5, hV_bj1 j hj⟩ : {v // v ∈ G.vertices}) ∈ I) := by
        rintro ⟨h0I, h1I⟩
        exact hI_indep _ h0I _ h1I
          (graph_induced_adj_iff.mpr ⟨by dsimp only; omega, Or.inl (hG_edges_bit j hj).1⟩)
      tauto
    have hcl_notI : ∀ idx (hidx : idx < m),
        (⟨9 * idx + 8, hV_cl idx hidx⟩ : {v // v ∈ G.vertices}) ∉ I := by
      intro idx hidx hmem
      rw [← hVB_eq_I, Finset.mem_union] at hmem
      rcases hmem with h | h
      · obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp h
        have h1 := (Finset.mem_inter.mp hwi).2
        simp only [varBlock, Finset.mem_range.mp hi, ↓reduceDIte, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff] at h1
        omega
      · obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp h
        have h2 := (Finset.mem_inter.mp hwj).2
        simp only [bitBlock, Finset.mem_range.mp hj, ↓reduceDIte, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff] at h2
        omega
    let rStar : ℕ := ∑ j ∈ Finset.range b,
      if hj : j < b then
        if (⟨9 * j + 5, hV_bj1 j hj⟩ : {v // v ∈ G.vertices}) ∈ I then 2 ^ j else 0
      else 0
    have hrStar_lt : rStar < N := by
      rw [hpb.1]
      have hsum_le : ∀ k, (∑ j ∈ Finset.range k,
          if hj : j < b then
            if (⟨9 * j + 5, hV_bj1 j hj⟩ : {v // v ∈ G.vertices}) ∈ I then 2 ^ j else 0
          else 0) < 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ']
          split_ifs <;> omega
      exact hsum_le b
    have hrStar_testBit : ∀ j (hj : j < b),
        (encNat rStar).getD j false =
          decide ((⟨9 * j + 5, hV_bj1 j hj⟩ : {v // v ∈ G.vertices}) ∈ I) := by
      intro j hj
      have htb : (encNat rStar).getD j false = rStar.testBit j := by
        rw [Nat.testBit_eq_inth]; rfl
      rw [htb]
      have hsum_bit : ∀ k (f : ℕ → Bool) (m : ℕ), m < k →
          (∑ i ∈ Finset.range k, if f i then 2 ^ i else 0).testBit m = f m := by
        intro k f
        induction k with
        | zero => intro _ h; omega
        | succ k ih =>
          intro m hmk
          rw [Finset.sum_range_succ]
          set S := ∑ i ∈ Finset.range k, if f i then 2 ^ i else 0
          have hSlt : S < 2 ^ k := by
            clear hmk ih
            induction k with
            | zero => simp [S]
            | succ k ihk =>
              simp only [S, Finset.sum_range_succ, pow_succ'] at *
              split_ifs <;> omega
          by_cases hmk_eq : m = k
          · subst hmk_eq
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            split_ifs with hfk
            · have : (S + 2 ^ m) / 2 ^ m = 1 := by
                rw [Nat.add_div_right _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hSlt]
              simp [this, hfk]
            · simp only [add_zero, Nat.div_eq_of_lt hSlt]
              cases hfk' : f m
              · rfl
              · exact (hfk hfk').elim
          · have hlt : m < k := by omega
            split_ifs with hfk
            · have h2k : 2 ^ k = 2 ^ (m + 1) * 2 ^ (k - (m + 1)) := by
                rw [← pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)]
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hdiv : (S + 2 ^ k) / 2 ^ m = S / 2 ^ m + 2 * 2 ^ (k - (m + 1)) := by
                have hmul : 2 ^ k = 2 ^ m * (2 * 2 ^ (k - (m + 1))) := by
                  rw [h2k, pow_succ]; ring
                rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)]
              rw [hdiv]
              have hmod : 1 &&& (S / 2 ^ m + 2 * 2 ^ (k - (m + 1))) = 1 &&& (S / 2 ^ m) := by
                rw [Nat.and_comm 1, Nat.and_comm 1]
                simp only [Nat.and_one_is_mod]; omega
              rw [hmod]
              simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using ih m hlt
            · simpa using ih m hlt
      let f : ℕ → Bool := fun i =>
        if hi : i < b then decide ((⟨9 * i + 5, hV_bj1 i hi⟩ : {v // v ∈ G.vertices}) ∈ I)
        else false
      have heq_sum : rStar = ∑ i ∈ Finset.range b, if f i then 2 ^ i else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < b := Finset.mem_range.mp hi
        simp only [f, hi', ↓reduceDIte, decide_eq_true_eq]
      rw [heq_sum, hsum_bit b f j hj]
      simp [f, hj]
    refine ⟨pick rStar, hpick_mem rStar, ?_⟩
    rw [mem_SAT]
    let φ := pick rStar
    have hφ_nv : φ.numVars = n := hpick_numVars rStar
    let σ : ℕ → Bool := fun x =>
      if hx : φ.distinctVars.idxOf x < n then
        decide ((⟨9 * φ.distinctVars.idxOf x, hV_ti _ hx⟩ : {v // v ∈ G.vertices}) ∈ I)
      else false
    refine ⟨σ, ?_⟩
    rw [CNF.eval, List.all_eq_true]
    intro cl hcl
    have hmem_cl : (rStar, cl) ∈ clauseList :=
      mem_satListClauses_iff.mpr ⟨hrStar_lt, hcl⟩
    obtain ⟨idx, hidx, hget_cl⟩ := List.mem_iff_getElem.mp hmem_cl
    obtain ⟨w, hwI, hadj⟩ := hI_dom ⟨9 * idx + 8, hV_cl idx hidx⟩ (hcl_notI idx hidx)
    have hw_src :
        (∃ j < b, w.1 = if (encNat rStar).getD j false then 9 * j + 4 else 9 * j + 5) ∨
        (∃ lit ∈ cl, w.1 = if lit.2 then 9 * φ.distinctVars.idxOf lit.1
            else 9 * φ.distinctVars.idxOf lit.1 + 1) := by
      have hdir : ∀ a b', (a, b') ∈ G.edges →
          (a = 9 * idx + 8 →
            (∃ j < b, b' = if (encNat rStar).getD j false then 9 * j + 4 else 9 * j + 5) ∨
            (∃ lit ∈ cl, b' = if lit.2 then 9 * φ.distinctVars.idxOf lit.1
                else 9 * φ.distinctVars.idxOf lit.1 + 1)) ∧
          (b' = 9 * idx + 8 → False) := by
        intro a b' hab'
        rw [satList_mem_edges_iff hne] at hab'
        rcases hab' with (⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
            ⟨entry, hentry, hcl_e⟩ <;>
          try exact ⟨fun h => by omega, fun h => by omega⟩
        rcases hcl_e with ⟨j, hj, hbit⟩ | ⟨lit, hlit, hlit_eq⟩
        · constructor
          · intro ha
            have he2 : entry.2 = idx := by
              split_ifs at hbit <;> (obtain ⟨h1, _⟩ := hbit; omega)
            have hget_e : clauseList[idx]? = some entry.1 := by
              simpa [clauseList, he2] using List.mem_zipIdx_iff_getElem?.mp hentry
            have he1 : entry.1 = (rStar, cl) := by
              rw [List.getElem?_eq_getElem hidx] at hget_e
              exact (Option.some.inj hget_e).symm.trans hget_cl
            left
            refine ⟨j, hj, ?_⟩
            rw [he1] at hbit
            cases hb : (encNat rStar).getD j false <;>
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbit ⊢ <;>
              exact (Prod.mk.inj hbit).2.symm
          · intro hb'
            split_ifs at hbit <;> (have h2 := (Prod.mk.inj hbit).2; omega)
        · constructor
          · intro ha
            have he2 : entry.2 = idx := by
              split_ifs at hlit_eq <;> (have h1 := (Prod.mk.inj hlit_eq).1; omega)
            have hget_e : clauseList[idx]? = some entry.1 := by
              simpa [clauseList, he2] using List.mem_zipIdx_iff_getElem?.mp hentry
            have he1 : entry.1 = (rStar, cl) := by
              rw [List.getElem?_eq_getElem hidx] at hget_e
              exact (Option.some.inj hget_e).symm.trans hget_cl
            right
            have hlit' : lit ∈ cl := by rw [he1] at hlit; exact hlit
            refine ⟨lit, hlit', ?_⟩
            rw [he1] at hlit_eq
            dsimp only [φ, pick, t]
            cases hpol : lit.2 <;>
              simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hlit_eq ⊢ <;>
              exact (Prod.mk.inj hlit_eq).2.symm
          · intro hb'
            split_ifs at hlit_eq <;> (have h2 := (Prod.mk.inj hlit_eq).2; omega)
      rcases hadj.2 with h | h
      · exact (hdir _ _ h).1 rfl
      · exact ((hdir _ _ h).2 rfl).elim
    rcases hw_src with ⟨j, hj, hw_bit⟩ | ⟨lit, hlit, hw_lit⟩
    · rw [hrStar_testBit j hj] at hw_bit
      rcases hbit_pick j hj with ⟨h0I, h1notI⟩ | ⟨h0notI, h1I⟩
      · simp only [h1notI, decide_false, Bool.false_eq_true, ↓reduceIte] at hw_bit
        exact (h1notI ((show w = ⟨9 * j + 5, hV_bj1 j hj⟩ from
          Subtype.ext hw_bit) ▸ hwI)).elim
      · simp only [h1I, decide_true, ↓reduceIte] at hw_bit
        exact (h0notI ((show w = ⟨9 * j + 4, hV_bj0 j hj⟩ from
          Subtype.ext hw_bit) ▸ hwI)).elim
    · rw [Clause.eval, List.any_eq_true]
      refine ⟨lit, hlit, ?_⟩
      have hvar_mem : lit.1 ∈ φ.distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨cl, hcl, lit.2, hlit⟩)
      have hidx_lt : φ.distinctVars.idxOf lit.1 < n := by
        have hlen_dv : φ.distinctVars.length = n := by
          rw [← List.toFinset_card_of_nodup φ.nodup_distinctVars, CNF.distinctVars_toFinset]
          exact hφ_nv
        rw [← hlen_dv]
        exact List.idxOf_lt_length_iff.mpr hvar_mem
      simp only [Literal.eval, σ, hidx_lt, ↓reduceDIte, beq_iff_eq]
      cases hpol : lit.2
      · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hw_lit
        simp only [decide_eq_false_iff_not]
        rcases hvar_pick (φ.distinctVars.idxOf lit.1) hidx_lt with
          ⟨_, hfnotI⟩ | ⟨htnotI, _⟩
        · exact (hfnotI ((show w = ⟨9 * φ.distinctVars.idxOf lit.1 + 1, hV_fi _ hidx_lt⟩ from
            Subtype.ext hw_lit) ▸ hwI)).elim
        · exact htnotI
      · simp only [hpol, ↓reduceIte] at hw_lit
        simp only [decide_eq_true_eq]
        exact (show w = ⟨9 * φ.distinctVars.idxOf lit.1, hV_ti _ hidx_lt⟩ from
          Subtype.ext hw_lit) ▸ hwI
  · rintro ⟨φ0, hφ0, hsat⟩
    rw [mem_SAT] at hsat
    obtain ⟨σ, hσ⟩ := hsat
    obtain ⟨r0, hr0, hget0⟩ := List.mem_iff_getElem.mp hφ0
    have hr0_lt : r0 < N := lt_of_lt_of_le hr0 hpb.2.1
    have hpick0 : pick r0 = φ0 := by
      dsimp only [pick, t]
      simp only [hr0, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr0, Option.getD_some]
      exact hget0
    have hφ0_nv : φ0.numVars = n := hpick0 ▸ hpick_numVars r0
    let I_var : Finset {v // v ∈ G.vertices} :=
      (Finset.range n).attach.image fun i =>
        if σ (φ0.distinctVars.getD i.1 0) then ⟨9 * i.1, hV_ti i.1 (Finset.mem_range.mp i.2)⟩
        else ⟨9 * i.1 + 1, hV_fi i.1 (Finset.mem_range.mp i.2)⟩
    let I_bit : Finset {v // v ∈ G.vertices} :=
      (Finset.range b).attach.image fun j =>
        if (encNat r0).getD j.1 false then ⟨9 * j.1 + 5, hV_bj1 j.1 (Finset.mem_range.mp j.2)⟩
        else ⟨9 * j.1 + 4, hV_bj0 j.1 (Finset.mem_range.mp j.2)⟩
    let I : Finset {v // v ∈ G.vertices} := I_var ∪ I_bit
    let C : Finset {v // v ∈ G.vertices} := Finset.univ \ I
    have hmemI_var : ∀ w, w ∈ I_var ↔
        ∃ i < n,
          (σ (φ0.distinctVars.getD i 0) = true ∧ w.1 = 9 * i) ∨
          (σ (φ0.distinctVars.getD i 0) = false ∧ w.1 = 9 * i + 1) := by
      intro w
      simp only [I_var, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, hw⟩
        refine ⟨i, hi, ?_⟩
        cases h : σ (φ0.distinctVars.getD i 0)
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
          exact Or.inr ⟨rfl, (congrArg Subtype.val hw).symm⟩
        · simp only [h, ↓reduceIte] at hw
          exact Or.inl ⟨rfl, (congrArg Subtype.val hw).symm⟩
      · rintro ⟨i, hi, ⟨h, hw⟩ | ⟨h, hw⟩⟩
        · refine ⟨i, hi, Subtype.ext ?_⟩
          simp only [h, ↓reduceIte, hw]
        · refine ⟨i, hi, Subtype.ext ?_⟩
          simp only [h, Bool.false_eq_true, ↓reduceIte, hw]
    have hmemI_bit : ∀ w, w ∈ I_bit ↔
        ∃ j < b,
          ((encNat r0).getD j false = true ∧ w.1 = 9 * j + 5) ∨
          ((encNat r0).getD j false = false ∧ w.1 = 9 * j + 4) := by
      intro w
      simp only [I_bit, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, hw⟩
        refine ⟨j, hj, ?_⟩
        cases h : (encNat r0).getD j false
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
          exact Or.inr ⟨rfl, (congrArg Subtype.val hw).symm⟩
        · simp only [h, ↓reduceIte] at hw
          exact Or.inl ⟨rfl, (congrArg Subtype.val hw).symm⟩
      · rintro ⟨j, hj, ⟨h, hw⟩ | ⟨h, hw⟩⟩
        · refine ⟨j, hj, Subtype.ext ?_⟩
          simp only [h, ↓reduceIte, hw]
        · refine ⟨j, hj, Subtype.ext ?_⟩
          simp only [h, Bool.false_eq_true, ↓reduceIte, hw]
    have hCcov : G.induced.IsVertexCover (C : Set _) := by
      intro u v huv
      by_contra hnot
      push Not at hnot
      have huI : u ∈ I := by simpa [C] using hnot.1
      have hvI : v ∈ I := by simpa [C] using hnot.2
      have hI_class : ∀ w ∈ I,
          (∃ i < n, (σ (φ0.distinctVars.getD i 0) = true ∧ w.1 = 9 * i) ∨
            (σ (φ0.distinctVars.getD i 0) = false ∧ w.1 = 9 * i + 1)) ∨
          (∃ j < b, ((encNat r0).getD j false = true ∧ w.1 = 9 * j + 5) ∨
            ((encNat r0).getD j false = false ∧ w.1 = 9 * j + 4)) := by
        intro w hw
        rcases Finset.mem_union.mp hw with h | h
        · exact Or.inl ((hmemI_var w).mp h)
        · exact Or.inr ((hmemI_bit w).mp h)
      have hdir : ∀ x y, x ∈ I → y ∈ I → (x.1, y.1) ∈ G.edges → False := by
        intro x y hx hy hxy
        rw [satList_mem_edges_iff hne] at hxy
        have hx' := hI_class x hx
        have hy' := hI_class y hy
        have hx_mod : x.1 % 9 = 0 ∨ x.1 % 9 = 1 ∨ x.1 % 9 = 4 ∨ x.1 % 9 = 5 := by
          rcases hx' with ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
        rcases hxy with (⟨i, _, ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
            ⟨j, _, ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩) |
            ⟨entry, _, hcl⟩ <;>
          try omega
        · rcases hx' with ⟨i1, _, ⟨hs1, h⟩ | ⟨_, h⟩⟩ |
              ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> try omega
          rcases hy' with ⟨i2, _, ⟨_, h'⟩ | ⟨hs2, h'⟩⟩ |
              ⟨_, _, ⟨_, h'⟩ | ⟨_, h'⟩⟩ <;> try omega
          have : i1 = i2 := by omega
          subst this; rw [hs1] at hs2; exact nomatch hs2
        · rcases hx' with ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
              ⟨j1, _, ⟨_, h⟩ | ⟨hb1, h⟩⟩ <;> try omega
          rcases hy' with ⟨_, _, ⟨_, h'⟩ | ⟨_, h'⟩⟩ |
              ⟨j2, _, ⟨hb2, h'⟩ | ⟨_, h'⟩⟩ <;> try omega
          have : j1 = j2 := by omega
          subst this; rw [hb1] at hb2; exact nomatch hb2
        · rcases hcl with ⟨_, _, hbit⟩ | ⟨_, _, hlit⟩
          · split_ifs at hbit <;> (have h1 := (Prod.mk.inj hbit).1; omega)
          · split_ifs at hlit <;> (have h1 := (Prod.mk.inj hlit).1; omega)
      rcases huv.2 with h | h
      · exact hdir u v huI hvI h
      · exact hdir v u hvI huI h
    have hnotC_of_I : ∀ w : {u // u ∈ G.vertices}, w ∈ I → w ∉ (C : Set _) := by
      intro w hw
      simp only [Finset.mem_coe, C, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact hw
    have hadj_l : ∀ {a b : {u // u ∈ G.vertices}}, a.1 ≠ b.1 → (a.1, b.1) ∈ G.edges →
        G.induced.Adj a b := fun hne he => graph_induced_adj_iff.mpr ⟨hne, Or.inl he⟩
    have hadj_r : ∀ {a b : {u // u ∈ G.vertices}}, a.1 ≠ b.1 → (b.1, a.1) ∈ G.edges →
        G.induced.Adj a b := fun hne he => graph_induced_adj_iff.mpr ⟨hne, Or.inr he⟩
    have hnotC_v : ∀ i (hi : i < n),
        (σ (φ0.distinctVars.getD i 0) = true →
          (⟨9 * i, hV_ti i hi⟩ : {u // u ∈ G.vertices}) ∉ (C : Set _)) ∧
        (σ (φ0.distinctVars.getD i 0) = false →
          (⟨9 * i + 1, hV_fi i hi⟩ : {u // u ∈ G.vertices}) ∉ (C : Set _)) :=
      fun i hi => ⟨fun h => hnotC_of_I _ (Finset.mem_union_left _ ((hmemI_var _).mpr ⟨i, hi,
        Or.inl ⟨h, rfl⟩⟩)),
        fun h => hnotC_of_I _ (Finset.mem_union_left _ ((hmemI_var _).mpr ⟨i, hi, Or.inr ⟨h,
          rfl⟩⟩))⟩
    have hnotC_b : ∀ j (hj : j < b),
        ((encNat r0).getD j false = true →
          (⟨9 * j + 5, hV_bj1 j hj⟩ : {u // u ∈ G.vertices}) ∉ (C : Set _)) ∧
        ((encNat r0).getD j false = false →
          (⟨9 * j + 4, hV_bj0 j hj⟩ : {u // u ∈ G.vertices}) ∉ (C : Set _)) :=
      fun j hj => ⟨fun h => hnotC_of_I _ (Finset.mem_union_right _ ((hmemI_bit _).mpr ⟨j, hj,
        Or.inl ⟨h, rfl⟩⟩)),
        fun h => hnotC_of_I _ (Finset.mem_union_right _ ((hmemI_bit _).mpr ⟨j, hj, Or.inr ⟨h,
          rfl⟩⟩))⟩
    refine ⟨C, ?_, ?_⟩
    · rw [isMinimalVertexCover_iff_private_edge]
      refine ⟨hCcov, fun v hvC => ?_⟩
      have hv_notI : v ∉ I := by simpa [C] using hvC
      rcases (satList_mem_verts_iff hne v.1).mp v.2 with
        ⟨i, hi, hv | hv | hv | hv⟩ | ⟨j, hj, hv | hv | hv | hv⟩ | ⟨idx, hidx, hv⟩
      · cases h : σ (φ0.distinctVars.getD i 0)
        · exact ⟨_, (hnotC_v i hi).2 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_var i hi).1)⟩
        · exact (hv_notI (Finset.mem_union_left _
            ((hmemI_var v).mpr ⟨i, hi, Or.inl ⟨h, hv⟩⟩))).elim
      · cases h : σ (φ0.distinctVars.getD i 0)
        · exact (hv_notI (Finset.mem_union_left _
            ((hmemI_var v).mpr ⟨i, hi, Or.inr ⟨h, hv⟩⟩))).elim
        · exact ⟨_, (hnotC_v i hi).1 h,
          hadj_r (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_var i hi).1)⟩
      · cases h : σ (φ0.distinctVars.getD i 0)
        · exact ⟨_, (hnotC_v i hi).2 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_var i hi).2.2.1)⟩
        · exact ⟨_, (hnotC_v i hi).1 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_var i hi).2.1)⟩
      · cases h : σ (φ0.distinctVars.getD i 0)
        · exact ⟨_, (hnotC_v i hi).2 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_var i hi).2.2.2.2)⟩
        · exact ⟨_, (hnotC_v i hi).1 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_var i hi).2.2.2.1)⟩
      · cases h : (encNat r0).getD j false
        · exact (hv_notI (Finset.mem_union_right _ ((hmemI_bit v).mpr ⟨j, hj, Or.inr ⟨h,
          hv⟩⟩))).elim
        · exact ⟨_, (hnotC_b j hj).1 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_bit j hj).1)⟩
      · cases h : (encNat r0).getD j false
        · exact ⟨_, (hnotC_b j hj).2 h,
          hadj_r (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_bit j hj).1)⟩
        · exact (hv_notI (Finset.mem_union_right _ ((hmemI_bit v).mpr ⟨j, hj, Or.inl ⟨h,
          hv⟩⟩))).elim
      · cases h : (encNat r0).getD j false
        · exact ⟨_, (hnotC_b j hj).2 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_bit j hj).2.1)⟩
        · exact ⟨_, (hnotC_b j hj).1 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_bit j hj).2.2.1)⟩
      · cases h : (encNat r0).getD j false
        · exact ⟨_, (hnotC_b j hj).2 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_bit j hj).2.2.2.1)⟩
        · exact ⟨_, (hnotC_b j hj).1 h,
          hadj_l (by dsimp; omega) (by dsimp; rw [hv]; exact (hG_edges_bit j hj).2.2.2.2)⟩
      · set entry := clauseList[idx]
        have hentry_zip : (entry, idx) ∈ clauseList.zipIdx :=
          List.mem_zipIdx_iff_getElem?.mpr (by simp [entry])
        have hentry_mem : entry ∈ clauseList := List.getElem_mem hidx
        obtain ⟨r, hr, cl, hcl, hentry_eq⟩ : ∃ r < N, ∃ cl ∈ pick r, entry = (r, cl) := by
          obtain ⟨r, hr, hmap⟩ := List.mem_flatMap.mp hentry_mem
          obtain ⟨cl, hcl, hEq⟩ := List.mem_map.mp hmap
          exact ⟨r, List.mem_range.mp hr, cl, hcl, hEq.symm⟩
        by_cases hrr0 : r = r0
        · have hcl0 : cl ∈ φ0 := hpick0 ▸ hrr0 ▸ hcl
          have hcl_eval : Clause.eval σ cl = true := (List.all_eq_true.mp hσ) cl hcl0
          obtain ⟨lit, hlit, hlit_eval⟩ := List.any_eq_true.mp hcl_eval
          have hvar_mem : lit.1 ∈ φ0.distinctVars :=
            CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨cl, hcl0, lit.2, hlit⟩)
          let i := φ0.distinctVars.idxOf lit.1
          have hi : i < n := by
            have hlen_dv0 : φ0.distinctVars.length = n := by
              rw [← List.toFinset_card_of_nodup φ0.nodup_distinctVars, CNF.distinctVars_toFinset]
              exact hφ0_nv
            rw [← hlen_dv0]
            exact List.idxOf_lt_length_iff.mpr hvar_mem
          have hget_i : φ0.distinctVars.getD i 0 = lit.1 := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hvar_mem),
              Option.getD_some, List.getElem_idxOf]
          have hσ_lit : σ lit.1 = lit.2 := by simpa [Literal.eval] using hlit_eval
          have hlit_edge : (9 * idx + 8, if lit.2 then 9 * i else 9 * i + 1) ∈ G.edges := by
            rw [satList_mem_edges_iff hne]
            right
            refine ⟨(entry, idx), hentry_zip, Or.inr ⟨lit, by rw [hentry_eq]; exact hlit, ?_⟩⟩
            have hφ_eq :
                (if entry.1 < l.length then l.getD entry.1 [] else l.getD 0 []) = φ0 := by
              rw [hentry_eq, hrr0]; exact hpick0
            simp only [hφ_eq, i]
            split_ifs <;> rfl
          cases hpol : lit.2
          · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hlit_edge
            exact ⟨⟨9 * i + 1, hV_fi i hi⟩,
              hnotC_of_I _ (Finset.mem_union_left _
                ((hmemI_var _).mpr ⟨i, hi, Or.inr ⟨by rw [hget_i, hσ_lit, hpol], rfl⟩⟩)),
              hadj_l (by dsimp only; omega) (by dsimp only; rw [hv]; exact hlit_edge)⟩
          · simp only [hpol, ↓reduceIte] at hlit_edge
            exact ⟨⟨9 * i, hV_ti i hi⟩,
              hnotC_of_I _ (Finset.mem_union_left _
                ((hmemI_var _).mpr ⟨i, hi, Or.inl ⟨by rw [hget_i, hσ_lit, hpol], rfl⟩⟩)),
              hadj_l (by dsimp only; omega) (by dsimp only; rw [hv]; exact hlit_edge)⟩
        · have hdiff_bit : ∃ j < b, (encNat r).getD j false ≠ (encNat r0).getD j false := by
            by_contra hall
            push Not at hall
            apply hrr0
            apply Nat.eq_of_testBit_eq
            intro j
            by_cases hjb : j < b
            · rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth]
              exact hall j hjb
            · have hr_lt2 : r < 2 ^ j :=
                lt_of_lt_of_le (hpb.1 ▸ hr) (Nat.pow_le_pow_right (by norm_num) (by omega))
              have hr0_lt2 : r0 < 2 ^ j :=
                lt_of_lt_of_le (hpb.1 ▸ hr0_lt) (Nat.pow_le_pow_right (by norm_num) (by omega))
              rw [Nat.testBit_lt_two_pow hr_lt2, Nat.testBit_lt_two_pow hr0_lt2]
          obtain ⟨j, hj, hbit_ne⟩ := hdiff_bit
          have hbit_edge : (9 * idx + 8,
              if (encNat r).getD j false then 9 * j + 4 else 9 * j + 5) ∈ G.edges := by
            rw [satList_mem_edges_iff hne]
            right
            refine ⟨(entry, idx), hentry_zip, Or.inl ⟨j, hj, ?_⟩⟩
            rw [hentry_eq]
            dsimp only
            split_ifs <;> rfl
          cases hbr : (encNat r).getD j false
          · have hbr0 : (encNat r0).getD j false = true := by
              cases h : (encNat r0).getD j false
              · exact (hbit_ne (hbr.trans h.symm)).elim
              · rfl
            simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hbit_edge
            exact ⟨⟨9 * j + 5, hV_bj1 j hj⟩,
              hnotC_of_I _ (Finset.mem_union_right _
                ((hmemI_bit _).mpr ⟨j, hj, Or.inl ⟨hbr0, rfl⟩⟩)),
              hadj_l (by dsimp only; omega) (by dsimp only; rw [hv]; exact hbit_edge)⟩
          · have hbr0 : (encNat r0).getD j false = false := by
              cases h : (encNat r0).getD j false
              · rfl
              · exact (hbit_ne (hbr.trans h.symm)).elim
            simp only [hbr, ↓reduceIte] at hbit_edge
            exact ⟨⟨9 * j + 4, hV_bj0 j hj⟩,
              hnotC_of_I _ (Finset.mem_union_right _
                ((hmemI_bit _).mpr ⟨j, hj, Or.inr ⟨hbr0, rfl⟩⟩)),
              hadj_l (by dsimp only; omega) (by dsimp only; rw [hv]; exact hbit_edge)⟩
    · have hI_le : I.card ≤ n + b := by
        calc I.card ≤ I_var.card + I_bit.card := Finset.card_union_le _ _
          _ ≤ (Finset.range n).attach.card + (Finset.range b).attach.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = n + b := by simp
      have hsum : C.card + I.card = (Finset.univ : Finset {v // v ∈ G.vertices}).card := by
        have hu : C ∪ I = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ I)
        have hd : Disjoint C I := disjoint_sdiff_self_left
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hk : (satListToMaxMinVC l).k = 3 * n + 3 * b + m :=
        satListToMaxMinVC_k_of_ne_nil hne
      omega

/-- `SAT` OR-cross-composes into `MaxMinVC` parameterized by vertex cover number. -/
theorem orCrossComposes_SAT_MaxMinVC :
    ORCrossComposes encCNF SAT encMaxMinVC (fun x => x.graph.vertexCoverNum) MaxMinVC := by
  refine ⟨fun p => decide (p.1.numVars = p.2.numVars), satListToMaxMinVC, fun m => 2 * m + 2,
    IsPolyEquivalence.of_key SAT.computableInPolyTime_numVars, ?_, ?_⟩
  · exact Cslib.polynomiallyBounded_iff_le.mpr ⟨2, 1, fun m => by simp; omega⟩
  · exact
      { polyTime := computableInPolyTime_satListToMaxMinVC
        mem_iff := fun l hne hrel =>
          satListToMaxMinVC_mem_iff hne fun φ hφ ψ hψ =>
            of_decide_eq_true (hrel φ hφ ψ hψ)
        parameter_le := fun n l hne _ hlen => satListToMaxMinVC_vc_le hne hlen }

/-- `SAT` OR-cross-composes into `MaxMinFVS` parameterized by vertex cover number (combining
`orCrossComposes_SAT_MaxMinVC` with the Section 4 PPT `pptToMaxMinFVS`). -/
theorem orCrossComposes_SAT_MaxMinFVS :
    ORCrossComposes encCNF SAT encMaxMinFVS (fun x => x.graph.vertexCoverNum) MaxMinFVS := by
  refine ⟨fun p => decide (p.1.numVars = p.2.numVars),
    fun l => pptToMaxMinFVS (satListToMaxMinVC l), fun m => 2 * m + 4,
    IsPolyEquivalence.of_key SAT.computableInPolyTime_numVars, ?_, ?_⟩
  · exact Cslib.polynomiallyBounded_iff_le.mpr ⟨4, 1, fun m => by simp; omega⟩
  · exact
      { polyTime := computableInPolyTime_pptToMaxMinFVS.comp computableInPolyTime_satListToMaxMinVC
        mem_iff := fun l hne hrel => by
          rw [pptToMaxMinFVS_mem_iff]
          exact satListToMaxMinVC_mem_iff hne fun φ hφ ψ hψ =>
            of_decide_eq_true (hrel φ hφ ψ hψ)
        parameter_le := fun n l hne _ hlen => by
          have h1 := pptToMaxMinFVS_vc_le (satListToMaxMinVC l)
          have h2 := satListToMaxMinVC_vc_le hne hlen
          omega }

end ORCrossComposition

/-! ### Theorem 3 (`pptGMDA`, `main.tex:861-866`) -/

section Theorem3

/-- **Theorem 3 (`main.tex:861-866`, contrapositive form)**: if `MaxMinFVS` parameterized by
vertex cover number admits a polynomial compression, then `coNP ⊆ NP/poly`. -/
theorem theorem_3_coNP_subset_NPPoly_of_hasPolyCompression_MaxMinFVS
    (hcomp : HasPolyCompression encMaxMinFVS (fun x => x.graph.vertexCoverNum) MaxMinFVS)
    {δ : Type} (encC : δ ↪ List Bool) :
    coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_orCrossComposes CookLevin.SAT_npHard orCrossComposes_SAT_MaxMinFVS hcomp
    encC

/-- **Theorem 3 (`main.tex:861-866`, `NP ⊆ coNP/poly` form)**: if `MaxMinFVS` parameterized by
vertex cover number admits a polynomial compression, then `NP ⊆ coNP/poly`. -/
theorem theorem_3_NP_subset_coNPPoly_of_hasPolyCompression_MaxMinFVS
    (hcomp : HasPolyCompression encMaxMinFVS (fun x => x.graph.vertexCoverNum) MaxMinFVS)
    {δ : Type} (encC : δ ↪ List Bool) :
    NP encC ⊆ coNPPoly encC :=
  NP_subset_coNPPoly_of_orCrossComposes CookLevin.SAT_npHard orCrossComposes_SAT_MaxMinFVS hcomp
    encC

/-- **Theorem 3 (`main.tex:861-866`)**: unless `coNP ⊆ NP/poly`, `MaxMinFVS` parameterized by
vertex cover number does not admit a polynomial compression. -/
theorem theorem_3_not_hasPolyCompression_MaxMinFVS {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyCompression encMaxMinFVS (fun x => x.graph.vertexCoverNum) MaxMinFVS :=
  not_hasPolyCompression_of_orCrossComposes CookLevin.SAT_npHard orCrossComposes_SAT_MaxMinFVS hcoNP

/-- **Theorem 3 (`main.tex:861-866`, polynomial kernel corollary)**: unless `coNP ⊆ NP/poly`,
`MaxMinFVS` parameterized by vertex cover number does not admit a polynomial kernel. -/
theorem theorem_3_not_hasPolyKernel_MaxMinFVS {δ : Type} {encC : δ ↪ List Bool}
    (hcoNP : ¬ coNP encC ⊆ NPPoly encC) :
    ¬ HasPolyKernel encMaxMinFVS (fun x => x.graph.vertexCoverNum) MaxMinFVS :=
  not_hasPolyKernel_of_orCrossComposes CookLevin.SAT_npHard orCrossComposes_SAT_MaxMinFVS hcoNP

/-- **Theorem 3 (`PH ≠ Σ₃` form)**: unless the polynomial hierarchy collapses to `Σ₃`,
`MaxMinFVS` parameterized by vertex cover number admits neither a polynomial compression nor a
polynomial kernel. -/
theorem theorem_3_not_hasPolyCompression_of_PH_ne_SigmaP_three {δ : Type} {encC : δ ↪ List Bool}
    (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ HasPolyCompression encMaxMinFVS (fun x => x.graph.vertexCoverNum) MaxMinFVS :=
  not_hasPolyCompression_of_orCrossComposes_of_PH_ne_SigmaP_three
    CookLevin.SAT_npHard orCrossComposes_SAT_MaxMinFVS hPH

end Theorem3

end Papers.arxiv_2208_01953
