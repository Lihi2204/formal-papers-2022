module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Regularity.TwoColorSzemeredi
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2208_08350.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Degree Concentration, Blue Pancyclicity, and Short Red Cycles in Structured Colorings

This module establishes the first half of the extremal analysis for two-edge-colored `n`-fit
graphs admitting a monochromatic cross-bipartite pair `(V₁, V₂)` of size `≈ 0.99 * n` in
Tomasz Łuczak, Joanna Polcyn, and Zahra Rahimi, *On the restricted size Ramsey number for a pair
of cycles* (`arXiv:2208.08350v1`, Section 5):

- Degree concentration into `V₁` and `V₂` outside at most one special vertex (`claim_degree`).
- Pseudorandomness-to-uniformity and cross-pair strong uniformity for `n`-fit color subgraphs
  (`isUniform_of_isNFit_edgeLabeling`, `isStronglyUniform_of_isNFit_cross`).
- Monochromatic blue cycles of all lengths `3 ≤ ℓ ≤ n` whenever some vertex has `≥ n ^ 0.9` blue
  neighbors in both `V₁` and `V₂` (`claim_bluecycle`).
- The red-dense vertex sets `redDenseSet` (`W_i`), their structural inclusions, short/medium red
  cycles (`3 ≤ ℓ ≤ ⌊0.97 * n⌋₊`), and the starting cycle of length `≥ 0.96 * n` through an
  external vertex with two red neighbors in `W_i`.

## Main declarations

- `Papers.arxiv_2208_08350.claim_degree`
- `Papers.arxiv_2208_08350.isUniform_of_isNFit_edgeLabeling`
- `Papers.arxiv_2208_08350.isStronglyUniform_of_isNFit_cross`
- `Papers.arxiv_2208_08350.claim_bluecycle`
- `Papers.arxiv_2208_08350.redDenseSet` (with `_def`, `mem_redDenseSet`)
- `Papers.arxiv_2208_08350.redDenseSet_structure_of_no_blue_hub`
- `Papers.arxiv_2208_08350.exists_short_red_cycle_of_isNFit`
- `Papers.arxiv_2208_08350.exists_external_base_red_cycle_of_isNFit`

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`), Section 5:
  - Claim 5.1 (lines 639–666): `claim_degree`.
  - Claim 5.2 (lines 676–687): `isStronglyUniform_of_isNFit_cross`,
    `claim_bluecycle`.
  - Eq. (5.1) and lines 689–716: `redDenseSet`,
    `redDenseSet_structure_of_no_blue_hub`, `exists_short_red_cycle_of_isNFit`,
    `exists_external_base_red_cycle_of_isNFit`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Asymptotic Fractional-Power Bounds -/

section Asymptotics

private lemma rpow_zero_point_nine_le {n : ℕ} (hn : 10 ^ 80 ≤ n) :
    (n : ℝ) ^ (0.9 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (10 : ℕ) ≠ 0)]
  rw [← Real.rpow_natCast ((n : ℝ) ^ (0.9 : ℝ)) 10, ← Real.rpow_mul hn0]
  rw [show (0.9 : ℝ) * (10 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  have h1 : (1 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) ^ 10 * n := by nlinarith
  have h9 : (0 : ℝ) ≤ (n : ℝ) ^ 9 := by positivity
  calc (n : ℝ) ^ 9 = 1 * (n : ℝ) ^ 9 := (one_mul _).symm
    _ ≤ ((1 / 10 ^ 8 : ℝ) ^ 10 * n) * (n : ℝ) ^ 9 := mul_le_mul_of_nonneg_right h1 h9
    _ = (1 / 10 ^ 8 : ℝ) ^ 10 * (n : ℝ) ^ 10 := by ring

private lemma le_rpow_zero_point_nine {n : ℕ} (hn : 10 ^ 80 ≤ n) :
    (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (10 : ℕ) ≠ 0)]
  rw [← Real.rpow_natCast ((n : ℝ) ^ (0.9 : ℝ)) 10, ← Real.rpow_mul hn0]
  rw [show (0.9 : ℝ) * (10 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
  have h1 : (10 ^ 6 : ℝ) ^ 10 ≤ n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ hn1
  nlinarith

private lemma rpow_zero_point_seven_le {n : ℕ} (hn : 10 ^ 80 ≤ n) :
    (n : ℝ) ^ (0.7 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num : 1 ≤ 10 ^ 80) hn
  exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (0.7 : ℝ) ≤ 0.9)).trans
    (rpow_zero_point_nine_le hn)

private lemma rpow_one_point_seven_le_sq {n : ℕ} (hn : 10 ^ 80 ≤ n) :
    (n : ℝ) ^ (1.7 : ℝ) ≤ (1 / 10 ^ 16 : ℝ) * (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (10 : ℕ) ≠ 0)]
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1.7 : ℝ)) 10, ← Real.rpow_mul hn0]
  rw [show (1.7 : ℝ) * (10 : ℕ) = (17 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hsq : (10 ^ 160 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hcub : (1 : ℝ) ≤ (1 / 10 ^ 16 : ℝ) ^ 10 * (n : ℝ) ^ 3 := by nlinarith
  have h17 : (0 : ℝ) ≤ (n : ℝ) ^ 17 := by positivity
  calc (n : ℝ) ^ 17 = 1 * (n : ℝ) ^ 17 := (one_mul _).symm
    _ ≤ ((1 / 10 ^ 16 : ℝ) ^ 10 * (n : ℝ) ^ 3) * (n : ℝ) ^ 17 :=
      mul_le_mul_of_nonneg_right hcub h17
    _ = (1 / 10 ^ 16 : ℝ) ^ 10 * ((n : ℝ) ^ 2) ^ 10 := by ring

private lemma rpow_one_point_seven_le_rpow_sq {n : ℕ} (hn : 10 ^ 80 ≤ n) :
    (n : ℝ) ^ (1.7 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ)) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (10 : ℕ) ≠ 0)]
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1.7 : ℝ)) 10, ← Real.rpow_mul hn0]
  rw [show (1.7 : ℝ) * (10 : ℕ) = (17 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, ← pow_mul]
  rw [← Real.rpow_natCast ((n : ℝ) ^ (0.9 : ℝ)) 20, ← Real.rpow_mul hn0]
  rw [show (0.9 : ℝ) * (20 : ℕ) = (18 : ℕ) by norm_num, Real.rpow_natCast]
  have h1 : (1 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) ^ 10 * n := by nlinarith
  have h17 : (0 : ℝ) ≤ (n : ℝ) ^ 17 := by positivity
  calc (n : ℝ) ^ 17 = 1 * (n : ℝ) ^ 17 := (one_mul _).symm
    _ ≤ ((1 / 10 ^ 8 : ℝ) ^ 10 * n) * (n : ℝ) ^ 17 := mul_le_mul_of_nonneg_right h1 h17
    _ = (1 / 10 ^ 8 : ℝ) ^ 10 * (n : ℝ) ^ 18 := by ring

private lemma card_univ_isNFit_real {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsNFit n G) :
    (Fintype.card V : ℝ) = 2 * (n : ℝ) - 1 := by
  rw [hG.card_verts, Nat.cast_sub (by have := hG.one_le; omega)]
  push_cast; ring

private lemma card_finset_le_two_mul {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsNFit n G) (S : Finset V) :
    (#S : ℝ) ≤ 2 * (n : ℝ) - 1 := by
  have h : (#S : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  rwa [card_univ_isNFit_real hG] at h

private lemma card_inter_sdiff_add_le {V : Type*} [DecidableEq V] (N S F : Finset V) :
    #(N ∩ S) ≤ #(N ∩ (S \ F)) + #F := by
  have hsub : N ∩ S ⊆ (N ∩ (S \ F)) ∪ F := fun x hx ↦ by
    rw [mem_inter] at hx
    by_cases hxf : x ∈ F
    · exact mem_union_right _ hxf
    · exact mem_union_left _ (mem_inter.mpr ⟨hx.1, mem_sdiff.mpr ⟨hx.2, hxf⟩⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

end Asymptotics

/-! ### 2. Cycle Embedding and Path-Closing Helpers -/

section CycleHelpers

private lemma isCycle_cons_of_isPath {V : Type*} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) (hadj : H.Adj v u) (hlen : 2 ≤ p.length) :
    (Walk.cons hadj p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, ?_⟩
  rcases p with _ | ⟨h₁, p₁⟩
  · simp at hlen
  · rcases p₁ with _ | ⟨h₂, q⟩
    · simp at hlen
    · rename_i x y
      let p_tail : H.Walk x v := Walk.cons h₂ q
      change s(v, u) ∉ (Walk.cons h₁ p_tail).edges
      rw [Walk.edges_cons, List.mem_cons]
      have hnodup := hp.support_nodup
      change (u :: p_tail.support).Nodup at hnodup
      rw [List.nodup_cons] at hnodup
      rintro (hhead | htail)
      · rw [Sym2.eq_iff] at hhead
        rcases hhead with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact H.ne_of_adj hadj rfl
        · have hnodup₂ := hnodup.2
          simp only [p_tail, Walk.support_cons, List.nodup_cons] at hnodup₂
          exact hnodup₂.1 q.end_mem_support
      · have he_swap : s(u, v) ∈ p_tail.edges := by rwa [Sym2.eq_swap]
        exact hnodup.1 (Walk.fst_mem_support_of_mem_edges p_tail he_swap)

private lemma cycleGraph_isContained_of_isPath_adj {V : Type*} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) (hadj : H.Adj v u) (hlen : 2 ≤ p.length) :
    cycleGraph (p.length + 1) ⊑ H := by
  rw [cycleGraph_isContained_iff (by omega)]
  exact ⟨v, Walk.cons hadj p, isCycle_cons_of_isPath hp hadj hlen, by simp⟩

private lemma exists_fin_embedding_of_isPath_adj_eq {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v : V} {p : H.Walk u v} {ℓ : ℕ} [NeZero ℓ]
    (hp : p.IsPath) (hadj : H.Adj v u) (hlen : 2 ≤ p.length) (heq : p.length + 1 = ℓ) :
    ∃ f : Fin ℓ ↪ V,
      (∀ i : Fin ℓ, H.Adj (f i) (f (i + 1))) ∧ univ.image f = p.support.toFinset := by
  subst heq
  let c : H.Walk v v := Walk.cons hadj p
  have hc : c.IsCycle := isCycle_cons_of_isPath hp hadj hlen
  have hclen : c.length = p.length + 1 := by simp [c]
  have hinj : Function.Injective (fun i : Fin (p.length + 1) ↦ c.getVert i.val) := by
    intro i j hij
    have hi : i.val ≤ c.length - 1 := by rw [hclen]; omega
    have hj : j.val ≤ c.length - 1 := by rw [hclen]; omega
    exact Fin.ext (hc.getVert_injOn' hi hj hij)
  let f : Fin (p.length + 1) ↪ V := ⟨fun i ↦ c.getVert i.val, hinj⟩
  have hone_val : ((1 : Fin (p.length + 1)).val) = 1 := by
    change 1 % (p.length + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases hlt : i.val + 1 < p.length + 1
    · have hval : (i + 1 : Fin (p.length + 1)).val = i.val + 1 := by
        rw [Fin.add_def]
        simp only [hone_val]
        exact Nat.mod_eq_of_lt hlt
      dsimp [f]
      rw [hval]
      exact c.adj_getVert_succ (by rw [hclen]; omega)
    · have hi_eq : i.val = p.length := by omega
      have hval : (i + 1 : Fin (p.length + 1)).val = 0 := by
        rw [Fin.add_def]
        simp only [hone_val, hi_eq, Nat.mod_self]
      dsimp [f]
      rw [hi_eq, hval, Walk.getVert_zero, show p.length = c.length - 1 by rw [hclen]; omega]
      exact c.adj_penultimate hc.not_nil
  · apply eq_of_subset_of_card_le
    · intro z hz
      rw [mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      rw [List.mem_toFinset]
      have hmem : f i ∈ c.support := Walk.getVert_mem_support c i.val
      simp only [c, Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with hfv | hmem
      · rw [hfv]; exact p.end_mem_support
      · exact hmem
    · rw [card_image_of_injective _ f.injective, card_fin,
        List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

private lemma card_interedges_eq_sum_deg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) :
    #(H.interedges A B) = ∑ x ∈ A, #(H.neighborFinset x ∩ B) := by
  let f : V → V ↪ V × V := fun x ↦ ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have heq : H.interedges A B = A.biUnion fun x ↦ (H.neighborFinset x ∩ B).map (f x) := by
    ext ⟨x, y⟩
    simp only [f, mem_interedges_iff, mem_biUnion, mem_map, mem_inter, mem_neighborFinset]
    exact ⟨fun ⟨hx, hy, hxy⟩ ↦ ⟨x, hx, y, ⟨hxy, hy⟩, rfl⟩,
      fun ⟨_, hx, _, ⟨hxy, hy⟩, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hx, hy, hxy⟩⟩
  rw [heq, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦ card_map _
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [f, mem_map] at ha hb
    obtain ⟨_, _, ha'⟩ := ha
    obtain ⟨_, _, hb'⟩ := hb
    exact hxy ((Prod.mk.inj ha').1.trans (Prod.mk.inj hb').1.symm)

private lemma fin2_eq_or_eq {c₀ c₁ x : Fin 2} (hc : c₀ ≠ c₁) : x = c₀ ∨ x = c₁ := by
  fin_cases c₀ <;> fin_cases c₁ <;> fin_cases x <;> simp_all

private lemma card_neighborFinset_labelGraph_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {c₀ c₁ : Fin 2} (hc : c₀ ≠ c₁) (v : V) (S : Finset V) :
    #((C.labelGraph c₀).neighborFinset v ∩ S) + #((C.labelGraph c₁).neighborFinset v ∩ S) =
      #(G.neighborFinset v ∩ S) := by
  have hunion : (C.labelGraph c₀).neighborFinset v ∩ S ∪
      ((C.labelGraph c₁).neighborFinset v ∩ S) = G.neighborFinset v ∩ S := by
    ext u
    simp only [mem_union, mem_inter, mem_neighborFinset, EdgeLabeling.labelGraph_adj]
    refine ⟨fun h ↦ ?_, fun ⟨hvu, huS⟩ ↦ ?_⟩
    · rcases h with ⟨⟨hvu, _⟩, huS⟩ | ⟨⟨hvu, _⟩, huS⟩ <;> exact ⟨hvu, huS⟩
    · rcases fin2_eq_or_eq hc (x := C ⟨s(v, u), hvu⟩) with h0 | h1
      · exact Or.inl ⟨⟨hvu, h0⟩, huS⟩
      · exact Or.inr ⟨⟨hvu, h1⟩, huS⟩
  have hdisj : Disjoint ((C.labelGraph c₀).neighborFinset v ∩ S)
      ((C.labelGraph c₁).neighborFinset v ∩ S) := by
    rw [Finset.disjoint_left]
    intro u h0 h1
    simp only [mem_inter, mem_neighborFinset, EdgeLabeling.labelGraph_adj] at h0 h1
    exact hc (h0.1.2.symm.trans h1.1.2)
  rw [← card_union_of_disjoint hdisj, hunion]

private lemma card_interedges_labelGraph_add {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {c₀ c₁ : Fin 2} (hc : c₀ ≠ c₁) (A B : Finset V) :
    #((C.labelGraph c₀).interedges A B) + #((C.labelGraph c₁).interedges A B) =
      #(G.interedges A B) := by
  classical
  have hunion : (C.labelGraph c₀).interedges A B ∪ (C.labelGraph c₁).interedges A B =
      G.interedges A B := by
    ext ⟨x, y⟩
    simp only [mem_interedges_iff, mem_union, EdgeLabeling.labelGraph_adj]
    refine ⟨fun h ↦ ?_, fun ⟨hx, hy, hxy⟩ ↦ ?_⟩
    · rcases h with ⟨hx, hy, hxy, _⟩ | ⟨hx, hy, hxy, _⟩ <;> exact ⟨hx, hy, hxy⟩
    · rcases fin2_eq_or_eq hc (x := C ⟨s(x, y), hxy⟩) with h0 | h1
      · exact Or.inl ⟨hx, hy, hxy, h0⟩
      · exact Or.inr ⟨hx, hy, hxy, h1⟩
  have hdisj : Disjoint ((C.labelGraph c₀).interedges A B)
      ((C.labelGraph c₁).interedges A B) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h0 h1
    simp only [mem_interedges_iff, EdgeLabeling.labelGraph_adj] at h0 h1
    exact hc (h0.2.2.2.symm.trans h1.2.2.2)
  rw [← card_union_of_disjoint hdisj, hunion]

end CycleHelpers

/-! ### 3. Degree Concentration into `V₁` and `V₂` -/

section ClaimDegree

private lemma deg_concentration_of_bad_left {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hn : 10 ^ 80 ≤ n) (hG : IsNFit n G) (hdisj : Disjoint V₁ V₂)
    (hV₁ : (0.99 : ℝ) * n - 1 ≤ #V₁) (hV₂ : (0.99 : ℝ) * n - 1 ≤ #V₂)
    {v w : V} (hvw : v ≠ w) (hw : (#(G.neighborFinset w ∩ V₁) : ℝ) < (0.23 : ℝ) * n) :
    (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₁) ∧
      (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₂) := by
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ (0.7 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * n := rpow_zero_point_seven_le hn
  have hcardV : (#(univ : Finset V) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [card_univ]; exact card_univ_isNFit_real hG
  have hcommon := abs_sub_le_iff.mp (hG.common_neighbors hvw)
  have hInt_lb : (0.498 : ℝ) * n ≤ #(G.neighborFinset v ∩ G.neighborFinset w) := by linarith
  have hInt_ub : (#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) ≤ (0.502 : ℝ) * n := by linarith
  let W : Finset V := univ \ (V₁ ∪ V₂)
  have hW_card : (#W : ℝ) ≤ (0.02 : ℝ) * n + 1 := by
    have hunion : #(V₁ ∪ V₂) = #V₁ + #V₂ := card_union_of_disjoint hdisj
    have hsub : #W + #(V₁ ∪ V₂) = #(univ : Finset V) :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have hsub_r : (#W : ℝ) + (#V₁ + #V₂) = 2 * (n : ℝ) - 1 := by
      have : (#W : ℝ) + #(V₁ ∪ V₂) = #(univ : Finset V) := by exact_mod_cast hsub
      have hu_r : (#(V₁ ∪ V₂) : ℝ) = #V₁ + #V₂ := by exact_mod_cast hunion
      linarith
    linarith
  have hcov₂ : G.neighborFinset v ∩ G.neighborFinset w ⊆
      (G.neighborFinset v ∩ V₂) ∪ (G.neighborFinset w ∩ V₁) ∪ W := by
    intro x hx
    rw [mem_inter] at hx
    by_cases hx₂ : x ∈ V₂
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx.1, hx₂⟩))
    · by_cases hx₁ : x ∈ V₁
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx.2, hx₁⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ x, by simp [hx₁, hx₂]⟩)
  have hcard₂_r : (#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) ≤
      #(G.neighborFinset v ∩ V₂) + #(G.neighborFinset w ∩ V₁) + #W := by
    exact_mod_cast (card_le_card hcov₂).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hv₂ : (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₂) := by linarith
  have hdeg_v : (n : ℝ) + 1 ≤ #(G.neighborFinset v) := by
    rw [card_neighborFinset_eq_degree]; exact_mod_cast hG.min_deg v
  have hdeg_w : (n : ℝ) + 1 ≤ #(G.neighborFinset w) := by
    rw [card_neighborFinset_eq_degree]; exact_mod_cast hG.min_deg w
  have hu_ie_r : (#(G.neighborFinset v ∪ G.neighborFinset w) : ℝ) +
      #(G.neighborFinset v ∩ G.neighborFinset w) =
      #(G.neighborFinset v) + #(G.neighborFinset w) := by
    exact_mod_cast card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have hcov₁ : G.neighborFinset v ∪ G.neighborFinset w ⊆
      (G.neighborFinset v ∩ V₁) ∪ (G.neighborFinset w ∩ V₁) ∪ (univ \ V₁) := by
    intro x hx
    by_cases hx₁ : x ∈ V₁
    · rcases mem_union.mp hx with hxv | hxw
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hxv, hx₁⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hxw, hx₁⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ x, hx₁⟩)
  have hcompl₁ : (#(univ \ V₁) : ℝ) ≤ (1.01 : ℝ) * n := by
    have hs : (#(univ \ V₁) : ℝ) + #V₁ = #(univ : Finset V) := by
      exact_mod_cast card_sdiff_add_card_eq_card (subset_univ V₁)
    linarith
  have hcard₁_r : (#(G.neighborFinset v ∪ G.neighborFinset w) : ℝ) ≤
      #(G.neighborFinset v ∩ V₁) + #(G.neighborFinset w ∩ V₁) + #(univ \ V₁) := by
    exact_mod_cast (card_le_card hcov₁).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  exact ⟨by linarith, hv₂⟩

/-- In an `n`-fit graph `G` with `n` sufficiently large, for any two disjoint vertex subsets `V₁`
and `V₂` of size at least `0.99 * n - 1`, at most one vertex of `G` has fewer than `0.23 * n`
neighbors in `V₁` or fewer than `0.23 * n` neighbors in `V₂`. -/
theorem claim_degree :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V},
      n₀ ≤ n → IsNFit n G → Disjoint V₁ V₂ →
      (0.99 : ℝ) * n - 1 ≤ #V₁ → (0.99 : ℝ) * n - 1 ≤ #V₂ →
      #(univ.filter fun v ↦
        (#(G.neighborFinset v ∩ V₁) : ℝ) < (0.23 : ℝ) * n ∨
          (#(G.neighborFinset v ∩ V₂) : ℝ) < (0.23 : ℝ) * n) ≤ 1 := by
  refine ⟨10 ^ 80, fun {n V} _ _ G _ {V₁ V₂} hn hG hdisj hV₁ hV₂ ↦ ?_⟩
  rw [Finset.card_le_one]
  intro v hv w hw
  by_contra hvw
  rw [mem_filter] at hv hw
  rcases hw.2 with hw₁ | hw₂
  · have hv_good := deg_concentration_of_bad_left hn hG hdisj hV₁ hV₂ hvw hw₁
    rcases hv.2 with hv₁ | hv₂ <;> linarith
  · have hv_good := deg_concentration_of_bad_left hn hG hdisj.symm hV₂ hV₁ hvw hw₂
    rcases hv.2 with hv₁ | hv₂ <;> linarith

end ClaimDegree

/-! ### 4. Pseudorandomness-to-Uniformity and Blue Pancyclicity -/

section BlueCycles

/-- In a two-edge-colored `n`-fit graph `G` (`n ≥ 10 ^ 80`), if `A` and `B` are disjoint vertex
sets of size at least `0.45 * n` such that every vertex of `A` sends at most `n ^ 0.9` edges of
the opposite color `c₁` into `B`, then `(A, B)` is `(1 / 2000)`-uniform in `C.labelGraph c₀` with
edge density within `1 / 10000` of `1 / 2`. -/
theorem isUniform_of_isNFit_edgeLabeling {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {c₀ c₁ : Fin 2} (hc : c₀ ≠ c₁) {A B : Finset V}
    (hn : 10 ^ 80 ≤ n) (hG : IsNFit n G)
    (hA : (0.45 : ℝ) * n ≤ #A) (hB : (0.45 : ℝ) * n ≤ #B)
    (hsparse : ∀ x ∈ A, (#((C.labelGraph c₁).neighborFinset x ∩ B) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ)) :
    (C.labelGraph c₀).IsUniform (1 / 2000 : ℝ) A B ∧
      |(((C.labelGraph c₀).edgeDensity A B : ℚ) : ℝ) - 1 / 2| ≤ 1 / 10000 := by
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpow9 : (n : ℝ) ^ (0.9 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * n := rpow_zero_point_nine_le hn
  have hrpow17 : (n : ℝ) ^ (1.7 : ℝ) ≤ (1 / 10 ^ 16 : ℝ) * (n : ℝ) ^ 2 :=
    rpow_one_point_seven_le_sq hn
  have hdens_sub : ∀ {A' B' : Finset V}, A' ⊆ A → B' ⊆ B →
      (#A : ℝ) * (1 / 2000 : ℝ) ≤ #A' → (#B : ℝ) * (1 / 2000 : ℝ) ≤ #B' →
      |(((C.labelGraph c₀).edgeDensity A' B' : ℚ) : ℝ) - 1 / 2| ≤ 1 / 10000 := by
    intro A' B' hA' hB' hA'c hB'c
    have hA'_lb : (1 / 5000 : ℝ) * n ≤ #A' := by linarith
    have hB'_lb : (1 / 5000 : ℝ) * n ≤ #B' := by linarith
    have hA'_pos : (0 : ℝ) < #A' := by linarith
    have hB'_pos : (0 : ℝ) < #B' := by linarith
    have hprod_pos : (0 : ℝ) < (#A' : ℝ) * #B' := mul_pos hA'_pos hB'_pos
    have hprod_lb : (1 / 25000000 : ℝ) * (n : ℝ) ^ 2 ≤ (#A' : ℝ) * #B' := by nlinarith
    have hG_ie := hG.interedges_bound A' B'
    have hadd : (#((C.labelGraph c₀).interedges A' B') : ℝ) +
        #((C.labelGraph c₁).interedges A' B') = #(G.interedges A' B') := by
      exact_mod_cast card_interedges_labelGraph_add C hc A' B'
    have hc₁_ub :
        (#((C.labelGraph c₁).interedges A' B') : ℝ) ≤ (#A' : ℝ) * (n : ℝ) ^ (0.9 : ℝ) := by
      rw [card_interedges_eq_sum_deg, Nat.cast_sum]
      calc ∑ x ∈ A', (#((C.labelGraph c₁).neighborFinset x ∩ B') : ℝ)
          ≤ ∑ _x ∈ A', (n : ℝ) ^ (0.9 : ℝ) := by
            refine sum_le_sum fun x hx ↦ ?_
            have hsub : (C.labelGraph c₁).neighborFinset x ∩ B' ⊆
                (C.labelGraph c₁).neighborFinset x ∩ B :=
              inter_subset_inter_left hB'
            exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hsparse x (hA' hx))
        _ = (#A' : ℝ) * (n : ℝ) ^ (0.9 : ℝ) := by rw [sum_const, nsmul_eq_mul]
    have hc₁_small :
        (#A' : ℝ) * (n : ℝ) ^ (0.9 : ℝ) ≤ (1 / 20000 : ℝ) * ((#A' : ℝ) * #B') := by
      have : (n : ℝ) ^ (0.9 : ℝ) ≤ (1 / 20000 : ℝ) * #B' := by linarith
      nlinarith
    have hrpow_small : (n : ℝ) ^ (1.7 : ℝ) ≤ (1 / 20000 : ℝ) * ((#A' : ℝ) * #B') := by linarith
    have hG_bounds := abs_sub_le_iff.mp hG_ie
    have hc₀_diff : |(#((C.labelGraph c₀).interedges A' B') : ℝ) - (#A' : ℝ) * #B' / 2| ≤
        (1 / 10000 : ℝ) * ((#A' : ℝ) * #B') := by
      rw [abs_sub_le_iff]
      have hnonneg : (0 : ℝ) ≤ #((C.labelGraph c₁).interedges A' B') := Nat.cast_nonneg _
      constructor <;> linarith
    rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_natCast]
    have hdiv_eq : (#((C.labelGraph c₀).interedges A' B') : ℝ) / ((#A' : ℝ) * #B') - 1 / 2 =
        ((#((C.labelGraph c₀).interedges A' B') : ℝ) - (#A' : ℝ) * #B' / 2) /
          ((#A' : ℝ) * #B') := by
      field_simp
    rw [hdiv_eq, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    exact hc₀_diff
  have hbase : |(((C.labelGraph c₀).edgeDensity A B : ℚ) : ℝ) - 1 / 2| ≤ 1 / 10000 :=
    hdens_sub Subset.rfl Subset.rfl
      (by nlinarith [Nat.cast_nonneg (α := ℝ) #A])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) #B])
  refine ⟨fun A' hA' B' hB' hA'c hB'c ↦ ?_, hbase⟩
  have hsub := hdens_sub hA' hB' hA'c hB'c
  have htri : |(((C.labelGraph c₀).edgeDensity A' B' : ℚ) : ℝ) -
      ((C.labelGraph c₀).edgeDensity A B : ℚ)| ≤ 1 / 5000 := by
    calc |(((C.labelGraph c₀).edgeDensity A' B' : ℚ) : ℝ) -
          ((C.labelGraph c₀).edgeDensity A B : ℚ)|
        = |((((C.labelGraph c₀).edgeDensity A' B' : ℚ) : ℝ) - 1 / 2) -
            ((((C.labelGraph c₀).edgeDensity A B : ℚ) : ℝ) - 1 / 2)| := by ring_nf
      _ ≤ |(((C.labelGraph c₀).edgeDensity A' B' : ℚ) : ℝ) - 1 / 2| +
            |(((C.labelGraph c₀).edgeDensity A B : ℚ) : ℝ) - 1 / 2| := abs_sub _ _
      _ ≤ 1 / 10000 + 1 / 10000 := add_le_add hsub hbase
      _ = 1 / 5000 := by norm_num
  linarith

/-- In a two-edge-colored `n`-fit graph `G` (`n ≥ 10 ^ 80`), if `A` and `B` are disjoint vertex
sets of size at least `0.98 * n` such that every `G`-edge between `A` and `B` has color `c` and
every vertex in `A` (resp. `B`) has at least `0.22 * n` `G`-neighbors in `B` (resp. `A`), then
`(A, B)` is strongly `(1 / 1000)`-uniform in `C.labelGraph c` with edge density at least `2 / 5`. -/
theorem isStronglyUniform_of_isNFit_cross {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2)) {c : Fin 2}
    {A B : Finset V} (hn : 10 ^ 80 ≤ n) (hG : IsNFit n G) (hdisj : Disjoint A B)
    (hA : (0.98 : ℝ) * n ≤ #A) (hB : (0.98 : ℝ) * n ≤ #B)
    (hcross : ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → G.Adj u v → (C.labelGraph c).Adj u v)
    (hdegA : ∀ u ∈ A, (0.22 : ℝ) * n ≤ #(G.neighborFinset u ∩ B))
    (hdegB : ∀ v ∈ B, (0.22 : ℝ) * n ≤ #(G.neighborFinset v ∩ A)) :
    (C.labelGraph c).IsStronglyUniform (1 / 1000 : ℝ) A B ∧
      (2 / 5 : ℝ) ≤ ((C.labelGraph c).edgeDensity A B : ℝ) := by
  let c' : Fin 2 := if c = 0 then 1 else 0
  have hc : c ≠ c' := by fin_cases c <;> decide
  have hzero : ∀ x ∈ A, (#((C.labelGraph c').neighborFinset x ∩ B) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by
    intro x hx
    have hempty : (C.labelGraph c').neighborFinset x ∩ B = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_inter, mem_neighborFinset] at hy
      have hxyc : (C.labelGraph c).Adj x y := hcross hx hy.2 (C.labelGraph_le hy.1)
      have hy1 := hy.1
      rw [EdgeLabeling.labelGraph_adj] at hxyc hy1
      exact hc (hxyc.2.symm.trans hy1.2)
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hunif, hdens⟩ := isUniform_of_isNFit_edgeLabeling C hc hn hG
    (by linarith) (by linarith) hzero
  have hd_ub : (((C.labelGraph c).edgeDensity A B : ℚ) : ℝ) ≤ 0.51 := by
    linarith [(abs_sub_le_iff.mp hdens).1]
  have hd_lb : (2 / 5 : ℝ) ≤ (((C.labelGraph c).edgeDensity A B : ℚ) : ℝ) := by
    linarith [(abs_sub_le_iff.mp hdens).2]
  have hcard_ub : (#A : ℝ) + #B ≤ 2 * (n : ℝ) := by
    have hun := card_finset_le_two_mul hG (A ∪ B)
    have hu_r : (#(A ∪ B) : ℝ) = #A + #B := by exact_mod_cast card_union_of_disjoint hdisj
    linarith
  refine ⟨(C.labelGraph c).isStronglyUniform_iff _ _ _ |>.mpr
    ⟨hdisj, hunif.mono (by norm_num), ?_, ?_⟩, hd_lb⟩
  · intro u hu
    have heq : (C.labelGraph c).neighborFinset u ∩ B = G.neighborFinset u ∩ B := by
      ext v; simp only [mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨C.labelGraph_le h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hcross hu h2 h1, h2⟩⟩
    rw [heq]
    have hBu : (#B : ℝ) ≤ 1.02 * n := by linarith
    have h1 : (((C.labelGraph c).edgeDensity A B : ℚ) : ℝ) * #B / 10 ≤ 0.51 * (1.02 * n) / 10 := by
      have hd0 : (0 : ℝ) ≤ ((C.labelGraph c).edgeDensity A B : ℝ) := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) #B]
    linarith [hdegA u hu]
  · intro v hv
    have heq : (C.labelGraph c).neighborFinset v ∩ A = G.neighborFinset v ∩ A := by
      ext u; simp only [mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨C.labelGraph_le h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(hcross h2 hv h1.symm).symm, h2⟩⟩
    rw [heq]
    have hAu : (#A : ℝ) ≤ 1.02 * n := by linarith
    have h1 : (((C.labelGraph c).edgeDensity A B : ℚ) : ℝ) * #A / 10 ≤ 0.51 * (1.02 * n) / 10 := by
      have hd0 : (0 : ℝ) ≤ ((C.labelGraph c).edgeDensity A B : ℝ) := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) #A]
    linarith [hdegB v hv]

/-- In a two-edge-colored `n`-fit graph `G` (`n` sufficiently large), if `V₁` and `V₂` are
disjoint vertex sets of size at least `0.99 * n - 1` with all `G`-edges between `V₁` and `V₂` of
color `c`, and some vertex `w` has at least `n ^ 0.9` neighbors of color `c` in both `V₁` and
`V₂`, then `C.labelGraph c` contains `cycleGraph ℓ` for every `3 ≤ ℓ ≤ n`. -/
theorem claim_bluecycle :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
      {V₁ V₂ : Finset V} {c : Fin 2},
      n₀ ≤ n → IsNFit n G → Disjoint V₁ V₂ →
      (0.99 : ℝ) * n - 1 ≤ #V₁ → (0.99 : ℝ) * n - 1 ≤ #V₂ →
      (∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → G.Adj u v → (C.labelGraph c).Adj u v) →
      (∃ w : V, (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c).neighborFinset w ∩ V₁) ∧
        (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c).neighborFinset w ∩ V₂)) →
      ∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ → ℓ ≤ n → cycleGraph ℓ ⊑ C.labelGraph c := by
  obtain ⟨n_deg, hdeg_claim⟩ := claim_degree
  obtain ⟨n_path, hpath⟩ := exists_walk_isPath_of_isStronglyUniform_le
    (ε := (1 / 1000 : ℝ)) (d₀ := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨max (max (10 ^ 80) n_deg) (4 * n_path), ?_⟩
  intro n V _ _ G _ C V₁ V₂ c hn hG hdisj hV₁ hV₂ hcross ⟨w, hw₁, hw₂⟩ ℓ hℓ3 hℓn
  have hn80 : 10 ^ 80 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_deg : n_deg ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_path : 4 * n_path ≤ n := le_trans (le_max_right _ _) hn
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn80
  let B := C.labelGraph c
  by_cases hℓ_eq3 : ℓ = 3
  · subst hℓ_eq3
    let X := B.neighborFinset w ∩ V₁
    let Y := B.neighborFinset w ∩ V₂
    have hrpow6 : (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := le_rpow_zero_point_nine hn80
    have hrpow17 : (n : ℝ) ^ (1.7 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ)) ^ 2 :=
      rpow_one_point_seven_le_rpow_sq hn80
    have hXY_prod : ((n : ℝ) ^ (0.9 : ℝ)) ^ 2 ≤ (#X : ℝ) * #Y := by
      rw [sq]; exact mul_le_mul hw₁ hw₂ (by positivity) (by positivity)
    have hG_ie := (abs_sub_le_iff.mp (hG.interedges_bound X Y)).2
    have hpos_r : (0 : ℝ) < #(G.interedges X Y) := by nlinarith
    obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp (by exact_mod_cast hpos_r)
    rw [mem_interedges_iff] at hxy
    obtain ⟨hxX, hyY, hxyG⟩ := hxy
    rw [mem_inter, mem_neighborFinset] at hxX hyY
    have hxyB : B.Adj x y := hcross hxX.2 hyY.2 hxyG
    let p : B.Walk w y := Walk.cons hxX.1 (Walk.cons hxyB Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      simp [p, B.ne_of_adj hxX.1, B.ne_of_adj hyY.1, B.ne_of_adj hxyB]
    exact cycleGraph_isContained_of_isPath_adj hp hyY.1.symm (by simp [p])
  · let Bad := univ.filter fun v ↦
      (#(G.neighborFinset v ∩ V₁) : ℝ) < (0.23 : ℝ) * n ∨
        (#(G.neighborFinset v ∩ V₂) : ℝ) < (0.23 : ℝ) * n
    have hBad : #Bad ≤ 1 := hdeg_claim G hn_deg hG hdisj hV₁ hV₂
    let F := insert w Bad
    have hF_card : #F ≤ 2 := by have := card_insert_le w Bad; dsimp only [F]; omega
    let A := V₁ \ F
    let B_set := V₂ \ F
    have hAB_disj : Disjoint A B_set := hdisj.mono sdiff_subset sdiff_subset
    have hA_card : (0.98 : ℝ) * n ≤ #A := by
      have h1 : #V₁ ≤ #A + 2 := by have := le_card_sdiff F V₁; dsimp only [A]; omega
      have h1_r : (#V₁ : ℝ) ≤ #A + 2 := by exact_mod_cast h1
      linarith
    have hB_card : (0.98 : ℝ) * n ≤ #B_set := by
      have h1 : #V₂ ≤ #B_set + 2 := by have := le_card_sdiff F V₂; dsimp only [B_set]; omega
      have h1_r : (#V₂ : ℝ) ≤ #B_set + 2 := by exact_mod_cast h1
      linarith
    have hdegA : ∀ u ∈ A, (0.22 : ℝ) * n ≤ #(G.neighborFinset u ∩ B_set) := by
      intro u hu
      have hu_nb : u ∉ Bad := fun hb ↦ (mem_sdiff.mp hu).2 (mem_insert_of_mem hb)
      simp only [Bad, mem_filter, mem_univ, true_and, not_or, not_lt] at hu_nb
      have hc1 : #(G.neighborFinset u ∩ V₂) ≤ #(G.neighborFinset u ∩ B_set) + 2 :=
        (card_inter_sdiff_add_le (G.neighborFinset u) V₂ F).trans (Nat.add_le_add_left hF_card _)
      have hc1_r : (#(G.neighborFinset u ∩ V₂) : ℝ) ≤ #(G.neighborFinset u ∩ B_set) + 2 := by
        exact_mod_cast hc1
      linarith [hu_nb.2]
    have hdegB : ∀ v ∈ B_set, (0.22 : ℝ) * n ≤ #(G.neighborFinset v ∩ A) := by
      intro v hv
      have hv_nb : v ∉ Bad := fun hb ↦ (mem_sdiff.mp hv).2 (mem_insert_of_mem hb)
      simp only [Bad, mem_filter, mem_univ, true_and, not_or, not_lt] at hv_nb
      have hc1 : #(G.neighborFinset v ∩ V₁) ≤ #(G.neighborFinset v ∩ A) + 2 :=
        (card_inter_sdiff_add_le (G.neighborFinset v) V₁ F).trans (Nat.add_le_add_left hF_card _)
      have hc1_r : (#(G.neighborFinset v ∩ V₁) : ℝ) ≤ #(G.neighborFinset v ∩ A) + 2 := by
        exact_mod_cast hc1
      linarith [hv_nb.1]
    have hcross_AB : ∀ ⦃u v : V⦄, u ∈ A → v ∈ B_set → G.Adj u v → B.Adj u v :=
      fun _ _ hu hv hadj ↦ hcross (sdiff_subset hu) (sdiff_subset hv) hadj
    obtain ⟨hsu, hd_ge⟩ := isStronglyUniform_of_isNFit_cross C hn80 hG hAB_disj hA_card hB_card
      hcross_AB hdegA hdegB
    have hn_A : n_path ≤ #A := by
      have : (n_path : ℝ) ≤ #A := by
        have : (4 : ℝ) * n_path ≤ n := by exact_mod_cast hn_path
        linarith
      exact_mod_cast this
    have hn_B : n_path ≤ #B_set := by
      have : (n_path : ℝ) ≤ #B_set := by
        have : (4 : ℝ) * n_path ≤ n := by exact_mod_cast hn_path
        linarith
      exact_mod_cast this
    have hmin_ge : (0.98 : ℝ) * n ≤ (min #A #B_set : ℕ) := by
      rw [Nat.cast_min]; exact le_min hA_card hB_card
    rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hℓ4 : 4 ≤ m + m := by omega
      obtain ⟨v₁, hv₁⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #A))
      have hv₁_deg := hsu.card_neighborFinset_inter_left hv₁
      have hB_pos : (0 : ℝ) < #(B.neighborFinset v₁ ∩ B_set) := by
        have : (0 : ℝ) < (2 / 5 : ℝ) * #B_set / 10 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) #B_set]
      obtain ⟨v₂, hv₂_mem⟩ := card_pos.mp (by exact_mod_cast hB_pos)
      rw [mem_inter, mem_neighborFinset] at hv₂_mem
      have hk_odd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
      have hkub : ((m + m - 1 : ℕ) : ℝ) ≤
          2 * (1 - 2 * (1 / 1000 : ℝ) / (2 / 5 : ℝ)) * (min #A #B_set : ℕ) := by
        have h1 : ((m + m - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m + m - 1 ≤ n)
        linarith
      obtain ⟨p, hp, hplen, _⟩ :=
        hpath B hsu hd_ge hn_A hn_B hv₁ hv₂_mem.2 hk_odd (by omega) hkub
      have hcyc := cycleGraph_isContained_of_isPath_adj hp hv₂_mem.1.symm (by omega)
      rwa [hplen, show m + m - 1 + 1 = m + m by omega] at hcyc
    · have hℓ5 : 5 ≤ 2 * m + 1 := by omega
      have hrpow6 : (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := le_rpow_zero_point_nine hn80
      have hwA_pos : 0 < #(B.neighborFinset w ∩ A) := by
        have hc1 := (card_inter_sdiff_add_le (B.neighborFinset w) V₁ F).trans
          (Nat.add_le_add_left hF_card _)
        have h3 : 3 ≤ #(B.neighborFinset w ∩ V₁) := by
          exact_mod_cast (by linarith : (3 : ℝ) ≤ #(B.neighborFinset w ∩ V₁))
        dsimp only [A]; omega
      have hwB_pos : 0 < #(B.neighborFinset w ∩ B_set) := by
        have hc1 := (card_inter_sdiff_add_le (B.neighborFinset w) V₂ F).trans
          (Nat.add_le_add_left hF_card _)
        have h3 : 3 ≤ #(B.neighborFinset w ∩ V₂) := by
          exact_mod_cast (by linarith : (3 : ℝ) ≤ #(B.neighborFinset w ∩ V₂))
        dsimp only [B_set]; omega
      obtain ⟨v₁, hv₁_mem⟩ := card_pos.mp hwA_pos
      obtain ⟨v₂, hv₂_mem⟩ := card_pos.mp hwB_pos
      rw [mem_inter, mem_neighborFinset] at hv₁_mem hv₂_mem
      have hk_odd : Odd (2 * m + 1 - 2) := ⟨m - 1, by omega⟩
      have hkub : ((2 * m + 1 - 2 : ℕ) : ℝ) ≤
          2 * (1 - 2 * (1 / 1000 : ℝ) / (2 / 5 : ℝ)) * (min #A #B_set : ℕ) := by
        have h1 : ((2 * m + 1 - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * m + 1 - 2 ≤ n)
        linarith
      obtain ⟨p, hp, hplen, hpsupp⟩ :=
        hpath B hsu hd_ge hn_A hn_B hv₁_mem.2 hv₂_mem.2 hk_odd (by omega) hkub
      have hw_not_supp : w ∉ p.support := by
        intro hw_in
        rcases mem_union.mp (hpsupp w hw_in) with hwA | hwB
        · exact (mem_sdiff.mp hwA).2 (mem_insert_self w Bad)
        · exact (mem_sdiff.mp hwB).2 (mem_insert_self w Bad)
      have hp' : (p.concat hv₂_mem.1.symm).IsPath := hp.concat hw_not_supp hv₂_mem.1.symm
      have hcyc := cycleGraph_isContained_of_isPath_adj hp' hv₁_mem.1
        (by rw [Walk.length_concat]; omega)
      rwa [Walk.length_concat, hplen, show 2 * m + 1 - 2 + 1 + 1 = 2 * m + 1 by omega] at hcyc

end BlueCycles

/-! ### 5. Red-Dense Sets `W_i` and Short/Base Red Cycles -/

section RedShortCycles

/-- The red-dense vertex set `W_i` associated to a subset `U : Finset V` under a red/blue graph
pair `(R, B)`: vertices with at least `0.22 * n` neighbors of `R` in `U` and at most `n ^ 0.9`
neighbors of `B` in `U`. -/
noncomputable def redDenseSet {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ)
    (R B : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel B.Adj] (U : Finset V) : Finset V :=
  univ.filter fun w ↦
    (0.22 : ℝ) * n ≤ #(R.neighborFinset w ∩ U) ∧
      (#(B.neighborFinset w ∩ U) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ)

/-- Definitional unfolding of `redDenseSet`. -/
theorem redDenseSet_def {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ)
    (R B : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel B.Adj] (U : Finset V) :
    redDenseSet n R B U =
      univ.filter fun w ↦
        (0.22 : ℝ) * n ≤ #(R.neighborFinset w ∩ U) ∧
          (#(B.neighborFinset w ∩ U) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by
  rfl

@[simp, grind =]
theorem mem_redDenseSet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj] {U : Finset V} {w : V} :
    w ∈ redDenseSet n R B U ↔
      (0.22 : ℝ) * n ≤ #(R.neighborFinset w ∩ U) ∧
        (#(B.neighborFinset w ∩ U) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by
  simp [redDenseSet]

private lemma exists_balanced_bipartition {n : ℕ} {V : Type*} [DecidableEq V]
    {U₀ N₁ N₂ : Finset V} (hn : 10 ^ 80 ≤ n) (hU₀ : (0.985 : ℝ) * n ≤ #U₀)
    (hN₁_sub : N₁ ⊆ U₀) (hN₂_sub : N₂ ⊆ U₀)
    (hN₁ : (0.21 : ℝ) * n ≤ #N₁) (hN₂ : (0.21 : ℝ) * n ≤ #N₂) :
    ∃ A B : Finset V, A ⊆ U₀ ∧ B ⊆ U₀ ∧ Disjoint A B ∧
      (0.49 : ℝ) * n ≤ #A ∧ (0.49 : ℝ) * n ≤ #B ∧
      (0.1 : ℝ) * n ≤ #(N₁ ∩ A) ∧ (0.1 : ℝ) * n ≤ #(N₂ ∩ B) := by
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  let k : ℕ := ⌈(0.1 : ℝ) * n⌉₊
  have hk_lb : (0.1 : ℝ) * n ≤ k := Nat.le_ceil _
  have hk_ub : (k : ℝ) ≤ (0.1 : ℝ) * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hk_le_N₁ : k ≤ #N₁ := by exact_mod_cast (by linarith : (k : ℝ) ≤ #N₁)
  obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := exists_subset_card_eq hk_le_N₁
  have hk_le_N₂ : k ≤ #(N₂ \ A₀) := by
    have h1 : #N₂ ≤ #(N₂ \ A₀) + k := by have := le_card_sdiff A₀ N₂; omega
    have h1_r : (#N₂ : ℝ) ≤ #(N₂ \ A₀) + k := by exact_mod_cast h1
    exact_mod_cast (by linarith : (k : ℝ) ≤ #(N₂ \ A₀))
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := exists_subset_card_eq hk_le_N₂
  have hdisj₀ : Disjoint A₀ B₀ := disjoint_sdiff_self_right.mono_right hB₀_sub
  have hAB₀_sub : A₀ ∪ B₀ ⊆ U₀ :=
    union_subset (hA₀_sub.trans hN₁_sub) ((hB₀_sub.trans sdiff_subset).trans hN₂_sub)
  let Rest := U₀ \ (A₀ ∪ B₀)
  obtain ⟨R₁, hR₁_sub, hR₁_card⟩ := exists_subset_card_eq (Nat.div_le_self #Rest 2)
  let R₂ := Rest \ R₁
  let A := A₀ ∪ R₁
  let B := B₀ ∪ R₂
  have hA_sub : A ⊆ U₀ := union_subset (hA₀_sub.trans hN₁_sub) (hR₁_sub.trans sdiff_subset)
  have hB_sub : B ⊆ U₀ := union_subset ((hB₀_sub.trans sdiff_subset).trans hN₂_sub)
    (sdiff_subset.trans sdiff_subset)
  have hAB_disj : Disjoint A B := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨hdisj₀, ?_⟩, ⟨?_, disjoint_sdiff_self_right⟩⟩
    · exact disjoint_sdiff_self_right.mono subset_union_left sdiff_subset
    · exact (disjoint_sdiff_self_left.mono_left hR₁_sub).mono_right subset_union_right
  have hRest_eq : #Rest + 2 * k = #U₀ := by
    have h1 := card_sdiff_add_card_eq_card hAB₀_sub
    rw [card_union_of_disjoint hdisj₀, hA₀_card, hB₀_card] at h1
    dsimp only [Rest]; omega
  have hA_card : #A = k + #Rest / 2 := by
    rw [card_union_of_disjoint
      (disjoint_sdiff_self_right.mono subset_union_left hR₁_sub), hA₀_card, hR₁_card]
  have hB_card : #B = k + (#Rest - #Rest / 2) := by
    rw [card_union_of_disjoint
      (disjoint_sdiff_self_right.mono subset_union_right sdiff_subset), hB₀_card,
      card_sdiff_of_subset hR₁_sub, hR₁_card]
  have hA_ge : (0.49 : ℝ) * n ≤ #A := by
    have h2 : #U₀ ≤ 2 * #A + 1 := by omega
    have h2_r : (#U₀ : ℝ) ≤ 2 * (#A : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hB_ge : (0.49 : ℝ) * n ≤ #B := hA_ge.trans (Nat.cast_le.mpr (by omega))
  refine ⟨A, B, hA_sub, hB_sub, hAB_disj, hA_ge, hB_ge, ?_, ?_⟩
  · exact hk_lb.trans (hA₀_card ▸ Nat.cast_le.mpr
      (card_le_card (subset_inter hA₀_sub subset_union_left)))
  · exact hk_lb.trans (hB₀_card ▸ Nat.cast_le.mpr
      (card_le_card (subset_inter (hB₀_sub.trans sdiff_subset) subset_union_left)))

private lemma exists_stronglyUniform_red_pair {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {c_red c_blue : Fin 2} (hc : c_red ≠ c_blue) {V₁ U₀ N₁ N₂ : Finset V}
    (hn : 10 ^ 80 ≤ n) (hG : IsNFit n G)
    (hU₀_sub : U₀ ⊆ V₁ ∩ redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁)
    (hU₀ : (0.985 : ℝ) * n ≤ #U₀) (hN₁_sub : N₁ ⊆ U₀) (hN₂_sub : N₂ ⊆ U₀)
    (hN₁ : (0.21 : ℝ) * n ≤ #N₁) (hN₂ : (0.21 : ℝ) * n ≤ #N₂) :
    ∃ A' B' : Finset V, A' ⊆ U₀ ∧ B' ⊆ U₀ ∧ Disjoint A' B' ∧
      (0.489 : ℝ) * n ≤ #A' ∧ (0.489 : ℝ) * n ≤ #B' ∧
      (0.09 : ℝ) * n ≤ #(N₁ ∩ A') ∧ (0.09 : ℝ) * n ≤ #(N₂ ∩ B') ∧
      (2 / 5 : ℝ) ≤ (((C.labelGraph c_red).edgeDensity A' B' : ℚ) : ℝ) ∧
      (C.labelGraph c_red).IsStronglyUniform (1 / 1000 : ℝ) A' B' := by
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨A, B, hA_sub, hB_sub, hAB_disj, hA_card, hB_card, hN₁A, hN₂B⟩ :=
    exists_balanced_bipartition hn hU₀ hN₁_sub hN₂_sub hN₁ hN₂
  have hsparse : ∀ x ∈ A,
      (#((C.labelGraph c_blue).neighborFinset x ∩ B) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by
    intro x hx
    have hxU := hU₀_sub (hA_sub hx)
    have hB_V₁ : B ⊆ V₁ := fun y hy ↦ (mem_inter.mp (hU₀_sub (hB_sub hy))).1
    exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter_left hB_V₁))).trans
      (mem_redDenseSet.mp (mem_inter.mp hxU).2).2
  obtain ⟨hunif, hdens⟩ :=
    isUniform_of_isNFit_edgeLabeling C hc hn hG (by linarith) (by linarith) hsparse
  set d : ℝ := ((C.labelGraph c_red).edgeDensity A B : ℝ)
  have hd_lb : 0.499 ≤ d := by linarith [(abs_sub_le_iff.mp hdens).2]
  obtain ⟨A', hA'A, B', hB'B, hA'_sz, hB'_sz, hdens', hsu⟩ :=
    exists_isStronglyUniform_subset (C.labelGraph c_red) (ε := (1 / 2000 : ℝ)) (d := d)
      (by norm_num) (by linarith) hAB_disj hunif rfl
  rw [show (2 : ℝ) * (1 / 2000 : ℝ) = 1 / 1000 by norm_num] at hA'_sz hB'_sz hsu
  have hA_ub := card_finset_le_two_mul hG A
  have hB_ub := card_finset_le_two_mul hG B
  have hA_diff : (#(A \ A') : ℝ) ≤ (0.002 : ℝ) * n := by
    have hs_r : (#(A \ A') : ℝ) + #A' = #A := by exact_mod_cast card_sdiff_add_card_eq_card hA'A
    nlinarith
  have hB_diff : (#(B \ B') : ℝ) ≤ (0.002 : ℝ) * n := by
    have hs_r : (#(B \ B') : ℝ) + #B' = #B := by exact_mod_cast card_sdiff_add_card_eq_card hB'B
    nlinarith
  have hN₁A' : (0.09 : ℝ) * n ≤ #(N₁ ∩ A') := by
    have hc := card_inter_sdiff_add_le N₁ A (A \ A')
    rw [Finset.sdiff_sdiff_eq_self hA'A] at hc
    have hc_r : (#(N₁ ∩ A) : ℝ) ≤ #(N₁ ∩ A') + #(A \ A') := by exact_mod_cast hc
    linarith
  have hN₂B' : (0.09 : ℝ) * n ≤ #(N₂ ∩ B') := by
    have hc := card_inter_sdiff_add_le N₂ B (B \ B')
    rw [Finset.sdiff_sdiff_eq_self hB'B] at hc
    have hc_r : (#(N₂ ∩ B) : ℝ) ≤ #(N₂ ∩ B') + #(B \ B') := by exact_mod_cast hc
    linarith
  refine ⟨A', B', hA'A.trans hA_sub, hB'B.trans hB_sub, hAB_disj.mono hA'A hB'B,
    by nlinarith, by nlinarith, hN₁A', hN₂B', ?_, hsu⟩
  linarith [(abs_sub_lt_iff.mp hdens').2]

/-- Structural inclusions of `redDenseSet` (`W₁`) when no vertex has `≥ n ^ 0.9` blue neighbors in
both `V₁` and `V₂`: excluding the at-most-one bad vertex `Bad`, `V₁ \ Bad ⊆ W₁`,
`Disjoint W₁ (V₂ \ Bad)`, `#(W₁ \ (V₁ \ Bad)) ≤ 0.02 * n + 3`, and `univ \ Bad ⊆ W₁ ∪ W₂`. -/
theorem redDenseSet_structure_of_no_blue_hub {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {c_red c_blue : Fin 2} (hc : c_red ≠ c_blue) {V₁ V₂ Bad : Finset V}
    (hn : 10 ^ 80 ≤ n) (hG : IsNFit n G) (hdisj : Disjoint V₁ V₂)
    (hV₁ : (0.99 : ℝ) * n - 1 ≤ #V₁) (hV₂ : (0.99 : ℝ) * n - 1 ≤ #V₂)
    (hcross : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → G.Adj u v → (C.labelGraph c_blue).Adj u v)
    (hno_hub : ¬∃ w : V, (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ V₁) ∧
      (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ V₂))
    (hBad_card : #Bad ≤ 1)
    (hBad_deg : ∀ v ∉ Bad, (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₁) ∧
      (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₂)) :
    let R := C.labelGraph c_red
    let B := C.labelGraph c_blue
    V₁ \ Bad ⊆ redDenseSet n R B V₁ ∧
      Disjoint (redDenseSet n R B V₁) (V₂ \ Bad) ∧
      (#(redDenseSet n R B V₁ \ (V₁ \ Bad)) : ℝ) ≤ (0.02 : ℝ) * n + 3 ∧
      univ \ Bad ⊆ redDenseSet n R B V₁ ∪ redDenseSet n R B V₂ := by
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpow9 : (n : ℝ) ^ (0.9 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * n := rpow_zero_point_nine_le hn
  let R := C.labelGraph c_red
  let B := C.labelGraph c_blue
  have hcover : univ \ Bad ⊆ redDenseSet n R B V₁ ∪ redDenseSet n R B V₂ := by
    intro u hu
    obtain ⟨hd₁, hd₂⟩ := hBad_deg u (mem_sdiff.mp hu).2
    by_cases hb₁ : (#(B.neighborFinset u ∩ V₁) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ)
    · apply mem_union_left; rw [mem_redDenseSet]
      have hadd : (#(R.neighborFinset u ∩ V₁) : ℝ) + #(B.neighborFinset u ∩ V₁) =
          #(G.neighborFinset u ∩ V₁) := by
        exact_mod_cast card_neighborFinset_labelGraph_add C hc u V₁
      exact ⟨by linarith, hb₁⟩
    · apply mem_union_right; rw [mem_redDenseSet]
      push Not at hb₁
      have hb₂ : (#(B.neighborFinset u ∩ V₂) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by
        by_contra h; push Not at h; exact hno_hub ⟨u, hb₁.le, h.le⟩
      have hadd : (#(R.neighborFinset u ∩ V₂) : ℝ) + #(B.neighborFinset u ∩ V₂) =
          #(G.neighborFinset u ∩ V₂) := by
        exact_mod_cast card_neighborFinset_labelGraph_add C hc u V₂
      exact ⟨by linarith, hb₂⟩
  have hdisj_W₁V₂ : Disjoint (redDenseSet n R B V₁) (V₂ \ Bad) := by
    rw [Finset.disjoint_left]
    intro z hzW hzV₂
    have hdz₁ := (hBad_deg z (mem_sdiff.mp hzV₂).2).1
    have heq : B.neighborFinset z ∩ V₁ = G.neighborFinset z ∩ V₁ := by
      ext x; simp only [mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨C.labelGraph_le h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(hcross h2 (mem_sdiff.mp hzV₂).1 h1.symm).symm, h2⟩⟩
    have hW := (mem_redDenseSet.mp hzW).2
    rw [heq] at hW; linarith
  have hV₁_sub : V₁ \ Bad ⊆ redDenseSet n R B V₁ := by
    intro u hu
    have hdu₂ := (hBad_deg u (mem_sdiff.mp hu).2).2
    have heq : B.neighborFinset u ∩ V₂ = G.neighborFinset u ∩ V₂ := by
      ext x; simp only [mem_inter, mem_neighborFinset]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨C.labelGraph_le h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hcross (mem_sdiff.mp hu).1 h2 h1, h2⟩⟩
    have hb₁ : (#(B.neighborFinset u ∩ V₁) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by
      by_contra h; push Not at h
      exact hno_hub ⟨u, h.le, by rw [heq]; linarith⟩
    have hadd : (#(R.neighborFinset u ∩ V₁) : ℝ) + #(B.neighborFinset u ∩ V₁) =
        #(G.neighborFinset u ∩ V₁) := by
      exact_mod_cast card_neighborFinset_labelGraph_add C hc u V₁
    exact mem_redDenseSet.mpr ⟨by linarith [(hBad_deg u (mem_sdiff.mp hu).2).1], hb₁⟩
  have hsdiff_card : (#(redDenseSet n R B V₁ \ (V₁ \ Bad)) : ℝ) ≤ (0.02 : ℝ) * n + 3 := by
    have hsub : redDenseSet n R B V₁ \ (V₁ \ Bad) ⊆ univ \ ((V₁ \ Bad) ∪ (V₂ \ Bad)) := by
      intro x hx
      rw [mem_sdiff] at hx ⊢
      refine ⟨mem_univ x, fun hmem ↦ ?_⟩
      rcases mem_union.mp hmem with h1 | h2
      · exact hx.2 h1
      · exact Finset.disjoint_left.mp hdisj_W₁V₂ hx.1 h2
    have hc_le : #(redDenseSet n R B V₁ \ (V₁ \ Bad)) ≤
        #(univ \ ((V₁ \ Bad) ∪ (V₂ \ Bad))) := card_le_card hsub
    have hdisj' : Disjoint (V₁ \ Bad) (V₂ \ Bad) := hdisj.mono sdiff_subset sdiff_subset
    have hs1 : #(univ \ ((V₁ \ Bad) ∪ (V₂ \ Bad))) + #((V₁ \ Bad) ∪ (V₂ \ Bad)) =
        Fintype.card V := by
      simpa using card_sdiff_add_card_eq_card (subset_univ ((V₁ \ Bad) ∪ (V₂ \ Bad)))
    rw [card_union_of_disjoint hdisj', hG.card_verts] at hs1
    have hv₁' : #V₁ ≤ #(V₁ \ Bad) + 1 := by have := le_card_sdiff Bad V₁; omega
    have hv₂' : #V₂ ≤ #(V₂ \ Bad) + 1 := by have := le_card_sdiff Bad V₂; omega
    have hnat : #(redDenseSet n R B V₁ \ (V₁ \ Bad)) + #V₁ + #V₂ ≤ (2 * n - 1) + 2 := by omega
    have hreal : (#(redDenseSet n R B V₁ \ (V₁ \ Bad)) : ℝ) + #V₁ + #V₂ ≤
        2 * (n : ℝ) + 1 := by
      have hcast : ((2 * n - 1 + 2 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by have := hG.one_le; omega)]; push_cast; ring
      rw [← hcast]; exact_mod_cast hnat
    linarith
  exact ⟨hV₁_sub, hdisj_W₁V₂, hsdiff_card, hcover⟩

private lemma exists_red_triangle_of_pair {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {c_red c_blue : Fin 2} (hc : c_red ≠ c_blue) {V₁ U₀ A' B' : Finset V} {w : V}
    (hn80 : 10 ^ 80 ≤ n) (hG : IsNFit n G)
    (hw_W₁ : w ∈ redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁)
    (hU₀_sub : U₀ ⊆ V₁ ∩ redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁)
    (hA'U : A' ⊆ U₀) (hB'U : B' ⊆ U₀)
    (hNA' : (0.09 : ℝ) * n ≤ #((C.labelGraph c_red).neighborFinset w ∩ U₀ ∩ A'))
    (hNB' : (0.09 : ℝ) * n ≤ #((C.labelGraph c_red).neighborFinset w ∩ U₀ ∩ B')) :
    ∃ f : Fin 3 ↪ V,
      (∀ idx : Fin 3, (C.labelGraph c_red).Adj (f idx) (f (idx + 1))) ∧
        univ.image f ⊆ redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁ := by
  let R := C.labelGraph c_red
  let B := C.labelGraph c_blue
  let N_w := R.neighborFinset w ∩ U₀
  let X := N_w ∩ A'
  let Y := N_w ∩ B'
  have hrpow9 : (n : ℝ) ^ (0.9 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * n := rpow_zero_point_nine_le hn80
  have hrpow17 : (n : ℝ) ^ (1.7 : ℝ) ≤ (1 / 10 ^ 16 : ℝ) * (n : ℝ) ^ 2 :=
    rpow_one_point_seven_le_sq hn80
  have hG_ie := (abs_sub_le_iff.mp (hG.interedges_bound X Y)).2
  have hadd : (#(R.interedges X Y) : ℝ) + #(B.interedges X Y) = #(G.interedges X Y) := by
    exact_mod_cast card_interedges_labelGraph_add C hc X Y
  have hB_ie : (#(B.interedges X Y) : ℝ) ≤ (#X : ℝ) * (n : ℝ) ^ (0.9 : ℝ) := by
    rw [card_interedges_eq_sum_deg, Nat.cast_sum]
    calc ∑ x ∈ X, (#(B.neighborFinset x ∩ Y) : ℝ)
        ≤ ∑ _x ∈ X, (n : ℝ) ^ (0.9 : ℝ) := by
          refine sum_le_sum fun x hx ↦ ?_
          have hxU := hU₀_sub (hA'U (mem_inter.mp hx).2)
          have hY_V₁ : Y ⊆ V₁ := fun y hy ↦ (mem_inter.mp (hU₀_sub (hB'U (mem_inter.mp hy).2))).1
          exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter_left hY_V₁))).trans
            (mem_redDenseSet.mp (mem_inter.mp hxU).2).2
      _ = (#X : ℝ) * (n : ℝ) ^ (0.9 : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hX_ub := card_finset_le_two_mul hG X
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn80
  have hXY_prod : (0.0081 : ℝ) * (n : ℝ) ^ 2 ≤ (#X : ℝ) * #Y := by nlinarith
  have hB_ub2 : (#X : ℝ) * (n : ℝ) ^ (0.9 : ℝ) ≤ (2 / 10 ^ 8 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
  have hR_pos : (0 : ℝ) < #(R.interedges X Y) := by nlinarith
  obtain ⟨⟨u₁, u₂⟩, hu⟩ := card_pos.mp (by exact_mod_cast hR_pos)
  rw [mem_interedges_iff] at hu
  obtain ⟨hu₁X, hu₂Y, hu₁₂⟩ := hu
  have hw₁ : R.Adj w u₁ := by
    have h1 := (mem_inter.mp (mem_inter.mp hu₁X).1).1; rwa [mem_neighborFinset] at h1
  have hw₂ : R.Adj w u₂ := by
    have h1 := (mem_inter.mp (mem_inter.mp hu₂Y).1).1; rwa [mem_neighborFinset] at h1
  let p : R.Walk w u₂ := Walk.cons hw₁ (Walk.cons hu₁₂ Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]; simp [p, R.ne_of_adj hw₁, R.ne_of_adj hw₂, R.ne_of_adj hu₁₂]
  obtain ⟨f, hf_adj, hf_img⟩ :=
    exists_fin_embedding_of_isPath_adj_eq (ℓ := 3) hp hw₂.symm (by simp [p]) (by simp [p])
  refine ⟨f, hf_adj, ?_⟩
  rw [hf_img]
  intro z hz
  simp only [p, Walk.support_cons, Walk.support_nil, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact hw_W₁
  · exact (mem_inter.mp (hU₀_sub (hA'U (mem_inter.mp hu₁X).2))).2
  · exact (mem_inter.mp (hU₀_sub (hB'U (mem_inter.mp hu₂Y).2))).2

/-- Short and medium red cycles (`3 ≤ ℓ ≤ 0.97 * n`) inside `V₁ \ Bad ⊆ redDenseSet`: when no
vertex has `≥ n ^ 0.9` blue neighbors in both `V₁` and `V₂`, every cycle length `3 ≤ ℓ` with
`(ℓ : ℝ) ≤ 0.97 * n` embeds in `R` with all vertices in `redDenseSet n R B V₁`. -/
theorem exists_short_red_cycle_of_isNFit :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
      {c_red c_blue : Fin 2} {V₁ V₂ : Finset V},
      c_red ≠ c_blue → n₀ ≤ n → IsNFit n G → Disjoint V₁ V₂ →
      (0.99 : ℝ) * n - 1 ≤ #V₁ → (0.99 : ℝ) * n - 1 ≤ #V₂ →
      (∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → G.Adj u v → (C.labelGraph c_blue).Adj u v) →
      (¬∃ w : V, (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ V₁) ∧
        (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ V₂)) →
      ∀ ⦃ℓ : ℕ⦄ [NeZero ℓ], 3 ≤ ℓ → (ℓ : ℝ) ≤ (0.97 : ℝ) * n →
      ∃ f : Fin ℓ ↪ V,
        (∀ idx : Fin ℓ, (C.labelGraph c_red).Adj (f idx) (f (idx + 1))) ∧
          univ.image f ⊆ redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁ := by
  obtain ⟨n_deg, hdeg_claim⟩ := claim_degree
  obtain ⟨n_path, hpath⟩ := exists_walk_isPath_of_isStronglyUniform_le
    (ε := (1 / 1000 : ℝ)) (d₀ := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨max (max (10 ^ 80) n_deg) (4 * n_path), ?_⟩
  intro n V _ _ G _ C c_red c_blue V₁ V₂ hc hn hG hdisj hV₁ hV₂ hcross hno_hub ℓ _ hℓ3 hℓ_ub
  have hn80 : 10 ^ 80 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_deg : n_deg ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_path : 4 * n_path ≤ n := le_trans (le_max_right _ _) hn
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn80
  let R := C.labelGraph c_red
  let B := C.labelGraph c_blue
  let W₁ := redDenseSet n R B V₁
  let Bad := univ.filter fun v ↦
    (#(G.neighborFinset v ∩ V₁) : ℝ) < (0.23 : ℝ) * n ∨
      (#(G.neighborFinset v ∩ V₂) : ℝ) < (0.23 : ℝ) * n
  have hBad : #Bad ≤ 1 := hdeg_claim G hn_deg hG hdisj hV₁ hV₂
  have hBad_deg : ∀ v ∉ Bad, (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₁) ∧
      (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₂) := by
    intro v hv; simp only [Bad, mem_filter, mem_univ, true_and, not_or, not_lt] at hv; exact hv
  obtain ⟨hV₁_sub, _, _, _⟩ :=
    redDenseSet_structure_of_no_blue_hub C hc hn80 hG hdisj hV₁ hV₂ hcross hno_hub hBad hBad_deg
  have hV₁'_card : (0.988 : ℝ) * n ≤ #(V₁ \ Bad) := by
    have h1 : #V₁ ≤ #(V₁ \ Bad) + 1 := by have := le_card_sdiff Bad V₁; omega
    have h1_r : (#V₁ : ℝ) ≤ #(V₁ \ Bad) + 1 := by exact_mod_cast h1
    linarith
  obtain ⟨w, hw_mem⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #(V₁ \ Bad)))
  have hw_W₁ : w ∈ W₁ := hV₁_sub hw_mem
  let F := insert w Bad
  have hF_card : #F ≤ 2 := by have := card_insert_le w Bad; dsimp only [F]; omega
  let U₀ := V₁ \ F
  have hU₀_sub : U₀ ⊆ V₁ ∩ W₁ := by
    intro x hx
    rw [mem_sdiff] at hx
    exact mem_inter.mpr ⟨hx.1, hV₁_sub (mem_sdiff.mpr ⟨hx.1, fun hb ↦ hx.2 (mem_insert_of_mem hb)⟩)⟩
  have hU₀_card : (0.985 : ℝ) * n ≤ #U₀ := by
    have h1 : #V₁ ≤ #U₀ + 2 := by have := le_card_sdiff F V₁; dsimp only [U₀]; omega
    have h1_r : (#V₁ : ℝ) ≤ #U₀ + 2 := by exact_mod_cast h1
    linarith
  let N_w := R.neighborFinset w ∩ U₀
  have hNw_card : (0.21 : ℝ) * n ≤ #N_w := by
    have hc1 := (card_inter_sdiff_add_le (R.neighborFinset w) V₁ F).trans
      (Nat.add_le_add_left hF_card _)
    have h_r : (#(R.neighborFinset w ∩ V₁) : ℝ) ≤ #N_w + 2 := by exact_mod_cast hc1
    linarith [(mem_redDenseSet.mp hw_W₁).1]
  obtain ⟨A', B', hA'U, hB'U, _, hA'_sz, hB'_sz, hNA', hNB', hd_ge, hsu⟩ :=
    exists_stronglyUniform_red_pair C hc hn80 hG hU₀_sub hU₀_card inter_subset_right
      inter_subset_right hNw_card hNw_card
  by_cases hℓ_eq3 : ℓ = 3
  · subst hℓ_eq3
    exact exists_red_triangle_of_pair C hc hn80 hG hw_W₁ hU₀_sub hA'U hB'U hNA' hNB'
  · have hn_A : n_path ≤ #A' := by
      have : (n_path : ℝ) ≤ #A' := by
        have : (4 : ℝ) * n_path ≤ n := by exact_mod_cast hn_path
        linarith
      exact_mod_cast this
    have hn_B : n_path ≤ #B' := by
      have : (n_path : ℝ) ≤ #B' := by
        have : (4 : ℝ) * n_path ≤ n := by exact_mod_cast hn_path
        linarith
      exact_mod_cast this
    have hmin_ge : (0.489 : ℝ) * n ≤ (min #A' #B' : ℕ) := by
      rw [Nat.cast_min]; exact le_min hA'_sz hB'_sz
    rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨u₁, hu₁⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #A'))
      have hu₁_deg := hsu.card_neighborFinset_inter_left hu₁
      have hB'_pos : (0 : ℝ) < #(R.neighborFinset u₁ ∩ B') := by
        have : (0 : ℝ) < (2 / 5 : ℝ) * #B' / 10 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) #B']
      obtain ⟨u₂, hu₂_mem⟩ := card_pos.mp (by exact_mod_cast hB'_pos)
      rw [mem_inter, mem_neighborFinset] at hu₂_mem
      have hk_odd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
      have hkub : ((m + m - 1 : ℕ) : ℝ) ≤
          2 * (1 - 2 * (1 / 1000 : ℝ) / (2 / 5 : ℝ)) * (min #A' #B' : ℕ) := by
        have h1 : ((m + m - 1 : ℕ) : ℝ) ≤ (m + m : ℕ) := by
          exact_mod_cast (by omega : m + m - 1 ≤ m + m)
        linarith
      obtain ⟨p, hp, hplen, hpsupp⟩ :=
        hpath R hsu hd_ge hn_A hn_B hu₁ hu₂_mem.2 hk_odd (by omega) hkub
      obtain ⟨f, hf_adj, hf_img⟩ := exists_fin_embedding_of_isPath_adj_eq (ℓ := m + m)
        hp hu₂_mem.1.symm (by omega) (by omega)
      refine ⟨f, hf_adj, ?_⟩
      rw [hf_img]
      intro z hz
      rw [List.mem_toFinset] at hz
      rcases mem_union.mp (hpsupp z hz) with hzA | hzB
      · exact (mem_inter.mp (hU₀_sub (hA'U hzA))).2
      · exact (mem_inter.mp (hU₀_sub (hB'U hzB))).2
    · obtain ⟨u₁, hu₁⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #(N_w ∩ A')))
      obtain ⟨u₂, hu₂⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #(N_w ∩ B')))
      rw [mem_inter] at hu₁ hu₂
      have hw₁ : R.Adj w u₁ := by
        have h1 := (mem_inter.mp hu₁.1).1; rwa [mem_neighborFinset] at h1
      have hw₂ : R.Adj w u₂ := by
        have h1 := (mem_inter.mp hu₂.1).1; rwa [mem_neighborFinset] at h1
      have hk_odd : Odd (2 * m + 1 - 2) := ⟨m - 1, by omega⟩
      have hkub : ((2 * m + 1 - 2 : ℕ) : ℝ) ≤
          2 * (1 - 2 * (1 / 1000 : ℝ) / (2 / 5 : ℝ)) * (min #A' #B' : ℕ) := by
        have h1 : ((2 * m + 1 - 2 : ℕ) : ℝ) ≤ (2 * m + 1 : ℕ) := by
          exact_mod_cast (by omega : 2 * m + 1 - 2 ≤ 2 * m + 1)
        linarith
      obtain ⟨p, hp, hplen, hpsupp⟩ :=
        hpath R hsu hd_ge hn_A hn_B hu₁.2 hu₂.2 hk_odd (by omega) hkub
      have hw_not : w ∉ p.support := by
        intro hw_in
        rcases mem_union.mp (hpsupp w hw_in) with hwA | hwB
        · exact (mem_sdiff.mp (hA'U hwA)).2 (mem_insert_self w Bad)
        · exact (mem_sdiff.mp (hB'U hwB)).2 (mem_insert_self w Bad)
      let q := p.concat hw₂.symm
      have hq : q.IsPath := hp.concat hw_not hw₂.symm
      have hqlen : q.length + 1 = 2 * m + 1 := by rw [Walk.length_concat, hplen]; omega
      obtain ⟨f, hf_adj, hf_img⟩ := exists_fin_embedding_of_isPath_adj_eq (ℓ := 2 * m + 1)
        hq hw₁ (by rw [Walk.length_concat]; omega) hqlen
      refine ⟨f, hf_adj, ?_⟩
      rw [hf_img]
      intro z hz
      simp only [q, List.mem_toFinset, Walk.support_concat, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with hz_p | rfl
      · rcases mem_union.mp (hpsupp z hz_p) with hzA | hzB
        · exact (mem_inter.mp (hU₀_sub (hA'U hzA))).2
        · exact (mem_inter.mp (hU₀_sub (hB'U hzB))).2
      · exact hw_W₁

/-- Starting red cycle of odd length `2 * ⌈0.48 * n⌉₊ + 1` (`≥ 0.96 * n`) containing an external
vertex `v ∉ redDenseSet` that has at least two red neighbors in `redDenseSet`. -/
theorem exists_external_base_red_cycle_of_isNFit :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
      {c_red c_blue : Fin 2} {V₁ V₂ : Finset V} {v : V},
      c_red ≠ c_blue → n₀ ≤ n → IsNFit n G → Disjoint V₁ V₂ →
      (0.99 : ℝ) * n - 1 ≤ #V₁ → (0.99 : ℝ) * n - 1 ≤ #V₂ →
      (∀ ⦃u w : V⦄, u ∈ V₁ → w ∈ V₂ → G.Adj u w → (C.labelGraph c_blue).Adj u w) →
      (¬∃ w : V, (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ V₁) ∧
        (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ V₂)) →
      v ∉ redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁ →
      2 ≤ #((C.labelGraph c_red).neighborFinset v ∩
        redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁) →
      ∃ f : Fin (2 * ⌈(0.48 : ℝ) * n⌉₊ + 1) ↪ V,
        (∀ idx : Fin (2 * ⌈(0.48 : ℝ) * n⌉₊ + 1),
          (C.labelGraph c_red).Adj (f idx) (f (idx + 1))) ∧
        v ∈ univ.image f ∧
        univ.image f ⊆ insert v (redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁) := by
  obtain ⟨n_deg, hdeg_claim⟩ := claim_degree
  obtain ⟨n_path, hpath⟩ := exists_walk_isPath_of_isStronglyUniform_le
    (ε := (1 / 1000 : ℝ)) (d₀ := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨max (max (10 ^ 80) n_deg) (4 * n_path), ?_⟩
  intro n V _ _ G _ C c_red c_blue V₁ V₂ v hc hn hG hdisj hV₁ hV₂ hcross hno_hub hv_not hv_deg
  have hn80 : 10 ^ 80 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_deg : n_deg ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_path : 4 * n_path ≤ n := le_trans (le_max_right _ _) hn
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn80
  let R := C.labelGraph c_red
  let B := C.labelGraph c_blue
  let W₁ := redDenseSet n R B V₁
  let Bad := univ.filter fun u ↦
    (#(G.neighborFinset u ∩ V₁) : ℝ) < (0.23 : ℝ) * n ∨
      (#(G.neighborFinset u ∩ V₂) : ℝ) < (0.23 : ℝ) * n
  have hBad : #Bad ≤ 1 := hdeg_claim G hn_deg hG hdisj hV₁ hV₂
  have hBad_deg : ∀ u ∉ Bad, (0.23 : ℝ) * n ≤ #(G.neighborFinset u ∩ V₁) ∧
      (0.23 : ℝ) * n ≤ #(G.neighborFinset u ∩ V₂) := by
    intro u hu; simp only [Bad, mem_filter, mem_univ, true_and, not_or, not_lt] at hu; exact hu
  obtain ⟨hV₁_sub, _, _, _⟩ :=
    redDenseSet_structure_of_no_blue_hub C hc hn80 hG hdisj hV₁ hV₂ hcross hno_hub hBad hBad_deg
  have hv_deg' : 1 < #(R.neighborFinset v ∩ W₁) := by dsimp only [R, B, W₁]; omega
  obtain ⟨y₁, hy₁_mem, y₂, hy₂_mem, hy₁₂_ne⟩ := one_lt_card.mp hv_deg'
  rw [mem_inter, mem_neighborFinset] at hy₁_mem hy₂_mem
  have hv_ne_y₁ : v ≠ y₁ := fun h ↦ hv_not (h ▸ hy₁_mem.2)
  have hv_ne_y₂ : v ≠ y₂ := fun h ↦ hv_not (h ▸ hy₂_mem.2)
  let Forb : Finset V := {v, y₁, y₂} ∪ Bad
  have hForb_card : #Forb ≤ 4 := by
    have h1 := card_union_le ({v, y₁, y₂} : Finset V) Bad
    have h2 := card_insert_le v ({y₁, y₂} : Finset V)
    have h3 := card_insert_le y₁ ({y₂} : Finset V)
    simp only [card_singleton] at h3
    dsimp only [Forb]; omega
  let U₀ := V₁ \ Forb
  have hU₀_sub : U₀ ⊆ V₁ ∩ W₁ := by
    intro x hx
    rw [mem_sdiff] at hx
    exact mem_inter.mpr ⟨hx.1, hV₁_sub (mem_sdiff.mpr ⟨hx.1, fun hb ↦ hx.2 (mem_union_right _ hb)⟩)⟩
  have hU₀_card : (0.985 : ℝ) * n ≤ #U₀ := by
    have h1 : #V₁ ≤ #U₀ + 4 := by have := le_card_sdiff Forb V₁; dsimp only [U₀]; omega
    have h1_r : (#V₁ : ℝ) ≤ #U₀ + 4 := by exact_mod_cast h1
    linarith
  let N₁ := R.neighborFinset y₁ ∩ U₀
  let N₂ := R.neighborFinset y₂ ∩ U₀
  have hN₁_card : (0.21 : ℝ) * n ≤ #N₁ := by
    have hc1 := (card_inter_sdiff_add_le (R.neighborFinset y₁) V₁ Forb).trans
      (Nat.add_le_add_left hForb_card _)
    have h_r : (#(R.neighborFinset y₁ ∩ V₁) : ℝ) ≤ #N₁ + 4 := by exact_mod_cast hc1
    linarith [(mem_redDenseSet.mp hy₁_mem.2).1]
  have hN₂_card : (0.21 : ℝ) * n ≤ #N₂ := by
    have hc1 := (card_inter_sdiff_add_le (R.neighborFinset y₂) V₁ Forb).trans
      (Nat.add_le_add_left hForb_card _)
    have h_r : (#(R.neighborFinset y₂ ∩ V₁) : ℝ) ≤ #N₂ + 4 := by exact_mod_cast hc1
    linarith [(mem_redDenseSet.mp hy₂_mem.2).1]
  obtain ⟨A', B', hA'U, hB'U, _, hA'_sz, hB'_sz, hN₁A', hN₂B', hd_ge, hsu⟩ :=
    exists_stronglyUniform_red_pair C hc hn80 hG hU₀_sub hU₀_card inter_subset_right
      inter_subset_right hN₁_card hN₂_card
  obtain ⟨u₁, hu₁⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #(N₁ ∩ A')))
  obtain ⟨u₂, hu₂⟩ := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #(N₂ ∩ B')))
  rw [mem_inter] at hu₁ hu₂
  have hy₁u₁ : R.Adj y₁ u₁ := by have h1 := (mem_inter.mp hu₁.1).1; rwa [mem_neighborFinset] at h1
  have hy₂u₂ : R.Adj y₂ u₂ := by have h1 := (mem_inter.mp hu₂.1).1; rwa [mem_neighborFinset] at h1
  set m₀ : ℕ := ⌈(0.48 : ℝ) * n⌉₊
  have hm₀_lb : (0.48 : ℝ) * n ≤ m₀ := Nat.le_ceil _
  have hm₀_ub : (m₀ : ℝ) ≤ (0.48 : ℝ) * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hm₀_ge4 : 4 ≤ m₀ := by exact_mod_cast (by linarith : (4 : ℝ) ≤ m₀)
  have hn_A : n_path ≤ #A' := by
    have : (n_path : ℝ) ≤ #A' := by
      have : (4 : ℝ) * n_path ≤ n := by exact_mod_cast hn_path
      linarith
    exact_mod_cast this
  have hn_B : n_path ≤ #B' := by
    have : (n_path : ℝ) ≤ #B' := by
      have : (4 : ℝ) * n_path ≤ n := by exact_mod_cast hn_path
      linarith
    exact_mod_cast this
  have hmin_ge : (0.489 : ℝ) * n ≤ (min #A' #B' : ℕ) := by
    rw [Nat.cast_min]; exact le_min hA'_sz hB'_sz
  let k := 2 * (m₀ - 2) + 1
  have hk_odd : Odd k := ⟨m₀ - 2, rfl⟩
  have hkub : (k : ℝ) ≤
      2 * (1 - 2 * (1 / 1000 : ℝ) / (2 / 5 : ℝ)) * (min #A' #B' : ℕ) := by
    have hk_le : (k : ℝ) ≤ 2 * (m₀ : ℝ) := by
      have : k ≤ 2 * m₀ := by dsimp only [k]; omega
      exact_mod_cast this
    linarith
  obtain ⟨p, hp, hplen, hpsupp⟩ :=
    hpath R hsu hd_ge hn_A hn_B hu₁.2 hu₂.2 hk_odd (by dsimp only [k]; omega) hkub
  have hnot_supp : ∀ x : V, x ∈ ({v, y₁, y₂} : Finset V) → x ∉ p.support := by
    intro x hx hx_in
    rcases mem_union.mp (hpsupp x hx_in) with hxA | hxB
    · exact (mem_sdiff.mp (hA'U hxA)).2 (mem_union_left _ hx)
    · exact (mem_sdiff.mp (hB'U hxB)).2 (mem_union_left _ hx)
  let p₁ := p.concat hy₂u₂.symm
  have hp₁ : p₁.IsPath := hp.concat (hnot_supp y₂ (by simp)) hy₂u₂.symm
  have hv_not₁ : v ∉ p₁.support := by
    simp only [p₁, Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnot_supp v (by simp), hv_ne_y₂⟩
  let p₂ := p₁.concat hy₂_mem.1.symm
  have hp₂ : p₂.IsPath := hp₁.concat hv_not₁ hy₂_mem.1.symm
  have hy₁_not₂ : y₁ ∉ p₂.support := by
    simp only [p₂, p₁, Walk.support_concat, List.mem_append, List.mem_singleton]
    push Not
    exact ⟨⟨hnot_supp y₁ (by simp), hy₁₂_ne⟩, hv_ne_y₁.symm⟩
  let p₃ := p₂.concat hy₁_mem.1
  have hp₃ : p₃.IsPath := hp₂.concat hy₁_not₂ hy₁_mem.1
  have hp₃_len : p₃.length + 1 = 2 * m₀ + 1 := by
    simp only [p₃, p₂, p₁, Walk.length_concat, hplen]; dsimp only [k]; omega
  obtain ⟨f, hf_adj, hf_img⟩ := exists_fin_embedding_of_isPath_adj_eq hp₃ hy₁u₁
    (by simp only [p₃, p₂, p₁, Walk.length_concat]; omega) hp₃_len
  refine ⟨f, hf_adj, ?_, ?_⟩
  · rw [hf_img, List.mem_toFinset]
    simp [p₃, p₂, Walk.support_concat]
  · rw [hf_img]
    intro z hz
    simp only [p₃, p₂, p₁, List.mem_toFinset, Walk.support_concat, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with ((hz_p | hz_y₂) | hz_v) | hz_y₁
    · apply mem_insert_of_mem
      rcases mem_union.mp (hpsupp z hz_p) with hzA | hzB
      · exact (mem_inter.mp (hU₀_sub (hA'U hzA))).2
      · exact (mem_inter.mp (hU₀_sub (hB'U hzB))).2
    · rw [hz_y₂]; exact mem_insert_of_mem hy₂_mem.2
    · rw [hz_v]; exact mem_insert_self v W₁
    · rw [hz_y₁]; exact mem_insert_of_mem hy₁_mem.2

end RedShortCycles

end Papers.arxiv_2208_08350
