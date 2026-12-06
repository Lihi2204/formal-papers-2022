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
public import Papers.arxiv_2208_08350.StructuredShortCycles

import PaperLib.Combinatorics.ExtremalGraphTheory.Pancyclicity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Long Red Cycles and Structured Bipartite Cycle Pancyclicity

This module completes the Section 5 analysis of two-edge-colored `n`-fit graphs admitting a
monochromatic cross-bipartite pair `(V₁, V₂)` of size `≈ 0.99 * n` in Tomasz Łuczak,
Joanna Polcyn, and Zahra Rahimi, *On the restricted size Ramsey number for a pair of cycles*
(`arXiv:2208.08350v1`):

- Chvátal–Erdős cycle extension step (`claim_redcycle_extend`) inserting vertices of
  `redDenseSet` one by one into red cycles of length `≥ 0.96 * n`.
- Red pancyclicity of `redDenseSet` and `(#W_i + 1)`-cycle extension from an external vertex with
  two red neighbors (`claim_redcycle`, Claim 5.3).
- Full structured bipartite cycle theorem (`lemma_structured_bipartite_cycles`, Lemma 2.2):
  every two-edge-colored `n`-fit graph (`n ≥ n₂`) with disjoint `V₁, V₂` of size `≥ 0.99 * n`
  and monochromatic cross edges contains all cycles `cycleGraph ℓ` (`3 ≤ ℓ ≤ n`) in one color.

## Main declarations

- `Papers.arxiv_2208_08350.claim_redcycle_extend`
- `Papers.arxiv_2208_08350.claim_redcycle`
- `Papers.arxiv_2208_08350.lemma_structured_bipartite_cycles`

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`):
  - Section 5, Claim 5.3 (lines 700–755,
    Fig. 5.1): `claim_redcycle_extend`, `claim_redcycle`.
  - Section 2, Lemma 2.2 (lines 258–262) and Section 5, Proof of Lemma 2.2
    (lines 757–821, Fig. 5.2): `lemma_structured_bipartite_cycles`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Local Asymptotic, Graph-Counting, and Cycle-Closing Helpers -/

section Helpers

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

private lemma card_inter_erase_add_one {V : Type*} [DecidableEq V] (N S : Finset V) (x : V) :
    #(N ∩ S) ≤ #(N ∩ S.erase x) + 1 := by
  calc #(N ∩ S) ≤ #(N ∩ (S \ {x})) + #({x} : Finset V) := card_inter_sdiff_add_le N S {x}
    _ = #(N ∩ S.erase x) + 1 := by rw [Finset.sdiff_singleton_eq_erase, card_singleton]

private lemma fin2_eq_or_eq {c₀ c₁ x : Fin 2} (hc : c₀ ≠ c₁) : x = c₀ ∨ x = c₁ := by
  fin_cases c₀ <;> fin_cases c₁ <;> fin_cases x <;> simp_all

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

private lemma cycleGraph_isContained_of_fin_embedding_eq {V : Type*} {H : SimpleGraph V}
    {m k : ℕ} [NeZero m] [NeZero k] (heq : m = k) (f : Fin m ↪ V)
    (hadj : ∀ i : Fin m, H.Adj (f i) (f (i + 1))) :
    cycleGraph k ⊑ H := by
  subst heq
  exact PaperLib.SimpleGraph.cycleGraph_isContained_of_fin_embedding f hadj

private lemma cycleGraph_isContained_induce_of_fin_embedding_eq {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {m k : ℕ} [NeZero m] [NeZero k] (heq : m = k) {S : Finset V}
    (f : Fin m ↪ V) (hadj : ∀ i : Fin m, H.Adj (f i) (f (i + 1))) (himg : univ.image f ⊆ S) :
    cycleGraph k ⊑ H.induce (S : Set V) := by
  subst heq
  let g : Fin m ↪ (S : Set V) :=
    ⟨fun i ↦ ⟨f i, himg (mem_image_of_mem f (mem_univ i))⟩,
      fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩
  exact PaperLib.SimpleGraph.cycleGraph_isContained_of_fin_embedding g hadj

private lemma cycleGraph_isContained_of_induce {V : Type*} {H : SimpleGraph V} {k : ℕ}
    {S : Set V} (h : cycleGraph k ⊑ H.induce S) : cycleGraph k ⊑ H :=
  h.trans ⟨⟨⟨Subtype.val, fun hxy ↦ hxy⟩, Subtype.val_injective⟩⟩

end Helpers

/-! ### 2. Chvátal–Erdős Cycle Extension and Claim 5.3 -/

section RedLongCycles

private lemma cycle_extend_of_chord {V : Type*} [DecidableEq V] {R : SimpleGraph V}
    {ℓ : ℕ} [NeZero ℓ] (hℓ3 : 3 ≤ ℓ) {f : Fin ℓ ↪ V} {w : V}
    (hcyc : ∀ idx : Fin ℓ, R.Adj (f idx) (f (idx + 1)))
    (hw_not : w ∉ univ.image f) {i j : Fin ℓ} (hij_ne : i ≠ j)
    (hwi : R.Adj w (f i)) (hwj : R.Adj w (f j))
    (hadj_pred : R.Adj (f (i - 1)) (f (j - 1))) :
    ∃ f' : Fin (ℓ + 1) ↪ V,
      (∀ idx : Fin (ℓ + 1), R.Adj (f' idx) (f' (idx + 1))) ∧
        univ.image f' = insert w (univ.image f) := by
  let g : Fin ℓ ↪ V := ⟨fun t ↦ f (t + i), fun a b h ↦ add_right_cancel (f.injective h)⟩
  have hg_cyc : ∀ t : Fin ℓ, R.Adj (g t) (g (t + 1)) := fun t ↦ by
    change R.Adj (f (t + i)) (f (t + 1 + i))
    rw [add_right_comm]
    exact hcyc (t + i)
  let k : Fin ℓ := j - i
  have hk_ne0 : k ≠ 0 := sub_ne_zero.mpr hij_ne.symm
  have hk_ge1 : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hk_ne0 (Fin.ext h)
  have hk_lt : k.val < ℓ := k.isLt
  have hg_0 : g ⟨0, by omega⟩ = f i := by
    change f (⟨0, by omega⟩ + i) = f i
    rw [show (⟨0, by omega⟩ : Fin ℓ) = 0 from Fin.ext rfl, zero_add]
  have hg_k : g k = f j := by
    change f (k + i) = f j
    dsimp only [k]; rw [sub_add_cancel]
  have hg_last : g ⟨ℓ - 1, by omega⟩ = f (i - 1) := by
    have heq : (⟨ℓ - 1, by omega⟩ : Fin ℓ) + 1 = 0 := by
      ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]; rfl
    have heq2 : (⟨ℓ - 1, by omega⟩ : Fin ℓ) + i = i - 1 := by
      apply eq_sub_of_add_eq
      calc (⟨ℓ - 1, by omega⟩ : Fin ℓ) + i + 1 = (⟨ℓ - 1, by omega⟩ + 1) + i :=
            add_right_comm _ i 1
        _ = i := by rw [heq, zero_add]
    change f (⟨ℓ - 1, by omega⟩ + i) = f (i - 1)
    rw [heq2]
  have hg_km1 : g ⟨k.val - 1, by omega⟩ = f (j - 1) := by
    have heq : (⟨k.val - 1, by omega⟩ : Fin ℓ) + 1 = k := by
      ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have heq2 : (⟨k.val - 1, by omega⟩ : Fin ℓ) + i = j - 1 := by
      apply eq_sub_of_add_eq
      calc (⟨k.val - 1, by omega⟩ : Fin ℓ) + i + 1 = (⟨k.val - 1, by omega⟩ + 1) + i :=
            add_right_comm _ i 1
        _ = j := by rw [heq]; dsimp only [k]; exact sub_add_cancel j i
    change f (⟨k.val - 1, by omega⟩ + i) = f (j - 1)
    rw [heq2]
  have hg_step : ∀ {a : ℕ} (ha : a + 1 < ℓ),
      R.Adj (g ⟨a, by omega⟩) (g ⟨a + 1, ha⟩) := fun {a} ha ↦ by
    have h1 : (⟨a, by omega⟩ : Fin ℓ) + 1 = ⟨a + 1, ha⟩ := by
      ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      exact Nat.mod_eq_of_lt ha
    rw [← h1]; exact hg_cyc ⟨a, by omega⟩
  let idx : ℕ → ℕ := fun t ↦ if t < k.val then t else ℓ - 1 - (t - k.val)
  let invIdx : ℕ → ℕ := fun u ↦ if u < k.val then u else ℓ - 1 + k.val - u
  have hidx_lt : ∀ {t : ℕ}, t < ℓ → idx t < ℓ := fun {t} ht ↦ by
    dsimp only [idx]; split_ifs <;> omega
  have hinv_lt : ∀ {u : ℕ}, u < ℓ → invIdx u < ℓ := fun {u} hu ↦ by
    dsimp only [invIdx]; split_ifs <;> omega
  have hidx_inv : ∀ {u : ℕ}, u < ℓ → idx (invIdx u) = u := fun {u} hu ↦ by
    dsimp only [idx, invIdx]; split_ifs <;> omega
  let fRaw : Fin (ℓ + 1) → V := fun t ↦
    if ht : t.val < ℓ then g ⟨idx t.val, hidx_lt ht⟩ else w
  have hfRaw_eq_w : ∀ t : Fin (ℓ + 1), t.val = ℓ → fRaw t = w := fun t ht ↦ by
    dsimp only [fRaw]; split_ifs
    · omega
    · rfl
  have hfRaw_lt : ∀ (t : Fin (ℓ + 1)) (ht : t.val < ℓ),
      fRaw t = g ⟨idx t.val, hidx_lt ht⟩ := fun t ht ↦ by
    dsimp only [fRaw]; split_ifs; rfl
  have hfRaw_inj : Function.Injective fRaw := fun a b hab ↦ by
    dsimp only [fRaw] at hab
    split_ifs at hab with ha hb hb
    · have hg_eq := Fin.mk.inj (g.injective hab)
      dsimp only [idx] at hg_eq
      ext; split_ifs at hg_eq <;> omega
    · change f (⟨idx a.val, hidx_lt ha⟩ + i) = w at hab
      exact False.elim
        (hw_not (hab ▸ mem_image_of_mem f (mem_univ (⟨idx a.val, hidx_lt ha⟩ + i))))
    · change w = f (⟨idx b.val, hidx_lt hb⟩ + i) at hab
      exact False.elim (hw_not (hab.symm ▸ mem_image_of_mem f (mem_univ _)))
    · ext; omega
  let f' : Fin (ℓ + 1) ↪ V := ⟨fRaw, hfRaw_inj⟩
  refine ⟨f', ?_, ?_⟩
  · intro t
    have ht_lt : t.val < ℓ + 1 := t.isLt
    change R.Adj (fRaw t) (fRaw (t + 1))
    by_cases ht_eq : t.val = ℓ
    · have ht1_val : (t + 1 : Fin (ℓ + 1)).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ + 1), ht_eq,
          Nat.mod_self]
      have hlt0 : (t + 1 : Fin (ℓ + 1)).val < ℓ := by omega
      rw [hfRaw_eq_w t ht_eq, hfRaw_lt (t + 1) hlt0]
      have hidx0 : (⟨idx (t + 1 : Fin (ℓ + 1)).val, hidx_lt hlt0⟩ : Fin ℓ) =
          ⟨0, by omega⟩ := by
        ext; dsimp only [idx]; rw [ht1_val]; split_ifs <;> omega
      rw [hidx0, hg_0]; exact hwi
    · have ht_lt_ℓ : t.val < ℓ := by omega
      by_cases ht_last : t.val = ℓ - 1
      · have ht1_val : (t + 1 : Fin (ℓ + 1)).val = ℓ := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ + 1), ht_last]
          rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hfRaw_lt t ht_lt_ℓ, hfRaw_eq_w (t + 1) ht1_val]
        have hidx_k : (⟨idx t.val, hidx_lt ht_lt_ℓ⟩ : Fin ℓ) = k := by
          ext; dsimp only [idx]; split_ifs <;> omega
        rw [hidx_k, hg_k]; exact hwj.symm
      · have ht1_val : (t + 1 : Fin (ℓ + 1)).val = t.val + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < ℓ + 1)]
          exact Nat.mod_eq_of_lt (by omega : t.val + 1 < ℓ + 1)
        have ht1_lt_ℓ : (t + 1 : Fin (ℓ + 1)).val < ℓ := by rw [ht1_val]; omega
        rw [hfRaw_lt t ht_lt_ℓ, hfRaw_lt (t + 1) ht1_lt_ℓ]
        by_cases htk : t.val + 1 < k.val
        · have h1 : (⟨idx t.val, hidx_lt ht_lt_ℓ⟩ : Fin ℓ) = ⟨t.val, ht_lt_ℓ⟩ := by
            ext; dsimp only [idx]; split_ifs <;> omega
          have h2 : (⟨idx (t + 1 : Fin (ℓ + 1)).val, hidx_lt ht1_lt_ℓ⟩ : Fin ℓ) =
              ⟨t.val + 1, by omega⟩ := by
            ext; dsimp only [idx]; rw [ht1_val]; split_ifs; omega
          rw [h1, h2]
          exact hg_step (a := t.val) (by omega)
        · by_cases hteq : t.val + 1 = k.val
          · have h1 : (⟨idx t.val, hidx_lt ht_lt_ℓ⟩ : Fin ℓ) = ⟨k.val - 1, by omega⟩ := by
              ext; dsimp only [idx]; split_ifs <;> omega
            have h2 : (⟨idx (t + 1 : Fin (ℓ + 1)).val, hidx_lt ht1_lt_ℓ⟩ : Fin ℓ) =
                ⟨ℓ - 1, by omega⟩ := by
              ext; dsimp only [idx]; rw [ht1_val]; split_ifs; omega
            rw [h1, h2, hg_km1, hg_last]; exact hadj_pred.symm
          · have hidx_succ : idx (t.val + 1) + 1 < ℓ := by
              dsimp only [idx]; split_ifs; omega
            have h1 : (⟨idx t.val, hidx_lt ht_lt_ℓ⟩ : Fin ℓ) =
                ⟨idx (t.val + 1) + 1, hidx_succ⟩ := by
              ext; dsimp only [idx]; split_ifs <;> omega
            have h2 : (⟨idx (t + 1 : Fin (ℓ + 1)).val, hidx_lt ht1_lt_ℓ⟩ : Fin ℓ) =
                ⟨idx (t.val + 1), by omega⟩ := by
              ext; exact congrArg idx ht1_val
            rw [h1, h2]
            exact (hg_step (a := idx (t.val + 1)) hidx_succ).symm
  · ext x
    simp only [mem_image, mem_univ, true_and, mem_insert]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      change fRaw t = w ∨ ∃ y, f y = fRaw t
      by_cases ht : t.val < ℓ
      · rw [hfRaw_lt t ht]
        exact Or.inr ⟨⟨idx t.val, hidx_lt ht⟩ + i, rfl⟩
      · have hteq : t.val = ℓ := by have := t.isLt; omega
        rw [hfRaw_eq_w t hteq]
        exact Or.inl rfl
    · rintro (rfl | ⟨x₀, rfl⟩)
      · exact ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, hfRaw_eq_w ⟨ℓ, Nat.lt_succ_self ℓ⟩ rfl⟩
      · let u : Fin ℓ := x₀ - i
        have hlt : invIdx u.val < ℓ := hinv_lt u.isLt
        refine ⟨⟨invIdx u.val, hlt.trans (Nat.lt_succ_self ℓ)⟩, ?_⟩
        change fRaw ⟨invIdx u.val, hlt.trans (Nat.lt_succ_self ℓ)⟩ = f x₀
        rw [hfRaw_lt ⟨invIdx u.val, hlt.trans (Nat.lt_succ_self ℓ)⟩ hlt]
        have hu_eq : (⟨idx (invIdx u.val), hidx_lt hlt⟩ : Fin ℓ) = u := by
          ext; exact hidx_inv u.isLt
        rw [hu_eq]
        change f (u + i) = f x₀
        dsimp only [u]; rw [sub_add_cancel]

/-- **Chvátal–Erdős red-cycle extension step** (`main.tex`, Section 5, proof of
Claim 5.3): given an `n`-fit graph `G` (`10 ^ 80 ≤ n`), two-coloring `C`, disjoint
`V₁, V₂` of size at least `0.99 * n - 1` whose cross edges are colored `c_blue`, no blue hub,
and `Bad` of size `≤ 1` outside which vertices have `≥ 0.23 * n` neighbors in both `V₁` and
`V₂`, any red cycle `f` of length `ℓ ≥ 0.96 * n` contained in `insert v_ext W₁` (where
`W₁ = redDenseSet n R B V₁`) can be extended to insert any `w ∈ W₁ \ univ.image f`. -/
theorem claim_redcycle_extend {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {c_red c_blue : Fin 2} (hc : c_red ≠ c_blue) {V₁ V₂ Bad : Finset V}
    (hn : 10 ^ 80 ≤ n) (hG : IsNFit n G) (hdisj : Disjoint V₁ V₂)
    (hV₁ : (0.99 : ℝ) * n - 1 ≤ #V₁) (hV₂ : (0.99 : ℝ) * n - 1 ≤ #V₂)
    (hcross : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → G.Adj u v → (C.labelGraph c_blue).Adj u v)
    (hno_hub : ¬∃ w : V, (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ V₁) ∧
      (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ V₂))
    (hBad_card : #Bad ≤ 1)
    (hBad_deg : ∀ v ∉ Bad, (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₁) ∧
      (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₂))
    {ℓ : ℕ} [NeZero ℓ] {f : Fin ℓ ↪ V} {v_ext w : V}
    (hcyc : ∀ idx : Fin ℓ, (C.labelGraph c_red).Adj (f idx) (f (idx + 1)))
    (hℓ : (0.96 : ℝ) * n ≤ ℓ)
    (hf_sub : univ.image f ⊆ insert v_ext
      (redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁))
    (hw_mem : w ∈ redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) V₁)
    (hw_not : w ∉ univ.image f) :
    ∃ f' : Fin (ℓ + 1) ↪ V,
      (∀ idx : Fin (ℓ + 1), (C.labelGraph c_red).Adj (f' idx) (f' (idx + 1))) ∧
        univ.image f' = insert w (univ.image f) := by
  let R := C.labelGraph c_red
  let B := C.labelGraph c_blue
  let W₁ := redDenseSet n R B V₁
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpow9 : (n : ℝ) ^ (0.9 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * n := rpow_zero_point_nine_le hn
  have hrpow17 : (n : ℝ) ^ (1.7 : ℝ) ≤ (1 / 10 ^ 16 : ℝ) * (n : ℝ) ^ 2 :=
    rpow_one_point_seven_le_sq hn
  have hℓ_ge3 : 3 ≤ ℓ := by
    have : (3 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  obtain ⟨hV₁_sub, _, hW₁_sdiff, _⟩ :=
    redDenseSet_structure_of_no_blue_hub C hc hn hG hdisj hV₁ hV₂ hcross hno_hub
      hBad_card hBad_deg
  have hW₁_V₁ : (#(W₁ \ V₁) : ℝ) ≤ (0.02 : ℝ) * n + 3 := by
    have hsub : W₁ \ V₁ ⊆ W₁ \ (V₁ \ Bad) := fun x hx ↦
      mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h ↦ (mem_sdiff.mp hx).2 (sdiff_subset h)⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans hW₁_sdiff
  have hV₁_ub : (#V₁ : ℝ) ≤ (1.01 : ℝ) * n := by
    have hun := card_finset_le_two_mul hG (V₁ ∪ V₂)
    have hcard_u : (#(V₁ ∪ V₂) : ℝ) = #V₁ + #V₂ := by
      exact_mod_cast card_union_of_disjoint hdisj
    linarith
  let Img := univ.image f
  have hImg_card : #Img = ℓ := by rw [card_image_of_injective _ f.injective, card_fin]
  let F₁ := insert v_ext (W₁ \ V₁)
  have hF₁_ub : (#F₁ : ℝ) ≤ (0.02 : ℝ) * n + 4 := by
    have h1 : #F₁ ≤ #(W₁ \ V₁) + 1 := card_insert_le v_ext (W₁ \ V₁)
    have h1_r : (#F₁ : ℝ) ≤ #(W₁ \ V₁) + 1 := by exact_mod_cast h1
    linarith
  have hV₁_miss : (#(V₁ \ Img) : ℝ) ≤ (0.07 : ℝ) * n + 4 := by
    have hsub : Img ⊆ (Img ∩ V₁) ∪ F₁ := fun x hx ↦ by
      by_cases hxV : x ∈ V₁
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxV⟩)
      · exact mem_union_right _ <| by
          rcases mem_insert.mp (hf_sub hx) with rfl | hxW
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxW, hxV⟩)
    have hle1 : #Img ≤ #(Img ∩ V₁) + #F₁ := (card_le_card hsub).trans (card_union_le _ _)
    have hsplit : #(V₁ ∩ Img) + #(V₁ \ Img) = #V₁ := card_inter_add_card_sdiff V₁ Img
    rw [inter_comm] at hsplit
    have h_r : (#Img : ℝ) ≤ #(Img ∩ V₁) + #F₁ := by exact_mod_cast hle1
    have hsp_r : (#(Img ∩ V₁) : ℝ) + #(V₁ \ Img) = #V₁ := by exact_mod_cast hsplit
    have hImg_r : (ℓ : ℝ) = #Img := by exact_mod_cast hImg_card.symm
    linarith
  let S₁ : Finset (Fin ℓ) := univ.filter fun i ↦ R.Adj w (f i) ∧ f i ∈ V₁
  let A : Finset (Fin ℓ) := univ.filter fun i ↦ R.Adj w (f i) ∧ f i ∈ V₁ ∧ f (i - 1) ∈ V₁
  have hS₁_lb : (0.15 : ℝ) * n - 4 ≤ #S₁ := by
    let N := R.neighborFinset w ∩ V₁
    have hN_sub : N ⊆ (N ∩ Img) ∪ (V₁ \ Img) := fun x hx ↦ by
      by_cases hxI : x ∈ Img
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxI⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxI⟩)
    have hN_img_le : #(N ∩ Img) ≤ #S₁ := by
      have hsub_img : N ∩ Img ⊆ S₁.image f := fun x hx ↦ by
        obtain ⟨hxN, hxI⟩ := mem_inter.mp hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp hxI
        rw [mem_inter, mem_neighborFinset] at hxN
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hxN.1, hxN.2⟩, rfl⟩
      exact (card_le_card hsub_img).trans (card_image_le)
    have hN_le : #N ≤ #S₁ + #(V₁ \ Img) := by
      have h1 := (card_le_card hN_sub).trans (card_union_le _ _)
      omega
    have hN_le_r : (#N : ℝ) ≤ #S₁ + #(V₁ \ Img) := by exact_mod_cast hN_le
    linarith [(mem_redDenseSet.mp hw_mem).1]
  let g_pred : Fin ℓ ↪ V :=
    ⟨fun i ↦ f (i - 1), fun a b h ↦ sub_left_injective (f.injective h)⟩
  have hA_lb : (0.12 : ℝ) * n ≤ #A := by
    have hsub : (S₁ \ A).image g_pred ⊆ F₁ := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hiS, hi_not_A⟩ := mem_sdiff.mp hi
      obtain ⟨_, hwr, hfi⟩ := mem_filter.mp hiS
      have hnotV₁ : f (i - 1) ∉ V₁ := fun hmem ↦
        hi_not_A (mem_filter.mpr ⟨mem_univ i, hwr, hfi, hmem⟩)
      change f (i - 1) ∈ F₁
      rcases mem_insert.mp (hf_sub (mem_image_of_mem f (mem_univ (i - 1)))) with hve | hxW
      · rw [hve]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxW, hnotV₁⟩)
    have hdiff_le : #(S₁ \ A) ≤ #F₁ := by
      rw [← card_image_of_injective (S₁ \ A) g_pred.injective]
      exact card_le_card hsub
    have hAS : A ⊆ S₁ := fun i hi ↦ by
      obtain ⟨_, h1, h2, _⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ i, h1, h2⟩
    have hsum : #A + #(S₁ \ A) = #S₁ := by
      rw [add_comm]; exact card_sdiff_add_card_eq_card hAS
    have h_r : (#A : ℝ) + #F₁ ≥ #S₁ := by
      have h1 : #S₁ ≤ #A + #F₁ := by omega
      exact_mod_cast h1
    linarith
  let U : Finset V := A.image g_pred
  have hU_card : #U = #A := card_image_of_injective A g_pred.injective
  have hU_lb : (0.12 : ℝ) * n ≤ #U := by rw [hU_card]; exact hA_lb
  have hU_ub : (#U : ℝ) ≤ 2 * (n : ℝ) := by
    linarith [card_finset_le_two_mul hG U]
  have hU_V₁ : U ⊆ V₁ := fun x hx ↦ by
    obtain ⟨i, hiA, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hiA).2.2.2
  have hB_ie : (#(B.interedges U U) : ℝ) ≤ (#U : ℝ) * (n : ℝ) ^ (0.9 : ℝ) + 2 * (n : ℝ) := by
    rw [card_interedges_eq_sum_deg, Nat.cast_sum]
    have hpt : ∀ x ∈ U, (#(B.neighborFinset x ∩ U) : ℝ) ≤
        (n : ℝ) ^ (0.9 : ℝ) + if x ∈ Bad then 2 * (n : ℝ) else 0 := fun x hxU ↦ by
      split_ifs with hxB
      · have hx_le : (#(B.neighborFinset x ∩ U) : ℝ) ≤ #U :=
          Nat.cast_le.mpr (card_le_card inter_subset_right)
        have hr0 : (0 : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) := by positivity
        linarith
      · have hxW : x ∈ W₁ := hV₁_sub (mem_sdiff.mpr ⟨hU_V₁ hxU, hxB⟩)
        have hsub : B.neighborFinset x ∩ U ⊆ B.neighborFinset x ∩ V₁ :=
          inter_subset_inter_left hU_V₁
        have hle := (Nat.cast_le.mpr (card_le_card hsub)).trans (mem_redDenseSet.mp hxW).2
        linarith
    have hsum_le : ∑ x ∈ U, (#(B.neighborFinset x ∩ U) : ℝ) ≤
        ∑ x ∈ U, ((n : ℝ) ^ (0.9 : ℝ) + if x ∈ Bad then 2 * (n : ℝ) else 0) :=
      sum_le_sum hpt
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter] at hsum_le
    rw [sum_const, nsmul_eq_mul] at hsum_le
    have hfilt : #(U.filter fun x ↦ x ∈ Bad) ≤ 1 :=
      (card_le_card fun x hx ↦ (mem_filter.mp hx).2).trans hBad_card
    have hfilt_r : (#(U.filter fun x ↦ x ∈ Bad) : ℝ) ≤ 1 := by exact_mod_cast hfilt
    nlinarith
  have hG_ie := (abs_sub_le_iff.mp (hG.interedges_bound U U)).2
  have hadd_ie : (#(R.interedges U U) : ℝ) + #(B.interedges U U) = #(G.interedges U U) := by
    exact_mod_cast card_interedges_labelGraph_add C hc U U
  have hB_ub2 : (#U : ℝ) * (n : ℝ) ^ (0.9 : ℝ) ≤ (2 / 10 ^ 8 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
  have hn_ub2 : 2 * (n : ℝ) ≤ (2 / 10 ^ 80 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
  have hUU_sq : (0.0144 : ℝ) * (n : ℝ) ^ 2 ≤ (#U : ℝ) ^ 2 := by nlinarith
  have hR_pos : (0 : ℝ) < #(R.interedges U U) := by linarith
  obtain ⟨⟨u, v⟩, huv⟩ := card_pos.mp (by exact_mod_cast hR_pos)
  rw [mem_interedges_iff] at huv
  obtain ⟨huU, hvU, huv_adj⟩ := huv
  obtain ⟨i, hiA, rfl⟩ := mem_image.mp huU
  obtain ⟨j, hjA, rfl⟩ := mem_image.mp hvU
  have hij_ne : i ≠ j := fun h ↦ R.ne_of_adj huv_adj (by rw [h])
  have hwi : R.Adj w (f i) := (mem_filter.mp hiA).2.1
  have hwj : R.Adj w (f j) := (mem_filter.mp hjA).2.1
  exact cycle_extend_of_chord hℓ_ge3 hcyc hw_not hij_ne hwi hwj huv_adj

/-- **Claim 5.3** (`main.tex`, lines 700–705): in a two-edge-colored `n`-fit
graph `G` (`n` sufficiently large) with disjoint `U₁, U₂` of size at least `0.99 * n - 1` whose
cross edges have color `c_blue` and with no vertex having `≥ n ^ 0.9` `c_blue`-neighbors in both
`U₁` and `U₂`, the induced subgraph `(C.labelGraph c_red).induce (W₁ : Set V)` (where
`W₁ = redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) U₁`) contains `cycleGraph ℓ` for
every `3 ≤ ℓ ≤ #W₁`; moreover, if some `v ∉ W₁` has at least two `c_red`-neighbors in `W₁`, then
`C.labelGraph c_red` also contains `cycleGraph (#W₁ + 1)`. -/
theorem claim_redcycle :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
      {c_red c_blue : Fin 2} {U₁ U₂ : Finset V},
      c_red ≠ c_blue → n₀ ≤ n → IsNFit n G → Disjoint U₁ U₂ →
      (0.99 : ℝ) * n - 1 ≤ #U₁ → (0.99 : ℝ) * n - 1 ≤ #U₂ →
      (∀ ⦃u v : V⦄, u ∈ U₁ → v ∈ U₂ → G.Adj u v → (C.labelGraph c_blue).Adj u v) →
      (¬∃ w : V, (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ U₁) ∧
        (n : ℝ) ^ (0.9 : ℝ) ≤ #((C.labelGraph c_blue).neighborFinset w ∩ U₂)) →
      (∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ →
        ℓ ≤ #(redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) U₁) →
        cycleGraph ℓ ⊑ (C.labelGraph c_red).induce
          (redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) U₁ : Set V)) ∧
      (∀ ⦃v : V⦄, v ∉ redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) U₁ →
        2 ≤ #((C.labelGraph c_red).neighborFinset v ∩
          redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) U₁) →
        cycleGraph (#(redDenseSet n (C.labelGraph c_red) (C.labelGraph c_blue) U₁) + 1) ⊑
          C.labelGraph c_red) := by
  obtain ⟨n_deg, hdeg_claim⟩ := claim_degree
  obtain ⟨n_short, hshort⟩ := exists_short_red_cycle_of_isNFit
  obtain ⟨n_ext, hext⟩ := exists_external_base_red_cycle_of_isNFit
  refine ⟨max (max (10 ^ 80) n_deg) (max n_short n_ext), ?_⟩
  intro n V _ _ G _ C c_red c_blue U₁ U₂ hc hn hG hdisj hU₁ hU₂ hcross hno_hub
  have hn80 : 10 ^ 80 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_deg : n_deg ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_short : n_short ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_ext : n_ext ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn80
  let R := C.labelGraph c_red
  let B := C.labelGraph c_blue
  let W₁ := redDenseSet n R B U₁
  let Bad := univ.filter fun v ↦
    (#(G.neighborFinset v ∩ U₁) : ℝ) < (0.23 : ℝ) * n ∨
      (#(G.neighborFinset v ∩ U₂) : ℝ) < (0.23 : ℝ) * n
  have hBad_card : #Bad ≤ 1 := hdeg_claim G hn_deg hG hdisj hU₁ hU₂
  have hBad_deg : ∀ v ∉ Bad, (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ U₁) ∧
      (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ U₂) := by
    intro v hv; simp only [Bad, mem_filter, mem_univ, true_and, not_or, not_lt] at hv; exact hv
  obtain ⟨hU₁_sub, _, _, _⟩ :=
    redDenseSet_structure_of_no_blue_hub C hc hn80 hG hdisj hU₁ hU₂ hcross hno_hub hBad_card
      hBad_deg
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ3 hℓW
    change ℓ ≤ #W₁ at hℓW
    by_cases hℓ_short : (ℓ : ℝ) ≤ (0.97 : ℝ) * n
    · have : NeZero ℓ := ⟨by omega⟩
      obtain ⟨f, hf_adj, hf_img⟩ :=
        hshort G C hc hn_short hG hdisj hU₁ hU₂ hcross hno_hub hℓ3 hℓ_short
      exact cycleGraph_isContained_induce_of_fin_embedding_eq rfl f hf_adj hf_img
    · push Not at hℓ_short
      set ℓ₀ : ℕ := ⌊(0.97 : ℝ) * n⌋₊
      have hℓ₀_ub : (ℓ₀ : ℝ) ≤ (0.97 : ℝ) * n := Nat.floor_le (by positivity)
      have hℓ₀_lb : (0.96 : ℝ) * n ≤ ℓ₀ := by
        have h1 : (0.97 : ℝ) * n < (ℓ₀ : ℝ) + 1 := Nat.lt_floor_add_one ((0.97 : ℝ) * n)
        linarith
      have hℓ₀_ge3 : 3 ≤ ℓ₀ := by exact_mod_cast (by linarith : (3 : ℝ) ≤ ℓ₀)
      have hℓ₀_le_ℓ : ℓ₀ ≤ ℓ := by exact_mod_cast (by linarith : (ℓ₀ : ℝ) ≤ ℓ)
      have : NeZero ℓ₀ := ⟨by omega⟩
      obtain ⟨f₀, hf₀_adj, hf₀_img⟩ :=
        hshort G C hc hn_short hG hdisj hU₁ hU₂ hcross hno_hub hℓ₀_ge3 hℓ₀_ub
      have hwalk : ∀ d : ℕ, ℓ₀ + d ≤ #W₁ →
          ∃ f : Fin (ℓ₀ + d) ↪ V,
            (∀ idx : Fin (ℓ₀ + d), R.Adj (f idx) (f (idx + 1))) ∧ univ.image f ⊆ W₁ := by
        intro d
        induction d with
        | zero =>
          intro _
          exact ⟨f₀, hf₀_adj, hf₀_img⟩
        | succ d ih =>
          intro hd_le
          obtain ⟨f, hf_adj, hf_img⟩ := ih (by omega)
          have hw_ex : ∃ w ∈ W₁, w ∉ univ.image f := by
            by_contra hnone
            push Not at hnone
            have hle : #W₁ ≤ #(univ.image f) := card_le_card hnone
            rw [card_image_of_injective _ f.injective, card_fin] at hle
            omega
          obtain ⟨w, hw_W, hw_not⟩ := hw_ex
          have : NeZero (ℓ₀ + d) := ⟨by omega⟩
          have hℓ_d : (0.96 : ℝ) * n ≤ (ℓ₀ + d : ℕ) := by
            have : (ℓ₀ : ℝ) ≤ (ℓ₀ + d : ℕ) := by exact_mod_cast (by omega : ℓ₀ ≤ ℓ₀ + d)
            linarith
          obtain ⟨f', hf'_adj, hf'_img⟩ :=
            claim_redcycle_extend C hc hn80 hG hdisj hU₁ hU₂ hcross hno_hub hBad_card hBad_deg
              hf_adj hℓ_d (hf_img.trans (subset_insert w W₁)) hw_W hw_not
          refine ⟨f', hf'_adj, ?_⟩
          rw [hf'_img]
          exact insert_subset hw_W hf_img
      obtain ⟨f, hf_adj, hf_img⟩ := hwalk (ℓ - ℓ₀) (by omega)
      have : NeZero ℓ := ⟨by omega⟩
      have : NeZero (ℓ₀ + (ℓ - ℓ₀)) := ⟨by omega⟩
      exact cycleGraph_isContained_induce_of_fin_embedding_eq (by omega) f hf_adj hf_img
  · intro v hv_not hv_deg
    change v ∉ W₁ at hv_not
    change 2 ≤ #(R.neighborFinset v ∩ W₁) at hv_deg
    change cycleGraph (#W₁ + 1) ⊑ R
    set ℓ₁ : ℕ := 2 * ⌈(0.48 : ℝ) * n⌉₊ + 1
    have hℓ₁_lb : (0.96 : ℝ) * n ≤ ℓ₁ := by
      have hc1 : (0.48 : ℝ) * n ≤ ⌈(0.48 : ℝ) * n⌉₊ := Nat.le_ceil _
      have hc1_r : (2 : ℝ) * ⌈(0.48 : ℝ) * n⌉₊ + 1 = (ℓ₁ : ℝ) := by
        dsimp only [ℓ₁]; push_cast; ring
      linarith
    have hℓ₁_ub : (ℓ₁ : ℝ) ≤ (0.96 : ℝ) * n + 3 := by
      have hc1 : (⌈(0.48 : ℝ) * n⌉₊ : ℝ) ≤ (0.48 : ℝ) * n + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hc1_r : (2 : ℝ) * ⌈(0.48 : ℝ) * n⌉₊ + 1 = (ℓ₁ : ℝ) := by
        dsimp only [ℓ₁]; push_cast; ring
      linarith
    have hW₁_lb : (0.99 : ℝ) * n - 2 ≤ #W₁ := by
      have h1 : #U₁ ≤ #(U₁ \ Bad) + 1 := by
        have := le_card_sdiff Bad U₁
        omega
      have h2 : #(U₁ \ Bad) ≤ #W₁ := card_le_card hU₁_sub
      have h1_r : (#U₁ : ℝ) ≤ #W₁ + 1 := by exact_mod_cast h1.trans (Nat.add_le_add_right h2 1)
      linarith
    have hℓ₁_le_W₁ : ℓ₁ ≤ #W₁ + 1 := by exact_mod_cast (by linarith : (ℓ₁ : ℝ) ≤ (#W₁ : ℝ) + 1)
    obtain ⟨f₁, hf₁_adj, hv_in₁, hf₁_img⟩ :=
      hext G C hc hn_ext hG hdisj hU₁ hU₂ hcross hno_hub hv_not hv_deg
    have hwalk : ∀ d : ℕ, ℓ₁ + d ≤ #W₁ + 1 →
        ∃ f : Fin (ℓ₁ + d) ↪ V,
          (∀ idx : Fin (ℓ₁ + d), R.Adj (f idx) (f (idx + 1))) ∧
            v ∈ univ.image f ∧ univ.image f ⊆ insert v W₁ := by
      intro d
      induction d with
      | zero =>
        intro _
        exact ⟨f₁, hf₁_adj, hv_in₁, hf₁_img⟩
      | succ d ih =>
        intro hd_le
        obtain ⟨f, hf_adj, hv_in, hf_img⟩ := ih (by omega)
        have hw_ex : ∃ w ∈ W₁, w ∉ univ.image f := by
          by_contra hnone
          push Not at hnone
          have hsub : insert v W₁ ⊆ univ.image f := insert_subset hv_in hnone
          have hle : #(insert v W₁) ≤ #(univ.image f) := card_le_card hsub
          rw [card_insert_of_notMem hv_not, card_image_of_injective _ f.injective,
            card_fin] at hle
          omega
        obtain ⟨w, hw_W, hw_not⟩ := hw_ex
        have : NeZero (ℓ₁ + d) := ⟨by omega⟩
        have hℓ_d : (0.96 : ℝ) * n ≤ (ℓ₁ + d : ℕ) := by
          have : (ℓ₁ : ℝ) ≤ (ℓ₁ + d : ℕ) := by exact_mod_cast (by omega : ℓ₁ ≤ ℓ₁ + d)
          linarith
        obtain ⟨f', hf'_adj, hf'_img⟩ :=
          claim_redcycle_extend C hc hn80 hG hdisj hU₁ hU₂ hcross hno_hub hBad_card hBad_deg
            hf_adj hℓ_d hf_img hw_W hw_not
        refine ⟨f', hf'_adj, ?_, ?_⟩
        · rw [hf'_img]; exact mem_insert_of_mem hv_in
        · rw [hf'_img]; exact insert_subset (mem_insert_of_mem hw_W) hf_img
    obtain ⟨f, hf_adj, _, _⟩ := hwalk (#W₁ + 1 - ℓ₁) (by omega)
    have : NeZero (ℓ₁ + (#W₁ + 1 - ℓ₁)) := ⟨by omega⟩
    exact cycleGraph_isContained_of_fin_embedding_eq (by omega) f hf_adj

end RedLongCycles

/-! ### 3. Structured Bipartite Cycle Theorem -/

section LemmaD

private lemma blue_cycles_of_asymmetric_hub {n n_path : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
    {c_red c_blue : Fin 2} (hc : c_red ≠ c_blue) {V₁ V₂ W₁ W₂ : Finset V} {s : V}
    (hn80 : 10 ^ 80 ≤ n) (hn_path : 4 * n_path ≤ n) (hG : IsNFit n G)
    (hdisj : Disjoint V₁ V₂) (hV₁ : (0.99 : ℝ) * n ≤ #V₁) (hV₂ : (0.99 : ℝ) * n ≤ #V₂)
    (hcross : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → G.Adj u v → (C.labelGraph c_blue).Adj u v)
    (hBad_deg : ∀ v : V, v ≠ s → (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₁) ∧
      (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₂))
    (hV₁_sub : V₁ \ {s} ⊆ W₁) (hV₂_sub : V₂ \ {s} ⊆ W₂)
    (hW₁_card : #W₁ = n - 1) (hW₂_card : #W₂ = n - 1) (hW_disj : Disjoint W₁ W₂)
    (hW_cover : univ \ {s} ⊆ W₁ ∪ W₂) (hs_not_W₂ : s ∉ W₂)
    (hs_red₁ : #((C.labelGraph c_red).neighborFinset s ∩ W₁) ≤ 1)
    (hs_red₂ : #((C.labelGraph c_red).neighborFinset s ∩ W₂) ≤ 1)
    (hs_blue₂ : (#((C.labelGraph c_blue).neighborFinset s ∩ V₂) : ℝ) < (n : ℝ) ^ (0.9 : ℝ))
    (hred₁_part1 : ∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ → ℓ ≤ #W₁ → cycleGraph ℓ ⊑ C.labelGraph c_red)
    (hred₁_part2 : ∀ ⦃v : V⦄, v ∉ W₁ → 2 ≤ #((C.labelGraph c_red).neighborFinset v ∩ W₁) →
      cycleGraph (#W₁ + 1) ⊑ C.labelGraph c_red)
    (hpath : ∀ {s_p t_p : Finset V},
      (C.labelGraph c_blue).IsStronglyUniform (1 / 1000 : ℝ) s_p t_p →
      (2 / 5 : ℝ) ≤ ((C.labelGraph c_blue).edgeDensity s_p t_p : ℝ) →
      n_path ≤ #s_p → n_path ≤ #t_p → ∀ {v₁ v₂ : V}, v₁ ∈ s_p → v₂ ∈ t_p →
      ∀ {k : ℕ}, Odd k → 3 ≤ k →
      (k : ℝ) ≤ 2 * (1 - 2 * (1 / 1000 : ℝ) / (2 / 5 : ℝ)) * min #s_p #t_p →
      ∃ p : (C.labelGraph c_blue).Walk v₁ v₂,
        p.IsPath ∧ p.length = k ∧ ∀ z ∈ p.support, z ∈ s_p ∪ t_p) :
    ∃ c : Fin 2, ∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ → ℓ ≤ n → cycleGraph ℓ ⊑ C.labelGraph c := by
  let R := C.labelGraph c_red
  let B := C.labelGraph c_blue
  have hn_r : (10 ^ 80 : ℝ) ≤ n := by exact_mod_cast hn80
  have hrpow9 : (n : ℝ) ^ (0.9 : ℝ) ≤ (1 / 10 ^ 8 : ℝ) * n := rpow_zero_point_nine_le hn80
  have hs_G_split : #(G.neighborFinset s) =
      #(G.neighborFinset s ∩ W₁) + #(G.neighborFinset s ∩ W₂) := by
    have heq : G.neighborFinset s =
        (G.neighborFinset s ∩ W₁) ∪ (G.neighborFinset s ∩ W₂) := by
      ext x; simp only [mem_union, mem_inter, mem_neighborFinset]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases mem_union.mp (hW_cover (mem_sdiff.mpr ⟨mem_univ x, by
        simp [(G.ne_of_adj hx).symm]⟩)) with hx1 | hx2
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr ⟨hx, hx2⟩
    conv_lhs => rw [heq]
    rw [card_union_of_disjoint (hW_disj.mono inter_subset_right inter_subset_right)]
  have hs_GW₂ : 2 ≤ #(G.neighborFinset s ∩ W₂) := by
    have hdeg := hG.min_deg s
    rw [← card_neighborFinset_eq_degree] at hdeg
    have hle1 : #(G.neighborFinset s ∩ W₁) ≤ #W₁ := card_le_card inter_subset_right
    omega
  have hs_BW₂ : 1 ≤ #(B.neighborFinset s ∩ W₂) := by
    have hadd := card_neighborFinset_labelGraph_add C hc s W₂
    dsimp only [R, B] at hs_red₂ ⊢
    omega
  obtain ⟨w, hw_mem⟩ := card_pos.mp hs_BW₂
  rw [mem_inter, mem_neighborFinset] at hw_mem
  obtain ⟨hsw, hw_W₂⟩ := hw_mem
  have hw_ne_s : w ≠ s := fun h ↦ hs_not_W₂ (h ▸ hw_W₂)
  have hw_not_W₁ : w ∉ W₁ := Finset.disjoint_left.mp hW_disj.symm hw_W₂
  by_cases hw_red : 2 ≤ #(R.neighborFinset w ∩ W₁)
  · refine ⟨c_red, fun ℓ hℓ3 hℓn ↦ ?_⟩
    by_cases hlt : ℓ ≤ #W₁
    · exact hred₁_part1 hℓ3 hlt
    · have heq : ℓ = #W₁ + 1 := by omega
      rw [heq]
      exact hred₁_part2 hw_not_W₁ hw_red
  · push Not at hw_red
    have hw_red_le : #(R.neighborFinset w ∩ W₁) ≤ 1 := by omega
    have hV₁_ub : (#V₁ : ℝ) ≤ (1.01 : ℝ) * n := by
      have hun := card_finset_le_two_mul hG (V₁ ∪ V₂)
      have hcu : (#(V₁ ∪ V₂) : ℝ) = #V₁ + #V₂ := by exact_mod_cast card_union_of_disjoint hdisj
      linarith
    have hV₁s_lb : (0.99 : ℝ) * n - 1 ≤ #(V₁ \ {s}) := by
      have h1 : #V₁ ≤ #(V₁ \ {s}) + 1 := by
        have := le_card_sdiff {s} V₁
        simp only [card_singleton] at this
        omega
      have h1_r : (#V₁ : ℝ) ≤ #(V₁ \ {s}) + 1 := by exact_mod_cast h1
      linarith
    have hV₂s_lb : (0.99 : ℝ) * n - 1 ≤ #(V₂ \ {s}) := by
      have h1 : #V₂ ≤ #(V₂ \ {s}) + 1 := by
        have := le_card_sdiff {s} V₂
        simp only [card_singleton] at this
        omega
      have h1_r : (#V₂ : ℝ) ≤ #(V₂ \ {s}) + 1 := by exact_mod_cast h1
      linarith
    have hW₂_sdiff : (#(W₂ \ (V₂ \ {s})) : ℝ) ≤ (0.01 : ℝ) * n := by
      have hs1 := card_sdiff_add_card_eq_card hV₂_sub
      have h1_r : (#(W₂ \ (V₂ \ {s})) : ℝ) + #(V₂ \ {s}) = #W₂ := by exact_mod_cast hs1
      have hW₂_r : (#W₂ : ℝ) = n - 1 := by
        rw [hW₂_card, Nat.cast_sub hG.one_le, Nat.cast_one]
      linarith
    have hW₁_sdiff : (#(W₁ \ (V₁ \ {s})) : ℝ) ≤ (0.01 : ℝ) * n := by
      have hs1 := card_sdiff_add_card_eq_card hV₁_sub
      have h1_r : (#(W₁ \ (V₁ \ {s})) : ℝ) + #(V₁ \ {s}) = #W₁ := by exact_mod_cast hs1
      have hW₁_r : (#W₁ : ℝ) = n - 1 := by
        rw [hW₁_card, Nat.cast_sub hG.one_le, Nat.cast_one]
      linarith
    have hs_BW₂_ub : (#(B.neighborFinset s ∩ W₂) : ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) + (0.01 : ℝ) * n := by
      have heq : B.neighborFinset s ∩ V₂ = B.neighborFinset s ∩ (V₂ \ {s}) := by
        ext x; simp only [mem_inter, mem_neighborFinset, mem_sdiff, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, (B.ne_of_adj h1).symm⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
      have hsub : B.neighborFinset s ∩ W₂ ⊆ (B.neighborFinset s ∩ V₂) ∪ (W₂ \ (V₂ \ {s})) := by
        intro x hx
        rw [mem_inter] at hx
        by_cases hxV : x ∈ V₂ \ {s}
        · exact mem_union_left _ (by rw [heq]; exact mem_inter.mpr ⟨hx.1, hxV⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx.2, hxV⟩)
      have hle_r : (#(B.neighborFinset s ∩ W₂) : ℝ) ≤
          #(B.neighborFinset s ∩ V₂) + #(W₂ \ (V₂ \ {s})) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      linarith
    have hs_BV₁s : (0.97 : ℝ) * n ≤ #(B.neighborFinset s ∩ (V₁ \ {s})) := by
      have hdeg := hG.min_deg s
      rw [← card_neighborFinset_eq_degree, hs_G_split] at hdeg
      have hdeg_r : (n : ℝ) + 1 ≤ #(G.neighborFinset s ∩ W₁) + #(G.neighborFinset s ∩ W₂) := by
        exact_mod_cast hdeg
      have hadd₂ : (#(R.neighborFinset s ∩ W₂) : ℝ) + #(B.neighborFinset s ∩ W₂) =
          #(G.neighborFinset s ∩ W₂) := by
        exact_mod_cast card_neighborFinset_labelGraph_add C hc s W₂
      have hadd₁ : (#(R.neighborFinset s ∩ W₁) : ℝ) + #(B.neighborFinset s ∩ W₁) =
          #(G.neighborFinset s ∩ W₁) := by
        exact_mod_cast card_neighborFinset_labelGraph_add C hc s W₁
      have hs_r₁ : (#(R.neighborFinset s ∩ W₁) : ℝ) ≤ 1 := by exact_mod_cast hs_red₁
      have hs_r₂ : (#(R.neighborFinset s ∩ W₂) : ℝ) ≤ 1 := by exact_mod_cast hs_red₂
      have hsub_W₁ : B.neighborFinset s ∩ W₁ ⊆
          (B.neighborFinset s ∩ (V₁ \ {s})) ∪ (W₁ \ (V₁ \ {s})) := by
        intro x hx; rw [mem_inter] at hx
        by_cases hxV : x ∈ V₁ \ {s}
        · exact mem_union_left _ (mem_inter.mpr ⟨hx.1, hxV⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx.2, hxV⟩)
      have hle_W₁ : (#(B.neighborFinset s ∩ W₁) : ℝ) ≤
          #(B.neighborFinset s ∩ (V₁ \ {s})) + #(W₁ \ (V₁ \ {s})) := by
        exact_mod_cast (card_le_card hsub_W₁).trans (card_union_le _ _)
      linarith
    have hw_BV₁s : (0.22 : ℝ) * n ≤ #(B.neighborFinset w ∩ (V₁ \ {s})) := by
      have hw_G := (hBad_deg w hw_ne_s).1
      have h1 : #(G.neighborFinset w ∩ V₁) ≤ #(G.neighborFinset w ∩ (V₁ \ {s})) + 1 := by
        simpa using card_inter_sdiff_add_le (G.neighborFinset w) V₁ {s}
      have h1_r : (#(G.neighborFinset w ∩ V₁) : ℝ) ≤
          #(G.neighborFinset w ∩ (V₁ \ {s})) + 1 := by exact_mod_cast h1
      have hadd : (#(R.neighborFinset w ∩ (V₁ \ {s})) : ℝ) +
          #(B.neighborFinset w ∩ (V₁ \ {s})) = #(G.neighborFinset w ∩ (V₁ \ {s})) := by
        exact_mod_cast card_neighborFinset_labelGraph_add C hc w (V₁ \ {s})
      have hr_sub : (#(R.neighborFinset w ∩ (V₁ \ {s})) : ℝ) ≤ 1 := by
        have hle := card_le_card
          (inter_subset_inter (Subset.rfl : R.neighborFinset w ⊆ R.neighborFinset w) hV₁_sub)
        exact_mod_cast hle.trans hw_red_le
      linarith
    let S_s := B.neighborFinset s ∩ (V₁ \ {s})
    let S_w := B.neighborFinset w ∩ (V₁ \ {s})
    have hv₁_pos : 0 < #(S_s ∩ S_w) := by
      have hsub : S_s ∪ S_w ⊆ V₁ \ {s} := union_subset inter_subset_right inter_subset_right
      have hun := (card_le_card hsub).trans (card_le_card sdiff_subset)
      have hie := card_union_add_card_inter S_s S_w
      have h_r : (#S_s : ℝ) + #S_w ≤ #V₁ + #(S_s ∩ S_w) := by exact_mod_cast (by omega : _ ≤ _)
      exact_mod_cast (by linarith : (0 : ℝ) < #(S_s ∩ S_w))
    obtain ⟨v₁, hv₁_mem⟩ := card_pos.mp hv₁_pos
    rw [mem_inter, mem_inter, mem_inter, mem_neighborFinset, mem_neighborFinset] at hv₁_mem
    obtain ⟨⟨hsv₁, hv₁_V₁s⟩, ⟨hwv₁, _⟩⟩ := hv₁_mem
    have hv₁_V₁ : v₁ ∈ V₁ := (mem_sdiff.mp hv₁_V₁s).1
    have hv₁_ne_s : v₁ ≠ s := by simpa using (mem_sdiff.mp hv₁_V₁s).2
    have hv₁_ne_w : v₁ ≠ w := fun h ↦ hw_not_W₁ (h ▸ hV₁_sub hv₁_V₁s)
    have hv₂_pos : 0 < #((B.neighborFinset v₁ ∩ (V₂ \ {s})).erase w) := by
      have hv₁_G := (hBad_deg v₁ hv₁_ne_s).2
      have heq : B.neighborFinset v₁ ∩ V₂ = G.neighborFinset v₁ ∩ V₂ := by
        ext x; simp only [mem_inter, mem_neighborFinset]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨C.labelGraph_le h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨hcross hv₁_V₁ h2 h1, h2⟩⟩
      have h1 : #(B.neighborFinset v₁ ∩ V₂) ≤ #(B.neighborFinset v₁ ∩ (V₂ \ {s})) + 1 := by
        simpa using card_inter_sdiff_add_le (B.neighborFinset v₁) V₂ {s}
      have h2 : #(B.neighborFinset v₁ ∩ (V₂ \ {s})) ≤
          #((B.neighborFinset v₁ ∩ (V₂ \ {s})).erase w) + 1 := by
        have := pred_card_le_card_erase (s := B.neighborFinset v₁ ∩ (V₂ \ {s})) (a := w)
        omega
      have h_r : (#(G.neighborFinset v₁ ∩ V₂) : ℝ) ≤
          #((B.neighborFinset v₁ ∩ (V₂ \ {s})).erase w) + 2 := by
        rw [← heq]; exact_mod_cast (by omega : #(B.neighborFinset v₁ ∩ V₂) ≤ _)
      exact_mod_cast (by linarith : (0 : ℝ) < #((B.neighborFinset v₁ ∩ (V₂ \ {s})).erase w))
    obtain ⟨v₂, hv₂_mem⟩ := card_pos.mp hv₂_pos
    rw [mem_erase, mem_inter, mem_neighborFinset] at hv₂_mem
    obtain ⟨hv₂_ne_w, hv₁v₂, hv₂_V₂s⟩ := hv₂_mem
    have hv₂_V₂ : v₂ ∈ V₂ := (mem_sdiff.mp hv₂_V₂s).1
    have hv₂_ne_s : v₂ ≠ s := by simpa using (mem_sdiff.mp hv₂_V₂s).2
    have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ Finset.disjoint_left.mp hdisj hv₁_V₁ (h ▸ hv₂_V₂)
    let S_v₂ := B.neighborFinset v₂ ∩ (V₁ \ {s})
    have hv₂_BV₁s : (0.22 : ℝ) * n ≤ #S_v₂ := by
      have hv₂_G := (hBad_deg v₂ hv₂_ne_s).1
      have heq : B.neighborFinset v₂ ∩ V₁ = G.neighborFinset v₂ ∩ V₁ := by
        ext x; simp only [mem_inter, mem_neighborFinset]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨C.labelGraph_le h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(hcross h2 hv₂_V₂ h1.symm).symm, h2⟩⟩
      have h1 : #(B.neighborFinset v₂ ∩ V₁) ≤ #S_v₂ + 1 := by
        simpa using card_inter_sdiff_add_le (B.neighborFinset v₂) V₁ {s}
      have h1_r : (#(G.neighborFinset v₂ ∩ V₁) : ℝ) ≤ #S_v₂ + 1 := by
        rw [← heq]; exact_mod_cast h1
      linarith
    have hv₃_pos : 0 < #((S_s ∩ S_v₂).erase v₁) := by
      have hsub : S_s ∪ S_v₂ ⊆ V₁ \ {s} := union_subset inter_subset_right inter_subset_right
      have hun := (card_le_card hsub).trans (card_le_card sdiff_subset)
      have hie := card_union_add_card_inter S_s S_v₂
      have h2 := pred_card_le_card_erase (s := S_s ∩ S_v₂) (a := v₁)
      have h_r : (#S_s : ℝ) + #S_v₂ ≤ #V₁ + #((S_s ∩ S_v₂).erase v₁) + 1 := by
        exact_mod_cast (by omega : #S_s + #S_v₂ ≤ #V₁ + #((S_s ∩ S_v₂).erase v₁) + 1)
      exact_mod_cast (by linarith : (0 : ℝ) < #((S_s ∩ S_v₂).erase v₁))
    obtain ⟨v₃, hv₃_mem⟩ := card_pos.mp hv₃_pos
    rw [mem_erase, mem_inter, mem_inter, mem_inter, mem_neighborFinset, mem_neighborFinset]
      at hv₃_mem
    obtain ⟨hv₃_ne_v₁, ⟨hsv₃, hv₃_V₁s⟩, ⟨hv₂v₃, _⟩⟩ := hv₃_mem
    have hv₃_V₁ : v₃ ∈ V₁ := (mem_sdiff.mp hv₃_V₁s).1
    have hv₃_ne_s : v₃ ≠ s := by simpa using (mem_sdiff.mp hv₃_V₁s).2
    have hv₃_ne_w : v₃ ≠ w := fun h ↦ hw_not_W₁ (h ▸ hV₁_sub hv₃_V₁s)
    have hv₃_ne_v₂ : v₃ ≠ v₂ := fun h ↦ Finset.disjoint_left.mp hdisj hv₃_V₁ (h ▸ hv₂_V₂)
    let V₁'' := (V₁ \ {s}).erase v₁
    let V₂'' := (V₂ \ {s}).erase w
    have hv₃_V₁'' : v₃ ∈ V₁'' := mem_erase.mpr ⟨hv₃_ne_v₁, hv₃_V₁s⟩
    have hv₂_V₂'' : v₂ ∈ V₂'' := mem_erase.mpr ⟨hv₂_ne_w, hv₂_V₂s⟩
    have hV₁''_disj : Disjoint V₁'' V₂'' :=
      hdisj.mono (erase_subset _ _ |>.trans sdiff_subset)
        (erase_subset _ _ |>.trans sdiff_subset)
    have hV₁''_card : (0.98 : ℝ) * n ≤ #V₁'' := by
      have h1 : #(V₁ \ {s}) ≤ #V₁'' + 1 := by
        have := pred_card_le_card_erase (s := V₁ \ {s}) (a := v₁)
        dsimp only [V₁'']; omega
      have h1_r : (#(V₁ \ {s}) : ℝ) ≤ #V₁'' + 1 := by exact_mod_cast h1
      linarith
    have hV₂''_card : (0.98 : ℝ) * n ≤ #V₂'' := by
      have h1 : #(V₂ \ {s}) ≤ #V₂'' + 1 := by
        have := pred_card_le_card_erase (s := V₂ \ {s}) (a := w)
        dsimp only [V₂'']; omega
      have h1_r : (#(V₂ \ {s}) : ℝ) ≤ #V₂'' + 1 := by exact_mod_cast h1
      linarith
    have hcross'' : ∀ ⦃u v : V⦄, u ∈ V₁'' → v ∈ V₂'' → G.Adj u v → B.Adj u v :=
      fun _ _ hu hv hadj ↦ hcross (sdiff_subset (erase_subset _ _ hu))
        (sdiff_subset (erase_subset _ _ hv)) hadj
    have hdeg₁'' : ∀ u ∈ V₁'', (0.22 : ℝ) * n ≤ #(G.neighborFinset u ∩ V₂'') := by
      intro u hu
      have hu_s : u ∈ V₁ \ {s} := erase_subset _ _ hu
      have hu_ne : u ≠ s := by simpa using (mem_sdiff.mp hu_s).2
      have h1 : #(G.neighborFinset u ∩ V₂) ≤ #(G.neighborFinset u ∩ (V₂ \ {s})) + 1 := by
        simpa using card_inter_sdiff_add_le (G.neighborFinset u) V₂ {s}
      have h2 : #(G.neighborFinset u ∩ (V₂ \ {s})) ≤ #(G.neighborFinset u ∩ V₂'') + 1 :=
        card_inter_erase_add_one (G.neighborFinset u) (V₂ \ {s}) w
      have h_r : (#(G.neighborFinset u ∩ V₂) : ℝ) ≤ #(G.neighborFinset u ∩ V₂'') + 2 := by
        exact_mod_cast (by omega : #(G.neighborFinset u ∩ V₂) ≤ _)
      linarith [(hBad_deg u hu_ne).2]
    have hdeg₂'' : ∀ v ∈ V₂'', (0.22 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₁'') := by
      intro v hv
      have hv_s : v ∈ V₂ \ {s} := erase_subset _ _ hv
      have hv_ne : v ≠ s := by simpa using (mem_sdiff.mp hv_s).2
      have h1 : #(G.neighborFinset v ∩ V₁) ≤ #(G.neighborFinset v ∩ (V₁ \ {s})) + 1 := by
        simpa using card_inter_sdiff_add_le (G.neighborFinset v) V₁ {s}
      have h2 : #(G.neighborFinset v ∩ (V₁ \ {s})) ≤ #(G.neighborFinset v ∩ V₁'') + 1 :=
        card_inter_erase_add_one (G.neighborFinset v) (V₁ \ {s}) v₁
      have h_r : (#(G.neighborFinset v ∩ V₁) : ℝ) ≤ #(G.neighborFinset v ∩ V₁'') + 2 := by
        exact_mod_cast (by omega : #(G.neighborFinset v ∩ V₁) ≤ _)
      linarith [(hBad_deg v hv_ne).1]
    obtain ⟨hsu, hd_ge⟩ := isStronglyUniform_of_isNFit_cross C hn80 hG hV₁''_disj hV₁''_card
      hV₂''_card hcross'' hdeg₁'' hdeg₂''
    have hn_A : n_path ≤ #V₁'' := by
      have : (n_path : ℝ) ≤ #V₁'' := by
        have : (4 : ℝ) * n_path ≤ n := by exact_mod_cast hn_path
        linarith
      exact_mod_cast this
    have hn_B : n_path ≤ #V₂'' := by
      have : (n_path : ℝ) ≤ #V₂'' := by
        have : (4 : ℝ) * n_path ≤ n := by exact_mod_cast hn_path
        linarith
      exact_mod_cast this
    have hmin_ge : (0.98 : ℝ) * n ≤ (min #V₁'' #V₂'' : ℕ) := by
      rw [Nat.cast_min]; exact le_min hV₁''_card hV₂''_card
    refine ⟨c_blue, fun ℓ hℓ3 hℓn ↦ ?_⟩
    by_cases hℓ_eq3 : ℓ = 3
    · subst hℓ_eq3
      let p : B.Walk s v₁ := Walk.cons hsw (Walk.cons hwv₁ Walk.nil)
      have hp : p.IsPath := by
        rw [Walk.isPath_def]
        simp [p, hw_ne_s.symm, hv₁_ne_s.symm, hv₁_ne_w.symm]
      exact cycleGraph_isContained_of_isPath_adj hp hsv₁.symm (by simp [p])
    · by_cases hℓ_eq5 : ℓ = 5
      · subst hℓ_eq5
        let p : B.Walk s v₃ := Walk.cons hsw (Walk.cons hwv₁
          (Walk.cons hv₁v₂ (Walk.cons hv₂v₃ Walk.nil)))
        have hp : p.IsPath := by
          rw [Walk.isPath_def]
          simp [p, hw_ne_s.symm, hv₁_ne_s.symm, hv₂_ne_s.symm, hv₃_ne_s.symm,
            hv₁_ne_w.symm, hv₂_ne_w.symm, hv₃_ne_w.symm, hv₂_ne_v₁.symm,
            hv₃_ne_v₁.symm, hv₃_ne_v₂.symm]
        exact cycleGraph_isContained_of_isPath_adj hp hsv₃.symm (by simp [p])
      · rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hℓ4 : 4 ≤ m + m := by omega
          have hk_odd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
          have hkub : ((m + m - 1 : ℕ) : ℝ) ≤
              2 * (1 - 2 * (1 / 1000 : ℝ) / (2 / 5 : ℝ)) * (min #V₁'' #V₂'' : ℕ) := by
            have h1 : ((m + m - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m + m - 1 ≤ n)
            linarith
          obtain ⟨p, hp, hplen, _⟩ :=
            hpath hsu hd_ge hn_A hn_B hv₃_V₁'' hv₂_V₂'' hk_odd (by omega) hkub
          have hcyc := cycleGraph_isContained_of_isPath_adj hp hv₂v₃ (by omega)
          rwa [hplen, show m + m - 1 + 1 = m + m by omega] at hcyc
        · have hℓ7 : 7 ≤ 2 * m + 1 := by omega
          have hk_odd : Odd (2 * m + 1 - 4) := ⟨m - 2, by omega⟩
          have hkub : ((2 * m + 1 - 4 : ℕ) : ℝ) ≤
              2 * (1 - 2 * (1 / 1000 : ℝ) / (2 / 5 : ℝ)) * (min #V₁'' #V₂'' : ℕ) := by
            have h1 : ((2 * m + 1 - 4 : ℕ) : ℝ) ≤ n := by
              exact_mod_cast (by omega : 2 * m + 1 - 4 ≤ n)
            linarith
          obtain ⟨p, hp, hplen, hpsupp⟩ :=
            hpath hsu hd_ge hn_A hn_B hv₃_V₁'' hv₂_V₂'' hk_odd (by omega) hkub
          have hs_not : s ∉ p.support := fun hs_in ↦ by
            rcases mem_union.mp (hpsupp s hs_in) with h1 | h2
            · exact hv₁_ne_s (by simpa using (mem_sdiff.mp (erase_subset _ _ h1)).2)
            · exact hv₂_ne_s (by simpa using (mem_sdiff.mp (erase_subset _ _ h2)).2)
          have hw_not : w ∉ p.support := fun hw_in ↦ by
            rcases mem_union.mp (hpsupp w hw_in) with h1 | h2
            · exact hw_not_W₁ (hV₁_sub (erase_subset _ _ h1))
            · exact notMem_erase w (V₂ \ {s}) h2
          have hv₁_not : v₁ ∉ p.support := fun hv₁_in ↦ by
            rcases mem_union.mp (hpsupp v₁ hv₁_in) with h1 | h2
            · exact notMem_erase v₁ (V₁ \ {s}) h1
            · exact Finset.disjoint_left.mp hdisj hv₁_V₁ (sdiff_subset (erase_subset _ _ h2))
          let p₁ := p.concat hv₁v₂.symm
          have hp₁ : p₁.IsPath := hp.concat hv₁_not hv₁v₂.symm
          have hw_not₁ : w ∉ p₁.support := by
            simp only [p₁, Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
            exact ⟨hw_not, hv₁_ne_w.symm⟩
          let p₂ := p₁.concat hwv₁.symm
          have hp₂ : p₂.IsPath := hp₁.concat hw_not₁ hwv₁.symm
          have hs_not₂ : s ∉ p₂.support := by
            simp only [p₂, p₁, Walk.support_concat, List.mem_append, List.mem_singleton]
            push Not
            exact ⟨⟨hs_not, hv₁_ne_s.symm⟩, hw_ne_s.symm⟩
          let p₃ := p₂.concat hsw.symm
          have hp₃ : p₃.IsPath := hp₂.concat hs_not₂ hsw.symm
          have hcyc := cycleGraph_isContained_of_isPath_adj hp₃ hsv₃
            (by simp only [p₃, p₂, p₁, Walk.length_concat]; omega)
          rwa [show p₃.length + 1 = 2 * m + 1 by
            simp only [p₃, p₂, p₁, Walk.length_concat, hplen]; omega] at hcyc

/-- **Lemma 2.2** (`main.tex`, lines 258–262 and 757–821): there exists `n₂ : ℕ` such
that for every `n ≥ n₂`, every two-edge-colored `n`-fit graph `G` admitting two disjoint vertex
subsets `V₁, V₂` of size at least `0.99 * n` with all `V₁–V₂` edges monochromatic of color
`c_blue` contains `cycleGraph ℓ` for every `3 ≤ ℓ ≤ n` in one of the two colors. -/
theorem lemma_structured_bipartite_cycles :
    ∃ n₂ : ℕ, ∀ ⦃n : ℕ⦄ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.EdgeLabeling (Fin 2))
      {V₁ V₂ : Finset V} {c_blue : Fin 2},
      n₂ ≤ n → IsNFit n G → Disjoint V₁ V₂ →
      (0.99 : ℝ) * n ≤ #V₁ → (0.99 : ℝ) * n ≤ #V₂ →
      (∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → G.Adj u v → (C.labelGraph c_blue).Adj u v) →
      ∃ c : Fin 2, ∀ ⦃ℓ : ℕ⦄, 3 ≤ ℓ → ℓ ≤ n → cycleGraph ℓ ⊑ C.labelGraph c := by
  obtain ⟨n_deg, hdeg_claim⟩ := claim_degree
  obtain ⟨n_blue, hblue⟩ := claim_bluecycle
  obtain ⟨n_red, hred⟩ := claim_redcycle
  obtain ⟨n_path, hpath⟩ := exists_walk_isPath_of_isStronglyUniform_le
    (ε := (1 / 1000 : ℝ)) (d₀ := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨max (max (10 ^ 80) n_deg) (max (max n_blue n_red) (4 * n_path)), ?_⟩
  intro n V _ _ G _ C V₁ V₂ c_blue hn hG hdisj hV₁ hV₂ hcross
  have hn80 : 10 ^ 80 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_deg : n_deg ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_blue : n_blue ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn_red : n_red ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn_path : 4 * n_path ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  let B := C.labelGraph c_blue
  have hV₁' : (0.99 : ℝ) * n - 1 ≤ #V₁ := by linarith
  have hV₂' : (0.99 : ℝ) * n - 1 ≤ #V₂ := by linarith
  by_cases hhub : ∃ w : V, (n : ℝ) ^ (0.9 : ℝ) ≤ #(B.neighborFinset w ∩ V₁) ∧
      (n : ℝ) ^ (0.9 : ℝ) ≤ #(B.neighborFinset w ∩ V₂)
  · exact ⟨c_blue, hblue G C hn_blue hG hdisj hV₁' hV₂' hcross hhub⟩
  · let c_red : Fin 2 := if c_blue = 0 then 1 else 0
    have hc : c_red ≠ c_blue := by fin_cases c_blue <;> decide
    let R := C.labelGraph c_red
    let W₁ := redDenseSet n R B V₁
    let W₂ := redDenseSet n R B V₂
    have hcross_symm : ∀ ⦃u v : V⦄, u ∈ V₂ → v ∈ V₁ → G.Adj u v → B.Adj u v :=
      fun _ _ hu hv hadj ↦ (hcross hv hu hadj.symm).symm
    have hno_hub_symm : ¬∃ w : V, (n : ℝ) ^ (0.9 : ℝ) ≤ #(B.neighborFinset w ∩ V₂) ∧
        (n : ℝ) ^ (0.9 : ℝ) ≤ #(B.neighborFinset w ∩ V₁) :=
      fun ⟨w, h₂, h₁⟩ ↦ hhub ⟨w, h₁, h₂⟩
    obtain ⟨hred₁_part1, hred₁_part2⟩ :=
      hred G C hc hn_red hG hdisj hV₁' hV₂' hcross hhub
    obtain ⟨hred₂_part1, hred₂_part2⟩ :=
      hred G C hc hn_red hG hdisj.symm hV₂' hV₁' hcross_symm hno_hub_symm
    by_cases hW₁ : n ≤ #W₁
    · exact ⟨c_red, fun ℓ hℓ3 hℓn ↦
        cycleGraph_isContained_of_induce (hred₁_part1 hℓ3 (hℓn.trans hW₁))⟩
    · by_cases hW₂ : n ≤ #W₂
      · exact ⟨c_red, fun ℓ hℓ3 hℓn ↦
          cycleGraph_isContained_of_induce (hred₂_part1 hℓ3 (hℓn.trans hW₂))⟩
      · have hW₁_ub : #W₁ ≤ n - 1 := by omega
        have hW₂_ub : #W₂ ≤ n - 1 := by omega
        let Bad := univ.filter fun v ↦
          (#(G.neighborFinset v ∩ V₁) : ℝ) < (0.23 : ℝ) * n ∨
            (#(G.neighborFinset v ∩ V₂) : ℝ) < (0.23 : ℝ) * n
        have hBad_card : #Bad ≤ 1 := hdeg_claim G hn_deg hG hdisj hV₁' hV₂'
        have hBad_deg : ∀ v ∉ Bad, (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₁) ∧
            (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₂) := by
          intro v hv; simp only [Bad, mem_filter, mem_univ, true_and, not_or, not_lt] at hv
          exact hv
        obtain ⟨hV₁_sub, _, _, hcover⟩ :=
          redDenseSet_structure_of_no_blue_hub C hc hn80 hG hdisj hV₁' hV₂' hcross hhub
            hBad_card hBad_deg
        change univ \ Bad ⊆ W₁ ∪ W₂ at hcover
        obtain ⟨hV₂_sub, _, _, _⟩ :=
          redDenseSet_structure_of_no_blue_hub C hc hn80 hG hdisj.symm hV₂' hV₁' hcross_symm
            hno_hub_symm hBad_card (fun v hv ↦ (hBad_deg v hv).symm)
        have hn3 := hG.three_le
        have hBad_ge1 : 1 ≤ #Bad := by
          have hsdiff : #(univ \ Bad) + #Bad = Fintype.card V := by
            simpa using card_sdiff_add_card_eq_card (subset_univ Bad)
          have hcov_le : #(univ \ Bad) ≤ #W₁ + #W₂ :=
            (card_le_card hcover).trans (card_union_le W₁ W₂)
          rw [hG.card_verts] at hsdiff
          omega
        obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp (le_antisymm hBad_card hBad_ge1)
        rw [hs_eq] at hV₁_sub hV₂_sub hcover hBad_deg
        have hBad_s : ∀ v : V, v ≠ s → (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₁) ∧
            (0.23 : ℝ) * n ≤ #(G.neighborFinset v ∩ V₂) :=
          fun v hv ↦ hBad_deg v (by simpa using hv)
        have hW_cards : #W₁ = n - 1 ∧ #W₂ = n - 1 ∧ Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = univ \ {s} := by
          have hsdiff : #(univ \ ({s} : Finset V)) + 1 = Fintype.card V := by
            simpa using card_sdiff_add_card_eq_card (subset_univ ({s} : Finset V))
          rw [hG.card_verts] at hsdiff
          have hcov_le : #(univ \ ({s} : Finset V)) ≤ #(W₁ ∪ W₂) := card_le_card hcover
          have hunion_ie := card_union_add_card_inter W₁ W₂
          have hdisjW : Disjoint W₁ W₂ := Finset.disjoint_iff_inter_eq_empty.mpr
            (card_eq_zero.mp (by omega))
          have heq_cov : W₁ ∪ W₂ = univ \ ({s} : Finset V) :=
            (eq_of_subset_of_card_le hcover (by omega)).symm
          exact ⟨by omega, by omega, hdisjW, heq_cov⟩
        obtain ⟨hW₁_card, hW₂_card, hW_disj, hW_eq⟩ := hW_cards
        have hs_not_W₁ : s ∉ W₁ := fun h ↦ by
          have := hW_eq ▸ mem_union_left W₂ h
          simp at this
        have hs_not_W₂ : s ∉ W₂ := fun h ↦ by
          have := hW_eq ▸ mem_union_right W₁ h
          simp at this
        by_cases hs_r₁ : 2 ≤ #(R.neighborFinset s ∩ W₁)
        · refine ⟨c_red, fun ℓ hℓ3 hℓn ↦ ?_⟩
          by_cases hlt : ℓ ≤ #W₁
          · exact cycleGraph_isContained_of_induce (hred₁_part1 hℓ3 hlt)
          · rw [show ℓ = #W₁ + 1 by omega]
            exact hred₁_part2 hs_not_W₁ hs_r₁
        · by_cases hs_r₂ : 2 ≤ #(R.neighborFinset s ∩ W₂)
          · refine ⟨c_red, fun ℓ hℓ3 hℓn ↦ ?_⟩
            by_cases hlt : ℓ ≤ #W₂
            · exact cycleGraph_isContained_of_induce (hred₂_part1 hℓ3 hlt)
            · rw [show ℓ = #W₂ + 1 by omega]
              exact hred₂_part2 hs_not_W₂ hs_r₂
          · push Not at hs_r₁ hs_r₂
            have hs_r₁_le : #(R.neighborFinset s ∩ W₁) ≤ 1 := by omega
            have hs_r₂_le : #(R.neighborFinset s ∩ W₂) ≤ 1 := by omega
            by_cases hs_b₂ : (#(B.neighborFinset s ∩ V₂) : ℝ) < (n : ℝ) ^ (0.9 : ℝ)
            · exact blue_cycles_of_asymmetric_hub C hc hn80 hn_path hG hdisj hV₁ hV₂ hcross
                hBad_s hV₁_sub hV₂_sub hW₁_card hW₂_card hW_disj hcover hs_not_W₂
                hs_r₁_le hs_r₂_le hs_b₂
                (fun {_} h3 hle ↦ cycleGraph_isContained_of_induce (hred₁_part1 h3 hle))
                hred₁_part2
                (fun {_ _} hsu hd hnA hnB {_ _} hv₁ hv₂ {_} hk_odd hk3 hkub ↦
                  hpath B hsu hd hnA hnB hv₁ hv₂ hk_odd hk3 hkub)
            · push Not at hs_b₂
              have hs_b₁ : (#(B.neighborFinset s ∩ V₁) : ℝ) < (n : ℝ) ^ (0.9 : ℝ) := by
                by_contra h
                push Not at h
                exact hhub ⟨s, h, hs_b₂⟩
              exact blue_cycles_of_asymmetric_hub C hc hn80 hn_path hG hdisj.symm hV₂ hV₁
                hcross_symm (fun v hv ↦ (hBad_s v hv).symm) hV₂_sub hV₁_sub hW₂_card hW₁_card
                hW_disj.symm (by rw [union_comm]; exact hcover) hs_not_W₁
                hs_r₂_le hs_r₁_le hs_b₁
                (fun {_} h3 hle ↦ cycleGraph_isContained_of_induce (hred₂_part1 h3 hle))
                hred₂_part2
                (fun {_ _} hsu hd hnA hnB {_ _} hv₁ hv₂ {_} hk_odd hk3 hkub ↦
                  hpath B hsu hd hnA hnB hv₁ hv₂ hk_odd hk3 hkub)

end LemmaD

end Papers.arxiv_2208_08350
