module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Fedor Petrov, "A
   combinatorial proof of the Burdzy-Pitman conjecture", arXiv:2204.07219,
   https://arxiv.org/abs/2204.07219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07219.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Nat.Dist

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High Degree Differences in Bipartite Graphs

Formalizes Section 1 Theorem 1.2 (`\label{graph}`, `\label{bound1}`) and Section 2 Lemma 2.1
(`\label{st}`) and Example 2.1 (`BiPv2.tex`, lines 87–148) of
Stanisław Cichomski and Fedor Petrov, *"A combinatorial proof of the Burdzy–Pitman conjecture"*.
-/

public section

namespace Papers.arxiv_2204_07219

open Finset SimpleGraph

/-! ### Private Arithmetic and `Fin` Cardinality Helpers -/

private lemma lt_two_mul_of_div_two_lt {n k : ℕ} (hk_gt : (n : ℝ) / 2 < (k : ℝ)) : n < 2 * k :=
  Nat.cast_lt.mp (show (n : ℝ) < ((2 * k : ℕ) : ℝ) by push_cast; linarith)

private lemma one_le_of_div_two_lt {n k : ℕ} (hk_gt : (n : ℝ) / 2 < (k : ℝ)) : 1 ≤ k := by
  have := lt_two_mul_of_div_two_lt hk_gt; omega

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) : #{i : Fin n | i.val < m} = m := by
  refine (Finset.card_bij (s := {i : Fin n | i.val < m}) (t := Finset.range m)
    (fun (i : Fin n) _ ↦ i.val) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ ↦ Fin.ext) fun r hr ↦ ?_).trans (Finset.card_range m)
  have hrm := Finset.mem_range.mp hr
  exact ⟨⟨r, Nat.lt_of_lt_of_le hrm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩

private lemma card_fin_filter_ge {n m : ℕ} (hm : m ≤ n) : #{i : Fin n | m ≤ i.val} = n - m := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n ↦ i.val < m)
  rw [show ({i ∈ (Finset.univ : Finset (Fin n)) | ¬ i.val < m}) =
      ({i ∈ (Finset.univ : Finset (Fin n)) | m ≤ i.val}) by ext i; simp,
    card_fin_filter_lt hm, Finset.card_univ, Fintype.card_fin] at hpart; omega

private lemma card_fin_filter_le {n m : ℕ} (hm : m < n) : #{i : Fin n | i.val ≤ m} = m + 1 := by
  rw [show ({i ∈ (Finset.univ : Finset (Fin n)) | i.val ≤ m}) =
      ({i ∈ (Finset.univ : Finset (Fin n)) | i.val < m + 1}) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
  exact card_fin_filter_lt (Nat.succ_le_of_lt hm)

private lemma card_fin_filter_Ico {n a b : ℕ} (hb : b ≤ n) :
    #{i : Fin n | a ≤ i.val ∧ i.val < b} = b - a := by
  by_cases hab : a ≤ b
  · have hsub : ({i ∈ (Finset.univ : Finset (Fin n)) | i.val < a}) ⊆
        ({i ∈ (Finset.univ : Finset (Fin n)) | i.val < b}) := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    rw [show ({i ∈ (Finset.univ : Finset (Fin n)) | a ≤ i.val ∧ i.val < b}) =
        ({i ∈ (Finset.univ : Finset (Fin n)) | i.val < b}) \
          ({i ∈ (Finset.univ : Finset (Fin n)) | i.val < a}) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega,
      Finset.card_sdiff_of_subset hsub, card_fin_filter_lt hb, card_fin_filter_lt (le_trans hab hb)]
  · rw [show ({i ∈ (Finset.univ : Finset (Fin n)) | a ≤ i.val ∧ i.val < b}) = ∅ by
      rw [Finset.filter_eq_empty_iff]; intro i _; omega, Finset.card_empty]; omega

/-! ### Shifted Degree-Spread Indices in Bipartite Graphs (Section 2, Lemma 2.1) -/

private lemma degree_left_eq_card_filter_adj {W : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] [DecidableRel G.Adj] {U V : Finset W}
    (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n : ℕ}
    (u v : Fin n ↪ W) (hu : Finset.univ.map u = U) (hv : Finset.univ.map v = V) (i : Fin n) :
    G.degree (u i) = #{j : Fin n | G.Adj (u i) (v j)} := by
  have hui : u i ∈ U := hu ▸ Finset.mem_map_of_mem u (Finset.mem_univ i)
  rw [← G.card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hG hui, ← hv,
    Finset.filter_map, Finset.card_map]; rfl

private lemma degree_right_eq_card_filter_adj {W : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] [DecidableRel G.Adj] {U V : Finset W}
    (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n : ℕ}
    (u v : Fin n ↪ W) (hu : Finset.univ.map u = U) (hv : Finset.univ.map v = V) (j : Fin n) :
    G.degree (v j) = #{i : Fin n | G.Adj (u i) (v j)} := by
  rw [degree_left_eq_card_filter_adj hG.symm v u hv hu j]; congr 1; ext i; simp [G.adj_comm]

private lemma exists_degree_spread_index_left {W : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] {U V : Finset W}
    (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (u v : Fin n ↪ W) (hu : Finset.univ.map u = U) (hv : Finset.univ.map v = V)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ n) :
    ∃ s ≤ n - k, ∃ (hs_lt : s < n) (hsk_lt : s + k - 1 < n),
      G.degree (u ⟨s, hs_lt⟩) ≤ G.degree (v ⟨s + k - 1, hsk_lt⟩) + k - 1 := by
  classical
  by_contra! hcontra
  let I₀ : Finset (Fin n) := {i : Fin n | i.val ≤ n - k}
  let J₁ : Finset (Fin n) := {j : Fin n | j.val < k - 1}
  let J₂ : Finset (Fin n) := {j : Fin n | k - 1 ≤ j.val}
  have hsum_u : ∑ i ∈ I₀, G.degree (u i) =
      ∑ s : Fin (n - k + 1), G.degree (u ⟨s.val, by have := s.isLt; omega⟩) := by
    symm; refine Finset.sum_bij (fun (s : Fin (n - k + 1)) _ ↦ ⟨s.val, by have := s.isLt; omega⟩)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := s.isLt; omega⟩)
      (fun _ _ _ _ hfin ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hfin))
      (fun i hi ↦ by
        rw [Finset.mem_filter] at hi; exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_v : ∑ j ∈ J₂, G.degree (v j) =
      ∑ s : Fin (n - k + 1), G.degree (v ⟨s.val + k - 1, by have := s.isLt; omega⟩) := by
    symm; refine Finset.sum_bij
      (fun (s : Fin (n - k + 1)) _ ↦ ⟨s.val + k - 1, by have := s.isLt; omega⟩)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun s₁ _ s₂ _ hfin ↦ by
        have hval : s₁.val + k - 1 = s₂.val + k - 1 := congrArg (Fin.val : Fin n → ℕ) hfin
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        rw [Finset.mem_filter] at hj; have := j.isLt
        exact ⟨⟨j.val - (k - 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  have hlower : (∑ j ∈ J₂, G.degree (v j)) + (n - k + 1) * k ≤ ∑ i ∈ I₀, G.degree (u i) := by
    rw [hsum_u, hsum_v, show (n - k + 1) * k = ∑ _ : Fin (n - k + 1), k by simp,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ ↦ by
      have := s.isLt; have := hcontra s.val (by omega) (by omega) (by omega); omega
  have hdouble : ∑ i ∈ I₀, G.degree (u i) = ∑ j : Fin n, #{i ∈ I₀ | G.Adj (u i) (v j)} := by
    simp_rw [degree_left_eq_card_filter_adj hG u v hu hv, Finset.card_filter]; exact Finset.sum_comm
  have hsplit : ∑ j : Fin n, #{i ∈ I₀ | G.Adj (u i) (v j)} =
      (∑ j ∈ J₁, #{i ∈ I₀ | G.Adj (u i) (v j)}) + ∑ j ∈ J₂, #{i ∈ I₀ | G.Adj (u i) (v j)} := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n ↦ j.val < k - 1) (f := fun j ↦ #{i ∈ I₀ | G.Adj (u i) (v j)})
    rw [show {j ∈ (Finset.univ : Finset (Fin n)) | ¬ j.val < k - 1} = J₂ by ext j; simp [J₂]]
      at hpart; exact hpart.symm
  have hJ₁_le : ∑ j ∈ J₁, #{i ∈ I₀ | G.Adj (u i) (v j)} ≤ (k - 1) * (n - k + 1) := by
    calc ∑ j ∈ J₁, #{i ∈ I₀ | G.Adj (u i) (v j)}
      _ ≤ ∑ _j ∈ J₁, #I₀ := Finset.sum_le_sum fun j _ ↦ Finset.card_filter_le _ _
      _ = (k - 1) * (n - k + 1) := by
          rw [Finset.sum_const, smul_eq_mul, card_fin_filter_lt (by omega),
            card_fin_filter_le (by omega)]
  have hJ₂_le : ∑ j ∈ J₂, #{i ∈ I₀ | G.Adj (u i) (v j)} ≤ ∑ j ∈ J₂, G.degree (v j) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [degree_right_eq_card_filter_adj hG u v hu hv j]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I₀))
  have hupper : ∑ i ∈ I₀, G.degree (u i) ≤ (k - 1) * (n - k + 1) + ∑ j ∈ J₂, G.degree (v j) := by
    rw [hdouble, hsplit]; exact Nat.add_le_add hJ₁_le hJ₂_le
  have hk_lt : (k - 1) * (n - k + 1) < (n - k + 1) * k := by
    rw [Nat.mul_comm (k - 1)]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- Lemma 2.1 (`BiPv2.tex`, `\label{st}`): shifted degree-spread indices `s, t ≤ n - k`. -/
theorem bipartite_exists_degree_spread_indices {W : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    {U V : Finset W} (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (u v : Fin n ↪ W) (hu : Finset.univ.map u = U) (hv : Finset.univ.map v = V)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ n) :
    ∃ s ≤ n - k, ∃ (hs_lt : s < n) (hsk_lt : s + k - 1 < n),
      ∃ t ≤ n - k, ∃ (ht_lt : t < n) (htk_lt : t + k - 1 < n),
        G.degree (u ⟨s, hs_lt⟩) ≤ G.degree (v ⟨s + k - 1, hsk_lt⟩) + k - 1 ∧
          G.degree (v ⟨t, ht_lt⟩) ≤ G.degree (u ⟨t + k - 1, htk_lt⟩) + k - 1 := by
  obtain ⟨s, hs, hs_lt, hsk_lt, hs_deg⟩ :=
    exists_degree_spread_index_left hG u v hu hv hk_pos hk_le
  obtain ⟨t, ht, ht_lt, htk_lt, ht_deg⟩ :=
    exists_degree_spread_index_left hG.symm v u hv hu hk_pos hk_le
  exact ⟨s, hs, hs_lt, hsk_lt, t, ht, ht_lt, htk_lt, hs_deg, ht_deg⟩

/-- Antitone degree-sequence version of `bipartite_exists_degree_spread_indices` (`BiPv2.tex`). -/
theorem bipartite_exists_degree_spread_indices_antitone {W : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] {U V : Finset W} (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (u v : Fin n ↪ W) (hu : Finset.univ.map u = U) (hv : Finset.univ.map v = V)
    (hu_anti : Antitone (fun i : Fin n ↦ G.degree (u i)))
    (hv_anti : Antitone (fun j : Fin n ↦ G.degree (v j)))
    (hk_pos : 1 ≤ k) (hk_le : k ≤ n) :
    ∃ s ≤ n - k, ∃ (hs_lt : s < n) (hsk_lt : s + k - 1 < n),
      ∃ t ≤ n - k, ∃ (ht_lt : t < n) (htk_lt : t + k - 1 < n),
        G.degree (u ⟨s, hs_lt⟩) ≤ G.degree (v ⟨s + k - 1, hsk_lt⟩) + k - 1 ∧
          G.degree (v ⟨t, ht_lt⟩) ≤ G.degree (u ⟨t + k - 1, htk_lt⟩) + k - 1 := by
  obtain ⟨s, hs, hs_lt, hsk_lt, t, ht, ht_lt, htk_lt, hs_deg, ht_deg⟩ :=
    bipartite_exists_degree_spread_indices hG u v hu hv hk_pos hk_le
  exact ⟨s, hs, hs_lt, hsk_lt, t, ht, ht_lt, htk_lt,
    le_trans (hu_anti le_rfl) hs_deg, le_trans (hv_anti le_rfl) ht_deg⟩

/-- Specialization of `bipartite_exists_degree_spread_indices` under `(n : ℝ) / 2 < (k : ℝ)`. -/
theorem bipartite_exists_degree_spread_indices_of_div_two_lt {W : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] {U V : Finset W} (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (u v : Fin n ↪ W) (hu : Finset.univ.map u = U) (hv : Finset.univ.map v = V)
    (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    ∃ s ≤ n - k, ∃ (hs_lt : s < n) (hsk_lt : s + k - 1 < n),
      ∃ t ≤ n - k, ∃ (ht_lt : t < n) (htk_lt : t + k - 1 < n),
        G.degree (u ⟨s, hs_lt⟩) ≤ G.degree (v ⟨s + k - 1, hsk_lt⟩) + k - 1 ∧
          G.degree (v ⟨t, ht_lt⟩) ≤ G.degree (u ⟨t + k - 1, htk_lt⟩) + k - 1 :=
  bipartite_exists_degree_spread_indices hG u v hu hv (one_le_of_div_two_lt hk_gt) hk_le

/-! ### Non-Increasing Degree Sorting and Punctured-Rectangle Bound -/

private lemma exists_antitone_fin_embedding {W : Type*} (U : Finset W) {n : ℕ}
    (hU : #U = n) (f : W → ℕ) :
    ∃ u : Fin n ↪ W, Finset.univ.map u = U ∧ Antitone (fun i : Fin n ↦ f (u i)) := by
  classical
  let r : W → W → Bool := fun x y ↦ decide (f y ≤ f x)
  let l : List W := U.toList.mergeSort r
  have hperm : l.Perm U.toList := List.mergeSort_perm U.toList r
  have hlen : l.length = n := by rw [List.length_mergeSort, Finset.length_toList, hU]
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList U)
  have hpair : l.Pairwise (fun x y ↦ r x y = true) := List.pairwise_mergeSort
    (fun _ _ _ hab hbc ↦ by simp only [r, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
    (fun a b ↦ by simp only [r, Bool.or_eq_true, decide_eq_true_eq]; exact le_total (f b) (f a))
    U.toList
  let u : Fin n ↪ W := {
    toFun := fun i ↦ l[i.val]'(by omega)
    inj' := fun i j hij ↦
      Fin.ext ((hnodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hij) }
  refine ⟨u, ?_, fun i j hij ↦ ?_⟩
  · ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, u]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_toList.mp (hperm.subset (List.getElem_mem _)),
      fun hx ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ :=
      List.mem_iff_getElem.mp (hperm.symm.subset (Finset.mem_toList.mpr hx))
    exact ⟨⟨idx, by omega⟩, rfl⟩
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hrel := List.pairwise_iff_getElem.mp hpair i.val j.val (by omega) (by omega) hlt
      simp only [r, decide_eq_true_eq] at hrel; exact hrel

private lemma antitone_ge_iff_lt {n : ℕ} {α : Fin n → ℕ} (hα : Antitone α) (k : ℕ) (i : Fin n) :
    k ≤ α i ↔ i.val < #{r : Fin n | k ≤ α r} := by
  constructor
  · intro hki
    have hcard := Finset.card_le_card (show ({r ∈ (Finset.univ : Finset (Fin n)) | r.val ≤ i.val}) ⊆
        ({r ∈ (Finset.univ : Finset (Fin n)) | k ≤ α r}) from fun r hr ↦ by
      rw [Finset.mem_filter] at hr ⊢; exact ⟨Finset.mem_univ _, le_trans hki (hα hr.2)⟩)
    rw [card_fin_filter_le i.isLt] at hcard; omega
  · intro hlt; by_contra! hlt_k
    have hcard := Finset.card_le_card (show ({r ∈ (Finset.univ : Finset (Fin n)) | k ≤ α r}) ⊆
        ({r ∈ (Finset.univ : Finset (Fin n)) | r.val < i.val}) from fun r hr ↦ by
      rw [Finset.mem_filter] at hr ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra! hir; have := hα hir; omega)
    rw [card_fin_filter_lt (le_of_lt i.isLt)] at hcard; omega

private def spreadBox (n k i₀ j₀ s : ℕ) : Finset (Fin n × Fin n) :=
  {p : Fin n × Fin n | p.1.val < i₀ ∧ j₀ ≤ p.2.val ∧ (p.1.val < s ∨ s + k ≤ p.2.val)}

private lemma card_spreadBox_eq {n k i₀ j₀ s : ℕ} (hk_le : k ≤ n) (hi₀ : i₀ ≤ n)
    (hj₀ : j₀ ≤ n) (hs : s ≤ n - k) :
    #(spreadBox n k i₀ j₀ s) = i₀ * (n - j₀) - (i₀ - s) * (s + k - j₀) := by
  let R := ({i : Fin n | i.val < i₀} : Finset (Fin n)) ×ˢ ({j : Fin n | j₀ ≤
    j.val} : Finset (Fin n))
  let D := ({i : Fin n | s ≤ i.val ∧ i.val < i₀} : Finset (Fin n)) ×ˢ
    ({j : Fin n | j₀ ≤ j.val ∧ j.val < s + k} : Finset (Fin n))
  have hsub : D ⊆ R := fun p hp ↦ by
    simp only [D, R, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1.2, hp.2.1⟩
  rw [show spreadBox n k i₀ j₀ s = R \ D by
      ext p; simp only [spreadBox, R, D, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_product]; omega,
    Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product,
    card_fin_filter_lt hi₀, card_fin_filter_ge hj₀, card_fin_filter_Ico hi₀,
    card_fin_filter_Ico (by omega : s + k ≤ n)]

private lemma spreadBox_val_le_endpoints {n k j₀ s : ℕ} (i₀ : ℕ) (hk_le : k ≤ n)
    (hj₀ : j₀ ≤ n) (hs : s ≤ n - k) :
    i₀ * (n - j₀) - (i₀ - s) * (s + k - j₀) ≤ i₀ * (n - max k j₀) ∨
      i₀ * (n - j₀) - (i₀ - s) * (s + k - j₀) ≤ min i₀ (n - k) * (n - j₀) := by
  by_cases hi : i₀ ≤ n - k
  · right; rw [Nat.min_eq_left hi]; exact Nat.sub_le _ _
  · by_cases hj : k ≤ j₀
    · left; rw [Nat.max_eq_right hj]; exact Nat.sub_le _ _
    · push Not at hi hj; rw [Nat.min_eq_right (le_of_lt hi), Nat.max_eq_left (le_of_lt hj)]
      have hd : i₀ * (k - j₀) ≤ (i₀ - s) * (s + k - j₀) ∨
          (i₀ - (n - k)) * (n - j₀) ≤ (i₀ - s) * (s + k - j₀) := by
        by_contra! hlt; rcases hlt with ⟨h₁, h₂⟩
        zify [show j₀ ≤ k by omega, show s ≤ i₀ by omega, show j₀ ≤ s + k by omega,
          show n - k ≤ i₀ by omega, show j₀ ≤ n by omega, hk_le] at h₁ h₂
        have : ((i₀ : ℤ) - s) * (s + k - j₀) - i₀ * (k - j₀) = (s : ℤ) * (i₀ + j₀ - k - s) := by
          ring
        have : ((i₀ : ℤ) - s) * (s + k - j₀) - (i₀ - (n - k)) * (n - j₀) =
            ((n : ℤ) - k - s) * (s + (n - k) + k - i₀ - j₀) := by ring
        have hneg₁ : (i₀ : ℤ) + j₀ - k - s < 0 := by
          by_contra! hge₁; have := mul_nonneg (Nat.cast_nonneg s) hge₁; linarith
        have hneg₂ : (s : ℤ) + (n - k) + k - i₀ - j₀ < 0 := by
          by_contra! hge₂; have := mul_nonneg (show (0 : ℤ) ≤ (n : ℤ) - k - s by omega) hge₂
          linarith
        linarith
      rcases hd with hd₀ | hd₁
      · left; have : i₀ * (n - j₀) - i₀ * (k - j₀) = i₀ * (n - k) := by
          rw [← Nat.mul_sub_left_distrib]; congr 1; omega
        omega
      · right; have : i₀ * (n - j₀) - (i₀ - (n - k)) * (n - j₀) = (n - k) * (n - j₀) := by
          rw [← Nat.mul_sub_right_distrib]; congr 1; omega
        omega

private lemma bilinear_endpoint_le {n k u v : ℕ} (h2k : n < 2 * k) (hk_le : k ≤ n)
    (hu : u ≤ n - k) (hv : v ≤ n - k) :
    (k + v) * (n - k - u) + (k + u) * (n - k - v) ≤ 2 * k * (n - k) := by
  zify [hu, hv, hk_le]; nlinarith

private lemma spreadBox_sum_le_two_mul {n k i₀ j₀ s t : ℕ} (h2k : n < 2 * k)
    (hk_le : k ≤ n) (hi₀ : i₀ ≤ n) (hj₀ : j₀ ≤ n) (hs : s ≤ n - k) (ht : t ≤ n - k) :
    #(spreadBox n k i₀ j₀ s) + #(spreadBox n k j₀ i₀ t) ≤ 2 * k * (n - k) := by
  rw [card_spreadBox_eq hk_le hi₀ hj₀ hs, card_spreadBox_eq hk_le hj₀ hi₀ ht]
  rcases spreadBox_val_le_endpoints i₀ hk_le hj₀ hs with hs₀ | hs₁ <;>
    rcases spreadBox_val_le_endpoints j₀ hk_le hi₀ ht with ht₀ | ht₁
  · set a := max k j₀; set b := max k i₀
    have ha_ge : k ≤ a := le_max_left k j₀; have hb_ge : k ≤ b := le_max_left k i₀
    have ha_le : a ≤ n := max_le hk_le hj₀; have hb_le : b ≤ n := max_le hk_le hi₀
    have hi_le : i₀ * (n - a) ≤ b * (n - a) := Nat.mul_le_mul_right _ (le_max_right k i₀)
    have hj_le : j₀ * (n - b) ≤ a * (n - b) := Nat.mul_le_mul_right _ (le_max_right k j₀)
    have hbil := bilinear_endpoint_le h2k hk_le (u := a - k) (v := b - k) (by omega) (by omega)
    rw [show k + (b - k) = b by omega, show n - k - (a - k) = n - a by omega,
      show k + (a - k) = a by omega, show n - k - (b - k) = n - b by omega] at hbil
    omega
  · have := Nat.mul_le_mul_left i₀ (Nat.sub_le_sub_left (le_max_left k j₀) n)
    have := Nat.mul_le_mul_right (n - i₀) (min_le_right j₀ (n - k))
    have : i₀ * (n - k) + (n - k) * (n - i₀) = n * (n - k) := by zify [hi₀, hk_le]; ring
    nlinarith
  · have := Nat.mul_le_mul_right (n - j₀) (min_le_right i₀ (n - k))
    have := Nat.mul_le_mul_left j₀ (Nat.sub_le_sub_left (le_max_left k i₀) n)
    have : (n - k) * (n - j₀) + j₀ * (n - k) = n * (n - k) := by zify [hj₀, hk_le]; ring
    nlinarith
  · set u := min i₀ (n - k); set v := min j₀ (n - k)
    have hu_le : u ≤ n - k := min_le_right i₀ (n - k)
    have hv_le : v ≤ n - k := min_le_right j₀ (n - k)
    have := Nat.mul_le_mul_left u (Nat.sub_le_sub_left (min_le_left j₀ (n - k)) n)
    have := Nat.mul_le_mul_left v (Nat.sub_le_sub_left (min_le_left i₀ (n - k)) n)
    have hbil := bilinear_endpoint_le h2k hk_le (u := n - k - u) (v :=
      n - k - v) (by omega) (by omega)
    rw [show k + (n - k - v) = n - v by omega, show n - k - (n - k - u) = u by omega,
      show k + (n - k - u) = n - u by omega, show n - k - (n - k - v) = v by omega] at hbil
    nlinarith

private lemma mem_spreadBox_of_antitone {n k s : ℕ} {α β : Fin n → ℕ}
    (h2k : n < 2 * k) (hα : Antitone α) (hβ : Antitone β)
    (hα_le : ∀ i, α i ≤ n) {hs_lt : s < n} {hsk_lt : s + k - 1 < n}
    (hs_deg : α ⟨s, hs_lt⟩ ≤ β ⟨s + k - 1, hsk_lt⟩ + k - 1)
    {i j : Fin n} (hij : β j + k ≤ α i) :
    (i, j) ∈ spreadBox n k #{r : Fin n | k ≤ α r} #{r : Fin n | k ≤ β r} s := by
  simp only [spreadBox, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi_lt : i.val < #{r : Fin n | k ≤ α r} :=
    (antitone_ge_iff_lt hα k i).mp (le_trans (Nat.le_add_left k (β j)) hij)
  have hj_ge : #{r : Fin n | k ≤ β r} ≤ j.val := by
    have hβ_lt : ¬ k ≤ β j := by have := hα_le i; omega
    have hnot_lt := mt (antitone_ge_iff_lt hβ k j).mpr hβ_lt; omega
  refine ⟨hi_lt, hj_ge, ?_⟩; by_contra! hmid
  have hα_s : α i ≤ α ⟨s, hs_lt⟩ := hα (show (⟨s, hs_lt⟩ : Fin n) ≤ i from hmid.1)
  have hβ_s : β ⟨s + k - 1, hsk_lt⟩ ≤ β j :=
    hβ (show j ≤ (⟨s + k - 1, hsk_lt⟩ : Fin n) by change j.val ≤ s + k - 1; omega)
  omega

/-! ### Sharp Upper Bound on High Degree Differences (Section 1, Theorem 1.2) -/

/-- Theorem 1.2 (`BiPv2.tex`, `\label{graph}`, `\label{bound1}`): at most `2 * k * (n - k)` pairs
`(u, v) ∈ U ×ˢ V` satisfy `|deg(u) - deg(v)| ≥ k` when `(n : ℝ) / 2 < (k : ℝ)` and `k ≤ n`. -/
theorem bipartite_card_filter_degree_sub_ge_le {W : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    {U V : Finset W} (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (hU : #U = n) (hV : #V = n) (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    ({p ∈ U ×ˢ V | (k : ℤ) ≤ |(G.degree p.1 : ℤ) - (G.degree p.2 : ℤ)|}).card ≤
      2 * k * (n - k) := by
  have h2k : n < 2 * k := lt_two_mul_of_div_two_lt hk_gt
  obtain ⟨u, hu, hu_anti⟩ := exists_antitone_fin_embedding U hU (fun x ↦ G.degree x)
  obtain ⟨v, hv, hv_anti⟩ := exists_antitone_fin_embedding V hV (fun x ↦ G.degree x)
  obtain ⟨s, hs, hs_lt, hsk_lt, t, ht, ht_lt, htk_lt, hs_deg, ht_deg⟩ :=
    bipartite_exists_degree_spread_indices hG u v hu hv (by omega) hk_le
  let α : Fin n → ℕ := fun i ↦ G.degree (u i)
  let β : Fin n → ℕ := fun j ↦ G.degree (v j)
  have hα_le : ∀ i : Fin n, α i ≤ n := fun i ↦
    hV ▸ isBipartiteWith_degree_le hG (hu ▸ Finset.mem_map_of_mem u (Finset.mem_univ i))
  have hβ_le : ∀ j : Fin n, β j ≤ n := fun j ↦
    hU ▸ isBipartiteWith_degree_le' hG (hv ▸ Finset.mem_map_of_mem v (Finset.mem_univ j))
  rw [show ({p ∈ U ×ˢ V | (k : ℤ) ≤ |(G.degree p.1 : ℤ) - (G.degree p.2 : ℤ)|}).card =
        #{p : Fin n × Fin n | (k : ℤ) ≤ |(α p.1 : ℤ) - (β p.2 : ℤ)|} by
      have hprod : U ×ˢ V = (Finset.univ : Finset (Fin n × Fin n)).map (.prodMap u v) := by
        ext ⟨x, y⟩; simp [← hu, ← hv]
      rw [hprod, Finset.filter_map, Finset.card_map]; rfl]
  let A : Finset (Fin n × Fin n) := {p : Fin n × Fin n | β p.2 + k ≤ α p.1}
  let B : Finset (Fin n × Fin n) := {p : Fin n × Fin n | α p.1 + k ≤ β p.2}
  rw [show ({p ∈ (Finset.univ : Finset (Fin n × Fin n)) |
        (k : ℤ) ≤ |(α p.1 : ℤ) - (β p.2 : ℤ)|}) = A ∪ B by
      ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [le_abs]; omega,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hpA hpB ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB; omega)]
  let i₀ : ℕ := #{i : Fin n | k ≤ α i}
  let j₀ : ℕ := #{j : Fin n | k ≤ β j}
  have hi₀ : i₀ ≤ n := by simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
  have hj₀ : j₀ ≤ n := by simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
  have hA_sub : A ⊆ spreadBox n k i₀ j₀ s := fun p hp ↦
    mem_spreadBox_of_antitone h2k hu_anti hv_anti hα_le hs_deg (Finset.mem_filter.mp hp).2
  have hB_sub : B.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding ⊆ spreadBox n k j₀ i₀ t := by
    intro q hq; simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact mem_spreadBox_of_antitone h2k hv_anti hu_anti hβ_le ht_deg (Finset.mem_filter.mp hp).2
  have hB_card : #B ≤ #(spreadBox n k j₀ i₀ t) := by
    rw [← Finset.card_map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding]
    exact Finset.card_le_card hB_sub
  exact le_trans (Nat.add_le_add (Finset.card_le_card hA_sub) hB_card)
    (spreadBox_sum_le_two_mul h2k hk_le hi₀ hj₀ hs ht)

private lemma real_le_abs_sub_iff_int_le_abs_sub (k a b : ℕ) :
    (k : ℝ) ≤ |(a : ℝ) - (b : ℝ)| ↔ (k : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := by
  simpa [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
    (Int.cast_le (R := ℝ) : ((k : ℤ) : ℝ) ≤ |((a : ℤ) - (b : ℤ) : ℤ)| ↔ _)

private lemma le_natDist_iff_int_le_abs_sub (k a b : ℕ) :
    k ≤ Nat.dist a b ↔ (k : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, le_abs]; omega
  · rw [Nat.dist_eq_sub_of_le_right hba, le_abs]; omega

/-- Real-cast version of `bipartite_card_filter_degree_sub_ge_le`. -/
theorem bipartite_card_filter_real_degree_sub_ge_le {W : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] {U V : Finset W} (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (hU : #U = n) (hV : #V = n) (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    ({p ∈ U ×ˢ V | (k : ℝ) ≤ |(G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)|}).card ≤
      2 * k * (n - k) := by
  rw [show ({p ∈ U ×ˢ V | (k : ℝ) ≤ |(G.degree p.1 : ℝ) - (G.degree p.2 : ℝ)|}) =
      {p ∈ U ×ˢ V | (k : ℤ) ≤ |(G.degree p.1 : ℤ) - (G.degree p.2 : ℤ)|} by
    ext p; simp only [Finset.mem_filter, and_congr_right_iff]
    exact fun _ ↦ real_le_abs_sub_iff_int_le_abs_sub k (G.degree p.1) (G.degree p.2)]
  exact bipartite_card_filter_degree_sub_ge_le hG hU hV hk_gt hk_le

/-- `Nat.dist` version of `bipartite_card_filter_degree_sub_ge_le`. -/
theorem bipartite_card_filter_natDist_degree_ge_le {W : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] {U V : Finset W} (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (hU : #U = n) (hV : #V = n) (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    ({p ∈ U ×ˢ V | k ≤ Nat.dist (G.degree p.1) (G.degree p.2)}).card ≤
      2 * k * (n - k) := by
  rw [show ({p ∈ U ×ˢ V | k ≤ Nat.dist (G.degree p.1) (G.degree p.2)}) =
      {p ∈ U ×ˢ V | (k : ℤ) ≤ |(G.degree p.1 : ℤ) - (G.degree p.2 : ℤ)|} by
    ext p; simp only [Finset.mem_filter, and_congr_right_iff]
    exact fun _ ↦ le_natDist_iff_int_le_abs_sub k (G.degree p.1) (G.degree p.2)]
  exact bipartite_card_filter_degree_sub_ge_le hG hU hV hk_gt hk_le

/-- Double indicator-sum form of `bipartite_card_filter_degree_sub_ge_le`. -/
theorem bipartite_sum_ite_degree_sub_ge_le {W : Type*} {G : SimpleGraph W} [G.LocallyFinite]
    {U V : Finset W} (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (hU : #U = n) (hV : #V = n) (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    (∑ u ∈ U, ∑ v ∈ V,
      if (k : ℤ) ≤ |(G.degree u : ℤ) - (G.degree v : ℤ)| then 1 else 0) ≤
      2 * k * (n - k) := by
  rw [← Finset.sum_product', Finset.sum_boole, Nat.cast_id]
  exact bipartite_card_filter_degree_sub_ge_le hG hU hV hk_gt hk_le

/-- Indexed double indicator-sum bound (`BiPv2.tex`, equation `\label{bound1}`). -/
theorem bipartite_sum_ite_degree_sub_ge_le_of_embedding {W : Type*} {G : SimpleGraph W}
    [G.LocallyFinite] {U V : Finset W} (hG : G.IsBipartiteWith (U : Set W) (V : Set W)) {n k : ℕ}
    (u v : Fin n ↪ W) (hu : Finset.univ.map u = U) (hv : Finset.univ.map v = V)
    (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    (∑ i : Fin n, ∑ j : Fin n,
      if (k : ℤ) ≤ |(G.degree (u i) : ℤ) - (G.degree (v j) : ℤ)| then 1 else 0) ≤
      2 * k * (n - k) := by
  have hU : #U = n := by rw [← hu, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hV : #V = n := by rw [← hv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [show (∑ i : Fin n, ∑ j : Fin n,
      if (k : ℤ) ≤ |(G.degree (u i) : ℤ) - (G.degree (v j) : ℤ)| then 1 else 0) =
      ∑ u' ∈ U, ∑ v' ∈ V,
        if (k : ℤ) ≤ |(G.degree u' : ℤ) - (G.degree v' : ℤ)| then 1 else 0 by
    rw [← hu, ← hv, Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_map]]
  exact bipartite_sum_ite_degree_sub_ge_le hG hU hV hk_gt hk_le

private lemma isBipartiteWith_finSum_map {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.IsBipartiteWith
      (((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin n ⊕ Fin n)) :
        Set (Fin n ⊕ Fin n)))
      (((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin n ⊕ Fin n)) :
        Set (Fin n ⊕ Fin n))) := by
  have hU : (((Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin n ⊕ Fin n)) :
      Set (Fin n ⊕ Fin n))) = Set.range Sum.inl := by ext x; simp
  have hV : (((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin n ⊕ Fin n)) :
      Set (Fin n ⊕ Fin n))) = Set.range Sum.inr := by ext x; simp
  rwa [← hU, ← hV] at hG

private lemma degree_finSum_inl {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (i : Fin n) : G.degree (Sum.inl i) = #{j : Fin n | G.Adj (Sum.inl i) (Sum.inr j)} :=
  degree_left_eq_card_filter_adj (isBipartiteWith_finSum_map hG)
    ⟨Sum.inl, Sum.inl_injective⟩ ⟨Sum.inr, Sum.inr_injective⟩ rfl rfl i

private lemma degree_finSum_inr {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (j : Fin n) : G.degree (Sum.inr j) = #{i : Fin n | G.Adj (Sum.inl i) (Sum.inr j)} :=
  degree_right_eq_card_filter_adj (isBipartiteWith_finSum_map hG)
    ⟨Sum.inl, Sum.inl_injective⟩ ⟨Sum.inr, Sum.inr_injective⟩ rfl rfl j

private lemma isBipartiteWith_of_diag_false {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (hL : ∀ i i', ¬ G.Adj (Sum.inl i) (Sum.inl i'))
    (hR : ∀ j j', ¬ G.Adj (Sum.inr j) (Sum.inr j')) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr <| by rintro _ ⟨i, rfl⟩ ⟨j, ⟨⟩⟩
  mem_of_adj x y hadj := by
    rcases x with i | j <;> rcases y with i' | j'
    · exact absurd hadj (hL i i')
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact absurd hadj (hR j j')

/-- Specialization of `bipartite_card_filter_degree_sub_ge_le` to `Fin n ⊕ Fin n`. -/
theorem bipartite_card_filter_degree_sub_ge_le_sum {n k : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [G.LocallyFinite] (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    (#{p : Fin n × Fin n |
      (k : ℤ) ≤ |(G.degree (Sum.inl p.1) : ℤ) - (G.degree (Sum.inr p.2) : ℤ)|}) ≤
      2 * k * (n - k) := by
  let U : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let V : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  rw [show (#{p : Fin n × Fin n |
        (k : ℤ) ≤ |(G.degree (Sum.inl p.1) : ℤ) - (G.degree (Sum.inr p.2) : ℤ)|}) =
        ({q ∈ U ×ˢ V | (k : ℤ) ≤ |(G.degree q.1 : ℤ) - (G.degree q.2 : ℤ)|}).card by
    have hprod : U ×ˢ V = (Finset.univ : Finset (Fin n × Fin n)).map
        (Function.Embedding.prodMap ⟨Sum.inl, Sum.inl_injective⟩ ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext ⟨x, y⟩; simp [U, V]
    rw [hprod, Finset.filter_map, Finset.card_map]; rfl]
  exact bipartite_card_filter_degree_sub_ge_le (isBipartiteWith_finSum_map hG)
    (by simp) (by simp) hk_gt hk_le

/-- Real-cast specialization of `bipartite_card_filter_degree_sub_ge_le_sum` on `Fin n ⊕ Fin n`. -/
theorem bipartite_card_filter_real_degree_sub_ge_le_sum {n k : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [G.LocallyFinite] (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    (#{p : Fin n × Fin n |
      (k : ℝ) ≤ |(G.degree (Sum.inl p.1) : ℝ) - (G.degree (Sum.inr p.2) : ℝ)|}) ≤
      2 * k * (n - k) := by
  rw [show ({p ∈ (Finset.univ : Finset (Fin n × Fin n)) |
      (k : ℝ) ≤ |(G.degree (Sum.inl p.1) : ℝ) - (G.degree (Sum.inr p.2) : ℝ)|}) =
      ({p ∈ (Finset.univ : Finset (Fin n × Fin n)) |
        (k : ℤ) ≤ |(G.degree (Sum.inl p.1) : ℤ) - (G.degree (Sum.inr p.2) : ℤ)|}) by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact real_le_abs_sub_iff_int_le_abs_sub k (G.degree (Sum.inl p.1)) (G.degree (Sum.inr p.2))]
  exact bipartite_card_filter_degree_sub_ge_le_sum hG hk_gt hk_le

/-! ### Extremal Bipartite Graph Achieving `2 * k * (n - k)` (Section 2, Example 2.1) -/

/-- Extremal bipartite graph on `Fin n ⊕ Fin n` connecting `Sum.inl i` and `Sum.inr j` iff
`max i.val j.val < k` (`BiPv2.tex`, Example 2.1). -/
@[expose] def extremalBipartiteGraph (n k : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => max i.val j.val < k
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Unfolding characterization of `extremalBipartiteGraph`. -/
theorem extremalBipartiteGraph_def (n k : ℕ) :
    extremalBipartiteGraph n k =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => max i.val j.val < k
          | _, _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
        loopless := ⟨fun x ↦ by cases x <;> simp⟩ } := rfl

/-- Characterization of adjacency in `extremalBipartiteGraph`. -/
theorem extremalBipartiteGraph_adj {n k : ℕ} (x y : Fin n ⊕ Fin n) :
    (extremalBipartiteGraph n k).Adj x y ↔
      (∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ max i.val j.val < k) ∨
        (∃ j i, x = Sum.inr j ∧ y = Sum.inl i ∧ max i.val j.val < k) := by
  cases x <;> cases y <;> simp [extremalBipartiteGraph]

@[simp] theorem extremalBipartiteGraph_adj_inl_inl {n k : ℕ} (i i' : Fin n) :
    ¬ (extremalBipartiteGraph n k).Adj (Sum.inl i) (Sum.inl i') := id

@[simp] theorem extremalBipartiteGraph_adj_inr_inr {n k : ℕ} (j j' : Fin n) :
    ¬ (extremalBipartiteGraph n k).Adj (Sum.inr j) (Sum.inr j') := id

@[simp, grind =] theorem extremalBipartiteGraph_adj_inl_inr {n k : ℕ} (i j : Fin n) :
    (extremalBipartiteGraph n k).Adj (Sum.inl i) (Sum.inr j) ↔ max i.val j.val < k := Iff.rfl

@[simp, grind =] theorem extremalBipartiteGraph_adj_inr_inl {n k : ℕ} (j i : Fin n) :
    (extremalBipartiteGraph n k).Adj (Sum.inr j) (Sum.inl i) ↔ max i.val j.val < k := Iff.rfl

/-- Computational decidability of adjacency in `extremalBipartiteGraph`. -/
scoped instance instDecidableRelExtremalBipartiteGraphAdj (n k : ℕ) :
    DecidableRel (extremalBipartiteGraph n k).Adj
  | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => inferInstanceAs (Decidable (max i.val j.val < k))
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => isFalse id

/-- `extremalBipartiteGraph n k` is bipartite with respect to `(Set.range Sum.inl)` and
`(Set.range Sum.inr)`. -/
theorem isBipartiteWith_extremalBipartiteGraph (n k : ℕ) :
    (extremalBipartiteGraph n k).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_diag_false _ (fun _ _ ↦ id) (fun _ _ ↦ id)

private lemma card_fin_filter_max_lt {n k a : ℕ} (hk_le : k ≤ n) :
    #{r : Fin n | max a r.val < k} = if a < k then k else 0 := by
  split_ifs with ha
  · rw [show ({r ∈ (Finset.univ : Finset (Fin n)) | max a r.val < k}) =
      ({r ∈ (Finset.univ : Finset (Fin n)) | r.val < k}) by ext r; simp [ha],
      card_fin_filter_lt hk_le]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro r _; simp [ha]

/-- Degree of a left vertex `Sum.inl i` in `extremalBipartiteGraph n k` when `k ≤ n`. -/
theorem degree_extremalBipartiteGraph_inl {n k : ℕ} (hk_le : k ≤ n) (i : Fin n) :
    (extremalBipartiteGraph n k).degree (Sum.inl i) = if i.val < k then k else 0 :=
  (degree_finSum_inl (isBipartiteWith_extremalBipartiteGraph n k) i).trans
    (card_fin_filter_max_lt hk_le)

/-- Degree of a right vertex `Sum.inr j` in `extremalBipartiteGraph n k` for `k ≤ n`. -/
theorem degree_extremalBipartiteGraph_inr {n k : ℕ} (hk_le : k ≤ n) (j : Fin n) :
    (extremalBipartiteGraph n k).degree (Sum.inr j) = if j.val < k then k else 0 := by
  rw [degree_finSum_inr (isBipartiteWith_extremalBipartiteGraph n k) j]
  simpa [Nat.max_comm] using card_fin_filter_max_lt (n := n) (a := j.val) hk_le

/-- For `1 ≤ k ≤ n`, `extremalBipartiteGraph n k` attains `2 * k * (n - k)` pairs with degree
difference at least `k`. -/
theorem card_filter_degree_sub_ge_extremalBipartiteGraph_of_pos {n k : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ n) :
    (#{p : Fin n × Fin n |
      (k : ℤ) ≤
        |((extremalBipartiteGraph n k).degree (Sum.inl p.1) : ℤ) -
          ((extremalBipartiteGraph n k).degree (Sum.inr p.2) : ℤ)|}) =
      2 * k * (n - k) := by
  let S₁ := ({i : Fin n | i.val < k} : Finset (Fin n)) ×ˢ ({j : Fin n | k ≤ j.val} : Finset (Fin n))
  let S₂ := ({i : Fin n | k ≤ i.val} : Finset (Fin n)) ×ˢ ({j : Fin n | j.val < k} : Finset (Fin n))
  rw [show ({p ∈ (Finset.univ : Finset (Fin n × Fin n)) |
        (k : ℤ) ≤
          |((extremalBipartiteGraph n k).degree (Sum.inl p.1) : ℤ) -
            ((extremalBipartiteGraph n k).degree (Sum.inr p.2) : ℤ)|}) = S₁ ∪ S₂ by
      ext ⟨i, j⟩; simp only [S₁, S₂, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, degree_extremalBipartiteGraph_inl hk_le,
        degree_extremalBipartiteGraph_inr hk_le]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi, hj] <;> omega,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨i, j⟩ h₁ h₂ ↦ by
      simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      omega),
    Finset.card_product, Finset.card_product, card_fin_filter_lt hk_le, card_fin_filter_ge hk_le]
  ring

/-- Sharpness of `2 * k * (n - k)` on `Fin n ⊕ Fin n` for `(n : ℝ) / 2 < (k : ℝ)` and `k ≤ n`. -/
theorem card_filter_degree_sub_ge_extremalBipartiteGraph {n k : ℕ}
    (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    (#{p : Fin n × Fin n |
      (k : ℤ) ≤
        |((extremalBipartiteGraph n k).degree (Sum.inl p.1) : ℤ) -
          ((extremalBipartiteGraph n k).degree (Sum.inr p.2) : ℤ)|}) =
      2 * k * (n - k) :=
  card_filter_degree_sub_ge_extremalBipartiteGraph_of_pos (one_le_of_div_two_lt hk_gt) hk_le

/-- Double indicator-sum sharpness identity for `extremalBipartiteGraph n k`. -/
theorem sum_ite_degree_sub_ge_extremalBipartiteGraph {n k : ℕ}
    (hk_gt : (n : ℝ) / 2 < (k : ℝ)) (hk_le : k ≤ n) :
    (∑ i : Fin n, ∑ j : Fin n,
      if (k : ℤ) ≤
          |((extremalBipartiteGraph n k).degree (Sum.inl i) : ℤ) -
            ((extremalBipartiteGraph n k).degree (Sum.inr j) : ℤ)|
      then 1 else 0) = 2 * k * (n - k) := by
  rw [← Finset.sum_product', Finset.sum_boole, Nat.cast_id]
  exact card_filter_degree_sub_ge_extremalBipartiteGraph hk_gt hk_le

/-! ### Boundary Sharpness at `(n : ℝ) / 2 = (k : ℝ)` and Non-Vacuity Witnesses -/

/-- Four-vertex bipartite graph on `Fin 2 ⊕ Fin 2` connecting `Sum.inl 0` to both right vertices
while leaving `Sum.inl 1` isolated. -/
@[expose] def halfThresholdBipartiteGraph : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr _ | Sum.inr _, Sum.inl i => i.val = 0
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Unfolding characterization of `halfThresholdBipartiteGraph`. -/
theorem halfThresholdBipartiteGraph_def :
    halfThresholdBipartiteGraph =
      { Adj := fun x y ↦ match x, y with
          | Sum.inl i, Sum.inr _ | Sum.inr _, Sum.inl i => i.val = 0
          | _, _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
        loopless := ⟨fun x ↦ by cases x <;> simp⟩ } := rfl

@[simp] theorem halfThresholdBipartiteGraph_adj_inl_inl (i i' : Fin 2) :
    ¬ halfThresholdBipartiteGraph.Adj (Sum.inl i) (Sum.inl i') := id

@[simp] theorem halfThresholdBipartiteGraph_adj_inr_inr (j j' : Fin 2) :
    ¬ halfThresholdBipartiteGraph.Adj (Sum.inr j) (Sum.inr j') := id

@[simp, grind =] theorem halfThresholdBipartiteGraph_adj_inl_inr (i j : Fin 2) :
    halfThresholdBipartiteGraph.Adj (Sum.inl i) (Sum.inr j) ↔ i.val = 0 := Iff.rfl

@[simp, grind =] theorem halfThresholdBipartiteGraph_adj_inr_inl (j i : Fin 2) :
    halfThresholdBipartiteGraph.Adj (Sum.inr j) (Sum.inl i) ↔ i.val = 0 := Iff.rfl

/-- Computational decidability of adjacency in `halfThresholdBipartiteGraph`. -/
scoped instance instDecidableRelHalfThresholdBipartiteGraphAdj :
    DecidableRel halfThresholdBipartiteGraph.Adj
  | Sum.inl i, Sum.inr _ | Sum.inr _, Sum.inl i => inferInstanceAs (Decidable (i.val = 0))
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => isFalse id

/-- `halfThresholdBipartiteGraph` is bipartite with respect to `(Set.range Sum.inl)` and
`(Set.range Sum.inr)`. -/
theorem isBipartiteWith_halfThresholdBipartiteGraph :
    halfThresholdBipartiteGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_diag_false _ (fun _ _ ↦ id) (fun _ _ ↦ id)

/-- At `n = 2, k = 1`, all `4` left-right pairs in `halfThresholdBipartiteGraph` have degree
difference `1 > 2 * k * (n - k) = 2`. -/
theorem card_filter_degree_sub_ge_halfThresholdBipartiteGraph :
    (#{p : Fin 2 × Fin 2 |
      (1 : ℤ) ≤
        |(halfThresholdBipartiteGraph.degree (Sum.inl p.1) : ℤ) -
          (halfThresholdBipartiteGraph.degree (Sum.inr p.2) : ℤ)|}) = 4 := by
  have hinl : ∀ i : Fin 2,
      halfThresholdBipartiteGraph.degree (Sum.inl i) = if i.val = 0 then 2 else 0 := fun i ↦ by
    rw [degree_finSum_inl isBipartiteWith_halfThresholdBipartiteGraph i]; fin_cases i <;> decide
  have hinr : ∀ j : Fin 2, halfThresholdBipartiteGraph.degree (Sum.inr j) = 1 := fun j ↦ by
    rw [degree_finSum_inr isBipartiteWith_halfThresholdBipartiteGraph j]; fin_cases j <;> decide
  rw [show ({p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)) |
      (1 : ℤ) ≤
        |(halfThresholdBipartiteGraph.degree (Sum.inl p.1) : ℤ) -
          (halfThresholdBipartiteGraph.degree (Sum.inr p.2) : ℤ)|}) = Finset.univ by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hinl, hinr]
    rcases i with ⟨_ | _ | _, hi⟩ <;> simp at hi ⊢]
  decide

/-- The strict hypothesis `(n : ℝ) / 2 < (k : ℝ)` in `bipartite_card_filter_degree_sub_ge_le`
cannot be weakened to `(n : ℝ) / 2 ≤ (k : ℝ)`. -/
theorem exists_bipartite_card_degree_sub_gt_of_two_mul_le :
    ∃ n k : ℕ,
      (n : ℝ) / 2 = (k : ℝ) ∧
        k ≤ n ∧
        ¬ ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [G.LocallyFinite],
          G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
            (#{p : Fin n × Fin n |
              (k : ℤ) ≤ |(G.degree (Sum.inl p.1) : ℤ) - (G.degree (Sum.inr p.2) : ℤ)|}) ≤
              2 * k * (n - k) := by
  refine ⟨2, 1, by norm_num, by decide, fun hall ↦ ?_⟩
  have hle := hall halfThresholdBipartiteGraph isBipartiteWith_halfThresholdBipartiteGraph
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl,
    card_filter_degree_sub_ge_halfThresholdBipartiteGraph] at hle; omega

private def interiorBipartiteGraph43 : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => i.val = 0 ∧ j.val < 3
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

private instance instDecidableRelInteriorBipartiteGraph43Adj :
    DecidableRel interiorBipartiteGraph43.Adj
  | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => inferInstanceAs (Decidable (i.val = 0 ∧
    j.val < 3))
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => isFalse id

private lemma card_filter_degree_sub_ge_interiorBipartiteGraph43 :
    (#{p : Fin 4 × Fin 4 |
      (3 : ℤ) ≤
        |(interiorBipartiteGraph43.degree (Sum.inl p.1) : ℤ) -
          (interiorBipartiteGraph43.degree (Sum.inr p.2) : ℤ)|}) = 1 := by
  have hbip : interiorBipartiteGraph43.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_diag_false _ (fun _ _ ↦ id) (fun _ _ ↦ id)
  have hinl : ∀ i : Fin 4,
      interiorBipartiteGraph43.degree (Sum.inl i) = if i.val = 0 then 3 else 0 := fun i ↦ by
    rw [degree_finSum_inl hbip i]; fin_cases i <;> decide
  have hinr : ∀ j : Fin 4,
      interiorBipartiteGraph43.degree (Sum.inr j) = if j.val < 3 then 1 else 0 := fun j ↦ by
    rw [degree_finSum_inr hbip j]; fin_cases j <;> decide
  rw [show ({p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)) |
      (3 : ℤ) ≤
        |(interiorBipartiteGraph43.degree (Sum.inl p.1) : ℤ) -
          (interiorBipartiteGraph43.degree (Sum.inr p.2) : ℤ)|}) =
      ({((0 : Fin 4), (3 : Fin 4))} : Finset (Fin 4 × Fin 4)) by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, hinl, hinr]
    fin_cases i <;> fin_cases j <;> decide, Finset.card_singleton]

/-- Non-vacuity and non-triviality witness at `n = 4, k = 3`: the hypotheses `(4 : ℝ) / 2 < (3 : ℝ)`
and `3 ≤ 4` are inhabited by both `extremalBipartiteGraph 4 3` achieving count
`6 = 2 * 3 * (4 - 3)` and an interior bipartite graph achieving count `1` (`0 < 1 < 6`). -/
theorem exists_nontrivial_bipartite_degree_spread_witness :
    (4 : ℝ) / 2 < (3 : ℝ) ∧ 3 ≤ 4 ∧
      ∃ (G₁ G₂ : SimpleGraph (Fin 4 ⊕ Fin 4))
        (_ : G₁.LocallyFinite) (_ : G₂.LocallyFinite),
        G₁.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        G₂.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        (#{p : Fin 4 × Fin 4 |
          (3 : ℤ) ≤ |(G₁.degree (Sum.inl p.1) : ℤ) - (G₁.degree (Sum.inr p.2) : ℤ)|}) =
          2 * 3 * (4 - 3) ∧
        0 < (#{p : Fin 4 × Fin 4 |
          (3 : ℤ) ≤ |(G₂.degree (Sum.inl p.1) : ℤ) - (G₂.degree (Sum.inr p.2) : ℤ)|}) ∧
        (#{p : Fin 4 × Fin 4 |
          (3 : ℤ) ≤ |(G₂.degree (Sum.inl p.1) : ℤ) - (G₂.degree (Sum.inr p.2) : ℤ)|}) <
          2 * 3 * (4 - 3) := by
  have hk_gt : (4 : ℝ) / 2 < (3 : ℝ) := by norm_num
  have h2 := card_filter_degree_sub_ge_interiorBipartiteGraph43
  exact ⟨hk_gt, by decide, extremalBipartiteGraph 4 3, interiorBipartiteGraph43,
    inferInstance, inferInstance, isBipartiteWith_extremalBipartiteGraph 4 3,
    isBipartiteWith_of_diag_false _ (fun _ _ ↦ id) (fun _ _ ↦ id),
    card_filter_degree_sub_ge_extremalBipartiteGraph hk_gt (by decide), by omega, by omega⟩

end Papers.arxiv_2204_07219
