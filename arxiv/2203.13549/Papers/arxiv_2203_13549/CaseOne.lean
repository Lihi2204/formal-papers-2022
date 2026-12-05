module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolai Karol, "An existence criterion for a cycle such that the vertex set beyond this cycle is
independent", arXiv:2203.13549 (v2), https://arxiv.org/abs/2203.13549. Original paper copyright (c)
2020 Nikolai Karol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2203_13549.Defs

import Mathlib.Tactic.Linarith
import Papers.arxiv_2203_13549.WalkSurgery

/-!
# Case 1: Ruling Out Distinct Cycle Neighbors of the Path Endpoints

This module formalizes Case 1 (including Subcases 1.1 and 1.2) of the proof of the main degree
criterion in Nikolai Karol, *An existence criterion for a cycle such that the vertex set beyond this
cycle is independent* (`arXiv:2203.13549v2`, `publicationeng21.11.tex`).

Given a finite graph `G` of order `n` with `n + 2 ≤ 3 * G.minDegree`, no cycle with independent
complement, and a maximum-length cycle `c` in a cycle–path partition `(c, h)` of `V`, Case 1 rules
out the existence of two distinct vertices on `c` adjacent respectively to the two endpoints of `h`.

## Main declarations

* `not_exists_distinct_endpoint_neighbors_on_cycle`: no two distinct vertices
  on a longest cycle-path decomposition cycle are adjacent to the respective endpoints of the
  complementary path.

## Source correspondence

* Case 1 (`publicationeng21.11.tex`, lines 292–401), including Case 1.1 (lines 331–360) and
  Case 1.2 (lines 363–400):
  `Papers.arxiv_2203_13549.not_exists_distinct_endpoint_neighbors_on_cycle`.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2203_13549

private lemma mod_sub_eq_of_add_mod {r : ℕ} {i j : Fin r} (hij : i ≠ j)
    {t : ℕ} (htr : t < r) (hsum : (i.val + t) % r = j.val) :
    (j.val + r - i.val) % r = t := by
  have hi : i.val < r := i.isLt
  have hj : j.val < r := j.isLt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  by_cases hlt : i.val + t < r
  · rw [Nat.mod_eq_of_lt hlt] at hsum
    have hsub : j.val + r - i.val = t + r := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt htr]
  · have hmod : (i.val + t) % r = i.val + t - r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hsum
    have hsub : j.val + r - i.val = t := by omega
    rw [hsub, Nat.mod_eq_of_lt htr]

private lemma endpoint_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b} (hh : h.IsPath)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    {r : ℕ} (f : Fin r → V) (hf : Function.Injective f)
    (hsupp : ∀ v, v ∈ c.support ↔ v ∈ Set.range f)
    {x : V} (hx : x ∈ h.support) :
    G.degree x ≤ h.length + (Finset.univ.filter fun i ↦ G.Adj x (f i)).card := by
  let S : Finset (Fin r) := Finset.univ.filter fun i ↦ G.Adj x (f i)
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset x ⊆ h.support.toFinset.erase x ∪ S.image f := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rw [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, Finset.mem_image]
    rcases hcov w with hwc | hwh
    · right
      obtain ⟨i, rfl⟩ := (hsupp w).mp hwc
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    · left
      exact ⟨(G.ne_of_adj hw).symm, hwh⟩
  have herase : (h.support.toFinset.erase x).card = h.length := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hx),
      List.toFinset_card_of_nodup hh.support_nodup, Walk.length_support]
    omega
  have himg : (S.image f).card = S.card := Finset.card_image_of_injective S hf
  calc (G.neighborFinset x).card
      ≤ (h.support.toFinset.erase x ∪ S.image f).card := Finset.card_le_card hsub
    _ ≤ (h.support.toFinset.erase x).card + (S.image f).card := Finset.card_union_le _ _
    _ = h.length + S.card := by rw [herase, himg]

private lemma not_adj_consecutive_of_start {V : Type*} {G : SimpleGraph V}
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath) (h_not_nil : ¬ h.Nil)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (f : Fin c.length → V) (hf : Function.Injective f)
    (hadj : ∀ j : Fin c.length,
      G.Adj (f j) (f ⟨(j.val + 1) % c.length, Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩))
    (hsupp : ∀ v, v ∈ c.support ↔ v ∈ Set.range f)
    (i : Fin c.length) (h1 : G.Adj a (f i))
    (h2 : G.Adj a
      (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩)) :
    False := by
  have ha_not_c : a ∉ c.support := fun ha ↦ hdisj a ha h.start_mem_support
  have ha_not_range : a ∉ Set.range f := fun ha ↦ ha_not_c ((hsupp a).mpr ha)
  obtain ⟨u', c', hc', hclen, hcsupp⟩ :=
    fin_cycle_insert hc.three_le_length f hf hadj ha_not_range i h1.symm h2
  have ha_not_tail : a ∉ h.tail.support := by
    have hnd := hh.support_nodup
    rw [← Walk.cons_support_tail h_not_nil, List.nodup_cons] at hnd
    exact hnd.1
  have htail_sub : ∀ v, v ∈ h.tail.support → v ∈ h.support := by
    intro v hv
    rw [← Walk.cons_support_tail h_not_nil]
    exact List.mem_cons_of_mem a hv
  have hdecomp : HasCyclePathDecomp G (c.length + 1) := by
    rw [hasCyclePathDecomp_iff]
    refine ⟨u', c', h.snd, b, h.tail, hc', hclen, hh.tail, ?_, ?_⟩
    · intro v hv
      rcases (hcsupp v).mp hv with rfl | hvr
      · exact ha_not_tail
      · exact fun hvt ↦ hdisj v ((hsupp v).mpr hvr) (htail_sub v hvt)
    · intro v
      by_cases hva : v = a
      · left
        exact (hcsupp v).mpr (Or.inl hva)
      · rcases hcov v with hvc | hvh
        · left
          exact (hcsupp v).mpr (Or.inr ((hsupp v).mp hvc))
        · right
          rw [← Walk.cons_support_tail h_not_nil, List.mem_cons] at hvh
          exact hvh.resolve_left hva
  have hle := hrmax (c.length + 1) hdecomp
  omega

private lemma not_adj_close_pair_of_walk {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hno : ¬ HasIndepComplementCycle G)
    {u x y : V} {c : G.Walk u u} {hxy : G.Walk x y}
    (hc : c.IsCycle) (hhxy : hxy.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ hxy.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ hxy.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (f : Fin c.length → V) (hf : Function.Injective f)
    (hadj : ∀ k : Fin c.length,
      G.Adj (f k) (f ⟨(k.val + 1) % c.length, Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩))
    (hsupp : ∀ v, v ∈ c.support ↔ v ∈ Set.range f)
    {i j : Fin c.length} (hij : i ≠ j)
    (hxi : G.Adj x (f i)) (hyj : G.Adj y (f j))
    {t : ℕ} (ht_lt : t < Fintype.card V - c.length + 1)
    (hsum : (i.val + t) % c.length = j.val) : False := by
  have hr3 : 3 ≤ c.length := hc.three_le_length
  have hcard : c.length + (hxy.length + 1) = Fintype.card V :=
    HasCyclePathDecomp.card_eq hc hhxy hdisj hcov
  let t₀ := t % c.length
  have ht₀_lt_r : t₀ < c.length := Nat.mod_lt t (by omega)
  have ht₀_le : t₀ ≤ t := Nat.mod_le t c.length
  have hsum₀ : (i.val + t₀) % c.length = j.val := by
    dsimp only [t₀]
    rwa [Nat.add_mod_mod]
  have ht₀_pos : 1 ≤ t₀ := by
    by_contra h0
    have ht₀0 : t₀ = 0 := by omega
    rw [ht₀0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hsum₀
    exact hij (Fin.ext hsum₀)
  have hd_eq : (j.val + c.length - i.val) % c.length = t₀ :=
    mod_sub_eq_of_add_mod hij ht₀_lt_r hsum₀
  obtain ⟨hd1, hdr, p₁, p₂, hp₁, hp₁_len, hp₂, hp₂_len, hp₁_supp, hp₂_supp,
    hp₁₂_inter, hp₁₂_union, hp_int⟩ := fin_cycle_two_arcs hr3 f hf hadj hij
  rw [hd_eq] at hd1 hdr hp₁_len hp₂_len hp_int
  let q : G.Walk (f j) y := p₂.append (Walk.cons hxi.symm hxy)
  let c' : G.Walk y y := Walk.cons hyj q
  have hp₂_c : ∀ v, v ∈ p₂.support → v ∈ c.support := fun v hv ↦
    (hsupp v).mpr ((hp₁₂_union v).mpr (Or.inr hv))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append']
    exact ⟨hp₂.support_nodup, hhxy.support_nodup, fun w hv2 hvh ↦ hdisj w (hp₂_c w hv2) hvh⟩
  have he_not_mem : s(y, f j) ∉ q.edges := by
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
    rintro (he | he | he)
    · have hy_p₂ : y ∈ p₂.support := Walk.fst_mem_support_of_mem_edges p₂ he
      exact hdisj y (hp₂_c y hy_p₂) hxy.end_mem_support
    · rcases Sym2.eq_iff.mp he with ⟨hy_fi, -⟩ | ⟨-, hfj_fi⟩
      · exact hdisj y (hy_fi ▸ ((hsupp (f i)).mpr ⟨i, rfl⟩)) hxy.end_mem_support
      · exact hij (hf hfj_fi).symm
    · have hfj_h : f j ∈ hxy.support := Walk.snd_mem_support_of_mem_edges hxy he
      exact hdisj (f j) ((hsupp (f j)).mpr ⟨j, rfl⟩) hfj_h
  have hc' : c'.IsCycle := (Walk.cons_isCycle_iff q hyj).mpr ⟨hq_path, he_not_mem⟩
  have hsub : c.length - t₀ + t₀ = c.length := Nat.sub_add_cancel ht₀_lt_r.le
  have hc'_len : c'.length + t₀ = Fintype.card V + 1 := by
    dsimp only [c', q]
    rw [Walk.length_cons, Walk.length_append, Walk.length_cons, hp₂_len]
    linarith
  by_cases ht₀1 : t₀ = 1
  · exact hno (Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc'
      (Nat.sub_le (Fintype.card V) 1 |>.trans (by linarith)))
  · obtain ⟨q', hq', -, hq'_supp⟩ := hp_int (by omega : 2 ≤ t₀)
    have hc'_supp : ∀ v, v ∈ c'.support ↔ v ∈ p₂.support ∨ v ∈ hxy.support := by
      intro v
      simp only [c', q, Walk.support_cons, Walk.support_append, List.tail_cons,
        List.mem_cons, List.mem_append]
      constructor
      · rintro (rfl | hv | hv)
        · exact Or.inr hxy.end_mem_support
        · exact Or.inl hv
        · exact Or.inr hv
      · rintro (hv | hv)
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr hv)
    have hdecomp : HasCyclePathDecomp G c'.length := by
      rw [hasCyclePathDecomp_iff]
      refine ⟨y, c', _, _, q', hc', rfl, hq', ?_, ?_⟩
      · intro v hvc' hvq'
        rcases (hc'_supp v).mp hvc' with hvp₂ | hvh
        · exact ((hq'_supp v).mp hvq').2 hvp₂
        · exact hdisj v ((hsupp v).mpr ((hq'_supp v).mp hvq').1) hvh
      · intro v
        rcases hcov v with hvc | hvh
        · by_cases hvp₂ : v ∈ p₂.support
          · exact Or.inl ((hc'_supp v).mpr (Or.inl hvp₂))
          · exact Or.inr ((hq'_supp v).mpr ⟨(hsupp v).mp hvc, hvp₂⟩)
        · exact Or.inl ((hc'_supp v).mpr (Or.inr hvh))
    have hle := hrmax c'.length hdecomp
    have hsub2 : Fintype.card V - c.length + c.length = Fintype.card V :=
      Nat.sub_add_cancel (by linarith)
    linarith

private lemma case_one_one_contra {n r k : ℕ} (hr_le : r + 2 ≤ n) (hk2 : 2 ≤ k)
    (hdeg : 3 * r + 5 ≤ 2 * n + 3 * k) (hgap : k * (n - r + 1) ≤ r) : False := by
  have h3k_le_r : 3 * k ≤ r := calc
    3 * k = k * 3 := Nat.mul_comm 3 k
    _ ≤ k * (n - r + 1) := Nat.mul_le_mul_left k (by omega)
    _ ≤ r := hgap
  have hkr_add : k * (n + 1) ≤ (k + 1) * r := by
    have hmul : k * (n - r + 1) + k * r = k * (n + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    calc k * (n + 1) = k * (n - r + 1) + k * r := hmul.symm
      _ ≤ r + k * r := Nat.add_le_add_right hgap _
      _ = (k + 1) * r := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  have hmul_deg : (m + 2 + 1) * (3 * r + 5) ≤ (m + 2 + 1) * (2 * n + 3 * (m + 2)) :=
    Nat.mul_le_mul_left (m + 2 + 1) hdeg
  have hmul_kr : 3 * ((m + 2) * (n + 1)) ≤ 3 * ((m + 2 + 1) * r) :=
    Nat.mul_le_mul_left 3 hkr_add
  have hmn : m * (3 * (m + 2) + 2) ≤ m * n :=
    Nat.mul_le_mul_left m (by omega)
  nlinarith

/-- In a finite graph `G` of order `n` with `n + 2 ≤ 3 * G.minDegree` and no cycle with
independent complement, if `(c, h)` is a cycle–path partition of `V` whose cycle length `c.length`
is maximal among all cycle–path decompositions, then no two distinct vertices on `c` are adjacent
respectively to the two endpoints of `h`. -/
theorem not_exists_distinct_endpoint_neighbors_on_cycle
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length) :
    ¬ ∃ t₁ t₂ : V, t₁ ∈ c.support ∧ t₂ ∈ c.support ∧ t₁ ≠ t₂ ∧ G.Adj a t₁ ∧ G.Adj b t₂ := by
  rintro ⟨t₁, t₂, ht₁c, ht₂c, ht₁₂, hat₁, hbt₂⟩
  set n := Fintype.card V
  set r := c.length
  have hr3 : 3 ≤ r := hc.three_le_length
  have hcard : r + (h.length + 1) = n := HasCyclePathDecomp.card_eq hc hh hdisj hcov
  have hnot_len : ¬ n - 1 ≤ r :=
    fun hle ↦ hno (Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc hle)
  have hr_le : r + 2 ≤ n := by omega
  have h_not_nil : ¬ h.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hrev_not_nil : ¬ h.reverse.Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.length_reverse]
    omega
  have hdisj_rev : ∀ v, v ∈ c.support → v ∉ h.reverse.support := fun v hv ↦ by
    simpa [Walk.support_reverse] using hdisj v hv
  have hcov_rev : ∀ v, v ∈ c.support ∨ v ∈ h.reverse.support := fun v ↦ by
    simpa [Walk.support_reverse] using hcov v
  obtain ⟨f, hf, -, hadj, hsupp⟩ := Walk.IsCycle.exists_fin_param hc
  obtain ⟨i₁, hi₁⟩ := (hsupp t₁).mp ht₁c
  obtain ⟨i₂, hi₂⟩ := (hsupp t₂).mp ht₂c
  have hi₁₂ : i₁ ≠ i₂ := fun h_eq ↦ ht₁₂ (by rw [← hi₁, ← hi₂, h_eq])
  have hai₁ : G.Adj a (f i₁) := hi₁ ▸ hat₁
  have hbi₂ : G.Adj b (f i₂) := hi₂ ▸ hbt₂
  let A : Finset (Fin r) := Finset.univ.filter fun i ↦ G.Adj a (f i) ∧ ¬ G.Adj b (f i)
  let B : Finset (Fin r) := Finset.univ.filter fun i ↦ G.Adj b (f i) ∧ ¬ G.Adj a (f i)
  let AB : Finset (Fin r) := Finset.univ.filter fun i ↦ G.Adj a (f i) ∧ G.Adj b (f i)
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.1
  have hA_AB : Disjoint A AB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2
  have hB_AB : Disjoint B AB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.1
  have ha_deg : G.degree a ≤ h.length + (A.card + AB.card) := by
    have hfilt : (Finset.univ.filter fun i ↦ G.Adj a (f i)) = A ∪ AB := by
      ext i
      simp only [A, AB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hbi : G.Adj b (f i) <;> simp [hbi]
    have hle := endpoint_degree_le hh hcov f hf hsupp h.start_mem_support
    rwa [hfilt, Finset.card_union_of_disjoint hA_AB] at hle
  have hb_deg : G.degree b ≤ h.length + (B.card + AB.card) := by
    have hfilt : (Finset.univ.filter fun i ↦ G.Adj b (f i)) = B ∪ AB := by
      ext i
      simp only [B, AB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hai : G.Adj a (f i) <;> simp [hai]
    have hle := endpoint_degree_le hh hcov f hf hsupp h.end_mem_support
    rwa [hfilt, Finset.card_union_of_disjoint hB_AB] at hle
  have hbound_a : 3 * r + 5 ≤ 2 * n + 3 * (A.card + AB.card) := by
    have hmin_a := G.minDegree_le_degree a
    omega
  have hbound_b : 3 * r + 5 ≤ 2 * n + 3 * (B.card + AB.card) := by
    have hmin_b := G.minDegree_le_degree b
    omega
  have hA_noadj : ∀ i ∈ A, ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ ∉ A := fun i hi hi1 ↦
    not_adj_consecutive_of_start hc hh h_not_nil hdisj hcov hrmax f hf hadj hsupp i
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi1).2.1
  have hB_noadj : ∀ i ∈ B, ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ ∉ B := fun i hi hi1 ↦
    not_adj_consecutive_of_start hc hh.reverse hrev_not_nil hdisj_rev hcov_rev hrmax f hf hadj
      hsupp i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi1).2.1
  have hgap : ∀ i ∈ A ∪ B ∪ AB, ∀ j ∈ A ∪ B ∪ AB, i ≠ j →
      ¬ (i ∈ A ∧ j ∈ A) → ¬ (i ∈ B ∧ j ∈ B) →
      ∀ t : ℕ, 1 ≤ t → t < n - r + 1 → (i.val + t) % r ≠ j.val := by
    intro i hi j hj hij hnAA hnBB t _ htd hsum
    have hi_mem : G.Adj a (f i) ∨ G.Adj b (f i) := by
      rcases Finset.mem_union.mp hi with hiAB | hi_ab
      · rcases Finset.mem_union.mp hiAB with hiA | hiB
        · exact Or.inl (Finset.mem_filter.mp hiA).2.1
        · exact Or.inr (Finset.mem_filter.mp hiB).2.1
      · exact Or.inl (Finset.mem_filter.mp hi_ab).2.1
    have hj_mem : G.Adj a (f j) ∨ G.Adj b (f j) := by
      rcases Finset.mem_union.mp hj with hjAB | hj_ab
      · rcases Finset.mem_union.mp hjAB with hjA | hjB
        · exact Or.inl (Finset.mem_filter.mp hjA).2.1
        · exact Or.inr (Finset.mem_filter.mp hjB).2.1
      · exact Or.inl (Finset.mem_filter.mp hj_ab).2.1
    have hpair : (G.Adj a (f i) ∧ G.Adj b (f j)) ∨ (G.Adj b (f i) ∧ G.Adj a (f j)) := by
      by_cases hai : G.Adj a (f i)
      · by_cases hbj : G.Adj b (f j)
        · exact Or.inl ⟨hai, hbj⟩
        · have haj : G.Adj a (f j) := hj_mem.resolve_right hbj
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, hbj⟩
          have hi_nA : i ∉ A := fun hiA ↦ hnAA ⟨hiA, hjA⟩
          have hbi : G.Adj b (f i) := by
            by_contra hnbi
            exact hi_nA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai, hnbi⟩)
          exact Or.inr ⟨hbi, haj⟩
      · have hbi : G.Adj b (f i) := hi_mem.resolve_left hai
        have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi, hai⟩
        have hj_nB : j ∉ B := fun hjB ↦ hnBB ⟨hiB, hjB⟩
        have haj : G.Adj a (f j) := by
          by_cases hbj : G.Adj b (f j)
          · by_contra hnaj
            exact hj_nB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj, hnaj⟩)
          · exact hj_mem.resolve_right hbj
        exact Or.inr ⟨hbi, haj⟩
    rcases hpair with ⟨hai, hbj⟩ | ⟨hbi, haj⟩
    · exact not_adj_close_pair_of_walk hno hc hh hdisj hcov hrmax f hf hadj hsupp hij
        hai hbj htd hsum
    · exact not_adj_close_pair_of_walk hno hc hh.reverse hdisj_rev hcov_rev hrmax f hf hadj
        hsupp hij hbi haj htd hsum
  by_cases hAB0 : A = ∅ ∧ B = ∅
  · have hi₁nA : i₁ ∉ A := by rw [hAB0.1]; simp
    have hi₂nB : i₂ ∉ B := by rw [hAB0.2]; simp
    have hi₁AB : i₁ ∈ AB := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai₁, ?_⟩
      by_contra hnb
      exact hi₁nA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai₁, hnb⟩)
    have hi₂AB : i₂ ∈ AB := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hbi₂⟩
      by_contra hna
      exact hi₂nB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi₂, hna⟩)
    have hk2 : 2 ≤ AB.card :=
      Nat.succ_le_of_lt (Finset.one_lt_card.mpr ⟨i₁, hi₁AB, i₂, hi₂AB, hi₁₂⟩)
    have hgap_AB : ∀ i ∈ AB, ∀ j ∈ AB, i ≠ j →
        ∀ t : ℕ, 1 ≤ t → t < n - r + 1 → (i.val + t) % r ≠ j.val :=
      fun i hi j hj hij t ht1 htd ↦ hgap i (Finset.mem_union_right _ hi)
        j (Finset.mem_union_right _ hj) hij
        (fun h ↦ Finset.disjoint_right.mp hA_AB hi h.1)
        (fun h ↦ Finset.disjoint_right.mp hB_AB hi h.1) t ht1 htd
    have hgap_le : AB.card * (n - r + 1) ≤ r :=
      mul_le_of_cyclic_gap (by omega) (by omega) AB hk2 hgap_AB
    have hA0 : A.card = 0 := by simp [hAB0.1]
    exact case_one_one_contra hr_le hk2 (by omega) hgap_le
  · have hAorB : A.Nonempty ∨ B.Nonempty := by
      rw [not_and_or] at hAB0
      exact hAB0.imp Finset.nonempty_iff_ne_empty.mpr Finset.nonempty_iff_ne_empty.mpr
    have hnonempty : (A.Nonempty ∧ B.Nonempty) ∨ (A.Nonempty ∧ AB.Nonempty) ∨
        (B.Nonempty ∧ AB.Nonempty) := by
      by_cases hABn : AB.Nonempty
      · rcases hAorB with hAn | hBn
        · exact Or.inr (Or.inl ⟨hAn, hABn⟩)
        · exact Or.inr (Or.inr ⟨hBn, hABn⟩)
      · have hi₁A : i₁ ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai₁, fun hb ↦
            hABn ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai₁, hb⟩⟩⟩
        have hi₂B : i₂ ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi₂, fun ha ↦
            hABn ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hbi₂⟩⟩⟩
        exact Or.inl ⟨⟨i₁, hi₁A⟩, ⟨i₂, hi₂B⟩⟩
    have hbound_three := cyclic_three_type_gap_bound hr3 (by omega : 3 ≤ n - r + 1) A B AB
      hAB_disj hA_AB hB_AB hA_noadj hB_noadj hgap hnonempty
    omega

end Papers.arxiv_2203_13549
