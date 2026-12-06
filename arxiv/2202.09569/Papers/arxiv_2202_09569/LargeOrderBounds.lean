/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09569.ExtremalBase

/-!
# Large-Order Merris Bounds and Shared Apex-Partition Helpers

This module establishes **Lemma 3.5** (`lem::3.5`) together with reusable apex-partition,
degree-accounting, edge-addition, and edge-rotation helpers shared across the large-order
(`n ≥ t + 2`) structural lemmas in Zhang–Lou (`arXiv:2202.09569`).

## Main declarations

- `Papers.arxiv_2202_09569.merrisMax_degree_eq` (**Lemma 3.5**, `lem::3.5`)
- `Papers.arxiv_2202_09569.exists_merrisMax_degree_eq` (existence form of **Lemma 3.5**)
- `Papers.arxiv_2202_09569.lt_merrisVertexBound_of_extremal`
- `Papers.arxiv_2202_09569.merrisVertexBound_lt_contradiction`
- `Papers.arxiv_2202_09569.merrisVertexBound_lt_contradiction_one`
- `Papers.arxiv_2202_09569.merrisVertexBound_lt_contradiction_two`
- `Papers.arxiv_2202_09569.card_secondNbrs_le_card_nearApexA1`
- `Papers.arxiv_2202_09569.rotateEdges_mem_A1_spectral_lt`
- `Papers.arxiv_2202_09569.addSingleEdge`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `lem::3.5` (`main.tex:349-372`): `merrisMax_degree_eq`, `exists_merrisMax_degree_eq`,
  `lt_merrisVertexBound_of_extremal`, `merrisVertexBound_lt_contradiction`.
- Shared edge-rotation and double-star techniques used in `lem-3.5'`–`thm::1.5`
  (`main.tex:374-759`).

## Formalization Notes

None for the statements in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

/-! ### 1. Lemma 3.5 and Merris Contradiction Bounds -/

section Lemma35

/-- **Lemma 3.5** (`lem::3.5`, `main.tex:349-372`): in a connected `n`-vertex (`n ≥ t + 1`,
`t ≥ 3`) `K_{1,t}`-minor-free Q-index maximizer `G`, every vertex `z` maximizing
`G.merrisVertexBound` has `G.degree z = t - 1`. -/
theorem merrisMax_degree_eq {V : Type*} [Fintype V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {z : V} (hz : ∀ u : V, G.merrisVertexBound u ≤ G.merrisVertexBound z) :
    G.degree z = t - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hz_deg_pos : 0 < G.degree z := by
    obtain ⟨y, hy⟩ := exists_ne z
    obtain ⟨p⟩ := hconn z y
    cases p with
    | nil => exact absurd rfl hy.symm
    | @cons _ w _ hzw _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset z w).mpr hzw⟩
  have hq_le : G.signlessLapSpectralRadius ≤ G.merrisVertexBound z :=
    hconn.signlessLapSpectralRadius_le_sup'_merris.trans
      (Finset.sup'_le _ _ fun u _ ↦ hz u)
  have hq_gt := two_mul_sub_three_lt_signlessLapSpectralRadius ht hn hcard hmax
  have hsum_le :
      ∑ v ∈ G.neighborFinset z, (G.degree v : ℝ) ≤ (G.degree z : ℝ) * ((t : ℝ) - 1) := by
    calc ∑ v ∈ G.neighborFinset z, (G.degree v : ℝ)
        ≤ ∑ _v ∈ G.neighborFinset z, ((t : ℝ) - 1) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hv := Nat.cast_le (α := ℝ).mpr (degree_le_sub_one_of_isStarMinorFree hfree v)
            rwa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hv
      _ = (G.degree z : ℝ) * ((t : ℝ) - 1) := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hdz_pos : (0 : ℝ) < (G.degree z : ℝ) := Nat.cast_pos.mpr hz_deg_pos
  have hmer_le : G.merrisVertexBound z ≤ (G.degree z : ℝ) + ((t : ℝ) - 1) := by
    rw [merrisVertexBound_apply]
    have hdiv :
        (∑ v ∈ G.neighborFinset z, (G.degree v : ℝ)) / (G.degree z : ℝ) ≤ (t : ℝ) - 1 := by
      rw [div_le_iff₀ hdz_pos, mul_comm]
      exact hsum_le
    linarith
  have hlt_cast : ((t - 2 : ℕ) : ℝ) < (G.degree z : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat]
    linarith
  have hlt_nat : t - 2 < G.degree z := Nat.cast_lt.mp hlt_cast
  have hle_nat : G.degree z ≤ t - 1 := degree_le_sub_one_of_isStarMinorFree hfree z
  omega

/-- Existence form of **Lemma 3.5** (`lem::3.5`, `main.tex:360-372`): in a connected `n`-vertex
(`n ≥ t + 1`, `t ≥ 3`) `K_{1,t}`-minor-free Q-index maximizer `G`, there exists a vertex `z`
maximizing `G.merrisVertexBound` with `G.degree z = t - 1`. -/
theorem exists_merrisMax_degree_eq {V : Type*} [Fintype V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    ∃ z : V, (∀ u : V, G.merrisVertexBound u ≤ G.merrisVertexBound z) ∧
      G.degree z = t - 1 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨z, _, hz_max⟩ := Finset.exists_max_image Finset.univ G.merrisVertexBound
    Finset.univ_nonempty
  have hz_all : ∀ u : V, G.merrisVertexBound u ≤ G.merrisVertexBound z := fun u ↦
    hz_max u (Finset.mem_univ u)
  exact ⟨z, hz_all, merrisMax_degree_eq ht hn hcard hconn hfree hmax hz_all⟩

/-- For `n ≥ t + 2` (`t ≥ 3`), any vertex `z` maximizing `G.merrisVertexBound` satisfies
`2 * t - 2 - 2 / (t - 1) < G.merrisVertexBound z`. -/
theorem lt_merrisVertexBound_of_extremal {V : Type*} [Fintype V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {z : V} (hz : ∀ u : V, G.merrisVertexBound u ≤ G.merrisVertexBound z) :
    2 * (t : ℝ) - 2 - 2 / ((t : ℝ) - 1) < G.merrisVertexBound z := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hq_gt := doublePendant_bound_lt_signlessLapSpectralRadius ht hn hcard hmax
  have hq_le : G.signlessLapSpectralRadius ≤ G.merrisVertexBound z :=
    hconn.signlessLapSpectralRadius_le_sup'_merris.trans
      (Finset.sup'_le _ _ fun u _ ↦ hz u)
  linarith

/-- If `G.degree z = t - 1` (`3 ≤ t`) and `∑ v ∈ N(z), G.degree v ≤ (t - 1)^2 - 2`, then
`G.merrisVertexBound z ≤ 2 * t - 2 - 2 / (t - 1)`, contradicting Lemma 3.1 (`n ≥ t + 2`). -/
theorem merrisVertexBound_lt_contradiction {V : Type*} [Fintype V] {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) {z : V}
    (hz_deg : G.degree z = t - 1)
    (hlt : 2 * (t : ℝ) - 2 - 2 / ((t : ℝ) - 1) < G.merrisVertexBound z)
    (hsum : ∑ v ∈ G.neighborFinset z, (G.degree v : ℝ) ≤ ((t : ℝ) - 1) ^ 2 - 2) :
    False := by
  have hden : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
    linarith
  have hdz : (G.degree z : ℝ) = (t : ℝ) - 1 := by
    rw [hz_deg, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hmer_le : G.merrisVertexBound z ≤ 2 * (t : ℝ) - 2 - 2 / ((t : ℝ) - 1) := by
    rw [merrisVertexBound_apply, hdz]
    have hdiv : (∑ v ∈ G.neighborFinset z, (G.degree v : ℝ)) / ((t : ℝ) - 1) ≤
        (((t : ℝ) - 1) ^ 2 - 2) / ((t : ℝ) - 1) :=
      div_le_div_of_nonneg_right hsum hden.le
    have hid : ((t : ℝ) - 1) + (((t : ℝ) - 1) ^ 2 - 2) / ((t : ℝ) - 1) =
        2 * (t : ℝ) - 2 - 2 / ((t : ℝ) - 1) := by
      have hne : (t : ℝ) - 1 ≠ 0 := hden.ne'
      field_simp
      ring
    linarith
  linarith

/-- Single low-degree neighbor Merris contradiction: a Merris-maximum vertex `z` of degree `t - 1`
cannot be adjacent to a vertex `a` with `G.degree a ≤ t - 3`. -/
theorem merrisVertexBound_lt_contradiction_one {V : Type*} [Fintype V] {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hfree : IsStarMinorFree t G)
    {z a : V} (hz_deg : G.degree z = t - 1)
    (hlt : 2 * (t : ℝ) - 2 - 2 / ((t : ℝ) - 1) < G.merrisVertexBound z)
    (hadj : G.Adj z a) (ha_deg : G.degree a ≤ t - 3) :
    False := by
  classical
  have ha_mem : a ∈ G.neighborFinset z := (G.mem_neighborFinset z a).mpr hadj
  have hrest_card : ((G.neighborFinset z).erase a).card = t - 2 := by
    rw [Finset.card_erase_of_mem ha_mem, card_neighborFinset_eq_degree, hz_deg]
    omega
  have ha_cast : (G.degree a : ℝ) ≤ (t : ℝ) - 3 := by
    have h := Nat.cast_le (α := ℝ).mpr ha_deg
    rwa [Nat.cast_sub ht, Nat.cast_ofNat] at h
  have hrest_sum :
      ∑ v ∈ (G.neighborFinset z).erase a, (G.degree v : ℝ) ≤
        ((t : ℝ) - 2) * ((t : ℝ) - 1) := by
    calc ∑ v ∈ (G.neighborFinset z).erase a, (G.degree v : ℝ)
        ≤ ∑ _v ∈ (G.neighborFinset z).erase a, ((t : ℝ) - 1) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hv := Nat.cast_le (α := ℝ).mpr (degree_le_sub_one_of_isStarMinorFree hfree v)
            rwa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hv
      _ = ((t : ℝ) - 2) * ((t : ℝ) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hrest_card, Nat.cast_sub (by omega : 2 ≤ t),
              Nat.cast_ofNat]
  have hsum : ∑ v ∈ G.neighborFinset z, (G.degree v : ℝ) ≤ ((t : ℝ) - 1) ^ 2 - 2 := by
    rw [← Finset.add_sum_erase (G.neighborFinset z) (fun v ↦ (G.degree v : ℝ)) ha_mem]
    linarith
  exact merrisVertexBound_lt_contradiction ht hz_deg hlt hsum

/-- Two low-degree neighbors Merris contradiction: a Merris-maximum vertex `z` of degree `t - 1`
cannot be adjacent to two distinct vertices `a ≠ b` with `G.degree a ≤ t - 2` and
`G.degree b ≤ t - 2`. -/
theorem merrisVertexBound_lt_contradiction_two {V : Type*} [Fintype V] {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hfree : IsStarMinorFree t G)
    {z a b : V} (hz_deg : G.degree z = t - 1)
    (hlt : 2 * (t : ℝ) - 2 - 2 / ((t : ℝ) - 1) < G.merrisVertexBound z)
    (hab : a ≠ b) (hadj_a : G.Adj z a) (hadj_b : G.Adj z b)
    (ha_deg : G.degree a ≤ t - 2) (hb_deg : G.degree b ≤ t - 2) :
    False := by
  classical
  have ha_mem : a ∈ G.neighborFinset z := (G.mem_neighborFinset z a).mpr hadj_a
  have hb_mem : b ∈ (G.neighborFinset z).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset z b).mpr hadj_b⟩
  have hrest_card : (((G.neighborFinset z).erase a).erase b).card = t - 3 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
      card_neighborFinset_eq_degree, hz_deg]
    omega
  have ha_cast : (G.degree a : ℝ) ≤ (t : ℝ) - 2 := by
    have h := Nat.cast_le (α := ℝ).mpr ha_deg
    rwa [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat] at h
  have hb_cast : (G.degree b : ℝ) ≤ (t : ℝ) - 2 := by
    have h := Nat.cast_le (α := ℝ).mpr hb_deg
    rwa [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat] at h
  have hrest_sum :
      ∑ v ∈ ((G.neighborFinset z).erase a).erase b, (G.degree v : ℝ) ≤
        ((t : ℝ) - 3) * ((t : ℝ) - 1) := by
    calc ∑ v ∈ ((G.neighborFinset z).erase a).erase b, (G.degree v : ℝ)
        ≤ ∑ _v ∈ ((G.neighborFinset z).erase a).erase b, ((t : ℝ) - 1) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hv := Nat.cast_le (α := ℝ).mpr (degree_le_sub_one_of_isStarMinorFree hfree v)
            rwa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hv
      _ = ((t : ℝ) - 3) * ((t : ℝ) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hrest_card, Nat.cast_sub ht, Nat.cast_ofNat]
  have hsum : ∑ v ∈ G.neighborFinset z, (G.degree v : ℝ) ≤ ((t : ℝ) - 1) ^ 2 - 2 := by
    rw [← Finset.add_sum_erase (G.neighborFinset z) (fun v ↦ (G.degree v : ℝ)) ha_mem,
      ← Finset.add_sum_erase ((G.neighborFinset z).erase a) (fun v ↦ (G.degree v : ℝ)) hb_mem]
    linarith
  exact merrisVertexBound_lt_contradiction ht hz_deg hlt hsum

end Lemma35

/-! ### 2. Shared Apex-Partition, Rotation, and Spectral Helpers -/

section SharedHelpers

private lemma secondNbr_injOn_witness {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : IsStarMinorFree t G)
    {u : V} (huA : (G.neighborFinset u).card = t - 1) :
    let f : V → V := fun w ↦ if hw : w ∈ secondNbrs G u then (mem_secondNbrs.mp hw).2.choose else u
    (∀ w ∈ secondNbrs G u, f w ∈ nearApexA1 G t u ∧ G.Adj (f w) w) ∧
      Set.InjOn f (secondNbrs G u : Set V) := by
  intro f
  have hf_spec : ∀ w ∈ secondNbrs G u, f w ∈ G.neighborFinset u ∧ G.Adj (f w) w := fun w hw ↦ by
    simp only [f, hw, ↓reduceDIte]
    exact (mem_secondNbrs.mp hw).2.choose_spec
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_⟩
  · exact ⟨secondNbr_adj_mem_nearApexA1 hfree (hf_spec w hw).1 (mem_secondNbrs.mp hw).1
      (hf_spec w hw).2, (hf_spec w hw).2⟩
  · have hle1 := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA (hf_spec w₁ hw₁).1
    exact Finset.card_le_one.mp hle1 w₁
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hf_spec w₁ hw₁).2,
        (mem_secondNbrs.mp hw₁).1⟩)
      w₂
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (heq ▸ (hf_spec w₂ hw₂).2),
        (mem_secondNbrs.mp hw₂).1⟩)

/-- For any `K_{1,t}`-minor-free graph with `|N_G(u)| = t - 1`, `|N²(u)| ≤ |A₁|`. -/
theorem card_secondNbrs_le_card_nearApexA1 {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : IsStarMinorFree t G)
    {u : V} (huA : (G.neighborFinset u).card = t - 1) :
    (secondNbrs G u).card ≤ (nearApexA1 G t u).card := by
  obtain ⟨hmem, hinj⟩ := secondNbr_injOn_witness hfree huA
  exact Finset.card_le_card_of_injOn _ (fun w hw ↦ (hmem w hw).1) hinj

/-- If `v₀ ∈ A₁` has no neighbor in `outerVerts G u`,
then `|N²(u)| ≤ |(nearApexA1 G t u).erase v₀|`. -/
lemma card_secondNbrs_le_card_nearApexA1_erase {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : IsStarMinorFree t G)
    {u v₀ : V} (huA : (G.neighborFinset u).card = t - 1)
    (hv₀ : (G.neighborFinset v₀ ∩ outerVerts G u).card = 0) :
    (secondNbrs G u).card ≤ ((nearApexA1 G t u).erase v₀).card := by
  obtain ⟨hmem, hinj⟩ := secondNbr_injOn_witness hfree huA
  refine Finset.card_le_card_of_injOn _ (fun w hw ↦ Finset.mem_coe.mpr ?_) hinj
  refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, (hmem w hw).1⟩
  have hadj : G.Adj v₀ w := heq ▸ (hmem w hw).2
  have hmem_inter : w ∈ G.neighborFinset v₀ ∩ outerVerts G u :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ w).mpr hadj, (mem_secondNbrs.mp hw).1⟩
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hv₀
  exact hv₀ w hmem_inter

/-- Trichotomy of `V` into `{u}`, `N_G(u)`, and `outerVerts G u`. -/
lemma mem_apex_trichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) :
    x = u ∨ x ∈ G.neighborFinset u ∨ x ∈ outerVerts G u := by
  by_cases hxu : x = u
  · exact Or.inl hxu
  · by_cases hxA : x ∈ G.neighborFinset u
    · exact Or.inr (Or.inl hxA)
    · rw [mem_neighborFinset] at hxA
      exact Or.inr (Or.inr (mem_outerVerts.mpr ⟨hxu, hxA⟩))

/-- Any vertex `w ∈ outerVerts G u \ secondNbrs G u` has degree at most `2` in `G`. -/
lemma degree_outerVert_le_two_of_notMem_secondNbrs {V : Type*} [Fintype V]
    [DecidableEq V] {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : IsStarMinorFree t G) {u w : V} (huA : (G.neighborFinset u).card = t - 1)
    (hw : w ∈ outerVerts G u) (hw2 : w ∉ secondNbrs G u) :
    G.degree w ≤ 2 := by
  have hsub : G.neighborFinset w ⊆ outerVerts G u := fun y hy ↦ by
    rw [mem_neighborFinset] at hy
    rcases mem_apex_trichotomy G u y with rfl | hyA | hyB
    · exact absurd hy.symm (mem_outerVerts.mp hw).2
    · exact absurd (mem_secondNbrs.mpr ⟨hw, y, hyA, hy.symm⟩) hw2
    · exact hyB
  rw [← card_neighborFinset_eq_degree, ← Finset.inter_eq_left.mpr hsub]
  exact (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hw).1

/-- Degree decomposition `d_G(v) = 1 + d_A(v) + d_B(v)` for `v ∈ N_G(u)`. -/
lemma degree_mem_A_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hv : v ∈ G.neighborFinset u) :
    G.degree v = 1 + ((G.neighborFinset u).filter (G.Adj v)).card +
      (G.neighborFinset v ∩ outerVerts G u).card := by
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  have hpart : G.neighborFinset v =
      insert u (((G.neighborFinset u).filter (G.Adj v)) ∪
        (G.neighborFinset v ∩ outerVerts G u)) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
      mem_neighborFinset]
    constructor
    · intro hvy
      rcases mem_apex_trichotomy G u y with rfl | hyA | hyB
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨(G.mem_neighborFinset u y).mp hyA, hvy⟩)
      · exact Or.inr (Or.inr ⟨hvy, hyB⟩)
    · rintro (rfl | ⟨_, hvy⟩ | ⟨hvy, _⟩)
      · exact huv.symm
      · exact hvy
      · exact hvy
  have hu_notMem : u ∉ ((G.neighborFinset u).filter (G.Adj v)) ∪
      (G.neighborFinset v ∩ outerVerts G u) := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, mem_outerVerts, not_or,
      not_and]
    exact ⟨fun h _ ↦ G.notMem_neighborFinset_self u h, fun _ hne _ ↦ hne rfl⟩
  have hdisj : Disjoint ((G.neighborFinset u).filter (G.Adj v))
      (G.neighborFinset v ∩ outerVerts G u) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (mem_outerVerts.mp (Finset.mem_inter.mp hy2).2).2
      ((G.mem_neighborFinset u y).mp (Finset.mem_filter.mp hy1).1)
  rw [← card_neighborFinset_eq_degree]
  conv_lhs => rw [hpart]
  rw [Finset.card_insert_of_notMem hu_notMem, Finset.card_union_of_disjoint hdisj]
  omega

/-- Every `v ∈ nearApexA1 G t u` with `d_B(v) = 0` has `G.degree v ≤ t - 2`. -/
lemma degree_le_sub_two_of_mem_A1_inter_empty {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huA : (G.neighborFinset u).card = t - 1) (hv : v ∈ nearApexA1 G t u)
    (hB : (G.neighborFinset v ∩ outerVerts G u).card = 0) :
    G.degree v ≤ t - 2 := by
  have hvA : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hv).1
  have h1 := degree_mem_A_eq hvA
  have h2 := card_filter_adj_le_sub_two_of_mem_A huA hvA
  have hne := (mem_nearApexA1.mp hv).2
  have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hvA⟩
  omega

/-- Any `v ∈ nearApexA1 G t u` of maximum degree `t - 1` has `d_A(v) = t - 3` and `d_B(v) = 1`. -/
lemma degree_eq_sub_one_of_mem_A1 {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : IsStarMinorFree t G)
    {u v : V} (huA : (G.neighborFinset u).card = t - 1) (hv : v ∈ nearApexA1 G t u)
    (hv_deg : G.degree v = t - 1) :
    ((G.neighborFinset u).filter (G.Adj v)).card = t - 3 ∧
      (G.neighborFinset v ∩ outerVerts G u).card = 1 := by
  have hvA : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hv).1
  have h1 := degree_mem_A_eq hvA
  have h2 := card_filter_adj_le_sub_three_of_mem_nearApexA1 huA hv
  have h3 := card_neighborFinset_inter_outerVerts_le_one_of_mem_A hfree huA hvA
  have hlt := card_filter_adj_le_sub_two_of_mem_A huA hvA
  have hne := (mem_nearApexA1.mp hv).2
  omega

/-- If `v ∈ N_G(u)` misses `v' ∈ N_G(u)` and has `d_A(v) = t - 3`, then `N_A(v) = (A \ {v}) \ {v'}`.
-/
lemma adj_all_erase_of_filter_card_eq_sub_three {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {u v v' : V}
    (huA : (G.neighborFinset u).card = t - 1) (hv : v ∈ G.neighborFinset u)
    (hv' : v' ∈ G.neighborFinset u) (hne : v' ≠ v) (hnot : ¬ G.Adj v v')
    (hcard : ((G.neighborFinset u).filter (G.Adj v)).card = t - 3) :
    (G.neighborFinset u).filter (G.Adj v) = ((G.neighborFinset u).erase v).erase v' := by
  have hsub : (G.neighborFinset u).filter (G.Adj v) ⊆ ((G.neighborFinset u).erase v).erase v' := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ ha.2),
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ha.2).symm, ha.1⟩⟩
  have hv'_mem : v' ∈ (G.neighborFinset u).erase v := Finset.mem_erase.mpr ⟨hne, hv'⟩
  have hcard_er : (((G.neighborFinset u).erase v).erase v').card = t - 3 := by
    rw [Finset.card_erase_of_mem hv'_mem, Finset.card_erase_of_mem hv, huA]
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Double-star contradiction: an edge `{a, b}` whose combined neighborhood covers
`{u, w₁, w₂} ∪ N_G(u)` for distinct `w₁ ≠ w₂ ∈ outerVerts G u` yields a `K_{1,t}` minor. -/
lemma false_of_double_star_cover {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : IsStarMinorFree t G)
    {u w₁ w₂ a b : V} (huA : (G.neighborFinset u).card = t - 1)
    (hne_pos : (G.neighborFinset u).Nonempty)
    (hw₁ : w₁ ∈ outerVerts G u) (hw₂ : w₂ ∈ outerVerts G u) (hw12 : w₁ ≠ w₂)
    (hab : G.Adj a b)
    (hsub : insert u (insert w₁ (insert w₂ (G.neighborFinset u))) ⊆
      G.neighborFinset a ∪ G.neighborFinset b) :
    False := by
  have hw₁_notA : w₁ ∉ G.neighborFinset u := fun h ↦
    (mem_outerVerts.mp hw₁).2 ((G.mem_neighborFinset u w₁).mp h)
  have hw₂_notA : w₂ ∉ G.neighborFinset u := fun h ↦
    (mem_outerVerts.mp hw₂).2 ((G.mem_neighborFinset u w₂).mp h)
  have hcard_ins : (insert u (insert w₁ (insert w₂ (G.neighborFinset u)))).card = t + 2 := by
    have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr hne_pos
    rw [Finset.card_insert_of_notMem (by simp [G.notMem_neighborFinset_self u,
        (mem_outerVerts.mp hw₁).1.symm, (mem_outerVerts.mp hw₂).1.symm]),
      Finset.card_insert_of_notMem (by simp [hw₁_notA, hw12]),
      Finset.card_insert_of_notMem hw₂_notA, huA]
    omega
  have hbound := hfree.card_union_neighborFinset_le_add_one hab
  have hle := Finset.card_le_card hsub
  omega

/-- From `v ∈ N_G(u)` adjacent to `w₀ ∈ outerVerts G u` and `w₁ ∈ outerVerts G u` adjacent to `w₀`,
there is some `v' ∈ N_G(u)` nonadjacent to both `w₀` and `v`. -/
lemma exists_nonadj_in_A_of_double_star {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : IsStarMinorFree t G)
    {u v w₀ w₁ : V} (huA : (G.neighborFinset u).card = t - 1)
    (hv : v ∈ G.neighborFinset u) (hw₀ : w₀ ∈ outerVerts G u) (hw₁ : w₁ ∈ outerVerts G u)
    (hw_ne : w₀ ≠ w₁) (hvw₀ : G.Adj v w₀) (hw₀₁ : G.Adj w₀ w₁) :
    ∃ v' ∈ G.neighborFinset u, ¬ G.Adj v' w₀ ∧ ¬ G.Adj v v' := by
  by_contra! hall
  refine false_of_double_star_cover hfree huA ⟨v, hv⟩ hw₀ hw₁ hw_ne hvw₀ fun y hy ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_union, mem_neighborFinset] at hy ⊢
  rcases hy with hy | hy | hy | hyA
  · rw [hy]; exact Or.inl ((G.mem_neighborFinset u v).mp hv).symm
  · rw [hy]; exact Or.inl hvw₀
  · rw [hy]; exact Or.inr hw₀₁
  · by_cases hyw : G.Adj y w₀
    · exact Or.inr hyw.symm
    · exact Or.inl (hall y ((G.mem_neighborFinset u y).mpr hyA) hyw)

/-- If `secondNbrs G u = {w₀}` and `v ∈ N_G(u)` is nonadjacent to `w₀`, then `d_B(v) = 0`. -/
lemma inter_outerVerts_eq_empty_of_secondNbrs_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w₀ : V}
    (hsec : secondNbrs G u = {w₀}) (hvA : v ∈ G.neighborFinset u) (hnvw₀ : ¬ G.Adj v w₀) :
    (G.neighborFinset v ∩ outerVerts G u).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [Finset.mem_inter, mem_neighborFinset] at hb
  have hb_sec : b ∈ secondNbrs G u := mem_secondNbrs.mpr ⟨hb.2, v, hvA, hb.1⟩
  rw [hsec, Finset.mem_singleton] at hb_sec
  exact hnvw₀ (hb_sec ▸ hb.1)

/-- Two distinct nonadjacent vertices in `N_G(u)` belong to `nearApexA1 G t u`. -/
lemma mem_A1_of_nonadj_in_A {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {u v v' : V}
    (huA : (G.neighborFinset u).card = t - 1) (hvA : v ∈ G.neighborFinset u)
    (hv'A : v' ∈ G.neighborFinset u) (hne : v ≠ v') (hnvv' : ¬ G.Adj v v') :
    v ∈ nearApexA1 G t u := by
  rw [mem_nearApexA1]
  refine ⟨(G.mem_neighborFinset u v).mp hvA, fun heq ↦ ?_⟩
  exact hnvv' (adj_of_mem_nearApexA0 huA (mem_nearApexA0.mpr
    ⟨(G.mem_neighborFinset u v).mp hvA, heq⟩) hv'A hne.symm)

/-- Eigen-equation comparison: if `N(u) = {z, v_non} ∪ S` and `N(z) = {u, w} ∪ S` with degrees
`t - 1` and Perron maximum at `u` (`q > t - 2`), then `x w ≤ x v_non`. -/
lemma eig_diff_le_of_max {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 2 ≤ t) {x : V → ℝ}
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hq : (t : ℝ) - 2 < G.signlessLapSpectralRadius) {u z v_non w : V}
    (hu_max : x z ≤ x u) (hdu : G.degree u = t - 1) (hdz : G.degree z = t - 1)
    {S : Finset V} (hz_not : z ∉ insert v_non S) (hv_not : v_non ∉ S)
    (hu_not : u ∉ insert w S) (hw_not : w ∉ S)
    (hNu : G.neighborFinset u = insert z (insert v_non S))
    (hNz : G.neighborFinset z = insert u (insert w S)) :
    x w ≤ x v_non := by
  have hrow_u := congrFun hx_eig u
  have hrow_z := congrFun hx_eig z
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hdu, hNu,
    Finset.sum_insert hz_not, Finset.sum_insert hv_not] at hrow_u
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hdz, hNz,
    Finset.sum_insert hu_not, Finset.sum_insert hw_not] at hrow_z
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  rw [hcast] at hrow_u hrow_z
  have hdiff : (G.signlessLapSpectralRadius - ((t : ℝ) - 2)) * (x u - x z) = x v_non - x w := by
    linarith
  have hnonneg : 0 ≤ (G.signlessLapSpectralRadius - ((t : ℝ) - 2)) * (x u - x z) :=
    mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hu_max)
  linarith

/-- Rotating the single edge `{z, w}` to `{z, v_non}` (`v_non ∈ A` nonadjacent to `z`) strictly
increases `q₁(G)` whenever `d(z) = t - 1`, `N_A(z) = (A \ {z}) \ {v_non}`, and
`N_B(z) = {w}`. -/
lemma rotateEdges_mem_A1_spectral_lt {V : Type*} [Fintype V] [DecidableEq V] {t n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u z w v_non : V} (hu_max : ∀ v, x v ≤ x u) (huA : (G.neighborFinset u).card = t - 1)
    (hzA : z ∈ G.neighborFinset u) (hz_deg : G.degree z = t - 1)
    (hwB : w ∈ outerVerts G u) (hzw : G.Adj z w)
    (hzw_inter : G.neighborFinset z ∩ outerVerts G u = {w})
    (hvA : v_non ∈ G.neighborFinset u) (hv_ne_z : v_non ≠ z) (hnvz : ¬ G.Adj v_non z)
    (hz_dA : ((G.neighborFinset u).filter (G.Adj z)).card = t - 3)
    [DecidableRel (G.rotateEdges v_non w {z}).Adj] :
    G.signlessLapSpectralRadius < (G.rotateEdges v_non w {z}).signlessLapSpectralRadius := by
  have hfilter_z := adj_all_erase_of_filter_card_eq_sub_three huA hzA hvA hv_ne_z
    (fun h ↦ hnvz h.symm) hz_dA
  let S := ((G.neighborFinset u).erase z).erase v_non
  have hNu_eq : G.neighborFinset u = insert z (insert v_non S) := by
    ext y; simp only [S, Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun hy ↦ ?_, by rintro (rfl | rfl | ⟨_, _, h⟩) <;> assumption⟩
    by_cases hyz : y = z
    · exact Or.inl hyz
    · by_cases hyv : y = v_non
      · exact Or.inr (Or.inl hyv)
      · exact Or.inr (Or.inr ⟨hyv, hyz, hy⟩)
  have hNz_eq : G.neighborFinset z = insert u (insert w S) := by
    ext y; simp only [S, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset]
    constructor
    · intro hyz
      rcases mem_apex_trichotomy G u y with rfl | hyA | hyB
      · exact Or.inl rfl
      · have hy_f : y ∈ (G.neighborFinset u).filter (G.Adj z) := Finset.mem_filter.mpr ⟨hyA, hyz⟩
        rw [hfilter_z, Finset.mem_erase, Finset.mem_erase] at hy_f
        exact Or.inr (Or.inr ⟨hy_f.1, hy_f.2.1, (G.mem_neighborFinset u y).mp hy_f.2.2⟩)
      · have hy_inter : y ∈ G.neighborFinset z ∩ outerVerts G u :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hyz, hyB⟩
        rw [hzw_inter, Finset.mem_singleton] at hy_inter
        exact Or.inr (Or.inl hy_inter)
    · rintro (hyu | rfl | ⟨hyv, hyz, hyA⟩)
      · exact hyu ▸ ((G.mem_neighborFinset u z).mp hzA).symm
      · exact hzw
      · have hy_f : y ∈ ((G.neighborFinset u).erase z).erase v_non :=
          Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr
            ⟨hyz, (G.mem_neighborFinset u y).mpr hyA⟩⟩
        rw [← hfilter_z, Finset.mem_filter] at hy_f
        exact hy_f.2
  have hdu : G.degree u = t - 1 := by rw [← card_neighborFinset_eq_degree, huA]
  have hq_gt := two_mul_sub_three_lt_signlessLapSpectralRadius ht hn hcard hmax
  have hq_t2 : (t : ℝ) - 2 < G.signlessLapSpectralRadius := by
    have : (3 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
    linarith
  have hw_not_S : w ∉ S := fun h ↦
    (mem_outerVerts.mp hwB).2 ((G.mem_neighborFinset u w).mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp h).2).2)
  have hu_not_S : u ∉ insert w S := fun h ↦ by
    rcases Finset.mem_insert.mp h with huw | huS
    · exact (mem_outerVerts.mp hwB).1 huw.symm
    · exact G.notMem_neighborFinset_self u (Finset.mem_erase.mp (Finset.mem_erase.mp huS).2).2
  have hxw_le : x w ≤ x v_non := eig_diff_le_of_max (by omega) hx_eig hq_t2 (hu_max z)
    hdu hz_deg (by simp [S, hv_ne_z.symm]) (by simp [S]) hu_not_S hw_not_S hNu_eq hNz_eq
  have hz_in_diff : ({z} : Set V) ⊆ G.neighborSet w \ insert v_non (G.neighborSet v_non) := by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
    exact ⟨hzw.symm, by simp [Set.mem_insert_iff, mem_neighborSet, hv_ne_z.symm, hnvz]⟩
  exact hconn.signlessLapSpectralRadius_lt_rotateEdges (fun i ↦ (hx_pos i).le)
    (fun h0 ↦ (hx_pos u).ne' (congrFun h0 u)) hx_eig hxw_le hz_in_diff (Set.singleton_nonempty z)

/-- Adjacency characterization for rotating the single edge `{v, w}` to `{u, w}`. -/
lemma rotateEdges_singleton_adj_iff {V : Type*} {G : SimpleGraph V} {u v w x y : V}
    (hvw : G.Adj v w) (hwu : w ≠ u) (hnuw : ¬ G.Adj u w) :
    (G.rotateEdges u v {w}).Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = v ∧ y = w) ∨ (y = v ∧ x = w))) ∨
        ((x = u ∧ y = w) ∨ (y = u ∧ x = w)) := by
  rw [rotateEdges_adj]
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro (⟨hxy, hnd⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)
    · exact Or.inl ⟨hxy, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hnd (by tauto)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨hxy, hnd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hxy, by rintro (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩) <;> exact hnd (by tauto)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, hvw, hwu, hnuw⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, hvw, hwu, hnuw⟩)

/-- Degree bound `≤ t - 1` after rotating the single edge `{v, w}` to `{u, w}` when
`G.degree u ≤ t - 2`. -/
lemma rotateEdges_singleton_degree_le {V : Type*} [Fintype V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ y : V, G.degree y ≤ t - 1) {u v w : V}
    (hvw : G.Adj v w) (hwu : w ≠ u) (hnuw : ¬ G.Adj u w) (hdu : G.degree u ≤ t - 2)
    [DecidableRel (G.rotateEdges u v {w}).Adj] :
    ∀ y : V, (G.rotateEdges u v {w}).degree y ≤ t - 1 := fun y ↦ by
  classical
  let G' := G.rotateEdges u v {w}
  rw [← card_neighborFinset_eq_degree]
  by_cases hyu : y = u
  · subst hyu
    have hv_deg : 1 ≤ G.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
    have ht2 : 2 ≤ t := by have := hdeg v; omega
    have hsub : G'.neighborFinset y ⊆ insert w (G.neighborFinset y) := fun z hz ↦ by
      rw [mem_neighborFinset] at hz
      rcases (rotateEdges_singleton_adj_iff hvw hwu hnuw).mp hz with
        ⟨hg, _⟩ | ⟨_, rfl⟩ | ⟨_, hyw⟩
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset y z).mpr hg)
      · exact Finset.mem_insert_self _ _
      · exact absurd hyw.symm hwu
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by
      rw [card_neighborFinset_eq_degree]; omega))
  · by_cases hyw : y = w
    · subst hyw
      have hsub : G'.neighborFinset y ⊆ insert u ((G.neighborFinset y).erase v) := fun z hz ↦ by
        rw [mem_neighborFinset] at hz
        rcases (rotateEdges_singleton_adj_iff hvw hwu hnuw).mp hz with
          ⟨hg, hnd⟩ | ⟨hyu', _⟩ | ⟨rfl, _⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h ↦ hnd (Or.inr ⟨h, rfl⟩), (G.mem_neighborFinset y z).mpr hg⟩)
        · exact absurd hyu' hwu
        · exact Finset.mem_insert_self _ _
      have hv_mem : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).mpr hvw.symm
      have hcard_er : (insert u ((G.neighborFinset y).erase v)).card ≤ G.degree y := by
        have hpos : 1 ≤ G.degree y := by
          rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
        have := Finset.card_insert_le u ((G.neighborFinset y).erase v)
        rw [Finset.card_erase_of_mem hv_mem, card_neighborFinset_eq_degree] at this
        omega
      exact (Finset.card_le_card hsub).trans (hcard_er.trans (hdeg y))
    · have hsub : G'.neighborFinset y ⊆ G.neighborFinset y := fun z hz ↦ by
        rw [mem_neighborFinset] at hz ⊢
        rcases (rotateEdges_singleton_adj_iff hvw hwu hnuw).mp hz with
          ⟨hg, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hg
        · exact absurd rfl hyu
        · exact absurd rfl hyw
      exact (Finset.card_le_card hsub).trans
        (by rw [card_neighborFinset_eq_degree]; exact hdeg y)

/-- A connected set `C` avoiding both endpoints `u, w` of the newly added edge in
`G.rotateEdges u v {w}` has external boundary of cardinality strictly less than `t`. -/
lemma ncard_neighborBoundary_lt_of_avoid_added {V : Type*} [Finite V]
    {t : ℕ} {G : SimpleGraph V} (hfree : IsStarMinorFree t G) {u v w : V}
    (hvw : G.Adj v w) (hwu : w ≠ u) (hnuw : ¬ G.Adj u w) {C : Set V}
    (hCne : C.Nonempty) (hCconn : ((G.rotateEdges u v {w}).induce C).Connected)
    (hu_not : u ∉ C) (hw_not : w ∉ C) :
    (neighborBoundary (G.rotateEdges u v {w}) C).ncard < t := by
  let G' := G.rotateEdges u v {w}
  have hadj_imp : ∀ {x y : V}, x ∈ C → G'.Adj x y → G.Adj x y := fun {x y} hx hxy ↦ by
    rcases (rotateEdges_singleton_adj_iff hvw hwu hnuw).mp hxy with ⟨hg, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hg
    · exact absurd hx hu_not
    · exact absurd hx hw_not
  have hGconn : (G.induce C).Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, hCconn.nonempty⟩
    obtain ⟨p⟩ := hCconn.preconnected a b
    induction p with
    | nil => exact .refl _
    | @cons x y _ hxy _ ih =>
      exact (Adj.reachable (show (G.induce C).Adj x y from hadj_imp x.2 hxy)).trans ih
  have hsub : neighborBoundary G' C ⊆ neighborBoundary G C := by
    intro y hy
    obtain ⟨hyC, x, hxC, hxy⟩ := mem_neighborBoundary_iff.mp hy
    exact mem_neighborBoundary_iff.mpr ⟨hyC, x, hxC, hadj_imp hxC hxy⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
    (hfree.ncard_neighborBoundary_lt hCne hGconn)

/-- Graph obtained from `G` by adding the single undirected edge `{a, b}` (`a ≠ b`). -/
def addSingleEdge {V : Type*} (G : SimpleGraph V) (a b : V) (hab : a ≠ b) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact G.loopless.irrefl x h
    · exact hab h
    · exact hab h.symm⟩

@[simp]
lemma addSingleEdge_adj {V : Type*} {G : SimpleGraph V} {a b : V} {hab : a ≠ b} {x y : V} :
    (addSingleEdge G a b hab).Adj x y ↔ G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
  Iff.rfl

/-- Definitional unfolding lemma for `(addSingleEdge G a b hab).Adj`. -/
lemma addSingleEdge_def {V : Type*} (G : SimpleGraph V) (a b : V) (hab : a ≠ b) :
    (addSingleEdge G a b hab).Adj = fun x y ↦
      G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  funext x y
  exact propext addSingleEdge_adj

/-- Adding a non-edge `{a, b}` strictly increases a simple graph in the subgraph order. -/
lemma lt_addSingleEdge {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hnadj : ¬ G.Adj a b) : G < addSingleEdge G a b hab := by
  refine lt_of_le_of_ne (fun _ _ h ↦ Or.inl h) fun heq ↦ hnadj ?_
  have h1 : (addSingleEdge G a b hab).Adj a b := Or.inr (Or.inl ⟨rfl, rfl⟩)
  rwa [← heq] at h1

/-- Contradiction from a strictly larger spectral radius on `G'` that embeds injectively into
`subdividedCompleteGraph t n`. -/
lemma false_of_lt_hom_subdividedCompleteGraph {V : Type*} [Fintype V] {t n : ℕ}
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] (ht : 3 ≤ t) (hn : t + 1 ≤ n)
    (hcard : Fintype.card V = n)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    (hlt : G.signlessLapSpectralRadius < G'.signlessLapSpectralRadius)
    (hhom : G' →g subdividedCompleteGraph t n) (hinj : Function.Injective hhom) : False := by
  have hle1 := hhom.signlessLapSpectralRadius_le_of_injective hinj
  have hle2 := subdividedCompleteGraph_signlessLapSpectralRadius_le ht hn hcard hmax
  linarith

end SharedHelpers

end Papers.arxiv_2202_09569
