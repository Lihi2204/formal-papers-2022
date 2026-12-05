module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Bahman Gharesifard,
   Andrea Bertozzi, Stanley Osher, "Neural ODE Control for Trajectory Approximation of
   Continuity Equation", arXiv:2205.09241 (v1), https://arxiv.org/abs/2205.09241. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09241.Defs

/-!
# Partition Cells and Piecewise-Constant Gluing on `[0, T]`

This module provides partition-cell indexing (`partitionCell`), explicit piecewise assembly over
strictly increasing partitions (`piecewiseFromPartition`), joint space-time measurability
(`measurable_uncurry_piecewiseFromPartition`), and inductive concatenation of piecewise-constant
schedules (`isPiecewiseConstantOn_concat`) for Elamvazhuthi, Gharesifard, Bertozzi, and Osher
(`arXiv:2205.09241v1`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2205_09241

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The `k`-th subinterval `[t_k, t_{k+1})` (or `[t_{K-1}, t_K]` for `k = K - 1`) of a
strictly increasing partition `tk : Fin (K + 1) → ℝ`. -/
def partitionCell {K : ℕ} (tk : Fin (K + 1) → ℝ) (k : Fin K) : Set ℝ :=
  if k.1 + 1 < K then Ico (tk k.castSucc) (tk k.succ) else Icc (tk k.castSucc) (tk k.succ)

theorem partitionCell_def {K : ℕ} (tk : Fin (K + 1) → ℝ) (k : Fin K) :
    partitionCell tk k =
      if k.1 + 1 < K then Ico (tk k.castSucc) (tk k.succ) else Icc (tk k.castSucc) (tk k.succ) :=
  rfl

theorem mem_partitionCell_iff_Ico {K : ℕ} (tk : Fin (K + 1) → ℝ) {k : Fin K}
    (hk : k.1 + 1 < K) (t : ℝ) :
    t ∈ partitionCell tk k ↔ t ∈ Ico (tk k.castSucc) (tk k.succ) := by
  rw [partitionCell_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

theorem mem_partitionCell_iff_Icc {K : ℕ} (tk : Fin (K + 1) → ℝ) {k : Fin K}
    (hk : ¬ (k.1 + 1 < K)) (t : ℝ) :
    t ∈ partitionCell tk k ↔ t ∈ Icc (tk k.castSucc) (tk k.succ) := by
  rw [partitionCell_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

theorem Ico_subset_partitionCell {K : ℕ} (tk : Fin (K + 1) → ℝ) (k : Fin K) :
    Ico (tk k.castSucc) (tk k.succ) ⊆ partitionCell tk k := by
  intro t ht
  rw [partitionCell_def]
  split_ifs
  · exact ht
  · exact Ico_subset_Icc_self ht

theorem partitionCell_subset_Icc_pair {K : ℕ} (tk : Fin (K + 1) → ℝ) (k : Fin K) :
    partitionCell tk k ⊆ Icc (tk k.castSucc) (tk k.succ) := by
  intro t ht
  rw [partitionCell_def] at ht
  split_ifs at ht
  · exact Ico_subset_Icc_self ht
  · exact ht

private lemma measurableSet_partitionCell {K : ℕ} (tk : Fin (K + 1) → ℝ) (k : Fin K) :
    MeasurableSet (partitionCell tk k) := by
  unfold partitionCell
  split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

lemma left_mem_partitionCell {K : ℕ} {tk : Fin (K + 1) → ℝ} (hmono : StrictMono tk)
    (k : Fin K) : tk k.castSucc ∈ partitionCell tk k := by
  have hlt : tk k.castSucc < tk k.succ := hmono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1))
  unfold partitionCell
  split_ifs
  · exact left_mem_Ico.2 hlt
  · exact left_mem_Icc.2 hlt.le

lemma partitionCell_subset_Icc {K : ℕ} {tk : Fin (K + 1) → ℝ} {T : ℝ}
    (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T) (hmono : StrictMono tk) (k : Fin K) :
    partitionCell tk k ⊆ Icc (0 : ℝ) T := by
  intro t ht
  have h0 : 0 ≤ tk k.castSucc := htk0 ▸ hmono.monotone (Fin.zero_le _)
  have hT_le : tk k.succ ≤ T := htkT ▸ hmono.monotone (Fin.le_last _)
  unfold partitionCell at ht
  split_ifs at ht
  · exact ⟨h0.trans ht.1, ht.2.le.trans hT_le⟩
  · exact ⟨h0.trans ht.1, ht.2.trans hT_le⟩

private lemma partitionCell_pairwiseDisjoint {K : ℕ} {tk : Fin (K + 1) → ℝ}
    (hmono : StrictMono tk) : Pairwise (Disjoint on partitionCell tk) := by
  intro j k hjk
  change Disjoint (partitionCell tk j) (partitionCell tk k)
  rw [Set.disjoint_left]
  intro t htj htk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hj_lt : j.1 + 1 < K := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) k.2
    unfold partitionCell at htj htk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj_lt h)] at htj
    have hsucc_le : tk j.succ ≤ tk k.castSucc := hmono.monotone (Fin.succ_le_castSucc_iff.2 hlt)
    split_ifs at htk <;> linarith [htj.2, htk.1]
  · have hk_lt : k.1 + 1 < K := lt_of_le_of_lt (Nat.succ_le_of_lt hgt) j.2
    unfold partitionCell at htj htk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)] at htk
    have hsucc_le : tk k.succ ≤ tk j.castSucc := hmono.monotone (Fin.succ_le_castSucc_iff.2 hgt)
    split_ifs at htj <;> linarith [htk.2, htj.1]

lemma exists_mem_partitionCell_of_mem_Icc {K : ℕ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ k : Fin K, t ∈ partitionCell tk k := by
  let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ tk k.castSucc ≤ t
  have h0_mem : (⟨0, hK⟩ : Fin K) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : (⟨0, hK⟩ : Fin K).castSucc = 0 := rfl
    rw [h0, htk0]; exact ht.1
  let k := S.max' ⟨⟨0, hK⟩, h0_mem⟩
  have hk_le : tk k.castSucc ≤ t := (Finset.mem_filter.1 (Finset.max'_mem S _)).2
  refine ⟨k, ?_⟩
  unfold partitionCell
  split_ifs with hk1
  · refine ⟨hk_le, ?_⟩
    by_contra hnot
    push Not at hnot
    have hk1_mem : (⟨k.1 + 1, hk1⟩ : Fin K) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hnot
    have hle := Finset.le_max' S ⟨k.1 + 1, hk1⟩ hk1_mem
    exact Nat.not_succ_le_self k.1 (Fin.le_iff_val_le_val.1 hle)
  · refine ⟨hk_le, ?_⟩
    have hlast : k.succ = Fin.last K := by ext; simp; omega
    rw [hlast, htkT]; exact ht.2

/-- Piecewise function assembled from pieces `pieces : Fin K → α` over a partition `tk`. -/
noncomputable def piecewiseFromPartition {α : Type*} {K : ℕ} (hK : 0 < K)
    (tk : Fin (K + 1) → ℝ) (pieces : Fin K → α) (t : ℝ) : α :=
  by
    classical
    exact
      if h : ∃ k : Fin K, t ∈ partitionCell tk k then pieces (Classical.choose h)
      else pieces ⟨0, hK⟩

lemma piecewiseFromPartition_eq_of_mem {α : Type*} {K : ℕ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} (hmono : StrictMono tk) (pieces : Fin K → α)
    {k : Fin K} {t : ℝ} (ht : t ∈ partitionCell tk k) :
    piecewiseFromPartition hK tk pieces t = pieces k := by
  classical
  dsimp only [piecewiseFromPartition]
  split_ifs with h
  · congr 1
    by_contra hne
    exact Set.disjoint_left.1 (partitionCell_pairwiseDisjoint hmono hne)
      (Classical.choose_spec h) ht
  · exact absurd ⟨k, ht⟩ h

lemma piecewiseFromPartition_eq_default_of_not_exists {α : Type*} {K : ℕ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} (pieces : Fin K → α) {t : ℝ}
    (ht : ¬ ∃ k : Fin K, t ∈ partitionCell tk k) :
    piecewiseFromPartition hK tk pieces t = pieces ⟨0, hK⟩ := by
  classical
  dsimp only [piecewiseFromPartition]
  exact dite_eq_right_iff.mpr (fun h ↦ absurd h ht)

lemma isPiecewiseConstantOn_piecewiseFromPartition {α : Type*} {K : ℕ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk) (pieces : Fin K → α) :
    IsPiecewiseConstantOn (piecewiseFromPartition hK tk pieces) T := by
  refine ⟨K, tk, pieces, hK, htk0, htkT, hmono, fun k s ↦ ⟨fun hk hs ↦ ?_, fun hk hs ↦ ?_⟩⟩
  · refine piecewiseFromPartition_eq_of_mem hK hmono pieces ?_
    unfold partitionCell; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]; exact hs
  · refine piecewiseFromPartition_eq_of_mem hK hmono pieces ?_
    unfold partitionCell; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; exact hs

lemma measurable_uncurry_piecewiseFromPartition {d K : ℕ} (hK : 0 < K)
    {tk : Fin (K + 1) → ℝ} {T : ℝ} (htk0 : tk 0 = 0) (htkT : tk (Fin.last K) = T)
    (hmono : StrictMono tk)
    {pieces : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcont : ∀ k : Fin K, Continuous (pieces k)) :
    Measurable (uncurry (piecewiseFromPartition hK tk pieces)) := by
  classical
  have heq : uncurry (piecewiseFromPartition hK tk pieces) = fun p : ℝ × Vec d ↦
      (∑ k : Fin K, (partitionCell tk k ×ˢ (univ : Set (Vec d))).indicator
        (fun q : ℝ × Vec d ↦ pieces k q.2) p) +
      ((Icc (0 : ℝ) T)ᶜ ×ˢ (univ : Set (Vec d))).indicator
        (fun q : ℝ × Vec d ↦ pieces ⟨0, hK⟩ q.2) p := by
    ext ⟨t, x⟩
    dsimp only [uncurry]
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · obtain ⟨k₀, hk₀⟩ := exists_mem_partitionCell_of_mem_Icc hK htk0 htkT ht
      rw [piecewiseFromPartition_eq_of_mem hK hmono pieces hk₀]
      have hout : ((Icc (0 : ℝ) T)ᶜ ×ˢ (univ : Set (Vec d))).indicator
          (fun q : ℝ × Vec d ↦ pieces ⟨0, hK⟩ q.2) (t, x) = 0 :=
        indicator_of_notMem
          (fun (h : (t, x) ∈ (Icc (0 : ℝ) T)ᶜ ×ˢ (univ : Set (Vec d))) ↦ h.1 ht)
          (fun q : ℝ × Vec d ↦ pieces ⟨0, hK⟩ q.2)
      rw [hout, add_zero, Finset.sum_eq_single k₀]
      · have hmem₀ : (t, x) ∈ partitionCell tk k₀ ×ˢ (univ : Set (Vec d)) := ⟨hk₀, mem_univ x⟩
        have h_ind : (partitionCell tk k₀ ×ˢ (univ : Set (Vec d))).indicator
            (fun q : ℝ × Vec d ↦ pieces k₀ q.2) (t, x) = pieces k₀ x :=
          indicator_of_mem hmem₀ (fun q : ℝ × Vec d ↦ pieces k₀ q.2)
        rw [h_ind]
      · intro k _ hkne
        refine indicator_of_notMem
          (fun (h : (t, x) ∈ partitionCell tk k ×ˢ (univ : Set (Vec d))) ↦ ?_)
          (fun q : ℝ × Vec d ↦ pieces k q.2)
        exact Set.disjoint_left.1 (partitionCell_pairwiseDisjoint hmono hkne) h.1 hk₀
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    · have hex_not : ¬ ∃ k : Fin K, t ∈ partitionCell tk k := by
        rintro ⟨k, hk⟩
        exact ht (partitionCell_subset_Icc htk0 htkT hmono k hk)
      rw [piecewiseFromPartition_eq_default_of_not_exists hK pieces hex_not]
      have hsum0 : (∑ k : Fin K, (partitionCell tk k ×ˢ (univ : Set (Vec d))).indicator
          (fun q : ℝ × Vec d ↦ pieces k q.2) (t, x)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦
          indicator_of_notMem
            (fun (h : (t, x) ∈ partitionCell tk k ×ˢ (univ : Set (Vec d))) ↦ hex_not ⟨k, h.1⟩)
            (fun q : ℝ × Vec d ↦ pieces k q.2)
      have hmem_out : (t, x) ∈ (Icc (0 : ℝ) T)ᶜ ×ˢ (univ : Set (Vec d)) := ⟨ht, mem_univ x⟩
      rw [hsum0, zero_add, indicator_of_mem hmem_out]
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).add ?_
  · exact ((hcont k).comp continuous_snd).measurable.indicator
      ((measurableSet_partitionCell tk k).prod MeasurableSet.univ)
  · exact ((hcont ⟨0, hK⟩).comp continuous_snd).measurable.indicator
      (measurableSet_Icc.compl.prod MeasurableSet.univ)

private lemma isPiecewiseConstantOn_glue2 {α : Type*} {T₁ T₂ T : ℝ}
    (hsum : T₁ + T₂ = T)
    {u₁ u₂ u : ℝ → α} (hu₁ : IsPiecewiseConstantOn u₁ T₁) (hu₂ : IsPiecewiseConstantOn u₂ T₂)
    (heq₁ : ∀ t ∈ Ico (0 : ℝ) T₁, u t = u₁ t)
    (heq₂ : ∀ t ∈ Icc T₁ T, u t = u₂ (t - T₁)) :
    IsPiecewiseConstantOn u T := by
  obtain ⟨M₁, a, c₁, hM₁, ha0, haT₁, hmono₁, hp₁⟩ := hu₁
  obtain ⟨M₂, b, c₂, hM₂, hb0, hbT₂, hmono₂, hp₂⟩ := hu₂
  let M := M₁ + M₂
  have hM : 0 < M := Nat.add_pos_left hM₁ M₂
  let tg : Fin (M + 1) → ℝ := fun i ↦
    if hi : i.1 ≤ M₁ then a ⟨i.1, Nat.lt_succ_of_le hi⟩
    else T₁ + b ⟨i.1 - M₁, by omega⟩
  let cg : Fin M → α := fun k ↦
    if hk : k.1 < M₁ then c₁ ⟨k.1, hk⟩ else c₂ ⟨k.1 - M₁, by omega⟩
  have htg_ge (k : Fin M) (hkM₁ : ¬ (k.1 < M₁)) :
      tg k.castSucc = T₁ + b ⟨k.1 - M₁, by omega⟩ := by
    dsimp only [tg]
    split_ifs with h
    · have heq : k.1 = M₁ := by simp at h; omega
      have hidx_a : (⟨k.castSucc.1, Nat.lt_succ_of_le h⟩ : Fin (M₁ + 1)) = Fin.last M₁ := by
        ext; simp [heq]
      have hidx_b : (⟨k.1 - M₁, by omega⟩ : Fin (M₂ + 1)) = 0 := by ext; simp [heq]
      rw [hidx_a, haT₁, hidx_b, hb0, add_zero]
    · rfl
  have htg_succ_ge (k : Fin M) (hkM₁ : ¬ (k.1 < M₁)) :
      tg k.succ = T₁ + b ⟨k.1 + 1 - M₁, by omega⟩ := by
    dsimp only [tg]
    split_ifs with h
    · simp at h; omega
    · rfl
  refine ⟨M, tg, cg, hM, ?_, ?_, ?_, fun k s ↦ ⟨fun hk hs ↦ ?_, fun hk hs ↦ ?_⟩⟩
  · simp [tg, ha0]
  · have hnot : ¬ (M ≤ M₁) := by omega
    have hidx : (⟨M - M₁, by omega⟩ : Fin (M₂ + 1)) = Fin.last M₂ := by ext; simp [M]
    simp [tg, hnot, hidx, hbT₂, hsum]
  · intro i j hij
    dsimp only [tg]
    split_ifs with hi hj hj
    · exact hmono₁ (Fin.mk_lt_mk.2 hij)
    · have ha_le : a ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ T₁ :=
        haT₁ ▸ hmono₁.monotone (Fin.le_last _)
      have hsub_pos : 0 < j.1 - M₁ := by omega
      have hb_pos : 0 < b ⟨j.1 - M₁, by omega⟩ :=
        hb0 ▸ hmono₂ (Fin.mk_lt_mk.2 hsub_pos)
      linarith
    · omega
    · have hsub_lt : i.1 - M₁ < j.1 - M₁ := by omega
      have hlt_b : b ⟨i.1 - M₁, by omega⟩ < b ⟨j.1 - M₁, by omega⟩ :=
        hmono₂ (Fin.mk_lt_mk.2 hsub_lt)
      linarith
  · by_cases hkM₁ : k.1 < M₁
    · have hk_le : k.castSucc.1 ≤ M₁ := by simp; omega
      have hk1_le : k.succ.1 ≤ M₁ := by simp; omega
      have htg0 : tg k.castSucc = a ⟨k.1, Nat.lt_succ_of_le hk_le⟩ := by
        dsimp only [tg]; split_ifs; rfl
      have htg1 : tg k.succ = a ⟨k.1 + 1, Nat.lt_succ_of_le hk1_le⟩ := by
        dsimp only [tg]; split_ifs; rfl
      rw [htg0, htg1] at hs
      have ha_nn : 0 ≤ a ⟨k.1, Nat.lt_succ_of_le hk_le⟩ := ha0 ▸ hmono₁.monotone (Fin.zero_le _)
      have ha_le : a ⟨k.1 + 1, Nat.lt_succ_of_le hk1_le⟩ ≤ T₁ :=
        haT₁ ▸ hmono₁.monotone (Fin.le_last _)
      have hs0 : 0 ≤ s := ha_nn.trans hs.1
      have hsT₁ : s < T₁ := lt_of_lt_of_le hs.2 ha_le
      rw [heq₁ s ⟨hs0, hsT₁⟩]
      dsimp only [cg]
      split_ifs
      by_cases hlast₁ : k.1 + 1 < M₁
      · exact (hp₁ ⟨k.1, hkM₁⟩ s).1 hlast₁ hs
      · have heq_last : k.1 + 1 = M₁ := by omega
        exact (hp₁ ⟨k.1, hkM₁⟩ s).2 heq_last ⟨hs.1, hs.2.le⟩
    · rw [htg_ge k hkM₁, htg_succ_ge k hkM₁] at hs
      have hb_nn : 0 ≤ b ⟨k.1 - M₁, by omega⟩ := hb0 ▸ hmono₂.monotone (Fin.zero_le _)
      have hb_le : b ⟨k.1 + 1 - M₁, by omega⟩ ≤ T₂ := hbT₂ ▸ hmono₂.monotone (Fin.le_last _)
      have hs_mem : s ∈ Icc T₁ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [heq₂ s hs_mem]
      dsimp only [cg]
      split_ifs
      have hidx_eq :
          (⟨k.1 + 1 - M₁, by omega⟩ : Fin (M₂ + 1)) = (⟨k.1 - M₁, by omega⟩ : Fin M₂).succ := by
        ext; simp; omega
      rw [hidx_eq] at hs
      have hs_sub : s - T₁ ∈ Ico (b (⟨k.1 - M₁, by omega⟩ : Fin M₂).castSucc)
          (b (⟨k.1 - M₁, by omega⟩ : Fin M₂).succ) :=
        ⟨by dsimp [Fin.castSucc]; linarith [hs.1], by linarith [hs.2]⟩
      have hlt₂ : (⟨k.1 - M₁, by omega⟩ : Fin M₂).1 + 1 < M₂ := by simp; omega
      exact (hp₂ ⟨k.1 - M₁, by omega⟩ (s - T₁)).1 hlt₂ hs_sub
  · have hkM₁ : ¬ (k.1 < M₁) := by omega
    rw [htg_ge k hkM₁, htg_succ_ge k hkM₁] at hs
    have hb_nn : 0 ≤ b ⟨k.1 - M₁, by omega⟩ := hb0 ▸ hmono₂.monotone (Fin.zero_le _)
    have hb_le : b ⟨k.1 + 1 - M₁, by omega⟩ ≤ T₂ := hbT₂ ▸ hmono₂.monotone (Fin.le_last _)
    have hs_mem : s ∈ Icc T₁ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [heq₂ s hs_mem]
    dsimp only [cg]
    split_ifs
    have hidx_eq :
        (⟨k.1 + 1 - M₁, by omega⟩ : Fin (M₂ + 1)) = (⟨k.1 - M₁, by omega⟩ : Fin M₂).succ := by
      ext; simp; omega
    rw [hidx_eq] at hs
    have hs_sub : s - T₁ ∈ Icc (b (⟨k.1 - M₁, by omega⟩ : Fin M₂).castSucc)
        (b (⟨k.1 - M₁, by omega⟩ : Fin M₂).succ) :=
      ⟨by dsimp [Fin.castSucc]; linarith [hs.1], by linarith [hs.2]⟩
    have heq₂_last : (⟨k.1 - M₁, by omega⟩ : Fin M₂).1 + 1 = M₂ := by simp; omega
    exact (hp₂ ⟨k.1 - M₁, by omega⟩ (s - T₁)).2 heq₂_last hs_sub

lemma isPiecewiseConstantOn_concat {α : Type*} :
    ∀ {K : ℕ} (hK : 0 < K) {tk : Fin (K + 1) → ℝ} {T : ℝ},
      tk 0 = 0 → tk (Fin.last K) = T → StrictMono tk →
      ∀ (u_k : Fin K → ℝ → α),
        (∀ k : Fin K, IsPiecewiseConstantOn (u_k k) (tk k.succ - tk k.castSucc)) →
        IsPiecewiseConstantOn
          (fun t ↦ piecewiseFromPartition hK tk (fun k s ↦ u_k k (s - tk k.castSucc)) t t) T := by
  intro K
  induction K with
  | zero => intro hK; exact absurd hK (Nat.lt_irrefl 0)
  | succ K ih =>
    cases K with
    | zero =>
      intro _ tk T htk0 htkT hmono u_k hu_k
      have hΔ : tk (0 : Fin 1).succ - tk (0 : Fin 1).castSucc = T := by
        have h0 : (0 : Fin 1).castSucc = 0 := rfl
        have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
        rw [h0, h1, htk0, htkT, sub_zero]
      have hu0 : IsPiecewiseConstantOn (u_k 0) T := hΔ ▸ hu_k 0
      obtain ⟨M, s, c, hM, hs0, hsT, hsmono, hpieces⟩ := hu0
      refine ⟨M, s, c, hM, hs0, hsT, hsmono, fun j t ↦ ?_⟩
      refine ⟨fun hj ht ↦ ?_, fun hj ht ↦ ?_⟩
      · have ht_Icc : t ∈ Icc (0 : ℝ) T :=
          ⟨(hs0 ▸ hsmono.monotone (Fin.zero_le j.castSucc)).trans ht.1,
           ht.2.le.trans (hsT ▸ hsmono.monotone (Fin.le_last j.succ))⟩
        have ht_cell : t ∈ partitionCell tk 0 := by
          unfold partitionCell; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          have h0 : (0 : Fin 1).castSucc = 0 := rfl
          have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
          rw [h0, h1, htk0, htkT]; exact ht_Icc
        dsimp only
        rw [piecewiseFromPartition_eq_of_mem (Nat.zero_lt_one) hmono _ ht_cell]
        have h0 : (0 : Fin 1).castSucc = 0 := rfl
        rw [h0, htk0, sub_zero]
        exact (hpieces j t).1 hj ht
      · have ht_Icc : t ∈ Icc (0 : ℝ) T :=
          ⟨(hs0 ▸ hsmono.monotone (Fin.zero_le j.castSucc)).trans ht.1,
           ht.2.trans (hsT ▸ hsmono.monotone (Fin.le_last j.succ))⟩
        have ht_cell : t ∈ partitionCell tk 0 := by
          unfold partitionCell; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          have h0 : (0 : Fin 1).castSucc = 0 := rfl
          have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
          rw [h0, h1, htk0, htkT]; exact ht_Icc
        dsimp only
        rw [piecewiseFromPartition_eq_of_mem (Nat.zero_lt_one) hmono _ ht_cell]
        have h0 : (0 : Fin 1).castSucc = 0 := rfl
        rw [h0, htk0, sub_zero]
        exact (hpieces j t).2 hj ht
    | succ K =>
      intro _ tk T htk0 htkT hmono u_k hu_k
      let K' := K + 1
      have hK' : 0 < K' := Nat.succ_pos K
      let tk' : Fin (K' + 1) → ℝ := fun i ↦ tk i.castSucc
      let T₁ : ℝ := tk (Fin.last K').castSucc
      let T₂ : ℝ := T - T₁
      have hmono' : StrictMono tk' := fun i j hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.2 hij)
      let u₁ : ℝ → α :=
        fun t ↦ piecewiseFromPartition hK' tk' (fun k s ↦ u_k k.castSucc (s - tk' k.castSucc)) t t
      have hu₁ : IsPiecewiseConstantOn u₁ T₁ :=
        ih hK' (by simp [tk', htk0]) rfl hmono'
          (fun k ↦ u_k k.castSucc) (fun k ↦ hu_k k.castSucc)
      have hΔ_last : tk (Fin.last K').succ - tk (Fin.last K').castSucc = T₂ := by
        have hlast : (Fin.last K').succ = Fin.last (K + 2) := by ext; simp [K']
        rw [hlast, htkT]
      have hu₂ : IsPiecewiseConstantOn (u_k (Fin.last K')) T₂ :=
        hΔ_last ▸ hu_k (Fin.last K')
      refine isPiecewiseConstantOn_glue2 (add_sub_cancel T₁ T) hu₁ hu₂ ?_ ?_
      · intro t ht
        obtain ⟨k, hk⟩ := exists_mem_partitionCell_of_mem_Icc hK' (tk := tk') (T := T₁)
          (by simp [tk', htk0]) rfl ⟨ht.1, ht.2.le⟩
        have hk_lt : k.castSucc.1 + 1 < K + 2 := by
          have hk2 := k.2
          simp only [Fin.val_castSucc, K'] at hk2 ⊢
          omega
        have hk_full : t ∈ partitionCell tk k.castSucc := by
          unfold partitionCell at hk ⊢
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)]
          split_ifs at hk with hk1
          · exact hk
          · have hlast : k.succ = Fin.last K' := by ext; simp; omega
            have hT1_eq : tk k.castSucc.succ = T₁ := by
              change tk k.castSucc.succ = tk (Fin.last K').castSucc
              rw [← Fin.castSucc_succ, hlast]
            exact ⟨hk.1, lt_of_le_of_ne hk.2 (hT1_eq ▸ ht.2.ne)⟩
        dsimp only [u₁]
        rw [piecewiseFromPartition_eq_of_mem (Nat.succ_pos (K + 1)) hmono _ hk_full,
          piecewiseFromPartition_eq_of_mem hK' hmono' _ hk]
      · intro t ht
        have ht_full : t ∈ partitionCell tk (Fin.last K') := by
          unfold partitionCell
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [K']))]
          have hlast : (Fin.last K').succ = Fin.last (K + 2) := by ext; simp [K']
          rw [hlast, htkT]; exact ht
        rw [piecewiseFromPartition_eq_of_mem (Nat.succ_pos (K + 1)) hmono _ ht_full]

end Papers.arxiv_2205_09241
