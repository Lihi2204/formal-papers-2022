module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_02446.BellmanForest

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Bellman Forest Partition Cover and Explicit Four-Root Example

This module proves that for any Bellman forest `\mathcal{T}_{(H, L)}` associated with
`(H, L) \in \Lambda^\delta(k)` (`1/2 < \delta`), the vertex intervals `\mathcal{V}_{(H, L)}`
are pairwise disjoint and cover `\{x \ge 0 \mid H(x) > 1/2\}` up to Lebesgue measure zero,
establishes exact partition equality for `bellmanForest`, and verifies the explicit four-root
step-function pair in `\Lambda^{7/10}(36)` for Stanisław Cichomski and Adam Osękowski,
*"Contradictory predictions with multiple agents"* (`arXiv:2211.02446v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».BellmanForest.pairwiseDisjoint_subtype`,
  `BellmanForest.L_const_on_vertex`, `BellmanForest.volume_real_iUnion_levels`: vertex
  disjointness, constancy of `L` on vertices, and summability of filtered level measures.
- `Papers.«arxiv-2211.02446».BellmanForest.volume_symmDiff_eq_zero`, `prop_forest_disjoint_union`:
  measure-zero symmetric difference and exact partition equality for `bellmanForest`.
- `Papers.«arxiv-2211.02446».exampleH`, `exampleL`, `example_mem_lambdaDelta`,
  `exampleBellmanForest`, `example_root_region_eq`, `example_measure_constraint`: explicit
  four-root example in `\Lambda^{7/10}(36)`.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`):
  - Section 3, Example 3.1 (`\label{graph}`, `\eqref{constraint}`, `\label{graph2}`): `exampleH`,
    `exampleL`, `example_mem_lambdaDelta`, `exampleBellmanForest`, `example_root_region_eq`,
    `exampleBellmanForest_biUnion_level_zero`, `example_measure_constraint`.
  - Section 3, Proposition 3.1 (`\eqref{ind2}`, `\eqref{4.Vhl}`, `\eqref{4.(H,L)}`,
    `\eqref{4.U}`): `BellmanForest.pairwiseDisjoint_subtype`,
    `BellmanForest.volume_symmDiff_eq_zero`, `prop_forest_disjoint_union`.
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Grid Step-Function Construction -/

section GridStepFun

private lemma ite_zero_eq {α : Type*} [Zero α] {P : Prop} [Decidable P] (h : ¬ P) (a : α) :
    (if P then a else 0) = 0 := by by_cases hp : P <;> [exact absurd hp h; simp [hp]]

private lemma halfOpenInterval_lo_mem (I : HalfOpenInterval) : I.lo ∈ I.toSet := by
  rw [HalfOpenInterval.toSet_def]; exact Set.left_mem_Ico.mpr I.lt

private lemma disjoint_grid_Ico {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {r₁ r₂ : Fin N} (hne : r₁ ≠ r₂) :
    Disjoint (Set.Ico (t r₁.castSucc) (t r₁.succ)) (Set.Ico (t r₂.castSucc) (t r₂.succ)) := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact (this hne.symm (hne.lt_or_gt.resolve_left hlt)).symm
  exact Set.disjoint_left.mpr fun _ hz1 hz2 ↦ (hz2.1.trans_lt hz1.2).not_ge
    (ht.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt)))

/-- Right-continuous step function taking value `val r` on `[t r, t (r + 1))` and `tail`
outside `\bigcup_r [t r, t (r + 1))`. -/
noncomputable def chainFun {N : ℕ} (t : Fin (N + 1) → ℝ) (val : Fin N → ℝ) (tail z : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : Fin N, z ∈ Set.Ico (t r.castSucc) (t r.succ) then val h.choose else tail

/-- Value of `chainFun` on the `r`-th grid interval `[t r, t (r + 1))`. -/
lemma chainFun_apply_Ico {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (val : Fin N → ℝ) (tail : ℝ) (r : Fin N) {z : ℝ}
    (hz : z ∈ Set.Ico (t r.castSucc) (t r.succ)) : chainFun t val tail z = val r := by
  classical
  rw [chainFun]; split_ifs with h
  · congr 1; by_contra hne; exact Set.disjoint_left.mp (disjoint_grid_Ico ht hne) h.choose_spec hz
  · exact absurd ⟨r, hz⟩ h

/-- Value of `chainFun` on the unbounded tail `[t N, ∞)`. -/
lemma chainFun_apply_tail {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (val : Fin N → ℝ) (tail : ℝ) {z : ℝ} (hz : z ∈ Set.Ici (t (Fin.last N))) :
    chainFun t val tail z = tail := by
  classical
  rw [chainFun]; split_ifs with h
  · exact absurd ((ht.monotone (Fin.le_last h.choose.succ)).trans hz) (not_le.mpr h.choose_spec.2)
  · rfl

/-- Partition of `[0, ∞)` into grid intervals `[t r, t (r + 1))` and the tail `[t N, ∞)`. -/
lemma chainFun_trichotomy {N : ℕ} {t : Fin (N + 1) → ℝ} (_ : StrictMono t)
    (ht0 : t 0 = 0) {z : ℝ} (hz : 0 ≤ z) :
    (∃ r : Fin N, z ∈ Set.Ico (t r.castSucc) (t r.succ)) ∨ z ∈ Set.Ici (t (Fin.last N)) := by
  classical
  by_cases hlast : t (Fin.last N) ≤ z; · exact Or.inr hlast
  push Not at hlast
  have hex : ∃ k : ℕ, ∃ hk : k < N + 1, z < t ⟨k, hk⟩ := ⟨N, Nat.lt_succ_self N, hlast⟩
  let k := Nat.find hex; obtain ⟨hk_lt, hk_z⟩ := Nat.find_spec hex
  have hk_pos : 0 < k := by_contra fun hk0 ↦ by
    push Not at hk0
    have h0 : (⟨k, hk_lt⟩ : Fin (N + 1)) = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk0)
    rw [h0, ht0] at hk_z; exact hk_z.not_ge hz
  let r : Fin N := ⟨k - 1, by omega⟩
  refine Or.inl ⟨r, by_contra fun hgt ↦ ?_,
    (Fin.ext (Nat.sub_add_cancel hk_pos) : r.succ = ⟨k, hk_lt⟩) ▸ hk_z⟩
  push Not at hgt; exact Nat.find_min hex (Nat.sub_lt hk_pos one_pos) ⟨by omega, hgt⟩

/-- Every `chainFun` on a strictly increasing grid starting at `0` is a right-continuous step
function. -/
lemma isRightContStepFun_chainFun {N : ℕ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (val : Fin N → ℝ) (tail : ℝ) :
    IsRightContStepFun (chainFun t val tail) :=
  ⟨N, t, ht, ht0, fun r ↦ ⟨val r, fun _ hz ↦ chainFun_apply_Ico ht val tail r hz⟩,
    ⟨tail, fun _ hz ↦ chainFun_apply_tail ht val tail hz⟩⟩

/-- Explicit representation and Lebesgue measure of `{z ≥ 0 | P (chainFun t val tail z)}` when
`¬ P tail`. -/
lemma chainFun_setOf_pred {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (val : Fin N → ℝ) (tail : ℝ) (P : ℝ → Prop) [DecidablePred P]
    (hP_tail : ¬ P tail) :
    {z : ℝ | 0 ≤ z ∧ P (chainFun t val tail z)} =
      ⋃ r ∈ Finset.univ.filter (fun r : Fin N ↦ P (val r)), Set.Ico (t r.castSucc) (t r.succ) ∧
    volume.real {z : ℝ | 0 ≤ z ∧ P (chainFun t val tail z)} =
      ∑ r : Fin N, if P (val r) then t r.succ - t r.castSucc else 0 := by
  have hset : {z : ℝ | 0 ≤ z ∧ P (chainFun t val tail z)} =
      ⋃ r ∈ Finset.univ.filter (fun r : Fin N ↦ P (val r)), Set.Ico (t r.castSucc) (t r.succ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hz0, hzP⟩ ↦ ?_, fun ⟨r, hPr, hzr⟩ ↦ ?_⟩
    · rcases chainFun_trichotomy ht ht0 hz0 with ⟨r, hzr⟩ | htail
      · rw [chainFun_apply_Ico ht val tail r hzr] at hzP; exact ⟨r, hzP, hzr⟩
      · rw [chainFun_apply_tail ht val tail htail] at hzP; exact absurd hzP hP_tail
    · rw [chainFun_apply_Ico ht val tail r hzr]
      exact ⟨(ht0 ▸ ht.monotone (Fin.zero_le r.castSucc)).trans hzr.1, hPr⟩
  refine ⟨hset, ?_⟩
  rw [hset, measureReal_def,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_grid_Ico ht hne)
      (fun _ _ ↦ measurableSet_Ico)]
  simp_rw [Real.volume_Ico, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  have hterm : ∀ r : Fin N,
      (ENNReal.ofReal (t r.succ - t r.castSucc)).toReal = t r.succ - t r.castSucc := fun r ↦
    ENNReal.toReal_ofReal (sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ r)))
  simp_rw [hterm, Finset.sum_filter]

/-- Real Lebesgue measure `volume.real` of the unbounded tail level `{z ≥ 0 | chainFun ... = tail}`
vanishes because its `ℝ≥0∞` measure is `⊤`. -/
lemma volume_real_chainFun_tail {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (val : Fin N → ℝ) (tail : ℝ) :
    volume.real {z : ℝ | 0 ≤ z ∧ chainFun t val tail z = tail} = 0 := by
  have hmono : volume (Set.Ici (t (Fin.last N))) ≤
      volume {z : ℝ | 0 ≤ z ∧ chainFun t val tail z = tail} :=
    measure_mono fun z hz ↦ ⟨(ht0 ▸ ht.monotone (Fin.zero_le (Fin.last N))).trans hz,
      chainFun_apply_tail ht val tail hz⟩
  rw [Real.volume_Ici, top_le_iff] at hmono; simp [measureReal_def, hmono]

/-- When `¬ P tail`, the predicate set `{z ≥ 0 | P (chainFun t val tail z)}` has finite
Lebesgue measure. -/
lemma volume_chainFun_setOf_ne_top {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (ht0 : t 0 = 0) (val : Fin N → ℝ) (tail : ℝ) (P : ℝ → Prop) (hP_tail : ¬ P tail) :
    volume {z : ℝ | 0 ≤ z ∧ P (chainFun t val tail z)} ≠ ⊤ := by
  classical
  rw [(chainFun_setOf_pred ht ht0 val tail P hP_tail).1]
  exact (measure_biUnion_lt_top (Finset.univ.filter _).finite_toSet fun _ _ ↦ measure_Ico_lt_top).ne

end GridStepFun

/-! ### Disjointness, Level Summability, and Partition Cover -/

section ForestPartition

/-- The intervals in `F.vertices` are pairwise disjoint subsets of `ℝ`. -/
theorem BellmanForest.pairwiseDisjoint_subtype {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) :
    Pairwise (fun I J : ↥F.vertices ↦ Disjoint I.1.toSet J.1.toSet) :=
  fun I J hIJ ↦ F.pairwiseDisjoint_vertices I.2 J.2 (Subtype.coe_ne_coe.mpr hIJ)

/-- On every vertex interval `J ∈ F.level i`, `L` is constant: `L = 1 / 2` on `level 0`, and
`L = 1 - H P.lo` for a parent `P ∈ F.level n` when `i = n + 1`. -/
lemma BellmanForest.L_const_on_vertex {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (i : ℕ) {J : HalfOpenInterval} (hJ : J ∈ F.level i) :
    (∀ t ∈ J.toSet, L t = L J.lo) ∧ (i = 0 → L J.lo = 1 / 2) ∧
    (∀ n, i = n + 1 → ∃ P ∈ F.level n, J ∈ F.children P ∧ L J.lo = 1 - H P.lo) := by
  cases i with
  | zero =>
      have hsub : J.toSet ⊆ {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x ∧ L x = 1 / 2} :=
        F.biUnion_level_zero ▸ Set.subset_biUnion_of_mem hJ
      have hLlo : L J.lo = 1 / 2 := (hsub (halfOpenInterval_lo_mem J)).2.2
      exact ⟨fun t ht ↦ (hsub ht).2.2.trans hLlo.symm, fun _ ↦ hLlo, fun n h ↦ by omega⟩
  | succ n =>
      rw [F.level_succ, mem_fBiUnion] at hJ
      obtain ⟨P, hP, hJP⟩ := hJ; obtain ⟨x, _, hx_const⟩ := F.const_on_vertex n P hP
      have hx_eq : x = H P.lo := (hx_const P.lo (halfOpenInterval_lo_mem P)).symm
      obtain ⟨hsub, _⟩ := F.children_spec n P hP x hx_const
      have hJsub := hsub J hJP
      have hLlo : L J.lo = 1 - H P.lo := hx_eq ▸ (hJsub (halfOpenInterval_lo_mem J)).2
      refine ⟨fun t ht ↦ (hJsub ht).2.trans (hx_eq ▸ hLlo.symm), fun h ↦ by omega, fun m hm ↦ ?_⟩
      exact Nat.succ.inj hm ▸ ⟨P, hP, hJP, hLlo⟩

/-- Every vertex interval of `F` is contained in `{x ≥ 0 | 1 / 2 < H x}` when `1 / 2 < δ`. -/
lemma BellmanForest.biUnion_vertices_subset {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (hδ : 1 / 2 < δ) :
    (⋃ I ∈ F.vertices, I.toSet) ⊆ {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := by
  intro t ht
  simp only [BellmanForest.vertices_def, Set.mem_iUnion, Finset.mem_coe, exists_prop] at ht
  obtain ⟨I, ⟨i, hI⟩, htI⟩ := ht; obtain ⟨x, hx_Icc, hx_const⟩ := F.const_on_vertex i I hI
  exact ⟨I.nonneg.trans (HalfOpenInterval.toSet_def I ▸ htI).1,
    by rw [hx_const t htI]; linarith [hx_Icc.1]⟩

private lemma BellmanForest.disjoint_level_intervals {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) {i j : ℕ} (hij : i ≠ j)
    {A B : HalfOpenInterval} (hA : A ∈ F.level i) (hB : B ∈ F.level j) :
    Disjoint A.toSet B.toSet :=
  F.pairwiseDisjoint_vertices (Set.mem_iUnion.mpr ⟨i, hA⟩) (Set.mem_iUnion.mpr ⟨j, hB⟩)
    (fun heq ↦ Finset.disjoint_left.mp (F.disjoint_levels i j hij) hA (heq ▸ hB))

/-- Summability and `volume.real` identity for countable unions of filtered level intervals
with finite total Lebesgue measure. -/
lemma BellmanForest.volume_real_iUnion_levels {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (P : ℕ → HalfOpenInterval → Prop) [∀ n, DecidablePred (P n)]
    (h_ne_top : volume (⋃ n : ℕ, ⋃ I ∈ (F.level n).filter (P n), I.toSet) ≠ ⊤) :
    Summable (fun n : ℕ ↦ ∑ I ∈ (F.level n).filter (P n), I.len) ∧
    volume.real (⋃ n : ℕ, ⋃ I ∈ (F.level n).filter (P n), I.toSet) =
      ∑' n : ℕ, ∑ I ∈ (F.level n).filter (P n), I.len := by
  let s : ℕ → ℝ := fun n ↦ ∑ I ∈ (F.level n).filter (P n), I.len
  have hdisj : Pairwise (fun m n ↦ Disjoint (⋃ I ∈ (F.level m).filter (P m), I.toSet)
      (⋃ I ∈ (F.level n).filter (P n), I.toSet)) := by
    intro m n hmn; rw [Set.disjoint_left]; intro t htm htn
    simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop] at htm htn
    obtain ⟨I, ⟨hI, _⟩, htI⟩ := htm; obtain ⟨J, ⟨hJ, _⟩, htJ⟩ := htn
    exact Set.disjoint_left.mp (F.disjoint_level_intervals hmn hI hJ) htI htJ
  have hvol : volume (⋃ n : ℕ, ⋃ I ∈ (F.level n).filter (P n), I.toSet) =
      ∑' n, ENNReal.ofReal (s n) := by
    rw [measure_iUnion hdisj
      (fun _ ↦ Finset.measurableSet_biUnion _ fun I _ ↦ HalfOpenInterval.measurableSet I)]
    refine tsum_congr fun n ↦
      (volume_biUnion_halfOpenInterval ((F.level n).filter (P n)) (fun I ↦ I)
        (fun A hA B hB hne ↦
          F.pairwiseDisjoint_vertices (Set.mem_iUnion.mpr ⟨n, (Finset.mem_filter.mp hA).1⟩)
            (Set.mem_iUnion.mpr ⟨n, (Finset.mem_filter.mp hB).1⟩) hne)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun I _ ↦ I.len_nonneg)]
  have hsumm : Summable s :=
    (ENNReal.summable_toReal (hvol ▸ h_ne_top)).congr fun n ↦
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun I _ ↦ I.len_nonneg)
  refine ⟨hsumm, ?_⟩
  rw [measureReal_def, hvol, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n ↦ ENNReal.toReal_ofReal (Finset.sum_nonneg fun I _ ↦ I.len_nonneg)

/-- For any Bellman forest `F` of `(H, L) ∈ \Lambda^\delta(k)` (`1 / 2 < δ`), the union of
`F.vertices` equals `{x ≥ 0 | 1 / 2 < H x}` up to a set of Lebesgue measure zero. -/
theorem BellmanForest.volume_symmDiff_eq_zero {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L) :
    volume (symmDiff (⋃ I ∈ F.vertices, I.toSet) {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) = 0 := by
  classical
  let W : Set ℝ := {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}
  let V : Set ℝ := ⋃ I ∈ F.vertices, I.toSet
  rw [symmDiff_of_le (F.biUnion_vertices_subset hδ)]
  let U : Set ℝ := W \ V
  have hW_meas : MeasurableSet W := hHL.1.2.1.measurableSet_setOf (fun y ↦ 1 / 2 < y)
  have hV_eq_iUnion : V = ⋃ i : ℕ, ⋃ I ∈ F.level i, I.toSet := by
    ext t; simp only [V, BellmanForest.vertices_def, Set.mem_iUnion, Finset.mem_coe, exists_prop]
    exact ⟨fun ⟨I, ⟨i, hI⟩, ht⟩ ↦ ⟨i, I, hI, ht⟩, fun ⟨i, I, hI, ht⟩ ↦ ⟨I, ⟨i, hI⟩, ht⟩⟩
  have hV_meas : MeasurableSet V := hV_eq_iUnion ▸
    MeasurableSet.iUnion fun i ↦
      Finset.measurableSet_biUnion _ fun I _ ↦ HalfOpenInterval.measurableSet I
  have hU_meas : MeasurableSet U := hW_meas.diff hV_meas
  have hU_ne_top : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top hHL.1.volume_H_gt_ne_top (measure_mono Set.sdiff_subset)
  by_contra hne0
  have hU_pos : 0 < volume.real U := ENNReal.toReal_pos hne0 hU_ne_top
  have hU_Llt : ∀ t ∈ U, 0 ≤ t ∧ 1 / 2 < H t ∧ L t < 1 / 2 := fun t ⟨⟨ht0, htH⟩, htV⟩ ↦ by
    refine ⟨ht0, htH, ?_⟩
    rcases lt_or_eq_of_le (hHL.1.1 t ht0).2.1 with hlt | heq
    · exact hlt
    · exfalso
      have ht_lvl0 : t ∈ ⋃ I ∈ F.level 0, I.toSet := by
        rw [F.biUnion_level_zero]; exact ⟨ht0, htH, heq⟩
      obtain ⟨I, hI, htI⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht_lvl0
      exact htV (Set.mem_biUnion (Set.mem_iUnion.mpr ⟨0, hI⟩) htI)
  obtain ⟨Y_H, hY_H⟩ := hHL.1.2.1.finite_range_on_Ici
  obtain ⟨Y_L, hY_L⟩ := hHL.1.2.2.1.finite_range_on_Ici
  let Y_all : Finset ℝ := (Y_H ∪ Y_L.image (fun z ↦ 1 - z)).filter (fun y ↦ δ ≤ y ∧ y ≤ 1)
  have hY_Icc : ∀ y ∈ Y_all, y ∈ Set.Icc δ 1 := fun y hy ↦ (Finset.mem_filter.mp hy).2
  have h_level_rel : ∀ y ∈ Set.Icc δ 1,
      ((1 - y) / y) * volume.real ({x : ℝ | 0 ≤ x ∧ H x = y} ∩ U) =
        volume.real ({x : ℝ | 0 ≤ x ∧ L x = 1 - y} ∩ U) := fun y hy ↦ by
    let AH : Set ℝ := {x : ℝ | 0 ≤ x ∧ H x = y}
    let AL : Set ℝ := {x : ℝ | 0 ≤ x ∧ L x = 1 - y}
    have hAH_W : AH ⊆ W := fun t ⟨ht0, htH⟩ ↦ ⟨ht0, by linarith [hy.1]⟩
    have hAL_W : AL ⊆ W := fun t ⟨ht0, htL⟩ ↦ by
      have hmem : t ∈ {x : ℝ | 0 ≤ x ∧ L x < 1 / 2} := ⟨ht0, by linarith [hy.1]⟩
      rw [← hHL.2.2.2] at hmem; exact ⟨ht0, by linarith [hy.2, hmem.2, htL]⟩
    have hAH_V : AH ∩ V = ⋃ n : ℕ, ⋃ I ∈ (F.level n).filter (fun I ↦ H I.lo = y), I.toSet := by
      ext t; simp only [AH, Set.mem_inter_iff, Set.mem_ofPred_eq, hV_eq_iUnion, Set.mem_iUnion,
        Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨⟨_, htH⟩, n, I, hI, htI⟩; obtain ⟨_, _, hconst⟩ := F.const_on_vertex n I hI
        exact ⟨n, I, ⟨hI, (hconst I.lo (halfOpenInterval_lo_mem I)).trans
          ((hconst t htI).symm.trans htH)⟩, htI⟩
      · rintro ⟨n, I, ⟨hI, hHI⟩, htI⟩; obtain ⟨_, _, hconst⟩ := F.const_on_vertex n I hI
        have ht0 : 0 ≤ t := by
          rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at htI; exact I.nonneg.trans htI.1
        have hHt : H t = y :=
          (hconst t htI).trans ((hconst I.lo (halfOpenInterval_lo_mem I)).symm.trans hHI)
        exact ⟨⟨ht0, hHt⟩, n, I, hI, htI⟩
    have hAL_V : AL ∩ V =
        ⋃ n : ℕ, ⋃ J ∈ (F.level n).filter (fun J ↦ L J.lo = 1 - y), J.toSet := by
      ext t; simp only [AL, Set.mem_inter_iff, Set.mem_ofPred_eq, hV_eq_iUnion, Set.mem_iUnion,
        Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨⟨_, htL⟩, n, J, hJ, htJ⟩
        exact ⟨n, J, ⟨hJ, ((F.L_const_on_vertex n hJ).1 t htJ).symm.trans htL⟩, htJ⟩
      · rintro ⟨n, J, ⟨hJ, hLJ⟩, htJ⟩
        have ht0 : 0 ≤ t := by
          rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at htJ; exact J.nonneg.trans htJ.1
        exact ⟨⟨ht0, ((F.L_const_on_vertex n hJ).1 t htJ).trans hLJ⟩, n, J, hJ, htJ⟩
    have h_split : ∀ S : Set ℝ, S ⊆ W →
        volume.real S = volume.real (S ∩ V) + volume.real (S ∩ U) := fun S hSW ↦ by
      have hdiff : S \ V = S ∩ U := by
        ext t; simp only [U, Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hSW h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [← hdiff]
      exact (measureReal_inter_add_sdiff hV_meas
        (ne_top_of_le_ne_top hHL.1.volume_H_gt_ne_top (measure_mono hSW))).symm
    obtain ⟨_, hsum_H⟩ := F.volume_real_iUnion_levels (fun _ I ↦ H I.lo = y)
      (hAH_V ▸ ne_top_of_le_ne_top hHL.1.volume_H_gt_ne_top
        (measure_mono (Set.inter_subset_left.trans hAH_W)))
    obtain ⟨hsumm_L, hsum_L⟩ := F.volume_real_iUnion_levels (fun _ J ↦ L J.lo = 1 - y)
      (hAL_V ▸ ne_top_of_le_ne_top hHL.1.volume_H_gt_ne_top
        (measure_mono (Set.inter_subset_left.trans hAL_W)))
    have hsL_zero : (∑ J ∈ (F.level 0).filter (fun J ↦ L J.lo = 1 - y), J.len) = 0 := by
      rw [Finset.filter_eq_empty_iff.mpr fun J hJ ↦ by
        rw [(F.L_const_on_vertex 0 hJ).2.1 rfl]; linarith [hy.1]]
      simp
    have hsL_succ : ∀ n,
        (∑ J ∈ (F.level (n + 1)).filter (fun J ↦ L J.lo = 1 - y), J.len) =
        ((1 - y) / y) * (∑ I ∈ (F.level n).filter (fun I ↦ H I.lo = y), I.len) := fun n ↦ by
      rw [F.level_succ, fBiUnion_eq, Finset.filter_biUnion,
        Finset.sum_biUnion (fun I₁ hI₁ I₂ hI₂ hne ↦
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (F.disjoint_children n hI₁ hI₂ hne)), Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      obtain ⟨x, _, hx_const⟩ := F.const_on_vertex n I hI
      have hx_eq : x = H I.lo := (hx_const I.lo (halfOpenInterval_lo_mem I)).symm
      obtain ⟨hsub, hsum⟩ := F.children_spec n I hI x hx_const
      split_ifs with hHI
      · rw [Finset.filter_true_of_mem fun J hJ ↦
          (hsub J hJ (halfOpenInterval_lo_mem J)).2.trans (by rw [hx_eq, hHI]), hsum, hx_eq, hHI]
      · rw [Finset.filter_eq_empty_iff.mpr fun J hJ ↦ by
          rw [(hsub J hJ (halfOpenInterval_lo_mem J)).2, hx_eq]
          exact fun heq ↦ hHI (by linarith), Finset.sum_empty]
    have hV_rel : volume.real (AL ∩ V) = ((1 - y) / y) * volume.real (AH ∩ V) := by
      rw [hAL_V, hAH_V, hsum_L, hsum_H, hsumm_L.tsum_eq_zero_add, hsL_zero, zero_add]
      simp_rw [hsL_succ, tsum_mul_left]
    have h4 : ((1 - y) / y) * volume.real AH = volume.real AL := by
      have h4' := hHL.1.2.2.2.2 y ⟨by linarith [hy.1], hy.2⟩
      have hLy_empty : {x : ℝ | 0 ≤ x ∧ L x = y} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxL⟩ ↦ by linarith [(hHL.1.1 x hx0).2.1, hy.1]
      have hH1y_empty : {x : ℝ | 0 ≤ x ∧ H x = 1 - y} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxH⟩ ↦ by linarith [(hHL.1.1 x hx0).2.2.1, hy.1]
      rw [hLy_empty, hH1y_empty] at h4'; simpa [measureReal_empty, AH, AL] using h4'
    rw [h_split AH hAH_W, h_split AL hAL_W, mul_add] at h4
    change ((1 - y) / y) * volume.real (AH ∩ U) = volume.real (AL ∩ U); linarith
  have hU_partH : U = ⋃ y ∈ Y_all, {x : ℝ | 0 ≤ x ∧ H x = y} ∩ U := by
    ext t; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ht ↦ ?_, fun ⟨_, _, _, ht⟩ ↦ ht⟩
    obtain ⟨ht0, htH, _⟩ := hU_Llt t ht
    refine ⟨H t, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hY_H t ht0),
      ⟨?_, (hHL.1.1 t ht0).2.2.2⟩⟩, ⟨ht0, rfl⟩, ht⟩
    by_contra hlt; push Not at hlt; exact hHL.2.1 t ht0 ⟨htH, hlt⟩
  have hU_partL : U = ⋃ y ∈ Y_all, {x : ℝ | 0 ≤ x ∧ L x = 1 - y} ∩ U := by
    ext t; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ht ↦ ?_, fun ⟨_, _, _, ht⟩ ↦ ht⟩
    obtain ⟨ht0, _, htL⟩ := hU_Llt t ht
    refine ⟨1 - L t, Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (hY_L t ht0)),
      ⟨?_, by linarith [(hHL.1.1 t ht0).1]⟩⟩, ⟨ht0, by ring⟩, ht⟩
    by_contra hlt; push Not at hlt; exact hHL.2.2.1 t ht0 ⟨by linarith, htL⟩
  have hU_volH : volume.real U = ∑ y ∈ Y_all, volume.real ({x : ℝ | 0 ≤ x ∧ H x = y} ∩ U) := by
    conv_lhs => rw [hU_partH]
    rw [measureReal_def, measure_biUnion_finset (s := Y_all)
      (f := fun y ↦ {x : ℝ | 0 ≤ x ∧ H x = y} ∩ U)
      (fun y₁ _ y₂ _ hne ↦
        Set.disjoint_left.mpr fun t ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩ ↦ hne (h1.symm.trans h2))
      (fun y _ ↦ (hHL.1.2.1.measurableSet_setOf (fun z ↦ z = y)).inter hU_meas),
      ENNReal.toReal_sum
        (fun y _ ↦ ne_top_of_le_ne_top hU_ne_top (measure_mono Set.inter_subset_right))]; rfl
  have hU_volL : volume.real U =
      ∑ y ∈ Y_all, volume.real ({x : ℝ | 0 ≤ x ∧ L x = 1 - y} ∩ U) := by
    conv_lhs => rw [hU_partL]
    rw [measureReal_def, measure_biUnion_finset (s := Y_all)
      (f := fun y ↦ {x : ℝ | 0 ≤ x ∧ L x = 1 - y} ∩ U)
      (fun y₁ _ y₂ _ hne ↦
        Set.disjoint_left.mpr fun t ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩ ↦ hne (by linarith))
      (fun y _ ↦ (hHL.1.2.2.1.measurableSet_setOf (fun z ↦ z = 1 - y)).inter hU_meas),
      ENNReal.toReal_sum
        (fun y _ ↦ ne_top_of_le_ne_top hU_ne_top (measure_mono Set.inter_subset_right))]; rfl
  have h_contra : volume.real U < volume.real U := by
    calc volume.real U
        = ∑ y ∈ Y_all, volume.real ({x : ℝ | 0 ≤ x ∧ L x = 1 - y} ∩ U) := hU_volL
      _ = ∑ y ∈ Y_all, ((1 - y) / y) * volume.real ({x : ℝ | 0 ≤ x ∧ H x = y} ∩ U) :=
          Finset.sum_congr rfl fun y hy ↦ (h_level_rel y (hY_Icc y hy)).symm
      _ ≤ ∑ y ∈ Y_all, ((1 - δ) / δ) * volume.real ({x : ℝ | 0 ≤ x ∧ H x = y} ∩ U) :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right
            (div_le_div₀ (by linarith [(hY_Icc y hy).1, (hY_Icc y hy).2])
              (by linarith [(hY_Icc y hy).1]) (by linarith) (hY_Icc y hy).1) ENNReal.toReal_nonneg
      _ = ((1 - δ) / δ) * volume.real U := by rw [← Finset.mul_sum, ← hU_volH]
      _ < volume.real U := by
          simpa using mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hU_pos
  exact lt_irrefl _ h_contra

/-- The vertices of the canonical Bellman forest are pairwise disjoint and form an exact
partition of `{x ≥ 0 | 1 / 2 < H x}` (hence agreeing up to Lebesgue null sets). -/
theorem prop_forest_disjoint_union {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L)
    (hpos : 0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) :
    let F := bellmanForest hδ hHL hpos
    Pairwise (fun I J : ↥F.vertices ↦ Disjoint I.1.toSet J.1.toSet) ∧
      volume (symmDiff (⋃ I ∈ F.vertices, I.toSet) {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) = 0 ∧
      (⋃ I ∈ F.vertices, I.toSet) = {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x} := by
  let F := bellmanForest hδ hHL hpos
  refine ⟨F.pairwiseDisjoint_subtype, F.volume_symmDiff_eq_zero hδ hHL,
    Set.Subset.antisymm (F.biUnion_vertices_subset hδ) fun x hx ↦ by_contra fun hx_not ↦ ?_⟩
  obtain ⟨b, hxb, hsub⟩ := bellmanForest_uncovered_nhdsRight hδ hHL hpos hx hx_not
  have hvol_zero : volume (Set.Ico x b) = 0 := le_antisymm
    ((measure_mono (symmDiff_of_le (F.biUnion_vertices_subset hδ) ▸ hsub)).trans
      (F.volume_symmDiff_eq_zero hδ hHL).le) bot_le
  rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at hvol_zero; linarith

end ForestPartition

/-! ### Explicit Four-Root Example in `\Lambda^{7/10}(36)` -/

section ExplicitExample

private noncomputable def exGridH : Fin 7 → ℝ := ![0, 1, 3, 5, 8, 12, 15]
private noncomputable def exValH : Fin 6 → ℝ := ![7 / 8, 1, 7 / 8, 3 / 4, 7 / 8, 3 / 4]
private noncomputable def exGridL : Fin 3 → ℝ := ![0, 1, 3]
private noncomputable def exValL : Fin 2 → ℝ := ![1 / 8, 1 / 4]

/-- Upper step function `H` for the explicit four-root example (`δ = 7/10`, `k = 36`). -/
noncomputable def exampleH (x : ℝ) : ℝ := chainFun exGridH exValH (1 / 2) x

/-- Lower step function `L` for the explicit four-root example (`δ = 7/10`, `k = 36`). -/
noncomputable def exampleL (x : ℝ) : ℝ := chainFun exGridL exValL (1 / 2) x

private lemma exGridH_mono : StrictMono exGridH := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [exGridH] at hij ⊢ <;> norm_num

private lemma exGridL_mono : StrictMono exGridL := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [exGridL] at hij ⊢

/-- The explicit pair `(exampleH, exampleL)` belongs to `\Lambda^{7/10}(36)`. -/
theorem example_mem_lambdaDelta : IsLambdaDeltaPair (7 / 10) 36 exampleH exampleL := by
  have hH_gt : volume.real {x : ℝ | 0 ≤ x ∧ 1 / 2 < exampleH x} = 15 := by
    dsimp [exampleH]
    rw [(chainFun_setOf_pred exGridH_mono rfl exValH (1 / 2) (fun y ↦ 1 / 2 < y) (lt_irrefl _)).2]
    norm_num [Fin.sum_univ_succ, exGridH, exValH]
  have hL_lt : volume.real {x : ℝ | 0 ≤ x ∧ exampleL x < 1 / 2} = 3 := by
    dsimp [exampleL]
    rw [(chainFun_setOf_pred exGridL_mono rfl exValL (1 / 2) (fun y ↦ y < 1 / 2) (lt_irrefl _)).2]
    norm_num [Fin.sum_univ_succ, exGridL, exValL]
  have hH_ne : volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < exampleH x} ≠ ⊤ :=
    volume_chainFun_setOf_ne_top exGridH_mono rfl exValH (1 / 2) (fun y ↦ 1 / 2 < y) (lt_irrefl _)
  have hL_ne : volume {x : ℝ | 0 ≤ x ∧ exampleL x < 1 / 2} ≠ ⊤ :=
    volume_chainFun_setOf_ne_top exGridL_mono rfl exValL (1 / 2) (fun y ↦ y < 1 / 2) (lt_irrefl _)
  have h_vol : volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < exampleH x} +
      volume {x : ℝ | 0 ≤ x ∧ exampleL x < 1 / 2} ≤ ((36 : ℕ) : ℝ≥0∞) / 2 := by
    rw [← ENNReal.ofReal_toReal hH_ne, ← ENNReal.ofReal_toReal hL_ne,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      show ((36 : ℕ) : ℝ≥0∞) / 2 = ENNReal.ofReal 18 by
        rw [← ENNReal.ofReal_natCast 36, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_div_of_pos two_pos]; norm_num]
    exact ENNReal.ofReal_le_ofReal (by dsimp [Measure.real] at hH_gt hL_lt; linarith)
  have hH_val : ∀ x ≥ 0, exampleH x = 1 / 2 ∨ exampleH x = 3 / 4 ∨
      exampleH x = 7 / 8 ∨ exampleH x = 1 := fun x hx ↦ by
    rcases chainFun_trichotomy exGridH_mono rfl hx with ⟨r, hr⟩ | ht
    · rw [exampleH, chainFun_apply_Ico exGridH_mono exValH (1 / 2) r hr]
      fin_cases r <;> norm_num [exValH]
    · exact Or.inl (chainFun_apply_tail exGridH_mono exValH (1 / 2) ht)
  have hL_val : ∀ x ≥ 0, exampleL x = 1 / 8 ∨ exampleL x = 1 / 4 ∨ exampleL x = 1 / 2 :=
    fun x hx ↦ by
      rcases chainFun_trichotomy exGridL_mono rfl hx with ⟨r, hr⟩ | ht
      · rw [exampleL, chainFun_apply_Ico exGridL_mono exValL (1 / 2) r hr]
        fin_cases r <;> norm_num [exValL]
      · exact Or.inr (Or.inr (chainFun_apply_tail exGridL_mono exValL (1 / 2) ht))
  have h_bounds : ∀ x, 0 ≤ x →
      0 ≤ exampleL x ∧ exampleL x ≤ 1 / 2 ∧ 1 / 2 ≤ exampleH x ∧ exampleH x ≤ 1 := fun x hx ↦ by
    rcases hH_val x hx with h | h | h | h <;> rcases hL_val x hx with g | g | g <;> norm_num [h, g]
  have h_cond4 : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      ((1 - y) / y) * (volume.real {x : ℝ | 0 ≤ x ∧ exampleH x = y} +
          volume.real {x : ℝ | 0 ≤ x ∧ exampleL x = y}) =
        volume.real {x : ℝ | 0 ≤ x ∧ exampleH x = 1 - y} +
          volume.real {x : ℝ | 0 ≤ x ∧ exampleL x = 1 - y} := fun y hy ↦ by
    dsimp [exampleH, exampleL]
    by_cases hy12 : y = 1 / 2
    · subst hy12; rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
        volume_real_chainFun_tail exGridH_mono rfl exValH (1 / 2),
        volume_real_chainFun_tail exGridL_mono rfl exValL (1 / 2)]; simp
    · have h1y12 : 1 - y ≠ 1 / 2 := fun h ↦ hy12 (by linarith)
      rw [(chainFun_setOf_pred exGridH_mono rfl exValH (1 / 2) (fun v ↦ v = y) (Ne.symm hy12)).2,
        (chainFun_setOf_pred exGridL_mono rfl exValL (1 / 2) (fun v ↦ v = y) (Ne.symm hy12)).2,
        (chainFun_setOf_pred exGridH_mono rfl exValH (1 / 2) (fun v ↦ v = 1 - y)
          (Ne.symm h1y12)).2,
        (chainFun_setOf_pred exGridL_mono rfl exValL (1 / 2) (fun v ↦ v = 1 - y)
          (Ne.symm h1y12)).2]
      norm_num [Fin.sum_univ_succ, exGridH, exValH, exGridL, exValL]
      by_cases h1 : y = 1; · subst h1; norm_num
      by_cases h78 : y = 7 / 8; · subst h78; norm_num
      by_cases h34 : y = 3 / 4; · subst h34; norm_num
      by_cases h14 : y = 1 / 4; · subst h14; norm_num
      by_cases h18 : y = 1 / 8; · subst h18; norm_num
      simp only [ite_zero_eq (Ne.symm h78), ite_zero_eq (Ne.symm h1), ite_zero_eq (Ne.symm h34),
        ite_zero_eq (Ne.symm h18), ite_zero_eq (Ne.symm h14),
        ite_zero_eq (show (7 / 8 : ℝ) ≠ 1 - y from fun h ↦ h18 (by linarith)),
        ite_zero_eq (show (1 : ℝ) ≠ 1 - y from fun h ↦ by linarith [hy.1]),
        ite_zero_eq (show (3 / 4 : ℝ) ≠ 1 - y from fun h ↦ h14 (by linarith)),
        ite_zero_eq (show (1 / 8 : ℝ) ≠ 1 - y from fun h ↦ h78 (by linarith)),
        ite_zero_eq (show (1 / 4 : ℝ) ≠ 1 - y from fun h ↦ h34 (by linarith)), add_zero, mul_zero]
  refine ⟨⟨h_bounds, isRightContStepFun_chainFun exGridH_mono rfl exValH (1 / 2),
    isRightContStepFun_chainFun exGridL_mono rfl exValL (1 / 2), h_vol, h_cond4⟩,
    fun x hx ↦ by rcases hH_val x hx with h | h | h | h <;> norm_num [h],
    fun x hx ↦ by rcases hL_val x hx with g | g | g <;> norm_num [g], ?_⟩
  ext x; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hx
  rcases chainFun_trichotomy exGridL_mono rfl hx with ⟨rL, hrL⟩ | htL
  · fin_cases rL
    · rw [exampleH, chainFun_apply_Ico exGridH_mono exValH (1 / 2) 0
          (by simpa [exGridL, exGridH] using hrL),
        exampleL, chainFun_apply_Ico exGridL_mono exValL (1 / 2) 0 hrL]; norm_num [exValH, exValL]
    · rw [exampleH, chainFun_apply_Ico exGridH_mono exValH (1 / 2) 1
          (by simpa [exGridL, exGridH] using hrL),
        exampleL, chainFun_apply_Ico exGridL_mono exValL (1 / 2) 1 hrL]; norm_num [exValH, exValL]
  · rw [exampleL, chainFun_apply_tail exGridL_mono exValL (1 / 2) htL]
    have hH_le1 := (h_bounds x hx).2.2.2
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Canonical Bellman forest for the explicit four-root example (`δ = 7/10`, `k = 36`). -/
noncomputable def exampleBellmanForest : BellmanForest (7 / 10) 36 exampleH exampleL :=
  bellmanForest (by norm_num) example_mem_lambdaDelta (by
    have hsub : Set.Ico (exGridH (0 : Fin 6).castSucc) (exGridH (0 : Fin 6).succ) ⊆
        {x : ℝ | 0 ≤ x ∧ 1 / 2 < exampleH x} := by
      dsimp [exampleH]
      rw [(chainFun_setOf_pred exGridH_mono rfl exValH (1 / 2) (fun y ↦ 1 / 2 < y) (lt_irrefl _)).1]
      exact fun x hx ↦
        Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by norm_num [exValH]⟩) hx
    exact (by rw [Real.volume_Ico]; norm_num [exGridH] :
      0 < volume (Set.Ico (exGridH (0 : Fin 6).castSucc) (exGridH (0 : Fin 6).succ))).trans_le
      (measure_mono hsub))

/-- In the explicit four-root example, the root set `{x ≥ 0 | H x > 1/2 ∧ L x = 1/2}` equals
`[3, 15)`. -/
theorem example_root_region_eq :
    {x : ℝ | 0 ≤ x ∧ 1 / 2 < exampleH x ∧ exampleL x = 1 / 2} = Set.Ico 3 15 := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  by_cases hx : 0 ≤ x
  · have hL_iff : exampleL x = 1 / 2 ↔ 3 ≤ x := by
      rcases chainFun_trichotomy exGridL_mono rfl hx with ⟨rL, hrL⟩ | htL
      · rw [exampleL, chainFun_apply_Ico exGridL_mono exValL (1 / 2) rL hrL]
        fin_cases rL <;> simp [exGridL, exValL] at hrL ⊢ <;> linarith
      · rw [exampleL, chainFun_apply_tail exGridL_mono exValL (1 / 2) htL]
        simpa [exGridL] using htL
    have hH_iff : 1 / 2 < exampleH x ↔ x < 15 := by
      rcases chainFun_trichotomy exGridH_mono rfl hx with ⟨rH, hrH⟩ | htH
      · rw [exampleH, chainFun_apply_Ico exGridH_mono exValH (1 / 2) rH hrH]
        exact ⟨fun _ ↦ by fin_cases rH <;> simp [exGridH] at hrH <;> linarith,
          fun _ ↦ by fin_cases rH <;> norm_num [exValH]⟩
      · rw [exampleH, chainFun_apply_tail exGridH_mono exValH (1 / 2) htH]
        exact ⟨fun h ↦ absurd h (lt_irrefl _),
          fun h ↦ absurd h (not_lt.mpr (by simpa [exGridH] using htH))⟩
    rw [hH_iff, hL_iff]; exact ⟨fun ⟨_, h15, h3⟩ ↦ ⟨h3, h15⟩, fun ⟨h3, h15⟩ ↦ ⟨hx, h15, h3⟩⟩
  · exact ⟨fun ⟨h0, _⟩ ↦ absurd h0 hx, fun ⟨h3, _⟩ ↦ absurd (by linarith : 0 ≤ x) hx⟩

/-- The root generation `level 0` of `exampleBellmanForest` partitions `[3, 15)`. -/
theorem exampleBellmanForest_biUnion_level_zero :
    (⋃ I ∈ exampleBellmanForest.level 0, I.toSet) = Set.Ico 3 15 :=
  exampleBellmanForest.biUnion_level_zero.trans example_root_region_eq

/-- Measure constraint `\lambda(H = 3/4) = 3 \lambda(L = 1/4)` for `(exampleH, exampleL)`. -/
theorem example_measure_constraint :
    volume.real {x : ℝ | 0 ≤ x ∧ exampleH x = 3 / 4} =
      3 * volume.real {x : ℝ | 0 ≤ x ∧ exampleL x = 1 / 4} := by
  dsimp [exampleH, exampleL]
  rw [(chainFun_setOf_pred exGridH_mono rfl exValH (1 / 2) (fun v ↦ v = 3 / 4) (by norm_num)).2,
    (chainFun_setOf_pred exGridL_mono rfl exValL (1 / 2) (fun v ↦ v = 1 / 4) (by norm_num)).2]
  norm_num [Fin.sum_univ_succ, exGridH, exValH, exGridL, exValL]

end ExplicitExample

end Papers.arxiv_2211_02446
