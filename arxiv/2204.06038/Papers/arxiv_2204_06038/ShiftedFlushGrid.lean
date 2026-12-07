module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rory McClenagan, "Perfectly packing a cube
   by cubes of nearly harmonic sidelength", arXiv:2204.06038, https://arxiv.org/abs/2204.06038v3,
   DOI: https://doi.org/10.4153/s0008439523000140. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06038.BrickPackingTheorem

/-!
# Shifted-Flush Cube Placement and Coarse-Cell Remainder Helpers

This module defines the reverse-lexicographic shifted-flush cube placement `flushCube` used at the
boundary `δ = 0` of Theorem `\label{r-pack}` (`main.tex` line 179: `Fix 0 ≤ δ < 1`) and proves its
key geometric properties:

* `flushCube_isConfigurationOf`: `flushCube` realizes the input cube family `C`.
* `flushCube_lower_ge` & `flushCube_upper_le`: every cube `flushCube ... i` stays inside the
  exact coordinate box `[S_lo k, S_lo k + M_k * w]` without requiring `+ w` slack.
* `flushCube_isBrickPacking`: all `M_* = ∏_{k < d} M_k` shifted-flush cubes are pairwise
  interior-disjoint for every cube family `C`.
* `flushCube_lower_upper_bounds` & `flushCube_cross_cover`: every cube lies within `O_M(ε w)` of
  its lattice slot, and every interior grid cell has its `1 + 2 d` cross covered by adjacent
  flush-contacting cubes.
* `weightedSurf_zero_le_of_two_thin` & `cell_restricted_remainderPartition`: unweighted surface
  area bound for doubly-thin bricks and cell-restricted grid remainder partitions.

## Source correspondence

* `main.tex` Section 4 (`\label{s-pack}`, Theorem `\label{r-pack}`
  at `δ = 0`, lines 179–183).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_06038

open MeasureTheory Set Filter Topology

/-! ### Prefix-zero slice indices and shifted-flush cube coordinates -/

/-- Replaces coordinates `< k` of `i` by `0` and coordinate `k` by `r`, preserving coordinates
`> k`. -/
private def hiSliceIdx {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) (r : Fin (M k)) : ∀ j : Fin d, Fin (M j) :=
  fun j ↦ if j < k then ⟨0, hM j⟩ else if hj : j = k then hj ▸ r else i j

private lemma hiSliceIdx_le_update {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) (r : Fin (M k)) (j : Fin d) :
    (hiSliceIdx hM i k r j : ℕ) ≤ (Function.update i k r j : ℕ) := by
  by_cases hlt : j < k
  · simp [hiSliceIdx, hlt, Function.update_of_ne hlt.ne]
  · by_cases heq : j = k
    · subst heq; simp [hiSliceIdx]
    · simp [hiSliceIdx, hlt, heq]

private lemma hiSliceIdx_of_gt {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) {k j : Fin d} (hgt : k < j) (r : Fin (M k)) :
    hiSliceIdx hM i k r j = i j := by
  have h1 : ¬ j < k := not_lt.mpr hgt.le
  have h2 : j ≠ k := hgt.ne'
  simp [hiSliceIdx, h1, h2]

private lemma hiSliceIdx_apply_same {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) (r : Fin (M k)) :
    hiSliceIdx hM i k r k = r := by
  simp [hiSliceIdx]

private lemma hiSliceIdx_eq_of_eq_above {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    {x y : ∀ k : Fin d, Fin (M k)} {k : Fin d} (heq : ∀ m : Fin d, k < m → y m = x m)
    (r : Fin (M k)) : hiSliceIdx hM x k r = hiSliceIdx hM y k r := by
  ext j
  by_cases hlt : j < k
  · simp [hiSliceIdx, hlt]
  · by_cases hj : j = k
    · subst hj; simp [hiSliceIdx]
    · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hj)
      rw [hiSliceIdx_of_gt hM x hgt, hiSliceIdx_of_gt hM y hgt, heq j hgt]

private lemma update_lt_hiSliceIdx {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) {r s : Fin (M k)} (hrs : (r : ℕ) < (s : ℕ)) :
    (mixedRadixEquiv M hM (Function.update i k r) : ℕ) <
      (mixedRadixEquiv M hM (hiSliceIdx hM i k s) : ℕ) := by
  refine mixedRadixEquiv_lt_of_exists_lt M hM ⟨k, ?_, fun m hm ↦ ?_⟩
  · simpa [hiSliceIdx_apply_same] using hrs
  · rw [Function.update_of_ne hm.ne', hiSliceIdx_of_gt hM i hm]

private lemma hiSliceIdx_lt_of_tail_lt {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    {x y : ∀ k : Fin d, Fin (M k)} {k m₀ : Fin d} (hkm : k < m₀)
    (hm₀_lt : (x m₀).1 < (y m₀).1) (hm_eq : ∀ m : Fin d, m₀ < m → y m = x m)
    (a b : Fin (M k)) :
    (mixedRadixEquiv M hM (hiSliceIdx hM x k a) : ℕ) <
      (mixedRadixEquiv M hM (hiSliceIdx hM y k b) : ℕ) := by
  refine mixedRadixEquiv_lt_of_exists_lt M hM ⟨m₀, ?_, fun m hm ↦ ?_⟩
  · rw [hiSliceIdx_of_gt hM x hkm, hiSliceIdx_of_gt hM y hkm]
    exact hm₀_lt
  · rw [hiSliceIdx_of_gt hM x (hkm.trans hm), hiSliceIdx_of_gt hM y (hkm.trans hm),
      (hm_eq m hm).symm]

/-- Total deficit along axis `k` of the prefix-zero slice `hiSliceIdx hM i k r`. -/
private noncomputable def tailShift {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) : ℝ :=
  have _ : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  ∑ r : Fin (M k), (brickMaxWidth C - sortedCubeWidth M hM C (hiSliceIdx hM i k r))

private lemma tailShift_nonneg {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    0 ≤ tailShift M hM C i k := by
  have _ : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  dsimp only [tailShift]
  exact Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (sortedCubeWidth_le_max M hM C _)

private lemma tailShift_eq_of_eq_above {d : ℕ} {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) {x y : ∀ k : Fin d, Fin (M k)} {k : Fin d}
    (heq : ∀ m : Fin d, k < m → y m = x m) :
    tailShift M hM C x k = tailShift M hM C y k := by
  dsimp only [tailShift]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hiSliceIdx_eq_of_eq_above hM heq r]

private lemma tailShift_le {d : ℕ} (hd0 : 0 < d) {M : Fin d → ℕ} (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) {ε : ℝ} (hε : 0 ≤ ε)
    (hsd : have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩;
      brickSizeDiscrepancy C ≤ ε)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    tailShift M hM C i k ≤ (M k : ℝ) * ε * brickMaxWidth C := by
  have _ : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  set w := brickMaxWidth C
  have hw_pos : 0 < w := brickMaxWidth_pos C hd0
  have hmin_pos : 0 < brickMinWidth C := brickMinWidth_pos C hd0
  have hdisc : w - brickMinWidth C ≤ ε * brickMinWidth C := by
    have h1 : w / brickMinWidth C - 1 ≤ ε := by simpa [brickSizeDiscrepancy_def, w] using hsd
    have h2 := (div_le_iff₀ hmin_pos).mp (by linarith : w / brickMinWidth C ≤ ε + 1)
    linarith
  have hmin_le : brickMinWidth C ≤ w := brickMinWidth_le_brickMaxWidth C
  have hterm (r : Fin (M k)) :
      w - sortedCubeWidth M hM C (hiSliceIdx hM i k r) ≤ ε * w := by
    have hge : brickMinWidth C ≤ sortedCubeWidth M hM C (hiSliceIdx hM i k r) :=
      min_le_sortedCubeWidth M hM C _
    nlinarith
  calc
    tailShift M hM C i k ≤ ∑ _r : Fin (M k), (ε * w) := Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (M k : ℝ) * ε * w := by simp [mul_assoc]

/-- Shifted-flush corner coordinates in `S`: adjacent cubes along axis `k` meet flush, every
cube stays inside `[S_lo k, S_lo k + M_k * w]`, and diagonal pairs are separated by `tailShift`. -/
private noncomputable def flushCorner {d : ℕ} (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (S_lo : Fin d → ℝ)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) : ℝ :=
  S_lo k + tailShift M hM C i k +
    ∑ j ∈ Finset.univ.filter (fun j : Fin (M k) ↦ j < i k),
      sortedCubeWidth M hM C (Function.update i k j)

/-- Cube placed at `flushCorner` with sidelength `sortedCubeWidth M hM C i`. -/
noncomputable def flushCube {d : ℕ} (hd0 : 0 < d) (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (S_lo : Fin d → ℝ)
    (i : ∀ k : Fin d, Fin (M k)) : Brick d :=
  Brick.cube d (flushCorner M hM C S_lo i)
    (sortedCubeWidth M hM C i) (sortedCubeWidth_pos M hM C hd0 i)

lemma flushCube_isConfigurationOf {d : ℕ} (hd0 : 0 < d) (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (hcube : ∀ n, (C n).IsCube)
    (S_lo : Fin d → ℝ) :
    IsConfigurationOf C
      (fun n ↦ flushCube hd0 M hM C S_lo
        ((mixedRadixEquiv M hM).symm ((sortDescPerm M C).symm n))) := by
  intro n
  rw [sortedSide_eq_iff_isCube_and_width_eq hd0 (hcube n)]
  dsimp only [flushCube]
  refine ⟨Brick.isCube_cube _ _ _, ?_⟩
  rw [Brick.width_cube hd0]
  simp [sortedCubeWidth_def]

private lemma flushCube_succ_eq {d : ℕ} (hd0 : 0 < d) (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (S_lo : Fin d → ℝ)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) (hk : (i k).1 + 1 < M k) :
    (flushCube hd0 M hM C S_lo i).upper k =
      (flushCube hd0 M hM C S_lo (Function.update i k ⟨(i k).1 + 1, hk⟩)).lower k := by
  let i' := Function.update i k ⟨(i k).1 + 1, hk⟩
  have hshift_eq : tailShift M hM C i' k = tailShift M hM C i k :=
    tailShift_eq_of_eq_above hM C fun m hm ↦ by simp [i', Function.update_of_ne hm.ne']
  have hup_eq : (flushCube hd0 M hM C S_lo i).upper k =
      flushCorner M hM C S_lo i k + sortedCubeWidth M hM C i := rfl
  have hlo_eq : (flushCube hd0 M hM C S_lo i').lower k =
      flushCorner M hM C S_lo i' k := rfl
  rw [hup_eq, hlo_eq]
  dsimp only [flushCorner]
  rw [hshift_eq]
  let S_lt := Finset.univ.filter (fun j : Fin (M k) ↦ j < i k)
  let S_lt' := Finset.univ.filter (fun j : Fin (M k) ↦ j < i' k)
  have hnotmem : i k ∉ S_lt := by simp [S_lt]
  have hins : insert (i k) S_lt = S_lt' := by
    ext j; simp only [Finset.mem_insert, S_lt, S_lt', i', Function.update_self,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    change j.1 = (i k).1 ∨ j.1 < (i k).1 ↔ j.1 < (i k).1 + 1; omega
  have hupd_self : Function.update i' k (i k) = i := by
    ext m; by_cases hmk : m = k
    · subst hmk; simp [i']
    · simp [i', Function.update_of_ne hmk]
  have hsum_eq :
      ∑ j ∈ S_lt', sortedCubeWidth M hM C (Function.update i' k j) =
        sortedCubeWidth M hM C i +
          ∑ j ∈ S_lt, sortedCubeWidth M hM C (Function.update i k j) := by
    rw [← hins, Finset.sum_insert hnotmem, hupd_self]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hupd : Function.update i' k j = Function.update i k j := by
      ext m; by_cases hmk : m = k
      · subst hmk; simp [i']
      · simp [i', Function.update_of_ne hmk]
    rw [hupd]
  change S_lo k + _ + ∑ j ∈ S_lt, _ + _ = S_lo k + _ + ∑ j ∈ S_lt', _
  rw [hsum_eq]; ring

lemma flushCube_isBrickPacking {d : ℕ} (hd0 : 0 < d) (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (S_lo : Fin d → ℝ) :
    IsBrickPacking (flushCube hd0 M hM C S_lo) := by
  have _ : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  let w_fn := sortedCubeWidth M hM C
  have hup_eval (x : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
      (flushCube hd0 M hM C S_lo x).upper k =
        flushCorner M hM C S_lo x k + w_fn x := rfl
  have hsep_ordered {x y : ∀ k : Fin d, Fin (M k)} {m₀ : Fin d}
      (hm_lt : (x m₀).1 < (y m₀).1) (hm_eq_above : ∀ m : Fin d, m₀ < m → y m = x m) :
      ∃ k : Fin d, (flushCube hd0 M hM C S_lo x).upper k ≤
        (flushCube hd0 M hM C S_lo y).lower k := by
    by_cases hex_lt : ∃ k : Fin d, k < m₀ ∧ (x k).1 < (y k).1
    · obtain ⟨k, hkm, hk_lt⟩ := hex_lt
      refine ⟨k, ?_⟩
      let Sx := Finset.univ.filter (fun j : Fin (M k) ↦ j < x k)
      let Sy := Finset.univ.filter (fun j : Fin (M k) ↦ j < y k)
      have hnotmem : x k ∉ Sx := by simp [Sx]
      have hsub : insert (x k) Sx ⊆ Sy := by
        intro j hj
        simp only [Finset.mem_insert, Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hj
        · exact Fin.mk_lt_mk.mpr hk_lt
        · exact lt_trans hj (Fin.mk_lt_mk.mpr hk_lt)
      have hupd_self : Function.update x k (x k) = x := Function.update_eq_self _ _
      have hsum_x_le :
          ∑ j ∈ Sx, w_fn (Function.update x k j) + w_fn x ≤
            ∑ j ∈ Sy, w_fn (hiSliceIdx hM x k j) := by
        calc
          ∑ j ∈ Sx, w_fn (Function.update x k j) + w_fn x
              = ∑ j ∈ insert (x k) Sx, w_fn (Function.update x k j) := by
                  rw [Finset.sum_insert hnotmem, hupd_self, add_comm]
          _ ≤ ∑ j ∈ Sy, w_fn (Function.update x k j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                  sortedCubeWidth_nonneg M hM C _
          _ ≤ ∑ j ∈ Sy, w_fn (hiSliceIdx hM x k j) :=
                Finset.sum_le_sum fun j _ ↦
                  sortedCubeWidth_anti_le M hM C (hiSliceIdx_le_update hM x k j)
      let Sy_shift := Finset.univ.filter (fun s : Fin (M k) ↦ 1 ≤ s.1 ∧ s.1 ≤ (y k).1)
      have hsum_y_ge :
          ∑ s ∈ Sy_shift, w_fn (hiSliceIdx hM y k s) ≤
            ∑ j ∈ Sy, w_fn (Function.update y k j) := by
        have hrhs_eq :
            ∑ s ∈ Sy_shift, w_fn (Function.update y k ⟨s.1 - 1, by omega⟩) =
              ∑ j ∈ Sy, w_fn (Function.update y k j) := by
          refine Finset.sum_bij'
            (fun s _ ↦ (⟨s.1 - 1, by omega⟩ : Fin (M k)))
            (fun j hj ↦ (⟨j.1 + 1,
              lt_of_le_of_lt
                (Nat.succ_le_of_lt (Fin.lt_def.mp (Finset.mem_filter.mp hj).2))
                (y k).isLt⟩ : Fin (M k)))
            ?_ ?_ ?_ ?_ ?_
          · intro s hs
            simp only [Sy_shift, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact Fin.mk_lt_mk.mpr (by omega)
          · intro j hj
            simp only [Sy, Sy_shift, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨Nat.succ_le_succ (Nat.zero_le _), hj⟩
          · intro s hs
            simp only [Sy_shift, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            ext; change s.1 - 1 + 1 = s.1; omega
          · intro j _
            ext; simp
          · intro _ _
            rfl
        rw [← hrhs_eq]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        simp only [Sy_shift, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hlt : ((⟨s.1 - 1, by omega⟩ : Fin (M k)) : ℕ) < (s : ℕ) := by
          change s.1 - 1 < s.1; omega
        exact sortedCubeWidth_anti_of_revLex M hM C (update_lt_hiSliceIdx hM y k hlt).le
      let T_x := Finset.univ.filter (fun r : Fin (M k) ↦ (y k).1 ≤ r.1)
      let T_y := Finset.univ.filter (fun s : Fin (M k) ↦ s.1 = 0 ∨ (y k).1 < s.1)
      have hhy0 : 0 < (y k).1 := lt_of_le_of_lt (Nat.zero_le _) hk_lt
      have hT_le :
          ∑ s ∈ T_y, w_fn (hiSliceIdx hM y k s) ≤ ∑ r ∈ T_x, w_fn (hiSliceIdx hM x k r) := by
        have hleft_T (s : Fin (M k)) (hs : s ∈ T_y) :
            (if (if s.1 = 0 then y k else s) = y k then ⟨0, hM k⟩
              else (if s.1 = 0 then y k else s)) = s := by
          simp only [T_y, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          by_cases hs0 : s.1 = 0
          · simp only [hs0, ↓reduceIte]; exact Fin.ext hs0.symm
          · have hne : s ≠ y k := fun h ↦ by
              subst h; rcases hs with h0 | hgt; exacts [hs0 h0, lt_irrefl _ hgt]
            simp [hs0, hne]
        have hT_eq :
            ∑ s ∈ T_y, w_fn (hiSliceIdx hM y k s) =
              ∑ r ∈ T_x, w_fn (hiSliceIdx hM y k (if r = y k then ⟨0, hM k⟩ else r)) := by
          refine Finset.sum_bij'
            (fun s _ ↦ if s.1 = 0 then y k else s)
            (fun r _ ↦ if r = y k then ⟨0, hM k⟩ else r)
            ?_ ?_ hleft_T ?_ ?_
          · intro s hs
            simp only [T_y, T_x, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            split_ifs with hs0
            · exact le_rfl
            · exact (hs.resolve_left hs0).le
          · intro r hr
            simp only [T_x, T_y, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            split_ifs with hry
            · exact Or.inl rfl
            · exact Or.inr (lt_of_le_of_ne hr (Fin.val_ne_of_ne (Ne.symm hry)))
          · intro r hr
            simp only [T_x, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            by_cases hry : r = y k
            · simp [hry]
            · have hr0 : r.1 ≠ 0 := by omega
              simp [hry, hr0]
          · intro s hs
            exact congrArg (fun t ↦ w_fn (hiSliceIdx hM y k t)) (hleft_T s hs).symm
        rw [hT_eq]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact sortedCubeWidth_anti_of_revLex M hM C
          (hiSliceIdx_lt_of_tail_lt hM hkm hm_lt hm_eq_above _ _).le
      have hsplit_x :
          ∑ r : Fin (M k), w_fn (hiSliceIdx hM x k r) =
            ∑ j ∈ Sy, w_fn (hiSliceIdx hM x k j) + ∑ r ∈ T_x, w_fn (hiSliceIdx hM x k r) := by
        have hdisj : Disjoint Sy T_x := Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ by
          change r.1 < (y k).1 at h1; change (y k).1 ≤ r.1 at h2; omega
        have hunion : Sy ∪ T_x = Finset.univ := by
          ext r; simp only [Finset.mem_union, Sy, T_x, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; change r.1 < (y k).1 ∨ (y k).1 ≤ r.1; omega
        rw [← hunion, Finset.sum_union hdisj]
      have hsplit_y :
          ∑ s : Fin (M k), w_fn (hiSliceIdx hM y k s) =
            ∑ s ∈ Sy_shift, w_fn (hiSliceIdx hM y k s) +
              ∑ s ∈ T_y, w_fn (hiSliceIdx hM y k s) := by
        have hdisj : Disjoint Sy_shift T_y := Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ by omega
        have hunion : Sy_shift ∪ T_y = Finset.univ := by
          ext s; simp only [Finset.mem_union, Sy_shift, T_y, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; omega
        rw [← hunion, Finset.sum_union hdisj]
      have htail_diff :
          ∑ j ∈ Sy, w_fn (hiSliceIdx hM x k j) - ∑ s ∈ Sy_shift, w_fn (hiSliceIdx hM y k s) ≤
            tailShift M hM C y k - tailShift M hM C x k := by
        dsimp only [tailShift]
        have hsum_max : ∑ r : Fin (M k), (brickMaxWidth C - w_fn (hiSliceIdx hM y k r)) -
            ∑ r : Fin (M k), (brickMaxWidth C - w_fn (hiSliceIdx hM x k r)) =
            ∑ r : Fin (M k), w_fn (hiSliceIdx hM x k r) -
              ∑ r : Fin (M k), w_fn (hiSliceIdx hM y k r) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
        change _ ≤ ∑ r : Fin (M k), (brickMaxWidth C - w_fn (hiSliceIdx hM y k r)) -
            ∑ r : Fin (M k), (brickMaxWidth C - w_fn (hiSliceIdx hM x k r))
        rw [hsum_max, hsplit_x, hsplit_y]
        linarith
      rw [hup_eval]
      dsimp only [flushCube]
      rw [Brick.lower_cube]
      dsimp only [flushCorner]
      change S_lo k + tailShift M hM C x k + ∑ j ∈ Sx, w_fn (Function.update x k j) + w_fn x ≤
        S_lo k + tailShift M hM C y k + ∑ j ∈ Sy, w_fn (Function.update y k j)
      linarith
    · push Not at hex_lt
      refine ⟨m₀, ?_⟩
      have hshift_eq : tailShift M hM C x m₀ = tailShift M hM C y m₀ :=
        tailShift_eq_of_eq_above hM C hm_eq_above
      let Sx := Finset.univ.filter (fun j : Fin (M m₀) ↦ j < x m₀)
      let Sy := Finset.univ.filter (fun j : Fin (M m₀) ↦ j < y m₀)
      have hnotmem : x m₀ ∉ Sx := by simp [Sx]
      have hsub : insert (x m₀) Sx ⊆ Sy := by
        intro j hj
        simp only [Finset.mem_insert, Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hj
        · exact Fin.mk_lt_mk.mpr hm_lt
        · exact lt_trans hj (Fin.mk_lt_mk.mpr hm_lt)
      have hupd_self : Function.update x m₀ (x m₀) = x := Function.update_eq_self _ _
      have hS_le :
          ∑ j ∈ Sx, sortedCubeWidth M hM C (Function.update x m₀ j) +
            sortedCubeWidth M hM C x ≤
          ∑ j ∈ Sy, sortedCubeWidth M hM C (Function.update y m₀ j) := by
        calc
          ∑ j ∈ Sx, sortedCubeWidth M hM C (Function.update x m₀ j) +
              sortedCubeWidth M hM C x
              = ∑ j ∈ insert (x m₀) Sx, sortedCubeWidth M hM C (Function.update x m₀ j) := by
                  rw [Finset.sum_insert hnotmem, hupd_self, add_comm]
          _ ≤ ∑ j ∈ insert (x m₀) Sx, sortedCubeWidth M hM C (Function.update y m₀ j) := by
                refine Finset.sum_le_sum fun j _ ↦ sortedCubeWidth_anti_le M hM C fun r ↦ ?_
                rcases lt_trichotomy r m₀ with hlt | rfl | hgt
                · simp [Function.update_of_ne hlt.ne, hex_lt r hlt]
                · simp
                · simp [Function.update_of_ne hgt.ne', hm_eq_above r hgt]
          _ ≤ ∑ j ∈ Sy, sortedCubeWidth M hM C (Function.update y m₀ j) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                  sortedCubeWidth_nonneg M hM C _
      rw [hup_eval]
      dsimp only [flushCube]
      rw [Brick.lower_cube]
      dsimp only [flushCorner]
      rw [hshift_eq]
      linarith
  intro i i' hne
  rw [Brick.disjoint_interior_iff_exists_coord_sep]
  let D : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ i k ≠ i' k
  have hD_ne : D.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let m₀ : Fin d := D.max' hD_ne
  have hm₀_mem : m₀ ∈ D := Finset.max'_mem D hD_ne
  have hm_eq_above : ∀ m : Fin d, m₀ < m → i' m = i m := by
    intro m hm
    by_contra hne_m
    have hmD : m ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne_m h.symm⟩
    have hle : m ≤ m₀ := Finset.le_max' D m hmD
    exact not_lt.mpr hle hm
  have hne_m₀ : (i m₀).1 ≠ (i' m₀).1 := Fin.val_ne_of_ne (Finset.mem_filter.mp hm₀_mem).2
  rcases lt_or_gt_of_ne hne_m₀ with hm_lt | hm_gt
  · obtain ⟨k, hk⟩ := hsep_ordered hm_lt hm_eq_above
    exact ⟨k, Or.inl hk⟩
  · obtain ⟨k, hk⟩ := hsep_ordered hm_gt (fun m hm ↦ (hm_eq_above m hm).symm)
    exact ⟨k, Or.inr hk⟩

private lemma card_fin_lt_eq {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ j < i)).card = i.1 := by
  have heq : (Finset.univ.filter (fun j : Fin n ↦ j < i)).image Fin.val = Finset.range i.1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    refine ⟨fun ⟨j, hj, hval⟩ ↦ hval ▸ hj, fun hm ↦ ?_⟩
    exact ⟨⟨m, lt_trans hm i.isLt⟩, hm, rfl⟩
  rw [← Finset.card_range i.1, ← heq, Finset.card_image_of_injective _ Fin.val_injective]

lemma flushCube_lower_upper_bounds {d : ℕ} (hd0 : 0 < d) (M : Fin d → ℕ)
    (hM : ∀ k, 1 ≤ M k) (M_max : ℕ) (hM_le : ∀ k, M k ≤ M_max)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (S_lo : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsd : have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩;
      brickSizeDiscrepancy C ≤ ε)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    let w := brickMaxWidth C
    let τ := (M_max : ℝ) * ε * w
    S_lo k + ((i k).1 : ℝ) * w - τ ≤ (flushCube hd0 M hM C S_lo i).lower k ∧
    (flushCube hd0 M hM C S_lo i).lower k ≤ S_lo k + ((i k).1 : ℝ) * w + τ ∧
    S_lo k + (((i k).1 + 1 : ℕ) : ℝ) * w - τ ≤ (flushCube hd0 M hM C S_lo i).upper k ∧
    (flushCube hd0 M hM C S_lo i).upper k ≤
      S_lo k + (((i k).1 + 1 : ℕ) : ℝ) * w + τ := by
  have _ : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  dsimp only
  set w := brickMaxWidth C
  set τ := (M_max : ℝ) * ε * w
  have hw_pos : 0 < w := brickMaxWidth_pos C hd0
  have hmin_pos : 0 < brickMinWidth C := brickMinWidth_pos C hd0
  have hmin_le : brickMinWidth C ≤ w := brickMinWidth_le_brickMaxWidth C
  have hwidth_ge (x : ∀ k : Fin d, Fin (M k)) : w - ε * w ≤ sortedCubeWidth M hM C x := by
    have h1 : w / brickMinWidth C - 1 ≤ ε := by simpa [brickSizeDiscrepancy_def, w] using hsd
    have h2 := (div_le_iff₀ hmin_pos).mp (by linarith : w / brickMinWidth C ≤ ε + 1)
    have h3 : brickMinWidth C ≤ sortedCubeWidth M hM C x := min_le_sortedCubeWidth M hM C x
    nlinarith
  have hwidth_le (x : ∀ k : Fin d, Fin (M k)) : sortedCubeWidth M hM C x ≤ w :=
    sortedCubeWidth_le_max M hM C x
  let Slt := Finset.univ.filter (fun j : Fin (M k) ↦ j < i k)
  have hcard : (Slt.card : ℝ) = ((i k).1 : ℝ) := by exact_mod_cast card_fin_lt_eq (i k)
  have hsum_lo :
      ((i k).1 : ℝ) * (w - ε * w) ≤
        ∑ j ∈ Slt, sortedCubeWidth M hM C (Function.update i k j) := by
    calc
      ((i k).1 : ℝ) * (w - ε * w) = (Slt.card : ℝ) * (w - ε * w) := by rw [hcard]
      _ = ∑ _j ∈ Slt, (w - ε * w) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Slt, sortedCubeWidth M hM C (Function.update i k j) :=
            Finset.sum_le_sum fun j _ ↦ hwidth_ge _
  have hsum_hi :
      ∑ j ∈ Slt, sortedCubeWidth M hM C (Function.update i k j) ≤ ((i k).1 : ℝ) * w := by
    calc
      ∑ j ∈ Slt, sortedCubeWidth M hM C (Function.update i k j)
          ≤ ∑ _j ∈ Slt, w := Finset.sum_le_sum fun j _ ↦ hwidth_le _
      _ = (Slt.card : ℝ) * w := by simp
      _ = ((i k).1 : ℝ) * w := by rw [hcard]
  have hsh_nn : 0 ≤ tailShift M hM C i k := tailShift_nonneg hM C i k
  have hsh_le : tailShift M hM C i k ≤ τ := by
    have h1 := tailShift_le hd0 hM C hε.le hsd i k
    have h2 : (M k : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr (hM_le k)
    have hεw_nn : 0 ≤ ε * w := mul_nonneg hε.le hw_pos.le
    dsimp [τ]
    nlinarith
  have hik_succ_le : (((i k).1 + 1 : ℕ) : ℝ) * ε * w ≤ τ := by
    have hnat : (i k).1 + 1 ≤ M_max := ((i k).isLt).trans_le (hM_le k)
    have hcast : (((i k).1 + 1 : ℕ) : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr hnat
    dsimp [τ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hε.le) hw_pos.le
  have hik_le : ((i k).1 : ℝ) * ε * w ≤ τ := by
    have : ((i k).1 : ℝ) ≤ (((i k).1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith [mul_nonneg hε.le hw_pos.le]
  have hlo_eq :
      (flushCube hd0 M hM C S_lo i).lower k =
        S_lo k + tailShift M hM C i k +
          ∑ j ∈ Slt, sortedCubeWidth M hM C (Function.update i k j) := rfl
  have hup_eq :
      (flushCube hd0 M hM C S_lo i).upper k =
        (flushCube hd0 M hM C S_lo i).lower k + sortedCubeWidth M hM C i := rfl
  have hCi_ge := hwidth_ge i
  have hCi_le := hwidth_le i
  have hcast_succ : (((i k).1 + 1 : ℕ) : ℝ) * w = ((i k).1 : ℝ) * w + w := by push_cast; ring
  have hmul_sub : ((i k).1 : ℝ) * (w - ε * w) = ((i k).1 : ℝ) * w - ((i k).1 : ℝ) * ε * w := by
    ring
  have hmul_succ :
      (((i k).1 + 1 : ℕ) : ℝ) * ε * w = ((i k).1 : ℝ) * ε * w + ε * w := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma flushCube_lower_ge {d : ℕ} (hd0 : 0 < d) (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (S_lo : Fin d → ℝ)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    S_lo k ≤ (flushCube hd0 M hM C S_lo i).lower k := by
  have hsh_nn := tailShift_nonneg hM C i k
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (M k) ↦ j < i k),
      sortedCubeWidth M hM C (Function.update i k j) :=
    Finset.sum_nonneg fun _ _ ↦ sortedCubeWidth_nonneg M hM C _
  change S_lo k ≤ flushCorner M hM C S_lo i k
  dsimp only [flushCorner]
  linarith

lemma flushCube_upper_le {d : ℕ} (hd0 : 0 < d) (M : Fin d → ℕ) (hM : ∀ k, 1 ≤ M k)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (S_lo : Fin d → ℝ)
    (i : ∀ k : Fin d, Fin (M k)) (k : Fin d) :
    have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
    (flushCube hd0 M hM C S_lo i).upper k ≤ S_lo k + (M k : ℝ) * brickMaxWidth C := by
  have _ : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  let Slt := Finset.univ.filter (fun j : Fin (M k) ↦ j < i k)
  have hnotmem : i k ∉ Slt := by simp [Slt]
  have hsum_le :
      ∑ j ∈ Slt, sortedCubeWidth M hM C (Function.update i k j) + sortedCubeWidth M hM C i ≤
        ∑ r : Fin (M k), sortedCubeWidth M hM C (Function.update i k r) := by
    have hupd_self : Function.update i k (i k) = i := Function.update_eq_self _ _
    have hsum_ins :
        ∑ j ∈ insert (i k) Slt, sortedCubeWidth M hM C (Function.update i k j) =
          ∑ j ∈ Slt, sortedCubeWidth M hM C (Function.update i k j) +
            sortedCubeWidth M hM C i := by
      rw [Finset.sum_insert hnotmem, hupd_self, add_comm]
    rw [← hsum_ins]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      sortedCubeWidth_nonneg M hM C _
  have hdiff_le :
      ∑ r : Fin (M k), sortedCubeWidth M hM C (Function.update i k r) ≤
        ∑ r : Fin (M k), sortedCubeWidth M hM C (hiSliceIdx hM i k r) :=
    Finset.sum_le_sum fun r _ ↦
      sortedCubeWidth_anti_le M hM C (hiSliceIdx_le_update hM i k r)
  have htail_eq :
      tailShift M hM C i k =
        (M k : ℝ) * brickMaxWidth C -
          ∑ r : Fin (M k), sortedCubeWidth M hM C (hiSliceIdx hM i k r) := by
    dsimp only [tailShift]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change flushCorner M hM C S_lo i k + sortedCubeWidth M hM C i ≤ _
  dsimp only [flushCorner]
  linarith

lemma flushCube_cross_cover {d : ℕ} (hd0 : 0 < d) (M : Fin d → ℕ)
    (hM : ∀ k, 1 ≤ M k) (M_max : ℕ) (hM_le : ∀ k, M k ≤ M_max)
    (C : Fin (∏ k : Fin d, M k) → Brick d) (S_lo : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsd : have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩;
      brickSizeDiscrepancy C ≤ ε)
    (hτ_lt : have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩;
      2 * ((M_max : ℝ) * ε * brickMaxWidth C) < brickMaxWidth C)
    (g : ∀ k : Fin d, Fin (M k))
    (hg_strict : ∀ k : Fin d, 0 < (g k).1 ∧ (g k).1 + 1 < M k)
    (x : EuclideanSpace ℝ (Fin d))
    (hx_cell : have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩;
      ∀ k : Fin d,
        S_lo k + ((g k).1 : ℝ) * brickMaxWidth C ≤ x k ∧
        x k ≤ S_lo k + (((g k).1 + 1 : ℕ) : ℝ) * brickMaxWidth C)
    (hx_cross : have : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩;
      ∃ k₀ : Fin d, ∀ k : Fin d, k ≠ k₀ →
        S_lo k + ((g k).1 : ℝ) * brickMaxWidth C +
          (M_max : ℝ) * ε * brickMaxWidth C ≤ x k ∧
        x k ≤ S_lo k + (((g k).1 + 1 : ℕ) : ℝ) * brickMaxWidth C -
          (M_max : ℝ) * ε * brickMaxWidth C) :
    ∃ i : ∀ k : Fin d, Fin (M k), x ∈ (flushCube hd0 M hM C S_lo i).toSet := by
  have _ : Nonempty (Fin (∏ k : Fin d, M k)) := ⟨⟨0, MProd_pos hM⟩⟩
  set w := brickMaxWidth C
  set τ := (M_max : ℝ) * ε * w
  have hw_pos : 0 < w := brickMaxWidth_pos C hd0
  have hM_max_pos : 0 < M_max :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one ((hM ⟨0, hd0⟩).trans (hM_le ⟨0, hd0⟩))
  have hτ_pos : 0 < τ := mul_pos (mul_pos (Nat.cast_pos.mpr hM_max_pos) hε) hw_pos
  obtain ⟨k₀, hk₀_cross⟩ := hx_cross
  let i₀ : ∀ k : Fin d, Fin (M k) := g
  have hb₀ (k : Fin d) :=
    flushCube_lower_upper_bounds hd0 M hM M_max hM_le C S_lo hε hsd i₀ k
  have hk_other (k : Fin d) (hk : k ≠ k₀) :
      (flushCube hd0 M hM C S_lo i₀).lower k ≤ x k ∧
      x k ≤ (flushCube hd0 M hM C S_lo i₀).upper k := by
    have hb := hb₀ k
    have hc := hk₀_cross k hk
    dsimp [i₀] at hb
    exact ⟨hb.2.1.trans hc.1, hc.2.trans hb.2.2.1⟩
  by_cases hlt_lo : x k₀ < (flushCube hd0 M hM C S_lo i₀).lower k₀
  · let i_left := Function.update i₀ k₀ ⟨(g k₀).1 - 1, by have := (hg_strict k₀).1; omega⟩
    refine ⟨i_left, fun k ↦ ?_⟩
    by_cases hmk : k = k₀
    · subst hmk
      have hgk1 : 1 ≤ (g k).1 := (hg_strict k).1
      have hgk_hi : (g k).1 + 1 < M k := (hg_strict k).2
      have hk_lt : (i_left k).1 + 1 < M k := by
        simp only [i_left, Function.update_self]; omega
      have hsucc : i₀ = Function.update i_left k ⟨(i_left k).1 + 1, hk_lt⟩ := by
        ext m; by_cases hm : m = k
        · subst hm; simp only [i_left, Function.update_self]; dsimp [i₀]; omega
        · simp [i_left, Function.update_of_ne hm]
      have hflush := flushCube_succ_eq hd0 M hM C S_lo i_left k hk_lt
      rw [← hsucc] at hflush
      have hbL := flushCube_lower_upper_bounds hd0 M hM M_max hM_le C S_lo hε hsd i_left k
      have hcast_g : (((g k).1 - 1 : ℕ) : ℝ) + 1 = ((g k).1 : ℝ) := by
        have : (g k).1 - 1 + 1 = (g k).1 := Nat.sub_add_cancel hgk1
        exact_mod_cast this
      have hileft_val : ((i_left k).1 : ℝ) = (((g k).1 - 1 : ℕ) : ℝ) := by
        simp [i_left]
      have hlo_le : (flushCube hd0 M hM C S_lo i_left).lower k ≤ x k := by
        have h1 := hbL.2.1
        rw [hileft_val] at h1
        have h2 := (hx_cell k).1
        have hmul : (((g k).1 - 1 : ℕ) : ℝ) * w + w = ((g k).1 : ℝ) * w := by
          calc
            (((g k).1 - 1 : ℕ) : ℝ) * w + w = ((((g k).1 - 1 : ℕ) : ℝ) + 1) * w := by ring
            _ = ((g k).1 : ℝ) * w := by rw [hcast_g]
        linarith [hτ_lt]
      exact ⟨hlo_le, hflush ▸ hlt_lo.le⟩
    · have hbL := flushCube_lower_upper_bounds hd0 M hM M_max hM_le C S_lo hε hsd i_left k
      have hc := hk₀_cross k hmk
      have hik_eq : (i_left k).1 = (g k).1 := by simp [i_left, Function.update_of_ne hmk, i₀]
      rw [hik_eq] at hbL
      exact ⟨hbL.2.1.trans hc.1, hc.2.trans hbL.2.2.1⟩
  · by_cases hgt_hi : (flushCube hd0 M hM C S_lo i₀).upper k₀ < x k₀
    · let i_right := Function.update i₀ k₀ ⟨(g k₀).1 + 1, (hg_strict k₀).2⟩
      refine ⟨i_right, fun k ↦ ?_⟩
      by_cases hmk : k = k₀
      · subst hmk
        have hflush := flushCube_succ_eq hd0 M hM C S_lo i₀ k (hg_strict k).2
        have hbR := flushCube_lower_upper_bounds hd0 M hM M_max hM_le C S_lo hε hsd i_right k
        have hiright_val : ((i_right k).1 + 1 : ℕ) = (g k).1 + 2 := by
          simp only [i_right, Function.update_self]
        have hup_ge : x k ≤ (flushCube hd0 M hM C S_lo i_right).upper k := by
          have h1 := hbR.2.2.1
          rw [hiright_val] at h1
          have h2 := (hx_cell k).2
          have hcast2 : (((g k).1 + 2 : ℕ) : ℝ) * w = (((g k).1 + 1 : ℕ) : ℝ) * w + w := by
            push_cast; ring
          linarith [hτ_lt]
        exact ⟨hflush ▸ hgt_hi.le, hup_ge⟩
      · have hbR := flushCube_lower_upper_bounds hd0 M hM M_max hM_le C S_lo hε hsd i_right k
        have hc := hk₀_cross k hmk
        have hik_eq : (i_right k).1 = (g k).1 := by simp [i_right, Function.update_of_ne hmk, i₀]
        rw [hik_eq] at hbR
        exact ⟨hbR.2.1.trans hc.1, hc.2.trans hbR.2.2.1⟩
    · refine ⟨i₀, fun k ↦ ?_⟩
      by_cases hmk : k = k₀
      · subst hmk; exact ⟨le_of_not_gt hlt_lo, le_of_not_gt hgt_hi⟩
      · exact hk_other k hmk

lemma disjoint_openSet_toSet_of_disjoint_openSet {d : ℕ} (R P : Brick d)
    (h : Disjoint R.openSet P.openSet) : Disjoint R.openSet P.toSet := by
  rw [← Brick.interior_toSet_eq_openSet, ← Brick.interior_toSet_eq_openSet] at h
  rw [Brick.disjoint_interior_iff_exists_coord_sep] at h
  obtain ⟨k, hk⟩ := h
  rw [Set.disjoint_left]
  intro x hxR hxP
  have hxRk := hxR k
  have hxPk := hxP k
  rcases hk with h1 | h2 <;> linarith

lemma weightedSurf_zero_le_of_two_thin {d : ℕ} (hd : 1 < d) (R : Brick d)
    {a W : ℝ} (ha0 : 0 ≤ a) (hW : ∀ k : Fin d, R.sideLen k ≤ W)
    {k₁ k₂ : Fin d} (hk_ne : k₁ ≠ k₂) (ha₁ : R.sideLen k₁ ≤ a) (ha₂ : R.sideLen k₂ ≤ a) :
    R.weightedSurf 0 ≤ a * W ^ (d - 2) := by
  have hd0 : 0 < d := by omega
  let σ : Equiv.Perm (Fin d) := Tuple.sort R.sideLen
  let i₀ : Fin d := ⟨0, hd0⟩
  let i₁ : Fin d := ⟨1, hd⟩
  have hi₁_ne : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ _⟩
  have hsort₁_le : R.sortedSide i₁ ≤ a := by
    by_contra hlt; push Not at hlt
    have h_only_zero (j : Fin d) (hj : R.sideLen (σ j) ≤ a) : j = i₀ := by
      by_contra hj_ne
      have hi₁_le_j : i₁ ≤ j := Fin.mk_le_mk.mpr
        (by have := Fin.val_ne_of_ne hj_ne; dsimp [i₀] at this; omega)
      have hle : R.sortedSide i₁ ≤ R.sideLen (σ j) :=
        Tuple.monotone_sort R.sideLen hi₁_le_j
      linarith
    have h1 := h_only_zero (σ.symm k₁) (by simpa using ha₁)
    have h2 := h_only_zero (σ.symm k₂) (by simpa using ha₂)
    exact hk_ne (σ.symm.injective (h1.trans h2.symm))
  rw [R.weightedSurf_eq_of_pos 0 hd0, Real.rpow_zero, one_mul]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) R.sortedSide hi₁_mem]
  have hcard : ((Finset.univ.erase i₀).erase i₁).card = d - 2 := by
    rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_fin]
    omega
  have hprod_le : ∏ i ∈ (Finset.univ.erase i₀).erase i₁, R.sortedSide i ≤ W ^ (d - 2) := by
    calc
      ∏ i ∈ (Finset.univ.erase i₀).erase i₁, R.sortedSide i
          ≤ ∏ _i ∈ (Finset.univ.erase i₀).erase i₁, W :=
            Finset.prod_le_prod₀ (fun i _ ↦ R.sortedSide_nonneg i) (fun i _ ↦ hW (σ i))
      _ = W ^ (d - 2) := by rw [Finset.prod_const, hcard]
  exact mul_le_mul hsort₁_le hprod_le (Finset.prod_nonneg fun i _ ↦ R.sortedSide_nonneg i) ha0

lemma cell_restricted_remainderPartition {d : ℕ} {ι : Type*} [Fintype ι]
    (G : Brick d) (P : ι → Brick d) (hP : IsBrickPacking P) :
    let I_G : Finset ι :=
      @Finset.filter ι (fun n : ι ↦ ¬ Disjoint G.openSet (P n).openSet) (Classical.decPred _)
        Finset.univ
    ∃ (m_G : ℕ) (B_G : Fin m_G → Brick d),
      m_G ≤ (2 * I_G.card + 1) ^ d ∧
      (∀ j : Fin m_G, (B_G j).toSet ⊆ G.toSet) ∧
      (∀ (j : Fin m_G) (n : ι), Disjoint (B_G j).openSet (P n).openSet) ∧
      Pairwise (fun j₁ j₂ : Fin m_G ↦ Disjoint (B_G j₁).openSet (B_G j₂).openSet) ∧
      (G.toSet ⊆ (⋃ n : ι, (P n).toSet) ∪ (⋃ j : Fin m_G, (B_G j).toSet)) ∧
      (∀ (j : Fin m_G) (k : Fin d), (B_G j).sideLen k ≤ G.sideLen k) := by
  dsimp only
  let I_G : Finset ι :=
    @Finset.filter ι (fun n : ι ↦ ¬ Disjoint G.openSet (P n).openSet) (Classical.decPred _)
      Finset.univ
  have hoverlap (q : I_G) (k : Fin d) :
      max (G.lower k) ((P q.1).lower k) < min (G.upper k) ((P q.1).upper k) := by
    have hnd : ¬ Disjoint G.openSet (P q.1).openSet :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp q.2 |>.2
    by_contra hle; push Not at hle
    apply hnd
    rw [← Brick.interior_toSet_eq_openSet, ← Brick.interior_toSet_eq_openSet,
      Brick.disjoint_interior_iff_exists_coord_sep]
    refine ⟨k, ?_⟩
    rcases min_le_iff.mp hle with h1 | h2
    · rcases le_max_iff.mp h1 with h3 | h4
      · exact absurd h3 (not_le_of_gt (G.lower_lt_upper k))
      · exact Or.inl h4
    · rcases le_max_iff.mp h2 with h3 | h4
      · exact Or.inr h3
      · exact absurd h4 (not_le_of_gt ((P q.1).lower_lt_upper k))
  let Q : I_G → Brick d := fun q ↦
    ⟨fun k ↦ max (G.lower k) ((P q.1).lower k),
     fun k ↦ min (G.upper k) ((P q.1).upper k),
     fun k ↦ hoverlap q k⟩
  have hQ_toSet (q : I_G) : (Q q).toSet = G.toSet ∩ (P q.1).toSet := by
    ext x
    simp only [Brick.mem_toSet, Set.mem_inter_iff, Q, max_le_iff, le_min_iff]
    exact ⟨fun h ↦ ⟨fun k ↦ ⟨(h k).1.1, (h k).2.1⟩, fun k ↦ ⟨(h k).1.2, (h k).2.2⟩⟩,
      fun ⟨hG, hP⟩ k ↦ ⟨⟨(hG k).1, (hP k).1⟩, ⟨(hG k).2, (hP k).2⟩⟩⟩
  have hQ_openSet (q : I_G) : (Q q).openSet = G.openSet ∩ (P q.1).openSet := by
    ext x
    simp only [Brick.mem_openSet, Set.mem_inter_iff, Q, max_lt_iff, lt_min_iff]
    exact ⟨fun h ↦ ⟨fun k ↦ ⟨(h k).1.1, (h k).2.1⟩, fun k ↦ ⟨(h k).1.2, (h k).2.2⟩⟩,
      fun ⟨hG, hP⟩ k ↦ ⟨⟨(hG k).1, (hP k).1⟩, ⟨(hG k).2, (hP k).2⟩⟩⟩
  have hQ_in : IsBrickPackingIn Q G.toSet := by
    refine ⟨fun q₁ q₂ hne ↦ ?_, fun q ↦ by rw [hQ_toSet]; exact Set.inter_subset_left⟩
    simp only [Brick.interior_toSet_eq_openSet, hQ_openSet]
    have hPq := hP (fun h ↦ hne (Subtype.ext h))
    simp only [Brick.interior_toSet_eq_openSet] at hPq
    exact hPq.mono Set.inter_subset_right Set.inter_subset_right
  obtain ⟨m_G, B_G, hm_le, hpart_G, hB_side⟩ := exists_grid_remainderPartition G Q hQ_in
  simp only [Fintype.card_coe] at hm_le
  refine ⟨m_G, B_G, hm_le, ?_, ?_, ?_, ?_, hB_side⟩
  · intro j; exact hpart_G.1.2 (Sum.inr j)
  · intro j n
    have hB_open_sub : (B_G j).openSet ⊆ G.openSet := by
      have hsub : (B_G j).openSet ⊆ G.toSet :=
        (Brick.openSet_subset_toSet _).trans (hpart_G.1.2 (Sum.inr j))
      simpa [Brick.interior_toSet_eq_openSet] using interior_maximal hsub (Brick.isOpen_openSet _)
    by_cases hnd : Disjoint G.openSet (P n).openSet
    · exact hnd.mono_left hB_open_sub
    · have hn : n ∈ I_G :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ n, hnd⟩
      have hdisj := hpart_G.1.1 (show Sum.inr j ≠ Sum.inl ⟨n, hn⟩ by simp)
      simp only [Sum.elim_inr, Sum.elim_inl, Brick.interior_toSet_eq_openSet, hQ_openSet] at hdisj
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hxB hxP
      exact hdisj hxB ⟨hB_open_sub hxB, hxP⟩
  · intro j₁ j₂ hne
    have hdisj := hpart_G.1.1 (fun h ↦ hne (Sum.inr.inj h))
    simpa only [Sum.elim_inr, Brick.interior_toSet_eq_openSet] using hdisj
  · rw [hpart_G.2]
    refine Set.union_subset_union_left _ (Set.iUnion_subset fun q ↦ ?_)
    rw [hQ_toSet]
    exact Set.inter_subset_right.trans (Set.subset_iUnion (fun n ↦ (P n).toSet) q.1)

end Papers.arxiv_2204_06038
