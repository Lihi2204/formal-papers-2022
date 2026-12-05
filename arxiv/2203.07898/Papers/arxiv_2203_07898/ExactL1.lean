module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Sándor Kisfaludi-Bak,
   Marvin Künnemann, Dániel Marx, André Nusser, "Dynamic Time Warping Under Translation:
   Approximation Guided by Space-Filling Curves", arXiv:2203.07898,
   https://arxiv.org/abs/2203.07898. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07898.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Pi

/-!
# Exact Algorithms for DTW Under Translation in `L_1` (and `L_∞` in `ℝ^2`)

This module formalizes Appendix B (`sec:exact_l1`, `main.tex:546-595`) and Theorem 1
(`main.tex:154-158`) of Bringmann–Kisfaludi-Bak–Künnemann–Marx–Nusser (`arXiv:2203.07898`).

## Main definitions

* `Papers.arxiv_2203_07898.l1CoordDiffs`, `Papers.arxiv_2203_07898.l1CandidateGrid`:
  the grid of candidate translations whose `k`-th coordinate lies in
  `{π_i[k] - σ_j[k] | i ∈ [n], j ∈ [m]}`.
* `Papers.arxiv_2203_07898.exactL1DTWT`:
  exact `O((nm)^{d+1})` algorithm computing `d_DTW^T(π, σ)` under `L_1` in `ℝ^d`.
* `Papers.arxiv_2203_07898.linfToL1Map`, `Papers.arxiv_2203_07898.exactLinf2DDTWT`:
  exact `O((nm)^3)` (`O(n^6)` for `n = m`) algorithm under `L_∞` in `ℝ^2` via rotation by `π/4`
  and scaling by `1/√2`.

## Main results

* `Papers.arxiv_2203_07898.exists_l1_corner_minimizer` (`lem:l1_structure`, `main.tex:556-562`):
  some global minimizer `τ*` of `τ ↦ d_DTW(π, σ + τ)` in `L_1` lies in `l1CandidateGrid π σ`.
* `Papers.arxiv_2203_07898.exactL1DTWT_correct`,
  `Papers.arxiv_2203_07898.exactL1DTWT_time_le` (`main.tex:577-579`),
  `Papers.arxiv_2203_07898.exactL1DTWT_time_le_equal` (`main.tex:154-156`),
  `Papers.arxiv_2203_07898.exactL1DTWT_time_le_constCoords` (`main.tex:588-589`):
  exactness and running-time bounds `O((nm)^{d+1})`, `O(n^{2(d+1)})`, and `O(|C|^{2d} nm)`.
* `Papers.arxiv_2203_07898.exactLinf2DDTWT_correct`,
  `Papers.arxiv_2203_07898.exactLinf2DDTWT_time_le`:
  exactness and `O((nm)^3)` (`O(n^6)`) bound for `L_∞` in `ℝ^2`.
-/

public section

namespace Papers.arxiv_2203_07898

open Cslib.Algorithms.Lean (TimeM)
open scoped ENNReal

/-! ### Candidate translation grid for `L_1` -/

/-- The finite set of coordinate differences `{π_i[k] - σ_j[k] | i ∈ Fin n, j ∈ Fin m}` along
coordinate `k`. -/
noncomputable def l1CoordDiffs {d n m : ℕ}
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (k : Fin d) : Finset ℝ := by
  classical
  exact Finset.univ.image fun p : Fin n × Fin m => π p.1 k - σ p.2 k

theorem mem_l1CoordDiffs {d n m : ℕ}
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (k : Fin d) (i : Fin n) (j : Fin m) :
    π i k - σ j k ∈ l1CoordDiffs π σ k := by
  classical
  unfold l1CoordDiffs
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

theorem l1CoordDiffs_nonempty {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (k : Fin d) :
    (l1CoordDiffs π σ k).Nonempty :=
  ⟨π ⟨0, hn⟩ k - σ ⟨0, hm⟩ k, mem_l1CoordDiffs π σ k ⟨0, hn⟩ ⟨0, hm⟩⟩

theorem card_l1CoordDiffs_le {d n m : ℕ}
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (k : Fin d) :
    (l1CoordDiffs π σ k).card ≤ n * m := by
  classical
  unfold l1CoordDiffs
  calc
    (Finset.univ.image fun p : Fin n × Fin m => π p.1 k - σ p.2 k).card ≤
        (Finset.univ : Finset (Fin n × Fin m)).card := Finset.card_image_le
    _ = n * m := by simp [Fintype.card_prod]

/-- When all coordinates of `π` and `σ` belong to a finite set `C`, each coordinate difference set
has cardinality at most `|C|^2` (`main.tex:588`). -/
theorem card_l1CoordDiffs_le_of_subset {d n m : ℕ}
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (C : Finset ℝ)
    (hπ : ∀ i k, π i k ∈ C) (hσ : ∀ j k, σ j k ∈ C) (k : Fin d) :
    (l1CoordDiffs π σ k).card ≤ C.card ^ 2 := by
  classical
  have hsub : l1CoordDiffs π σ k ⊆ (C ×ˢ C).image (fun p : ℝ × ℝ => p.1 - p.2) := by
    intro x hx
    unfold l1CoordDiffs at hx
    rcases Finset.mem_image.mp hx with ⟨⟨i, j⟩, _, rfl⟩
    exact Finset.mem_image.mpr ⟨(π i k, σ j k), Finset.mem_product.mpr ⟨hπ i k, hσ j k⟩, rfl⟩
  calc
    (l1CoordDiffs π σ k).card ≤ ((C ×ˢ C).image (fun p : ℝ × ℝ => p.1 - p.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (C ×ˢ C).card := Finset.card_image_le
    _ = C.card ^ 2 := by simp [Finset.card_product, sq]

/-- The finite candidate grid of corners `{ τ | ∀ k, τ k ∈ l1CoordDiffs π σ k }`
(`main.tex:559-561`). -/
noncomputable def l1CandidateGrid {d n m : ℕ}
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) : Finset (LpPoint d 1) := by
  classical
  exact (Fintype.piFinset (l1CoordDiffs π σ)).image (WithLp.toLp 1)

theorem mem_l1CandidateGrid_iff {d n m : ℕ}
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (τ : LpPoint d 1) :
    τ ∈ l1CandidateGrid π σ ↔ ∀ k : Fin d, τ k ∈ l1CoordDiffs π σ k := by
  classical
  unfold l1CandidateGrid
  simp only [Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩ k
    exact hf k
  · intro h
    exact ⟨WithLp.ofLp τ, h, rfl⟩

theorem l1CandidateGrid_nonempty {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) :
    (l1CandidateGrid π σ).Nonempty := by
  refine ⟨WithLp.toLp 1 (fun k => π ⟨0, hn⟩ k - σ ⟨0, hm⟩ k), ?_⟩
  rw [mem_l1CandidateGrid_iff]
  intro k
  exact mem_l1CoordDiffs π σ k ⟨0, hn⟩ ⟨0, hm⟩

/-- The candidate grid has at most `(nm)^d` corners (`main.tex:581`). -/
theorem card_l1CandidateGrid_le {d n m : ℕ}
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) :
    (l1CandidateGrid π σ).card ≤ (n * m) ^ d := by
  classical
  unfold l1CandidateGrid
  calc
    ((Fintype.piFinset (l1CoordDiffs π σ)).image (WithLp.toLp 1)).card ≤
        (Fintype.piFinset (l1CoordDiffs π σ)).card := Finset.card_image_le
    _ = ∏ k : Fin d, (l1CoordDiffs π σ k).card := Fintype.card_piFinset _
    _ ≤ ∏ _k : Fin d, (n * m) := by
      gcongr with k _
      exact card_l1CoordDiffs_le π σ k
    _ = (n * m) ^ d := by simp

/-- When all coordinates lie in `C`, the candidate grid has at most `|C|^{2d}` corners
(`main.tex:588`). -/
theorem card_l1CandidateGrid_le_of_subset {d n m : ℕ}
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (C : Finset ℝ)
    (hπ : ∀ i k, π i k ∈ C) (hσ : ∀ j k, σ j k ∈ C) :
    (l1CandidateGrid π σ).card ≤ C.card ^ (2 * d) := by
  classical
  unfold l1CandidateGrid
  calc
    ((Fintype.piFinset (l1CoordDiffs π σ)).image (WithLp.toLp 1)).card ≤
        (Fintype.piFinset (l1CoordDiffs π σ)).card := Finset.card_image_le
    _ = ∏ k : Fin d, (l1CoordDiffs π σ k).card := Fintype.card_piFinset _
    _ ≤ ∏ _k : Fin d, C.card ^ 2 := by
      gcongr with k _
      exact card_l1CoordDiffs_le_of_subset π σ C hπ hσ k
    _ = C.card ^ (2 * d) := by simp [pow_mul]

/-! ### Proof of Lemma `lem:l1_structure` (`main.tex:556-575`) -/

/-- Replace the `k₀`-th coordinate of `τ` by `t`. -/
private def updateCoord {d : ℕ} (τ : LpPoint d 1) (k₀ : Fin d) (t : ℝ) : LpPoint d 1 := by
  classical
  exact WithLp.toLp 1 (Function.update (WithLp.ofLp τ) k₀ t)

private theorem updateCoord_apply_same {d : ℕ} (τ : LpPoint d 1) (k₀ : Fin d) (t : ℝ) :
    updateCoord τ k₀ t k₀ = t := by
  classical
  simp [updateCoord]

private theorem updateCoord_apply_ne {d : ℕ} (τ : LpPoint d 1) {k₀ k : Fin d} (hk : k ≠ k₀)
    (t : ℝ) :
    updateCoord τ k₀ t k = τ k := by
  classical
  simp [updateCoord, hk]

/-- If `|p - t'| ≤ |p - t|` for every difference `p ∈ l1CoordDiffs π σ k₀`, then updating
coordinate `k₀` to `t'` cannot increase `d_DTW`. -/
private theorem dtw_updateCoord_le_of_forall_abs_le {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (τ : LpPoint d 1)
    (k₀ : Fin d) (t' : ℝ)
    (h : ∀ p ∈ l1CoordDiffs π σ k₀, |p - t'| ≤ |p - τ k₀|) :
    dtw π (translateCurve σ (updateCoord τ k₀ t')) ≤ dtw π (translateCurve σ τ) := by
  obtain ⟨T, hT⟩ := exists_optimal_traversal hn hm π (translateCurve σ τ)
  rw [← hT]
  refine (dtw_le_traversalCost _ _ T).trans ?_
  rw [traversalCost_eq_sum, traversalCost_eq_sum]
  refine List.sum_le_sum fun p _ => ?_
  rw [norm_lp_one_eq_sum, norm_lp_one_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k = k₀
  · subst hk
    have hmem := mem_l1CoordDiffs π σ k p.1 p.2
    have heq1 : (π p.1 - translateCurve σ (updateCoord τ k t') p.2) k =
      (π p.1 k - σ p.2 k) - t' := by
      simp [translateCurve_apply, updateCoord_apply_same]; ring
    have heq2 : (π p.1 - translateCurve σ τ p.2) k = (π p.1 k - σ p.2 k) - τ k := by
      simp [translateCurve_apply]; ring
    rw [heq1, heq2]
    exact h _ hmem
  · have heq : (π p.1 - translateCurve σ (updateCoord τ k₀ t') p.2) k =
        (π p.1 - translateCurve σ τ p.2) k := by
      simp [translateCurve_apply, updateCoord_apply_ne τ hk]
    rw [heq]

/-- For a single coordinate `k₀`, we can snap `τ k₀` into `l1CoordDiffs π σ k₀` without
increasing `d_DTW(π, σ + τ)`. -/
private theorem exists_updateCoord_mem_dtw_le {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (τ : LpPoint d 1) (k₀ : Fin d) :
    ∃ t' ∈ l1CoordDiffs π σ k₀,
      dtw π (translateCurve σ (updateCoord τ k₀ t')) ≤ dtw π (translateCurve σ τ) := by
  classical
  let X := l1CoordDiffs π σ k₀
  have hX : X.Nonempty := l1CoordDiffs_nonempty hn hm π σ k₀
  by_cases hmem : τ k₀ ∈ X
  · refine ⟨τ k₀, hmem, ?_⟩
    have heq : updateCoord τ k₀ (τ k₀) = τ := by
      ext k
      by_cases hk : k = k₀
      · subst hk; exact updateCoord_apply_same τ k (τ k)
      · exact updateCoord_apply_ne τ hk (τ k₀)
    rw [heq]
  · let a := X.min' hX
    let b := X.max' hX
    by_cases hlt_a : τ k₀ < a
    · refine ⟨a, X.min'_mem hX, dtw_updateCoord_le_of_forall_abs_le hn hm π σ τ k₀ a fun p hp => ?_⟩
      have hpa : a ≤ p := X.min'_le p hp
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · by_cases hgt_b : b < τ k₀
      · refine ⟨b, X.max'_mem hX,
        dtw_updateCoord_le_of_forall_abs_le hn hm π σ τ k₀ b fun p hp => ?_⟩
        have hpb : p ≤ b := X.le_max' p hp
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · -- `a ≤ τ k₀ ≤ b` and `τ k₀ ∉ X`: strictly between two consecutive elements `x < τ k₀ < x'`.
        have ha_lt : a < τ k₀ :=
          lt_of_le_of_ne (not_lt.mp hlt_a) (fun h => hmem (h ▸ X.min'_mem hX))
        have hb_gt : τ k₀ < b :=
          lt_of_le_of_ne (not_lt.mp hgt_b) (fun h => hmem (h ▸ X.max'_mem hX))
        let L := X.filter (· < τ k₀)
        let R := X.filter (τ k₀ < ·)
        have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨X.min'_mem hX, ha_lt⟩⟩
        have hR : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨X.max'_mem hX, hb_gt⟩⟩
        let x := L.max' hL
        let x' := R.min' hR
        have hx_mem : x ∈ X := (Finset.mem_filter.mp (L.max'_mem hL)).1
        have hx_lt : x < τ k₀ := (Finset.mem_filter.mp (L.max'_mem hL)).2
        have hx'_mem : x' ∈ X := (Finset.mem_filter.mp (R.min'_mem hR)).1
        have hx'_gt : τ k₀ < x' := (Finset.mem_filter.mp (R.min'_mem hR)).2
        have hno_between : ∀ p ∈ X, p ≤ x ∨ x' ≤ p := fun p hp => by
          rcases lt_trichotomy p (τ k₀) with h1 | h2 | h3
          · exact Or.inl (L.le_max' p (Finset.mem_filter.mpr ⟨hp, h1⟩))
          · exact absurd (h2 ▸ hp) hmem
          · exact Or.inr (R.min'_le p (Finset.mem_filter.mpr ⟨hp, h3⟩))
        let lam : ℝ := (τ k₀ - x) / (x' - x)
        have hdiff_pos : 0 < x' - x := by linarith
        have hlam_pos : 0 ≤ lam := div_nonneg (by linarith) hdiff_pos.le
        have hlam_le : lam ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
        have hcomb : τ k₀ = (1 - lam) * x + lam * x' := by
          dsimp [lam]
          field_simp [hdiff_pos.ne']
          ring
        have hpt_affine : ∀ (i : Fin n) (j : Fin m),
            ‖π i - translateCurve σ τ j‖ =
              (1 - lam) * ‖π i - translateCurve σ (updateCoord τ k₀ x) j‖ +
                lam * ‖π i - translateCurve σ (updateCoord τ k₀ x') j‖ := fun i j => by
          rw [norm_lp_one_eq_sum, norm_lp_one_eq_sum, norm_lp_one_eq_sum,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = k₀
          · subst hk
            have hp_mem : π i k - σ j k ∈ X := mem_l1CoordDiffs π σ k i j
            have h1 : (π i - translateCurve σ τ j) k = (π i k - σ j k) - τ k := by
              simp [translateCurve_apply]; ring
            have h2 : (π i - translateCurve σ (updateCoord τ k x) j) k =
                (π i k - σ j k) - x := by
              simp [translateCurve_apply, updateCoord_apply_same]; ring
            have h3 : (π i - translateCurve σ (updateCoord τ k x') j) k =
                (π i k - σ j k) - x' := by
              simp [translateCurve_apply, updateCoord_apply_same]; ring
            rw [h1, h2, h3]
            rcases hno_between (π i k - σ j k) hp_mem with hle | hge
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
                abs_of_nonpos (by linarith), hcomb]
              ring
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
                abs_of_nonneg (by linarith), hcomb]
              ring
          · have h2 : (π i - translateCurve σ (updateCoord τ k₀ x) j) k =
                (π i - translateCurve σ τ j) k := by
              simp [translateCurve_apply, updateCoord_apply_ne τ hk]
            have h3 : (π i - translateCurve σ (updateCoord τ k₀ x') j) k =
                (π i - translateCurve σ τ j) k := by
              simp [translateCurve_apply, updateCoord_apply_ne τ hk]
            rw [h2, h3]
            ring
        obtain ⟨T, hT⟩ := exists_optimal_traversal hn hm π (translateCurve σ τ)
        have hcost_eq : traversalCost π (translateCurve σ τ) T =
            (1 - lam) * traversalCost π (translateCurve σ (updateCoord τ k₀ x)) T +
              lam * traversalCost π (translateCurve σ (updateCoord τ k₀ x')) T := by
          rw [traversalCost_eq_sum, traversalCost_eq_sum, traversalCost_eq_sum]
          induction T.cells with
          | nil => simp
          | cons q l ih =>
            simp only [List.map_cons, List.sum_cons, ih, hpt_affine q.1 q.2]
            ring
        have hle_comb :
            (1 - lam) * dtw π (translateCurve σ (updateCoord τ k₀ x)) +
              lam * dtw π (translateCurve σ (updateCoord τ k₀ x')) ≤
                dtw π (translateCurve σ τ) := by
          have hx_le := dtw_le_traversalCost π (translateCurve σ (updateCoord τ k₀ x)) T
          have hx'_le := dtw_le_traversalCost π (translateCurve σ (updateCoord τ k₀ x')) T
          rw [← hT, hcost_eq]
          nlinarith
        by_cases hcmp : dtw π (translateCurve σ (updateCoord τ k₀ x)) ≤
            dtw π (translateCurve σ (updateCoord τ k₀ x'))
        · refine ⟨x, hx_mem, ?_⟩
          nlinarith
        · refine ⟨x', hx'_mem, ?_⟩
          nlinarith

/-- Snap any translation `τ` to a corner in `l1CandidateGrid π σ` without increasing `d_DTW`. -/
theorem exists_l1_corner_le {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (τ : LpPoint d 1) :
    ∃ τ' ∈ l1CandidateGrid π σ,
      dtw π (translateCurve σ τ') ≤ dtw π (translateCurve σ τ) := by
  suffices h : ∀ r : ℕ, r ≤ d → ∀ τ₀ : LpPoint d 1,
      (∀ k : Fin d, k.val < r → τ₀ k ∈ l1CoordDiffs π σ k) →
      ∃ τ' : LpPoint d 1,
        (∀ k : Fin d, τ' k ∈ l1CoordDiffs π σ k) ∧
        dtw π (translateCurve σ τ') ≤ dtw π (translateCurve σ τ₀) by
    obtain ⟨τ', hmem, hle⟩ := h 0 (Nat.zero_le d) τ (fun k hk => by omega)
    exact ⟨τ', (mem_l1CandidateGrid_iff π σ τ').mpr hmem, hle⟩
  intro r hr
  induction hrem : d - r generalizing r with
  | zero =>
    intro τ₀ hτ₀
    exact ⟨τ₀, fun k => hτ₀ k (by omega), le_rfl⟩
  | succ rem ih =>
    intro τ₀ hτ₀
    have hr_lt : r < d := by omega
    let k₀ : Fin d := ⟨r, hr_lt⟩
    obtain ⟨t', ht'_mem, ht'_le⟩ := exists_updateCoord_mem_dtw_le hn hm π σ τ₀ k₀
    have hnext : ∀ k : Fin d, k.val < r + 1 → updateCoord τ₀ k₀ t' k ∈ l1CoordDiffs π σ k := by
      intro k hk
      by_cases hkeq : k = k₀
      · subst hkeq
        rwa [updateCoord_apply_same]
      · rw [updateCoord_apply_ne τ₀ hkeq]
        have hne : k.val ≠ r := fun heq => hkeq (Fin.ext heq)
        exact hτ₀ k (by omega)
    obtain ⟨τ', hτ'_mem, hτ'_le⟩ := ih (r + 1) (by omega) (by omega) (updateCoord τ₀ k₀ t') hnext
    exact ⟨τ', hτ'_mem, hτ'_le.trans ht'_le⟩

/-- **Lemma `lem:l1_structure` (`main.tex:556-562`)**:
For curves `π, σ` in `ℝ^d` under the `L_1` norm, some global minimizer `τ*` of
`τ ↦ d_DTW(π, σ + τ)` lies in the corner grid `l1CandidateGrid π σ`. -/
theorem exists_l1_corner_minimizer {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) :
    ∃ τ ∈ l1CandidateGrid π σ, dtw π (translateCurve σ τ) = dtwt π σ := by
  obtain ⟨τ₀, hτ₀⟩ := exists_optimal_translation_lp hn hm π σ
  obtain ⟨τ', hτ'_mem, hτ'_le⟩ := exists_l1_corner_le hn hm π σ τ₀
  refine ⟨τ', hτ'_mem, le_antisymm ?_ (dtwt_le_dtw hn hm π σ τ')⟩
  rwa [← hτ₀]

/-! ### Exact `O((nm)^{d+1})` algorithm for `L_1` (`main.tex:154-156, 577-590`) -/

/-- The exact `L_1` DTW-under-translation algorithm (`main.tex:577-582`):
evaluates `dtwDP` at every corner in `l1CandidateGrid π σ` and takes the minimum, tracking
the total number of elementary DP operations (`3 * n * m` per corner) in `TimeM`. -/
noncomputable def exactL1DTWT {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) : TimeM ℕ ℝ :=
  let G := l1CandidateGrid π σ
  let hG := l1CandidateGrid_nonempty hn hm π σ
  ⟨G.inf' hG (fun τ => dtwDP hn hm (fun p => ‖π p.1 - (σ p.2 + τ)‖)),
    G.card * (3 * n * m)⟩

/-- Exactness of `exactL1DTWT`: its return value equals `d_DTW^T(π, σ)` (`main.tex:577-582`). -/
theorem exactL1DTWT_correct {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) :
    (exactL1DTWT hn hm π σ).ret = dtwt π σ := by
  unfold exactL1DTWT
  dsimp only
  apply le_antisymm
  · obtain ⟨τ, hτ_mem, hτ_eq⟩ := exists_l1_corner_minimizer hn hm π σ
    rw [← hτ_eq, ← dtwDP_eq_dtw hn hm π (translateCurve σ τ)]
    exact Finset.inf'_le (fun τ => dtwDP hn hm (fun p => ‖π p.1 - (σ p.2 + τ)‖)) hτ_mem
  · refine Finset.le_inf' _ _ fun τ _ => ?_
    change dtwt π σ ≤ dtwDP hn hm (fun p => ‖π p.1 - translateCurve σ τ p.2‖)
    rw [dtwDP_eq_dtw hn hm π (translateCurve σ τ)]
    exact dtwt_le_dtw hn hm π σ τ

/-- **Appendix B Theorem (`main.tex:577-579`)**:
`exactL1DTWT` runs in time `≤ 3 * (nm)^{d+1}` (`O((nm)^{d+1})`). -/
theorem exactL1DTWT_time_le {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) :
    (exactL1DTWT hn hm π σ).time ≤ 3 * (n * m) ^ (d + 1) := by
  unfold exactL1DTWT
  dsimp only
  calc
    (l1CandidateGrid π σ).card * (3 * n * m) ≤ (n * m) ^ d * (3 * n * m) :=
      Nat.mul_le_mul_right _ (card_l1CandidateGrid_le π σ)
    _ = 3 * (n * m) ^ (d + 1) := by rw [pow_succ]; ring

/-- **Introduction Theorem 1 (`main.tex:154-156`)**:
for curves of length `n` in `ℝ^d` under `L_1`, `exactL1DTWT` solves DTW under translation exactly
in time `≤ 3 * n^{2(d+1)}` (`O(n^{2(d+1)})`). -/
theorem exactL1DTWT_time_le_equal {d n : ℕ} (hn : 0 < n)
    (π σ : Curve (LpPoint d 1) n) :
    (exactL1DTWT hn hn π σ).ret = dtwt π σ ∧
      (exactL1DTWT hn hn π σ).time ≤ 3 * n ^ (2 * (d + 1)) := by
  refine ⟨exactL1DTWT_correct hn hn π σ, ?_⟩
  have h := exactL1DTWT_time_le hn hn π σ
  have hpow : (n * n) ^ (d + 1) = n ^ (2 * (d + 1)) := by
    rw [← sq, ← pow_mul]
  rwa [hpow] at h

/-- **Section B.2 (`main.tex:584-590`)**:
when all coordinates of `π` and `σ` lie in a finite set `C`, `exactL1DTWT` runs in time
`≤ 3 * |C|^{2d} * (nm)` (`O(|C|^{2d} nm)`). -/
theorem exactL1DTWT_time_le_constCoords {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint d 1) n) (σ : Curve (LpPoint d 1) m) (C : Finset ℝ)
    (hπ : ∀ i k, π i k ∈ C) (hσ : ∀ j k, σ j k ∈ C) :
    (exactL1DTWT hn hm π σ).time ≤ 3 * C.card ^ (2 * d) * (n * m) := by
  unfold exactL1DTWT
  dsimp only
  calc
    (l1CandidateGrid π σ).card * (3 * n * m) ≤ C.card ^ (2 * d) * (3 * n * m) :=
      Nat.mul_le_mul_right _ (card_l1CandidateGrid_le_of_subset π σ C hπ hσ)
    _ = 3 * C.card ^ (2 * d) * (n * m) := by ring

/-! ### Exact `O((nm)^3)` (`O(n^6)`) algorithm for `L_∞` in `ℝ^2` (`main.tex:157, 549`) -/

/-- The isometric linear equivalence `(ℝ^2, L_∞) → (ℝ^2, L_1)` given by rotation by `π/4` and
scaling by `1/√2`: `(x, y) ↦ ((x + y) / 2, (x - y) / 2)`. -/
noncomputable def linfToL1Map (v : LpPoint 2 ⊤) : LpPoint 2 1 :=
  WithLp.toLp 1 (fun k : Fin 2 => if k = 0 then (v 0 + v 1) / 2 else (v 0 - v 1) / 2)

/-- Inverse of `linfToL1Map`: `(u, w) ↦ (u + w, u - w)`. -/
def l1ToLinfMap (u : LpPoint 2 1) : LpPoint 2 ⊤ :=
  WithLp.toLp ⊤ (fun k : Fin 2 => if k = 0 then u 0 + u 1 else u 0 - u 1)

theorem linfToL1Map_add (u v : LpPoint 2 ⊤) :
    linfToL1Map (u + v) = linfToL1Map u + linfToL1Map v := by
  ext k
  fin_cases k <;> simp [linfToL1Map] <;> ring

theorem linfToL1Map_sub (u v : LpPoint 2 ⊤) :
    linfToL1Map (u - v) = linfToL1Map u - linfToL1Map v := by
  ext k
  fin_cases k <;> simp [linfToL1Map] <;> ring

theorem linfToL1Map_l1ToLinfMap (u : LpPoint 2 1) :
    linfToL1Map (l1ToLinfMap u) = u := by
  ext k
  fin_cases k <;> simp [linfToL1Map, l1ToLinfMap]

theorem l1ToLinfMap_linfToL1Map (v : LpPoint 2 ⊤) :
    l1ToLinfMap (linfToL1Map v) = v := by
  ext k
  fin_cases k <;> simp [linfToL1Map, l1ToLinfMap] <;> ring

/-- `linfToL1Map` preserves norms: `‖linfToL1Map v‖_1 = ‖v‖_∞`. -/
theorem norm_linfToL1Map (v : LpPoint 2 ⊤) : ‖linfToL1Map v‖ = ‖v‖ := by
  rw [norm_lp_one_eq_sum, PiLp.norm_eq_ciSup, Fin.sum_univ_two]
  have hciSup : (⨆ i : Fin 2, ‖v i‖) = max |v 0| |v 1| := by
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [Real.norm_eq_abs]
      · simp [Real.norm_eq_abs]
    · refine max_le ?_ ?_
      · simpa [Real.norm_eq_abs] using
          le_ciSup (f := fun i : Fin 2 => ‖v i‖) (Set.finite_range _).bddAbove (0 : Fin 2)
      · simpa [Real.norm_eq_abs] using
          le_ciSup (f := fun i : Fin 2 => ‖v i‖) (Set.finite_range _).bddAbove (1 : Fin 2)
  rw [hciSup]
  simp only [linfToL1Map, WithLp.ofLp_toLp, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), max_def]
  rcases abs_cases (v 0 + v 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (v 0 - v 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (v 0) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases (v 1) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    split_ifs <;> linarith

/-- Note (`main.tex:157, 549`): rotating by `π/2` and scaling by `1/√2` maps `(1, 0)` to
`(0, 1/√2)`, whose `L_1` norm is `1/√2 ≠ 1 = ‖(1, 0)‖_∞`. The correct rotation angle is `π/4`
(implemented in `linfToL1Map`). -/
theorem rotHalfPiScale_ne_linf_norm :
    let v : LpPoint 2 ⊤ := WithLp.toLp ⊤ (fun k : Fin 2 => if k = 0 then 1 else 0)
    let rot : LpPoint 2 1 := WithLp.toLp 1 (fun k : Fin 2 =>
      if k = 0 then -v 1 / Real.sqrt 2 else v 0 / Real.sqrt 2)
    ‖rot‖ ≠ ‖v‖ := by
  intro v rot
  have hv : ‖v‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    apply le_antisymm
    · refine ciSup_le fun i => ?_; fin_cases i <;> simp [v]
    · simpa [v] using
        le_ciSup (f := fun i : Fin 2 => ‖v i‖) (Set.finite_range _).bddAbove (0 : Fin 2)
  have hrot : ‖rot‖ = 1 / Real.sqrt 2 := by
    rw [norm_lp_one_eq_sum, Fin.sum_univ_two]
    simp [rot, v, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  rw [hv, hrot]
  intro heq
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [heq]
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

/-- Exact `O((nm)^3)` (`O(n^6)`) algorithm for DTW under translation in `ℝ^2` under the `L_∞` norm
(`main.tex:157, 549`). -/
noncomputable def exactLinf2DDTWT {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint 2 ⊤) n) (σ : Curve (LpPoint 2 ⊤) m) : TimeM ℕ ℝ :=
  exactL1DTWT hn hm (fun i => linfToL1Map (π i)) (fun j => linfToL1Map (σ j))

theorem exactLinf2DDTWT_correct {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint 2 ⊤) n) (σ : Curve (LpPoint 2 ⊤) m) :
    (exactLinf2DDTWT hn hm π σ).ret = dtwt π σ := by
  unfold exactLinf2DDTWT
  rw [exactL1DTWT_correct]
  have hdtw : ∀ τ : LpPoint 2 ⊤,
      dtw (fun i => linfToL1Map (π i))
        (translateCurve (fun j => linfToL1Map (σ j)) (linfToL1Map τ)) =
      dtw π (translateCurve σ τ) := fun τ => by
    have hcost : ∀ T : Traversal n m,
        traversalCost (fun i => linfToL1Map (π i))
          (translateCurve (fun j => linfToL1Map (σ j)) (linfToL1Map τ)) T =
        traversalCost π (translateCurve σ τ) T := fun T => by
      rw [traversalCost_eq_sum, traversalCost_eq_sum]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [translateCurve_apply, ← linfToL1Map_add, ← linfToL1Map_sub, norm_linfToL1Map]
    obtain ⟨T1, hT1⟩ := exists_optimal_traversal hn hm (fun i => linfToL1Map (π i))
      (translateCurve (fun j => linfToL1Map (σ j)) (linfToL1Map τ))
    obtain ⟨T2, hT2⟩ := exists_optimal_traversal hn hm π (translateCurve σ τ)
    apply le_antisymm
    · rw [← hT2, ← hcost T2]
      exact dtw_le_traversalCost _ _ T2
    · rw [← hT1, hcost T1]
      exact dtw_le_traversalCost _ _ T1
  obtain ⟨u1, hu1⟩ := exists_optimal_translation_lp hn hm (fun i => linfToL1Map (π i))
    (fun j => linfToL1Map (σ j))
  obtain ⟨τ2, hτ2⟩ := exists_optimal_translation_lp hn hm π σ
  apply le_antisymm
  · rw [← hτ2, ← hdtw τ2]
    exact dtwt_le_dtw hn hm _ _ (linfToL1Map τ2)
  · rw [← hu1]
    have h := hdtw (l1ToLinfMap u1)
    rw [linfToL1Map_l1ToLinfMap] at h
    rw [h]
    exact dtwt_le_dtw hn hm π σ (l1ToLinfMap u1)

theorem exactLinf2DDTWT_time_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (π : Curve (LpPoint 2 ⊤) n) (σ : Curve (LpPoint 2 ⊤) m) :
    (exactLinf2DDTWT hn hm π σ).time ≤ 3 * (n * m) ^ 3 :=
  exactL1DTWT_time_le hn hm _ _

theorem exactLinf2DDTWT_time_le_equal {n : ℕ} (hn : 0 < n)
    (π σ : Curve (LpPoint 2 ⊤) n) :
    (exactLinf2DDTWT hn hn π σ).ret = dtwt π σ ∧
      (exactLinf2DDTWT hn hn π σ).time ≤ 3 * n ^ 6 := by
  refine ⟨exactLinf2DDTWT_correct hn hn π σ, ?_⟩
  have h := exactLinf2DDTWT_time_le hn hn π σ
  simpa [show (n * n) ^ 3 = n ^ 6 by ring] using h

end Papers.arxiv_2203_07898
