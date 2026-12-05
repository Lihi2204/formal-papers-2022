module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.TopologicalStability
public import Papers.arxiv_2204_06649.GromovHausdorffPrelims
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Rigidity.Descent

/-!
# Closure Gromov–Hausdorff Note and Hyperbolic Toral Cat Map Example

This module formalizes the closure invariance Note (`pGHstable1.tex:1280`) and Example 1
(hyperbolic toral automorphisms and Arnold's cat map on `EuclideanTorus 2`) from Section 4 of
`arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological Stability for non-compact metric
spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo Osorio Acevedo) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».ghApproxDist_closure_eq_zero`,
  `Papers.«arxiv-2204.06649».pointedGHApproxDist_closure_eq_zero`,
  `Papers.«arxiv-2204.06649».intrinsicGHDist_closure_eq_zero`,
  `Papers.«arxiv-2204.06649».tendsto_ghApproxDist_closedIntervalSeq`,
  `Papers.«arxiv-2204.06649».tendstoPointedGHApprox_closedIntervalSeq`: zero Gromov–Hausdorff
  distance between any subspace `s` and `closure s`, and closed-interval convergence to non-closed
  `(0, 1)`.
- `Papers.«arxiv-2204.06649».catToralHomeomorph`,
  `Papers.«arxiv-2204.06649».isTopologicalAnosov_catToralHomeomorph`,
  `Papers.«arxiv-2204.06649».isTopologicallyStable_catToralHomeomorph`,
  `Papers.«arxiv-2204.06649».isTopologicallyGHStable_catToralHomeomorph`,
  `Papers.«arxiv-2204.06649».isCTopologicallyStable_catToralHomeomorph`,
  `Papers.«arxiv-2204.06649».isCTopologicallyGHStable_catToralHomeomorph`,
  `Papers.«arxiv-2204.06649».isBoundedDiamPointedGHStable_catToralHomeomorph_zero`: Arnold's cat
  map on `Dynamics.EuclideanTorus 2` and its topological, Gromov–Hausdorff, and pointed
  Gromov–Hausdorff stability properties.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 4:
  Note on non-closed limits and closure GH distance (L1280) and Example 1 (L1282–1294).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric Dynamics
open scoped Topology ENNReal

/-! ### Note on non-closed Gromov–Hausdorff limits and closure zero-distance invariance -/

/-- Every subset `s` of a pseudometric space has zero approximation Gromov–Hausdorff distance to
its closure `closure s`. -/
theorem ghApproxDist_closure_eq_zero {E : Type*} [PseudoMetricSpace E] (s : Set E) :
    ghApproxDist s (closure s) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (ghApproxDist_nonneg s (closure s))
  rw [zero_add, ghApproxDist_def]
  classical
  let i : s → closure s := fun a ↦ ⟨a.1, subset_closure a.2⟩
  let j : closure s → s := fun y ↦
    ⟨(Metric.mem_closure_iff.mp y.2 (δ / 3) (by positivity)).choose,
      (Metric.mem_closure_iff.mp y.2 (δ / 3) (by positivity)).choose_spec.1⟩
  have hj_dist : ∀ y : closure s, dist (j y).1 y.1 < δ / 3 := fun y ↦ by
    rw [dist_comm]
    exact (Metric.mem_closure_iff.mp y.2 (δ / 3) (by positivity)).choose_spec.2
  have hi : IsGHApprox δ i := by
    refine isGHApprox_iff.mpr ⟨hδ,
      (edistortionOn_le_of_forall (c := 0) fun a₁ _ a₂ _ ↦ by simp [i, Subtype.dist_eq]).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hδ),
      eq_univ_of_forall fun y ↦ ?_⟩
    obtain ⟨a, ha, hya⟩ := Metric.mem_closure_iff.mp y.2 δ hδ
    exact mem_epsTube_iff.mpr ⟨i ⟨a, ha⟩, mem_range_self _, hya⟩
  have hj : IsGHApprox δ j := by
    refine isGHApprox_iff.mpr ⟨hδ, ?_, eq_univ_of_forall fun a ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 2 * (δ / 3)) fun y₁ _ y₂ _ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr (by linarith))
      change |dist (j y₁).1 (j y₂).1 - dist y₁.1 y₂.1| ≤ _
      have ht₁ := dist_triangle4 (j y₁).1 y₁.1 y₂.1 (j y₂).1
      have ht₂ := dist_triangle4 y₁.1 (j y₁).1 (j y₂).1 y₂.1
      rw [dist_comm y₂.1 (j y₂).1] at ht₁
      rw [dist_comm y₁.1 (j y₁).1] at ht₂
      rw [abs_le]
      exact ⟨by linarith [hj_dist y₁, hj_dist y₂], by linarith [hj_dist y₁, hj_dist y₂]⟩
    · let y : closure s := ⟨a.1, subset_closure a.2⟩
      exact mem_epsTube_iff.mpr ⟨j y, mem_range_self _, by
        change dist a.1 (j y).1 < δ
        rw [dist_comm]
        exact (hj_dist y).trans (by linarith)⟩
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hδ, ⟨i, hi⟩, ⟨j, hj⟩⟩

/-- For any basepoint `x ∈ s`, the pointed spaces `(s, x)` and `(closure s, x)` have zero pointed
Gromov–Hausdorff distance. -/
theorem pointedGHApproxDist_closure_eq_zero {E : Type*} [PseudoMetricSpace E] {s : Set E}
    {x : E} (hx : x ∈ s) :
    pointedGHApproxDist (⟨x, hx⟩ : s) (⟨x, subset_closure hx⟩ : closure s) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (pointedGHApproxDist_nonneg _ _)
  rw [zero_add, pointedGHApproxDist_def]
  classical
  let x₀ : s := ⟨x, hx⟩
  let y₀ : closure s := ⟨x, subset_closure hx⟩
  let i : s → closure s := fun a ↦ ⟨a.1, subset_closure a.2⟩
  let j : closure s → s := fun y ↦
    if y = y₀ then x₀ else
      ⟨(Metric.mem_closure_iff.mp y.2 (δ / 3) (by positivity)).choose,
        (Metric.mem_closure_iff.mp y.2 (δ / 3) (by positivity)).choose_spec.1⟩
  have hj_dist : ∀ y : closure s, dist (j y).1 y.1 < δ / 3 := fun y ↦ by
    dsimp [j]
    split_ifs with hy
    · subst hy; simp only [x₀, y₀, dist_self]; exact div_pos hδ (by norm_num)
    · rw [dist_comm]
      exact (Metric.mem_closure_iff.mp y.2 (δ / 3) (by positivity)).choose_spec.2
  have hi : IsPointedGHApprox δ x₀ y₀ i := by
    refine isPointedGHApprox_iff.mpr ⟨hδ, rfl,
      (edistortionOn_le_of_forall (c := 0) fun a₁ _ a₂ _ ↦ by simp [i, Subtype.dist_eq]).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hδ),
      fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hy
    obtain ⟨a, ha, hya⟩ := Metric.mem_closure_iff.mp y.2 δ hδ
    have ha_ball : (⟨a, ha⟩ : s) ∈ Metric.ball x₀ (1 / δ) := by
      rw [Metric.mem_ball]
      change dist a x < 1 / δ
      have hyx : dist y.1 x < 1 / δ - δ := hy
      linarith [dist_triangle a y.1 x, dist_comm y.1 a]
    exact mem_epsTube_iff.mpr ⟨i ⟨a, ha⟩, ⟨⟨a, ha⟩, ha_ball, rfl⟩, hya⟩
  have hj : IsPointedGHApprox δ y₀ x₀ j := by
    refine isPointedGHApprox_iff.mpr ⟨hδ, by simp [j], ?_, fun a ha ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 2 * (δ / 3)) fun y₁ _ y₂ _ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr (by linarith))
      change |dist (j y₁).1 (j y₂).1 - dist y₁.1 y₂.1| ≤ _
      have ht₁ := dist_triangle4 (j y₁).1 y₁.1 y₂.1 (j y₂).1
      have ht₂ := dist_triangle4 y₁.1 (j y₁).1 (j y₂).1 y₂.1
      rw [dist_comm y₂.1 (j y₂).1] at ht₁
      rw [dist_comm y₁.1 (j y₁).1] at ht₂
      rw [abs_le]
      exact ⟨by linarith [hj_dist y₁, hj_dist y₂], by linarith [hj_dist y₁, hj_dist y₂]⟩
    · rw [Metric.mem_ball] at ha
      let y : closure s := ⟨a.1, subset_closure a.2⟩
      have hy_ball : y ∈ Metric.ball y₀ (1 / δ) := by
        rw [Metric.mem_ball]
        have ha' : dist a.1 x < 1 / δ - δ := ha
        change dist a.1 x < 1 / δ
        linarith
      exact mem_epsTube_iff.mpr ⟨j y, ⟨y, hy_ball, rfl⟩, by
        change dist a.1 (j y).1 < δ
        rw [dist_comm]
        exact (hj_dist y).trans (by linarith)⟩
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hδ, ⟨i, hi⟩, ⟨j, hj⟩⟩

/-- Every subset `s` of a metric space has zero intrinsic Gromov–Hausdorff distance to `closure s`.
-/
theorem intrinsicGHDist_closure_eq_zero {E : Type*} [MetricSpace E] (s : Set E) :
    intrinsicGHDist s (closure s) = 0 := by
  rw [intrinsicGHDist_def]
  have hhd0 : Metric.hausdorffDist s (closure s) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) Metric.hausdorffDist_nonneg
    rw [zero_add]
    exact Metric.hausdorffDist_le_of_mem_dist hδ.le
      (fun a ha ↦ ⟨a, subset_closure ha, by simp [hδ.le]⟩)
      (fun y hy ↦ let ⟨a, ha, hya⟩ := Metric.mem_closure_iff.mp hy δ hδ; ⟨a, ha, hya.le⟩)
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ (Z : Type _) (_ : MetricSpace Z)
      (φ : s → Z) (ψ : closure s → Z),
      Isometry φ ∧ Isometry ψ ∧ r = Metric.hausdorffDist (range φ) (range ψ)} :=
    ⟨E, inferInstance, Subtype.val, Subtype.val, isometry_subtype_coe, isometry_subtype_coe,
      by simp [hhd0]⟩
  have hge : ∀ b ∈ {r : ℝ | ∃ (Z : Type _) (_ : MetricSpace Z)
      (φ : s → Z) (ψ : closure s → Z),
      Isometry φ ∧ Isometry ψ ∧ r = Metric.hausdorffDist (range φ) (range ψ)}, (0 : ℝ) ≤ b := by
    rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact Metric.hausdorffDist_nonneg
  exact le_antisymm (csInf_le ⟨0, hge⟩ hmem) (le_csInf ⟨0, hmem⟩ hge)

/-- Sequence of closed compact subintervals `[1 / (n + 3), 1 - 1 / (n + 3)]` converging in
Gromov–Hausdorff distance to the non-closed open interval `(0, 1)`. -/
def closedIntervalSeq (n : ℕ) : Set ℝ :=
  Set.Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))

/-- Each `closedIntervalSeq n` is closed in `ℝ`. -/
theorem closedIntervalSeq_isClosed (n : ℕ) : IsClosed (closedIntervalSeq n) := isClosed_Icc

/-- Each `closedIntervalSeq n` is compact. -/
theorem closedIntervalSeq_compactSpace (n : ℕ) : CompactSpace (closedIntervalSeq n) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The limit subspace `Set.Ioo (0 : ℝ) 1` is not closed in `ℝ`. -/
theorem not_isClosed_Ioo_zero_one : ¬ IsClosed (Set.Ioo (0 : ℝ) 1) := by
  intro hcl
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  rw [hcl.closure_eq] at h0
  exact lt_irrefl (0 : ℝ) h0.1

/-- The closure of `Set.Ioo (0 : ℝ) 1` in `ℝ` is `Set.Icc (0 : ℝ) 1`. -/
theorem closure_Ioo_zero_one : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
  closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)

private lemma closedIntervalSeq_bounds (n : ℕ) :
    0 < 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) ≤ 1 / 3 ∧
      1 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle3 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3
  exact ⟨by positivity, hle3, by linarith⟩

/-- The closed intervals `closedIntervalSeq n` converge to the non-closed interval `(0, 1)` in
`ghApproxDist`. -/
theorem tendsto_ghApproxDist_closedIntervalSeq :
    Tendsto (fun n ↦ ghApproxDist (closedIntervalSeq n) (Set.Ioo (0 : ℝ) 1)) atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, ghApproxDist (closedIntervalSeq n) (Set.Ioo (0 : ℝ) 1) ≤
      2 * (1 / ((n : ℝ) + 3)) + 1 / ((n : ℝ) + 3) := fun n ↦ by
    set a : ℝ := 1 / ((n : ℝ) + 3)
    obtain ⟨ha_pos, ha_3, ha_le⟩ := closedIntervalSeq_bounds n
    set ε : ℝ := 2 * a + a
    have hε_pos : 0 < ε := by positivity
    let i : closedIntervalSeq n → Set.Ioo (0 : ℝ) 1 := fun p ↦
      ⟨p.1, ⟨by linarith [p.2.1], by linarith [p.2.2]⟩⟩
    let j : Set.Ioo (0 : ℝ) 1 → closedIntervalSeq n := fun q ↦
      ⟨max a (min (1 - a) q.1), ⟨le_max_left _ _, max_le ha_le (min_le_left _ _)⟩⟩
    have hj_dist : ∀ q : Set.Ioo (0 : ℝ) 1, dist (j q).1 q.1 ≤ a := fun q ↦ by
      change |max a (min (1 - a) q.1) - q.1| ≤ a
      rw [abs_le]
      rcases le_total q.1 a with hq1 | hq1
      · have hmin : min (1 - a) q.1 = q.1 := min_eq_right (by linarith)
        rw [hmin, max_eq_left hq1]
        exact ⟨by linarith [q.2.1], by linarith [q.2.1]⟩
      · rcases le_total q.1 (1 - a) with hq2 | hq2
        · rw [min_eq_right hq2, max_eq_right hq1, sub_self]
          exact ⟨by linarith, ha_pos.le⟩
        · rw [min_eq_left hq2, max_eq_right ha_le]
          exact ⟨by linarith [q.2.2], by linarith⟩
    have hi : IsGHApprox ε i := by
      refine isGHApprox_iff.mpr ⟨hε_pos,
        (edistortionOn_le_of_forall (c := 0) fun p₁ _ p₂ _ ↦ by simp [i, Subtype.dist_eq]).trans_lt
          (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hε_pos),
        eq_univ_of_forall fun q ↦ ?_⟩
      refine mem_epsTube_iff.mpr ⟨i (j q), mem_range_self _, ?_⟩
      change dist q.1 (j q).1 < ε
      rw [dist_comm]
      exact (hj_dist q).trans_lt (by dsimp [ε]; linarith)
    have hj : IsGHApprox ε j := by
      refine isGHApprox_iff.mpr ⟨hε_pos, ?_, eq_univ_of_forall fun p ↦ ?_⟩
      · refine (edistortionOn_le_of_forall (c := 2 * a) fun q₁ _ q₂ _ ↦ ?_).trans_lt
          (ENNReal.ofReal_lt_ofReal_iff hε_pos |>.mpr (by dsimp [ε]; linarith))
        change |dist (j q₁).1 (j q₂).1 - dist q₁.1 q₂.1| ≤ 2 * a
        have ht₁ := dist_triangle4 (j q₁).1 q₁.1 q₂.1 (j q₂).1
        have ht₂ := dist_triangle4 q₁.1 (j q₁).1 (j q₂).1 q₂.1
        rw [dist_comm q₂.1 (j q₂).1] at ht₁
        rw [dist_comm q₁.1 (j q₁).1] at ht₂
        rw [abs_le]
        exact ⟨by linarith [hj_dist q₁, hj_dist q₂], by linarith [hj_dist q₁, hj_dist q₂]⟩
      · refine mem_epsTube_iff.mpr ⟨j (i p), mem_range_self _, ?_⟩
        change dist p.1 (j (i p)).1 < ε
        have hfix : (j (i p)).1 = p.1 := by
          change max a (min (1 - a) p.1) = p.1
          rw [min_eq_right p.2.2, max_eq_right p.2.1]
        rw [hfix, dist_self]
        exact hε_pos
    rw [ghApproxDist_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hε_pos, ⟨i, hi⟩, ⟨j, hj⟩⟩
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 3)) + 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr
        fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring
    simpa using (hinv.const_mul 2).add hinv
  exact squeeze_zero (fun n ↦ ghApproxDist_nonneg _ _) hle hlim

/-- Basepoint `1 / 2` in `closedIntervalSeq n`. -/
def closedIntervalMidPt (n : ℕ) : closedIntervalSeq n :=
  ⟨1 / 2, ⟨by linarith [(closedIntervalSeq_bounds n).2.1],
    by linarith [(closedIntervalSeq_bounds n).2.1]⟩⟩

/-- Pointed Gromov–Hausdorff convergence `(closedIntervalSeq n, 1 / 2) → ((0, 1), 1 / 2)`. -/
theorem tendstoPointedGHApprox_closedIntervalSeq :
    TendstoPointedGHApprox closedIntervalMidPt (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1) := by
  rw [tendstoPointedGHApprox_iff]
  have hle : ∀ n : ℕ, pointedGHApproxDist (closedIntervalMidPt n)
      (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1) ≤ 3 * (1 / ((n : ℝ) + 3)) := fun n ↦ by
    set a : ℝ := 1 / ((n : ℝ) + 3)
    obtain ⟨ha_pos, ha_3, ha_le⟩ := closedIntervalSeq_bounds n
    set ε : ℝ := 3 * a
    have hε_pos : 0 < ε := by positivity
    let x₀ := closedIntervalMidPt n
    let y₀ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    let i : closedIntervalSeq n → Set.Ioo (0 : ℝ) 1 := fun p ↦
      ⟨p.1, ⟨by linarith [p.2.1], by linarith [p.2.2]⟩⟩
    let j : Set.Ioo (0 : ℝ) 1 → closedIntervalSeq n := fun q ↦
      ⟨max a (min (1 - a) q.1), ⟨le_max_left _ _, max_le ha_le (min_le_left _ _)⟩⟩
    have hj_dist : ∀ q : Set.Ioo (0 : ℝ) 1, dist (j q).1 q.1 ≤ a := fun q ↦ by
      change |max a (min (1 - a) q.1) - q.1| ≤ a
      rw [abs_le]
      rcases le_total q.1 a with hq1 | hq1
      · rw [min_eq_right (by linarith), max_eq_left hq1]
        exact ⟨by linarith [q.2.1], by linarith [q.2.1]⟩
      · rcases le_total q.1 (1 - a) with hq2 | hq2
        · rw [min_eq_right hq2, max_eq_right hq1, sub_self]; exact ⟨by linarith, ha_pos.le⟩
        · rw [min_eq_left hq2, max_eq_right ha_le]; exact ⟨by linarith [q.2.2], by linarith⟩
    have hj_y0 : j y₀ = x₀ := by
      apply Subtype.ext
      change max a (min (1 - a) (1 / 2 : ℝ)) = 1 / 2
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hi : IsPointedGHApprox ε x₀ y₀ i := by
      refine isPointedGHApprox_iff.mpr ⟨hε_pos, rfl,
        (edistortionOn_le_of_forall (c := 0) fun p₁ _ p₂ _ ↦ by simp [i, Subtype.dist_eq]).trans_lt
          (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hε_pos),
        fun q hq ↦ ?_⟩
      rw [Metric.mem_ball] at hq
      have hjq_ball : j q ∈ Metric.ball x₀ (1 / ε) := by
        rw [Metric.mem_ball]
        change dist (j q).1 (1 / 2 : ℝ) < 1 / ε
        have hq' : dist q.1 (1 / 2 : ℝ) < 1 / ε - ε := hq
        linarith [dist_triangle (j q).1 q.1 (1 / 2 : ℝ), hj_dist q]
      exact mem_epsTube_iff.mpr ⟨i (j q), ⟨j q, hjq_ball, rfl⟩, by
        change dist q.1 (j q).1 < ε
        rw [dist_comm]
        exact (hj_dist q).trans_lt (by dsimp [ε]; linarith)⟩
    have hj : IsPointedGHApprox ε y₀ x₀ j := by
      refine isPointedGHApprox_iff.mpr ⟨hε_pos, hj_y0, ?_, fun p hp ↦ ?_⟩
      · refine (edistortionOn_le_of_forall (c := 2 * a) fun q₁ _ q₂ _ ↦ ?_).trans_lt
          (ENNReal.ofReal_lt_ofReal_iff hε_pos |>.mpr (by dsimp [ε]; linarith))
        change |dist (j q₁).1 (j q₂).1 - dist q₁.1 q₂.1| ≤ 2 * a
        have ht₁ := dist_triangle4 (j q₁).1 q₁.1 q₂.1 (j q₂).1
        have ht₂ := dist_triangle4 q₁.1 (j q₁).1 (j q₂).1 q₂.1
        rw [dist_comm q₂.1 (j q₂).1] at ht₁
        rw [dist_comm q₁.1 (j q₁).1] at ht₂
        rw [abs_le]
        exact ⟨by linarith [hj_dist q₁, hj_dist q₂], by linarith [hj_dist q₁, hj_dist q₂]⟩
      · rw [Metric.mem_ball] at hp
        have hip_ball : i p ∈ Metric.ball y₀ (1 / ε) := by
          rw [Metric.mem_ball]
          have hp' : dist p.1 (1 / 2 : ℝ) < 1 / ε - ε := hp
          change dist p.1 (1 / 2 : ℝ) < 1 / ε
          linarith
        exact mem_epsTube_iff.mpr ⟨j (i p), ⟨i p, hip_ball, rfl⟩, by
          change dist p.1 (j (i p)).1 < ε
          have hfix : (j (i p)).1 = p.1 := by
            change max a (min (1 - a) p.1) = p.1
            rw [min_eq_right p.2.2, max_eq_right p.2.1]
          rw [hfix, dist_self]
          exact hε_pos⟩
    rw [pointedGHApproxDist_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hε_pos, ⟨i, hi⟩, ⟨j, hj⟩⟩
  have hlim : Tendsto (fun n : ℕ ↦ 3 * (1 / ((n : ℝ) + 3))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr
        fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring
    simpa using hinv.const_mul 3
  exact squeeze_zero (fun n ↦ pointedGHApproxDist_nonneg _ _) hle hlim

/-- `Set.Ioo (0 : ℝ) 1` has zero approximation Gromov–Hausdorff distance to its closure
`Set.Icc (0 : ℝ) 1`. -/
theorem ghApproxDist_Ioo_closure_eq_zero :
    ghApproxDist (Set.Ioo (0 : ℝ) 1) (closure (Set.Ioo (0 : ℝ) 1)) = 0 :=
  ghApproxDist_closure_eq_zero _

/-- `Set.Ioo (0 : ℝ) 1` has zero intrinsic Gromov–Hausdorff distance to its closure
`Set.Icc (0 : ℝ) 1`. -/
theorem intrinsicGHDist_Ioo_closure_eq_zero :
    intrinsicGHDist (Set.Ioo (0 : ℝ) 1) (closure (Set.Ioo (0 : ℝ) 1)) = 0 :=
  intrinsicGHDist_closure_eq_zero _

/-! ### Hyperbolic toral automorphisms and Arnold's cat map -/

/-- Every Euclidean-hyperbolic integer matrix `A` induces a `𝒞(𝕋^d)`-expansive toral
automorphism. -/
theorem isCExpansive_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : Dynamics.IsEuclideanHyperbolicMatrix A) :
    IsCExpansive (Dynamics.toralAuto hA.abs_det_eq_one) :=
  isCExpansive_of_isTwoSidedExpansive hA.isTwoSidedExpansive_toralAuto

/-- Every Euclidean-hyperbolic integer matrix `A` induces a toral automorphism with the
`𝒞(𝕋^d)`-shadowing property. -/
theorem hasCShadowing_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : Dynamics.IsEuclideanHyperbolicMatrix A) :
    Dynamics.HasTopologicalShadowing (Dynamics.toralAuto hA.abs_det_eq_one).toEquiv :=
  hasCShadowing_of_hasTwoSidedShadowing hA.hasTwoSidedShadowing_toralAuto

/-- Every hyperbolic toral automorphism satisfies Walters' compact topological stability. -/
theorem isTopologicallyStable_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : Dynamics.IsEuclideanHyperbolicMatrix A) :
    IsTopologicallyStable (Dynamics.toralAuto hA.abs_det_eq_one) :=
  isTopologicallyStable_of_expansive_shadowing hA.isTwoSidedExpansive_toralAuto
    hA.hasTwoSidedShadowing_toralAuto

/-- Every hyperbolic toral automorphism satisfies Arbieto–Morales compact Gromov–Hausdorff
topological stability. -/
theorem isTopologicallyGHStable_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : Dynamics.IsEuclideanHyperbolicMatrix A) :
    IsTopologicallyGHStable (Dynamics.toralAuto hA.abs_det_eq_one) :=
  isTopologicallyGHStable_of_expansive_shadowing hA.isTwoSidedExpansive_toralAuto
    hA.hasTwoSidedShadowing_toralAuto

/-- Every hyperbolic toral automorphism satisfies Lee–Nguyen–Yang variable-scale topological
stability. -/
theorem isCTopologicallyStable_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : Dynamics.IsEuclideanHyperbolicMatrix A) :
    IsCTopologicallyStable (Dynamics.toralAuto hA.abs_det_eq_one) :=
  isCTopologicallyStable_of_isCExpansive_hasCShadowing (isCExpansive_toralAuto hA)
    (hasCShadowing_toralAuto hA)

/-- Every hyperbolic toral automorphism satisfies variable-scale pointed Gromov–Hausdorff
topological stability at every basepoint `x : EuclideanTorus d`. -/
theorem isCTopologicallyGHStable_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : Dynamics.IsEuclideanHyperbolicMatrix A) (x : Dynamics.EuclideanTorus d) :
    IsCTopologicallyGHStable x (Dynamics.toralAuto hA.abs_det_eq_one) :=
  isCTopologicallyGHStable_of_isCExpansive_hasCShadowing x (isCExpansive_toralAuto hA)
    (hasCShadowing_toralAuto hA)

/-- Every hyperbolic toral automorphism satisfies bounded-diameter pointed Gromov–Hausdorff
topological stability at every basepoint `x : EuclideanTorus d`. -/
theorem isBoundedDiamPointedGHStable_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : Dynamics.IsEuclideanHyperbolicMatrix A) (x : Dynamics.EuclideanTorus d) :
    IsBoundedDiamPointedGHStable x (Dynamics.toralAuto hA.abs_det_eq_one) :=
  isBoundedDiamPointedGHStable_of_expansive_shadowing x hA.isTwoSidedExpansive_toralAuto
    hA.hasTwoSidedShadowing_toralAuto

/-- Arnold's hyperbolic cat map automorphism `T_A : 𝕋² ≃ₜ 𝕋²` induced by `!![2, 1; 1, 1]`. -/
def catToralHomeomorph : Dynamics.EuclideanTorus 2 ≃ₜ Dynamics.EuclideanTorus 2 :=
  Dynamics.toralAuto Dynamics.abs_det_catMap

/-- Unfolding lemma for `catToralHomeomorph`. -/
theorem catToralHomeomorph_def :
    catToralHomeomorph = Dynamics.toralAuto Dynamics.abs_det_catMap := rfl

/-- Action of `catToralHomeomorph` on quotient representatives in `EuclideanTorus 2`. -/
@[simp, grind =]
theorem catToralHomeomorph_mk (v : EuclideanSpace ℝ (Fin 2)) :
    catToralHomeomorph (Dynamics.euclideanTorusMk 2 v) =
      Dynamics.euclideanTorusMk 2 (Dynamics.euclideanMatrixCLM TauCeti.catMap v) :=
  Dynamics.toralAuto_mk Dynamics.abs_det_catMap v

/-- Arnold's cat map is a topological Anosov homeomorphism on `𝕋²`. -/
theorem isTopologicalAnosov_catToralHomeomorph :
    Dynamics.IsTopologicalAnosov catToralHomeomorph :=
  Dynamics.isEuclideanHyperbolicMatrix_catMap.isTopologicalAnosov_toralAuto

/-- Arnold's cat map is two-sided expansive on `𝕋²`. -/
theorem isTwoSidedExpansive_catToralHomeomorph :
    Dynamics.IsTwoSidedExpansive catToralHomeomorph :=
  Dynamics.isTwoSidedExpansive_toralAuto_catMap

/-- Arnold's cat map has the two-sided pseudo-orbit tracing property on `𝕋²`. -/
theorem hasTwoSidedShadowing_catToralHomeomorph :
    Dynamics.HasTwoSidedShadowing catToralHomeomorph :=
  Dynamics.isEuclideanHyperbolicMatrix_catMap.hasTwoSidedShadowing_toralAuto

/-- Arnold's cat map is `𝒞(𝕋²)`-expansive. -/
theorem isCExpansive_catToralHomeomorph : IsCExpansive catToralHomeomorph :=
  isCExpansive_toralAuto Dynamics.isEuclideanHyperbolicMatrix_catMap

/-- Arnold's cat map has the `𝒞(𝕋²)`-shadowing property. -/
theorem hasCShadowing_catToralHomeomorph :
    Dynamics.HasTopologicalShadowing catToralHomeomorph.toEquiv :=
  hasCShadowing_toralAuto Dynamics.isEuclideanHyperbolicMatrix_catMap

/-- Arnold's cat map is topologically stable in Walters' sense. -/
theorem isTopologicallyStable_catToralHomeomorph : IsTopologicallyStable catToralHomeomorph :=
  isTopologicallyStable_toralAuto Dynamics.isEuclideanHyperbolicMatrix_catMap

/-- Arnold's cat map is Gromov–Hausdorff topologically stable in the sense of Arbieto–Morales. -/
theorem isTopologicallyGHStable_catToralHomeomorph :
    IsTopologicallyGHStable catToralHomeomorph :=
  isTopologicallyGHStable_toralAuto Dynamics.isEuclideanHyperbolicMatrix_catMap

/-- Arnold's cat map is `𝒞(𝕋²)`-topologically stable. -/
theorem isCTopologicallyStable_catToralHomeomorph :
    IsCTopologicallyStable catToralHomeomorph :=
  isCTopologicallyStable_toralAuto Dynamics.isEuclideanHyperbolicMatrix_catMap

/-- Arnold's cat map is variable-scale pointed Gromov–Hausdorff topologically stable at every
basepoint `x : EuclideanTorus 2`. -/
theorem isCTopologicallyGHStable_catToralHomeomorph (x : Dynamics.EuclideanTorus 2) :
    IsCTopologicallyGHStable x catToralHomeomorph :=
  isCTopologicallyGHStable_toralAuto Dynamics.isEuclideanHyperbolicMatrix_catMap x

/-- Arnold's cat map is bounded-diameter pointed Gromov–Hausdorff topologically stable at `0`. -/
theorem isBoundedDiamPointedGHStable_catToralHomeomorph_zero :
    IsBoundedDiamPointedGHStable 0 catToralHomeomorph :=
  isBoundedDiamPointedGHStable_toralAuto Dynamics.isEuclideanHyperbolicMatrix_catMap 0

end Papers.arxiv_2204_06649
