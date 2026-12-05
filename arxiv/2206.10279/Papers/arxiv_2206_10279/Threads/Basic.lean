module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Hájek, Andrés Quilis, "A complete
   metric space without non-trivial separable Lipschitz retracts", arXiv:2206.10279,
   https://arxiv.org/abs/2206.10279, DOI: https://doi.org/10.1016/j.jfa.2023.109941. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Threads, Subthreads, and Lipschitz Maps Between Threads

This module formalizes the foundational theory of $\mathbb{R}$-threads, subthreads, extended
intervals, gaps, and Lipschitz maps between threads from Section 2 (Subsections 2.1–2.3,
excluding the diagonal non-existence theorem) of Petr Hájek and Andrés Quilis, *A complete metric
space without non-trivial separable Lipschitz retracts* (`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `threadDist`, `RThread`, `RThread.Point`: $\mathbb{R}$-threads of length $l$ and width $a$
  ($0 < a \le l$), endowed with `threadDist`, induced linear order, `CompactSpace`,
  `CompleteSpace`, `OrderTopology`, `SeparableSpace`, and `RThread.valEquiv`.
- `RThread.subthread`, `RThread.subthreadIso`: closed subthreads $[p, q]_T$ and their
  order-preserving isometric equivalence with `(T.subthread p q hpq).Point`.
- `ExtendedInterval`: inner ($[p, q]_T$) and outer ($[0, p]_T \cup [q, l]_T$) extended intervals
  and closedness of their realizations.
- `RThread.IsGap`, `RThread.gapLength`: gaps $(p, q)$ and their lengths.
- `lipschitzWith_iff_of_thread`, `abs_sub_le_of_no_large_gap`,
  `exists_monotone_lipschitzWith_of_endpoints`, `clampSubthread`, `lipschitzWith_clampSubthread`:
  Lipschitz maps out of and between threads.
- `JumpsOver`, `exists_gap_jumpsOver`, `abs_sub_le_mul_gapLength_of_jumpsOver`,
  `sup_abs_sub_le_mul_gapLength_of_jumpsOver`: gap jumping and gap-length bounds.
- `sweeping`, `volume_sweeping_lt`, `lt_mul_gapLength_of_not_subset_sweeping`: $r$-sweepings and
  Lebesgue measure bounds.
- `not_exists_lipschitzWith_separated`: obstruction to Lipschitz maps across separated closed sets
  when all gaps are shorter than $\varepsilon / K$.
- `exists_subthread_lipschitzWith_dense_endpoints`: shrinking a Lipschitz map on a totally
  separated thread to obtain endpoints in dense subsets at cost $\varepsilon$.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 2.1: `RThread`, `RThread.Point`, `ExtendedInterval`,
    `lipschitzWith_iff_of_thread`.
  - Section 2.2: `RThread.IsGap`,
    `abs_sub_le_of_no_large_gap`, `exists_monotone_lipschitzWith_of_endpoints`, `clampSubthread`,
    `lipschitzWith_clampSubthread`, `JumpsOver`, `exists_gap_jumpsOver`,
    `abs_sub_le_mul_gapLength_of_jumpsOver`, `sup_abs_sub_le_mul_gapLength_of_jumpsOver`,
    `sweeping`, `volume_sweeping_lt`, `lt_mul_gapLength_of_not_subset_sweeping`,
    `not_exists_lipschitzWith_separated`.
  - Section 2.3: `exists_subthread_lipschitzWith_dense_endpoints`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_10279

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Thread Metric Function -/

/-- Arc-length thread distance on `[0, l]` with wrap-around width `a`:
`min |x - y| (min (x + (l - y) + a) (y + (l - x) + a))`. -/
def threadDist (l a x y : ℝ) : ℝ := min |x - y| (min (x + (l - y) + a) (y + (l - x) + a))

theorem threadDist_def (l a x y : ℝ) :
    threadDist l a x y = min |x - y| (min (x + (l - y) + a) (y + (l - x) + a)) := rfl

theorem threadDist_comm (l a x y : ℝ) : threadDist l a x y = threadDist l a y x := by
  simp only [threadDist, abs_sub_comm, min_comm (x + (l - y) + a) (y + (l - x) + a)]

theorem threadDist_le_abs (l a x y : ℝ) : threadDist l a x y ≤ |x - y| := min_le_left _ _

theorem threadDist_self {l a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hxl : x ≤ l) :
    threadDist l a x x = 0 := by
  simp only [threadDist, sub_self, abs_zero, min_self]; exact min_eq_left (by linarith)

theorem eq_of_threadDist_eq_zero {l a x y : ℝ} (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxl : x ≤ l) (hy0 : 0 ≤ y) (hyl : y ≤ l)
    (h : threadDist l a x y = 0) : x = y := by
  rw [threadDist] at h
  rcases min_cases |x - y| (min (x + (l - y) + a) (y + (l - x) + a)) with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact sub_eq_zero.mp (abs_eq_zero.mp (heq ▸ h))
  · exact False.elim ((lt_min (by linarith) (by linarith)).ne' (heq.symm.trans h))

theorem threadDist_triangle {l a x y z : ℝ} (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxl : x ≤ l) (hy0 : 0 ≤ y) (hyl : y ≤ l) (hz0 : 0 ≤ z) (hzl : z ≤ l) :
    threadDist l a x z ≤ threadDist l a x y + threadDist l a y z := by
  have hxz_abs : threadDist l a x z ≤ |x - z| := min_le_left _ _
  have hxz_lr : threadDist l a x z ≤ x + (l - z) + a := (min_le_right _ _).trans (min_le_left _ _)
  have hxz_rl : threadDist l a x z ≤ z + (l - x) + a := (min_le_right _ _).trans (min_le_right _ _)
  have hmem (u v : ℝ) : threadDist l a u v = |u - v| ∨
      threadDist l a u v = u + (l - v) + a ∨ threadDist l a u v = v + (l - u) + a := by
    rw [threadDist]
    rcases min_cases |u - v| (min (u + (l - v) + a) (v + (l - u) + a)) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · rcases min_cases (u + (l - v) + a) (v + (l - u) + a) with ⟨h', _⟩ | ⟨h', _⟩
      exacts [Or.inr (Or.inl (h.trans h')), Or.inr (Or.inr (h.trans h'))]
  rcases hmem x y with h1 | h1 | h1 <;> rcases hmem y z with h2 | h2 | h2 <;> rw [h1, h2]
  · exact hxz_abs.trans (abs_sub_le x y z)
  · exact hxz_lr.trans (by linarith [le_abs_self (x - y)])
  · exact hxz_rl.trans (by linarith [neg_le_abs (x - y)])
  · exact hxz_lr.trans (by linarith [le_abs_self (y - z)])
  · exact hxz_lr.trans (by linarith)
  · exact hxz_abs.trans (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  · exact hxz_rl.trans (by linarith [neg_le_abs (y - z)])
  · exact hxz_abs.trans (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  · exact hxz_rl.trans (by linarith)

/-! ### `RThread` and `RThread.Point` -/

/-- An $\mathbb{R}$-thread of length `len` and width `width` (`0 < width ≤ len`): a closed subset
`carrier ⊆ [0, len]` containing `0` and `len`. -/
structure RThread where
  /-- The length `l` of the thread. -/
  len : ℝ
  /-- The width `a` of the thread (the distance between `0` and `l`). -/
  width : ℝ
  /-- Positivity of the width. -/
  width_pos : 0 < width
  /-- Width does not exceed length. -/
  width_le_len : width ≤ len
  /-- Underlying closed subset of `[0, len]`. -/
  carrier : Set ℝ
  /-- Closedness of the underlying subset. -/
  isClosed_carrier : IsClosed carrier
  /-- Inclusion of the underlying subset in `[0, len]`. -/
  subset_Icc : carrier ⊆ Set.Icc 0 len
  /-- The lower endpoint `0` belongs to the thread. -/
  zero_mem : (0 : ℝ) ∈ carrier
  /-- The upper endpoint `len` belongs to the thread. -/
  len_mem : len ∈ carrier

namespace RThread

/-- Positivity of the thread length. -/
theorem len_pos (T : RThread) : 0 < T.len := T.width_pos.trans_le T.width_le_len

/-- A point belonging to an $\mathbb{R}$-thread `T`. -/
@[ext]
structure Point (T : RThread) where
  /-- The underlying real coordinate of the point. -/
  val : ℝ
  /-- Proof that the coordinate belongs to `T.carrier`. -/
  mem : val ∈ T.carrier

namespace Point

variable {T : RThread}

/-- Every point of `T` has nonnegative real coordinate. -/
theorem val_nonneg (x : T.Point) : 0 ≤ x.val := (T.subset_Icc x.mem).1

/-- Every point of `T` has real coordinate at most `T.len`. -/
theorem val_le_len (x : T.Point) : x.val ≤ T.len := (T.subset_Icc x.mem).2

/-- Metric space structure on `T.Point` induced by `threadDist T.len T.width`. -/
noncomputable instance instMetricSpace : MetricSpace T.Point where
  dist x y := threadDist T.len T.width x.val y.val
  dist_self x := threadDist_self T.width_pos x.val_nonneg x.val_le_len
  dist_comm x y := threadDist_comm T.len T.width x.val y.val
  dist_triangle x y z :=
    threadDist_triangle T.width_pos x.val_nonneg x.val_le_len y.val_nonneg y.val_le_len
      z.val_nonneg z.val_le_len
  eq_of_dist_eq_zero {x y} h :=
    Point.ext (eq_of_threadDist_eq_zero T.width_pos x.val_nonneg x.val_le_len
      y.val_nonneg y.val_le_len h)

theorem dist_eq (x y : T.Point) : dist x y = threadDist T.len T.width x.val y.val := rfl

/-- The thread distance is at most the Euclidean distance `|x.val - y.val|`. -/
theorem dist_le_abs (x y : T.Point) : dist x y ≤ |x.val - y.val| :=
  threadDist_le_abs T.len T.width x.val y.val

/-- If `dist x y < T.width`, the thread distance equals `|x.val - y.val|`. -/
theorem dist_eq_abs_of_lt_width {x y : T.Point} (h : dist x y < T.width) :
    dist x y = |x.val - y.val| := by
  have h1 : T.width ≤ x.val + (T.len - y.val) + T.width := by linarith [x.val_nonneg, y.val_le_len]
  have h2 : T.width ≤ y.val + (T.len - x.val) + T.width := by linarith [y.val_nonneg, x.val_le_len]
  rw [dist_eq, threadDist_def] at h ⊢
  rcases min_cases |x.val - y.val| _ with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact heq
  · exact absurd (heq ▸ h) (not_lt_of_ge (le_min h1 h2))

/-- If `|x.val - y.val| ≤ T.width`, the thread distance equals `|x.val - y.val|`. -/
theorem dist_eq_abs_of_abs_le_width {x y : T.Point} (h : |x.val - y.val| ≤ T.width) :
    dist x y = |x.val - y.val| :=
  min_eq_left (h.trans (le_min (by linarith [x.val_nonneg, y.val_le_len])
    (by linarith [y.val_nonneg, x.val_le_len])))

/-- Total linear order on `T.Point` induced by `Point.val : T.Point → ℝ`. -/
noncomputable instance instLinearOrder : LinearOrder T.Point :=
  LinearOrder.lift' Point.val fun _ _ h ↦ Point.ext h

theorem le_iff {x y : T.Point} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
theorem lt_iff {x y : T.Point} : x < y ↔ x.val < y.val := Iff.rfl

/-- If `x ≤ y`, then `dist x y ≤ y.val - x.val`. -/
theorem dist_le_sub {x y : T.Point} (h : x ≤ y) : dist x y ≤ y.val - x.val := by
  have h1 := dist_le_abs x y; rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_iff.mp h))] at h1

end Point

/-- The lower extreme point `0` of a thread `T`. -/
def zero (T : RThread) : T.Point := ⟨0, T.zero_mem⟩

/-- The upper extreme point `T.len` of a thread `T`. -/
def endpoint (T : RThread) : T.Point := ⟨T.len, T.len_mem⟩

@[simp, grind =] theorem zero_val (T : RThread) : T.zero.val = 0 := rfl
@[simp, grind =] theorem endpoint_val (T : RThread) : T.endpoint.val = T.len := rfl

/-- Every point of `T` is at least `T.zero`. -/
theorem zero_le {T : RThread} (x : T.Point) : T.zero ≤ x := x.val_nonneg

/-- Every point of `T` is at most `T.endpoint`. -/
theorem le_endpoint {T : RThread} (x : T.Point) : x ≤ T.endpoint := x.val_le_len

/-- The lower extreme point `T.zero` is strictly less than `T.endpoint`. -/
theorem zero_lt_endpoint (T : RThread) : T.zero < T.endpoint := T.len_pos

/-- The distance between `T.zero` and `T.endpoint` equals `T.width`. -/
theorem dist_zero_endpoint (T : RThread) : dist T.zero T.endpoint = T.width := by
  rw [Point.dist_eq, threadDist_def, zero_val, endpoint_val, zero_sub, abs_neg,
    abs_of_pos T.len_pos, show (0 : ℝ) + (T.len - T.len) + T.width = T.width by ring,
    min_eq_left (by linarith [T.len_pos] : T.width ≤ T.len + (T.len - 0) + T.width),
    min_eq_right T.width_le_len]

/-- Homeomorphism between `T.Point` (with the thread metric) and the real subspace `T.carrier`. -/
noncomputable def valEquiv (T : RThread) : T.Point ≃ₜ T.carrier where
  toFun x := ⟨x.val, x.mem⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (Metric.continuous_iff.mpr fun x ε hε ↦ ⟨min ε T.width, lt_min hε T.width_pos, fun y hy ↦ by
      rw [Real.dist_eq, ← Point.dist_eq_abs_of_lt_width (hy.trans_le (min_le_right _ _))]
      exact hy.trans_le (min_le_left _ _)⟩) _
  continuous_invFun := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨min ε T.width, lt_min hε T.width_pos, fun y hy ↦ by
      rw [Subtype.dist_eq, Real.dist_eq] at hy
      exact (Point.dist_le_abs ⟨y.1, y.2⟩ ⟨x.1, x.2⟩).trans_lt (hy.trans_le (min_le_left _ _))⟩

@[simp, grind =] theorem valEquiv_apply (T : RThread) (x : T.Point) :
    T.valEquiv x = ⟨x.val, x.mem⟩ := rfl
@[simp, grind =] theorem valEquiv_symm_apply (T : RThread) (y : T.carrier) :
    T.valEquiv.symm y = ⟨y.1, y.2⟩ := rfl

/-- The coordinate map `Point.val : T.Point → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem Point.continuous_val (T : RThread) : Continuous (fun x : T.Point ↦ x.val) :=
  continuous_subtype_val.comp T.valEquiv.continuous

/-- Every thread `T.Point` is a compact space. -/
instance Point.instCompactSpace (T : RThread) : CompactSpace T.Point :=
  have : CompactSpace T.carrier :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset T.isClosed_carrier T.subset_Icc)
  T.valEquiv.symm.compactSpace

/-- Every thread `T.Point` has the order topology. -/
instance Point.instOrderTopology (T : RThread) : OrderTopology T.Point := by
  have h_emb : Topology.IsInducing (fun x : T.Point ↦ x.val) :=
    Topology.IsInducing.subtypeVal.comp T.valEquiv.isInducing
  refine ⟨le_antisymm ?_ ?_⟩
  · change (inferInstance : TopologicalSpace T.Point) ≤ Preorder.topology T.Point
    rw [h_emb.eq_induced]; exact induced_topology_le_preorder fun {x y} ↦ Iff.rfl
  · refine le_of_nhds_le_nhds fun a ↦ ?_
    change @nhds T.Point (Preorder.topology T.Point) a ≤
      @nhds T.Point (inferInstance : TopologicalSpace T.Point) a
    rw [h_emb.nhds_eq_comap]
    let _ := Preorder.topology T.Point
    have : OrderTopology T.Point := ⟨rfl⟩
    rw [nhds_eq_order, nhds_eq_order a.val]
    simp only [Filter.comap_inf, Filter.comap_iInf, Filter.comap_principal]
    refine inf_le_inf (le_iInf₂ fun b hb ↦ ?_) (le_iInf₂ fun b hb ↦ ?_)
    · by_cases hex : ∃ y : T.Point, y.val ≤ b
      · obtain ⟨y, hy⟩ := hex
        have hbdd : BddAbove (T.carrier ∩ Set.Iic b) := ⟨b, fun _ h ↦ h.2⟩
        have hsup := (T.isClosed_carrier.inter isClosed_Iic).csSup_mem ⟨y.val, y.mem, hy⟩ hbdd
        refine iInf₂_le_of_le ⟨_, hsup.1⟩ (lt_of_le_of_lt hsup.2 hb)
          (Filter.principal_mono.mpr fun z hz ↦ ?_)
        by_contra hzb
        exact lt_irrefl _ ((Point.lt_iff.mp hz).trans_le
          (le_csSup hbdd ⟨z.mem, not_lt.mp hzb⟩))
      · push Not at hex; exact Filter.le_principal_iff.mpr (Filter.univ_mem' fun z ↦ hex z)
    · by_cases hex : ∃ y : T.Point, b ≤ y.val
      · obtain ⟨y, hy⟩ := hex
        have hbdd : BddBelow (T.carrier ∩ Set.Ici b) := ⟨b, fun _ h ↦ h.2⟩
        have hinf := (T.isClosed_carrier.inter isClosed_Ici).csInf_mem ⟨y.val, y.mem, hy⟩ hbdd
        refine iInf₂_le_of_le ⟨_, hinf.1⟩ (lt_of_lt_of_le hb hinf.2)
          (Filter.principal_mono.mpr fun z hz ↦ ?_)
        by_contra hbz
        exact lt_irrefl _ ((csInf_le hbdd ⟨z.mem, not_lt.mp hbz⟩).trans_lt
          (Point.lt_iff.mp hz))
      · push Not at hex; exact Filter.le_principal_iff.mpr (Filter.univ_mem' fun z ↦ hex z)

/-! ### Subthreads -/

/-- The subthread `[p, q]_T` of `T` between `p < q`, translated by `-p.val` to lie in
`[0, q.val - p.val]` with width `dist p q`. -/
noncomputable def subthread (T : RThread) (p q : T.Point) (hpq : p < q) : RThread where
  len := q.val - p.val
  width := dist p q
  width_pos := dist_pos.mpr hpq.ne
  width_le_len := Point.dist_le_sub hpq.le
  carrier := (fun x ↦ x - p.val) '' (T.carrier ∩ Set.Icc p.val q.val)
  isClosed_carrier :=
    ((isCompact_Icc.of_isClosed_subset (T.isClosed_carrier.inter isClosed_Icc)
      Set.inter_subset_right).image (continuous_id.sub continuous_const)).isClosed
  subset_Icc := by
    rintro _ ⟨x, ⟨_, hx1, hx2⟩, rfl⟩; exact ⟨sub_nonneg.mpr hx1, sub_le_sub_right hx2 _⟩
  zero_mem := ⟨p.val, ⟨p.mem, left_mem_Icc.mpr hpq.le⟩, sub_self p.val⟩
  len_mem := ⟨q.val, ⟨q.mem, right_mem_Icc.mpr hpq.le⟩, rfl⟩

@[simp, grind =] theorem subthread_len (T : RThread) (p q : T.Point) (hpq : p < q) :
    (T.subthread p q hpq).len = q.val - p.val := rfl
@[simp, grind =] theorem subthread_width (T : RThread) (p q : T.Point) (hpq : p < q) :
    (T.subthread p q hpq).width = dist p q := rfl

private theorem threadDist_subthread_aux {l a p q x y : ℝ}
    (hp : p ≤ x) (hxy : x ≤ y) (hq : y ≤ q) :
    threadDist (q - p) (threadDist l a p q) (x - p) (y - p) = threadDist l a x y := by
  have hdpq : threadDist l a p q = min (q - p) (p + (l - q) + a) := by
    rw [threadDist_def, abs_sub_comm, abs_of_nonneg (by linarith),
      min_eq_left (by linarith : p + (l - q) + a ≤ q + (l - p) + a)]
  have h1 : (x - p) + ((q - p) - (y - p)) + threadDist l a p q ≤
      (y - p) + ((q - p) - (x - p)) + threadDist l a p q := by linarith
  rw [threadDist_def (q - p) _ (x - p) (y - p), abs_sub_comm (x - p), abs_of_nonneg (by linarith),
    min_eq_left h1, threadDist_def l a x y, abs_sub_comm x y, abs_of_nonneg (by linarith),
    min_eq_left (by linarith : x + (l - y) + a ≤ y + (l - x) + a), hdpq,
    show y - p - (x - p) = y - x by ring]
  rcases min_cases (q - p) (p + (l - q) + a) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm, min_eq_left (by linarith : y - x ≤ (x - p) + ((q - p) - (y - p)) + (q - p)),
      min_eq_left (by linarith : y - x ≤ x + (l - y) + a)]
  · rw [hm, show (x - p) + ((q - p) - (y - p)) + (p + (l - q) + a) = x + (l - y) + a by ring]

/-- Order-preserving isometric bijection between `Set.Icc p q` and `(T.subthread p q hpq).Point`. -/
noncomputable def subthreadIso (T : RThread) (p q : T.Point) (hpq : p < q) :
    Set.Icc p q ≃ᵢ (T.subthread p q hpq).Point where
  toFun x := ⟨x.1.val - p.val, ⟨x.1.val, ⟨x.1.mem, x.2.1, x.2.2⟩, rfl⟩⟩
  invFun y :=
    ⟨⟨y.val + p.val, by
      rcases y.mem with ⟨x, ⟨hxT, _⟩, hxy⟩; dsimp only at hxy
      exact (by linarith : y.val + p.val = x) ▸ hxT⟩, by
      rcases y.mem with ⟨x, ⟨_, hpx, hxq⟩, hxy⟩; dsimp only at hxy
      have heq : y.val + p.val = x := by linarith
      exact ⟨heq ▸ hpx, heq ▸ hxq⟩⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [Point.dist_eq, Subtype.dist_eq, Point.dist_eq, subthread_len, subthread_width]
    rcases le_total x.1 y.1 with hxy | hyx
    · exact threadDist_subthread_aux x.2.1 hxy y.2.2
    · rw [threadDist_comm, threadDist_comm T.len T.width x.1.val y.1.val]
      exact threadDist_subthread_aux y.2.1 hyx x.2.2

@[simp, grind =] theorem subthreadIso_apply (T : RThread) (p q : T.Point) (hpq : p < q)
    (x : Set.Icc p q) : (T.subthreadIso p q hpq x).val = x.1.val - p.val := rfl
@[simp, grind =] theorem subthreadIso_symm_apply (T : RThread) (p q : T.Point) (hpq : p < q)
    (y : (T.subthread p q hpq).Point) :
    ((T.subthreadIso p q hpq).symm y).1.val = y.val + p.val := rfl
@[simp] theorem subthreadIso_le_iff (T : RThread) {p q : T.Point} (hpq : p < q)
    {x y : Set.Icc p q} : T.subthreadIso p q hpq x ≤ T.subthreadIso p q hpq y ↔ x ≤ y :=
  sub_le_sub_iff_right p.val
@[simp] theorem subthreadIso_lt_iff (T : RThread) {p q : T.Point} (hpq : p < q)
    {x y : Set.Icc p q} : T.subthreadIso p q hpq x < T.subthreadIso p q hpq y ↔ x < y :=
  sub_lt_sub_iff_right p.val
@[simp] theorem subthreadIso_zero (T : RThread) (p q : T.Point) (hpq : p < q) :
    T.subthreadIso p q hpq ⟨p, left_mem_Icc.mpr hpq.le⟩ = (T.subthread p q hpq).zero := by ext; simp
@[simp] theorem subthreadIso_endpoint (T : RThread) (p q : T.Point) (hpq : p < q) :
    T.subthreadIso p q hpq ⟨q, right_mem_Icc.mpr hpq.le⟩ = (T.subthread p q hpq).endpoint := by
  ext; simp

/-! ### Gaps -/

/-- A gap in `T` is a pair of points `p < q` of `T` with no points of `T` strictly between them. -/
def IsGap (T : RThread) (p q : T.Point) : Prop := p < q ∧ Set.Ioo p q = ∅

theorem isGap_def (T : RThread) (p q : T.Point) : T.IsGap p q ↔ p < q ∧ Set.Ioo p q = ∅ := Iff.rfl

theorem isGap_iff (T : RThread) (p q : T.Point) :
    T.IsGap p q ↔ p < q ∧ ∀ z : T.Point, z ≤ p ∨ q ≤ z := by
  simp only [isGap_def, Set.eq_empty_iff_forall_notMem, Set.mem_Ioo, not_and_or, not_lt]

theorem isGap_iff_disjoint (T : RThread) (p q : T.Point) :
    T.IsGap p q ↔ p.val < q.val ∧ Disjoint (Set.Ioo p.val q.val) T.carrier := by
  rw [isGap_iff, Set.disjoint_left]
  refine and_congr Iff.rfl ⟨fun h x hx hxT ↦ ?_, fun h z ↦ ?_⟩
  · rcases h ⟨x, hxT⟩ with hzp | hqz
    exacts [not_le_of_gt hx.1 hzp, not_le_of_gt hx.2 hqz]
  · by_cases hz : p.val < z.val ∧ z.val < q.val
    · exact False.elim (h hz z.mem)
    · rwa [not_and_or, not_lt, not_lt] at hz

/-- Gaps in the subthread `T.subthread p q hpq` correspond via `subthreadIso` to gaps of `T` inside
`Set.Icc p q`. -/
theorem isGap_subthreadIso_iff (T : RThread) {p q : T.Point} (hpq : p < q) {x y : Set.Icc p q} :
    (T.subthread p q hpq).IsGap (T.subthreadIso p q hpq x) (T.subthreadIso p q hpq y) ↔
      T.IsGap x.1 y.1 := by
  rw [isGap_iff, isGap_iff, subthreadIso_lt_iff]
  refine and_congr Iff.rfl ⟨fun h z ↦ ?_, fun h w ↦ ?_⟩
  · rcases le_or_gt z x.1 with hzx | hxz
    · exact Or.inl hzx
    · rcases le_or_gt y.1 z with hyz | hzy
      · exact Or.inr hyz
      · exact (h (T.subthreadIso p q hpq ⟨z, x.2.1.trans hxz.le, hzy.le.trans y.2.2⟩)).imp
          (fun h1 ↦ (T.subthreadIso_le_iff hpq).mp h1) (fun h2 ↦ (T.subthreadIso_le_iff hpq).mp h2)
  · exact (h ((T.subthreadIso p q hpq).symm w).1).imp
      (fun h1 ↦ by simpa only [← T.subthreadIso_le_iff hpq, IsometryEquiv.apply_symm_apply] using
        Subtype.coe_le_coe.mp h1)
      (fun h2 ↦ by simpa only [← T.subthreadIso_le_iff hpq, IsometryEquiv.apply_symm_apply] using
        Subtype.coe_le_coe.mp h2)

/-- The length of a gap `(p, q)` in `T`, defined as `dist p q`. -/
noncomputable def gapLength (T : RThread) (p q : T.Point) : ℝ := dist p q

theorem gapLength_def (T : RThread) (p q : T.Point) : T.gapLength p q = dist p q := rfl

/-- Every gap has strictly positive length. -/
theorem gapLength_pos {T : RThread} {p q : T.Point} (h : T.IsGap p q) :
    0 < T.gapLength p q := dist_pos.mpr h.1.ne

end RThread

/-! ### Extended Intervals -/

/-- An extended interval in a thread `T`: either an inner closed interval `[p, q]_T` (`p ≤ q`) or
an outer closed interval `[0, p]_T ∪ [q, T.len]_T` (`p < q`). -/
inductive ExtendedInterval (T : RThread) where
  /-- Inner closed interval `[p, q]_T` with `p ≤ q`. -/
  | inner (p q : T.Point) (hpq : p ≤ q) : ExtendedInterval T
  /-- Outer closed interval `[0, p]_T ∪ [q, T.len]_T` with `p < q`. -/
  | outer (p q : T.Point) (hpq : p < q) : ExtendedInterval T

namespace ExtendedInterval

variable {T : RThread}

/-- The subset of `T.Point` represented by an extended interval. -/
noncomputable def toSet : ExtendedInterval T → Set T.Point
  | .inner p q _ => Set.Icc p q
  | .outer p q _ => Set.Iic p ∪ Set.Ici q

/-- The left extreme point `p` of an extended interval. -/
def leftEnd : ExtendedInterval T → T.Point | .inner p _ _ | .outer p _ _ => p

/-- The right extreme point `q` of an extended interval. -/
def rightEnd : ExtendedInterval T → T.Point | .inner _ q _ | .outer _ q _ => q

@[simp, grind =] theorem toSet_inner (p q : T.Point) (h : p ≤ q) :
    (inner p q h).toSet = Set.Icc p q := rfl
@[simp, grind =] theorem toSet_outer (p q : T.Point) (h : p < q) :
    (outer p q h).toSet = Set.Iic p ∪ Set.Ici q := rfl
@[simp, grind =] theorem leftEnd_inner (p q : T.Point) (h : p ≤ q) :
    (inner p q h).leftEnd = p := rfl
@[simp, grind =] theorem leftEnd_outer (p q : T.Point) (h : p < q) :
    (outer p q h).leftEnd = p := rfl
@[simp, grind =] theorem rightEnd_inner (p q : T.Point) (h : p ≤ q) :
    (inner p q h).rightEnd = q := rfl
@[simp, grind =] theorem rightEnd_outer (p q : T.Point) (h : p < q) :
    (outer p q h).rightEnd = q := rfl

/-- Every extended interval represents a closed subset of `T.Point`. -/
theorem isClosed_toSet : (I : ExtendedInterval T) → IsClosed I.toSet
  | .inner _ _ _ => isClosed_Icc
  | .outer _ _ _ => isClosed_Iic.union isClosed_Ici

end ExtendedInterval

/-! ### Lipschitz Maps Between Threads (Section 2.1–2.2) -/

/-- Characterization of `K`-Lipschitz maps out of a thread `T` into any metric space `M`:
`F` is `K`-Lipschitz if and only if `dist (F T.zero) (F T.endpoint) ≤ K * T.width` and
`dist (F x) (F y) ≤ K * |y.val - x.val|` for all `x, y : T.Point`. -/
theorem lipschitzWith_iff_of_thread {T : RThread} {M : Type*} [MetricSpace M] {K : ℝ≥0}
    {F : T.Point → M} :
    LipschitzWith K F ↔
      dist (F T.zero) (F T.endpoint) ≤ K * T.width ∧
        ∀ x y : T.Point, dist (F x) (F y) ≤ K * |y.val - x.val| := by
  constructor
  · intro hF; refine ⟨by simpa [T.dist_zero_endpoint] using hF.dist_le_mul T.zero T.endpoint,
      fun x y ↦ ?_⟩
    rw [abs_sub_comm]
    exact (hF.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (RThread.Point.dist_le_abs x y) K.coe_nonneg)
  · rintro ⟨h0l, habs⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    suffices hle : ∀ u v : T.Point, u ≤ v → dist (F u) (F v) ≤ K * dist u v by
      rcases le_total x y with h | h
      exacts [hle x y h, by rw [dist_comm (F x), dist_comm x]; exact hle y x h]
    intro u v huv
    rw [RThread.Point.dist_eq, threadDist_def, min_eq_left
      (by linarith [show u.val ≤ v.val from huv] :
        u.val + (T.len - v.val) + T.width ≤ v.val + (T.len - u.val) + T.width)]
    rcases min_cases |u.val - v.val| _ with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq, abs_sub_comm]; exact habs u v
    · rw [heq]
      have hx0 : dist (F u) (F T.zero) ≤ K * u.val := by
        simpa [RThread.zero_val, abs_of_nonneg u.val_nonneg] using habs u T.zero
      have hly : dist (F T.endpoint) (F v) ≤ K * (T.len - v.val) := by
        simpa [RThread.endpoint_val, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr v.val_le_len)]
          using habs T.endpoint v
      calc dist (F u) (F v)
          ≤ dist (F u) (F T.zero) + dist (F T.zero) (F T.endpoint) +
              dist (F T.endpoint) (F v) := dist_triangle4 _ _ _ _
        _ ≤ K * u.val + K * T.width + K * (T.len - v.val) := by gcongr
        _ = K * (u.val + (T.len - v.val) + T.width) := by ring

/-- If `T` has no gap of length at least `S.width / K`, then every `K`-Lipschitz map
`F : T.Point → S.Point` satisfies the Euclidean Lipschitz bound
`|(F q).val - (F p).val| ≤ K * |q.val - p.val|` for all `p, q : T.Point`. -/
theorem abs_sub_le_of_no_large_gap {T S : RThread} {K : ℝ≥0} (hK : (0 : ℝ) < K)
    (hgap : ∀ p q : T.Point, T.IsGap p q → dist p q < S.width / K)
    (F : T.Point → S.Point) (hF : LipschitzWith K F) (p q : T.Point) :
    |(F q).val - (F p).val| ≤ K * |q.val - p.val| := by
  suffices hmono : ∀ a b : T.Point, a ≤ b → |(F b).val - (F a).val| ≤ K * (b.val - a.val) by
    rcases le_total p q with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp h))]; exact hmono p q h
    · rw [abs_sub_comm (F q).val, abs_sub_comm q.val,
        abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp h))]; exact hmono q p h
  intro a b hab
  have hFc : Continuous (fun x : T.Point ↦ (F x).val) :=
    (RThread.Point.continuous_val S).comp hF.continuous
  let A : Set T.Point := Set.Ici a ∩ Set.Iic b ∩
    {x : T.Point | |(F x).val - (F a).val| ≤ (K : ℝ) * (x.val - a.val)}
  have hA_closed : IsClosed A := (isClosed_Ici.inter isClosed_Iic).inter <|
    isClosed_le (hFc.sub continuous_const).abs
      (continuous_const.mul ((RThread.Point.continuous_val T).sub continuous_const))
  obtain ⟨m, hmA, hm_max⟩ :=
    hA_closed.isCompact.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, by simp⟩
  rcases eq_or_lt_of_le (show m ≤ b from hmA.1.2) with rfl | hmb
  · exact hmA.2
  · exfalso
    have hstep : ∃ x : T.Point, m < x ∧ x ≤ b ∧ dist m x < S.width / K := by
      by_contra! hno
      let R : Set T.Point := {x : T.Point | m.val + S.width / K ≤ x.val ∧ x ≤ b}
      have hR_closed : IsClosed R :=
        (isClosed_le continuous_const (RThread.Point.continuous_val T)).inter isClosed_Iic
      have hb_R : b ∈ R :=
        ⟨by linarith [hno b hmb le_rfl, RThread.Point.dist_le_sub hmb.le], le_rfl⟩
      obtain ⟨q₁, hq₁R, hq₁_min⟩ := hR_closed.isCompact.exists_isLeast ⟨b, hb_R⟩
      have hmq₁ : m < q₁ := RThread.Point.lt_iff.mpr (by linarith [hq₁R.1, div_pos S.width_pos hK])
      have hgap_mq₁ : T.IsGap m q₁ := (RThread.isGap_iff T m q₁).mpr ⟨hmq₁, fun z ↦ by
        by_cases hzm : z ≤ m
        · exact Or.inl hzm
        · right; have hmz : m < z := lt_of_not_ge hzm
          by_cases hzb : z ≤ b
          · exact hq₁_min ⟨by linarith [hno z hmz hzb, RThread.Point.dist_le_sub hmz.le], hzb⟩
          · exact hq₁R.2.trans (le_of_not_ge hzb)⟩
      linarith [hgap m q₁ hgap_mq₁, hno q₁ hmq₁ hq₁R.2]
    obtain ⟨x, hmx, hxb, hdx⟩ := hstep
    have hmul : (K : ℝ) * dist m x < S.width := by
      simpa [mul_div_cancel₀ _ hK.ne'] using mul_lt_mul_of_pos_left hdx hK
    have hFabs : |(F x).val - (F m).val| = dist (F m) (F x) := by
      rw [RThread.Point.dist_eq_abs_of_lt_width ((hF.dist_le_mul m x).trans_lt hmul), abs_sub_comm]
    have hxA : x ∈ A := ⟨⟨hmA.1.1.trans hmx.le, hxb⟩, by
      calc |(F x).val - (F a).val|
          ≤ |(F x).val - (F m).val| + |(F m).val - (F a).val| := abs_sub_le _ _ _
        _ ≤ K * dist m x + K * (m.val - a.val) := by
              rw [hFabs]; exact add_le_add (hF.dist_le_mul m x) hmA.2
        _ ≤ K * (x.val - m.val) + K * (m.val - a.val) := by
              gcongr; exact RThread.Point.dist_le_sub hmx.le
        _ = K * (x.val - a.val) := by ring⟩
    exact (lt_irrefl m) (hmx.trans_le (hm_max hxA))

/-- Given any `K`-Lipschitz map `F : T.Point → S.Point` fixing endpoints (`T.zero ↦ S.zero` and
`T.endpoint ↦ S.endpoint`), there exists a monotone `K`-Lipschitz map `G : T.Point → S.Point`
also fixing the endpoints. -/
theorem exists_monotone_lipschitzWith_of_endpoints {T S : RThread} {K : ℝ≥0}
    {F : T.Point → S.Point} (hF : LipschitzWith K F)
    (h0 : F T.zero = S.zero) (hl : F T.endpoint = S.endpoint) :
    ∃ G : T.Point → S.Point, Monotone G ∧ LipschitzWith K G ∧
      G T.zero = S.zero ∧ G T.endpoint = S.endpoint := by
  have hwidth : S.width ≤ K * T.width := by
    simpa only [← S.dist_zero_endpoint, ← T.dist_zero_endpoint, ← h0, ← hl] using
      hF.dist_le_mul T.zero T.endpoint
  have hK_pos : (0 : ℝ) < K := by
    by_contra! hle; nlinarith [S.width_pos, T.width_pos, K.coe_nonneg]
  by_cases hgap : ∃ p q : T.Point, T.IsGap p q ∧ S.width / K ≤ dist p q
  · obtain ⟨p, q, hgap_pq, hdist_pq⟩ := hgap
    let G : T.Point → S.Point := fun x ↦ if x ≤ p then S.zero else S.endpoint
    refine ⟨G, fun x y hxy ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (T.zero_le p)),
      ite_eq_right_iff.mpr fun h ↦
        False.elim (not_le_of_gt (hgap_pq.1.trans_le (T.le_endpoint q)) h)⟩
    · dsimp only [G]; split_ifs with hx hy hy
      exacts [le_rfl, S.zero_le S.endpoint, False.elim (hx (hxy.trans hy)), le_rfl]
    · suffices hle : ∀ u v : T.Point, u ≤ v → dist (G u) (G v) ≤ K * dist u v by
        rcases le_total x y with h | h
        exacts [hle x y h, by rw [dist_comm (G x), dist_comm x]; exact hle y x h]
      intro u v huv; dsimp only [G]; split_ifs with hu hv hv
      · rw [dist_self]; positivity
      · have hqv : q ≤ v := (RThread.isGap_iff T p q).mp hgap_pq |>.2 v |>.resolve_left hv
        rw [S.dist_zero_endpoint, RThread.Point.dist_eq, threadDist_def, min_eq_left
          (by linarith [show u.val ≤ v.val from huv] :
            u.val + (T.len - v.val) + T.width ≤ v.val + (T.len - u.val) + T.width)]
        rcases min_cases |u.val - v.val| _ with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp huv))]
          have h1 : S.width ≤ K * dist p q := (mul_div_cancel₀ S.width hK_pos.ne').symm.le.trans
            (mul_le_mul_of_nonneg_left hdist_pq K.coe_nonneg)
          have h2 := RThread.Point.dist_le_sub hgap_pq.1.le
          have h3 : q.val - p.val ≤ v.val - u.val := by
            linarith [RThread.Point.le_iff.mp hu, RThread.Point.le_iff.mp hqv]
          nlinarith [K.coe_nonneg]
        · rw [heq]; exact hwidth.trans (mul_le_mul_of_nonneg_left
            (by linarith [u.val_nonneg, v.val_le_len]) K.coe_nonneg)
      · exact False.elim (hu (huv.trans hv))
      · rw [dist_self]; positivity
  · push Not at hgap
    have hex : ∀ x : T.Point, ∃ z ∈ Set.Iic x, IsMaxOn F (Set.Iic x) z := fun x ↦
      isClosed_Iic.isCompact.exists_isMaxOn ⟨T.zero, T.zero_le x⟩ hF.continuous.continuousOn
    let G : T.Point → S.Point := fun x ↦ F (Classical.choose (hex x))
    have hGz_mem : ∀ x, Classical.choose (hex x) ≤ x := fun x ↦ (Classical.choose_spec (hex x)).1
    have hG_ge : ∀ {x y}, y ≤ x → F y ≤ G x := fun hy ↦ (Classical.choose_spec (hex _)).2 hy
    have hG0 : G T.zero = S.zero := by
      simpa only [G, le_antisymm (hGz_mem T.zero) (T.zero_le _)] using h0
    have hGl : G T.endpoint = S.endpoint :=
      le_antisymm (S.le_endpoint _) (hl ▸ hG_ge (le_refl T.endpoint))
    refine ⟨G, fun _ _ hxy ↦ hG_ge ((hGz_mem _).trans hxy), ?_, hG0, hGl⟩
    rw [lipschitzWith_iff_of_thread]
    refine ⟨by simpa only [hG0, hGl, S.dist_zero_endpoint] using hwidth, fun x y ↦ ?_⟩
    suffices hle : ∀ u v : T.Point, u ≤ v → dist (G u) (G v) ≤ K * (v.val - u.val) by
      rcases le_total x y with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp h))]; exact hle x y h
      · rw [dist_comm, abs_sub_comm y.val,
          abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp h))]; exact hle y x h
    intro u v huv; set z := Classical.choose (hex v)
    by_cases hzu : z ≤ u
    · rw [show G u = G v from le_antisymm (hG_ge ((hGz_mem u).trans huv)) (hG_ge hzu), dist_self]
      exact mul_nonneg K.coe_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp huv))
    · have huz : u < z := lt_of_not_ge hzu
      have hlip_z := abs_sub_le_of_no_large_gap hK_pos hgap F hF u z
      rw [abs_of_pos (sub_pos.mpr (RThread.Point.lt_iff.mp huz))] at hlip_z
      calc dist (G u) (G v) ≤ (G v).val - (G u).val :=
              RThread.Point.dist_le_sub (hG_ge ((hGz_mem u).trans huv))
        _ ≤ (F z).val - (F u).val := sub_le_sub_left (RThread.Point.le_iff.mp (hG_ge le_rfl)) _
        _ ≤ |(F z).val - (F u).val| := le_abs_self _
        _ ≤ K * (z.val - u.val) := hlip_z
        _ ≤ K * (v.val - u.val) := by gcongr; exact hGz_mem v

/-- Clamping a map `F : T.Point → S.Point` onto the closed subinterval `[A, B]_S`. -/
noncomputable def clampSubthread {T S : RThread} (F : T.Point → S.Point) (A B : S.Point)
    (x : T.Point) : S.Point := if F x ≤ A then A else if B ≤ F x then B else F x

theorem clampSubthread_def {T S : RThread} (F : T.Point → S.Point) (A B : S.Point) (x : T.Point) :
    clampSubthread F A B x = if F x ≤ A then A else if B ≤ F x then B else F x := rfl

/-- The clamped map takes values inside `Set.Icc A B`. -/
theorem clampSubthread_mem_Icc {T S : RThread} (F : T.Point → S.Point) {A B : S.Point}
    (hAB : A ≤ B) (x : T.Point) : clampSubthread F A B x ∈ Set.Icc A B := by
  dsimp only [clampSubthread]; split_ifs with h1 h2
  exacts [⟨le_rfl, hAB⟩, ⟨hAB, le_rfl⟩, ⟨le_of_not_ge h1, le_of_not_ge h2⟩]

@[simp, grind =] theorem clampSubthread_zero {T S : RThread} (F : T.Point → S.Point)
    {A B : S.Point} (h0 : F T.zero = A) : clampSubthread F A B T.zero = A := by
  simp [clampSubthread, h0]

@[simp, grind =] theorem clampSubthread_endpoint {T S : RThread} (F : T.Point → S.Point)
    {A B : S.Point} (hAB : A < B) (hl : F T.endpoint = B) :
    clampSubthread F A B T.endpoint = B := by simp [clampSubthread, hl, not_le_of_gt hAB]

private theorem clampSubthread_val_eq_max_min {T S : RThread} (F : T.Point → S.Point)
    {A B : S.Point} (hAB : A ≤ B) (x : T.Point) :
    (clampSubthread F A B x).val = max A.val (min B.val (F x).val) := by
  dsimp only [clampSubthread]; split_ifs with h1 h2
  · rw [min_eq_right (RThread.Point.le_iff.mp (h1.trans hAB)),
      max_eq_left (RThread.Point.le_iff.mp h1)]
  · rw [min_eq_left (RThread.Point.le_iff.mp h2), max_eq_right (RThread.Point.le_iff.mp hAB)]
  · rw [min_eq_right (RThread.Point.le_iff.mp (le_of_not_ge h2)),
      max_eq_right (RThread.Point.le_iff.mp (le_of_not_ge h1))]

/-- If `T` has no gap of length at least `S.width / K`, and `F : T.Point → S.Point` is
`K`-Lipschitz with `F T.zero = A` and `F T.endpoint = B` (`A < B`), then `clampSubthread F A B`
is also `K`-Lipschitz. -/
theorem lipschitzWith_clampSubthread {T S : RThread} {K : ℝ≥0} (hK : (0 : ℝ) < K)
    {F : T.Point → S.Point} (hF : LipschitzWith K F) {A B : S.Point} (hAB : A < B)
    (h0 : F T.zero = A) (hl : F T.endpoint = B)
    (hgap : ∀ p q : T.Point, T.IsGap p q → dist p q < S.width / K) :
    LipschitzWith K (clampSubthread F A B) := by
  rw [lipschitzWith_iff_of_thread]; refine ⟨?_, fun x y ↦ ?_⟩
  · rw [clampSubthread_zero F h0, clampSubthread_endpoint F hAB hl, ← h0, ← hl]
    simpa only [← T.dist_zero_endpoint] using hF.dist_le_mul T.zero T.endpoint
  · have h1 := (LipschitzWith.id.const_max A.val).dist_le_mul
      (min B.val (F y).val) (min B.val (F x).val)
    have h2 := (LipschitzWith.id.const_min B.val).dist_le_mul (F y).val (F x).val
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] at h1 h2
    calc dist (clampSubthread F A B x) (clampSubthread F A B y)
        ≤ |(clampSubthread F A B x).val - (clampSubthread F A B y).val| :=
          RThread.Point.dist_le_abs _ _
      _ = |max A.val (min B.val (F y).val) - max A.val (min B.val (F x).val)| := by
          rw [abs_sub_comm, clampSubthread_val_eq_max_min F hAB.le y,
            clampSubthread_val_eq_max_min F hAB.le x]
      _ ≤ |(F y).val - (F x).val| := h1.trans h2
      _ ≤ K * |y.val - x.val| := abs_sub_le_of_no_large_gap hK hgap F hF x y

/-! ### Gap Jumping and Sweepings -/

/-- A gap `(pT, qT)` in `T` jumps over a gap `(pS, qS)` in `S` with respect to `F` if both are
gaps and `F pT ≤ pS` and `qS ≤ F qT`. -/
def JumpsOver {T S : RThread} (F : T.Point → S.Point) (pT qT : T.Point) (pS qS : S.Point) : Prop :=
  T.IsGap pT qT ∧ S.IsGap pS qS ∧ F pT ≤ pS ∧ qS ≤ F qT

theorem jumpsOver_def {T S : RThread} (F : T.Point → S.Point) (pT qT : T.Point) (pS qS : S.Point) :
    JumpsOver F pT qT pS qS ↔ T.IsGap pT qT ∧ S.IsGap pS qS ∧ F pT ≤ pS ∧ qS ≤ F qT := Iff.rfl

/-- Every gap in `S` is jumped over by some gap in `T` under any monotone continuous map
`F : T.Point → S.Point` sending `T.zero ↦ S.zero` and `T.endpoint ↦ S.endpoint`. -/
theorem exists_gap_jumpsOver {T S : RThread} {F : T.Point → S.Point}
    (hmono : Monotone F) (hcont : Continuous F)
    (h0 : F T.zero = S.zero) (hl : F T.endpoint = S.endpoint)
    {pS qS : S.Point} (hgap : S.IsGap pS qS) :
    ∃ pT qT : T.Point, JumpsOver F pT qT pS qS := by
  obtain ⟨x_, hx_mem, hx_max⟩ := (isClosed_Iic.preimage hcont).isCompact.exists_isGreatest
    ⟨T.zero, show F T.zero ≤ pS by rw [h0]; exact S.zero_le pS⟩
  obtain ⟨y_, hy_mem, hy_min⟩ := (isClosed_Ici.preimage hcont).isCompact.exists_isLeast
    ⟨T.endpoint, show qS ≤ F T.endpoint by rw [hl]; exact S.le_endpoint qS⟩
  refine ⟨x_, y_, ⟨hmono.reflect_lt (lt_of_le_of_lt hx_mem (lt_of_lt_of_le hgap.1 hy_mem)),
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hxz, hzy⟩ ↦ ?_⟩, hgap, hx_mem, hy_mem⟩
  rcases (S.isGap_iff pS qS).mp hgap |>.2 (F z) with hle | hge
  exacts [(lt_irrefl x_) (hxz.trans_le (hx_max hle)), (lt_irrefl y_) ((hy_min hge).trans_lt hzy)]

/-- Lipschitz version of `exists_gap_jumpsOver`. -/
theorem exists_gap_jumpsOver_of_lipschitzWith {T S : RThread} {K : ℝ≥0}
    {F : T.Point → S.Point} (hmono : Monotone F) (hF : LipschitzWith K F)
    (h0 : F T.zero = S.zero) (hl : F T.endpoint = S.endpoint)
    {pS qS : S.Point} (hgap : S.IsGap pS qS) :
    ∃ pT qT : T.Point, JumpsOver F pT qT pS qS :=
  exists_gap_jumpsOver hmono hF.continuous h0 hl hgap

/-- If a gap `(pT, qT)` of length `< S.width / K` jumps over gaps `(x₁, y₁)` and `(x₂, y₂)` of `S`
with respect to a monotone `K`-Lipschitz map `F`, then `|y₁.val - x₂.val| ≤ K * dist pT qT`. -/
theorem abs_sub_le_mul_gapLength_of_jumpsOver {T S : RThread} {K : ℝ≥0} (hK : (0 : ℝ) < K)
    {F : T.Point → S.Point} (hF : LipschitzWith K F) (hmono : Monotone F)
    {pT qT : T.Point} (hdist : dist pT qT < S.width / K) {x₁ y₁ x₂ y₂ : S.Point}
    (h1 : JumpsOver F pT qT x₁ y₁) (h2 : JumpsOver F pT qT x₂ y₂) :
    |y₁.val - x₂.val| ≤ K * dist pT qT := by
  have hmul : (K : ℝ) * dist pT qT < S.width := by
    simpa [mul_div_cancel₀ _ hK.ne'] using mul_lt_mul_of_pos_left hdist hK
  have hFabs : dist (F pT) (F qT) = (F qT).val - (F pT).val := by
    rw [RThread.Point.dist_eq_abs_of_lt_width ((hF.dist_le_mul pT qT).trans_lt hmul), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp (hmono h1.1.1.le)))]
  have hbound : |y₁.val - x₂.val| ≤ (F qT).val - (F pT).val := abs_sub_le_iff.mpr
    ⟨sub_le_sub h1.2.2.2 h2.2.2.1, sub_le_sub (h2.2.1.1.trans_le h2.2.2.2).le
      (h1.2.2.1.trans_lt h1.2.1.1).le⟩
  exact hbound.trans (hFabs ▸ hF.dist_le_mul pT qT)

/-- Single-gap specialization of `abs_sub_le_mul_gapLength_of_jumpsOver`:
`y₁.val - x₁.val ≤ K * dist pT qT`. -/
theorem sub_le_mul_gapLength_of_jumpsOver {T S : RThread} {K : ℝ≥0} (hK : (0 : ℝ) < K)
    {F : T.Point → S.Point} (hF : LipschitzWith K F) (hmono : Monotone F)
    {pT qT : T.Point} (hdist : dist pT qT < S.width / K)
    {x₁ y₁ : S.Point} (h1 : JumpsOver F pT qT x₁ y₁) :
    y₁.val - x₁.val ≤ K * dist pT qT :=
  (le_abs_self _).trans (abs_sub_le_mul_gapLength_of_jumpsOver hK hF hmono hdist h1 h1)

/-- Finite-family gap-jumping bound: if `(pT, qT)` has length `< S.width / K` and jumps over a
nonempty finite family `(x j, y j)` (`j ∈ s`), then
`sup'_{j, j' ∈ s} |(y j).val - (x j').val| ≤ K * dist pT qT`. -/
theorem sup_abs_sub_le_mul_gapLength_of_jumpsOver {T S : RThread} {K : ℝ≥0} (hK : (0 : ℝ) < K)
    {F : T.Point → S.Point} (hF : LipschitzWith K F) (hmono : Monotone F)
    {pT qT : T.Point} (hdist : dist pT qT < S.width / K)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x y : ι → S.Point)
    (hjump : ∀ j ∈ s, JumpsOver F pT qT (x j) (y j)) :
    s.sup' hs (fun j ↦ s.sup' hs (fun j' ↦ |(y j).val - (x j').val|)) ≤ K * dist pT qT :=
  Finset.sup'_le hs _ fun j hj ↦ Finset.sup'_le hs _ fun j' hj' ↦
    abs_sub_le_mul_gapLength_of_jumpsOver hK hF hmono hdist (hjump j hj) (hjump j' hj')

/-- The `r`-sweeping of an interval `(a, b)` is the open interval `(b - r, a + r)`. -/
def sweeping (a b r : ℝ) : Set ℝ := Set.Ioo (b - r) (a + r)

theorem sweeping_def (a b r : ℝ) : sweeping a b r = Set.Ioo (b - r) (a + r) := rfl
@[simp, grind =] theorem mem_sweeping_iff {a b r x : ℝ} :
    x ∈ sweeping a b r ↔ b - r < x ∧ x < a + r := Iff.rfl

/-- If `r ≤ (b - a) / 2`, the `r`-sweeping of `(a, b)` is empty. -/
theorem sweeping_eq_empty {a b r : ℝ} (h : r ≤ (b - a) / 2) : sweeping a b r = ∅ :=
  Set.Ioo_eq_empty (by linarith)

/-- For `a < b` and `r > 0`, the Lebesgue measure of `sweeping a b r` is strictly less than
`ENNReal.ofReal (2 * r)`. -/
theorem volume_sweeping_lt {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    MeasureTheory.volume (sweeping a b r) < ENNReal.ofReal (2 * r) := by
  rw [sweeping_def, Real.volume_Ioo]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
    (by linarith)

/-- If a gap `(pT, qT)` of length `< S.width / K` jumps over two gaps `(x₁, y₁)` and `(x₂, y₂)`
of `S`, and `(x₂.val, y₂.val)` is not contained in `sweeping x₁.val y₁.val r`, then
`r < K * dist pT qT`. -/
theorem lt_mul_gapLength_of_not_subset_sweeping {T S : RThread} {K : ℝ≥0} (hK : (0 : ℝ) < K)
    {r : ℝ} (hr : 0 < r) {F : T.Point → S.Point} (hF : LipschitzWith K F) (hmono : Monotone F)
    {pT qT : T.Point} (hdist : dist pT qT < S.width / K)
    {x₁ y₁ x₂ y₂ : S.Point}
    (h1 : JumpsOver F pT qT x₁ y₁) (h2 : JumpsOver F pT qT x₂ y₂)
    (hnot : ¬ Set.Ioo x₂.val y₂.val ⊆ sweeping x₁.val y₁.val r) :
    r < K * dist pT qT := by
  obtain ⟨t, ht_mem, ht_not⟩ := Set.not_subset.mp hnot
  rw [mem_sweeping_iff, not_and_or, not_lt, not_lt] at ht_not
  rcases ht_not with hle | hge
  · exact (by rw [abs_of_pos (hr.trans (by linarith [ht_mem.1]))]; linarith [ht_mem.1] :
      r < |y₁.val - x₂.val|).trans_le
      (abs_sub_le_mul_gapLength_of_jumpsOver hK hF hmono hdist h1 h2)
  · exact (by rw [abs_of_pos (hr.trans (by linarith [ht_mem.2]))]; linarith [ht_mem.2] :
      r < |y₂.val - x₁.val|).trans_le
      (abs_sub_le_mul_gapLength_of_jumpsOver hK hF hmono hdist h2 h1)

/-- If closed sets `S₁, S₂ ⊆ M` are at distance `≥ ε > 0` and every gap of `T` has length
`< ε / K`, there is no `K`-Lipschitz map `F : T.Point → M` taking values in `S₁ ∪ S₂` with
`F T.zero ∈ S₁` and `∃ p, F p ∈ S₂`. -/
theorem not_exists_lipschitzWith_separated {M : Type*} [MetricSpace M] {K : ℝ≥0}
    (hK : (0 : ℝ) < K) {ε : ℝ} (hε : 0 < ε) {S₁ S₂ : Set M}
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, ε ≤ dist x y)
    {T : RThread} (hgap : ∀ p q : T.Point, T.IsGap p q → dist p q < ε / K) :
    ¬ ∃ F : T.Point → M, LipschitzWith K F ∧ (∀ x, F x ∈ S₁ ∪ S₂) ∧
      F T.zero ∈ S₁ ∧ ∃ p, F p ∈ S₂ := by
  rintro ⟨F, hF, hmem, h0, p, hp⟩
  obtain ⟨P, hP_mem, hP_min⟩ := (hS₂.preimage hF.continuous).isCompact.exists_isLeast ⟨p, hp⟩
  have h0P : T.zero < P := lt_of_le_of_ne (T.zero_le P) fun heq ↦ by
    have := hsep (F T.zero) h0 (F P) hP_mem; rw [← heq, dist_self] at this; linarith
  have hleft_S₁ : ∀ x : T.Point, x < P → F x ∈ S₁ := fun x hx ↦
    (hmem x).resolve_right fun hx2 ↦ (lt_irrefl x) (hx.trans_le (hP_min hx2))
  by_cases hleft_gap : ∃ m : T.Point, m < P ∧ Set.Ioo m P = ∅
  · obtain ⟨m, hmP, hIoo⟩ := hleft_gap
    have hdist_lt : K * dist m P < ε :=
      (mul_lt_mul_of_pos_left (hgap m P ⟨hmP, hIoo⟩) hK).trans_eq (mul_div_cancel₀ _ hK.ne')
    linarith [hF.dist_le_mul m P, hsep (F m) (hleft_S₁ m hmP) (F P) hP_mem]
  · push Not at hleft_gap
    have hP_cl : P ∈ closure (Set.Iio P) := Metric.mem_closure_iff.mpr fun r hr ↦ by
      by_cases hex : ∃ x : T.Point, x < P ∧ dist x P < r
      · obtain ⟨x, hxP, hdx⟩ := hex; exact ⟨x, hxP, by rwa [dist_comm]⟩
      · push Not at hex
        have h0B : T.zero.val ≤ P.val - r := by
          have h1 := RThread.Point.dist_le_sub h0P.le
          rw [RThread.zero_val] at h1 ⊢; linarith [hex T.zero h0P]
        obtain ⟨m, hmB, hm_max⟩ := (isClosed_le (RThread.Point.continuous_val T)
          continuous_const).isCompact.exists_isGreatest ⟨T.zero, h0B⟩
        have hmP : m < P := RThread.Point.lt_iff.mpr (by linarith [show m.val ≤ P.val - r from hmB])
        obtain ⟨z, hmz, hzP⟩ := hleft_gap m hmP
        exact False.elim ((lt_irrefl m) (hmz.trans_le (hm_max
          (show z.val ≤ P.val - r by linarith [hex z hzP, RThread.Point.dist_le_sub hzP.le]))))
    have hP_S₁ : F P ∈ S₁ :=
      (hS₁.preimage hF.continuous).closure_subset (closure_mono (fun x hx ↦ hleft_S₁ x hx) hP_cl)
    have := hsep (F P) hP_S₁ (F P) hP_mem; rw [dist_self] at this; linarith

private theorem exists_gap_in_Icc_of_totallySeparated (T : RThread) [TotallySeparatedSpace T.Point]
    {a b : T.Point} (hab : a < b) : ∃ p q : T.Point, T.IsGap p q ∧ a ≤ p ∧ q ≤ b := by
  have hnot : ¬ Set.Ioo a.val b.val ⊆ T.carrier := fun hIoo ↦ by
    have hIcc : Set.Icc a.val b.val ⊆ T.carrier :=
      closure_Ioo (RThread.Point.lt_iff.mp hab).ne ▸ T.isClosed_carrier.closure_subset_iff.mpr hIoo
    have : PreconnectedSpace (Set.Icc a.val b.val) :=
      Subtype.preconnectedSpace (isConnected_Icc (show a.val ≤ b.val from hab.le)).isPreconnected
    have hsub := (isPreconnected_univ.image (fun x : Set.Icc a.val b.val ↦ T.valEquiv.symm
      ⟨x.1, hIcc x.2⟩) (T.valEquiv.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)).continuousOn).subsingleton
    exact hab.ne (hsub ⟨⟨a.val, left_mem_Icc.mpr hab.le⟩, trivial, by ext; rfl⟩
      ⟨⟨b.val, right_mem_Icc.mpr hab.le⟩, trivial, by ext; rfl⟩)
  obtain ⟨w, hw_Ioo, hw_not⟩ := Set.not_subset.mp hnot
  have hSL_bdd : BddAbove (T.carrier ∩ Set.Iic w) := ⟨w, fun _ h ↦ h.2⟩
  have hSR_bdd : BddBelow (T.carrier ∩ Set.Ici w) := ⟨w, fun _ h ↦ h.2⟩
  have hp_mem := (T.isClosed_carrier.inter isClosed_Iic).csSup_mem
    ⟨a.val, a.mem, hw_Ioo.1.le⟩ hSL_bdd
  have hq_mem := (T.isClosed_carrier.inter isClosed_Ici).csInf_mem
    ⟨b.val, b.mem, hw_Ioo.2.le⟩ hSR_bdd
  let p : T.Point := ⟨_, hp_mem.1⟩; let q : T.Point := ⟨_, hq_mem.1⟩
  have hpw : p.val < w := lt_of_le_of_ne hp_mem.2 (fun heq ↦ hw_not (heq ▸ p.mem))
  have hwq : w < q.val := lt_of_le_of_ne hq_mem.2 (fun heq ↦ hw_not (heq.symm ▸ q.mem))
  refine ⟨p, q, (RThread.isGap_iff T p q).mpr ⟨RThread.Point.lt_iff.mpr (hpw.trans hwq),
    fun z ↦ ?_⟩, le_csSup hSL_bdd ⟨a.mem, hw_Ioo.1.le⟩, csInf_le hSR_bdd ⟨b.mem, hw_Ioo.2.le⟩⟩
  by_cases hzw : z.val ≤ w
  exacts [Or.inl (le_csSup hSL_bdd ⟨z.mem, hzw⟩),
    Or.inr (csInf_le hSR_bdd ⟨z.mem, le_of_not_ge hzw⟩)]

private theorem gap_dist_ge_of_left {T : RThread} {p p' y : T.Point}
    (hgap : T.IsGap p p') (hpy : p < y) : min (p'.val - p.val) T.width ≤ dist p y := by
  have hp'y : p' ≤ y := (T.isGap_iff p p').mp hgap |>.2 y |>.resolve_left (not_le_of_gt hpy)
  rw [RThread.Point.dist_eq, threadDist_def, min_eq_left (by
    linarith [show p.val ≤ y.val from hpy.le] :
      p.val + (T.len - y.val) + T.width ≤ y.val + (T.len - p.val) + T.width),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp hpy.le))]
  exact le_min ((min_le_left _ _).trans (by linarith [show p'.val ≤ y.val from hp'y]))
    ((min_le_right _ _).trans (by linarith [p.val_nonneg, y.val_le_len]))

private theorem gap_dist_ge_of_right {T : RThread} {q' q x : T.Point}
    (hgap : T.IsGap q' q) (hxq : x < q) : min (q.val - q'.val) T.width ≤ dist x q := by
  have hxq' : x ≤ q' := (T.isGap_iff q' q).mp hgap |>.2 x |>.resolve_right (not_le_of_gt hxq)
  rw [RThread.Point.dist_eq, threadDist_def, min_eq_left (by
    linarith [show x.val ≤ q.val from hxq.le] :
      x.val + (T.len - q.val) + T.width ≤ q.val + (T.len - x.val) + T.width),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (RThread.Point.le_iff.mp hxq.le))]
  exact le_min ((min_le_left _ _).trans (by linarith [show x.val ≤ q'.val from hxq']))
    ((min_le_right _ _).trans (by linarith [x.val_nonneg, q.val_le_len]))

/-- Given a `K`-Lipschitz map `F : T.Point → S.Point` on a totally separated thread `T` with
`F T.zero ∈ S₁` and `F T.endpoint ∈ S₂` for open sets `S₁, S₂` with `S₁ ⊆ closure D₁` and
`S₂ ⊆ closure D₂`, for every `ε > 0` there exist `P < Q` in `T`, points `A' ∈ D₁` and `B' ∈ D₂`,
and a `(K + ε)`-Lipschitz map `F' : Set.Icc P Q → S.Point` sending `P ↦ A'` and `Q ↦ B'`. -/
theorem exists_subthread_lipschitzWith_dense_endpoints {T S : RThread}
    [TotallySeparatedSpace T.Point] {K : ℝ≥0} {S₁ S₂ D₁ D₂ : Set S.Point}
    (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂) (hD₁ : S₁ ⊆ closure D₁) (hD₂ : S₂ ⊆ closure D₂)
    {F : T.Point → S.Point} (hF : LipschitzWith K F)
    (h0 : F T.zero ∈ S₁) (hl : F T.endpoint ∈ S₂) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (P Q : T.Point) (hPQ : P < Q) (A' B' : S.Point) (F' : Set.Icc P Q → S.Point),
      A' ∈ D₁ ∧ B' ∈ D₂ ∧ LipschitzWith (K + ε) F' ∧
        F' ⟨P, left_mem_Icc.mpr hPQ.le⟩ = A' ∧ F' ⟨Q, right_mem_Icc.mpr hPQ.le⟩ = B' ∧
          ∀ x : Set.Icc P Q, x.1 ∈ Set.Ioo P Q → F' x = F x.1 := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (hS₁.preimage hF.continuous) T.zero h0
  have hP_ex : ∃ P P' : T.Point, T.IsGap P P' ∧ P.val < r₁ := by
    by_cases hex : ∃ x : T.Point, T.zero < x ∧ x.val < r₁
    · obtain ⟨x, h0x, hxr⟩ := hex
      obtain ⟨p, p', hgap, -, hpx⟩ := exists_gap_in_Icc_of_totallySeparated T h0x
      exact ⟨p, p', hgap, (show p.val < p'.val from hgap.1).trans (lt_of_le_of_lt hpx hxr)⟩
    · push Not at hex
      obtain ⟨p', hp'S, hp'_min⟩ := (isClosed_le continuous_const
        (RThread.Point.continuous_val T)).isCompact.exists_isLeast
        ⟨T.endpoint, hex T.endpoint T.zero_lt_endpoint⟩
      refine ⟨T.zero, p', (RThread.isGap_iff T T.zero p').mpr ⟨RThread.Point.lt_iff.mpr
        (hr₁.trans_le hp'S), fun z ↦ ?_⟩, by simpa only [RThread.zero_val] using hr₁⟩
      by_cases hz0 : z ≤ T.zero
      exacts [Or.inl hz0, Or.inr (hp'_min (hex z (lt_of_not_ge hz0)))]
  obtain ⟨P, P', hgap_P, hPr₁⟩ := hP_ex
  have hFP : F P ∈ S₁ := hball₁ (Metric.mem_ball.mpr (by
    rw [dist_comm]
    exact (RThread.Point.dist_le_sub (T.zero_le P)).trans_lt (by rwa [RThread.zero_val, sub_zero])))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp (hS₂.preimage hF.continuous) T.endpoint hl
  have hQ_ex : ∃ Q' Q : T.Point, T.IsGap Q' Q ∧ P < Q ∧ F Q ∈ S₂ := by
    rcases eq_or_lt_of_le (T.le_endpoint P') with hP'l | hP'l
    · exact ⟨P, T.endpoint, hP'l ▸ hgap_P, hP'l ▸ hgap_P.1, hl⟩
    · let r := max P'.val (T.len - r₂)
      have hr_lt : r < T.len := max_lt (RThread.Point.lt_iff.mp hP'l) (by linarith)
      have hQ_sub : ∃ Q' Q : T.Point, T.IsGap Q' Q ∧ P' ≤ Q' ∧ r < Q.val := by
        by_cases hex : ∃ x : T.Point, x < T.endpoint ∧ r < x.val
        · obtain ⟨x, hxl, hrx⟩ := hex
          obtain ⟨q', q, hgap, hxq', -⟩ := exists_gap_in_Icc_of_totallySeparated T hxl
          exact ⟨q', q, hgap, ((le_max_left _ _).trans_lt hrx).le.trans hxq',
            hrx.trans_le ((RThread.Point.le_iff.mp hxq').trans (RThread.Point.lt_iff.mp hgap.1).le)⟩
        · push Not at hex
          obtain ⟨q', hq'S, hq'_max⟩ := (isClosed_le (RThread.Point.continuous_val T)
            continuous_const).isCompact.exists_isGreatest ⟨P', le_max_left _ _⟩
          have hq'l : q' < T.endpoint :=
            RThread.Point.lt_iff.mpr ((show q'.val ≤ r from hq'S).trans_lt hr_lt)
          refine ⟨q', T.endpoint, (RThread.isGap_iff T q' T.endpoint).mpr ⟨hq'l, fun z ↦ ?_⟩,
            hq'_max (le_max_left _ _), hr_lt⟩
          by_cases hzl : T.endpoint ≤ z
          exacts [Or.inr hzl, Or.inl (hq'_max (hex z (lt_of_not_ge hzl)))]
      obtain ⟨Q', Q, hgap_Q, hP'Q', hQr⟩ := hQ_sub
      exact ⟨Q', Q, hgap_Q, hgap_P.1.trans (hP'Q'.trans_lt hgap_Q.1), hball₂ (Metric.mem_ball.mpr
        ((RThread.Point.dist_le_sub (T.le_endpoint Q)).trans_lt
          (by rw [RThread.endpoint_val]; linarith [le_max_right P'.val (T.len - r₂)])))⟩
  obtain ⟨Q', Q, hgap_Q, hPQ, hFQ⟩ := hQ_ex
  have hδP_pos : 0 < min (P'.val - P.val) T.width := lt_min (sub_pos.mpr hgap_P.1) T.width_pos
  have hδQ_pos : 0 < min (Q.val - Q'.val) T.width := lt_min (sub_pos.mpr hgap_Q.1) T.width_pos
  obtain ⟨A', hA'_mem, hA'_dist⟩ := Metric.mem_closure_iff.mp (hD₁ hFP)
    ((ε : ℝ) * min (P'.val - P.val) T.width / 2) (by positivity)
  obtain ⟨B', hB'_mem, hB'_dist⟩ := Metric.mem_closure_iff.mp (hD₂ hFQ)
    ((ε : ℝ) * min (Q.val - Q'.val) T.width / 2) (by positivity)
  let F' : Set.Icc P Q → S.Point := fun x ↦ if x.1 = P then A' else if x.1 = Q then B' else F x.1
  refine ⟨P, Q, hPQ, A', B', F', hA'_mem, hB'_mem, LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
    by simp [F'], by simp [F', hPQ.ne.symm], fun x hx ↦ by simp [F', hx.1.ne', hx.2.ne]⟩
  suffices hle : ∀ u v : Set.Icc P Q, u ≤ v → dist (F' u) (F' v) ≤ ↑(K + ε) * dist u v by
    rcases le_total x y with h | h
    exacts [hle x y h, by rw [dist_comm (F' x), dist_comm x]; exact hle y x h]
  intro u v huv; rw [Subtype.dist_eq]
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · simp only [dist_self]; positivity
  · have hu_lt_v : u.1 < v.1 := huv_lt
    have hε0 : (0 : ℝ) ≤ ε := ε.coe_nonneg
    have hu_err : dist (F' u) (F u.1) ≤ (ε : ℝ) * dist u.1 v.1 / 2 := by
      by_cases huP : u.1 = P
      · rw [show F' u = A' by simp [F', huP], huP, dist_comm]
        nlinarith [hA'_dist, gap_dist_ge_of_left hgap_P (huP ▸ hu_lt_v)]
      · rw [show F' u = F u.1 by simp [F', huP, (lt_of_lt_of_le hu_lt_v v.2.2).ne], dist_self]
        positivity
    have hv_err : dist (F v.1) (F' v) ≤ (ε : ℝ) * dist u.1 v.1 / 2 := by
      by_cases hvQ : v.1 = Q
      · rw [show F' v = B' by simp [F', hvQ, hPQ.ne.symm], hvQ]
        nlinarith [hB'_dist, gap_dist_ge_of_right hgap_Q (hvQ ▸ hu_lt_v)]
      · rw [show F' v = F v.1 by simp [F', (lt_of_le_of_lt u.2.1 hu_lt_v).ne', hvQ], dist_self]
        positivity
    have htri := dist_triangle4 (F' u) (F u.1) (F v.1) (F' v)
    have hFv := hF.dist_le_mul u.1 v.1
    push_cast; linarith

end Papers.arxiv_2206_10279
