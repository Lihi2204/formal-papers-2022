module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kh. Galstyan, "About the continuity of
   one operation with convex compacts in finite-dimensional normed spaces", arXiv:2211.03847,
   https://arxiv.org/abs/2211.03847. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Metric Projections and Hausdorff Thickenings

Formalizes the foundational definitions and properties of point-to-set distance, closed and
open thickenings, Hausdorff distance on nonempty compact sets, and set-valued metric projections
onto convex sets in real normed spaces, corresponding to Section 2 of A. Kh. Galstyan,
"About the continuity of one operation with convex compacts in finite-dimensional normed spaces"
(`arXiv:2211.03847`).

## Main declarations

* `Papers.arxiv_2211_03847.infDist_eq_sInf_dist`: expresses `Metric.infDist p A` as the infimum
  of `{dist p a | a ∈ A}` for a nonempty set `A`.
* `Papers.arxiv_2211_03847.continuous_infDist_of_nonempty`: continuity of `x ↦ Metric.infDist x A`
  for a nonempty subset `A` of a pseudo-metric space.
* `Papers.arxiv_2211_03847.mem_cthickening_iff_infDist_le`: characterizes membership in the
  closed thickening `Metric.cthickening r A` via `Metric.infDist p A ≤ r` for nonempty `A` and
  `0 ≤ r`.
* `Papers.arxiv_2211_03847.hausdorffDist_eq_sInf`: expresses `Metric.hausdorffDist A B` as the
  infimum of radii `r ≥ 0` with `A ⊆ Metric.cthickening r B` and `B ⊆ Metric.cthickening r A` for
  nonempty bounded sets `A` and `B`.
* `Papers.arxiv_2211_03847.metricProjection`: set-valued metric projection `P_M(x)` onto `M`.
* `Papers.arxiv_2211_03847.IsCompact.metricProjection_nonempty`: nonemptiness of
  `metricProjection` for nonempty compact sets.
* `Papers.arxiv_2211_03847.mem_metricProjection_ray`: ray invariance of metric projection onto a
  convex subset of a real normed space.

## Source correspondence

* Definition `\ref{one}` (`____________.tex`, line 142): `Metric.infDist` and
  `infDist_eq_sInf_dist`.
* Assertion `\ref{first}` (`____________.tex`, line 149): `continuous_infDist_of_nonempty`.
* Definition `\ref{two}` (`____________.tex`, line 154): `Metric.cthickening` and
  `mem_cthickening_iff_infDist_le`.
* Definition `\ref{three}` (`____________.tex`, line 160): `Metric.thickening` and
  `Metric.mem_thickening_iff_infDist_lt`.
* Definition `\ref{four}` (`____________.tex`, line 168): `Metric.hausdorffDist`,
  `TopologicalSpace.NonemptyCompacts`, and `hausdorffDist_eq_sInf`.
* Definition `\ref{dfn_3}` (`____________.tex`, line 177): `metricProjection`.
* Remark (`____________.tex`, line 181): `IsCompact.metricProjection_nonempty`.
* Assertion `\ref{Proj}` (`____________.tex`, line 187): `mem_metricProjection_ray`.
-/

@[expose] public section

namespace Papers.arxiv_2211_03847

open Set Metric Bornology

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- For a nonempty subset `A` of a pseudo-metric space `X`, the infimum distance
`Metric.infDist p A` equals the real infimum `sInf {dist p a | a ∈ A}`. -/
theorem infDist_eq_sInf_dist {A : Set X} (hA : A.Nonempty) (p : X) :
    Metric.infDist p A = sInf {d : ℝ | ∃ a ∈ A, dist p a = d} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · obtain ⟨a, ha⟩ := hA
      exact ⟨dist p a, a, ha, rfl⟩
    · rintro d ⟨a, ha, rfl⟩
      exact Metric.infDist_le_dist_of_mem ha
  · rw [Metric.le_infDist hA]
    intro a ha
    refine csInf_le ⟨0, ?_⟩ ⟨a, ha, rfl⟩
    rintro d ⟨b, -, rfl⟩
    exact dist_nonneg

/-- For a nonempty subset `A` of a pseudo-metric space `X`, the distance function
`x ↦ Metric.infDist x A` is continuous. -/
theorem continuous_infDist_of_nonempty {A : Set X} (_hA : A.Nonempty) :
    Continuous fun x : X ↦ Metric.infDist x A :=
  Metric.continuous_infDist_pt A

/-- A point `p` in a pseudo-metric space belongs to the closed `r`-thickening
`Metric.cthickening r A` of a nonempty set `A` with `0 ≤ r` if and only if
`Metric.infDist p A ≤ r`. -/
theorem mem_cthickening_iff_infDist_le {A : Set X} (hA : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) {p : X} :
    p ∈ Metric.cthickening r A ↔ Metric.infDist p A ≤ r := by
  rw [Metric.mem_cthickening_iff, Metric.infDist,
    ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hA) hr]

/-- For nonempty bounded subsets `A` and `B` of a pseudo-metric space `X`, the Hausdorff distance
`Metric.hausdorffDist A B` equals the infimum of all `r ≥ 0` such that `A ⊆ Metric.cthickening r B`
and `B ⊆ Metric.cthickening r A`. -/
theorem hausdorffDist_eq_sInf {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (bA : IsBounded A) (bB : IsBounded B) :
    Metric.hausdorffDist A B =
      sInf {r : ℝ | 0 ≤ r ∧ A ⊆ Metric.cthickening r B ∧ B ⊆ Metric.cthickening r A} := by
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB bA bB
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  have hself : Metric.hausdorffDist A B ∈
      {r : ℝ | 0 ≤ r ∧ A ⊆ Metric.cthickening r B ∧ B ⊆ Metric.cthickening r A} := by
    refine ⟨Metric.hausdorffDist_nonneg, ?_, ?_⟩
    · intro x hx
      rw [mem_cthickening_iff_infDist_le hB Metric.hausdorffDist_nonneg]
      exact Metric.infDist_le_hausdorffDist_of_mem hx hfin
    · intro x hx
      rw [mem_cthickening_iff_infDist_le hA Metric.hausdorffDist_nonneg, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hx hfin'
  refine le_antisymm ?_ (csInf_le ⟨0, fun _ hr ↦ hr.1⟩ hself)
  refine le_csInf ⟨Metric.hausdorffDist A B, hself⟩ ?_
  rintro r ⟨hr, hAB, hBA⟩
  refine Metric.hausdorffDist_le_of_infDist hr ?_ ?_
  · intro x hx
    exact (mem_cthickening_iff_infDist_le hB hr).1 (hAB hx)
  · intro x hx
    exact (mem_cthickening_iff_infDist_le hA hr).1 (hBA hx)

/-- The set-valued metric projection `P_M(x)` of a point `x` onto a subset `M` of a
pseudo-metric space `X`, consisting of all `z ∈ M` realizing `Metric.infDist x M`. -/
def metricProjection (M : Set X) (x : X) : Set X :=
  {z ∈ M | dist x z = Metric.infDist x M}

/-- Definitional unfolding of `metricProjection`. -/
theorem metricProjection_def (M : Set X) (x : X) :
    metricProjection M x = {z ∈ M | dist x z = Metric.infDist x M} :=
  rfl

/-- Membership characterization for `metricProjection`. -/
@[simp]
theorem mem_metricProjection_iff {M : Set X} {x z : X} :
    z ∈ metricProjection M x ↔ z ∈ M ∧ dist x z = Metric.infDist x M :=
  Iff.rfl

/-- For a nonempty compact subset `M` of a pseudo-metric space `X` and any `x : X`, the metric
projection `metricProjection M x` is nonempty.

Note: Remark 2.7 of the source paper states this property for nonempty closed bounded subsets of
a general metric space, where a nearest point in `M` need not exist; the hypothesis `IsCompact M`
is used here and coincides with closed and bounded in the finite-dimensional real normed spaces
of Section 3. -/
theorem IsCompact.metricProjection_nonempty {M : Set X} (hM : IsCompact M)
    (hne : M.Nonempty) (x : X) :
    (metricProjection M x).Nonempty := by
  obtain ⟨y, hyM, hyd⟩ := hM.exists_infDist_eq_dist hne x
  exact ⟨y, hyM, hyd.symm⟩

end PseudoMetric

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a real normed space `X`, if `M` is convex and `y ∈ metricProjection M x`, then `y` remains
in `metricProjection M ((1 - t) • y + t • x)` for every `t ≥ 0`. -/
theorem mem_metricProjection_ray {M : Set X} (hM : Convex ℝ M) {x y : X}
    (hy : y ∈ metricProjection M x) {t : ℝ} (ht : 0 ≤ t) :
    y ∈ metricProjection M ((1 - t) • y + t • x) := by
  obtain ⟨hyM, hy_dist⟩ := hy
  refine ⟨hyM, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hyM)⟩
  set z : X := (1 - t) • y + t • x
  have hz_sub_y : z - y = t • (x - y) := by
    simp only [z, sub_smul, one_smul, smul_sub]
    abel
  have hzy_norm : dist z y = t * dist x y := by
    rw [dist_eq_norm, hz_sub_y, norm_smul, Real.norm_of_nonneg ht, dist_eq_norm]
  rw [Metric.le_infDist ⟨y, hyM⟩]
  intro m hmM
  rcases le_or_gt t 1 with ht1 | ht1
  · have hxz_norm : dist x z = (1 - t) * dist x y := by
      have hsub : x - z = (1 - t) • (x - y) := by
        simp only [z, sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), dist_eq_norm]
    have hxm : dist x y ≤ dist x m := hy_dist.trans_le (Metric.infDist_le_dist_of_mem hmM)
    calc
      dist z y = t * dist x y := hzy_norm
      _ = dist x y - (1 - t) * dist x y := by ring
      _ ≤ dist x m - dist x z := by linarith
      _ ≤ dist z m := by
        have htri := dist_triangle x z m
        linarith
  · have ht_pos : 0 < t := zero_lt_one.trans ht1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    set s : ℝ := (t ^ 2)⁻¹
    have hs_nonneg : 0 ≤ s := inv_nonneg.mpr (sq_nonneg t)
    have hs_le_one : s ≤ 1 := by
      rw [inv_le_one₀ (sq_pos_of_pos ht_pos)]
      nlinarith
    set w : X := (1 - s) • y + s • m
    have hwM : w ∈ M :=
      hM hyM hmM (sub_nonneg.mpr hs_le_one) hs_nonneg (sub_add_cancel 1 s)
    have hxw : dist x y ≤ dist x w := hy_dist.trans_le (Metric.infDist_le_dist_of_mem hwM)
    set u : ℝ := 1 - t⁻¹
    set v : ℝ := t⁻¹
    have hu_nonneg : 0 ≤ u := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht1.le)
    have hv_nonneg : 0 ≤ v := inv_nonneg.mpr ht_pos.le
    set m' : X := u • y + v • m
    have hcomb : z - m' = u • (z - y) + v • (z - m) := by
      have huv : u + v = 1 := sub_add_cancel 1 t⁻¹
      calc
        z - m' = (u + v) • z - (u • y + v • m) := by rw [huv, one_smul]
        _ = u • (z - y) + v • (z - m) := by simp only [add_smul, smul_sub]; abel
    have hscale : z - m' = t • (x - w) := by
      have hts : t * s = v := by
        simp only [s, v, sq]
        field_simp [ht_ne]
      simp only [z, m', w, u, sub_smul, one_smul, smul_sub, smul_add, smul_smul, hts]
      abel
    have hzm'_eq : dist z m' = t * dist x w := by
      rw [dist_eq_norm, hscale, norm_smul, Real.norm_of_nonneg ht_pos.le, dist_eq_norm]
    have hzm'_le : dist z m' ≤ u * dist z y + v * dist z m := by
      rw [dist_eq_norm, hcomb]
      calc
        ‖u • (z - y) + v • (z - m)‖ ≤ ‖u • (z - y)‖ + ‖v • (z - m)‖ := norm_add_le _ _
        _ = u * dist z y + v * dist z m := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hu_nonneg, Real.norm_of_nonneg hv_nonneg,
            dist_eq_norm, dist_eq_norm]
    have htv : v * t = 1 := inv_mul_cancel₀ ht_ne
    have hut : u * t = t - 1 := by
      calc
        u * t = (1 - t⁻¹) * t := rfl
        _ = t - v * t := by ring
        _ = t - 1 := by rw [htv]
    have hmul : v * (t * dist x y) ≤ v * dist z m := by
      nlinarith [hzm'_eq, hzm'_le, hzy_norm, hxw, hut]
    have hcancel : t * dist x y ≤ dist z m := by
      have h1 : v * (t * dist x y) = dist x y := by
        calc
          v * (t * dist x y) = (v * t) * dist x y := by ring
          _ = dist x y := by rw [htv, one_mul]
      have h2 : t * (v * dist z m) = dist z m := by
        calc
          t * (v * dist z m) = (v * t) * dist z m := by ring
          _ = dist z m := by rw [htv, one_mul]
      calc
        t * dist x y = t * (v * (t * dist x y)) := by rw [h1]
        _ ≤ t * (v * dist z m) := mul_le_mul_of_nonneg_left hmul ht_pos.le
        _ = dist z m := h2
    rwa [hzy_norm]

end Normed

end Papers.arxiv_2211_03847
