module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Murthy, Srinivas Vivek, "Driver
   Locations Harvesting Attack on pRide", arXiv:2210.13263, https://arxiv.org/abs/2210.13263,
   DOI: https://doi.org/10.1007/978-3-031-23020-2_36. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13263.Defs
public import Papers.arxiv_2210_13263.DistanceRecovery
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Attack Part 2: Retrieving Driver Locations via Trilateration and Rider-Circle Filtering

Formalizes Section 3.2 (`tvt:retr_locs`, `main.tex:590-628`), the perturbation-mitigation analysis
of Section 3.3 (`main.tex:646-665`), and Remark 2 on higher search radii (`main.tex:724-728`) of
Shyam Murthy and Srinivas Vivek, *Driver Locations Harvesting Attack on pRide* (`arXiv:2210.13263`).

## Main definitions

* `Papers.arxiv_2210_13263.reconstructPoint`: explicit integer trilateration from ordered corner
  squared distances `(D_ll, D_lu, D_rl)`.
* `Papers.arxiv_2210_13263.rectReflections`, `Papers.arxiv_2210_13263.rectReflectionsReal`:
  the Klein-four (`D₂`) reflection orbit of a point in a rectangular grid cell.
* `Papers.arxiv_2210_13263.squareSymmetriesReal`: the dihedral (`D₄`) symmetry orbit of a point
  in a square grid cell.
* `Papers.arxiv_2210_13263.gridCandidatesFromDists`,
  `Papers.arxiv_2210_13263.candidatesInCells`,
  `Papers.arxiv_2210_13263.filterByRiderCircle`: the adversary's explicit candidate-generation
  and rider-circle filtering algorithms (`main.tex:598-627`).
* `Papers.arxiv_2210_13263.harvestLocations`: end-to-end attack combining Section 3.1 unblinding
  with Section 3.2 adjacent-grid reconstruction and rider-circle filtering.

## Main results

* `Papers.arxiv_2210_13263.trilaterateOrdered_unique`: ordered distances to three corners
  `(ll, lu, rl)` uniquely determine a point in `ℝ × ℝ`.
* `Papers.arxiv_2210_13263.reconstructPoint_eq`: exact integer reconstruction from ordered
  corner distances.
* `Papers.arxiv_2210_13263.cornerDistMultisetReal_eq_iff_of_ne_width_height`: for any non-square
  rectangular grid (`g.width ≠ g.height`), the set of ALL points in `ℝ × ℝ` sharing an unordered
  multiset of four corner squared distances is precisely the `≤ 4`-element reflection orbit
  `rectReflectionsReal g p` (`main.tex:598-602`).
* `Papers.arxiv_2210_13263.cornerDistMultisetReal_eq_iff_of_eq_width_height` and
  `Papers.arxiv_2210_13263.square_grid_eight_solutions_counterexample`: on a square grid
  (`g.width = g.height`), the exact solution set is the `≤ 8`-element `D₄` orbit, attaining 8
  distinct integer points on `[0, 4] × [0, 4]`.
* `Papers.arxiv_2210_13263.card_sr1_candidates_le_sixteen` and
  `Papers.arxiv_2210_13263.card_sr1_candidates_eq_sixteen`: across the 4 adjacent grids for
  `SR = 1` on a non-square `GridSystem`, there are at most 16 candidates (and exactly 16 when the
  driver is strictly interior and off both midlines, `main.tex:606-607, 621`).
* `Papers.arxiv_2210_13263.mem_filterByRiderCircle_self` and
  `Papers.arxiv_2210_13263.mem_harvestLocations_self`: guaranteed inclusion of the true driver
  location on the rider-circle (`Metric.sphere`, `main.tex:618-622`).
* `Papers.arxiv_2210_13263.unique_reflection_on_riderCircle`: geometric criterion for the
  rider-circle to uniquely pinpoint the driver among the four reflections in her grid.
* `Papers.arxiv_2210_13263.perturbed_driver_recovered_within_radius`: Section 3.3 perturbation
  analysis (`main.tex:646-665`).
-/

public section

namespace Papers.arxiv_2210_13263

/-! ### Ordered trilateration uniqueness and explicit integer reconstruction -/

/-- Explicit integer trilateration from ordered corner squared distances `(D_ll, D_lu, D_rl)` of
grid cell `g`. -/
@[expose] def reconstructPoint (g : RectGrid) (d_ll d_lu d_rl : ℤ) : ℤ × ℤ :=
  ((g.width * (g.xMin + g.xMax) + (d_ll - d_rl)) / (2 * g.width),
   (g.height * (g.yMin + g.yMax) + (d_ll - d_lu)) / (2 * g.height))

/-- Ordered trilateration uniqueness over `ℝ × ℝ`: any two points in `ℝ × ℝ` with equal squared
distances to the three non-collinear corners `(ll, lu, rl)` of `g` coincide. -/
theorem trilaterateOrdered_unique (g : RectGrid) {p q : ℝ × ℝ}
    (hll : g.cornerSqDistReal q .ll = g.cornerSqDistReal p .ll)
    (hlu : g.cornerSqDistReal q .lu = g.cornerSqDistReal p .lu)
    (hrl : g.cornerSqDistReal q .rl = g.cornerSqDistReal p .rl) :
    q = p := by
  have hw : (0 : ℝ) < (g.xMax : ℝ) - (g.xMin : ℝ) := by
    exact_mod_cast sub_pos.mpr g.hx
  have hh : (0 : ℝ) < (g.yMax : ℝ) - (g.yMin : ℝ) := by
    exact_mod_cast sub_pos.mpr g.hy
  simp only [RectGrid.cornerSqDistReal_ll, RectGrid.cornerSqDistReal_lu,
    RectGrid.cornerSqDistReal_rl] at hll hlu hrl
  have hx_mul : ((g.xMax : ℝ) - (g.xMin : ℝ)) * (q.1 - p.1) = 0 := by linarith
  have hy_mul : ((g.yMax : ℝ) - (g.yMin : ℝ)) * (q.2 - p.2) = 0 := by linarith
  have hx : q.1 = p.1 := sub_eq_zero.mp ((mul_eq_zero.mp hx_mul).resolve_left (ne_of_gt hw))
  have hy : q.2 = p.2 := sub_eq_zero.mp ((mul_eq_zero.mp hy_mul).resolve_left (ne_of_gt hh))
  exact Prod.ext hx hy

/-- Exact integer reconstruction theorem: `reconstructPoint` recovers `p` identically from its
three corner squared distances `(D_ll, D_lu, D_rl)`. -/
theorem reconstructPoint_eq (g : RectGrid) (p : ℤ × ℤ) :
    reconstructPoint g (g.cornerSqDist p .ll) (g.cornerSqDist p .lu)
      (g.cornerSqDist p .rl) = p := by
  unfold reconstructPoint
  rw [g.width_eq_sub, g.height_eq_sub, RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_lu,
      RectGrid.cornerSqDist_rl]
  have hw : 2 * (g.xMax - g.xMin) ≠ 0 := by linarith [g.hx]
  have hh : 2 * (g.yMax - g.yMin) ≠ 0 := by linarith [g.hy]
  have hx : (g.xMax - g.xMin) * (g.xMin + g.xMax) +
      (((g.xMin - p.1) ^ 2 + (g.yMin - p.2) ^ 2) -
       ((g.xMax - p.1) ^ 2 + (g.yMin - p.2) ^ 2)) =
      (2 * (g.xMax - g.xMin)) * p.1 := by ring
  have hy : (g.yMax - g.yMin) * (g.yMin + g.yMax) +
      (((g.xMin - p.1) ^ 2 + (g.yMin - p.2) ^ 2) -
       ((g.xMin - p.1) ^ 2 + (g.yMax - p.2) ^ 2)) =
      (2 * (g.yMax - g.yMin)) * p.2 := by ring
  exact Prod.ext (by rw [hx, Int.mul_ediv_cancel_left p.1 hw])
                 (by rw [hy, Int.mul_ediv_cancel_left p.2 hh])

/-! ### Unordered corner distances: Klein-4 (`D₂`) vs Dihedral (`D₄`) classification -/

/-- The Klein-four (`D₂`) orbit of a point `p : ℤ × ℤ` under horizontal and vertical reflections
across the midlines of rectangular grid cell `g` (`main.tex:598-602`). -/
@[expose] def rectReflections (g : RectGrid) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {p, (g.centerX2 - p.1, p.2), (p.1, g.centerY2 - p.2), (g.centerX2 - p.1, g.centerY2 - p.2)}

/-- The Klein-four (`D₂`) reflection orbit of a real point `p : ℝ × ℝ` in grid cell `g`. -/
@[expose] def rectReflectionsReal (g : RectGrid) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | (q.1 = p.1 ∨ q.1 = (g.centerX2 : ℝ) - p.1) ∧
               (q.2 = p.2 ∨ q.2 = (g.centerY2 : ℝ) - p.2)}

/-- The dihedral (`D₄`) symmetry orbit of a real point `p : ℝ × ℝ` in a square grid cell `g`,
adding the four diagonal reflections / 90°-rotations `(cx ± (y - cy), cy ± (x - cx))`. -/
@[expose] noncomputable def squareSymmetriesReal (g : RectGrid) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  let cx : ℝ := (g.centerX2 : ℝ) / 2
  let cy : ℝ := (g.centerY2 : ℝ) / 2
  {q : ℝ × ℝ | ((q.1 - cx) ^ 2 = (p.1 - cx) ^ 2 ∧ (q.2 - cy) ^ 2 = (p.2 - cy) ^ 2) ∨
               ((q.1 - cx) ^ 2 = (p.2 - cy) ^ 2 ∧ (q.2 - cy) ^ 2 = (p.1 - cx) ^ 2)}

/-- Membership of the original point `p` in its reflection orbit `rectReflections g p`. -/
theorem self_mem_rectReflections (g : RectGrid) (p : ℤ × ℤ) : p ∈ rectReflections g p := by
  rw [rectReflections]
  exact Finset.mem_insert_self p {(g.centerX2 - p.1, p.2), (p.1, g.centerY2 - p.2),
    (g.centerX2 - p.1, g.centerY2 - p.2)}

/-- Every grid cell contains all four reflections of any point it contains. -/
theorem contains_of_mem_rectReflections {g : RectGrid} {p q : ℤ × ℤ}
    (hp : g.Contains p) (hq : q ∈ rectReflections g p) : g.Contains q := by
  unfold rectReflections at hq
  rw [g.centerX2_eq_add, g.centerY2_eq_add] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hp
  · exact ⟨by linarith [hp.2.1], by linarith [hp.1], hp.2.2.1, hp.2.2.2⟩
  · exact ⟨hp.1, hp.2.1, by linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩
  · exact ⟨by linarith [hp.2.1], by linarith [hp.1], by linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩

/-- Strict interior membership is preserved by all four reflections. -/
theorem containsStrict_of_mem_rectReflections {g : RectGrid} {p q : ℤ × ℤ}
    (hp : g.ContainsStrict p) (hq : q ∈ rectReflections g p) : g.ContainsStrict q := by
  unfold rectReflections at hq
  rw [g.centerX2_eq_add, g.centerY2_eq_add] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hp
  · exact ⟨by linarith [hp.2.1], by linarith [hp.1], hp.2.2.1, hp.2.2.2⟩
  · exact ⟨hp.1, hp.2.1, by linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩
  · exact ⟨by linarith [hp.2.1], by linarith [hp.1], by linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩

/-- The reflection orbit always has cardinality at most 4. -/
theorem card_rectReflections_le_four (g : RectGrid) (p : ℤ × ℤ) :
    (rectReflections g p).card ≤ 4 := by
  rw [rectReflections]
  exact le_trans (Finset.card_insert_le p {(g.centerX2 - p.1, p.2), (p.1, g.centerY2 - p.2),
      (g.centerX2 - p.1, g.centerY2 - p.2)})
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (by simp))))))

/-- The reflection orbit has cardinality exactly 4 if and only if `p` does not lie on either
midline of `g`. -/
theorem card_rectReflections_eq_four_iff (g : RectGrid) (p : ℤ × ℤ) :
    (rectReflections g p).card = 4 ↔ 2 * p.1 ≠ g.centerX2 ∧ 2 * p.2 ≠ g.centerY2 := by
  unfold rectReflections
  constructor
  · intro hcard
    constructor
    · intro hx
      have heq : (g.centerX2 - p.1, p.2) = p := Prod.ext (by omega) rfl
      rw [heq, Finset.insert_idem] at hcard
      have hle : ({p, (p.1, g.centerY2 - p.2), (g.centerX2 - p.1, g.centerY2 - p.2)} :
          Finset (ℤ × ℤ)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · intro hy
      have heq : (p.1, g.centerY2 - p.2) = p := Prod.ext rfl (by omega)
      rw [heq] at hcard
      have hsub : ({p, (g.centerX2 - p.1, p.2), p,
          (g.centerX2 - p.1, g.centerY2 - p.2)} : Finset (ℤ × ℤ)) =
          {p, (g.centerX2 - p.1, p.2), (g.centerX2 - p.1, g.centerY2 - p.2)} := by
        ext z; simp; tauto
      rw [hsub] at hcard
      have hle : ({p, (g.centerX2 - p.1, p.2), (g.centerX2 - p.1, g.centerY2 - p.2)} :
          Finset (ℤ × ℤ)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
  · rintro ⟨hx, hy⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.ext_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

private lemma cornerDistMultisetReal_invariants (g : RectGrid) (p : ℝ × ℝ) :
    let cx : ℝ := (g.centerX2 : ℝ) / 2
    let cy : ℝ := (g.centerY2 : ℝ) / 2
    let a : ℝ := (g.width : ℝ) / 2
    let b : ℝ := (g.height : ℝ) / 2
    let u : ℝ := p.1 - cx
    let v : ℝ := p.2 - cy
    let S : ℝ := u ^ 2 + v ^ 2 + a ^ 2 + b ^ 2
    let M := g.cornerDistMultisetReal p
    M.sum = 4 * S ∧
    (M.map (fun z => (z - S) ^ 2)).sum = 16 * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) ∧
    (M.map (fun z => z - S)).prod = 16 * (a ^ 2 * u ^ 2 - b ^ 2 * v ^ 2) ^ 2 := by
  intro cx cy a b u v S M
  have hll : g.cornerSqDistReal p .ll = S + 2 * a * u + 2 * b * v := by
    rw [RectGrid.cornerSqDistReal_ll, g.xMin_real_eq, g.yMin_real_eq]
    dsimp only [S, u, v, cx, cy, a, b]; ring
  have hlu : g.cornerSqDistReal p .lu = S + 2 * a * u - 2 * b * v := by
    rw [RectGrid.cornerSqDistReal_lu, g.xMin_real_eq, g.yMax_real_eq]
    dsimp only [S, u, v, cx, cy, a, b]; ring
  have hrl : g.cornerSqDistReal p .rl = S - 2 * a * u + 2 * b * v := by
    rw [RectGrid.cornerSqDistReal_rl, g.xMax_real_eq, g.yMin_real_eq]
    dsimp only [S, u, v, cx, cy, a, b]; ring
  have hru : g.cornerSqDistReal p .ru = S - 2 * a * u - 2 * b * v := by
    rw [RectGrid.cornerSqDistReal_ru, g.xMax_real_eq, g.yMax_real_eq]
    dsimp only [S, u, v, cx, cy, a, b]; ring
  have hM : M = ↑[S + 2 * a * u + 2 * b * v, S + 2 * a * u - 2 * b * v,
                  S - 2 * a * u + 2 * b * v, S - 2 * a * u - 2 * b * v] := by
    dsimp only [M]
    rw [g.cornerDistMultisetReal_eq_ofList, hll, hlu, hrl, hru]
  rw [hM]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil]; ring
  · simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe,
      List.sum_cons, List.sum_nil]; ring
  · simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe,
      List.prod_cons, List.prod_nil]; ring

private lemma cornerDistMultisetReal_eq_of_sq_eq (g : RectGrid) {p q : ℝ × ℝ}
    (hx : (q.1 - (g.centerX2 : ℝ) / 2) ^ 2 = (p.1 - (g.centerX2 : ℝ) / 2) ^ 2)
    (hy : (q.2 - (g.centerY2 : ℝ) / 2) ^ 2 = (p.2 - (g.centerY2 : ℝ) / 2) ^ 2) :
    g.cornerDistMultisetReal q = g.cornerDistMultisetReal p := by
  set cx : ℝ := (g.centerX2 : ℝ) / 2
  set cy : ℝ := (g.centerY2 : ℝ) / 2
  have hxu : q.1 - cx = p.1 - cx ∨ q.1 - cx = -(p.1 - cx) := sq_eq_sq_iff_eq_or_eq_neg.mp hx
  have hyv : q.2 - cy = p.2 - cy ∨ q.2 - cy = -(p.2 - cy) := sq_eq_sq_iff_eq_or_eq_neg.mp hy
  have hq1 : q.1 = p.1 ∨ q.1 = (g.xMin : ℝ) + g.xMax - p.1 := by
    rcases hxu with h | h
    · left; linarith
    · right; dsimp only [cx] at h; rw [g.centerX2_eq_add] at h; push_cast at h; linarith
  have hq2 : q.2 = p.2 ∨ q.2 = (g.yMin : ℝ) + g.yMax - p.2 := by
    rcases hyv with h | h
    · left; linarith
    · right; dsimp only [cy] at h; rw [g.centerY2_eq_add] at h; push_cast at h; linarith
  rw [g.cornerDistMultisetReal_eq_ofList, g.cornerDistMultisetReal_eq_ofList]
  simp only [RectGrid.cornerSqDistReal_ll, RectGrid.cornerSqDistReal_lu,
    RectGrid.cornerSqDistReal_rl, RectGrid.cornerSqDistReal_ru]
  rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2]
    have e1 : ((g.yMin : ℝ) - ((g.yMin : ℝ) + g.yMax - p.2)) ^ 2 = ((g.yMax : ℝ) - p.2) ^ 2 := by
      ring
    have e2 : ((g.yMax : ℝ) - ((g.yMin : ℝ) + g.yMax - p.2)) ^ 2 = ((g.yMin : ℝ) - p.2) ^ 2 := by
      ring
    rw [e1, e2]
    exact Quotient.sound ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))
  · rw [h1, h2]
    have e1 : ((g.xMin : ℝ) - ((g.xMin : ℝ) + g.xMax - p.1)) ^ 2 = ((g.xMax : ℝ) - p.1) ^ 2 := by
      ring
    have e2 : ((g.xMax : ℝ) - ((g.xMin : ℝ) + g.xMax - p.1)) ^ 2 = ((g.xMin : ℝ) - p.1) ^ 2 := by
      ring
    rw [e1, e2]
    apply Quotient.sound
    have p1 : List.Perm
        [((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2,
         ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2,
         ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2,
         ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2]
        [((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2,
         ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2,
         ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2,
         ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2] := by
      have := List.perm_append_comm
        (l₁ := [((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2,
                ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2])
        (l₂ := [((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2,
                ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2])
      simpa using this
    exact p1
  · rw [h1, h2]
    have ex1 : ((g.xMin : ℝ) - ((g.xMin : ℝ) + g.xMax - p.1)) ^ 2 = ((g.xMax : ℝ) - p.1) ^ 2 := by
      ring
    have ex2 : ((g.xMax : ℝ) - ((g.xMin : ℝ) + g.xMax - p.1)) ^ 2 = ((g.xMin : ℝ) - p.1) ^ 2 := by
      ring
    have ey1 : ((g.yMin : ℝ) - ((g.yMin : ℝ) + g.yMax - p.2)) ^ 2 = ((g.yMax : ℝ) - p.2) ^ 2 := by
      ring
    have ey2 : ((g.yMax : ℝ) - ((g.yMin : ℝ) + g.yMax - p.2)) ^ 2 = ((g.yMin : ℝ) - p.2) ^ 2 := by
      ring
    rw [ex1, ex2, ey1, ey2]
    exact Quotient.sound (List.reverse_perm
      [((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2,
       ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2,
       ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2,
       ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2])

/-- **Exact Geometric Classification for Non-Square Rectangular Grids** (`main.tex:598-602`):
for ANY non-square rectangular grid cell (`g.width ≠ g.height`), the set of ALL points `q : ℝ × ℝ`
having the same unordered multiset of four corner squared distances as `p` is precisely the
`≤ 4`-element Klein-four reflection orbit `rectReflectionsReal g p`. -/
theorem cornerDistMultisetReal_eq_iff_of_ne_width_height {g : RectGrid}
    (hne : g.width ≠ g.height) (p q : ℝ × ℝ) :
    g.cornerDistMultisetReal q = g.cornerDistMultisetReal p ↔ q ∈ rectReflectionsReal g p := by
  let cx : ℝ := (g.centerX2 : ℝ) / 2
  let cy : ℝ := (g.centerY2 : ℝ) / 2
  let a : ℝ := (g.width : ℝ) / 2
  let b : ℝ := (g.height : ℝ) / 2
  constructor
  · intro hM
    obtain ⟨hsum_p, hsq_p, _⟩ := cornerDistMultisetReal_invariants g p
    obtain ⟨hsum_q, hsq_q, _⟩ := cornerDistMultisetReal_invariants g q
    have hS : (q.1 - cx) ^ 2 + (q.2 - cy) ^ 2 + a ^ 2 + b ^ 2 =
        (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 + a ^ 2 + b ^ 2 := by
      have hsum_eq : (g.cornerDistMultisetReal q).sum = (g.cornerDistMultisetReal p).sum := by
        rw [hM]
      rw [hsum_q, hsum_p] at hsum_eq
      dsimp only [cx, cy, a, b]
      linarith
    have huv : (q.1 - cx) ^ 2 + (q.2 - cy) ^ 2 = (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 := by linarith
    have hab_uv : a ^ 2 * (q.1 - cx) ^ 2 + b ^ 2 * (q.2 - cy) ^ 2 =
        a ^ 2 * (p.1 - cx) ^ 2 + b ^ 2 * (p.2 - cy) ^ 2 := by
      have hmap : ((g.cornerDistMultisetReal q).map
          (fun z => (z - ((q.1 - cx) ^ 2 + (q.2 - cy) ^ 2 + a ^ 2 + b ^ 2)) ^ 2)).sum =
          ((g.cornerDistMultisetReal p).map
          (fun z => (z - ((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 + a ^ 2 + b ^ 2)) ^ 2)).sum := by
        rw [hM, hS]
      dsimp only [cx, cy, a, b] at hmap ⊢
      rw [hsq_q, hsq_p] at hmap
      linarith
    have ha_pos : 0 < a := by
      have hw : (0 : ℝ) < (g.width : ℝ) := by exact_mod_cast g.width_pos
      dsimp only [a]
      linarith
    have hb_pos : 0 < b := by
      have hh : (0 : ℝ) < (g.height : ℝ) := by exact_mod_cast g.height_pos
      dsimp only [b]
      linarith
    have hab_ne : a ≠ b := by
      intro h; apply hne
      have : (g.width : ℝ) = (g.height : ℝ) := by dsimp only [a, b] at h; linarith
      exact_mod_cast this
    have hab_sq_ne : a ^ 2 - b ^ 2 ≠ 0 := by
      have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr hab_ne) (ne_of_gt (add_pos ha_pos hb_pos))
    have hu_sq : (q.1 - cx) ^ 2 = (p.1 - cx) ^ 2 := by
      have hdiff : (a ^ 2 - b ^ 2) * ((q.1 - cx) ^ 2 - (p.1 - cx) ^ 2) = 0 := by
        calc (a ^ 2 - b ^ 2) * ((q.1 - cx) ^ 2 - (p.1 - cx) ^ 2)
            = (a ^ 2 * (q.1 - cx) ^ 2 + b ^ 2 * (q.2 - cy) ^ 2) -
              (a ^ 2 * (p.1 - cx) ^ 2 + b ^ 2 * (p.2 - cy) ^ 2) -
              b ^ 2 * (((q.1 - cx) ^ 2 + (q.2 - cy) ^ 2) -
                       ((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2)) := by ring
          _ = 0 := by rw [hab_uv, huv]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hab_sq_ne)
    have hv_sq : (q.2 - cy) ^ 2 = (p.2 - cy) ^ 2 := by linarith
    have hxu := sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq
    have hyv := sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq
    refine ⟨?_, ?_⟩
    · rcases hxu with h | h
      · left; linarith
      · right; dsimp only [cx] at h; linarith
    · rcases hyv with h | h
      · left; linarith
      · right; dsimp only [cy] at h; linarith
  · rintro ⟨hx, hy⟩
    apply cornerDistMultisetReal_eq_of_sq_eq g
    · rcases hx with h | h
      · rw [h]
      · rw [h]; ring
    · rcases hy with h | h
      · rw [h]
      · rw [h]; ring

/-- Every reflection in `rectReflections g p` preserves the integer corner-distance multiset. -/
theorem cornerDistMultiset_eq_of_mem_rectReflections (g : RectGrid) {p q : ℤ × ℤ}
    (hq : q ∈ rectReflections g p) : g.cornerDistMultiset q = g.cornerDistMultiset p := by
  unfold rectReflections at hq
  rw [g.centerX2_eq_add, g.centerY2_eq_add] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rw [g.cornerDistMultiset_eq_ofList, g.cornerDistMultiset_eq_ofList]
  simp only [RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_lu,
    RectGrid.cornerSqDist_rl, RectGrid.cornerSqDist_ru]
  rcases hq with rfl | rfl | rfl | rfl
  · rfl
  · have e1 : (g.xMin - (g.xMin + g.xMax - p.1)) ^ 2 = (g.xMax - p.1) ^ 2 := by ring
    have e2 : (g.xMax - (g.xMin + g.xMax - p.1)) ^ 2 = (g.xMin - p.1) ^ 2 := by ring
    rw [e1, e2]
    have hp : List.Perm
        [(g.xMax - p.1) ^ 2 + (g.yMin - p.2) ^ 2, (g.xMax - p.1) ^ 2 + (g.yMax - p.2) ^ 2,
         (g.xMin - p.1) ^ 2 + (g.yMin - p.2) ^ 2, (g.xMin - p.1) ^ 2 + (g.yMax - p.2) ^ 2]
        [(g.xMin - p.1) ^ 2 + (g.yMin - p.2) ^ 2, (g.xMin - p.1) ^ 2 + (g.yMax - p.2) ^ 2,
         (g.xMax - p.1) ^ 2 + (g.yMin - p.2) ^ 2, (g.xMax - p.1) ^ 2 + (g.yMax - p.2) ^ 2] := by
      simpa using List.perm_append_comm
        (l₁ := [(g.xMax - p.1) ^ 2 + (g.yMin - p.2) ^ 2, (g.xMax - p.1) ^ 2 + (g.yMax - p.2) ^ 2])
        (l₂ := [(g.xMin - p.1) ^ 2 + (g.yMin - p.2) ^ 2, (g.xMin - p.1) ^ 2 + (g.yMax - p.2) ^ 2])
    exact Quotient.sound hp
  · have e1 : (g.yMin - (g.yMin + g.yMax - p.2)) ^ 2 = (g.yMax - p.2) ^ 2 := by ring
    have e2 : (g.yMax - (g.yMin + g.yMax - p.2)) ^ 2 = (g.yMin - p.2) ^ 2 := by ring
    rw [e1, e2]
    exact Quotient.sound ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))
  · have ex1 : (g.xMin - (g.xMin + g.xMax - p.1)) ^ 2 = (g.xMax - p.1) ^ 2 := by ring
    have ex2 : (g.xMax - (g.xMin + g.xMax - p.1)) ^ 2 = (g.xMin - p.1) ^ 2 := by ring
    have ey1 : (g.yMin - (g.yMin + g.yMax - p.2)) ^ 2 = (g.yMax - p.2) ^ 2 := by ring
    have ey2 : (g.yMax - (g.yMin + g.yMax - p.2)) ^ 2 = (g.yMin - p.2) ^ 2 := by ring
    rw [ex1, ex2, ey1, ey2]
    exact Quotient.sound (List.reverse_perm
      [(g.xMin - p.1) ^ 2 + (g.yMin - p.2) ^ 2, (g.xMin - p.1) ^ 2 + (g.yMax - p.2) ^ 2,
       (g.xMax - p.1) ^ 2 + (g.yMin - p.2) ^ 2, (g.xMax - p.1) ^ 2 + (g.yMax - p.2) ^ 2])

/-- Integer specialization of the non-square classification: for any non-square grid cell `g`,
an integer point `q` shares `p`'s unordered corner-distance multiset iff `q ∈ rectReflections g p`.
-/
theorem cornerDistMultiset_eq_iff_of_ne_width_height {g : RectGrid}
    (hne : g.width ≠ g.height) (p q : ℤ × ℤ) :
    g.cornerDistMultiset q = g.cornerDistMultiset p ↔ q ∈ rectReflections g p := by
  constructor
  · intro h
    have hR : g.cornerDistMultisetReal ((q.1 : ℝ), (q.2 : ℝ)) =
        g.cornerDistMultisetReal ((p.1 : ℝ), (p.2 : ℝ)) := by
      rw [← g.cornerDistMultiset_map_cast, ← g.cornerDistMultiset_map_cast, h]
    obtain ⟨hx, hy⟩ := (cornerDistMultisetReal_eq_iff_of_ne_width_height hne _ _).mp hR
    have hxZ : q.1 = p.1 ∨ q.1 = g.centerX2 - p.1 := by
      rcases hx with h1 | h1
      · left; dsimp only at h1; exact_mod_cast h1
      · right; dsimp only at h1; exact_mod_cast h1
    have hyZ : q.2 = p.2 ∨ q.2 = g.centerY2 - p.2 := by
      rcases hy with h2 | h2
      · left; dsimp only at h2; exact_mod_cast h2
      · right; dsimp only at h2; exact_mod_cast h2
    unfold rectReflections
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    rcases hxZ with h1 | h1 <;> rcases hyZ with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  · exact cornerDistMultiset_eq_of_mem_rectReflections g

/-- **Exact Geometric Classification for Square Grids (`g.width = g.height`)**:
on a square grid cell, the set of ALL points `q : ℝ × ℝ` sharing `p`'s unordered corner-distance
multiset is the `≤ 8`-element dihedral `D₄` symmetry orbit `squareSymmetriesReal g p`. -/
theorem cornerDistMultisetReal_eq_iff_of_eq_width_height {g : RectGrid}
    (hsq : g.width = g.height) (p q : ℝ × ℝ) :
    g.cornerDistMultisetReal q = g.cornerDistMultisetReal p ↔ q ∈ squareSymmetriesReal g p := by
  let cx : ℝ := (g.centerX2 : ℝ) / 2
  let cy : ℝ := (g.centerY2 : ℝ) / 2
  let a : ℝ := (g.width : ℝ) / 2
  have hb_eq : (g.height : ℝ) / 2 = a := by dsimp only [a]; rw [hsq]
  have ha_pos : 0 < a := by
    have hw : (0 : ℝ) < (g.width : ℝ) := by exact_mod_cast g.width_pos
    dsimp only [a]
    linarith
  constructor
  · intro hM
    obtain ⟨hsum_p, _, hprod_p⟩ := cornerDistMultisetReal_invariants g p
    obtain ⟨hsum_q, _, hprod_q⟩ := cornerDistMultisetReal_invariants g q
    rw [hb_eq] at hsum_p hprod_p hsum_q hprod_q
    have hS : (q.1 - cx) ^ 2 + (q.2 - cy) ^ 2 + a ^ 2 + a ^ 2 =
        (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 + a ^ 2 + a ^ 2 := by
      have hsum_eq : (g.cornerDistMultisetReal q).sum = (g.cornerDistMultisetReal p).sum := by
        rw [hM]
      rw [hsum_q, hsum_p] at hsum_eq
      dsimp only [cx, cy, a]
      linarith
    have huv : (q.1 - cx) ^ 2 + (q.2 - cy) ^ 2 = (p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 := by linarith
    have hprod_eq : 16 * (a ^ 2 * (q.1 - cx) ^ 2 - a ^ 2 * (q.2 - cy) ^ 2) ^ 2 =
        16 * (a ^ 2 * (p.1 - cx) ^ 2 - a ^ 2 * (p.2 - cy) ^ 2) ^ 2 := by
      have hm : ((g.cornerDistMultisetReal q).map
          (fun z => z - ((q.1 - cx) ^ 2 + (q.2 - cy) ^ 2 + a ^ 2 + a ^ 2))).prod =
          ((g.cornerDistMultisetReal p).map
          (fun z => z - ((p.1 - cx) ^ 2 + (p.2 - cy) ^ 2 + a ^ 2 + a ^ 2))).prod := by
        rw [hM, hS]
      dsimp only [cx, cy, a] at hm ⊢
      rw [hprod_q, hprod_p] at hm
      exact hm
    have ha4_ne : (16 : ℝ) * a ^ 4 ≠ 0 := by positivity
    have hdiff_sq : ((q.1 - cx) ^ 2 - (q.2 - cy) ^ 2) ^ 2 =
        ((p.1 - cx) ^ 2 - (p.2 - cy) ^ 2) ^ 2 := by
      have hfac : (16 * a ^ 4) * (((q.1 - cx) ^ 2 - (q.2 - cy) ^ 2) ^ 2 -
          ((p.1 - cx) ^ 2 - (p.2 - cy) ^ 2) ^ 2) = 0 := by
        calc (16 * a ^ 4) * (((q.1 - cx) ^ 2 - (q.2 - cy) ^ 2) ^ 2 -
              ((p.1 - cx) ^ 2 - (p.2 - cy) ^ 2) ^ 2)
            = 16 * (a ^ 2 * (q.1 - cx) ^ 2 - a ^ 2 * (q.2 - cy) ^ 2) ^ 2 -
              16 * (a ^ 2 * (p.1 - cx) ^ 2 - a ^ 2 * (p.2 - cy) ^ 2) ^ 2 := by ring
          _ = 0 := by rw [hprod_eq, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha4_ne)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with h1 | h2
    · left
      dsimp only [cx, cy] at huv h1
      exact ⟨by linarith, by linarith⟩
    · right
      dsimp only [cx, cy] at huv h2
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact cornerDistMultisetReal_eq_of_sq_eq g hx hy
    · set p' : ℝ × ℝ := (cx + (p.2 - cy), cy + (p.1 - cx))
      have hqp' : g.cornerDistMultisetReal q = g.cornerDistMultisetReal p' := by
        apply cornerDistMultisetReal_eq_of_sq_eq g
        · have heq : p'.1 - (g.centerX2 : ℝ) / 2 = p.2 - (g.centerY2 : ℝ) / 2 := by
            dsimp only [p', cx, cy]; ring
          rw [heq]; exact hx
        · have heq : p'.2 - (g.centerY2 : ℝ) / 2 = p.1 - (g.centerX2 : ℝ) / 2 := by
            dsimp only [p', cx, cy]; ring
          rw [heq]; exact hy
      rw [hqp']
      have hxw : (g.xMin : ℝ) = cx - a ∧ (g.xMax : ℝ) = cx + a :=
        ⟨g.xMin_real_eq, g.xMax_real_eq⟩
      have hyw : (g.yMin : ℝ) = cy - a ∧ (g.yMax : ℝ) = cy + a := by
        rw [← hb_eq]
        exact ⟨g.yMin_real_eq, g.yMax_real_eq⟩
      rw [g.cornerDistMultisetReal_eq_ofList, g.cornerDistMultisetReal_eq_ofList]
      simp only [RectGrid.cornerSqDistReal_ll, RectGrid.cornerSqDistReal_lu,
        RectGrid.cornerSqDistReal_rl, RectGrid.cornerSqDistReal_ru]
      have e_ll : ((g.xMin : ℝ) - p'.1) ^ 2 + ((g.yMin : ℝ) - p'.2) ^ 2 =
          ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2 := by
        dsimp only [p']; rw [hxw.1, hyw.1]; ring
      have e_lu : ((g.xMin : ℝ) - p'.1) ^ 2 + ((g.yMax : ℝ) - p'.2) ^ 2 =
          ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2 := by
        dsimp only [p']; rw [hxw.1, hxw.2, hyw.1, hyw.2]; ring
      have e_rl : ((g.xMax : ℝ) - p'.1) ^ 2 + ((g.yMin : ℝ) - p'.2) ^ 2 =
          ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2 := by
        dsimp only [p']; rw [hxw.1, hxw.2, hyw.1, hyw.2]; ring
      have e_ru : ((g.xMax : ℝ) - p'.1) ^ 2 + ((g.yMax : ℝ) - p'.2) ^ 2 =
          ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2 := by
        dsimp only [p']; rw [hxw.2, hyw.2]; ring
      rw [e_ll, e_lu, e_rl, e_ru]
      exact Quotient.sound (List.Perm.cons _ (List.Perm.swap _ _ _))

/-- Formalization Note witness (`main.tex:598-602, 621`): on a square grid `[0, 4] × [0, 4]`,
the unordered corner-distance multiset `{1, 9, 17, 25}` of `(0, 1)` is shared by **8** distinct
integer points inside the grid (the full dihedral `D₄` orbit), rather than 4. -/
theorem square_grid_eight_solutions_counterexample :
    let g : RectGrid := ⟨0, 4, 0, 4, by omega, by omega⟩
    let p : ℤ × ℤ := (0, 1)
    let pts : Finset (ℤ × ℤ) :=
      {(0, 1), (0, 3), (4, 1), (4, 3), (1, 0), (3, 0), (1, 4), (3, 4)}
    g.width = g.height ∧ pts.card = 8 ∧
    ∀ q ∈ pts, g.Contains q ∧ g.cornerDistMultiset q = g.cornerDistMultiset p := by
  refine ⟨rfl, by decide, ?_⟩
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩

/-! ### Adversary candidate generation across grids and rider-circle filtering -/

/-- Raw 8-point algebraic trial set inside grid cell `g` built solely from the sorted unblinded
corner squared distances `s = [m₀, m₁, m₂, m₃]` (with zero knowledge of the driver's coordinates).
-/
@[expose] def rawTrialPoints (g : RectGrid) (s : List ℤ) : Finset (ℤ × ℤ) :=
  let δ₁ := s.getD 1 0 - s.getD 0 0
  let δ₂ := s.getD 2 0 - s.getD 0 0
  let w2 := 2 * g.width
  let h2 := 2 * g.height
  let cxw := g.width * g.centerX2
  let cyh := g.height * g.centerY2
  {((cxw + δ₁) / w2, (cyh + δ₂) / h2), ((cxw + δ₁) / w2, (cyh - δ₂) / h2),
   ((cxw - δ₁) / w2, (cyh + δ₂) / h2), ((cxw - δ₁) / w2, (cyh - δ₂) / h2),
   ((cxw + δ₂) / w2, (cyh + δ₁) / h2), ((cxw + δ₂) / w2, (cyh - δ₁) / h2),
   ((cxw - δ₂) / w2, (cyh + δ₁) / h2), ((cxw - δ₂) / w2, (cyh - δ₁) / h2)}

/-- Adversary's explicit per-grid candidate recovery from an unordered list `ds` of four unblinded
corner squared distances (`main.tex:598-602`). -/
@[expose] def gridCandidatesFromDists (g : RectGrid) (ds : List ℤ) : Finset (ℤ × ℤ) :=
  (rawTrialPoints g (ds.mergeSort (· ≤ ·))).filter
    (fun q => g.cornerDistMultiset q = (ds : Multiset ℤ))

/-- Adversary's candidate set across a collection of searched grid cells `searchedCells` in a
uniform `GridSystem` (`SR = 1` uses `GridSystem.adjacentCells riderCell`, `main.tex:595-607`;
higher `SR` uses larger rings, `main.tex:724-728`). -/
@[expose] def candidatesInCells (sys : GridSystem) (searchedCells : Finset (ℤ × ℤ))
    (ds : List ℤ) : Finset (ℤ × ℤ) :=
  searchedCells.biUnion (fun idx => gridCandidatesFromDists (sys.cell idx) ds)

/-- Rider-circle filtering step (`main.tex:618-627`): retains all candidate locations lying on the
circle of squared radius `δ` centered at the rider's location `riderLoc`. -/
@[expose] def filterByRiderCircle (riderLoc : ℤ × ℤ) (δ : ℤ)
    (cands : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  cands.filter (fun q => sqDist riderLoc q = δ)

/-- Bridge to Mathlib's `Metric.sphere` in `EuclideanSpace ℝ (Fin 2)`: every point surviving
`filterByRiderCircle` lies on `Metric.sphere (toEuclidean riderLoc) (Real.sqrt δ)`. -/
theorem toEuclidean_mem_sphere_of_mem_filterByRiderCircle {riderLoc q : ℤ × ℤ} {δ : ℤ}
    {cands : Finset (ℤ × ℤ)} (hq : q ∈ filterByRiderCircle riderLoc δ cands) :
    toEuclidean q ∈ Metric.sphere (toEuclidean riderLoc) (Real.sqrt (δ : ℝ)) := by
  have hdist : sqDist riderLoc q = δ := (Finset.mem_filter.mp hq).2
  rw [Metric.mem_sphere, dist_comm]
  have hsq : dist (toEuclidean riderLoc) (toEuclidean q) ^ 2 = (δ : ℝ) := by
    rw [← coe_sqDist_eq_dist_sq, hdist]
  rw [← hsq, Real.sqrt_sq dist_nonneg]

private lemma sorted_corner_dists_of_perm (g : RectGrid) (p : ℤ × ℤ) {ds : List ℤ}
    (hds : (ds : Multiset ℤ) = g.cornerDistMultiset p) :
    let a := |g.cornerSqDist p .ll - g.cornerSqDist p .rl|
    let b := |g.cornerSqDist p .ll - g.cornerSqDist p .lu|
    let m := min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
             min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2)
    ds.mergeSort (· ≤ ·) = [m, m + min a b, m + max a b, m + a + b] := by
  intro a b m
  have hperm_ds : List.Perm ds [g.cornerSqDist p .ll, g.cornerSqDist p .lu,
      g.cornerSqDist p .rl, g.cornerSqDist p .ru] :=
    Quotient.exact hds
  have h1 := sorted_cornerSqDist_list g p
  have hperm_sort : List.Perm (ds.mergeSort (· ≤ ·))
      ([g.cornerSqDist p .ll, g.cornerSqDist p .lu,
        g.cornerSqDist p .rl, g.cornerSqDist p .ru].mergeSort (· ≤ ·)) :=
    (List.mergeSort_perm ds _).trans (hperm_ds.trans (List.mergeSort_perm _ _).symm)
  have hsorted1 : (ds.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa [decide_eq_true_iff] using
      List.pairwise_mergeSort (le := fun x y : ℤ => decide (x ≤ y))
        (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun x y => by simp [le_total x y])
        ds
  have hsorted2 : ([g.cornerSqDist p .ll, g.cornerSqDist p .lu,
      g.cornerSqDist p .rl, g.cornerSqDist p .ru].mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa [decide_eq_true_iff] using
      List.pairwise_mergeSort (le := fun x y : ℤ => decide (x ≤ y))
        (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun x y => by simp [le_total x y])
        _
  exact (hperm_sort.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted1 hsorted2).trans
    h1

private lemma mem_rawTrialPoints_of_mem_rectReflections (g : RectGrid) (p : ℤ × ℤ) {ds : List ℤ}
    (hds : (ds : Multiset ℤ) = g.cornerDistMultiset p) {q : ℤ × ℤ}
    (hq : q ∈ rectReflections g p) :
    q ∈ rawTrialPoints g (ds.mergeSort (· ≤ ·)) := by
  have hsort := sorted_corner_dists_of_perm g p hds
  set a := |g.cornerSqDist p .ll - g.cornerSqDist p .rl|
  set b := |g.cornerSqDist p .ll - g.cornerSqDist p .lu|
  have ha_eq : a = |g.width * (2 * p.1 - g.centerX2)| := by
    dsimp only [a]
    rw [RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_rl, g.width_eq_sub, g.centerX2_eq_add]
    congr 1; ring
  have hb_eq : b = |g.height * (2 * p.2 - g.centerY2)| := by
    dsimp only [b]
    rw [RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_lu, g.height_eq_sub, g.centerY2_eq_add]
    congr 1; ring
  have hw2_ne : 2 * g.width ≠ 0 := by linarith [g.width_pos]
  have hh2_ne : 2 * g.height ≠ 0 := by linarith [g.height_pos]
  have hpm_x : (g.width * g.centerX2 + a) / (2 * g.width) = p.1 ∧
               (g.width * g.centerX2 - a) / (2 * g.width) = g.centerX2 - p.1 ∨
               (g.width * g.centerX2 + a) / (2 * g.width) = g.centerX2 - p.1 ∧
               (g.width * g.centerX2 - a) / (2 * g.width) = p.1 := by
    rw [ha_eq, abs_mul, abs_of_pos g.width_pos]
    rcases le_total (2 * p.1 - g.centerX2) 0 with h | h
    · right
      rw [abs_of_nonpos h]
      have e1 : g.width * g.centerX2 + g.width * -(2 * p.1 - g.centerX2) =
          (2 * g.width) * (g.centerX2 - p.1) := by ring
      have e2 : g.width * g.centerX2 - g.width * -(2 * p.1 - g.centerX2) =
          (2 * g.width) * p.1 := by ring
      exact ⟨by rw [e1, Int.mul_ediv_cancel_left _ hw2_ne],
             by rw [e2, Int.mul_ediv_cancel_left _ hw2_ne]⟩
    · left
      rw [abs_of_nonneg h]
      have e1 : g.width * g.centerX2 + g.width * (2 * p.1 - g.centerX2) =
          (2 * g.width) * p.1 := by ring
      have e2 : g.width * g.centerX2 - g.width * (2 * p.1 - g.centerX2) =
          (2 * g.width) * (g.centerX2 - p.1) := by ring
      exact ⟨by rw [e1, Int.mul_ediv_cancel_left _ hw2_ne],
             by rw [e2, Int.mul_ediv_cancel_left _ hw2_ne]⟩
  have hpm_y : (g.height * g.centerY2 + b) / (2 * g.height) = p.2 ∧
               (g.height * g.centerY2 - b) / (2 * g.height) = g.centerY2 - p.2 ∨
               (g.height * g.centerY2 + b) / (2 * g.height) = g.centerY2 - p.2 ∧
               (g.height * g.centerY2 - b) / (2 * g.height) = p.2 := by
    rw [hb_eq, abs_mul, abs_of_pos g.height_pos]
    rcases le_total (2 * p.2 - g.centerY2) 0 with h | h
    · right
      rw [abs_of_nonpos h]
      have e1 : g.height * g.centerY2 + g.height * -(2 * p.2 - g.centerY2) =
          (2 * g.height) * (g.centerY2 - p.2) := by ring
      have e2 : g.height * g.centerY2 - g.height * -(2 * p.2 - g.centerY2) =
          (2 * g.height) * p.2 := by ring
      exact ⟨by rw [e1, Int.mul_ediv_cancel_left _ hh2_ne],
             by rw [e2, Int.mul_ediv_cancel_left _ hh2_ne]⟩
    · left
      rw [abs_of_nonneg h]
      have e1 : g.height * g.centerY2 + g.height * (2 * p.2 - g.centerY2) =
          (2 * g.height) * p.2 := by ring
      have e2 : g.height * g.centerY2 - g.height * (2 * p.2 - g.centerY2) =
          (2 * g.height) * (g.centerY2 - p.2) := by ring
      exact ⟨by rw [e1, Int.mul_ediv_cancel_left _ hh2_ne],
             by rw [e2, Int.mul_ediv_cancel_left _ hh2_ne]⟩
  unfold rawTrialPoints
  rw [hsort]
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    add_sub_cancel_left]
  unfold rectReflections at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    rcases hpm_x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hpm_y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      rw [hx1, hx2, hy1, hy2] <;> rcases hq with rfl | rfl | rfl | rfl <;> tauto
  · rw [min_eq_right hba, max_eq_left hba]
    rcases hpm_x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hpm_y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      rw [hx1, hx2, hy1, hy2] <;> rcases hq with rfl | rfl | rfl | rfl <;> tauto

/-- Exact correctness of `gridCandidatesFromDists` on any non-square rectangular grid (`g.width ≠
g.height`): given ANY permutation `ds` of the four corner squared distances of `p`, the adversary's
algorithm recovers **exactly** the `≤ 4`-element reflection orbit `rectReflections g p`. -/
theorem gridCandidatesFromDists_eq_rectReflections {g : RectGrid} (hne : g.width ≠ g.height)
    (p : ℤ × ℤ) {ds : List ℤ} (hds : (ds : Multiset ℤ) = g.cornerDistMultiset p) :
    gridCandidatesFromDists g ds = rectReflections g p := by
  ext q
  simp only [gridCandidatesFromDists, Finset.mem_filter, hds,
    cornerDistMultiset_eq_iff_of_ne_width_height hne]
  constructor
  · exact fun h => h.2
  · exact fun hq => ⟨mem_rawTrialPoints_of_mem_rectReflections g p hds hq, hq⟩

/-- On a uniform non-square `GridSystem`, the adversary's candidate set across `searchedCells`
equals the union of the reflection orbits of the translated driver locations across all searched
cells. -/
theorem candidatesInCells_eq_biUnion {sys : GridSystem} (hne : sys.width ≠ sys.height)
    (searchedCells : Finset (ℤ × ℤ)) (driverCell : ℤ × ℤ) (p : ℤ × ℤ) {ds : List ℤ}
    (hds : (ds : Multiset ℤ) = (sys.cell driverCell).cornerDistMultiset p) :
    candidatesInCells sys searchedCells ds =
      searchedCells.biUnion (fun idx =>
        rectReflections (sys.cell idx) (sys.translatePoint driverCell idx p)) := by
  unfold candidatesInCells
  apply Finset.biUnion_congr rfl
  intro idx _
  have hne_cell : (sys.cell idx).width ≠ (sys.cell idx).height := by
    simp only [GridSystem.cell_width, GridSystem.cell_height]; exact hne
  have hds_idx : (ds : Multiset ℤ) =
      (sys.cell idx).cornerDistMultiset (sys.translatePoint driverCell idx p) := by
    rw [hds, sys.cornerDistMultiset_translatePoint]
  exact gridCandidatesFromDists_eq_rectReflections hne_cell _ hds_idx

/-- General search-radius cardinality bound (Remark 2, `main.tex:724-728`): across any finite set
`searchedCells` of grids in a non-square `GridSystem`, there are at most `4 * searchedCells.card`
equiprobable candidate locations. -/
theorem card_candidatesInCells_le {sys : GridSystem} (hne : sys.width ≠ sys.height)
    (searchedCells : Finset (ℤ × ℤ)) (driverCell : ℤ × ℤ) (p : ℤ × ℤ) {ds : List ℤ}
    (hds : (ds : Multiset ℤ) = (sys.cell driverCell).cornerDistMultiset p) :
    (candidatesInCells sys searchedCells ds).card ≤ 4 * searchedCells.card := by
  rw [candidatesInCells_eq_biUnion hne searchedCells driverCell p hds]
  calc (searchedCells.biUnion fun idx =>
        rectReflections (sys.cell idx) (sys.translatePoint driverCell idx p)).card
      ≤ ∑ idx ∈ searchedCells,
          (rectReflections (sys.cell idx) (sys.translatePoint driverCell idx p)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _idx ∈ searchedCells, 4 :=
        Finset.sum_le_sum fun idx _ => card_rectReflections_le_four _ _
    _ = 4 * searchedCells.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `SR = 1` cardinality bound (`main.tex:606-607, 621`): across the 4 adjacent grids around
`riderCell` in a non-square `GridSystem`, there are at most 16 candidate driver locations. -/
theorem card_sr1_candidates_le_sixteen {sys : GridSystem} (hne : sys.width ≠ sys.height)
    (riderCell driverCell : ℤ × ℤ) (p : ℤ × ℤ) {ds : List ℤ}
    (hds : (ds : Multiset ℤ) = (sys.cell driverCell).cornerDistMultiset p) :
    (candidatesInCells sys (GridSystem.adjacentCells riderCell) ds).card ≤ 16 := by
  have h := card_candidatesInCells_le hne (GridSystem.adjacentCells riderCell) driverCell p hds
  simpa [GridSystem.card_adjacentCells] using h

/-- Exact 16-candidate theorem (`main.tex:606-607, 621`): when `p` lies strictly inside its grid
cell and off both midlines in a non-square `GridSystem`, there are **exactly 16** distinct
equiprobable candidate locations across the four `SR = 1` adjacent grids. -/
theorem card_sr1_candidates_eq_sixteen {sys : GridSystem} (hne : sys.width ≠ sys.height)
    (riderCell driverCell : ℤ × ℤ) (p : ℤ × ℤ)
    (hstrict : (sys.cell driverCell).ContainsStrict p)
    (hx_off : 2 * p.1 ≠ (sys.cell driverCell).centerX2)
    (hy_off : 2 * p.2 ≠ (sys.cell driverCell).centerY2)
    {ds : List ℤ} (hds : (ds : Multiset ℤ) = (sys.cell driverCell).cornerDistMultiset p) :
    (candidatesInCells sys (GridSystem.adjacentCells riderCell) ds).card = 16 := by
  rw [candidatesInCells_eq_biUnion hne (GridSystem.adjacentCells riderCell) driverCell p hds]
  rw [Finset.card_biUnion]
  · have hsum : ∀ idx ∈ GridSystem.adjacentCells riderCell,
        (rectReflections (sys.cell idx) (sys.translatePoint driverCell idx p)).card = 4 := by
      intro idx _
      rw [card_rectReflections_eq_four_iff]
      constructor
      · intro h; apply hx_off
        have heq := sys.centerX2_sub_two_mul_translatePoint driverCell idx p
        linarith
      · intro h; apply hy_off
        have heq := sys.centerY2_sub_two_mul_translatePoint driverCell idx p
        linarith
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, GridSystem.card_adjacentCells]
    rfl
  · intro idx₁ _ idx₂ _ hne_idx
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hs1 := containsStrict_of_mem_rectReflections
      (sys.containsStrict_translatePoint driverCell idx₁ p hstrict) hq1
    have hs2 := containsStrict_of_mem_rectReflections
      (sys.containsStrict_translatePoint driverCell idx₂ p hstrict) hq2
    exact sys.disjoint_containsStrict hne_idx hs1 hs2

/-- **Rider-Circle Inclusion Guarantee** (`main.tex:620-622`):
as long as the driver reports her true coordinates `p` in a searched grid cell
`driverCell ∈ searchedCells`, `p` is guaranteed to belong to the filtered candidate set on the
rider-circle of radius `δ = sqDist riderLoc p` (hence the filtered set is nonempty). -/
theorem mem_filterByRiderCircle_self (sys : GridSystem) {searchedCells : Finset (ℤ × ℤ)}
    {driverCell : ℤ × ℤ} (hcell : driverCell ∈ searchedCells) (riderLoc p : ℤ × ℤ)
    {ds : List ℤ} (hds : (ds : Multiset ℤ) = (sys.cell driverCell).cornerDistMultiset p) :
    p ∈ filterByRiderCircle riderLoc (sqDist riderLoc p)
          (candidatesInCells sys searchedCells ds) := by
  rw [filterByRiderCircle, Finset.mem_filter]
  refine ⟨?_, rfl⟩
  rw [candidatesInCells, Finset.mem_biUnion]
  refine ⟨driverCell, hcell, ?_⟩
  rw [gridCandidatesFromDists, Finset.mem_filter]
  exact ⟨mem_rawTrialPoints_of_mem_rectReflections (sys.cell driverCell) p hds
    (self_mem_rectReflections _ _), hds.symm⟩

/-- Exact geometric condition under which the rider-circle uniquely identifies the true driver `p`
among all four reflections in her grid cell `g`: the rider does not lie on either midline of `g`
and the rider-to-center vector is not orthogonal to the driver-to-center vector. -/
theorem unique_reflection_on_riderCircle (g : RectGrid) (riderLoc p : ℤ × ℤ)
    (hrx : 2 * riderLoc.1 ≠ g.centerX2)
    (hry : 2 * riderLoc.2 ≠ g.centerY2)
    (hnonorth :
      (2 * riderLoc.1 - g.centerX2) * (2 * p.1 - g.centerX2) +
      (2 * riderLoc.2 - g.centerY2) * (2 * p.2 - g.centerY2) ≠ 0) :
    ∀ q ∈ rectReflections g p, sqDist riderLoc q = sqDist riderLoc p → q = p := by
  intro q hq hdist
  unfold rectReflections at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rw [sqDist_coord, sqDist_coord] at hdist
  rcases hq with rfl | rfl | rfl | rfl
  · rfl
  · have hmul : (2 * riderLoc.1 - g.centerX2) * (2 * p.1 - g.centerX2) = 0 := by linarith
    have hp1 : 2 * p.1 = g.centerX2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr hrx))
    exact Prod.ext (by omega) rfl
  · have hmul : (2 * riderLoc.2 - g.centerY2) * (2 * p.2 - g.centerY2) = 0 := by linarith
    have hp2 : 2 * p.2 = g.centerY2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr hry))
    exact Prod.ext rfl (by omega)
  · exfalso
    apply hnonorth
    linarith

/-! ### End-to-end harvesting pipeline and Section 3.3 perturbation analysis -/

/-- Helper executing Section 3.1 unblinding and Section 3.2 adjacent-grid + rider-circle recovery
for a candidate multiplicative blinding factor `eHat`, guarded by positivity of `eHat` and exact
integer divisibility of all shifted corner values `bc.vCorner c - rHat`. -/
@[expose] def harvestLocationsWithE (sys : GridSystem) (riderCell : ℤ × ℤ) (riderLoc : ℤ × ℤ)
    (dThreshold δ : ℤ) (bc : BlindedComparison) (eHat : ℕ) : Finset (ℤ × ℤ) :=
  let rHat := recoverR eHat dThreshold bc.vThreshold
  if 0 < eHat ∧ ∀ c : Corner, (eHat : ℤ) ∣ bc.vCorner c - rHat then
    let ds : List ℤ :=
      [recoverCornerDist eHat rHat (bc.vCorner .ll),
       recoverCornerDist eHat rHat (bc.vCorner .lu),
       recoverCornerDist eHat rHat (bc.vCorner .rl),
       recoverCornerDist eHat rHat (bc.vCorner .ru)]
    filterByRiderCircle riderLoc δ
      (candidatesInCells sys (GridSystem.adjacentCells riderCell) ds)
  else
    ∅

/-- End-to-end adversary location-harvesting algorithm (`§3.1` + `§3.2`, `main.tex:502-627`):
given the public grid system `sys`, the rider's grid cell `riderCell`, location `riderLoc`,
threshold `dThreshold`, rider-to-driver distance `δ`, and decrypted blinded comparison payload
`bc` in arbitrary unknown corner order, applies permutation-invariant `recoverEFromSorted` across
both axis-factor orderings `(fW, fH)` and `(fH, fW)`, unblinds the corner distances, reconstructs
all equiprobable locations in the `SR = 1` adjacent grids, and filters them to the rider-circle. -/
@[expose] def harvestLocations (sys : GridSystem) (riderCell : ℤ × ℤ) (riderLoc : ℤ × ℤ)
    (dThreshold δ : ℤ) (bc : BlindedComparison) : Finset (ℤ × ℤ) :=
  let fW := sys.width.natAbs * Nat.gcd 2 sys.width.natAbs
  let fH := sys.height.natAbs * Nat.gcd 2 sys.height.natAbs
  let eHat₁ := recoverEFromSorted fW fH bc.vCorner
  let eHat₂ := recoverEFromSorted fH fW bc.vCorner
  harvestLocationsWithE sys riderCell riderLoc dThreshold δ bc eHat₁ ∪
    harvestLocationsWithE sys riderCell riderLoc dThreshold δ bc eHat₂

private lemma mem_harvestLocationsWithE_self (sys : GridSystem) {riderCell driverCell : ℤ × ℤ}
    (hcell : driverCell ∈ GridSystem.adjacentCells riderCell)
    (riderLoc p : ℤ × ℤ) {e : ℤ} (he : 0 < e) (r dThreshold : ℤ)
    (σ : Equiv.Perm Corner) {eHat : ℕ} (heHat : eHat = e.natAbs) :
    p ∈ harvestLocationsWithE sys riderCell riderLoc dThreshold (sqDist riderLoc p)
          (permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p) eHat := by
  subst heHat
  have hrHat : recoverR e.natAbs dThreshold
      (permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p).vThreshold = r :=
    recoverR_eq he r dThreshold
  have he_pos : 0 < e.natAbs := Int.natAbs_pos.mpr (ne_of_gt he)
  have hdvd : ∀ c : Corner,
      (e.natAbs : ℤ) ∣
        (permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p).vCorner c - r := by
    intro c
    simp only [permutedBlindComparison_vCorner, blind_eq_mul_add, add_sub_cancel_right,
      Int.natAbs_of_nonneg (le_of_lt he)]
    exact dvd_mul_right _ _
  unfold harvestLocationsWithE
  dsimp only
  rw [hrHat, ite_eq_left_of_eq_true _ _ (eq_true ⟨he_pos, hdvd⟩)]
  have hrec : ∀ c : Corner,
      recoverCornerDist e.natAbs r
        ((permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p).vCorner c) =
        (sys.cell driverCell).cornerSqDist p (σ c) :=
    fun c => recoverCornerDist_eq he r _
  have hds : ([recoverCornerDist e.natAbs r
      ((permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p).vCorner .ll),
    recoverCornerDist e.natAbs r
      ((permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p).vCorner .lu),
    recoverCornerDist e.natAbs r
      ((permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p).vCorner .rl),
    recoverCornerDist e.natAbs r
      ((permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p).vCorner .ru)] :
        Multiset ℤ) = (sys.cell driverCell).cornerDistMultiset p := by
    rw [hrec .ll, hrec .lu, hrec .rl, hrec .ru, RectGrid.cornerDistMultiset_eq_ofList,
      Multiset.coe_eq_coe]
    exact list_perm_corner_equiv σ (fun c => (sys.cell driverCell).cornerSqDist p c)
  exact mem_filterByRiderCircle_self sys hcell riderLoc p hds

/-- **End-to-End Harvesting Theorem (`§3.1` + `§3.2`, `main.tex:502-627`)**:
for ANY unknown corner permutation `σ : Equiv.Perm Corner`, whenever the driver lies in an adjacent
grid `driverCell ∈ adjacentCells riderCell` and has coprime reduced grid offsets,
`harvestLocations` deterministically recovers a rider-circle candidate set containing the exact
driver coordinates `p`. -/
theorem mem_harvestLocations_self (sys : GridSystem) {riderCell driverCell : ℤ × ℤ}
    (hcell : driverCell ∈ GridSystem.adjacentCells riderCell)
    (riderLoc p : ℤ × ℤ) {e : ℤ} (he : 0 < e) (r dThreshold : ℤ)
    (σ : Equiv.Perm Corner)
    (hcop : Int.gcd (reducedOffsetX (sys.cell driverCell) p)
                    (reducedOffsetY (sys.cell driverCell) p) = 1) :
    p ∈ harvestLocations sys riderCell riderLoc dThreshold (sqDist riderLoc p)
          (permutedBlindComparison e r dThreshold σ (sys.cell driverCell) p) := by
  unfold harvestLocations
  have hrecE := recoverEFromSorted_eq_mul_gcd he r (sys.cell driverCell) p σ
  simp only [sys.cell_width, sys.cell_height, hcop, mul_one] at hrecE
  rcases hrecE with h1 | h2
  · exact Finset.mem_union_left _
      (mem_harvestLocationsWithE_self sys hcell riderLoc p he r dThreshold σ h1)
  · exact Finset.mem_union_right _
      (mem_harvestLocationsWithE_self sys hcell riderLoc p he r dThreshold σ h2)

/-- **Section 3.3 Perturbation-Mitigation Analysis (`main.tex:646-665`)**:
if the driver applies the perturbation countermeasure of Kumaraswamy et al. by replacing her true
location `p` with a perturbed location `pPert` inside a disk of radius `τ`
(`dist (toEuclidean p) (toEuclidean pPert) ≤ τ`) in an adjacent grid cell, our permutation-invariant
attack recovers a candidate set containing `pPert` — hence containing a point within Euclidean
distance `≤ τ` of `p`. -/
theorem perturbed_driver_recovered_within_radius (sys : GridSystem)
    {riderCell driverCell : ℤ × ℤ} (hcell : driverCell ∈ GridSystem.adjacentCells riderCell)
    (riderLoc p pPert : ℤ × ℤ) {τ : ℝ} (hpert : dist (toEuclidean p) (toEuclidean pPert) ≤ τ)
    {e : ℤ} (he : 0 < e) (r dThreshold : ℤ) (σ : Equiv.Perm Corner)
    (hcop : Int.gcd (reducedOffsetX (sys.cell driverCell) pPert)
                    (reducedOffsetY (sys.cell driverCell) pPert) = 1) :
    ∃ q ∈ harvestLocations sys riderCell riderLoc dThreshold (sqDist riderLoc pPert)
            (permutedBlindComparison e r dThreshold σ (sys.cell driverCell) pPert),
      q = pPert ∧ dist (toEuclidean p) (toEuclidean q) ≤ τ :=
  ⟨pPert, mem_harvestLocations_self sys hcell riderLoc pPert he r dThreshold σ hcop, rfl, hpert⟩

end Papers.arxiv_2210_13263
