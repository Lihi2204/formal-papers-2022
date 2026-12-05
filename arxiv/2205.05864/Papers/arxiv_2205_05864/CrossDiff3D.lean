module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.CrossDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Three-Dimensional Coordinate-Swap Symmetries and Cross-Difference Bounds

This module establishes the 3D coordinate-swap symmetries and all twelve quantitative 3D
cross-difference remainder estimates on `MemC6664`
($\mathcal{C}^{6,6,6,4}(\bar{\Omega} \times [0, T])$)
needed in Section 6 of `arXiv:2205.05864v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_05864.crossDiff3D_δxSq_δySq_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_δySq_δzSq_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_δxSq_δzSq_bound`
* `Papers.arxiv_2205_05864.crossDiff3D_δxSq_Δy_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_δySq_Δx_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_δxSq_Δz_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_δzSq_Δx_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_δySq_Δz_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_δzSq_Δy_bound`
* `Papers.arxiv_2205_05864.crossDiff3D_Δx_Δy_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_Δx_Δz_bound`,
  `Papers.arxiv_2205_05864.crossDiff3D_Δy_Δz_bound`

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 6 (lines 615--624 and Remark 6.3),
  `arXiv:2205.05864v1`.
-/

public section

namespace Papers.arxiv_2205_05864

open Set Filter
open scoped Topology

/-! ### 3D Coordinate-Swap Symmetries and 1D-in-3D Difference Bounds -/

private def swapXYC : Coord3D → Coord3D
  | .x => .y
  | .y => .x
  | .z => .z
  | .t => .t

private def swapYZC : Coord3D → Coord3D
  | .x => .x
  | .y => .z
  | .z => .y
  | .t => .t

private def swapXYU (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) : (ℝ × ℝ × ℝ) → ℝ → ℝ :=
  fun p t ↦ u (p.2.1, p.1, p.2.2) t

private def swapYZU (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) : (ℝ × ℝ × ℝ) → ℝ → ℝ :=
  fun p t ↦ u (p.1, p.2.2, p.2.1) t

private lemma count_map_swapXYC (ds : List Coord3D) :
    (ds.map swapXYC).count .x = ds.count .y ∧ (ds.map swapXYC).count .y = ds.count .x ∧
      (ds.map swapXYC).count .z = ds.count .z ∧ (ds.map swapXYC).count .t = ds.count .t := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases d <;> simp [swapXYC, ih]

private lemma count_map_swapYZC (ds : List Coord3D) :
    (ds.map swapYZC).count .x = ds.count .x ∧ (ds.map swapYZC).count .y = ds.count .z ∧
      (ds.map swapYZC).count .z = ds.count .y ∧ (ds.map swapYZC).count .t = ds.count .t := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases d <;> simp [swapYZC, ih]

private lemma wordDeriv3D_swapXY (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (ds : List Coord3D)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (x y z t : ℝ) :
    wordDeriv3D L₂ R₂ L₁ R₁ L₃ R₃ T ds (swapXYU u) (y, x, z) t =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds.map swapXYC) u (x, y, z) t := by
  induction ds generalizing x y z t with
  | nil => simp [swapXYU]
  | cons d ds ih =>
    cases d with
    | x =>
      simp only [wordDeriv3D_cons_x, pderivX3_apply, List.map_cons, swapXYC,
        wordDeriv3D_cons_y, pderivY3_apply]
      congr 1; funext s; exact ih x s z t
    | y =>
      simp only [wordDeriv3D_cons_y, pderivY3_apply, List.map_cons, swapXYC,
        wordDeriv3D_cons_x, pderivX3_apply]
      congr 1; funext s; exact ih s y z t
    | z =>
      simp only [wordDeriv3D_cons_z, pderivZ3_apply, List.map_cons, swapXYC]
      congr 1; funext s; exact ih x y s t
    | t =>
      simp only [wordDeriv3D_cons_t, pderivT3_apply, List.map_cons, swapXYC]
      congr 1; funext s; exact ih x y z s

private lemma wordDeriv3D_swapYZ (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (ds : List Coord3D)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (x y z t : ℝ) :
    wordDeriv3D L₁ R₁ L₃ R₃ L₂ R₂ T ds (swapYZU u) (x, z, y) t =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds.map swapYZC) u (x, y, z) t := by
  induction ds generalizing x y z t with
  | nil => simp [swapYZU]
  | cons d ds ih =>
    cases d with
    | x =>
      simp only [wordDeriv3D_cons_x, pderivX3_apply, List.map_cons, swapYZC]
      congr 1; funext s; exact ih s y z t
    | y =>
      simp only [wordDeriv3D_cons_y, pderivY3_apply, List.map_cons, swapYZC,
        wordDeriv3D_cons_z, pderivZ3_apply]
      congr 1; funext s; exact ih x y s t
    | z =>
      simp only [wordDeriv3D_cons_z, pderivZ3_apply, List.map_cons, swapYZC,
        wordDeriv3D_cons_y, pderivY3_apply]
      congr 1; funext s; exact ih x s z t
    | t =>
      simp only [wordDeriv3D_cons_t, pderivT3_apply, List.map_cons, swapYZC]
      congr 1; funext s; exact ih x y z s

private lemma memSmooth3D_swapXY {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) :
    MemSmooth3D L₂ R₂ L₁ R₁ L₃ R₃ T py px pz pt (swapXYU u) := by
  rw [memSmooth3D_def] at hu ⊢
  intro ds hx hy hz ht
  have hc := count_map_swapXYC ds
  have h := hu (ds.map swapXYC) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : Function.uncurry (wordDeriv3D L₂ R₂ L₁ R₁ L₃ R₃ T ds (swapXYU u)) =
        Function.uncurry (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds.map swapXYC) u) ∘
          fun q : (ℝ × ℝ × ℝ) × ℝ ↦ ((q.1.2.1, q.1.1, q.1.2.2), q.2) := by
      ext ⟨⟨y, x, z⟩, t⟩; exact wordDeriv3D_swapXY L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t
    rw [heq]
    exact h.1.comp (by fun_prop : Continuous _).continuousOn fun q hq ↦ by
      rw [mem_closedCylinder3D_iff] at hq ⊢; exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2⟩, hq.2⟩
  · intro hlt x hx_m z hz_m t ht_m
    exact (h.2.2.1 (by omega) x hx_m z hz_m t ht_m).congr
      fun y _ ↦ wordDeriv3D_swapXY L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t
  · intro hlt y hy_m z hz_m t ht_m
    exact (h.2.1 (by omega) y hy_m z hz_m t ht_m).congr
      fun x _ ↦ wordDeriv3D_swapXY L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t
  · intro hlt y hy_m x hx_m t ht_m
    exact (h.2.2.2.1 (by omega) x hx_m y hy_m t ht_m).congr
      fun z _ ↦ wordDeriv3D_swapXY L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t
  · intro hlt y hy_m x hx_m z hz_m
    exact (h.2.2.2.2 (by omega) x hx_m y hy_m z hz_m).congr
      fun t _ ↦ wordDeriv3D_swapXY L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t

private lemma memSmooth3D_swapYZ {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) :
    MemSmooth3D L₁ R₁ L₃ R₃ L₂ R₂ T px pz py pt (swapYZU u) := by
  rw [memSmooth3D_def] at hu ⊢
  intro ds hx hy hz ht
  have hc := count_map_swapYZC ds
  have h := hu (ds.map swapYZC) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : Function.uncurry (wordDeriv3D L₁ R₁ L₃ R₃ L₂ R₂ T ds (swapYZU u)) =
        Function.uncurry (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds.map swapYZC) u) ∘
          fun q : (ℝ × ℝ × ℝ) × ℝ ↦ ((q.1.1, q.1.2.2, q.1.2.1), q.2) := by
      ext ⟨⟨x, z, y⟩, t⟩; exact wordDeriv3D_swapYZ L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t
    rw [heq]
    exact h.1.comp (by fun_prop : Continuous _).continuousOn fun q hq ↦ by
      rw [mem_closedCylinder3D_iff] at hq ⊢; exact ⟨⟨hq.1.1, hq.1.2.2, hq.1.2.1⟩, hq.2⟩
  · intro hlt z hz_m y hy_m t ht_m
    exact (h.2.1 (by omega) y hy_m z hz_m t ht_m).congr
      fun x _ ↦ wordDeriv3D_swapYZ L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t
  · intro hlt x hx_m y hy_m t ht_m
    exact (h.2.2.2.1 (by omega) x hx_m y hy_m t ht_m).congr
      fun z _ ↦ wordDeriv3D_swapYZ L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t
  · intro hlt x hx_m z hz_m t ht_m
    exact (h.2.2.1 (by omega) x hx_m z hz_m t ht_m).congr
      fun y _ ↦ wordDeriv3D_swapYZ L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t
  · intro hlt x hx_m z hz_m y hy_m
    exact (h.2.2.2.2 (by omega) x hx_m y hy_m z hz_m).congr
      fun t _ ↦ wordDeriv3D_swapYZ L₁ R₁ L₂ R₂ L₃ R₃ T ds u x y z t

private lemma omega3D_node_geometry {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    {m₁ m₂ m₃ n : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hn : 0 < n)
    {k : ℕ} (hk : k ≤ n) {i j l : ℤ} (hijl : (i, j, l) ∈ omega3D m₁ m₂ m₃) :
    0 < gridStep L₁ R₁ m₁ ∧ 0 < gridStep L₂ R₂ m₂ ∧ 0 < gridStep L₃ R₃ m₃ ∧
      (gridCoord L₁ R₁ m₁ i - gridStep L₁ R₁ m₁ ∈ Icc L₁ R₁ ∧
        gridCoord L₁ R₁ m₁ i ∈ Icc L₁ R₁ ∧
        gridCoord L₁ R₁ m₁ i + gridStep L₁ R₁ m₁ ∈ Icc L₁ R₁) ∧
      (gridCoord L₂ R₂ m₂ j - gridStep L₂ R₂ m₂ ∈ Icc L₂ R₂ ∧
        gridCoord L₂ R₂ m₂ j ∈ Icc L₂ R₂ ∧
        gridCoord L₂ R₂ m₂ j + gridStep L₂ R₂ m₂ ∈ Icc L₂ R₂) ∧
      (gridCoord L₃ R₃ m₃ l - gridStep L₃ R₃ m₃ ∈ Icc L₃ R₃ ∧
        gridCoord L₃ R₃ m₃ l ∈ Icc L₃ R₃ ∧
        gridCoord L₃ R₃ m₃ l + gridStep L₃ R₃ m₃ ∈ Icc L₃ R₃) ∧
      gridTime T n k ∈ Icc 0 T := by
  rw [mem_omega3D_iff] at hijl
  exact ⟨gridStep_pos h₁ hm₁, gridStep_pos h₂ hm₂, gridStep_pos h₃ hm₃,
    interior_gridCoord_triple h₁.le hijl.1.1 hijl.1.2,
    interior_gridCoord_triple h₂.le hijl.2.1.1 hijl.2.1.2,
    interior_gridCoord_triple h₃.le hijl.2.2.1 hijl.2.2.2,
    gridTime_mem_Icc hT.le hn hk⟩

private lemma gridCoord_succ_pred3 {L R : ℝ} (m : ℕ) (i : ℤ) :
    gridCoord L R m (i - 1) = gridCoord L R m i - gridStep L R m ∧
      gridCoord L R m (i + 1) = gridCoord L R m i + gridStep L R m := by
  refine ⟨?_, ?_⟩
  · rw [show (i - 1 : ℤ) = i + (-1 : ℤ) by ring, gridCoord_add_int]; simp; ring
  · rw [show (i + 1 : ℤ) = i + (1 : ℤ) by ring, gridCoord_add_int]; simp

/-! ### 3D Cross-Difference Remainder Bounds on `MemC6664` -/

private lemma iter_x_wordDeriv3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (m : ℕ) (hm : m ≤ px)
    {x y z t : ℝ} (hx : x ∈ Icc L₁ R₁) (hy : y ∈ Icc L₂ R₂) (hz : z ∈ Icc L₃ R₃)
    (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin m (fun s ↦ u (s, y, z) t) (Icc L₁ R₁) x =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate m Coord3D.x) u (x, y, z) t := by
  have h := (memSmooth3D_contDiffOn_x h₁ hu (ds := []) (m := m) (by simp; omega) (by simp)
    (by simp) (by simp) hy hz ht).2 m le_rfl x hx
  simpa only [wordDeriv3D_nil, List.append_nil] using h

private lemma iter_yx_wordDeriv3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (mx my : ℕ) (hmx : mx ≤ px)
    (hmy : my ≤ py) {x y z t : ℝ} (hx : x ∈ Icc L₁ R₁) (hy : y ∈ Icc L₂ R₂)
    (hz : z ∈ Icc L₃ R₃) (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin my
        (fun q ↦ iteratedDerivWithin mx (fun w ↦ u (w, q, z) t) (Icc L₁ R₁) x) (Icc L₂ R₂) y =
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate my Coord3D.y ++ List.replicate mx Coord3D.x)
        u (x, y, z) t := by
  have hEq : EqOn
      (fun q ↦ iteratedDerivWithin mx (fun w ↦ u (w, q, z) t) (Icc L₁ R₁) x)
      (fun q ↦ wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate mx Coord3D.x) u (x, q, z) t)
      (Icc L₂ R₂) :=
    fun q hq ↦ iter_x_wordDeriv3D h₁ hu mx hmx hx hq hz ht
  rw [iteratedDerivWithin_congr hEq hy]
  exact (memSmooth3D_contDiffOn_y h₂ hu (ds := List.replicate mx Coord3D.x) (m := my)
    (by rw [List.count_replicate_self]; exact hmx)
    (by simp [List.count_replicate]; omega) (by simp [List.count_replicate])
    (by simp [List.count_replicate]) hx hz ht).2 my le_rfl y hy

private lemma contDiffOn_iter_x_slice3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (mx my : ℕ) (hmx : mx ≤ px)
    (hmy : my ≤ py) {x z t : ℝ} (hx : x ∈ Icc L₁ R₁) (hz : z ∈ Icc L₃ R₃) (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ my
      (fun r ↦ iteratedDerivWithin mx (fun q ↦ u (q, r, z) t) (Icc L₁ R₁) x) (Icc L₂ R₂) := by
  have hcd := (memSmooth3D_contDiffOn_y h₂ hu (ds := List.replicate mx Coord3D.x) (m := my)
    (by rw [List.count_replicate_self]; exact hmx)
    (by simp [List.count_replicate]; omega) (by simp [List.count_replicate])
    (by simp [List.count_replicate]) hx hz ht).1
  exact hcd.congr fun r hr ↦ iter_x_wordDeriv3D h₁ hu mx hmx hx hr hz ht

private lemma iter_yx_bound3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (mx my : ℕ) (hmx : mx ≤ px)
    (hmy : my ≤ py) {M : ℝ}
    (hM : ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      |wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (List.replicate my Coord3D.y ++ List.replicate mx Coord3D.x)
        u q.1 q.2| ≤ M)
    {z t s r : ℝ} (hz : z ∈ Icc L₃ R₃) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc L₁ R₁)
    (hr : r ∈ Icc L₂ R₂) :
    |iteratedDerivWithin my
      (fun q ↦ iteratedDerivWithin mx (fun w ↦ u (w, q, z) t) (Icc L₁ R₁) s) (Icc L₂ R₂) r| ≤
        M := by
  rw [iter_yx_wordDeriv3D h₁ h₂ hu mx my hmx hmy hs hr hz ht]
  exact hM ((s, r, z), t) (mem_closedCylinder3D_iff.mpr ⟨⟨hs, hr, hz⟩, ht⟩)

private lemma contDiffOn_u_x3D {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {px py pz pt : ℕ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u) (mx : ℕ) (hmx : mx ≤ px)
    {r z t : ℝ} (hr : r ∈ Icc L₂ R₂) (hz : z ∈ Icc L₃ R₃) (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ mx (fun s ↦ u (s, r, z) t) (Icc L₁ R₁) :=
  ((memSmooth3D_contDiffOn_x h₁ hu (ds := []) (m := mx) (by simpa using hmx) (by simp)
    (by simp) (by simp) hr hz ht).1).congr fun s _ ↦ by simp only [wordDeriv3D_nil]

private lemma iterDeriv_cDiff1 {a b h : ℝ} (hab : a < b) (F : ℝ → ℝ → ℝ) {k : ℕ}
    (hF : ∀ y ∈ ({-h, h} : Set ℝ), ContDiffOn ℝ k (fun x ↦ F x y) (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin k (fun s ↦ (F s h - F s (-h)) / (2 * h)) (Icc a b) x =
      (iteratedDerivWithin k (fun s ↦ F s h) (Icc a b) x -
        iteratedDerivWithin k (fun s ↦ F s (-h)) (Icc a b) x) / (2 * h) := by
  rw [show (fun s ↦ (F s h - F s (-h)) / (2 * h)) =
      (fun s ↦ (2 * h)⁻¹ * (F s h - F s (-h))) by ext s; ring,
    iteratedDerivWithin_const_mul_field,
    show (fun s ↦ F s h - F s (-h)) = (fun s ↦ F s h) - (fun s ↦ F s (-h)) from rfl,
    iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hab) (hF h (by simp) x hx)
      (hF (-h) (by simp) x hx)]
  ring

private lemma crossDiff_δxSq_Δy_core3 {L₁ R₁ L₂ R₂ : ℝ} (W : ℝ → ℝ → ℝ)
    (h₁ : L₁ < R₁) {x y hx hy M₄₁ M₂₃ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (hxm : x - hx ∈ Icc L₁ R₁) (hx0 : x ∈ Icc L₁ R₁) (hxp : x + hx ∈ Icc L₁ R₁)
    (hym : y - hy ∈ Icc L₂ R₂) (hy0 : y ∈ Icc L₂ R₂) (hyp : y + hy ∈ Icc L₂ R₂)
    (hxS : ∀ r ∈ Icc L₂ R₂, ContDiffOn ℝ 4 (fun s ↦ W s r) (Icc L₁ R₁))
    (hyS2 : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 3 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) s) (Icc L₂ R₂))
    (hDx4 : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 1 (fun r ↦ iteratedDerivWithin 4 (fun t ↦ W t r) (Icc L₁ R₁) s) (Icc L₂ R₂))
    (hB₄₁ : ∀ s ∈ Icc L₁ R₁, ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 1
        (fun q ↦ iteratedDerivWithin 4 (fun t ↦ W t q) (Icc L₁ R₁) s) (Icc L₂ R₂) r| ≤ M₄₁)
    (hB₂₃ : ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 3
        (fun q ↦ iteratedDerivWithin 2 (fun t ↦ W t q) (Icc L₁ R₁) x) (Icc L₂ R₂) r| ≤ M₂₃) :
    |((W (x + hx) (y + hy) - W (x + hx) (y - hy)) - 2 * (W x (y + hy) - W x (y - hy)) +
      (W (x - hx) (y + hy) - W (x - hx) (y - hy))) / (2 * hx ^ 2 * hy) -
      iteratedDerivWithin 1 (fun r ↦ iteratedDerivWithin 2 (fun t ↦ W t r) (Icc L₁ R₁) x)
        (Icc L₂ R₂) y| ≤ (M₄₁ / 3) * hx ^ 2 + (M₂₃ / 2) * hy ^ 2 := by
  let Fy : ℝ → ℝ → ℝ := fun s δ ↦ W s (y + δ)
  let G : ℝ → ℝ := fun s ↦ (Fy s hy - Fy s (-hy)) / (2 * hy)
  have hFy : ∀ δ ∈ ({-hy, hy} : Set ℝ), ContDiffOn ℝ 4 (fun s ↦ Fy s δ) (Icc L₁ R₁) := by
    rintro δ (rfl | hδ)
    · simpa [Fy, sub_eq_add_neg] using hxS (y - hy) hym
    · rw [Set.mem_singleton_iff.mp hδ]; simpa [Fy] using hxS (y + hy) hyp
  have hG_cd : ContDiffOn ℝ 4 G (Icc L₁ R₁) :=
    ((hFy hy (by simp)).sub (hFy (-hy) (by simp))).div_const (2 * hy)
  have hstep1 := centeredSecondDiff_order2_bound hhx hxm hx0 hxp hG_cd fun s hs ↦ by
    rw [iterDeriv_cDiff1 h₁ Fy hFy hs (k := 4)]
    simpa [Fy, sub_eq_add_neg] using deltaXCentered_abs_le hhy hym hyp (hDx4 s hs) (hB₄₁ s hs)
  have hG_d2 : iteratedDerivWithin 2 G (Icc L₁ R₁) x =
      (iteratedDerivWithin 2 (fun t ↦ W t (y + hy)) (Icc L₁ R₁) x -
        iteratedDerivWithin 2 (fun t ↦ W t (y - hy)) (Icc L₁ R₁) x) / (2 * hy) := by
    simpa [G, Fy, sub_eq_add_neg] using
      iterDeriv_cDiff1 h₁ Fy (fun δ hδ ↦ (hFy δ hδ).of_le (by norm_num)) hx0 (k := 2)
  have hstep2 := centeredFirstDiff_order2_bound hhy hym hy0 hyp (hyS2 x hx0) hB₂₃
  have hlhs : ((W (x + hx) (y + hy) - W (x + hx) (y - hy)) - 2 * (W x (y + hy) - W x (y - hy)) +
      (W (x - hx) (y + hy) - W (x - hx) (y - hy))) / (2 * hx ^ 2 * hy) =
      (G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 := by
    simp only [G, Fy, sub_eq_add_neg]; field_simp
  rw [hlhs]; rw [← hG_d2] at hstep2
  calc |(G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 - _|
      = |((G (x + hx) - 2 * G x + G (x - hx)) / hx ^ 2 - iteratedDerivWithin 2 G (Icc L₁ R₁) x) +
        (iteratedDerivWithin 2 G (Icc L₁ R₁) x - _)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hstep1 hstep2)

private lemma crossDiff_Δx_Δy_core3 {L₁ R₁ L₂ R₂ : ℝ} (W : ℝ → ℝ → ℝ)
    (h₁ : L₁ < R₁) {x y hx hy M₃₁ M₁₃ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (hxm : x - hx ∈ Icc L₁ R₁) (hx0 : x ∈ Icc L₁ R₁) (hxp : x + hx ∈ Icc L₁ R₁)
    (hym : y - hy ∈ Icc L₂ R₂) (hy0 : y ∈ Icc L₂ R₂) (hyp : y + hy ∈ Icc L₂ R₂)
    (hxS : ∀ r ∈ Icc L₂ R₂, ContDiffOn ℝ 3 (fun s ↦ W s r) (Icc L₁ R₁))
    (hyS1 : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 3 (fun r ↦ iteratedDerivWithin 1 (fun t ↦ W t r) (Icc L₁ R₁) s) (Icc L₂ R₂))
    (hDx3 : ∀ s ∈ Icc L₁ R₁,
      ContDiffOn ℝ 1 (fun r ↦ iteratedDerivWithin 3 (fun t ↦ W t r) (Icc L₁ R₁) s) (Icc L₂ R₂))
    (hB₃₁ : ∀ s ∈ Icc L₁ R₁, ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 1
        (fun q ↦ iteratedDerivWithin 3 (fun t ↦ W t q) (Icc L₁ R₁) s) (Icc L₂ R₂) r| ≤ M₃₁)
    (hB₁₃ : ∀ r ∈ Icc L₂ R₂,
      |iteratedDerivWithin 3
        (fun q ↦ iteratedDerivWithin 1 (fun t ↦ W t q) (Icc L₁ R₁) x) (Icc L₂ R₂) r| ≤ M₁₃) :
    |(W (x + hx) (y + hy) - W (x + hx) (y - hy) - W (x - hx) (y + hy) + W (x - hx) (y - hy)) /
        (4 * hx * hy) -
      iteratedDerivWithin 1 (fun r ↦ iteratedDerivWithin 1 (fun t ↦ W t r) (Icc L₁ R₁) x)
        (Icc L₂ R₂) y| ≤ (M₃₁ / 2) * hx ^ 2 + (M₁₃ / 2) * hy ^ 2 := by
  let Fy : ℝ → ℝ → ℝ := fun s δ ↦ W s (y + δ)
  let G : ℝ → ℝ := fun s ↦ (Fy s hy - Fy s (-hy)) / (2 * hy)
  have hFy : ∀ δ ∈ ({-hy, hy} : Set ℝ), ContDiffOn ℝ 3 (fun s ↦ Fy s δ) (Icc L₁ R₁) := by
    rintro δ (rfl | hδ)
    · simpa [Fy, sub_eq_add_neg] using hxS (y - hy) hym
    · rw [Set.mem_singleton_iff.mp hδ]; simpa [Fy] using hxS (y + hy) hyp
  have hG_cd : ContDiffOn ℝ 3 G (Icc L₁ R₁) :=
    ((hFy hy (by simp)).sub (hFy (-hy) (by simp))).div_const (2 * hy)
  have hstep1 := centeredFirstDiff_order2_bound hhx hxm hx0 hxp hG_cd fun s hs ↦ by
    rw [iterDeriv_cDiff1 h₁ Fy hFy hs (k := 3)]
    simpa [Fy, sub_eq_add_neg] using deltaXCentered_abs_le hhy hym hyp (hDx3 s hs) (hB₃₁ s hs)
  have hG_d1 : iteratedDerivWithin 1 G (Icc L₁ R₁) x =
      (iteratedDerivWithin 1 (fun t ↦ W t (y + hy)) (Icc L₁ R₁) x -
        iteratedDerivWithin 1 (fun t ↦ W t (y - hy)) (Icc L₁ R₁) x) / (2 * hy) := by
    simpa [G, Fy, sub_eq_add_neg] using
      iterDeriv_cDiff1 h₁ Fy (fun δ hδ ↦ (hFy δ hδ).of_le (by norm_num)) hx0 (k := 1)
  have hstep2 := centeredFirstDiff_order2_bound hhy hym hy0 hyp (hyS1 x hx0) hB₁₃
  have hlhs : (W (x + hx) (y + hy) - W (x + hx) (y - hy) - W (x - hx) (y + hy) +
      W (x - hx) (y - hy)) / (4 * hx * hy) = (G (x + hx) - G (x - hx)) / (2 * hx) := by
    simp only [G, Fy, sub_eq_add_neg]; field_simp; ring
  rw [hlhs]; rw [← hG_d1] at hstep2
  calc |(G (x + hx) - G (x - hx)) / (2 * hx) - _|
      = |((G (x + hx) - G (x - hx)) / (2 * hx) - iteratedDerivWithin 1 G (Icc L₁ R₁) x) +
        (iteratedDerivWithin 1 G (Icc L₁ R₁) x - _)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hstep1 hstep2)

private lemma crossDiff3D_xy_setup {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 6 6 6 4 u)
    (mx ny' nx ny : ℕ) (hmx : mx ≤ 6) (hny' : ny' ≤ 6) (hnx : nx ≤ 6) (hny : ny ≤ 6)
    {M₁ M₂ : ℝ}
    (hM₁ : ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      |wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T
        (List.replicate ny' Coord3D.y ++ List.replicate mx Coord3D.x) u q.1 q.2| ≤ M₁)
    (hM₂ : ∀ q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T,
      |wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T
        (List.replicate ny Coord3D.y ++ List.replicate nx Coord3D.x) u q.1 q.2| ≤ M₂)
    {m₁ m₂ m₃ n : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hn : 0 < n)
    {k : ℕ} (hk : k ≤ n) {i j l : ℤ} (hijl : (i, j, l) ∈ omega3D m₁ m₂ m₃) :
    let x := gridCoord L₁ R₁ m₁ i; let y := gridCoord L₂ R₂ m₂ j; let z := gridCoord L₃ R₃ m₃ l
    let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let t := gridTime T n k
    0 < hx ∧ 0 < hy ∧
      (x - hx ∈ Icc L₁ R₁ ∧ x ∈ Icc L₁ R₁ ∧ x + hx ∈ Icc L₁ R₁) ∧
      (y - hy ∈ Icc L₂ R₂ ∧ y ∈ Icc L₂ R₂ ∧ y + hy ∈ Icc L₂ R₂) ∧
      (∀ r ∈ Icc L₂ R₂, ContDiffOn ℝ mx (fun s ↦ u (s, r, z) t) (Icc L₁ R₁)) ∧
      (∀ s ∈ Icc L₁ R₁,
        ContDiffOn ℝ ny (fun r ↦ iteratedDerivWithin nx (fun w ↦ u (w, r, z) t) (Icc L₁ R₁) s)
          (Icc L₂ R₂)) ∧
      (∀ s ∈ Icc L₁ R₁,
        ContDiffOn ℝ ny' (fun r ↦ iteratedDerivWithin mx (fun w ↦ u (w, r, z) t) (Icc L₁ R₁) s)
          (Icc L₂ R₂)) ∧
      (∀ s ∈ Icc L₁ R₁, ∀ r ∈ Icc L₂ R₂,
        |iteratedDerivWithin ny' (fun q ↦ iteratedDerivWithin mx (fun w ↦ u (w, q, z) t)
          (Icc L₁ R₁) s) (Icc L₂ R₂) r| ≤ M₁) ∧
      (∀ r ∈ Icc L₂ R₂,
        |iteratedDerivWithin ny (fun q ↦ iteratedDerivWithin nx (fun w ↦ u (w, q, z) t)
          (Icc L₁ R₁) x) (Icc L₂ R₂) r| ≤ M₂) ∧
      gridCoord L₁ R₁ m₁ (i - 1) = x - hx ∧ gridCoord L₁ R₁ m₁ (i + 1) = x + hx ∧
      gridCoord L₂ R₂ m₂ (j - 1) = y - hy ∧ gridCoord L₂ R₂ m₂ (j + 1) = y + hy ∧
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T
        (List.replicate ny' Coord3D.y ++ List.replicate nx Coord3D.x) u (x, y, z) t =
        iteratedDerivWithin ny' (fun q ↦ iteratedDerivWithin nx (fun w ↦ u (w, q, z) t)
          (Icc L₁ R₁) x) (Icc L₂ R₂) y := by
  obtain ⟨hhx, hhy, _, ⟨hxm, hx0, hxp⟩, ⟨hym, hy0, hyp⟩, ⟨_, hz0, _⟩, ht0⟩ :=
    omega3D_node_geometry h₁ h₂ h₃ hT hm₁ hm₂ hm₃ hn hk hijl
  obtain ⟨hm1, hp1⟩ := gridCoord_succ_pred3 (L := L₁) (R := R₁) m₁ i
  obtain ⟨hm2, hp2⟩ := gridCoord_succ_pred3 (L := L₂) (R := R₂) m₂ j
  exact ⟨hhx, hhy, ⟨hxm, hx0, hxp⟩, ⟨hym, hy0, hyp⟩,
    fun _ hr ↦ contDiffOn_u_x3D h₁ hu mx hmx hr hz0 ht0,
    fun _ hs ↦ contDiffOn_iter_x_slice3D h₁ h₂ hu nx ny hnx hny hs hz0 ht0,
    fun _ hs ↦ contDiffOn_iter_x_slice3D h₁ h₂ hu mx ny' hmx hny' hs hz0 ht0,
    fun _ hs _ hr ↦ iter_yx_bound3D h₁ h₂ hu mx ny' hmx hny' hM₁ hz0 ht0 hs hr,
    fun _ hr ↦ iter_yx_bound3D h₁ h₂ hu nx ny hnx hny hM₂ hz0 ht0 hx0 hr,
    hm1, hp1, hm2, hp2,
    (iter_yx_wordDeriv3D h₁ h₂ hu nx ny' hnx hny' hx0 hy0 hz0 ht0).symm⟩

/-- Under `MemC6664`, `|δxSq3D (δySq3D U) - u_xxyy| ≤ C * (hx^2 + hy^2)` on `omega3D`. -/
theorem crossDiff3D_δxSq_δySq_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δxSq3D (gridStep L₁ R₁ m₁) (fun p ↦ δySq3D (gridStep L₂ R₂ m₂)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y, .x, .x] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' := memC6664_iff.mp hu
  obtain ⟨M₄₂, _, hM₄₂⟩ := wordDeriv3D_bound hu' [.y, .y, .x, .x, .x, .x]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨M₂₄, hM₂₄_nn, hM₂₄⟩ := wordDeriv3D_bound hu' [.y, .y, .y, .y, .x, .x]
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨max ((2 / 3 : ℝ) * M₄₂) (M₂₄ / 3), le_max_of_le_right (by positivity), ?_⟩
  rintro m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ⟨i, j, l⟩ hijl
  obtain ⟨hhx, hhy, ⟨hxm, hx0, hxp⟩, ⟨hym, hy0, hyp⟩, h1, h2, h3, h4, h5, hm1, hp1, hm2, hp2, hw⟩ :=
    crossDiff3D_xy_setup h₁ h₂ h₃ hT hu' 4 2 2 4 (by decide) (by decide) (by decide) (by decide)
      hM₄₂ hM₂₄ hm₁ hm₂ hm₃ hn hk hijl
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j; set z := gridCoord L₃ R₃ m₃ l
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set t := gridTime T n k
  have hcore := crossDiff_δxSq_δySq_core (fun s r ↦ u (s, r, z) t) h₁ h₂ hhx hhy
    hxm hx0 hxp hym hy0 hyp h1 h2 h3 h4 h5
  have hdisc : δxSq3D hx (fun p ↦ δySq3D hy
      (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) (i, j, l) =
      ((u (x + hx, y + hy, z) t - 2 * u (x + hx, y, z) t + u (x + hx, y - hy, z) t) -
        2 * (u (x, y + hy, z) t - 2 * u (x, y, z) t + u (x, y - hy, z) t) +
        (u (x - hx, y + hy, z) t - 2 * u (x - hx, y, z) t + u (x - hx, y - hy, z) t)) /
        (hx ^ 2 * hy ^ 2) := by
    simp only [δxSq3D_apply, δySq3D_apply, sampleGrid3D_apply, gridPoint3D_def, x, y, z, hx, hy, t]
    rw [hm1, hp1, hm2, hp2]; ring
  change wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y, .x, .x] u (x, y, z) t = _ at hw
  rw [hdisc, gridPoint3D_def]; change |_- wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y, .x, .x] u
    (x, y, z) t| ≤ _; rw [hw]
  calc _ ≤ (2 / 3 : ℝ) * M₄₂ * hx ^ 2 + M₂₄ / 3 * hy ^ 2 := hcore
    _ ≤ max ((2 / 3 : ℝ) * M₄₂) (M₂₄ / 3) * hx ^ 2 +
        max ((2 / 3 : ℝ) * M₄₂) (M₂₄ / 3) * hy ^ 2 := by
      gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

private lemma lift_swapXY_bound
    {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {u : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) (ds : List Coord3D)
    (opOrig opNew : ℝ → ℝ → ℝ → ((ℤ × ℤ × ℤ) → ℝ) → (ℤ × ℤ × ℤ) → ℝ)
    (errOrig errNew : ℝ → ℝ → ℝ → ℝ)
    (hbase : ∀ (w : (ℝ × ℝ × ℝ) → ℝ → ℝ), MemC6664 L₂ R₂ L₁ R₁ L₃ R₃ T w →
      ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
        ∀ k ≤ n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
          |opOrig (gridStep L₂ R₂ m₁) (gridStep L₁ R₁ m₂) (gridStep L₃ R₃ m₃)
              (sampleGrid3D L₂ R₂ L₁ R₁ L₃ R₃ T m₁ m₂ m₃ n w k) ijl -
            wordDeriv3D L₂ R₂ L₁ R₁ L₃ R₃ T ds w
              (gridPoint3D L₂ R₂ L₁ R₁ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
            C * errOrig (gridStep L₂ R₂ m₁) (gridStep L₁ R₁ m₂) (gridStep L₃ R₃ m₃))
    (hop : ∀ (m₁ m₂ m₃ n k : ℕ) (i j l : ℤ),
      opOrig (gridStep L₂ R₂ m₂) (gridStep L₁ R₁ m₁) (gridStep L₃ R₃ m₃)
        (sampleGrid3D L₂ R₂ L₁ R₁ L₃ R₃ T m₂ m₁ m₃ n (swapXYU u) k) (j, i, l) =
      opNew (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
        (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) (i, j, l))
    (herr : ∀ hx hy hz : ℝ, errOrig hy hx hz = errNew hx hy hz) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ k ≤ n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |opNew (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds.map swapXYC) u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * errNew (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃) := by
  obtain ⟨C, hC, h⟩ :=
    hbase (swapXYU u) (memC6664_iff.mpr (memSmooth3D_swapXY (memC6664_iff.mp hu)))
  refine ⟨C, hC, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ⟨i, j, l⟩ hijl ↦ ?_⟩
  have h' := h m₂ m₁ m₃ n hm₂ hm₁ hm₃ hn k hk (j, i, l)
    (by rw [mem_omega3D_iff] at hijl ⊢; exact ⟨hijl.2.1, hijl.1, hijl.2.2⟩)
  rw [gridPoint3D_def, wordDeriv3D_swapXY, hop, herr] at h'
  simpa only [gridPoint3D_def] using h'

private lemma lift_swapYZ_bound
    {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {u : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) (ds : List Coord3D)
    (opOrig opNew : ℝ → ℝ → ℝ → ((ℤ × ℤ × ℤ) → ℝ) → (ℤ × ℤ × ℤ) → ℝ)
    (errOrig errNew : ℝ → ℝ → ℝ → ℝ)
    (hbase : ∀ (w : (ℝ × ℝ × ℝ) → ℝ → ℝ), MemC6664 L₁ R₁ L₃ R₃ L₂ R₂ T w →
      ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
        ∀ k ≤ n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
          |opOrig (gridStep L₁ R₁ m₁) (gridStep L₃ R₃ m₂) (gridStep L₂ R₂ m₃)
              (sampleGrid3D L₁ R₁ L₃ R₃ L₂ R₂ T m₁ m₂ m₃ n w k) ijl -
            wordDeriv3D L₁ R₁ L₃ R₃ L₂ R₂ T ds w
              (gridPoint3D L₁ R₁ L₃ R₃ L₂ R₂ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
            C * errOrig (gridStep L₁ R₁ m₁) (gridStep L₃ R₃ m₂) (gridStep L₂ R₂ m₃))
    (hop : ∀ (m₁ m₂ m₃ n k : ℕ) (i j l : ℤ),
      opOrig (gridStep L₁ R₁ m₁) (gridStep L₃ R₃ m₃) (gridStep L₂ R₂ m₂)
        (sampleGrid3D L₁ R₁ L₃ R₃ L₂ R₂ T m₁ m₃ m₂ n (swapYZU u) k) (i, l, j) =
      opNew (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
        (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) (i, j, l))
    (herr : ∀ hx hy hz : ℝ, errOrig hx hz hy = errNew hx hy hz) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ k ≤ n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |opNew (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T (ds.map swapYZC) u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * errNew (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃) := by
  obtain ⟨C, hC, h⟩ :=
    hbase (swapYZU u) (memC6664_iff.mpr (memSmooth3D_swapYZ (memC6664_iff.mp hu)))
  refine ⟨C, hC, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ⟨i, j, l⟩ hijl ↦ ?_⟩
  have h' := h m₁ m₃ m₂ n hm₁ hm₃ hm₂ hn k hk (i, l, j)
    (by rw [mem_omega3D_iff] at hijl ⊢; exact ⟨hijl.1, hijl.2.2, hijl.2.1⟩)
  rw [gridPoint3D_def, wordDeriv3D_swapYZ, hop, herr] at h'
  simpa only [gridPoint3D_def] using h'

/-- Under `MemC6664`, `|δxSq3D (δzSq3D U) - u_xxzz| ≤ C * (hx^2 + hz^2)` on `omega3D`. -/
theorem crossDiff3D_δxSq_δzSq_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δxSq3D (gridStep L₁ R₁ m₁) (fun p ↦ δzSq3D (gridStep L₃ R₃ m₃)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z, .x, .x] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) :=
  lift_swapYZ_bound hu [.y, .y, .x, .x]
    (fun hx hy _ w p ↦ δxSq3D hx (fun q ↦ δySq3D hy w q) p)
    (fun hx _ hz w p ↦ δxSq3D hx (fun q ↦ δzSq3D hz w q) p)
    (fun hx hy _ ↦ hx ^ 2 + hy ^ 2) (fun hx _ hz ↦ hx ^ 2 + hz ^ 2)
    (fun _ hw ↦ crossDiff3D_δxSq_δySq_bound h₁ h₃ h₂ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [δxSq3D_apply, δySq3D_apply, δzSq3D_apply, sampleGrid3D_apply, gridPoint3D_def, swapYZU])
    (fun _ _ _ ↦ rfl)

/-- Under `MemC6664`, `|δySq3D (δzSq3D U) - u_yyzz| ≤ C * (hy^2 + hz^2)` on `omega3D`. -/
theorem crossDiff3D_δySq_δzSq_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δySq3D (gridStep L₂ R₂ m₂) (fun p ↦ δzSq3D (gridStep L₃ R₃ m₃)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z, .y, .y] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) :=
  lift_swapXY_bound hu [.z, .z, .x, .x]
    (fun hx _ hz w p ↦ δxSq3D hx (fun q ↦ δzSq3D hz w q) p)
    (fun _ hy hz w p ↦ δySq3D hy (fun q ↦ δzSq3D hz w q) p)
    (fun hx _ hz ↦ hx ^ 2 + hz ^ 2) (fun _ hy hz ↦ hy ^ 2 + hz ^ 2)
    (fun _ hw ↦ crossDiff3D_δxSq_δzSq_bound h₂ h₁ h₃ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [δxSq3D_apply, δySq3D_apply, δzSq3D_apply, sampleGrid3D_apply, gridPoint3D_def, swapXYU])
    (fun _ _ _ ↦ rfl)

/-- Under `MemC6664`, `|δxSq3D (ΔyCentered3D U) - u_xxy| ≤ C * (hx^2 + hy^2)` on `omega3D`. -/
theorem crossDiff3D_δxSq_Δy_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δxSq3D (gridStep L₁ R₁ m₁) (fun p ↦ ΔyCentered3D (gridStep L₂ R₂ m₂)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .x, .x] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' := memC6664_iff.mp hu
  obtain ⟨M₄₁, _, hM₄₁⟩ := wordDeriv3D_bound hu' [.y, .x, .x, .x, .x]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨M₂₃, hM₂₃_nn, hM₂₃⟩ := wordDeriv3D_bound hu' [.y, .y, .y, .x, .x]
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨max (M₄₁ / 3) (M₂₃ / 2), le_max_of_le_right (by positivity), ?_⟩
  rintro m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ⟨i, j, l⟩ hijl
  obtain ⟨hhx, hhy, ⟨hxm, hx0, hxp⟩, ⟨hym, hy0, hyp⟩, h1, h2, h3, h4, h5, hm1, hp1, hm2, hp2, hw⟩ :=
    crossDiff3D_xy_setup h₁ h₂ h₃ hT hu' 4 1 2 3 (by decide) (by decide) (by decide) (by decide)
      hM₄₁ hM₂₃ hm₁ hm₂ hm₃ hn hk hijl
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j; set z := gridCoord L₃ R₃ m₃ l
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set t := gridTime T n k
  have hcore := crossDiff_δxSq_Δy_core3 (fun s r ↦ u (s, r, z) t) h₁ hhx hhy
    hxm hx0 hxp hym hy0 hyp h1 h2 h3 h4 h5
  have hdisc : δxSq3D hx (fun p ↦ ΔyCentered3D hy
      (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) (i, j, l) =
      ((u (x + hx, y + hy, z) t - u (x + hx, y - hy, z) t) -
        2 * (u (x, y + hy, z) t - u (x, y - hy, z) t) +
        (u (x - hx, y + hy, z) t - u (x - hx, y - hy, z) t)) / (2 * hx ^ 2 * hy) := by
    simp only [δxSq3D_apply, ΔyCentered3D_apply, sampleGrid3D_apply, gridPoint3D_def, x, y, z, hx,
      hy, t]; rw [hm1, hp1, hm2, hp2]; ring
  change wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .x, .x] u (x, y, z) t = _ at hw
  rw [hdisc, gridPoint3D_def]; change |_- wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .x, .x] u
    (x, y, z) t| ≤ _; rw [hw]
  calc _ ≤ M₄₁ / 3 * hx ^ 2 + M₂₃ / 2 * hy ^ 2 := hcore
    _ ≤ max (M₄₁ / 3) (M₂₃ / 2) * hx ^ 2 + max (M₄₁ / 3) (M₂₃ / 2) * hy ^ 2 := by
      gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

/-- Under `MemC6664`, `|δySq3D (ΔxCentered3D U) - u_xyy| ≤ C * (hx^2 + hy^2)` on `omega3D`. -/
theorem crossDiff3D_δySq_Δx_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δySq3D (gridStep L₂ R₂ m₂) (fun p ↦ ΔxCentered3D (gridStep L₁ R₁ m₁)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .y, .y] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) :=
  lift_swapXY_bound hu [.y, .x, .x]
    (fun hx hy _ w p ↦ δxSq3D hx (fun q ↦ ΔyCentered3D hy w q) p)
    (fun hx hy _ w p ↦ δySq3D hy (fun q ↦ ΔxCentered3D hx w q) p)
    (fun hx hy _ ↦ hx ^ 2 + hy ^ 2) (fun hx hy _ ↦ hx ^ 2 + hy ^ 2)
    (fun _ hw ↦ crossDiff3D_δxSq_Δy_bound h₂ h₁ h₃ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [δxSq3D_apply, δySq3D_apply, ΔxCentered3D_apply, ΔyCentered3D_apply,
        sampleGrid3D_apply, gridPoint3D_def, swapXYU])
    (fun _ _ _ ↦ add_comm _ _)

/-- Under `MemC6664`, `|δxSq3D (ΔzCentered3D U) - u_xxz| ≤ C * (hx^2 + hz^2)` on `omega3D`. -/
theorem crossDiff3D_δxSq_Δz_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δxSq3D (gridStep L₁ R₁ m₁) (fun p ↦ ΔzCentered3D (gridStep L₃ R₃ m₃)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .x, .x] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) :=
  lift_swapYZ_bound hu [.y, .x, .x]
    (fun hx hy _ w p ↦ δxSq3D hx (fun q ↦ ΔyCentered3D hy w q) p)
    (fun hx _ hz w p ↦ δxSq3D hx (fun q ↦ ΔzCentered3D hz w q) p)
    (fun hx hy _ ↦ hx ^ 2 + hy ^ 2) (fun hx _ hz ↦ hx ^ 2 + hz ^ 2)
    (fun _ hw ↦ crossDiff3D_δxSq_Δy_bound h₁ h₃ h₂ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [δxSq3D_apply, ΔyCentered3D_apply, ΔzCentered3D_apply, sampleGrid3D_apply,
        gridPoint3D_def, swapYZU])
    (fun _ _ _ ↦ rfl)

/-- Under `MemC6664`, `|δzSq3D (ΔxCentered3D U) - u_xzz| ≤ C * (hx^2 + hz^2)` on `omega3D`. -/
theorem crossDiff3D_δzSq_Δx_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δzSq3D (gridStep L₃ R₃ m₃) (fun p ↦ ΔxCentered3D (gridStep L₁ R₁ m₁)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .z, .z] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) :=
  lift_swapYZ_bound hu [.x, .y, .y]
    (fun hx hy _ w p ↦ δySq3D hy (fun q ↦ ΔxCentered3D hx w q) p)
    (fun hx _ hz w p ↦ δzSq3D hz (fun q ↦ ΔxCentered3D hx w q) p)
    (fun hx hy _ ↦ hx ^ 2 + hy ^ 2) (fun hx _ hz ↦ hx ^ 2 + hz ^ 2)
    (fun _ hw ↦ crossDiff3D_δySq_Δx_bound h₁ h₃ h₂ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [δySq3D_apply, δzSq3D_apply, ΔxCentered3D_apply, sampleGrid3D_apply,
        gridPoint3D_def, swapYZU])
    (fun _ _ _ ↦ rfl)

/-- Under `MemC6664`, `|δySq3D (ΔzCentered3D U) - u_yyz| ≤ C * (hy^2 + hz^2)` on `omega3D`. -/
theorem crossDiff3D_δySq_Δz_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δySq3D (gridStep L₂ R₂ m₂) (fun p ↦ ΔzCentered3D (gridStep L₃ R₃ m₃)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .y, .y] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) :=
  lift_swapXY_bound hu [.z, .x, .x]
    (fun hx _ hz w p ↦ δxSq3D hx (fun q ↦ ΔzCentered3D hz w q) p)
    (fun _ hy hz w p ↦ δySq3D hy (fun q ↦ ΔzCentered3D hz w q) p)
    (fun hx _ hz ↦ hx ^ 2 + hz ^ 2) (fun _ hy hz ↦ hy ^ 2 + hz ^ 2)
    (fun _ hw ↦ crossDiff3D_δxSq_Δz_bound h₂ h₁ h₃ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [δxSq3D_apply, δySq3D_apply, ΔzCentered3D_apply, sampleGrid3D_apply,
        gridPoint3D_def, swapXYU])
    (fun _ _ _ ↦ rfl)

/-- Under `MemC6664`, `|δzSq3D (ΔyCentered3D U) - u_yzz| ≤ C * (hy^2 + hz^2)` on `omega3D`. -/
theorem crossDiff3D_δzSq_Δy_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |δzSq3D (gridStep L₃ R₃ m₃) (fun p ↦ ΔyCentered3D (gridStep L₂ R₂ m₂)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .z, .z] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) :=
  lift_swapXY_bound hu [.x, .z, .z]
    (fun hx _ hz w p ↦ δzSq3D hz (fun q ↦ ΔxCentered3D hx w q) p)
    (fun _ hy hz w p ↦ δzSq3D hz (fun q ↦ ΔyCentered3D hy w q) p)
    (fun hx _ hz ↦ hx ^ 2 + hz ^ 2) (fun _ hy hz ↦ hy ^ 2 + hz ^ 2)
    (fun _ hw ↦ crossDiff3D_δzSq_Δx_bound h₂ h₁ h₃ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [δzSq3D_apply, ΔxCentered3D_apply, ΔyCentered3D_apply, sampleGrid3D_apply,
        gridPoint3D_def, swapXYU])
    (fun _ _ _ ↦ rfl)

/-- Under `MemC6664`, `|ΔxCentered3D (ΔyCentered3D U) - u_xy| ≤ C * (hx^2 + hy^2)` on `omega3D`. -/
theorem crossDiff3D_Δx_Δy_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |ΔxCentered3D (gridStep L₁ R₁ m₁) (fun p ↦ ΔyCentered3D (gridStep L₂ R₂ m₂)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .x] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hu' := memC6664_iff.mp hu
  obtain ⟨M₃₁, _, hM₃₁⟩ := wordDeriv3D_bound hu' [.y, .x, .x, .x]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨M₁₃, hM₁₃_nn, hM₁₃⟩ := wordDeriv3D_bound hu' [.y, .y, .y, .x]
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨max (M₃₁ / 2) (M₁₃ / 2), le_max_of_le_right (by positivity), ?_⟩
  rintro m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ⟨i, j, l⟩ hijl
  obtain ⟨hhx, hhy, ⟨hxm, hx0, hxp⟩, ⟨hym, hy0, hyp⟩, h1, h2, h3, h4, h5, hm1, hp1, hm2, hp2, hw⟩ :=
    crossDiff3D_xy_setup h₁ h₂ h₃ hT hu' 3 1 1 3 (by decide) (by decide) (by decide) (by decide)
      hM₃₁ hM₁₃ hm₁ hm₂ hm₃ hn hk hijl
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j; set z := gridCoord L₃ R₃ m₃ l
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set t := gridTime T n k
  have hcore := crossDiff_Δx_Δy_core3 (fun s r ↦ u (s, r, z) t) h₁ hhx hhy
    hxm hx0 hxp hym hy0 hyp h1 h2 h3 h4 h5
  have hdisc : ΔxCentered3D hx (fun p ↦ ΔyCentered3D hy
      (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) (i, j, l) =
      (u (x + hx, y + hy, z) t - u (x + hx, y - hy, z) t - u (x - hx, y + hy, z) t +
        u (x - hx, y - hy, z) t) / (4 * hx * hy) := by
    simp only [ΔxCentered3D_apply, ΔyCentered3D_apply, sampleGrid3D_apply, gridPoint3D_def, x, y, z,
      hx, hy, t]; rw [hm1, hp1, hm2, hp2]; ring
  change wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .x] u (x, y, z) t = _ at hw
  rw [hdisc, gridPoint3D_def]; change |_- wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .x] u
    (x, y, z) t| ≤ _; rw [hw]
  calc _ ≤ M₃₁ / 2 * hx ^ 2 + M₁₃ / 2 * hy ^ 2 := hcore
    _ ≤ max (M₃₁ / 2) (M₁₃ / 2) * hx ^ 2 + max (M₃₁ / 2) (M₁₃ / 2) * hy ^ 2 := by
      gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

/-- Under `MemC6664`, `|ΔxCentered3D (ΔzCentered3D U) - u_xz| ≤ C * (hx^2 + hz^2)` on `omega3D`. -/
theorem crossDiff3D_Δx_Δz_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |ΔxCentered3D (gridStep L₁ R₁ m₁) (fun p ↦ ΔzCentered3D (gridStep L₃ R₃ m₃)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .x] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₁ R₁ m₁ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) :=
  lift_swapYZ_bound hu [.y, .x]
    (fun hx hy _ w p ↦ ΔxCentered3D hx (fun q ↦ ΔyCentered3D hy w q) p)
    (fun hx _ hz w p ↦ ΔxCentered3D hx (fun q ↦ ΔzCentered3D hz w q) p)
    (fun hx hy _ ↦ hx ^ 2 + hy ^ 2) (fun hx _ hz ↦ hx ^ 2 + hz ^ 2)
    (fun _ hw ↦ crossDiff3D_Δx_Δy_bound h₁ h₃ h₂ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [ΔxCentered3D_apply, ΔyCentered3D_apply, ΔzCentered3D_apply, sampleGrid3D_apply,
        gridPoint3D_def, swapYZU])
    (fun _ _ _ ↦ rfl)

/-- Under `MemC6664`, `|ΔyCentered3D (ΔzCentered3D U) - u_yz| ≤ C * (hy^2 + hz^2)` on `omega3D`. -/
theorem crossDiff3D_Δy_Δz_bound {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ}
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ (k : ℕ), k ≤ n → ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |ΔyCentered3D (gridStep L₂ R₂ m₂) (fun p ↦ ΔzCentered3D (gridStep L₃ R₃ m₃)
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) p) ijl -
          wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .y] u
            (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)| ≤
          C * (gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) :=
  lift_swapXY_bound hu [.z, .x]
    (fun hx _ hz w p ↦ ΔxCentered3D hx (fun q ↦ ΔzCentered3D hz w q) p)
    (fun _ hy hz w p ↦ ΔyCentered3D hy (fun q ↦ ΔzCentered3D hz w q) p)
    (fun hx _ hz ↦ hx ^ 2 + hz ^ 2) (fun _ hy hz ↦ hy ^ 2 + hz ^ 2)
    (fun _ hw ↦ crossDiff3D_Δx_Δz_bound h₂ h₁ h₃ hT hw)
    (fun _ _ _ _ _ _ _ _ ↦ by
      simp [ΔxCentered3D_apply, ΔyCentered3D_apply, ΔzCentered3D_apply, sampleGrid3D_apply,
        gridPoint3D_def, swapXYU])
    (fun _ _ _ ↦ rfl)


end Papers.arxiv_2205_05864
