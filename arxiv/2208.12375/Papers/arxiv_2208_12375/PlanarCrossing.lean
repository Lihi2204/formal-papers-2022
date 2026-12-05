module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Papers.arxiv_2208_12375.PlanarNetwork

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# Crossing Invariants, Lindström's Lemma, and Single-Turn Grid Walks

This module proves the discrete planar crossing invariant, Lindström's Lemma
for `planarGrid`, path-weight sign lemmas, and the first-vertical-turn / single-turn walk anatomy
used in Section 3.1 of Galvin and Zhang (`main.tex`).

## Main declarations

- **Crossing invariant & Lindström's Lemma**:
  `Papers.arxiv_2208_12375.crossing_row_lt_of_areVertexDisjoint`,
  `Papers.arxiv_2208_12375.sink_lt_of_areVertexDisjoint`,
  `Papers.arxiv_2208_12375.perm_eq_one_of_isNonIntersecting`,
  `Papers.arxiv_2208_12375.det_submatrix_gridPathMatrix`,
  `Papers.arxiv_2208_12375.isTotallyNonneg_gridPathMatrix`.
- **Walk weights & first-turn anatomy**:
  `Papers.arxiv_2208_12375.pathWeight_gridWeights_eq_prod_vert`,
  `Papers.arxiv_2208_12375.pathWeight_gridWeights_nonneg_of_mem_arrows`,
  `Papers.arxiv_2208_12375.pathWeight_gridWeights_pos_of_mem_arrows`,
  `Papers.arxiv_2208_12375.pathWeight_gridWeights_neg_of_unique_neg_arrow`,
  `Papers.arxiv_2208_12375.exists_firstVerticalTurn_of_lt`,
  `Papers.arxiv_2208_12375.firstVerticalTurn`,
  `Papers.arxiv_2208_12375.firstVerticalTurn_lt_of_areVertexDisjoint`,
  `Papers.arxiv_2208_12375.col_sub_one_le_of_mem_arrows_vert`,
  `Papers.arxiv_2208_12375.horizWalk`, `Papers.arxiv_2208_12375.vertWalk`,
  `Papers.arxiv_2208_12375.singleTurnWalk`,
  `Papers.arxiv_2208_12375.mem_vertices_singleTurnWalk`,
  `Papers.arxiv_2208_12375.gridWeights_mem_arrows_singleTurnWalk`,
  `Papers.arxiv_2208_12375.firstVerticalTurn_singleTurnWalk`,
  `Papers.arxiv_2208_12375.areVertexDisjoint_singleTurnWalk`.

## Source correspondence

- `main.tex`:
  - `\label{lem-tp}` (lines 335--339): `perm_eq_one_of_isNonIntersecting`,
    `det_submatrix_gridPathMatrix`, `isTotallyNonneg_gridPathMatrix`.
  - `\label{claim-alg-works}` item 4 helpers (lines 574--619):
    `firstVerticalTurn_lt_of_areVertexDisjoint`, `singleTurnWalk`,
    `areVertexDisjoint_singleTurnWalk`, `pathWeight_gridWeights_pos_of_mem_arrows`,
    `pathWeight_gridWeights_neg_of_unique_neg_arrow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Digraph TauCeti Relation

section PlanarCrossingAndLindstrom

private lemma mem_vertices_vertical_segment {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (w : ArrowWalk (planarGrid n).AdjHom u v) (hcol : u.2 = v.2)
    {r : Fin (n + 1)} (hr₁ : v.1 ≤ r) (hr₂ : r ≤ u.1) : (r, u.2) ∈ w.vertices := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  revert hcol hr₁
  induction w with
  | nil =>
    intro _ hr₁; obtain rfl : r = u.1 := le_antisymm hr₂ hr₁; simp
  | @cons x y q e ih =>
    intro hcol hr₁
    have hx_bounds := mem_vertices_arrowWalk_planarGrid_bounds (p := q.cons e) (w := x) (by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl (_root_.Quiver.Path.end_mem_vertices q))
    have hux_col : u.2 = x.2 := le_antisymm hx_bounds.2.2.1 (hcol ▸ hx_bounds.2.2.2)
    have hxy_col : x.2 = y.2 := hux_col.symm.trans hcol
    have hxy_row : x.1.1 = y.1.1 + 1 := by
      rcases (planarGrid_adj n x y).mp e.down with ⟨_, _⟩ | ⟨hrow, _⟩
      · have := congrArg Fin.val hxy_col; omega
      · exact hrow
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rcases eq_or_lt_of_le hr₁ with rfl | hlt
    · right; exact Prod.ext rfl hcol
    · left; exact ih hux_col (Fin.le_def.mpr (by omega))

private lemma mem_vertices_horizontal_segment {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (w : ArrowWalk (planarGrid n).AdjHom u v) (hrow : u.1 = v.1)
    {c : Fin (n + 2)} (hc₁ : u.2 ≤ c) (hc₂ : c ≤ v.2) : (u.1, c) ∈ w.vertices := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  revert hrow hc₂
  induction w with
  | nil =>
    intro _ hc₂; obtain rfl : c = u.2 := le_antisymm hc₂ hc₁; simp
  | @cons x y q e ih =>
    intro hrow hc₂
    have hx_bounds := mem_vertices_arrowWalk_planarGrid_bounds (p := q.cons e) (w := x) (by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl (_root_.Quiver.Path.end_mem_vertices q))
    have hux_row : u.1 = x.1 := le_antisymm (hrow ▸ hx_bounds.1) hx_bounds.2.1
    have hxy_row : x.1 = y.1 := hux_row.symm.trans hrow
    have hxy_col : x.2.1 + 1 = y.2.1 := by
      rcases (planarGrid_adj n x y).mp e.down with ⟨_, hcol'⟩ | ⟨_, _⟩
      · exact hcol'
      · have := congrArg Fin.val hxy_row; omega
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rcases eq_or_lt_of_le hc₂ with rfl | hlt
    · right; exact Prod.ext hrow rfl
    · left; exact ih hux_row (Fin.le_def.mpr (by omega))

private lemma exists_enter_col_of_mem_vertices {n : ℕ} {r₀ : Fin (n + 1)}
    {v : Fin (n + 1) × Fin (n + 2)}
    {p : ArrowWalk (planarGrid n).AdjHom (gridSource n r₀) v}
    {c : ℕ} {hc : c + 1 < n + 2} {rp : Fin (n + 1)}
    (hrp : (rp, ⟨c + 1, hc⟩) ∈ p.vertices) :
    ∃ r_enter : Fin (n + 1),
      (r_enter, ⟨c, by omega⟩) ∈ p.vertices ∧
      rp ≤ r_enter ∧
      ∀ r : Fin (n + 1), rp ≤ r → r ≤ r_enter → (r, ⟨c + 1, hc⟩) ∈ p.vertices := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  obtain ⟨p₁, p₂, hp⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p hrp
  have hp1_sub : p₁.vertices ⊆ p.vertices := fun w hw ↦ hp ▸ mem_vertices_comp_left p₁ p₂ hw
  obtain ⟨x, y, e, he_arr, hxC, hyC⟩ :=
    ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := {w | w.2.1 ≤ c}) p₁
      (by simp) (by simp)
  change x.2.1 ≤ c at hxC; change ¬ y.2.1 ≤ c at hyC
  have hhoriz : x.1 = y.1 ∧ x.2.1 + 1 = y.2.1 :=
    ((planarGrid_adj n x y).mp e.down).resolve_right fun h ↦ by
      have : x.2.1 = y.2.1 := congrArg Fin.val h.2.1; omega
  have hx2 : x.2 = ⟨c, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hy2 : y.2 = ⟨c + 1, hc⟩ := Fin.ext (by dsimp only; omega)
  obtain ⟨q₁, q₂, hq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_arr
  have hx_mem : (x.1, ⟨c, by omega⟩) ∈ p.vertices := by
    rw [← hx2]; exact hp1_sub (ArrowWalk.source_mem_vertices_of_mem_arrows p₁ he_arr)
  have hle : rp ≤ x.1 := by simpa [hhoriz.1] using arrowWalk_planarGrid_row_le q₂
  refine ⟨x.1, hx_mem, hle, fun r hr₁ hr₂ ↦ hp1_sub ?_⟩
  have hmem_q2 : (r, y.2) ∈ q₂.vertices :=
    mem_vertices_vertical_segment q₂ (by simp [hy2]) hr₁ (by simpa [hhoriz.1] using hr₂)
  rw [hy2] at hmem_q2
  exact hq ▸ mem_vertices_comp_right q₁ (((ArrowWalk.nil x).cons e).comp q₂)
    (mem_vertices_comp_right ((ArrowWalk.nil x).cons e) q₂ hmem_q2)

/-- **Discrete column crossing invariant**: if `r₁ < r₂` and `p`, `q` are vertex-disjoint walks
from `s_{r₁}`, `s_{r₂}` to `t_{t₁}`, `t_{t₂}`, then at every column `c`, `rp < rq`. -/
theorem crossing_row_lt_of_areVertexDisjoint {n : ℕ} {r₁ r₂ t₁ t₂ : Fin (n + 1)}
    (hrr : r₁ < r₂)
    {p : ArrowWalk (planarGrid n).AdjHom (gridSource n r₁) (gridSink n t₁)}
    {q : ArrowWalk (planarGrid n).AdjHom (gridSource n r₂) (gridSink n t₂)}
    (hdisj : TauCeti.AreVertexDisjoint p q)
    {c : Fin (n + 2)} {rp rq : Fin (n + 1)}
    (hrp : (rp, c) ∈ p.vertices) (hrq : (rq, c) ∈ q.vertices) : rp < rq := by
  have hcol : ∀ (c_nat : ℕ) (hc : c_nat < n + 2) (rp rq : Fin (n + 1)),
      (rp, ⟨c_nat, hc⟩) ∈ p.vertices → (rq, ⟨c_nat, hc⟩) ∈ q.vertices → rp < rq := by
    let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
    intro c_nat
    induction c_nat with
    | zero =>
      intro hc rp rq hrp0 hrq0
      obtain ⟨p₁, _, -⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p hrp0
      obtain ⟨q₁, _, -⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices q hrq0
      have hrp_eq : rp = r₁ := (congrArg Prod.fst (arrowWalk_planarGrid_col_zero_eq p₁ rfl)).symm
      have hrq_eq : rq = r₂ := (congrArg Prod.fst (arrowWalk_planarGrid_col_zero_eq q₁ rfl)).symm
      rw [hrp_eq, hrq_eq]; exact hrr
    | succ c_nat ih =>
      intro hc rp rq hrp1 hrq1
      obtain ⟨rp_enter, hrp_ent_mem, hrp_le, _⟩ := exists_enter_col_of_mem_vertices (hc := hc) hrp1
      obtain ⟨rq_enter, hrq_ent_mem, _, hrq_seg⟩ := exists_enter_col_of_mem_vertices (hc := hc) hrq1
      have hent_lt : rp_enter < rq_enter := ih (by omega) rp_enter rq_enter hrp_ent_mem hrq_ent_mem
      have hne : rp ≠ rq := fun heq ↦ (TauCeti.areVertexDisjoint_iff.mp hdisj _ hrp1) (heq ▸ hrq1)
      by_contra hnot
      have hrq_lt_rp : rq < rp := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
      exact (TauCeti.areVertexDisjoint_iff.mp hdisj _ hrp1)
        (hrq_seg rp hrq_lt_rp.le (hrp_le.trans hent_lt.le))
  exact hcol c.1 c.isLt rp rq hrp hrq

/-- Sink monotonicity for vertex-disjoint walks in `planarGrid n`. -/
theorem sink_lt_of_areVertexDisjoint {n : ℕ} {r₁ r₂ t₁ t₂ : Fin (n + 1)}
    (hrr : r₁ < r₂)
    {p : ArrowWalk (planarGrid n).AdjHom (gridSource n r₁) (gridSink n t₁)}
    {q : ArrowWalk (planarGrid n).AdjHom (gridSource n r₂) (gridSink n t₂)}
    (hdisj : TauCeti.AreVertexDisjoint p q) : t₁ < t₂ := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  exact crossing_row_lt_of_areVertexDisjoint hrr hdisj
    (_root_.Quiver.Path.end_mem_vertices p) (_root_.Quiver.Path.end_mem_vertices q)

/-- Every non-intersecting path tuple between monotone sources and sinks has `σ = 1`. -/
theorem perm_eq_one_of_isNonIntersecting {n k : ℕ}
    {rows cols : Fin k → Fin (n + 1)} (hrows : StrictMono rows) (hcols : StrictMono cols)
    {σ : Equiv.Perm (Fin k)}
    (P : TauCeti.PathTuple (planarGrid n).AdjHom (gridSource n ∘ rows) (gridSink n ∘ cols) σ)
    (hP : TauCeti.IsNonIntersecting P) : σ = 1 := by
  have hstrict : StrictMono σ := fun i j hij ↦
    hcols.lt_iff_lt.mp (sink_lt_of_areVertexDisjoint (hrows hij)
      ((TauCeti.isNonIntersecting_iff.mp hP) hij.ne))
  exact Equiv.ext fun _ ↦ hstrict.apply_eq

/-- **Lindström's Lemma**: every minor of `gridPathMatrix A` with strictly
monotone row and column indices equals the sum of weights of non-intersecting path tuples for `1`.
-/
theorem det_submatrix_gridPathMatrix {n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {rows cols : Fin k → Fin (n + 1)}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((gridPathMatrix A).submatrix rows cols).det =
      ∑ P ∈ TauCeti.nonIntersectingFinset
          (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
          (gridSource n ∘ rows) (gridSink n ∘ cols) 1,
        TauCeti.pathTupleWeight (gridWeights A) P := by
  have hsub : (gridPathMatrix A).submatrix rows cols =
      Matrix.of fun i j : Fin k ↦
        TauCeti.totalPathWeight (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
          (gridWeights A) ((gridSource n ∘ rows) i) ((gridSink n ∘ cols) j) := by
    ext i j; simp [gridPathMatrix_apply]
  rw [hsub]
  exact (planarGrid_isAcyclic n).det_totalPathWeight_eq_sum_nonIntersecting_id
    (gridWeights A) (gridSource n ∘ rows) (gridSink n ∘ cols)
    fun σ hσ P hP ↦ hσ (perm_eq_one_of_isNonIntersecting hrows hcols P hP)

/-- The `pathWeight` of any walk under `gridWeights A` equals the product of its vertical edge
weights. -/
theorem pathWeight_gridWeights_eq_prod_vert {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) {u v : Fin (n + 1) × Fin (n + 2)}
    (p : ArrowWalk (planarGrid n).AdjHom u v) :
    TauCeti.pathWeight (gridWeights A) p =
      ((p.arrows.filter fun a ↦ decide (a.1.1 ≠ a.2.1.1)).map
        fun a ↦ gridWeights A a.1 a.2.1 a.2.2).prod := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    rw [TauCeti.pathWeight_cons, ih, ArrowWalk.arrows_cons, List.filter_append,
      List.map_append, List.prod_append]
    rw [List.filter_cons]; dsimp only
    by_cases hrow : x.1 = y.1
    · have hfalse : decide (x.1 ≠ y.1) = false := decide_eq_false (not_not.mpr hrow)
      rw [hfalse]; simp [gridWeights_horiz A hrow e]
    · have htrue : decide (x.1 ≠ y.1) = true := decide_eq_true hrow
      rw [htrue]; simp

/-- If every arrow along `p` has non-negative weight under `gridWeights A`, then
`0 ≤ pathWeight (gridWeights A) p`. -/
theorem pathWeight_gridWeights_nonneg_of_mem_arrows {n : ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} {u v : Fin (n + 1) × Fin (n + 2)}
    {p : ArrowWalk (planarGrid n).AdjHom u v}
    (hp : ∀ a ∈ p.arrows, 0 ≤ gridWeights A a.1 a.2.1 a.2.2) :
    0 ≤ TauCeti.pathWeight (gridWeights A) p := by
  rw [TauCeti.pathWeight_def]
  exact List.prod_nonneg fun r hr ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr; exact hp a ha

/-- If every arrow along `p` has strictly positive weight under `gridWeights A`, then
`0 < pathWeight (gridWeights A) p`. -/
theorem pathWeight_gridWeights_pos_of_mem_arrows {n : ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} {u v : Fin (n + 1) × Fin (n + 2)}
    {p : ArrowWalk (planarGrid n).AdjHom u v}
    (hp : ∀ a ∈ p.arrows, 0 < gridWeights A a.1 a.2.1 a.2.2) :
    0 < TauCeti.pathWeight (gridWeights A) p := by
  rw [TauCeti.pathWeight_def]
  exact List.prod_pos fun r hr ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr; exact hp a ha

/-- If `p` traverses an arrow `a₀` of strictly negative weight while all other arrows of `p` have
strictly positive weight, then `pathWeight (gridWeights A) p < 0`. -/
theorem pathWeight_gridWeights_neg_of_unique_neg_arrow {n : ℕ} {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} {u v : Fin (n + 1) × Fin (n + 2)}
    {p : ArrowWalk (planarGrid n).AdjHom u v}
    {a₀ : Σ x y, (planarGrid n).AdjHom x y}
    (ha₀ : a₀ ∈ p.arrows) (hneg : gridWeights A a₀.1 a₀.2.1 a₀.2.2 < 0)
    (hpos : ∀ a ∈ p.arrows, a ≠ a₀ → 0 < gridWeights A a.1 a.2.1 a.2.2) :
    TauCeti.pathWeight (gridWeights A) p < 0 := by
  rcases a₀ with ⟨x₀, y₀, e₀⟩
  change gridWeights A x₀ y₀ e₀ < 0 at hneg
  obtain ⟨p₁, p₂, hp_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha₀
  have hnd : p.arrows.Nodup := ((planarGrid_isAcyclic n).isPath_arrowWalk p).nodup_arrows
  have harr : p.arrows = p₁.arrows ++ [⟨x₀, y₀, e₀⟩] ++ p₂.arrows := by
    rw [hp_eq, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
      ArrowWalk.arrows_nil, List.nil_append, List.append_assoc]
  rw [harr] at hnd
  have hnot₁ : (⟨x₀, y₀, e₀⟩ : Σ x y, (planarGrid n).AdjHom x y) ∉ p₁.arrows := fun hm ↦
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 _ hm _ (List.mem_singleton_self _) rfl
  have hnot₂ : (⟨x₀, y₀, e₀⟩ : Σ x y, (planarGrid n).AdjHom x y) ∉ p₂.arrows := fun hm ↦
    (List.nodup_append.mp hnd).2.2 _ (by simp) _ hm rfl
  have hp₁_pos : 0 < TauCeti.pathWeight (gridWeights A) p₁ :=
    pathWeight_gridWeights_pos_of_mem_arrows fun a ha ↦
      hpos a (by rw [harr]; simp [ha]) (fun h ↦ hnot₁ (h ▸ ha))
  have hp₂_pos : 0 < TauCeti.pathWeight (gridWeights A) p₂ :=
    pathWeight_gridWeights_pos_of_mem_arrows fun a ha ↦
      hpos a (by rw [harr]; simp [ha]) (fun h ↦ hnot₂ (h ▸ ha))
  rw [hp_eq, TauCeti.pathWeight_comp, TauCeti.pathWeight_comp, TauCeti.pathWeight_cons,
    TauCeti.pathWeight_nil, one_mul]
  exact mul_neg_of_pos_of_neg hp₁_pos (mul_neg_of_neg_of_pos hneg hp₂_pos)

/-- Total non-negativity of `gridPathMatrix A` when `0 ≤ A i j` for all `j ≤ i`. -/
theorem isTotallyNonneg_gridPathMatrix {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, j ≤ i → 0 ≤ A i j) :
    (gridPathMatrix A).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  rw [det_submatrix_gridPathMatrix A hrows hcols]
  refine Finset.sum_nonneg fun P _ ↦ ?_
  rw [TauCeti.pathTupleWeight_def]
  refine Finset.prod_nonneg fun i _ ↦ pathWeight_gridWeights_nonneg_of_mem_arrows fun a _ ↦ ?_
  by_cases hrow : a.1.1 = a.2.1.1
  · rw [gridWeights_horiz A hrow a.2.2]; exact zero_le_one
  · obtain ⟨hv, hc, _, _, _, _, hwt⟩ := gridWeights_of_fst_ne A hrow a.2.2
    rw [hwt]
    exact hA _ _ (Fin.le_def.mpr (by dsimp only; omega))

private lemma arrowWalk_planarGrid_col_le_of_row_lt {n : ℕ} {u : Fin (n + 1) × Fin (n + 2)}
    {k : Fin (n + 1)} (hku : k < u.1)
    (q : ArrowWalk (planarGrid n).AdjHom u (gridSink n k)) : u.2.1 ≤ k.1 + 1 := by
  obtain ⟨x, y, e, he_arr, hxC, hyC⟩ :=
    ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := {w | k < w.1}) q
      hku (by simp [gridSink_fst])
  change k < x.1 at hxC; change ¬ k < y.1 at hyC
  have hx_lt : k.1 < x.1.1 := hxC
  have hy_le : y.1.1 ≤ k.1 := Fin.le_def.mp (not_lt.mp hyC)
  have hne : x.1 ≠ y.1 := fun h ↦ by have := congrArg Fin.val h; omega
  have hvert := ((planarGrid_adj n x y).mp e.down).resolve_left fun h ↦ hne h.1
  have hux : u.2 ≤ x.2 := by
    obtain ⟨q₁, _, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_arr
    exact arrowWalk_planarGrid_col_le q₁
  have hux_val : u.2.1 ≤ x.2.1 := hux
  omega

/-- For `k < m`, every walk `p` from `gridSource n m` to `gridSink n k` has a unique first
vertical turn column `j : Fin n` (`j.1 ≤ k.1`) leaving row `m`. -/
theorem exists_firstVerticalTurn_of_lt {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m)
    (p : ArrowWalk (planarGrid n).AdjHom (gridSource n m) (gridSink n k)) :
    ∃! j : Fin n, j.1 ≤ k.1 ∧
      (∃ e : (planarGrid n).AdjHom (m, ⟨j.1 + 1, by omega⟩)
          (⟨m.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩),
        ⟨(m, ⟨j.1 + 1, by omega⟩), (⟨m.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩), e⟩ ∈ p.arrows) ∧
      (∀ d : Fin (n + 2), d.1 ≤ j.1 + 1 → (m, d) ∈ p.vertices) := by
  have hm_pos : 1 ≤ m.1 := by omega
  have hk_lt_n : k.1 < n := by omega
  obtain ⟨x, y, e, he_arr, hxC, hyC⟩ :=
    ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := {w | w.1 = m}) p
      (by simp) (by simp [hkm.ne])
  change x.1 = m at hxC; change y.1 ≠ m at hyC
  have hxy_ne : x.1 ≠ y.1 := fun h ↦ hyC (h ▸ hxC)
  have hvert := ((planarGrid_adj n x y).mp e.down).resolve_left fun h ↦ hxy_ne h.1
  have hm_sub : m.1 - 1 < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt
  have hy1 : y.1 = ⟨m.1 - 1, hm_sub⟩ := Fin.ext (by
    have : x.1.1 = m.1 := congrArg Fin.val hxC; dsimp only; omega)
  obtain ⟨p₁, p₂, hp_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he_arr
  have hx2_le : x.2.1 ≤ k.1 + 1 := by
    have hky : k.1 ≤ y.1.1 := by simpa [gridSink_fst] using arrowWalk_planarGrid_row_le p₂
    rcases eq_or_lt_of_le hky with hkeq | hklt
    · have : x.1.1 = m.1 := congrArg Fin.val hxC; omega
    · have := arrowWalk_planarGrid_col_le_of_row_lt (Fin.lt_def.mpr hklt) p₂
      have : x.2.1 = y.2.1 := congrArg Fin.val hvert.2.1; omega
  obtain ⟨j, hj1, hj_le⟩ : ∃ j : Fin n, j.1 + 1 = x.2.1 ∧ j.1 ≤ k.1 :=
    ⟨⟨x.2.1 - 1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
  have hj_lt : j.1 + 1 < n + 2 :=
    Nat.succ_lt_succ (lt_of_le_of_lt hj_le (Nat.lt_succ_of_lt hk_lt_n))
  have hx_eq : x = (m, ⟨j.1 + 1, hj_lt⟩) := Prod.ext hxC (Fin.ext hj1.symm)
  have hy_eq : y = (⟨m.1 - 1, hm_sub⟩, ⟨j.1 + 1, hj_lt⟩) :=
    Prod.ext hy1 (Fin.ext ((congrArg Fin.val hvert.2.1).symm.trans hj1.symm))
  subst hx_eq; subst hy_eq
  have hverts : ∀ d : Fin (n + 2), d.1 ≤ j.1 + 1 → (m, d) ∈ p.vertices := fun d hd ↦
    hp_eq ▸ mem_vertices_comp_left p₁ (((ArrowWalk.nil _).cons e).comp p₂)
      (by simpa using mem_vertices_horizontal_segment p₁ rfl (Fin.zero_le d) (Fin.le_def.mpr hd))
  refine ⟨j, ⟨hj_le, ⟨e, he_arr⟩, hverts⟩, ?_⟩
  rintro j' ⟨_, ⟨e', he'_arr⟩, _⟩
  simp only [hp_eq, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
    List.nil_append, List.mem_append, List.mem_singleton] at he'_arr
  rcases he'_arr with h1 | hmid | h2
  · have hmem_target : (⟨m.1 - 1, by omega⟩, ⟨j'.1 + 1, by omega⟩) ∈ p₁.vertices := by
      have hsub : p₁.arrows.map (fun a ↦ a.2.1) = p₁.vertices.tail := p₁.map_target_arrows
      exact List.mem_of_mem_tail (hsub ▸ List.mem_map_of_mem (f := fun a ↦ a.2.1) h1)
    have hrow_ge := Fin.le_def.mp (mem_vertices_arrowWalk_planarGrid_bounds hmem_target).1
    dsimp only at hrow_ge; omega
  · have hcol := congrArg (fun z ↦ z.2.1) (Sigma.mk.inj_iff.mp hmid).1
    dsimp only at hcol; exact Fin.ext (by omega)
  · have hmem_src := ArrowWalk.source_mem_vertices_of_mem_arrows p₂ h2
    have hrow_le := Fin.le_def.mp (mem_vertices_arrowWalk_planarGrid_bounds hmem_src).2.1
    dsimp only at hrow_le; omega

/-- The unique first vertical turn column `j : Fin n` leaving row `m` along `p`. -/
noncomputable def firstVerticalTurn {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m)
    (p : ArrowWalk (planarGrid n).AdjHom (gridSource n m) (gridSink n k)) : Fin n :=
  (exists_firstVerticalTurn_of_lt hkm p).choose

/-- The first vertical turn column satisfies `j.1 ≤ k.1`. -/
theorem firstVerticalTurn_le {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m)
    (p : ArrowWalk (planarGrid n).AdjHom (gridSource n m) (gridSink n k)) :
    (firstVerticalTurn hkm p).1 ≤ k.1 :=
  (exists_firstVerticalTurn_of_lt hkm p).choose_spec.1.1

/-- The vertical edge leaving row `m` at `firstVerticalTurn hkm p` belongs to `p.arrows`. -/
theorem firstVerticalTurn_mem_arrows {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m)
    (p : ArrowWalk (planarGrid n).AdjHom (gridSource n m) (gridSink n k)) :
    ∃ e : (planarGrid n).AdjHom (m, ⟨(firstVerticalTurn hkm p).1 + 1, by omega⟩)
        (⟨m.1 - 1, by omega⟩, ⟨(firstVerticalTurn hkm p).1 + 1, by omega⟩),
      ⟨(m, ⟨(firstVerticalTurn hkm p).1 + 1, by omega⟩),
        (⟨m.1 - 1, by omega⟩, ⟨(firstVerticalTurn hkm p).1 + 1, by omega⟩), e⟩ ∈ p.arrows :=
  (exists_firstVerticalTurn_of_lt hkm p).choose_spec.1.2.1

/-- Every vertex `(m, d)` along row `m` up to column `(firstVerticalTurn hkm p).1 + 1` is visited
by `p`. -/
theorem mem_vertices_of_le_firstVerticalTurn {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m)
    (p : ArrowWalk (planarGrid n).AdjHom (gridSource n m) (gridSink n k))
    {d : Fin (n + 2)} (hd : d.1 ≤ (firstVerticalTurn hkm p).1 + 1) :
    (m, d) ∈ p.vertices :=
  (exists_firstVerticalTurn_of_lt hkm p).choose_spec.1.2.2 d hd

/-- Uniqueness characterization of `firstVerticalTurn`. -/
theorem firstVerticalTurn_eq_of_mem_arrows {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m)
    (p : ArrowWalk (planarGrid n).AdjHom (gridSource n m) (gridSink n k)) {j : Fin n}
    (hj : j.1 ≤ k.1)
    (e : (planarGrid n).AdjHom (m, ⟨j.1 + 1, by omega⟩)
      (⟨m.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩))
    (he : ⟨(m, ⟨j.1 + 1, by omega⟩),
      (⟨m.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩), e⟩ ∈ p.arrows) :
    j = firstVerticalTurn hkm p := by
  refine (exists_firstVerticalTurn_of_lt hkm p).choose_spec.2 j ⟨hj, ⟨e, he⟩, fun d hd ↦ ?_⟩
  obtain ⟨p₁, p₂, hp_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
  exact hp_eq ▸ mem_vertices_comp_left p₁ (((ArrowWalk.nil _).cons e).comp p₂)
    (mem_vertices_horizontal_segment p₁ rfl (Fin.zero_le d) (Fin.le_def.mpr hd))

/-- Turn-column monotonicity for vertex-disjoint walks on adjacent source rows `m' + 1 = m`:
`firstVerticalTurn hk' p' < firstVerticalTurn hk p`. -/
theorem firstVerticalTurn_lt_of_areVertexDisjoint {n : ℕ} {m' m k' k : Fin (n + 1)}
    (hmm : m'.1 + 1 = m.1) (hk' : k' < m') (hk : k < m)
    {p' : ArrowWalk (planarGrid n).AdjHom (gridSource n m') (gridSink n k')}
    {p : ArrowWalk (planarGrid n).AdjHom (gridSource n m) (gridSink n k)}
    (hdisj : TauCeti.AreVertexDisjoint p' p) :
    firstVerticalTurn hk' p' < firstVerticalTurn hk p := by
  let j' := firstVerticalTurn hk' p'; let j := firstVerticalTurn hk p
  obtain ⟨e, he⟩ := firstVerticalTurn_mem_arrows hk p
  have hv_mem : (m', ⟨j.1 + 1, by omega⟩) ∈ p.vertices := by
    have hm'_eq : m' = ⟨m.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hm'_eq]
    have hmap : p.arrows.map (fun a ↦ a.2.1) = p.vertices.tail := p.map_target_arrows
    exact List.mem_of_mem_tail (hmap ▸ List.mem_map_of_mem (f := fun a ↦ a.2.1) he)
  by_contra hnot
  have hle : j.1 + 1 ≤ j'.1 + 1 := Nat.succ_le_succ (Fin.le_def.mp (not_lt.mp hnot))
  exact (TauCeti.areVertexDisjoint_iff.mp hdisj _ (mem_vertices_of_le_firstVerticalTurn hk' p' hle))
    hv_mem

/-- Every vertical edge traversed by a walk ending at `gridSink n k` has 0-based column
`≤ k.1`. -/
theorem col_sub_one_le_of_mem_arrows_vert {n : ℕ} {u₀ : Fin (n + 1) × Fin (n + 2)}
    {k : Fin (n + 1)} {p : ArrowWalk (planarGrid n).AdjHom u₀ (gridSink n k)}
    {a : Σ x y, (planarGrid n).AdjHom x y} (ha : a ∈ p.arrows) (hne : a.1.1 ≠ a.2.1.1) :
    a.1.2.1 - 1 ≤ k.1 := by
  rcases a with ⟨x, y, e⟩
  have hne' : x.1 ≠ y.1 := hne
  have hvert := ((planarGrid_adj n x y).mp e.down).resolve_left fun h ↦ hne' h.1
  obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hky : k ≤ y.1 := by simpa [gridSink_fst] using arrowWalk_planarGrid_row_le p₂
  have hkx : k < x.1 := Fin.lt_def.mpr (by dsimp only at *; omega)
  have hle := arrowWalk_planarGrid_col_le_of_row_lt hkx (((ArrowWalk.nil x).cons e).comp p₂)
  dsimp only; omega

private lemma mem_vertices_comp_iff {n : ℕ} {u v w x : Fin (n + 1) × Fin (n + 2)}
    (p₁ : ArrowWalk (planarGrid n).AdjHom u v) (p₂ : ArrowWalk (planarGrid n).AdjHom v w) :
    x ∈ (p₁.comp p₂).vertices ↔ x ∈ p₁.vertices ∨ x ∈ p₂.vertices := by
  refine ⟨fun hx ↦ ?_,
    fun hx ↦ hx.elim (mem_vertices_comp_left p₁ p₂) (mem_vertices_comp_right p₁ p₂)⟩
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  rw [ArrowWalk.vertices_comp, List.mem_append] at hx
  rcases hx with hx | hx
  · left
    have hdl : p₁.vertices.dropLast ++ [v] = p₁.vertices :=
      _root_.Quiver.Path.dropLast_append_end_eq p₁
    exact hdl ▸ List.mem_append.mpr (Or.inl hx)
  · exact Or.inr hx

private lemma mem_arrows_row_eq {n : ℕ} {r : Fin (n + 1)} {c₁ c₂ : Fin (n + 2)}
    (p : ArrowWalk (planarGrid n).AdjHom (r, c₁) (r, c₂))
    {a : Σ x y, (planarGrid n).AdjHom x y} (ha : a ∈ p.arrows) : a.1.1 = a.2.1.1 := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  rcases a with ⟨x, y, e⟩
  obtain ⟨p₁, p₂, hp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hx := mem_vertices_arrowWalk_planarGrid_bounds (p := p) (w := x)
    (hp ▸ mem_vertices_comp_right p₁ (((ArrowWalk.nil x).cons e).comp p₂)
      (mem_vertices_comp_left ((ArrowWalk.nil x).cons e) p₂ (by simp)))
  have hy := mem_vertices_arrowWalk_planarGrid_bounds (p := p) (w := y)
    (hp ▸ mem_vertices_comp_right p₁ (((ArrowWalk.nil x).cons e).comp p₂)
      (mem_vertices_comp_right ((ArrowWalk.nil x).cons e) p₂
        (_root_.Quiver.Path.start_mem_vertices p₂)))
  exact le_antisymm (hx.2.1.trans hy.1) (hy.2.1.trans hx.1)

private lemma mem_arrows_col_eq {n : ℕ} {j : Fin n} {r₁ r₂ : Fin (n + 1)}
    (p : ArrowWalk (planarGrid n).AdjHom (r₁, ⟨j.1 + 1, by omega⟩) (r₂, ⟨j.1 + 1, by omega⟩))
    {a : Σ x y, (planarGrid n).AdjHom x y} (ha : a ∈ p.arrows) :
    ∃ i : Fin n, r₂.1 ≤ i.1 ∧ i.1 < r₁.1 ∧
      a.1 = (i.succ, ⟨j.1 + 1, by omega⟩) ∧ a.2.1 = (i.castSucc, ⟨j.1 + 1, by omega⟩) := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  rcases a with ⟨x, y, e⟩
  obtain ⟨p₁, p₂, hp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  have hx := mem_vertices_arrowWalk_planarGrid_bounds (p := p) (w := x)
    (hp ▸ mem_vertices_comp_right p₁ (((ArrowWalk.nil x).cons e).comp p₂)
      (mem_vertices_comp_left ((ArrowWalk.nil x).cons e) p₂ (by simp)))
  have hy := mem_vertices_arrowWalk_planarGrid_bounds (p := p) (w := y)
    (hp ▸ mem_vertices_comp_right p₁ (((ArrowWalk.nil x).cons e).comp p₂)
      (mem_vertices_comp_right ((ArrowWalk.nil x).cons e) p₂
        (_root_.Quiver.Path.start_mem_vertices p₂)))
  dsimp only at hx hy
  have hx2 : x.2 = ⟨j.1 + 1, by omega⟩ := le_antisymm hx.2.2.2 hx.2.2.1
  have hy2 : y.2 = ⟨j.1 + 1, by omega⟩ := le_antisymm hy.2.2.2 hy.2.2.1
  have hvert := ((planarGrid_adj n x y).mp e.down).resolve_left fun h ↦ by
    have : x.2.1 = y.2.1 := by rw [hx2, hy2]
    omega
  have hr₂ : r₂.1 ≤ y.1.1 := hy.1
  have hr₁ : x.1.1 ≤ r₁.1 := hx.2.1
  refine ⟨⟨y.1.1, by have := x.1.isLt; omega⟩, hr₂, by dsimp only; omega, ?_, ?_⟩
  · exact Prod.ext (Fin.ext (by simp [hvert.1])) hx2
  · exact Prod.ext (Fin.ext (by simp)) hy2

/-- Horizontal segment walk along row `r` from `c₁` to `c₂` (`c₁ ≤ c₂`). -/
def horizWalk (n : ℕ) (r : Fin (n + 1)) :
    ∀ (d : ℕ) (c₁ c₂ : Fin (n + 2)), c₁ ≤ c₂ → c₂.1 - c₁.1 = d →
      ArrowWalk (planarGrid n).AdjHom (r, c₁) (r, c₂)
  | 0, c₁, c₂, h, _ => by
    have : c₁.1 ≤ c₂.1 := h
    obtain rfl : c₁ = c₂ := Fin.ext (by omega)
    exact .nil _
  | d + 1, c₁, c₂, h, _ =>
    let c' : Fin (n + 2) := ⟨c₂.1 - 1, by omega⟩
    have hc : c₁.1 ≤ c₂.1 := h
    (horizWalk n r d c₁ c' (Fin.le_def.mpr (by simp [c']; omega)) (by simp [c']; omega)).cons
      ⟨Or.inl ⟨rfl, by simp [c']; omega⟩⟩

/-- Vertical segment walk along column `j + 1` from `r₁` down to `r₂` (`j ≤ r₂ ≤ r₁`). -/
def vertWalk (n : ℕ) (j : Fin n) :
    ∀ (d : ℕ) (r₁ r₂ : Fin (n + 1)), j.1 ≤ r₂.1 → r₂.1 ≤ r₁.1 → r₁.1 - r₂.1 = d →
      ArrowWalk (planarGrid n).AdjHom (r₁, ⟨j.1 + 1, by omega⟩) (r₂, ⟨j.1 + 1, by omega⟩)
  | 0, r₁, r₂, _, _, _ => by obtain rfl : r₁ = r₂ := Fin.ext (by omega); exact .nil _
  | d + 1, r₁, r₂, _, _, _ =>
    let r' : Fin (n + 1) := ⟨r₂.1 + 1, by have := r₁.isLt; omega⟩
    (vertWalk n j d r₁ r' (by simp [r']; omega) (by simp [r']; omega)
      (by simp [r']; omega)).cons
      ⟨Or.inr ⟨by simp [r'], rfl, Nat.succ_pos _, by dsimp only [r']; omega⟩⟩

/-- Canonical single-turn walk from `gridSource n m` to `gridSink n k` (`k < m`) turning
vertically at column `j : Fin n` (`j.1 ≤ k.1`). -/
def singleTurnWalk {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m) {j : Fin n} (hjk : j.1 ≤ k.1) :
    ArrowWalk (planarGrid n).AdjHom (gridSource n m) (gridSink n k) :=
  ((horizWalk n m (j.1 + 1) 0 ⟨j.1 + 1, by omega⟩ (Fin.zero_le _) (by simp)).comp
    (vertWalk n j (m.1 - k.1) m k hjk hkm.le rfl)).comp
    (horizWalk n k (n + 1 - (j.1 + 1)) ⟨j.1 + 1, by omega⟩ (Fin.last (n + 1))
      (Fin.le_last _) (by simp))

/-- Exact vertex characterization of `Papers.arxiv_2208_12375.singleTurnWalk`. -/
theorem mem_vertices_singleTurnWalk {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m) {j : Fin n}
    (hjk : j.1 ≤ k.1) {w : Fin (n + 1) × Fin (n + 2)} :
    w ∈ (singleTurnWalk hkm hjk).vertices ↔
      (w.1 = m ∧ w.2.1 ≤ j.1 + 1) ∨
      (w.2.1 = j.1 + 1 ∧ k ≤ w.1 ∧ w.1 ≤ m) ∨
      (w.1 = k ∧ j.1 + 1 ≤ w.2.1) := by
  let p₁ := horizWalk n m (j.1 + 1) 0 ⟨j.1 + 1, by omega⟩ (Fin.zero_le _) (by simp)
  let p₂ := vertWalk n j (m.1 - k.1) m k hjk hkm.le rfl
  let p₃ := horizWalk n k (n + 1 - (j.1 + 1)) ⟨j.1 + 1, by omega⟩ (Fin.last (n + 1))
    (Fin.le_last _) (by simp)
  have hraw : (singleTurnWalk hkm hjk).vertices = ((p₁.comp p₂).comp p₃).vertices := rfl
  rw [hraw, mem_vertices_comp_iff, mem_vertices_comp_iff]
  constructor
  · rintro ((hw | hw) | hw)
    · have hb := mem_vertices_arrowWalk_planarGrid_bounds hw
      exact Or.inl ⟨le_antisymm hb.2.1 hb.1, hb.2.2.2⟩
    · have hb := mem_vertices_arrowWalk_planarGrid_bounds hw
      exact Or.inr (Or.inl ⟨le_antisymm hb.2.2.2 hb.2.2.1, hb.1, hb.2.1⟩)
    · have hb := mem_vertices_arrowWalk_planarGrid_bounds hw
      exact Or.inr (Or.inr ⟨le_antisymm hb.2.1 hb.1, hb.2.2.1⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · left; left
      exact (Prod.ext h1.symm rfl : (m, w.2) = w) ▸
        mem_vertices_horizontal_segment p₁ rfl (Fin.zero_le w.2) (Fin.le_def.mpr h2)
    · left; right
      exact (Prod.ext rfl (Fin.ext h1.symm) : (w.1, ⟨j.1 + 1, by omega⟩) = w) ▸
        mem_vertices_vertical_segment p₂ rfl h2 h3
    · right
      exact (Prod.ext h1.symm rfl : (k, w.2) = w) ▸
        mem_vertices_horizontal_segment p₃ rfl (Fin.le_def.mpr h2) (Fin.le_last _)

/-- Every arrow in `singleTurnWalk hkm hjk` is either horizontal (weight `1`) or a vertical
edge `(i, j)` with `k.1 ≤ i.1 < m.1` (weight `A i j`). -/
theorem gridWeights_mem_arrows_singleTurnWalk {n : ℕ} {R : Type*} [One R]
    (A : Matrix (Fin n) (Fin n) R) {m k : Fin (n + 1)} (hkm : k < m) {j : Fin n}
    (hjk : j.1 ≤ k.1) {a : Σ x y, (planarGrid n).AdjHom x y}
    (ha : a ∈ (singleTurnWalk hkm hjk).arrows) :
    (a.1.1 = a.2.1.1 ∧ gridWeights A a.1 a.2.1 a.2.2 = 1) ∨
    (∃ i : Fin n, k.1 ≤ i.1 ∧ i.1 < m.1 ∧
      a.1 = (i.succ, ⟨j.1 + 1, by omega⟩) ∧
      a.2.1 = (i.castSucc, ⟨j.1 + 1, by omega⟩) ∧
      gridWeights A a.1 a.2.1 a.2.2 = A i j) := by
  let p₁ := horizWalk n m (j.1 + 1) 0 ⟨j.1 + 1, by omega⟩ (Fin.zero_le _) (by simp)
  let p₂ := vertWalk n j (m.1 - k.1) m k hjk hkm.le rfl
  let p₃ := horizWalk n k (n + 1 - (j.1 + 1)) ⟨j.1 + 1, by omega⟩ (Fin.last (n + 1))
    (Fin.le_last _) (by simp)
  have hraw : (singleTurnWalk hkm hjk).arrows = ((p₁.comp p₂).comp p₃).arrows := rfl
  rw [hraw, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, List.mem_append, List.mem_append] at ha
  rcases ha with (h | h) | h
  · have hrow := mem_arrows_row_eq _ h
    exact Or.inl ⟨hrow, gridWeights_horiz A hrow a.2.2⟩
  · obtain ⟨i, hi1, hi2, hax, hay⟩ := mem_arrows_col_eq _ h
    refine Or.inr ⟨i, hi1, hi2, hax, hay, ?_⟩
    rcases a with ⟨x, y, e⟩
    dsimp only at hax hay
    subst hax; subst hay
    exact gridWeights_vert A e
  · have hrow := mem_arrows_row_eq _ h
    exact Or.inl ⟨hrow, gridWeights_horiz A hrow a.2.2⟩

/-- The `firstVerticalTurn` of `singleTurnWalk hkm hjk` equals `j`. -/
@[simp]
theorem firstVerticalTurn_singleTurnWalk {n : ℕ} {m k : Fin (n + 1)} (hkm : k < m)
    {j : Fin n} (hjk : j.1 ≤ k.1) :
    firstVerticalTurn hkm (singleTurnWalk hkm hjk) = j := by
  obtain ⟨e, he⟩ := firstVerticalTurn_mem_arrows hkm (singleTurnWalk hkm hjk)
  rcases gridWeights_mem_arrows_singleTurnWalk (0 : Matrix (Fin n) (Fin n) ℕ) hkm hjk he with
    ⟨hrow, _⟩ | ⟨i, _, _, hax, _, _⟩
  · exfalso
    have hval := congrArg Fin.val hrow
    dsimp only at hval
    have : k.1 < m.1 := hkm
    omega
  · have hcol := congrArg (fun w ↦ w.2.1) hax
    dsimp only at hcol; exact Fin.ext (by omega)

/-- Two `singleTurnWalk`s with strictly increasing sources, sinks, and turn columns are
vertex-disjoint. -/
theorem areVertexDisjoint_singleTurnWalk {n : ℕ} {m₁ m₂ k₁ k₂ : Fin (n + 1)}
    (hkm₁ : k₁ < m₁) (hkm₂ : k₂ < m₂) {j₁ j₂ : Fin n} (hjk₁ : j₁.1 ≤ k₁.1) (hjk₂ : j₂.1 ≤ k₂.1)
    (hm : m₁ < m₂) (hk : k₁ < k₂) (hj : j₁ < j₂) :
    TauCeti.AreVertexDisjoint (singleTurnWalk hkm₁ hjk₁) (singleTurnWalk hkm₂ hjk₂) := by
  rw [TauCeti.areVertexDisjoint_iff]
  intro w hw₁ hw₂
  rw [mem_vertices_singleTurnWalk] at hw₁ hw₂
  have hm' : m₁.1 < m₂.1 := hm; have hk' : k₁.1 < k₂.1 := hk; have hj' : j₁.1 < j₂.1 := hj
  have h1 : k₁.1 < m₁.1 := hkm₁; have h2 : k₂.1 < m₂.1 := hkm₂
  rcases hw₁ with ⟨h11, h12⟩ | ⟨h11, h12, h13⟩ | ⟨h11, h12⟩
  · rcases hw₂ with ⟨h21, h22⟩ | ⟨h21, h22, h23⟩ | ⟨h21, h22⟩
    · omega
    · have := Fin.le_def.mp h22; omega
    · omega
  · have := Fin.le_def.mp h12; have := Fin.le_def.mp h13
    rcases hw₂ with ⟨h21, h22⟩ | ⟨h21, h22, h23⟩ | ⟨h21, h22⟩ <;> omega
  · rcases hw₂ with ⟨h21, h22⟩ | ⟨h21, h22, h23⟩ | ⟨h21, h22⟩
    · omega
    · have := Fin.le_def.mp h22; omega
    · omega

end PlanarCrossingAndLindstrom

end Papers.arxiv_2208_12375
