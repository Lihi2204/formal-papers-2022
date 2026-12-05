module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwanath R. Singireddy, Manjanna Basappa,
   "Max-Min $k$-Dispersion on a Convex Polygon", arXiv:2205.02021,
   https://arxiv.org/abs/2205.02021. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Geometry.Polygon.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Max-Min $k$-Dispersion on a Convex Polygon

This module defines the canonical planar convex-polygon and disk-packing objects for
Vishwanath R. Singireddy and Manjanna Basappa, *"Max-Min $k$-Dispersion on a Convex Polygon"*
(`arXiv:2205.02021`), built directly on Mathlib's `EuclideanSpace ℝ (Fin 2)` and
`Polygon (EuclideanSpace ℝ (Fin 2)) n`.

## Main definitions

* `Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `cross2`: the 2D signed cross product `(a - o) × (b - o)`.
* `IsCyclicOrder`: strict clockwise cyclic order on three indices of `Fin n`.
* `IsStrictlyConvexCW`: a strictly convex polygon of `n ≥ 3` vertices in clockwise order.
* `IsDiskPacking`, `Decision`: feasibility of packing `k` congruent non-overlapping disks of
  radius `r` at vertices of a polygon.
* `minPairDist`, `rMax`: the minimum pairwise distance `δ(Δ)` of an inscribed vertex subset and
  the optimal packing radius `r_max`.
* `edgeChordPairs`, `distSet`: the set `C` of edges and chords (of size `n(n - 2)`) and the set
  `C'` of distinct pairwise vertex distances.

## Main results

* `IsStrictlyConvexCW.injective`: vertices of a strictly convex CW polygon are pairwise distinct.
* `IsStrictlyConvexCW.convexIndependent`: vertices of a strictly convex CW polygon are in convex
  position (`ConvexIndependent ℝ P.vertices`).
* `convex_quad_barycentric_eq`: the crossing-diagonal barycentric identity for any four cyclically
  ordered vertices, implying `IsStrictlyConvexCW.linear_no_alternation` (unimodality of linear
  functionals).
* `decision_iff_le_rMax`: `Decision P k r ↔ 0 ≤ r ∧ r ≤ rMax P k` for `2 ≤ k ≤ n`.
* `unitSquarePolygon_isStrictlyConvexCW`: non-degenerate witness on a strictly convex square.
-/

public section

namespace Papers.arxiv_2205_02021

/-- The Euclidean plane `ℝ²` equipped with its standard Euclidean norm and distance. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `Plane`. -/
@[expose] def mkPt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

/-- Squared Euclidean distance formula in coordinates on `Plane`. -/
theorem dist_sq_eq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Euclidean distance formula in coordinates on `Plane`. -/
theorem dist_eq_sqrt (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]

/-- Euclidean distance between two points constructed with `mkPt`. -/
theorem dist_mkPt (x1 y1 x2 y2 : ℝ) :
    dist (mkPt x1 y1) (mkPt x2 y2) = Real.sqrt ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
  rw [dist_eq_sqrt, mkPt_zero, mkPt_zero, mkPt_one, mkPt_one]

/-- The 2D signed cross product `(a - o) × (b - o)` in `Plane`. -/
@[expose] def cross2 (o a b : Plane) : ℝ :=
  (a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)

/-- Coordinate expansion of `cross2`. -/
theorem cross2_coords (o a b : Plane) :
    cross2 o a b = (a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0) := rfl

/-- Coordinate formula for `cross2` on points constructed with `mkPt`. -/
theorem cross2_mkPt (x0 y0 x1 y1 x2 y2 : ℝ) :
    cross2 (mkPt x0 y0) (mkPt x1 y1) (mkPt x2 y2) =
      (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) := by
  simp only [cross2_coords, mkPt_zero, mkPt_one]

theorem cross2_cyclic (a b c : Plane) : cross2 a b c = cross2 b c a := by
  unfold cross2; ring

theorem cross2_swap_right (o a b : Plane) : cross2 o a b = -cross2 o b a := by
  unfold cross2; ring

theorem cross2_self_left (o b : Plane) : cross2 o o b = 0 := by
  unfold cross2; ring

theorem cross2_self_right (o a : Plane) : cross2 o a o = 0 := by
  unfold cross2; ring

theorem cross2_self_mid (o a : Plane) : cross2 o a a = 0 := by
  unfold cross2; ring

/-- Strict cyclic order `(i, j, l)` in `Fin n` (clockwise around `{0, ..., n - 1}`). -/
@[expose] def IsCyclicOrder {n : ℕ} (i j l : Fin n) : Prop :=
  (i < j ∧ j < l) ∨ (j < l ∧ l < i) ∨ (l < i ∧ i < j)

/-- Characterization of `IsCyclicOrder` in terms of `Nat` vertex indices. -/
theorem isCyclicOrder_iff_val {n : ℕ} {i j l : Fin n} :
    IsCyclicOrder i j l ↔
      (i.val < j.val ∧ j.val < l.val) ∨
      (j.val < l.val ∧ l.val < i.val) ∨
      (l.val < i.val ∧ i.val < j.val) := by
  simp only [IsCyclicOrder, Fin.lt_def]

theorem IsCyclicOrder.rotate {n : ℕ} {i j l : Fin n} (h : IsCyclicOrder i j l) :
    IsCyclicOrder j l i := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem IsCyclicOrder.ne_left {n : ℕ} {i j l : Fin n} (h : IsCyclicOrder i j l) : i ≠ j := by
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
  · exact ne_of_lt h1
  · exact ne_of_gt (lt_trans h1 h2)
  · exact ne_of_lt h2

theorem IsCyclicOrder.ne_mid {n : ℕ} {i j l : Fin n} (h : IsCyclicOrder i j l) : j ≠ l :=
  h.rotate.ne_left

theorem IsCyclicOrder.ne_right {n : ℕ} {i j l : Fin n} (h : IsCyclicOrder i j l) : l ≠ i :=
  h.rotate.rotate.ne_left

/-- Any three pairwise distinct indices of `Fin n` satisfy either `IsCyclicOrder i j l` or
`IsCyclicOrder i l j`. -/
theorem isCyclicOrder_or_swap {n : ℕ} {i j l : Fin n}
    (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) :
    IsCyclicOrder i j l ∨ IsCyclicOrder i l j := by
  have h1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have h2 : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
  have h3 : (l : ℕ) ≠ i := fun h => hli (Fin.ext h)
  unfold IsCyclicOrder
  simp only [Fin.lt_def]
  omega

/-- A polygon `P` with `n` vertices in `Plane` is strictly convex in clockwise order when `3 ≤ n`
and every strictly cyclically ordered triple `(i, j, l)` makes a strict right turn
(`cross2 (P i) (P j) (P l) < 0`). -/
@[expose] def IsStrictlyConvexCW {n : ℕ} (P : Polygon Plane n) : Prop :=
  3 ≤ n ∧ ∀ i j l : Fin n, IsCyclicOrder i j l → cross2 (P i) (P j) (P l) < 0

/-- Vertices of a strictly convex clockwise polygon are pairwise distinct. -/
theorem IsStrictlyConvexCW.injective {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) : Function.Injective P.vertices := by
  intro i j hij
  by_contra hne
  have h3 : 3 ≤ n := hP.1
  have hex : ∃ l : Fin n, l ≠ i ∧ l ≠ j := by
    have hcard : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact ⟨l, hl.1, hl.2⟩
  obtain ⟨l, hli, hlj⟩ := hex
  rcases isCyclicOrder_or_swap hne (Ne.symm hlj) hli with hc | hc
  · have hlt := hP.2 i j l hc
    change cross2 (P.vertices i) (P.vertices j) (P.vertices l) < 0 at hlt
    rw [hij, cross2_self_left] at hlt
    exact lt_irrefl 0 hlt
  · have hlt := hP.2 i l j hc
    change cross2 (P.vertices i) (P.vertices l) (P.vertices j) < 0 at hlt
    rw [hij, cross2_self_right] at hlt
    exact lt_irrefl 0 hlt

/-- Every strictly convex clockwise polygon has vertices in convex position
(`ConvexIndependent ℝ P.vertices`). -/
theorem IsStrictlyConvexCW.convexIndependent {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) : ConvexIndependent ℝ P.vertices := by
  have : NeZero n := ⟨by have := hP.1; omega⟩
  rw [convexIndependent_iff_finset]
  intro s i hmem
  rw [Finset.convexHull_eq] at hmem
  obtain ⟨w, hw0, hw1, hcomb⟩ := hmem
  -- Pull back weights from `s.image P.vertices` to `s` via injectivity of `P.vertices`.
  set wf : Fin n → ℝ := fun j => w (P.vertices j)
  have hwf0 : ∀ j ∈ s, 0 ≤ wf j := fun j hj => by
    apply hw0
    convert Finset.mem_image_of_mem P.vertices hj
  have hwf1 : ∑ j ∈ s, wf j = 1 := by
    rw [← hw1]
    convert (Finset.sum_image (f := w) (g := P.vertices)
      (fun a _ b _ h => hP.injective h)).symm
  have hcm : s.centerMass wf P.vertices = P.vertices i := by
    simp only [Finset.centerMass, hwf1, inv_one, one_smul]
    simp only [Finset.centerMass, hw1, inv_one, one_smul, id_eq] at hcomb
    rw [← hcomb]
    convert (Finset.sum_image (f := fun x => w x • x) (g := P.vertices)
      (fun a _ b _ h => hP.injective h)).symm
  set i1 : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := hP.1; omega)⟩
  have hi1_ne : i1 ≠ i := by
    intro heq
    have hval : (i.val + 1) % n = i.val := congrArg Fin.val heq
    have hi := i.isLt
    have h3 := hP.1
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hphi_neg : ∀ j : Fin n, j ≠ i → j ≠ i1 → cross2 (P i) (P i1) (P j) < 0 := by
    intro j hji hji1
    have hc : IsCyclicOrder i i1 j := by
      unfold IsCyclicOrder
      have hi1_val : i1.val = (i.val + 1) % n := rfl
      by_cases hlast : i.val + 1 = n
      · have hi10 : i1.val = 0 := by rw [hi1_val, hlast, Nat.mod_self]
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hji1 (Fin.ext (h0.trans hi10.symm)))
        have hjlt : j.val < i.val := by
          have := j.isLt
          have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          omega
        exact Or.inr (Or.inl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr hjlt⟩)
      · have hi1_eq : i1.val = i.val + 1 := by
          rw [hi1_val, Nat.mod_eq_of_lt (by omega)]
        have hi_lt_i1 : i < i1 := Fin.lt_def.mpr (by omega)
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact Or.inr (Or.inr ⟨hlt, hi_lt_i1⟩)
        · have hj_ne : j.val ≠ i.val + 1 := fun h => hji1 (Fin.ext (h.trans hi1_eq.symm))
          have hi1_lt_j : i1 < j := Fin.lt_def.mpr (by have : i.val < j.val := hgt; omega)
          exact Or.inl ⟨hi_lt_i1, hi1_lt_j⟩
    exact hP.2 i i1 j hc
  have hsum_zero : ∑ j ∈ s, wf j * cross2 (P i) (P i1) (P j) = 0 := by
    have h0 : (s.centerMass wf P.vertices) 0 = P i 0 := congrArg (fun x : Plane => x 0) hcm
    have h1 : (s.centerMass wf P.vertices) 1 = P i 1 := congrArg (fun x : Plane => x 1) hcm
    simp only [Finset.centerMass, hwf1, inv_one, one_smul] at h0 h1
    have hcoord : ∀ (t : Finset (Fin n)) (k : Fin 2),
        (∑ j ∈ t, wf j • P.vertices j) k = ∑ j ∈ t, wf j * P j k := by
      intro t k
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
    rw [hcoord s 0] at h0
    rw [hcoord s 1] at h1
    have hlin : ∑ j ∈ s, wf j * cross2 (P i) (P i1) (P j) =
        (P i1 0 - P i 0) * ((∑ j ∈ s, wf j * P j 1) - (∑ j ∈ s, wf j) * P i 1) -
        (P i1 1 - P i 1) * ((∑ j ∈ s, wf j * P j 0) - (∑ j ∈ s, wf j) * P i 0) := by
      simp only [cross2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hlin, hwf1, one_mul, one_mul]
    have hx0 : ∑ j ∈ s, wf j * P j 0 = P i 0 := h0
    have hx1 : ∑ j ∈ s, wf j * P j 1 = P i 1 := h1
    rw [hx0, hx1]; ring
  have hterm_le : ∀ j ∈ s, wf j * cross2 (P i) (P i1) (P j) ≤ 0 := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [cross2_self_right, mul_zero]
    · by_cases hji1 : j = i1
      · subst hji1; rw [cross2_self_mid, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (hwf0 j hj) (le_of_lt (hphi_neg j hji hji1))
  have hterm_zero : ∀ j ∈ s, wf j * cross2 (P i) (P i1) (P j) = 0 := by
    intro j hj
    by_contra hne
    have hlt : wf j * cross2 (P i) (P i1) (P j) < 0 := lt_of_le_of_ne (hterm_le j hj) hne
    have hsum_lt : ∑ x ∈ s, wf x * cross2 (P i) (P i1) (P x) < 0 := by
      calc ∑ x ∈ s, wf x * cross2 (P i) (P i1) (P x)
          < ∑ _x ∈ s, (0 : ℝ) := Finset.sum_lt_sum hterm_le ⟨j, hj, hlt⟩
        _ = 0 := by simp
    linarith
  have hw_other : ∀ j ∈ s, j ≠ i → j ≠ i1 → wf j = 0 := by
    intro j hj hji hji1
    rcases mul_eq_zero.mp (hterm_zero j hj) with h | h
    · exact h
    · exact absurd h (ne_of_lt (hphi_neg j hji hji1))
  by_contra hi_not_mem
  have hw_i1_eq : ∀ j ∈ s, j ≠ i1 → wf j = 0 := by
    intro j hj hji1
    exact hw_other j hj (fun h => hi_not_mem (h ▸ hj)) hji1
  have hi1_mem : i1 ∈ s := by
    by_contra hi1_not
    have hsum0 : ∑ j ∈ s, wf j = 0 :=
      Finset.sum_eq_zero fun j hj => hw_i1_eq j hj (fun h => hi1_not (h ▸ hj))
    linarith
  have hw_i1_one : wf i1 = 1 := by
    rw [← hwf1, Finset.sum_eq_single i1]
    · intro j hj hne; exact hw_i1_eq j hj hne
    · intro h; exact absurd hi1_mem h
  simp only [Finset.centerMass, hwf1, inv_one, one_smul] at hcm
  rw [Finset.sum_eq_single i1] at hcm
  · rw [hw_i1_one, one_smul] at hcm
    exact hi1_ne (hP.injective hcm)
  · intro j hj hne; rw [hw_i1_eq j hj hne, zero_smul]
  · intro h; exact absurd hi1_mem h

/-- Crossing-diagonal barycentric identity in `ℝ²`: for any four points `a, b, c, d`, the signed
triangle areas satisfy `s₁ + s₂ = t₁ + t₂` and `s₁ • a + s₂ • c = t₂ • b + t₁ • d`. -/
theorem convex_quad_barycentric_eq (a b c d : Plane) :
    (-cross2 b c d) + (-cross2 d a b) = (-cross2 a b c) + (-cross2 c d a) ∧
    (-cross2 b c d) • a + (-cross2 d a b) • c =
      (-cross2 c d a) • b + (-cross2 a b c) • d := by
  constructor
  · unfold cross2; ring
  · ext k
    fin_cases k
    · change (-cross2 b c d) * a 0 + (-cross2 d a b) * c 0 =
        (-cross2 c d a) * b 0 + (-cross2 a b c) * d 0
      unfold cross2; ring
    · change (-cross2 b c d) * a 1 + (-cross2 d a b) * c 1 =
        (-cross2 c d a) * b 1 + (-cross2 a b c) * d 1
      unfold cross2; ring

/-- Strict cyclic order on four indices `(a, b, c, d)` of `Fin n`. -/
@[expose] def IsCyclic4 {n : ℕ} (a b c d : Fin n) : Prop :=
  IsCyclicOrder a b c ∧ IsCyclicOrder b c d ∧ IsCyclicOrder c d a ∧ IsCyclicOrder d a b

/-- Construct `IsCyclic4` from its four cyclic-triple obligations. -/
theorem isCyclic4_of_orders {n : ℕ} {a b c d : Fin n}
    (h1 : IsCyclicOrder a b c) (h2 : IsCyclicOrder b c d)
    (h3 : IsCyclicOrder c d a) (h4 : IsCyclicOrder d a b) : IsCyclic4 a b c d :=
  ⟨h1, h2, h3, h4⟩

/-- Four strictly increasing `Fin n` indices are in `IsCyclic4` order. -/
theorem isCyclic4_of_val_lt {n : ℕ} {a b c d : Fin n}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val) :
    IsCyclic4 a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [isCyclicOrder_iff_val] <;> omega

/-- Cyclic rotation of `IsCyclic4`. -/
theorem IsCyclic4.rotate {n : ℕ} {a b c d : Fin n} (h : IsCyclic4 a b c d) :
    IsCyclic4 b c d a :=
  ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩

/-- **Unimodality (No-Alternation) of Linear Functionals on Strictly Convex Polygons**:
for any linear functional `φ : Plane →ₗ[ℝ] ℝ` and any four cyclically ordered vertices
`a, b, c, d` of a strictly convex clockwise polygon, `φ` cannot simultaneously satisfy
`max (φ (P a)) (φ (P c)) < min (φ (P b)) (φ (P d))`. -/
theorem IsStrictlyConvexCW.linear_no_alternation {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) (φ : Plane →ₗ[ℝ] ℝ) {a b c d : Fin n}
    (h4 : IsCyclic4 a b c d) :
    ¬ (φ (P a) < φ (P b) ∧ φ (P c) < φ (P b) ∧ φ (P a) < φ (P d) ∧ φ (P c) < φ (P d)) := by
  intro ⟨hab, hcb, had, hcd⟩
  have hs1 : 0 < -cross2 (P b) (P c) (P d) := neg_pos.mpr (hP.2 b c d h4.2.1)
  have hs2 : 0 < -cross2 (P d) (P a) (P b) := neg_pos.mpr (hP.2 d a b h4.2.2.2)
  have ht1 : 0 < -cross2 (P a) (P b) (P c) := neg_pos.mpr (hP.2 a b c h4.1)
  have ht2 : 0 < -cross2 (P c) (P d) (P a) := neg_pos.mpr (hP.2 c d a h4.2.2.1)
  obtain ⟨hsum, hvec⟩ := convex_quad_barycentric_eq (P a) (P b) (P c) (P d)
  have hφ := congrArg φ hvec
  simp only [map_add, map_smul, smul_eq_mul] at hφ
  set M := max (φ (P a)) (φ (P c))
  set m := min (φ (P b)) (φ (P d))
  have hMm : M < m := by
    simp only [M, m, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, hcb⟩, ⟨had, hcd⟩⟩
  have hL : (-cross2 (P b) (P c) (P d)) * φ (P a) + (-cross2 (P d) (P a) (P b)) * φ (P c) ≤
      ((-cross2 (P b) (P c) (P d)) + (-cross2 (P d) (P a) (P b))) * M := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hs1.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hs2.le)
  have hR : ((-cross2 (P c) (P d) (P a)) + (-cross2 (P a) (P b) (P c))) * m ≤
      (-cross2 (P c) (P d) (P a)) * φ (P b) + (-cross2 (P a) (P b) (P c)) * φ (P d) := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ht2.le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) ht1.le)
  have hpos : 0 < (-cross2 (P b) (P c) (P d)) + (-cross2 (P d) (P a) (P b)) := add_pos hs1 hs2
  have hstrict :
      ((-cross2 (P b) (P c) (P d)) + (-cross2 (P d) (P a) (P b))) * M <
      ((-cross2 (P c) (P d) (P a)) + (-cross2 (P a) (P b) (P c))) * m := by
    have heq : (-cross2 (P b) (P c) (P d)) + (-cross2 (P d) (P a) (P b)) =
        (-cross2 (P c) (P d) (P a)) + (-cross2 (P a) (P b) (P c)) := by linarith
    rw [← heq]
    exact mul_lt_mul_of_pos_left hMm hpos
  linarith

/-- Symmetric form of linear-functional no-alternation (for minima instead of maxima). -/
theorem IsStrictlyConvexCW.linear_no_alternation_min {n : ℕ} {P : Polygon Plane n}
    (hP : IsStrictlyConvexCW P) (φ : Plane →ₗ[ℝ] ℝ) {a b c d : Fin n}
    (h4 : IsCyclic4 a b c d) :
    ¬ (φ (P b) < φ (P a) ∧ φ (P b) < φ (P c) ∧ φ (P d) < φ (P a) ∧ φ (P d) < φ (P c)) := by
  intro ⟨h1, h2, h3, h4'⟩
  exact hP.linear_no_alternation (-φ) h4 ⟨by simpa, by simpa, by simpa, by simpa⟩

/-! ### Disk packing, dispersion distance `δ(Δ)`, and optimal radius `r_max` -/

/-- A subset `S` of vertex indices of `P` forms a valid congruent disk packing of radius `r` if
`0 ≤ r` and every pair of distinct chosen vertices is at Euclidean distance at least `2 * r`. -/
@[expose] def IsDiskPacking {n : ℕ} (P : Polygon Plane n) (S : Finset (Fin n)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * r ≤ dist (P i) (P j)

theorem IsDiskPacking.mono_radius {n : ℕ} {P : Polygon Plane n} {S : Finset (Fin n)}
    {r₁ r₂ : ℝ} (h : IsDiskPacking P S r₂) (h0 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    IsDiskPacking P S r₁ :=
  ⟨h0, fun i hi j hj hne => le_trans (by linarith) (h.2 i hi j hj hne)⟩

theorem IsDiskPacking.subset {n : ℕ} {P : Polygon Plane n} {S T : Finset (Fin n)} {r : ℝ}
    (h : IsDiskPacking P T r) (hsub : S ⊆ T) : IsDiskPacking P S r :=
  ⟨h.1, fun i hi j hj hne => h.2 i (hsub hi) j (hsub hj) hne⟩

/-- The decision problem `Decision(P, k, r)` (Section 4, `main.tex:612`): is it possible to pack `k`
non-overlapping congruent disks of radius `r` centered at vertices of `P`? -/
@[expose] def Decision {n : ℕ} (P : Polygon Plane n) (k : ℕ) (r : ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ IsDiskPacking P S r

theorem Decision.mono_radius {n : ℕ} {P : Polygon Plane n} {k : ℕ} {r₁ r₂ : ℝ}
    (h : Decision P k r₂) (h0 : 0 ≤ r₁) (hle : r₁ ≤ r₂) : Decision P k r₁ := by
  obtain ⟨S, hcard, hpack⟩ := h
  exact ⟨S, hcard, hpack.mono_radius h0 hle⟩

/-- The finite set of pairwise distances among distinct vertices in `S`. -/
@[expose] noncomputable def pairDists {n : ℕ} (P : Polygon Plane n) (S : Finset (Fin n)) :
    Finset ℝ :=
  S.offDiag.image fun p => dist (P p.1) (P p.2)

theorem pairDists_nonempty {n : ℕ} (P : Polygon Plane n) {S : Finset (Fin n)}
    (hS : 2 ≤ S.card) : (pairDists P S).Nonempty := by
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact ⟨dist (P i) (P j), Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, hne⟩, rfl⟩⟩

/-- The dispersion distance `δ(Δ)` of a vertex subset `S` (`main.tex:580`): the minimum pairwise
Euclidean distance between distinct vertices of `S` (defaulting to `0` when `S.card < 2`). -/
@[expose] noncomputable def minPairDist {n : ℕ} (P : Polygon Plane n) (S : Finset (Fin n)) : ℝ :=
  if h : (pairDists P S).Nonempty then (pairDists P S).inf' h id else 0

theorem minPairDist_nonneg {n : ℕ} (P : Polygon Plane n) (S : Finset (Fin n)) :
    0 ≤ minPairDist P S := by
  unfold minPairDist
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro d hd
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
    exact dist_nonneg
  · exact le_rfl

theorem minPairDist_le_dist {n : ℕ} (P : Polygon Plane n) {S : Finset (Fin n)}
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    minPairDist P S ≤ dist (P i) (P j) := by
  have hmem : dist (P i) (P j) ∈ pairDists P S :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, hne⟩, rfl⟩
  have hne' : (pairDists P S).Nonempty := ⟨_, hmem⟩
  unfold minPairDist
  rw [dite_eq_left hne']
  exact Finset.inf'_le id hmem

theorem le_minPairDist_iff {n : ℕ} (P : Polygon Plane n) {S : Finset (Fin n)}
    (hS : 2 ≤ S.card) (d : ℝ) :
    d ≤ minPairDist P S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d ≤ dist (P i) (P j) := by
  have hne' := pairDists_nonempty P hS
  unfold minPairDist
  rw [dite_eq_left hne', Finset.le_inf'_iff]
  constructor
  · intro h i hi j hj hne
    exact h _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, hne⟩, rfl⟩)
  · intro h x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
    exact h p.1 h1 p.2 h2 hne

theorem minPairDist_mem_pairDists {n : ℕ} (P : Polygon Plane n) {S : Finset (Fin n)}
    (hS : 2 ≤ S.card) : minPairDist P S ∈ pairDists P S := by
  have hne' := pairDists_nonempty P hS
  unfold minPairDist
  rw [dite_eq_left hne']
  obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_inf' hne' id
  rw [hxeq]
  exact hx

theorem isDiskPacking_iff_le_minPairDist {n : ℕ} (P : Polygon Plane n) {S : Finset (Fin n)}
    (hS : 2 ≤ S.card) (r : ℝ) :
    IsDiskPacking P S r ↔ 0 ≤ r ∧ r ≤ minPairDist P S / 2 := by
  unfold IsDiskPacking
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm r 2, le_minPairDist_iff P hS (2 * r)]

/-- The optimal packing radius `r_max` for `k`-dispersion on `P` (`main.tex:583`): the maximum of
`δ(Δ) / 2` over all `k`-element vertex subsets `Δ` of `P` (defaulting to `0` if `k > n`). -/
@[expose] noncomputable def rMax {n : ℕ} (P : Polygon Plane n) (k : ℕ) : ℝ :=
  if h : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty then
    (Finset.univ.powersetCard k).sup' h (fun S => minPairDist P S / 2)
  else 0

theorem powersetCard_univ_nonempty {n k : ℕ} (hkn : k ≤ n) :
    (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty := by
  have hcard_le : k ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hkn
  obtain ⟨S, _, hcard⟩ := Finset.exists_subset_card_eq hcard_le
  exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩⟩

theorem rMax_nonneg {n : ℕ} (P : Polygon Plane n) (k : ℕ) : 0 ≤ rMax P k := by
  unfold rMax
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    exact le_trans (div_nonneg (minPairDist_nonneg P S) (by norm_num))
      (Finset.le_sup' (fun S => minPairDist P S / 2) hS)
  · exact le_rfl

theorem minPairDist_div_two_le_rMax {n : ℕ} (P : Polygon Plane n) {S : Finset (Fin n)} {k : ℕ}
    (hcard : S.card = k) : minPairDist P S / 2 ≤ rMax P k := by
  have hmem : S ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩
  have hne : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).Nonempty := ⟨S, hmem⟩
  unfold rMax
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun S => minPairDist P S / 2) hmem

theorem exists_optimal_subset {n k : ℕ} (P : Polygon Plane n) (hkn : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧ minPairDist P S / 2 = rMax P k := by
  have hne := powersetCard_univ_nonempty (n := n) hkn
  obtain ⟨S, hSmem, hSmax⟩ :=
    Finset.exists_mem_eq_sup' hne (fun S : Finset (Fin n) => minPairDist P S / 2)
  refine ⟨S, (Finset.mem_powersetCard.mp hSmem).2, ?_⟩
  unfold rMax
  rw [dite_eq_left hne, hSmax]

/-- Invariance of `rMax` under distance-preserving vertex maps. -/
theorem rMax_congr {n k : ℕ} {P Q : Polygon Plane n}
    (h : ∀ i j : Fin n, dist (P i) (P j) = dist (Q i) (Q j)) :
    rMax P k = rMax Q k := by
  have hmp : ∀ S : Finset (Fin n), minPairDist P S = minPairDist Q S := by
    intro S
    have hpd : pairDists P S = pairDists Q S := by
      unfold pairDists
      exact Finset.image_congr fun p _ => h p.1 p.2
    unfold minPairDist
    rw [hpd]
  unfold rMax
  simp only [hmp]

/-- Exact threshold characterization of `Decision`: for `2 ≤ k ≤ n`, `Decision P k r` holds if and
only if `0 ≤ r ≤ rMax P k`. -/
theorem decision_iff_le_rMax {n k : ℕ} (P : Polygon Plane n) (hk : 2 ≤ k) (hkn : k ≤ n) (r : ℝ) :
    Decision P k r ↔ 0 ≤ r ∧ r ≤ rMax P k := by
  constructor
  · rintro ⟨S, hcard, hpack⟩
    rw [isDiskPacking_iff_le_minPairDist P (by omega)] at hpack
    exact ⟨hpack.1, le_trans hpack.2 (minPairDist_div_two_le_rMax P hcard)⟩
  · rintro ⟨hr0, hrle⟩
    obtain ⟨S, hcard, hopt⟩ := exists_optimal_subset P hkn
    refine ⟨S, hcard, ?_⟩
    rw [isDiskPacking_iff_le_minPairDist P (by omega)]
    exact ⟨hr0, hopt ▸ hrle⟩

/-! ### Chords, edges `C`, and distinct distance set `C'` (`main.tex:592-594`) -/

/-- The set `C` of chords (counted in both orientations, `1 < |i - j| < n - 1`) and clockwise
boundary edges `(i, i + 1)` of an `n`-gon (`main.tex:592-594`), of cardinality `n(n - 2)` for
`3 ≤ n`. -/
@[expose] def edgeChordPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    (1 < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) < n - 1) ∨
    (p.2 : ℕ) = ((p.1 : ℕ) + 1) % n

/-- Membership characterization for `edgeChordPairs n`. -/
theorem mem_edgeChordPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ edgeChordPairs n ↔
      (1 < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ∧ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) < n - 1) ∨
      (p.2 : ℕ) = ((p.1 : ℕ) + 1) % n := by
  simp [edgeChordPairs]

/-- The set `C'` of distinct pairwise vertex distances arising from `C` (`main.tex:594`). -/
@[expose] noncomputable def distSet {n : ℕ} (P : Polygon Plane n) : Finset ℝ :=
  (edgeChordPairs n).image fun p => dist (P p.1) (P p.2)

/-- Membership characterization for `distSet P`. -/
theorem mem_distSet {n : ℕ} {P : Polygon Plane n} {d : ℝ} :
    d ∈ distSet P ↔ ∃ p ∈ edgeChordPairs n, dist (P p.1) (P p.2) = d := by
  simp [distSet]

/-- For `3 ≤ n`, every distinct vertex pair `(i, j)` has its Euclidean distance in `distSet P`. -/
theorem dist_mem_distSet {n : ℕ} (P : Polygon Plane n) (hn : 3 ≤ n) {i j : Fin n} (hne : i ≠ j) :
    dist (P i) (P j) ∈ distSet P := by
  unfold distSet
  by_cases h1 : (j : ℕ) = ((i : ℕ) + 1) % n
  · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩, rfl⟩
  · by_cases h2 : (i : ℕ) = ((j : ℕ) + 1) % n
    · rw [dist_comm]
      exact Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩, rfl⟩
    · refine Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩, rfl⟩
      dsimp only
      have hne_val : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
      have hi := i.isLt
      have hj := j.isLt
      have hnot_i1 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by
        intro heq; apply h1; rw [← heq, Nat.mod_eq_of_lt (by omega)]
      have hnot_j1 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by
        intro heq; apply h2; rw [← heq, Nat.mod_eq_of_lt (by omega)]
      have hnot_wrap1 : ¬ ((i : ℕ) = n - 1 ∧ (j : ℕ) = 0) := by
        rintro ⟨hi', hj'⟩; apply h1; rw [hi', hj', Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hnot_wrap2 : ¬ ((j : ℕ) = n - 1 ∧ (i : ℕ) = 0) := by
        rintro ⟨hj', hi'⟩; apply h2; rw [hj', hi', Nat.sub_add_cancel (by omega), Nat.mod_self]
      omega

/-! ### Non-degenerate concrete witnesses -/

/-- The unit square in clockwise order: `(0, 0), (0, 1), (1, 1), (1, 0)`. -/
@[expose] def unitSquarePolygon : Polygon Plane 4 :=
  ⟨![mkPt 0 0, mkPt 0 1, mkPt 1 1, mkPt 1 0]⟩

/-- The unit square is a strictly convex clockwise 4-gon. -/
theorem unitSquarePolygon_isStrictlyConvexCW : IsStrictlyConvexCW unitSquarePolygon := by
  refine ⟨by decide, fun i j l hc => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l
  all_goals
    simp only [IsCyclicOrder, Fin.lt_def] at hc
    first
    | (exfalso; omega)
    | (dsimp only [unitSquarePolygon, cross2, mkPt]; norm_num)

/-- Every distinct pair of vertices of `unitSquarePolygon` has distance `1` or `√2`. -/
theorem unitSquarePolygon_dist_eq_one_or_sqrt_two {i j : Fin 4} (hne : i ≠ j) :
    dist (unitSquarePolygon i) (unitSquarePolygon j) = 1 ∨
    dist (unitSquarePolygon i) (unitSquarePolygon j) = Real.sqrt 2 := by
  fin_cases i <;> fin_cases j
  all_goals
    first
    | (exfalso; exact hne rfl)
    | (rw [dist_eq_sqrt]; dsimp only [unitSquarePolygon, mkPt]
       first | (left; norm_num; done) | (right; norm_num))

/-- Edge distance `|v₀ v₁| = 1` on `unitSquarePolygon`. -/
theorem unitSquarePolygon_dist_zero_one :
    dist (unitSquarePolygon 0) (unitSquarePolygon 1) = 1 := by
  rw [dist_eq_sqrt]; dsimp only [unitSquarePolygon, mkPt]; norm_num

/-- Diagonal distance `|v₀ v₂| = √2` on `unitSquarePolygon`. -/
theorem unitSquarePolygon_dist_zero_two :
    dist (unitSquarePolygon 0) (unitSquarePolygon 2) = Real.sqrt 2 := by
  rw [dist_eq_sqrt]; dsimp only [unitSquarePolygon, mkPt]; norm_num

/-- A strictly convex clockwise 5-gon in general position (`(0,0), (0,2), (2,3), (4,2), (3,0)`). -/
@[expose] def convexPentagon5 : Polygon Plane 5 :=
  ⟨![mkPt 0 0, mkPt 0 2, mkPt 2 3, mkPt 4 2, mkPt 3 0]⟩

/-- `convexPentagon5` is a strictly convex clockwise 5-gon. -/
theorem convexPentagon5_isStrictlyConvexCW : IsStrictlyConvexCW convexPentagon5 := by
  refine ⟨by decide, fun i j l hc => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l
  all_goals
    simp only [IsCyclicOrder, Fin.lt_def] at hc
    first
    | (exfalso; omega)
    | (dsimp only [convexPentagon5, cross2, mkPt]; norm_num)

/-- Edge distance `|v₀ v₁| = 2` on `convexPentagon5`. -/
theorem convexPentagon5_dist_zero_one :
    dist (convexPentagon5 0) (convexPentagon5 1) = 2 := by
  rw [dist_eq_sqrt]
  simp only [convexPentagon5, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    mkPt_zero, mkPt_one]
  have h4 : (0 - 0 : ℝ) ^ 2 + (0 - 2) ^ 2 = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

/-- `convexPentagon5` admits a valid 3-disk packing of radius `1`. -/
theorem convexPentagon5_decision_three_one : Decision convexPentagon5 3 1 := by
  refine ⟨{0, 2, 4}, by decide, by norm_num, fun i hi j hj hne => ?_⟩
  fin_cases i <;> fin_cases j
  all_goals
    first
    | (exfalso; simp_all; done)
    | (change 2 * 1 ≤ dist (convexPentagon5.vertices _) (convexPentagon5.vertices _)
       rw [dist_eq_sqrt]
       dsimp only [convexPentagon5, mkPt]
       rw [Real.le_sqrt (by norm_num) (by norm_num)]
       norm_num)

/-- Joint non-vacuity witness: there exists a strictly convex clockwise 5-gon `P` with `k = 3 < 5`
and positive radius `r = 1` admitting a valid `3`-disk packing. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (P : Polygon Plane 5), IsStrictlyConvexCW P ∧ ConvexIndependent ℝ P.vertices ∧
      Decision P 3 1 ∧ 0 < rMax P 3 := by
  refine ⟨convexPentagon5, convexPentagon5_isStrictlyConvexCW,
    convexPentagon5_isStrictlyConvexCW.convexIndependent, convexPentagon5_decision_three_one, ?_⟩
  have hle := ((decision_iff_le_rMax convexPentagon5 (by decide) (by decide) 1).mp
    convexPentagon5_decision_three_one).2
  linarith

end Papers.arxiv_2205_02021
