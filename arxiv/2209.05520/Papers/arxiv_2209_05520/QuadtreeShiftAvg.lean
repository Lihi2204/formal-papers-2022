module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreePatchRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Tour 2D Shifted Dissection Patching and Shift-Averaging Bound

Combines Phases 1–4 (`QuadtreePatchPhases12`, `QuadtreePatchRun`) on shifted subdivided tours
(`QuadtreeSubdivide`) and averages over all shifts `(a, b) ∈ {0, ..., 2^h - 1}²` for an arbitrary
collection of cyclic tours simultaneously:

- `shiftedExtraCost`: explicit per-shift upper bound on the extra patching and portal-snapping cost
  whose vertical and horizontal firing schedules decouple across shifts `a` and `b`.
- `patch_shifted_multigraph`: runs Phases 1, 2, 3a, 3b, 4 on a shifted valid multigraph
  `H₀.map (shiftEdge a b)`, producing a portal-aligned, crossing-bounded Eulerian multigraph.
- `sum_shiftedExtraCost_le`: exact double-sum bound over `(a, b) ∈ {0, ..., 2^h - 1}²` via
  `count_dvd_shift`, `sum_pow_lev2_shift_le`, and `axisPatchRun_count_budget`.
- `exists_good_shift_patched_tours`: proves the existence of a single shift `(a, b)` that
  simultaneously patches all input tours with total cost at most
  `(1 + √2 * (8 / (r0 - 1) + (h + 1) / 2^k_m))` times the original total tour length.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### List-Sum and Range Algebra Helpers -/

private theorem list_sum_map_add_real {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_mul_left_real {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_mul_right_real {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_map_const_real {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ => c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring

private theorem list_sum_map_le_real {α : Type*} (l : List α) {f g : α → ℝ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    linarith

private theorem list_sum_map_swap_real {α β : Type*} (A : List α) (B : List β) (f : α → β → ℝ) :
    (A.map fun a => (B.map fun b => f a b).sum).sum =
    (B.map fun b => (A.map fun a => f a b).sum).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm; exact (list_sum_map_const_real B 0).trans (by ring)
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add_real]

private theorem list_sum_range_shift_zero {L a : ℕ} (ha : a < L) (f : ℕ → ℝ)
    (hzero : ∀ u, u < a ∨ a + L ≤ u → f u = 0) :
    ((List.range (2 * L)).map f).sum = ((List.range L).map fun u₀ => f (u₀ + a)).sum := by
  have hsplit : 2 * L = a + L + (L - a) := by omega
  have h1 : ((List.range (2 * L)).map f).sum =
      ((List.range a).map f).sum +
      (((List.range L).map (a + ·)).map f).sum +
      (((List.range (L - a)).map (a + L + ·)).map f).sum := by
    rw [hsplit, List.range_add, List.range_add, List.map_append, List.map_append,
      List.sum_append, List.sum_append]
  rw [h1]
  have hz1 : ((List.range a).map f).sum = 0 := by
    have : (List.range a).map f = (List.range a).map fun _ => (0 : ℝ) :=
      List.map_congr_left fun u hu => hzero u (Or.inl (List.mem_range.mp hu))
    rw [this, list_sum_map_const_real]; ring
  have hz3 : (((List.range (L - a)).map (a + L + ·)).map f).sum = 0 := by
    rw [List.map_map]
    have : (List.range (L - a)).map (f ∘ (a + L + ·)) =
        (List.range (L - a)).map fun _ => (0 : ℝ) :=
      List.map_congr_left fun u _ => hzero (a + L + u) (Or.inr (by omega))
    rw [this, list_sum_map_const_real]; ring
  rw [hz1, hz3, zero_add, add_zero, List.map_map]
  congr 1
  exact List.map_congr_left fun u₀ _ => by simp [Nat.add_comm]

/-! ### Bridge Count Partition and Shift Decoupling -/

/-- For a valid grid multigraph `H₀` with all cells in `{0, ..., L - 1}²`, the total `bridgeCount`
equals the sum of vertical bridge counts over `1 ≤ u < L` plus horizontal bridge counts over
`1 ≤ v < L`. -/
theorem bridgeCount_eq_vSum_add_hSum {L : ℕ} {H₀ : List (GVert × GVert)}
    (hvalid : ∀ e ∈ H₀, IsValidGridEdge L e)
    (hcells : ∀ e ∈ H₀, (e.1.cell.1 < L ∧ e.1.cell.2 < L) ∧ (e.2.cell.1 < L ∧ e.2.cell.2 < L)) :
    ((List.range L).map fun u => if 1 ≤ u then (H₀.filter (isVBridgeOn u)).length else 0).sum +
      ((List.range L).map fun v => if 1 ≤ v then (H₀.filter (isHBridgeOn v)).length else 0).sum =
      bridgeCount H₀ := by
  have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hsum_ind : ∀ (M k : ℕ), k < M →
      ((List.range M).map fun x => if x = k then 1 else 0).sum = 1 := by
    intro M k hk
    induction M with
    | zero => omega
    | succ M ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hkm : k = M
      · subst hkm
        have hz : ((List.range k).map fun x => if x = k then 1 else 0).sum = 0 := by
          have : (List.range k).map (fun x => if x = k then 1 else 0) =
              (List.range k).map fun _ => 0 :=
            List.map_congr_left fun x hx => by
              have := List.mem_range.mp hx; simp [show x ≠ k by omega]
          rw [this]; simp
        simp [hz]
      · simp only [show M ≠ k by omega, ↓reduceIte, add_zero]; exact ih (by omega)
  have hsum_zero : ∀ (M : ℕ) (f : ℕ → ℕ), (∀ x < M, f x = 0) → ((List.range M).map f).sum = 0 := by
    intro M f hf
    have : (List.range M).map f = (List.range M).map fun _ => 0 :=
      List.map_congr_left fun x hx => hf x (List.mem_range.mp hx)
    rw [this]; simp
  induction H₀ with
  | nil =>
    classical
    simp [bridgeCount_eq]
  | cons e es ih =>
    have hv_e := hvalid e List.mem_cons_self
    have hc_e := hcells e List.mem_cons_self
    have ih' := ih (fun e' he' => hvalid e' (List.mem_cons_of_mem e he'))
      (fun e' he' => hcells e' (List.mem_cons_of_mem e he'))
    have hbc_cons : bridgeCount (e :: es) =
        (if e.1.cell ≠ e.2.cell then 1 else 0) + bridgeCount es := by
      classical
      simp only [bridgeCount_eq, List.filter_cons]
      split_ifs with h1 h2 h2 <;> simp_all; omega
    rw [hbc_cons, ← ih']
    have hv_step : ((List.range L).map fun u =>
        if 1 ≤ u then ((e :: es).filter (isVBridgeOn u)).length else 0).sum =
        ((List.range L).map fun u =>
          if 1 ≤ u then (if isVBridgeOn u e = true then 1 else 0) else 0).sum +
        ((List.range L).map fun u =>
          if 1 ≤ u then (es.filter (isVBridgeOn u)).length else 0).sum := by
      rw [← hsum_add]; congr 1
      refine List.map_congr_left fun u _ => ?_
      simp only [List.filter_cons]
      split_ifs <;> simp; omega
    have hh_step : ((List.range L).map fun v =>
        if 1 ≤ v then ((e :: es).filter (isHBridgeOn v)).length else 0).sum =
        ((List.range L).map fun v =>
          if 1 ≤ v then (if isHBridgeOn v e = true then 1 else 0) else 0).sum +
        ((List.range L).map fun v =>
          if 1 ≤ v then (es.filter (isHBridgeOn v)).length else 0).sum := by
      rw [← hsum_add]; congr 1
      refine List.map_congr_left fun v _ => ?_
      simp only [List.filter_cons]
      split_ifs <;> simp; omega
    rw [hv_step, hh_step]
    rcases hv_e.2.2 with hcell | ⟨u₀, cy, y, hvb⟩ | ⟨cx, v₀, x, hhb⟩
    · have hv0 : ∀ u < L, (if 1 ≤ u then (if isVBridgeOn u e = true then 1 else 0) else 0) = 0 := by
        intro u _; split_ifs with h1 h2
        · exfalso; rcases isVBridgeAt_of_isVBridgeOn h2 with ⟨hu, heq | heq⟩ <;>
            (rw [heq] at hcell; simp [mkVBridge_eq, Prod.swap] at hcell; omega)
        · rfl
        · rfl
      have hh0 : ∀ v < L, (if 1 ≤ v then (if isHBridgeOn v e = true then 1 else 0) else 0) = 0 := by
        intro v _; split_ifs with h1 h2
        · exfalso; rcases isHBridgeAt_of_isHBridgeOn h2 with ⟨hv, heq | heq⟩ <;>
            (rw [heq] at hcell; simp [mkHBridge_eq, Prod.swap] at hcell; omega)
        · rfl
        · rfl
      rw [hsum_zero L _ hv0, hsum_zero L _ hh0]; simp [hcell]
    · have hne : e.1.cell ≠ e.2.cell := by
        rcases hvb with ⟨hu1, rfl | rfl⟩ <;> (simp [mkVBridge_eq, Prod.swap]; omega)
      have hu0_lt : u₀ < L := by
        rcases hvb with ⟨_, rfl | rfl⟩
        · simpa [mkVBridge_eq] using hc_e.2.1
        · simpa [mkVBridge_eq, Prod.swap] using hc_e.1.1
      have hv1 : ((List.range L).map fun u =>
          if 1 ≤ u then (if isVBridgeOn u e = true then 1 else 0) else 0).sum = 1 := by
        have hmap : (List.range L).map (fun u =>
            if 1 ≤ u then (if isVBridgeOn u e = true then 1 else 0) else 0) =
            (List.range L).map fun u => if u = u₀ then 1 else 0 := by
          refine List.map_congr_left fun u _ => ?_
          by_cases heq : u = u₀
          · subst heq
            have hon : isVBridgeOn u e = true := by
              classical exact decide_eq_true ⟨cy, y, hvb⟩
            simp [hvb.1, hon]
          · have hoff : isVBridgeOn u e = false := by
              classical simp only [isVBridgeOn_eq, decide_eq_false_iff_not, not_exists]
              intro cy' y' hvb'; exact heq (isVBridgeAt_unique hvb' hvb).1
            simp [heq, hoff]
        rw [hmap]; exact hsum_ind L u₀ hu0_lt
      have hh0 : ∀ v < L, (if 1 ≤ v then (if isHBridgeOn v e = true then 1 else 0) else 0) = 0 := by
        intro v _; split_ifs with h1 h2
        · exfalso
          rcases hvb with ⟨_, heq | heq⟩ <;>
            rcases isHBridgeAt_of_isHBridgeOn h2 with ⟨_, h | h⟩ <;>
            (rw [heq] at h; simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        · rfl
        · rfl
      rw [hv1, hsum_zero L _ hh0]; simp [hne]; omega
    · have hne : e.1.cell ≠ e.2.cell := by
        rcases hhb with ⟨hv1, rfl | rfl⟩ <;> (simp [mkHBridge_eq, Prod.swap]; omega)
      have hv0_lt : v₀ < L := by
        rcases hhb with ⟨_, rfl | rfl⟩
        · simpa [mkHBridge_eq] using hc_e.2.2
        · simpa [mkHBridge_eq, Prod.swap] using hc_e.1.2
      have hv0 : ∀ u < L, (if 1 ≤ u then (if isVBridgeOn u e = true then 1 else 0) else 0) = 0 := by
        intro u _; split_ifs with h1 h2
        · exfalso
          rcases isVBridgeAt_of_isVBridgeOn h2 with ⟨_, heq | heq⟩ <;>
            rcases hhb with ⟨_, h | h⟩ <;>
            (rw [heq] at h; simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        · rfl
        · rfl
      have hh1 : ((List.range L).map fun v =>
          if 1 ≤ v then (if isHBridgeOn v e = true then 1 else 0) else 0).sum = 1 := by
        have hmap : (List.range L).map (fun v =>
            if 1 ≤ v then (if isHBridgeOn v e = true then 1 else 0) else 0) =
            (List.range L).map fun v => if v = v₀ then 1 else 0 := by
          refine List.map_congr_left fun v _ => ?_
          by_cases heq : v = v₀
          · subst heq
            have hon : isHBridgeOn v e = true := by
              classical exact decide_eq_true ⟨cx, x, hhb⟩
            simp [hhb.1, hon]
          · have hoff : isHBridgeOn v e = false := by
              classical simp only [isHBridgeOn_eq, decide_eq_false_iff_not, not_exists]
              intro cx' x' hhb'; exact heq (isHBridgeAt_unique hhb' hhb).2.1
            simp [heq, hoff]
        rw [hmap]; exact hsum_ind L v₀ hv0_lt
      rw [hsum_zero L _ hv0, hh1]; simp [hne]; omega

private theorem shiftEdge_isVBridgeOn_iff {L a b u : ℕ} {e : GVert × GVert}
    (hvalid : IsValidGridEdge L e)
    (hcells : (e.1.cell.1 < L ∧ e.1.cell.2 < L) ∧ (e.2.cell.1 < L ∧ e.2.cell.2 < L)) :
    isVBridgeOn u (shiftEdge a b e) = true ↔
      (a + 1 ≤ u ∧ u < a + L ∧ isVBridgeOn (u - a) e = true) := by
  classical
  simp only [isVBridgeOn_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨cy, y, hvb⟩
    rcases hvalid.2.2 with hcell | ⟨u₀, cy₀, y₀, hv0⟩ | ⟨cx₀, v₀, x₀, hh0⟩
    · exfalso
      have hsc : (shiftEdge a b e).1.cell = (shiftEdge a b e).2.cell := by
        cases h1 : e.1 <;> cases h2 : e.2 <;>
          (simp only [h1, h2, GVert.cell_leaf, GVert.cell_port, Prod.mk.injEq] at hcell;
           simp [shiftEdge_eq, h1, h2, hcell])
      rcases hvb with ⟨hu1, heq | heq⟩ <;>
        (rw [heq] at hsc; simp [mkVBridge_eq, Prod.swap] at hsc; omega)
    · have hu_eq := (isVBridgeAt_unique hvb (shiftEdge_isVBridgeAt hv0)).1
      have hu0_lt : u₀ < L := by
        rcases hv0 with ⟨_, rfl | rfl⟩
        · simpa [mkVBridge_eq] using hcells.2.1
        · simpa [mkVBridge_eq, Prod.swap] using hcells.1.1
      have h1 := hv0.1
      refine ⟨by omega, by omega, cy₀, y₀, ?_⟩
      simpa [show u - a = u₀ by omega] using hv0
    · exfalso
      have hh' := shiftEdge_isHBridgeAt (a := a) (b := b) hh0
      rcases hvb with ⟨_, heq | heq⟩ <;> rcases hh' with ⟨_, h | h⟩ <;>
        (rw [heq] at h; simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
  · rintro ⟨hu1, _, cy₀, y₀, hv0⟩
    refine ⟨cy₀ + b, y₀ + (b : ℝ), ?_⟩
    simpa [show u - a + a = u by omega] using shiftEdge_isVBridgeAt (a := a) (b := b) hv0

private theorem shiftEdge_isHBridgeOn_iff {L a b v : ℕ} {e : GVert × GVert}
    (hvalid : IsValidGridEdge L e)
    (hcells : (e.1.cell.1 < L ∧ e.1.cell.2 < L) ∧ (e.2.cell.1 < L ∧ e.2.cell.2 < L)) :
    isHBridgeOn v (shiftEdge a b e) = true ↔
      (b + 1 ≤ v ∧ v < b + L ∧ isHBridgeOn (v - b) e = true) := by
  classical
  simp only [isHBridgeOn_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨cx, x, hhb⟩
    rcases hvalid.2.2 with hcell | ⟨u₀, cy₀, y₀, hv0⟩ | ⟨cx₀, v₀, x₀, hh0⟩
    · exfalso
      have hsc : (shiftEdge a b e).1.cell = (shiftEdge a b e).2.cell := by
        cases h1 : e.1 <;> cases h2 : e.2 <;>
          (simp only [h1, h2, GVert.cell_leaf, GVert.cell_port, Prod.mk.injEq] at hcell;
           simp [shiftEdge_eq, h1, h2, hcell])
      rcases hhb with ⟨hv1, heq | heq⟩ <;>
        (rw [heq] at hsc; simp [mkHBridge_eq, Prod.swap] at hsc; omega)
    · exfalso
      have hv' := shiftEdge_isVBridgeAt (a := a) (b := b) hv0
      rcases hv' with ⟨_, heq | heq⟩ <;> rcases hhb with ⟨_, h | h⟩ <;>
        (rw [heq] at h; simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
    · have hv_eq := (isHBridgeAt_unique hhb (shiftEdge_isHBridgeAt hh0)).2.1
      have hv0_lt : v₀ < L := by
        rcases hh0 with ⟨_, rfl | rfl⟩
        · simpa [mkHBridge_eq] using hcells.2.2
        · simpa [mkHBridge_eq, Prod.swap] using hcells.1.2
      have h1 := hh0.1
      refine ⟨by omega, by omega, cx₀, x₀, ?_⟩
      simpa [show v - b = v₀ by omega] using hh0
  · rintro ⟨hv1, _, cx₀, x₀, hh0⟩
    refine ⟨cx₀ + a, x₀ + (a : ℝ), ?_⟩
    simpa [show v - b + b = v by omega] using shiftEdge_isHBridgeAt (a := a) (b := b) hh0

private theorem shiftEdge_vBridgeCoords {L a b u : ℕ} {H₀ : List (GVert × GVert)}
    (hvalid : ∀ e ∈ H₀, IsValidGridEdge L e)
    (hcells : ∀ e ∈ H₀, (e.1.cell.1 < L ∧ e.1.cell.2 < L) ∧ (e.2.cell.1 < L ∧ e.2.cell.2 < L)) :
    (((H₀.map (shiftEdge a b)).filter (isVBridgeOn u)).map vBridgeCoord) =
      if a + 1 ≤ u ∧ u < a + L then
        ((H₀.filter (isVBridgeOn (u - a))).map vBridgeCoord).map fun p => (p.1 + b, p.2 + (b : ℝ))
      else [] := by
  induction H₀ with
  | nil => simp
  | cons e es ih =>
    have ih' := ih (fun e' he' => hvalid e' (List.mem_cons_of_mem e he'))
      (fun e' he' => hcells e' (List.mem_cons_of_mem e he'))
    have hiff := shiftEdge_isVBridgeOn_iff (a := a) (b := b) (u := u)
      (hvalid e List.mem_cons_self) (hcells e List.mem_cons_self)
    simp only [List.map_cons, List.filter_cons]
    by_cases hr : a + 1 ≤ u ∧ u < a + L
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at ih' ⊢
      by_cases he : isVBridgeOn (u - a) e = true
      · have hs : isVBridgeOn u (shiftEdge a b e) = true := hiff.mpr ⟨hr.1, hr.2, he⟩
        simp only [hs, he, ↓reduceIte, List.map_cons, ih']
        congr 1
        have hvb := isVBridgeAt_of_isVBridgeOn he
        rcases hvb with ⟨_, heq | heq⟩ <;>
          (rw [heq]; simp [shiftEdge_eq, mkVBridge_eq, Prod.swap])
      · have hs : isVBridgeOn u (shiftEdge a b e) = false := by
          cases h : isVBridgeOn u (shiftEdge a b e)
          · rfl
          · exact absurd (hiff.mp h).2.2 he
        have he' : isVBridgeOn (u - a) e = false := Bool.eq_false_iff.mpr he
        simp only [hs, he', Bool.false_eq_true, ↓reduceIte, ih']
    · simp only [hr, ↓reduceIte] at ih' ⊢
      have hs : isVBridgeOn u (shiftEdge a b e) = false := by
        cases h : isVBridgeOn u (shiftEdge a b e)
        · rfl
        · exact absurd ⟨(hiff.mp h).1, (hiff.mp h).2.1⟩ hr
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ih']

private theorem shiftEdge_hBridgeCoords {L a b v : ℕ} {H₀ : List (GVert × GVert)}
    (hvalid : ∀ e ∈ H₀, IsValidGridEdge L e)
    (hcells : ∀ e ∈ H₀, (e.1.cell.1 < L ∧ e.1.cell.2 < L) ∧ (e.2.cell.1 < L ∧ e.2.cell.2 < L)) :
    (((H₀.map (shiftEdge a b)).filter (isHBridgeOn v)).map hBridgeCoord) =
      if b + 1 ≤ v ∧ v < b + L then
        ((H₀.filter (isHBridgeOn (v - b))).map hBridgeCoord).map fun p => (p.1 + a, p.2 + (a : ℝ))
      else [] := by
  induction H₀ with
  | nil => simp
  | cons e es ih =>
    have ih' := ih (fun e' he' => hvalid e' (List.mem_cons_of_mem e he'))
      (fun e' he' => hcells e' (List.mem_cons_of_mem e he'))
    have hiff := shiftEdge_isHBridgeOn_iff (a := a) (b := b) (v := v)
      (hvalid e List.mem_cons_self) (hcells e List.mem_cons_self)
    simp only [List.map_cons, List.filter_cons]
    by_cases hr : b + 1 ≤ v ∧ v < b + L
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at ih' ⊢
      by_cases he : isHBridgeOn (v - b) e = true
      · have hs : isHBridgeOn v (shiftEdge a b e) = true := hiff.mpr ⟨hr.1, hr.2, he⟩
        simp only [hs, he, ↓reduceIte, List.map_cons, ih']
        congr 1
        have hhb := isHBridgeAt_of_isHBridgeOn he
        rcases hhb with ⟨_, heq | heq⟩ <;>
          (rw [heq]; simp [shiftEdge_eq, mkHBridge_eq, Prod.swap])
      · have hs : isHBridgeOn v (shiftEdge a b e) = false := by
          cases h : isHBridgeOn v (shiftEdge a b e)
          · rfl
          · exact absurd (hiff.mp h).2.2 he
        have he' : isHBridgeOn (v - b) e = false := Bool.eq_false_iff.mpr he
        simp only [hs, he', Bool.false_eq_true, ↓reduceIte, ih']
    · simp only [hr, ↓reduceIte] at ih' ⊢
      have hs : isHBridgeOn v (shiftEdge a b e) = false := by
        cases h : isHBridgeOn v (shiftEdge a b e)
        · rfl
        · exact absurd ⟨(hiff.mp h).1, (hiff.mp h).2.1⟩ hr
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ih']

/-! ### Explicit Decoupled Shift Cost and 4-Phase Pipeline Execution -/

/-- Explicit decoupled upper bound on the extra patching + portal-snapping cost incurred when
patching `H₀.map (shiftEdge a b)`. Vertical firing counts depend only on `b`, and horizontal firing
counts depend only on `a`. -/
@[expose] noncomputable def shiftedExtraCost (h r0 k_m : ℕ)
    (H₀ : List (GVert × GVert)) (a b : ℕ) : ℝ :=
  let vBase (u₀ : ℕ) := (H₀.filter (isVBridgeOn u₀)).map vBridgeCoord
  let hBase (v₀ : ℕ) := (H₀.filter (isHBridgeOn v₀)).map hBridgeCoord
  let vFC (u₀ : ℕ) :=
    (axisPatchRun r0 (2 ^ h) 2 ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ))) (h + 1)).2
  let hFC (v₀ : ℕ) :=
    (axisPatchRun r0 (2 ^ h) 1 ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ))) (h + 1)).2
  ((List.range (2 ^ h)).map fun u₀ => if 1 ≤ u₀ then
    ((List.range (lev2 h (u₀ + a) + 1)).map fun j =>
      4 * ((2 * 2 ^ j : ℕ) : ℝ) * (((vFC u₀).getD j 0 : ℕ) : ℝ)).sum else 0).sum +
  ((List.range (2 ^ h)).map fun v₀ => if 1 ≤ v₀ then
    ((List.range (lev2 h (v₀ + b) + 1)).map fun j =>
      4 * ((2 ^ j : ℕ) : ℝ) * (((hFC v₀).getD j 0 : ℕ) : ℝ)).sum else 0).sum +
  ((List.range (2 ^ h)).map fun u₀ => if 1 ≤ u₀ then
    ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
    else 0).sum +
  ((List.range (2 ^ h)).map fun v₀ => if 1 ≤ v₀ then
    ((hBase v₀).length : ℝ) * ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
    else 0).sum

private theorem axisPatchRun_nil (r0 L step0 d : ℕ) :
    (axisPatchRun r0 L step0 [] d).1 = [] ∧
    ∀ j, (axisPatchRun r0 L step0 [] d).2.getD j 0 = 0 := by
  have hstep : ∀ W, levelPatchStep r0 L W [] = ([], 0) := by
    intro W
    have hfold : ∀ qs : List ℕ,
        qs.foldl (fun s q => segPatchStep r0 W q s) ([], 0) = ([], 0) := by
      intro qs; induction qs with
      | nil => rfl
      | cons q qs ih =>
        simp only [List.foldl_cons]
        have hs : segPatchStep r0 W q ([], 0) = ([], 0) := segPatchStep_nil r0 W q 0
        rw [hs]; exact ih
    exact hfold (List.range (2 * L))
  induction d with
  | zero => simp
  | succ d ih =>
    rw [axisPatchRun_succ]; dsimp only
    rw [ih.1, hstep]
    refine ⟨rfl, fun j => ?_⟩
    rw [List.getD_eq_getElem?_getD]
    by_cases hj : j < (axisPatchRun r0 L step0 [] d).2.length
    · rw [List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]; exact ih.2 j
    · rw [List.getElem?_append_right (by omega)]
      rcases Nat.eq_or_lt_of_le (show (axisPatchRun r0 L step0 [] d).2.length ≤ j by omega) with
        heq | hlt
      · simp [← heq]
      · have hge : 1 ≤ j - (axisPatchRun r0 L step0 [] d).2.length := by omega
        rw [List.getElem?_eq_none (by simp; omega)]; rfl

private theorem filter_coord_length_eq {α : Type*} (l : List α) (p : α → Bool)
    (coord : α → ℕ × ℝ) (q : ℕ × ℝ → Bool) :
    (l.filter fun e => p e && q (coord e)).length =
      (((l.filter p).map coord).filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases p a
    · simp [ih]
    · simp only [Bool.true_and, ↓reduceIte, List.map_cons, List.filter_cons]
      cases q (coord a) <;> simp [ih]

/-- Runs all 4 mutually orthogonal phases (`phase1_vert_all`, `phase2_horiz_all`,
`phase3a_snap_vert`, `phase3b_snap_horiz`, `phase4_reduce_all`) on a single shifted multigraph
`H₀.map (shiftEdge a b)`. -/
theorem patch_shifted_multigraph {h r0 k_m a b : ℕ}
    (hr0 : 3 ≤ r0) [DecidableEq GVert] (ha : a < 2 ^ h) (hb : b < 2 ^ h)
    {H₀ : List (GVert × GVert)} {root₀ : GVert}
    (heven₀ : ∀ x, Even (degree H₀ x))
    (hvalid₀ : ∀ e ∈ H₀, IsValidGridEdge (2 ^ h) e)
    (hcells₀ : ∀ e ∈ H₀,
      (e.1.cell.1 < 2 ^ h ∧ e.1.cell.2 < 2 ^ h) ∧ (e.2.cell.1 < 2 ^ h ∧ e.2.cell.2 < 2 ^ h))
    (hconn₀ : ∀ e ∈ H₀, Relation.EqvGen (fun u v => (u, v) ∈ H₀) e.1 root₀) :
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
      (∀ x, Relation.EqvGen (fun u v => (u, v) ∈ H₀) x root₀ →
        Relation.EqvGen (fun u v => (u, v) ∈ H') (shiftGVert a b x) (shiftGVert a b root₀)) ∧
      (∀ e ∈ H', Relation.EqvGen (fun u v => (u, v) ∈ H') e.1 (shiftGVert a b root₀)) ∧
      (H'.map gEdgeCost).sum ≤ (H₀.map gEdgeCost).sum + shiftedExtraCost h r0 k_m H₀ a b ∧
      IsPortalAligned (2 ^ k_m) h H' ∧
      IsCrossingBounded r0 h H' := by
  set H := H₀.map (shiftEdge a b)
  set root := shiftGVert a b root₀
  have hev : ∀ x, Even (degree H x) := even_degree_shiftEdge a b heven₀
  have hval : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e := by
    intro e he; obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact shiftEdge_valid ha hb (hvalid₀ e₀ he₀) (hcells₀ e₀ he₀).1 (hcells₀ e₀ he₀).2
  have hcn : ∀ e ∈ H, Relation.EqvGen (fun u v => (u, v) ∈ H) e.1 root := by
    intro e he; obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact eqvGen_shiftEdge (hconn₀ e₀ he₀)
  have hcostH : (H.map gEdgeCost).sum = (H₀.map gEdgeCost).sum := by
    dsimp only [H]; rw [List.map_map]
    congr 1; exact List.map_congr_left fun e _ => gEdgeCost_shiftEdge a b e
  -- Phase 1
  obtain ⟨H₁, hev1, hval1, hcon1a, hcon1b, hcost1, hv1_perm, hcor1⟩ :=
    phase1_vert_all h r0 hev hval hcn
  -- Phase 2
  obtain ⟨H₂, hev2, hval2, hcon2a, hcon2b, hcost2, hh2_perm, hcor2⟩ :=
    phase2_horiz_all h r0 hev1 hval1 hcon1b
      (fun v => (H.filter (isHBridgeOn v)).map hBridgeCoord) hcor1
  -- Open-segment bounds on `H₂` (both vertical & horizontal, immune to orthogonal corners!)
  have hopenV2 : ∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
      (H₂.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
        r0 := by
    intro u hu1 hu2 j hj q hq
    rw [filter_coord_length_eq H₂ (isVBridgeOn u) vBridgeCoord (inOpenSeg (2 * 2 ^ j) q)]
    obtain ⟨cH, hcH_d, hcH_p⟩ := hcor2 u
    have hp : ((H₂.filter (isVBridgeOn u)).map vBridgeCoord).Perm
        ((axisPatchRun r0 (2 ^ h) 2 ((H.filter (isVBridgeOn u)).map vBridgeCoord)
          (lev2 h u + 1)).1 ++ cH) :=
      hcH_p.trans ((hv1_perm u hu1 hu2).symm.append_right cH)
    rw [(hp.filter _).length_eq, List.filter_append, List.length_append]
    have hc0 : (cH.filter (inOpenSeg (2 * 2 ^ j) q)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp_m
      obtain ⟨m, hm⟩ := hcH_d p hp_m
      have hdvd : 2 * 2 ^ j ∣ 2 * 2 ^ lev2 h u :=
        Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 hj)
      simp [inOpenSeg_false_of_dvd hdvd (by positivity) hm]
    rw [hc0, add_zero]
    exact (axisPatchRun_open_le hr0 (by norm_num) _ _).2 j (by omega) q hq
  have hopenH2 : ∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
      (H₂.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤
        r0 := by
    intro v hv1 hv2 j hj q hq
    rw [filter_coord_length_eq H₂ (isHBridgeOn v) hBridgeCoord (inOpenSeg (2 ^ j) q)]
    obtain ⟨cV, hcV_d, hcV_p⟩ := hh2_perm v hv1 hv2
    rw [(hcV_p.symm.filter _).length_eq, List.filter_append, List.length_append]
    have hc0 : (cV.filter (inOpenSeg (2 ^ j) q)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp_m
      obtain ⟨m, hm⟩ := hcV_d p hp_m
      simp [inOpenSeg_false_of_dvd (Nat.pow_dvd_pow 2 hj) (by positivity) hm]
    rw [hc0, add_zero]
    have hrun := (axisPatchRun_open_le (step0 := 1) hr0 (by norm_num)
      ((H.filter (isHBridgeOn v)).map hBridgeCoord) (lev2 h v + 1)).2 j (by omega) q hq
    simpa [one_mul] using hrun
  -- Phase 3a & Phase 3b
  obtain ⟨H₃, hev3, hval3, hcon3a, hcon3b, hcost3a, hportV3, hopenV3, hopenH3, hnonH3⟩ :=
    phase3a_snap_vert h k_m r0 hev2 hval2 hcon2b hopenV2 hopenH2
  obtain ⟨H₄, hev4, hval4, hcon4a, hcon4b, hcost3b, hport4, hopenV4, hopenH4⟩ :=
    phase3b_snap_horiz h k_m r0 hev3 hval3 hcon3b hportV3 hopenV3 hopenH3
  -- Phase 4
  obtain ⟨H₅, hev5, hval5, hcon5a, hcon5b, hcost4, hport5, hcb5⟩ :=
    phase4_reduce_all h (2 ^ k_m) r0 hev4 hval4 hcon4b hport4 hopenV4 hopenH4
  -- Bound the 4 cost sums against `shiftedExtraCost`
  set vBase := fun u₀ => (H₀.filter (isVBridgeOn u₀)).map vBridgeCoord
  set hBase := fun v₀ => (H₀.filter (isHBridgeOn v₀)).map hBridgeCoord
  -- (1) Phase 1 sum
  have hP1_le :
      ((List.range (2 * 2 ^ h)).map fun u => if 1 ≤ u then
        ((List.range (lev2 h u + 1)).map fun j =>
          4 * ((2 * 2 ^ j : ℕ) : ℝ) *
            (((axisPatchRun r0 (2 ^ h) 2 ((H.filter (isVBridgeOn u)).map vBridgeCoord)
              (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum =
      ((List.range (2 ^ h)).map fun u₀ => if 1 ≤ u₀ then
        ((List.range (lev2 h (u₀ + a) + 1)).map fun j =>
          4 * ((2 * 2 ^ j : ℕ) : ℝ) *
            (((axisPatchRun r0 (2 ^ h) 2 ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ)))
              (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum := by
    rw [list_sum_range_shift_zero ha]
    · congr 1
      refine List.map_congr_left fun u₀ hu₀ => ?_
      have hu₀_lt := List.mem_range.mp hu₀
      by_cases h1 : 1 ≤ u₀
      · have ha1 : 1 ≤ u₀ + a := by omega
        have hvc := shiftEdge_vBridgeCoords (a := a) (b := b) (u := u₀ + a) hvalid₀ hcells₀
        have hr : a + 1 ≤ u₀ + a ∧ u₀ + a < a + 2 ^ h := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr), Nat.add_sub_cancel] at hvc
        simp only [h1, ha1, ↓reduceIte, H, hvc, vBase]
      · have hu0 : u₀ = 0 := by omega
        subst hu0
        have hvc := shiftEdge_vBridgeCoords (a := a) (b := b) (u := 0 + a) hvalid₀ hcells₀
        have hnr : ¬ (a + 1 ≤ 0 + a ∧ 0 + a < a + 2 ^ h) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hvc
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (1 ≤ 0) by omega))]
        split_ifs
        · rw [show (H.filter (isVBridgeOn (0 + a))).map vBridgeCoord = [] from hvc]
          have hz : ∀ j ∈ List.range (lev2 h (0 + a) + 1),
              4 * ((2 * 2 ^ j : ℕ) : ℝ) *
                (((axisPatchRun r0 (2 ^ h) 2 [] (h + 1)).2.getD j 0 : ℕ) : ℝ) = 0 := by
            intro j _; rw [(axisPatchRun_nil r0 (2 ^ h) 2 (h + 1)).2 j]; simp
          rw [List.map_congr_left hz, list_sum_map_const_real]; ring
        · rfl
    · intro u hor
      have hvc := shiftEdge_vBridgeCoords (a := a) (b := b) (u := u) hvalid₀ hcells₀
      have hnr : ¬ (a + 1 ≤ u ∧ u < a + 2 ^ h) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hvc
      split_ifs
      · rw [show (H.filter (isVBridgeOn u)).map vBridgeCoord = [] from hvc]
        have hz : ∀ j ∈ List.range (lev2 h u + 1),
            4 * ((2 * 2 ^ j : ℕ) : ℝ) *
              (((axisPatchRun r0 (2 ^ h) 2 [] (h + 1)).2.getD j 0 : ℕ) : ℝ) = 0 := by
          intro j _; rw [(axisPatchRun_nil r0 (2 ^ h) 2 (h + 1)).2 j]; simp
        rw [List.map_congr_left hz, list_sum_map_const_real]; ring
      · rfl
  -- (2) Phase 2 sum
  have hP2_le :
      ((List.range (2 * 2 ^ h)).map fun v => if 1 ≤ v then
        ((List.range (lev2 h v + 1)).map fun j =>
          4 * ((2 ^ j : ℕ) : ℝ) *
            (((axisPatchRun r0 (2 ^ h) 1 ((H.filter (isHBridgeOn v)).map hBridgeCoord)
              (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum =
      ((List.range (2 ^ h)).map fun v₀ => if 1 ≤ v₀ then
        ((List.range (lev2 h (v₀ + b) + 1)).map fun j =>
          4 * ((2 ^ j : ℕ) : ℝ) *
            (((axisPatchRun r0 (2 ^ h) 1 ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ)))
              (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum := by
    rw [list_sum_range_shift_zero hb]
    · congr 1
      refine List.map_congr_left fun v₀ hv₀ => ?_
      have hv₀_lt := List.mem_range.mp hv₀
      by_cases h1 : 1 ≤ v₀
      · have hb1 : 1 ≤ v₀ + b := by omega
        have hhc := shiftEdge_hBridgeCoords (a := a) (b := b) (v := v₀ + b) hvalid₀ hcells₀
        have hr : b + 1 ≤ v₀ + b ∧ v₀ + b < b + 2 ^ h := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr), Nat.add_sub_cancel] at hhc
        simp only [h1, hb1, ↓reduceIte, H, hhc, hBase]
      · have hv0 : v₀ = 0 := by omega
        subst hv0
        have hhc := shiftEdge_hBridgeCoords (a := a) (b := b) (v := 0 + b) hvalid₀ hcells₀
        have hnr : ¬ (b + 1 ≤ 0 + b ∧ 0 + b < b + 2 ^ h) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hhc
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (1 ≤ 0) by omega))]
        split_ifs
        · rw [show (H.filter (isHBridgeOn (0 + b))).map hBridgeCoord = [] from hhc]
          have hz : ∀ j ∈ List.range (lev2 h (0 + b) + 1),
              4 * ((2 ^ j : ℕ) : ℝ) *
                (((axisPatchRun r0 (2 ^ h) 1 [] (h + 1)).2.getD j 0 : ℕ) : ℝ) = 0 := by
            intro j _; rw [(axisPatchRun_nil r0 (2 ^ h) 1 (h + 1)).2 j]; simp
          rw [List.map_congr_left hz, list_sum_map_const_real]; ring
        · rfl
    · intro v hor
      have hhc := shiftEdge_hBridgeCoords (a := a) (b := b) (v := v) hvalid₀ hcells₀
      have hnr : ¬ (b + 1 ≤ v ∧ v < b + 2 ^ h) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hhc
      split_ifs
      · rw [show (H.filter (isHBridgeOn v)).map hBridgeCoord = [] from hhc]
        have hz : ∀ j ∈ List.range (lev2 h v + 1),
            4 * ((2 ^ j : ℕ) : ℝ) *
              (((axisPatchRun r0 (2 ^ h) 1 [] (h + 1)).2.getD j 0 : ℕ) : ℝ) = 0 := by
          intro j _; rw [(axisPatchRun_nil r0 (2 ^ h) 1 (h + 1)).2 j]; simp
        rw [List.map_congr_left hz, list_sum_map_const_real]; ring
      · rfl
  -- (3) Phase 3a non-portal vertical bridge count bound
  have hnonV_le : ∀ u, 1 ≤ u → u < 2 * 2 ^ h →
      (H₂.filter fun e => isVBridgeOn u e && !(isVPortal h k_m u e)).length ≤
        ((H.filter (isVBridgeOn u)).map vBridgeCoord).length := by
    intro u hu1 hu2
    let pC : ℕ × ℝ → Bool := fun p =>
      by classical exact !(decide (∃ k : ℕ,
        p.2 = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)))
    have hfilt : (H₂.filter fun e => isVBridgeOn u e && !(isVPortal h k_m u e)).length =
        (((H₂.filter (isVBridgeOn u)).map vBridgeCoord).filter pC).length :=
      filter_coord_length_eq H₂ (isVBridgeOn u) vBridgeCoord pC
    rw [hfilt]
    obtain ⟨cH, hcH_d, hcH_p⟩ := hcor2 u
    have hp : ((H₂.filter (isVBridgeOn u)).map vBridgeCoord).Perm
        ((axisPatchRun r0 (2 ^ h) 2 ((H.filter (isVBridgeOn u)).map vBridgeCoord)
          (lev2 h u + 1)).1 ++ cH) :=
      hcH_p.trans ((hv1_perm u hu1 hu2).symm.append_right cH)
    rw [(hp.filter pC).length_eq, List.filter_append, List.length_append]
    have hc0 : (cH.filter pC).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp_m hpC
      obtain ⟨m, hm⟩ := hcH_d p hp_m
      have hex : ∃ k : ℕ, p.2 = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) := by
        refine ⟨m * (2 * 2 ^ k_m), ?_⟩; rw [hm]; push_cast; field_simp
      simp only [pC, Bool.not_eq_true', decide_eq_false_iff_not] at hpC
      exact hpC hex
    rw [hc0, add_zero]
    have hbud := axisPatchRun_count_budget hr0
      ((H.filter (isVBridgeOn u)).map vBridgeCoord) (lev2 h u + 1) (L := 2 ^ h) (step0 := 2)
    have hfl := List.length_filter_le pC
      (axisPatchRun r0 (2 ^ h) 2 ((H.filter (isVBridgeOn u)).map vBridgeCoord) (lev2 h u + 1)).1
    omega
  -- (4) Phase 3b non-portal horizontal bridge count bound
  have hnonH_le : ∀ v, 1 ≤ v → v < 2 * 2 ^ h →
      (H₃.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length ≤
        ((H.filter (isHBridgeOn v)).map hBridgeCoord).length := by
    intro v hv1 hv2
    rw [hnonH3 v]
    let pC : ℕ × ℝ → Bool := fun p =>
      by classical exact !(decide (∃ k : ℕ,
        p.2 = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))))
    have hfilt : (H₂.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length =
        (((H₂.filter (isHBridgeOn v)).map hBridgeCoord).filter pC).length :=
      filter_coord_length_eq H₂ (isHBridgeOn v) hBridgeCoord pC
    rw [hfilt]
    obtain ⟨cV, hcV_d, hcV_p⟩ := hh2_perm v hv1 hv2
    rw [(hcV_p.symm.filter pC).length_eq, List.filter_append, List.length_append]
    have hc0 : (cV.filter pC).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp_m hpC
      obtain ⟨m, hm⟩ := hcV_d p hp_m
      have hex : ∃ k : ℕ,
          p.2 = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ)) := by
        refine ⟨m * (2 * 2 ^ k_m), ?_⟩; rw [hm]; push_cast; field_simp
      simp only [pC, Bool.not_eq_true', decide_eq_false_iff_not] at hpC
      exact hpC hex
    rw [hc0, add_zero]
    have hbud := axisPatchRun_count_budget hr0
      ((H.filter (isHBridgeOn v)).map hBridgeCoord) (lev2 h v + 1) (L := 2 ^ h) (step0 := 1)
    have hfl := List.length_filter_le pC
      (axisPatchRun r0 (2 ^ h) 1 ((H.filter (isHBridgeOn v)).map hBridgeCoord) (lev2 h v + 1)).1
    omega
  have hP3a_le :
      ((List.range (2 * 2 ^ h)).map fun u => if 1 ≤ u then
        ((H₂.filter fun e => isVBridgeOn u e && !(isVPortal h k_m u e)).length : ℝ) *
          ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) else 0).sum ≤
      ((List.range (2 ^ h)).map fun u₀ => if 1 ≤ u₀ then
        ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
        else 0).sum := by
    have h1 : ((List.range (2 * 2 ^ h)).map fun u => if 1 ≤ u then
        ((H₂.filter fun e => isVBridgeOn u e && !(isVPortal h k_m u e)).length : ℝ) *
          ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) else 0).sum ≤
      ((List.range (2 * 2 ^ h)).map fun u => if 1 ≤ u then
        (((H.filter (isVBridgeOn u)).map vBridgeCoord).length : ℝ) *
          ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) else 0).sum := by
      refine list_sum_map_le_real _ fun u hu => ?_
      have hu_lt := List.mem_range.mp hu
      split_ifs with h1
      · apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hnonV_le u h1 hu_lt
      · exact le_refl 0
    refine h1.trans (le_of_eq ?_)
    rw [list_sum_range_shift_zero ha]
    · congr 1; refine List.map_congr_left fun u₀ hu₀ => ?_
      have hu₀_lt := List.mem_range.mp hu₀
      by_cases h1 : 1 ≤ u₀
      · have hvc := shiftEdge_vBridgeCoords (a := a) (b := b) (u := u₀ + a) hvalid₀ hcells₀
        have hr : a + 1 ≤ u₀ + a ∧ u₀ + a < a + 2 ^ h := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr), Nat.add_sub_cancel] at hvc
        simp only [h1, show 1 ≤ u₀ + a by omega, ↓reduceIte, H, hvc, List.length_map, vBase]
      · have hu0 : u₀ = 0 := by omega
        subst hu0
        have hvc := shiftEdge_vBridgeCoords (a := a) (b := b) (u := 0 + a) hvalid₀ hcells₀
        have hnr : ¬ (a + 1 ≤ 0 + a ∧ 0 + a < a + 2 ^ h) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hvc
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (1 ≤ 0) by omega))]
        simp only [H, hvc, List.length_nil, Nat.cast_zero, zero_mul, zero_div, ite_self]
    · intro u hor
      have hvc := shiftEdge_vBridgeCoords (a := a) (b := b) (u := u) hvalid₀ hcells₀
      have hnr : ¬ (a + 1 ≤ u ∧ u < a + 2 ^ h) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hvc
      simp only [H, hvc, List.length_nil, Nat.cast_zero, zero_mul, zero_div, ite_self]
  have hP3b_le :
      ((List.range (2 * 2 ^ h)).map fun v => if 1 ≤ v then
        ((H₃.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length : ℝ) *
          ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ)) else 0).sum ≤
      ((List.range (2 ^ h)).map fun v₀ => if 1 ≤ v₀ then
        ((hBase v₀).length : ℝ) * ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
        else 0).sum := by
    have h1 : ((List.range (2 * 2 ^ h)).map fun v => if 1 ≤ v then
        ((H₃.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length : ℝ) *
          ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ)) else 0).sum ≤
      ((List.range (2 * 2 ^ h)).map fun v => if 1 ≤ v then
        (((H.filter (isHBridgeOn v)).map hBridgeCoord).length : ℝ) *
          ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ)) else 0).sum := by
      refine list_sum_map_le_real _ fun v hv => ?_
      have hv_lt := List.mem_range.mp hv
      split_ifs with h1
      · apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hnonH_le v h1 hv_lt
      · exact le_refl 0
    refine h1.trans (le_of_eq ?_)
    rw [list_sum_range_shift_zero hb]
    · congr 1; refine List.map_congr_left fun v₀ hv₀ => ?_
      have hv₀_lt := List.mem_range.mp hv₀
      by_cases h1 : 1 ≤ v₀
      · have hhc := shiftEdge_hBridgeCoords (a := a) (b := b) (v := v₀ + b) hvalid₀ hcells₀
        have hr : b + 1 ≤ v₀ + b ∧ v₀ + b < b + 2 ^ h := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr), Nat.add_sub_cancel] at hhc
        simp only [h1, show 1 ≤ v₀ + b by omega, ↓reduceIte, H, hhc, List.length_map, hBase]
      · have hv0 : v₀ = 0 := by omega
        subst hv0
        have hhc := shiftEdge_hBridgeCoords (a := a) (b := b) (v := 0 + b) hvalid₀ hcells₀
        have hnr : ¬ (b + 1 ≤ 0 + b ∧ 0 + b < b + 2 ^ h) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hhc
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (1 ≤ 0) by omega))]
        simp only [H, hhc, List.length_nil, Nat.cast_zero, zero_mul, zero_div, ite_self]
    · intro v hor
      have hhc := shiftEdge_hBridgeCoords (a := a) (b := b) (v := v) hvalid₀ hcells₀
      have hnr : ¬ (b + 1 ≤ v ∧ v < b + 2 ^ h) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hhc
      simp only [H, hhc, List.length_nil, Nat.cast_zero, zero_mul, zero_div, ite_self]
  refine ⟨H₅, hev5, hval5, ?_, hcon5b, ?_, hport5, hcb5⟩
  · intro x hx
    exact hcon5a _ (hcon4a _ (hcon3a _ (hcon2a _ (hcon1a _ (eqvGen_shiftEdge hx)))))
  · unfold shiftedExtraCost; dsimp only
    linarith

/-! ### Exact Shift-Averaging Bound -/

/-- Exact indicator-sum identity: summing a function over `j ≤ lev2 h (u₀ + a)` equals summing over
all `j ≤ h` gated by `2^j ∣ u₀ + a`. -/
private theorem sum_upto_lev2_eq (h u₀ a : ℕ) (f : ℕ → ℝ) :
    ((List.range (lev2 h (u₀ + a) + 1)).map f).sum =
      ((List.range (h + 1)).map fun j => if 2 ^ j ∣ u₀ + a then f j else 0).sum := by
  have hle : lev2 h (u₀ + a) + 1 ≤ h + 1 := Nat.succ_le_succ (lev2_le h (u₀ + a))
  have hsplit : h + 1 = (lev2 h (u₀ + a) + 1) + (h - lev2 h (u₀ + a)) := by omega
  conv_rhs => rw [hsplit, List.range_add, List.map_append, List.sum_append]
  have h1 : (List.range (lev2 h (u₀ + a) + 1)).map
      (fun j => if 2 ^ j ∣ u₀ + a then f j else 0) =
      (List.range (lev2 h (u₀ + a) + 1)).map f := by
    refine List.map_congr_left fun j hj => ?_
    have hj_le : j ≤ lev2 h (u₀ + a) := by have := List.mem_range.mp hj; omega
    have hd : 2 ^ j ∣ u₀ + a := (le_lev2_iff (le_trans hj_le (lev2_le h (u₀ + a)))).mp hj_le
    simp [hd]
  have h2 : (((List.range (h - lev2 h (u₀ + a))).map (lev2 h (u₀ + a) + 1 + ·)).map
      fun j => if 2 ^ j ∣ u₀ + a then f j else 0).sum = 0 := by
    rw [List.map_map]
    have hmap0 : (List.range (h - lev2 h (u₀ + a))).map
        ((fun j => if 2 ^ j ∣ u₀ + a then f j else 0) ∘ (lev2 h (u₀ + a) + 1 + ·)) =
        (List.range (h - lev2 h (u₀ + a))).map fun _ => (0 : ℝ) := by
      refine List.map_congr_left fun k hk => ?_
      have hk_lt := List.mem_range.mp hk
      have hnd : ¬ 2 ^ (lev2 h (u₀ + a) + 1 + k) ∣ u₀ + a := fun hd => by
        have := (le_lev2_iff (h := h) (by omega)).mpr hd; omega
      simp [hnd]
    rw [hmap0, list_sum_map_const_real]; ring
  rw [h1, h2, add_zero]

private theorem sum_range_getD_eq_sum {l : List ℕ} {n : ℕ} (hlen : l.length = n) :
    ((List.range n).map fun j => (l.getD j 0 : ℝ)).sum = (l.sum : ℝ) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases l with
    | nil => simp at hlen
    | cons a as =>
      have hlen' : as.length = n := by simpa using hlen
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, List.sum_cons,
        Nat.cast_add]
      rw [ih hlen']

/-- Double-sum bound on `shiftedExtraCost` over all `(a, b) ∈ {0, ..., 2^h - 1}²`:
`∑_{a < 2^h} ∑_{b < 2^h} shiftedExtraCost h r0 k_m H₀ a b` is at most
`4^h * (8/(r0 - 1) + (h + 1)/2^k_m) * bridgeCount H₀`. -/
theorem sum_shiftedExtraCost_le {h r0 k_m : ℕ} (hr0 : 3 ≤ r0)
    {H₀ : List (GVert × GVert)}
    (hvalid₀ : ∀ e ∈ H₀, IsValidGridEdge (2 ^ h) e)
    (hcells₀ : ∀ e ∈ H₀,
      (e.1.cell.1 < 2 ^ h ∧ e.1.cell.2 < 2 ^ h) ∧ (e.2.cell.1 < 2 ^ h ∧ e.2.cell.2 < 2 ^ h)) :
    ((List.range (2 ^ h)).map fun a =>
      ((List.range (2 ^ h)).map fun b => shiftedExtraCost h r0 k_m H₀ a b).sum).sum ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) *
        (8 / ((r0 - 1 : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
        (bridgeCount H₀ : ℝ) := by
  set L := 2 ^ h
  set vBase := fun u₀ => (H₀.filter (isVBridgeOn u₀)).map vBridgeCoord
  set hBase := fun v₀ => (H₀.filter (isHBridgeOn v₀)).map hBridgeCoord
  set vTot : ℝ := ((((List.range L).map fun u₀ =>
    if 1 ≤ u₀ then (H₀.filter (isVBridgeOn u₀)).length else 0).sum : ℕ) : ℝ)
  set hTot : ℝ := ((((List.range L).map fun v₀ =>
    if 1 ≤ v₀ then (H₀.filter (isHBridgeOn v₀)).length else 0).sum : ℕ) : ℝ)
  have hvh_sum : vTot + hTot = (bridgeCount H₀ : ℝ) := by
    dsimp only [vTot, hTot]; norm_cast
    exact bridgeCount_eq_vSum_add_hSum hvalid₀ hcells₀
  have hcast_sum : ∀ (l : List ℕ) (f : ℕ → ℕ),
      (l.map fun x => (f x : ℝ)).sum = ((l.map f).sum : ℝ) := by
    intro l f; induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  have hfilt_real : ∀ (l : List ℕ) (p : ℕ → Bool) (c : ℝ),
      (l.map fun x => if p x = true then c else 0).sum = ((l.filter p).length : ℝ) * c := by
    intro l p c; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p a <;> simp [ih]; ring
  -- Helper: single-line shift average of `∑_{j ≤ lev2 h (w + s)} 2^j * fc.getD j 0`
  have hline_avg : ∀ (w : ℕ) (fc : List ℕ), fc.length = h + 1 →
      ((List.range L).map fun s =>
        ((List.range (lev2 h (w + s) + 1)).map fun j =>
          ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)).sum).sum =
      (L : ℝ) * (fc.sum : ℝ) := by
    intro w fc hlen
    have h1 : ∀ s ∈ List.range L,
        ((List.range (lev2 h (w + s) + 1)).map fun j =>
          ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)).sum =
        ((List.range (h + 1)).map fun j =>
          if 2 ^ j ∣ w + s then ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ) else 0).sum :=
      fun s _ => sum_upto_lev2_eq h w s _
    rw [List.map_congr_left h1, list_sum_map_swap_real]
    have h2 : ∀ j ∈ List.range (h + 1),
        ((List.range L).map fun s =>
          if 2 ^ j ∣ w + s then ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ) else 0).sum =
        (L : ℝ) * ((fc.getD j 0 : ℕ) : ℝ) := by
      intro j hj
      have hj_le : j ≤ h := by have := List.mem_range.mp hj; omega
      have hf := hfilt_real (List.range L) (fun s => decide (2 ^ j ∣ w + s))
        (((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ))
      have hf' : ((List.range L).map fun s =>
          if 2 ^ j ∣ w + s then ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ) else 0).sum =
          (((List.range L).filter fun s => decide (2 ^ j ∣ w + s)).length : ℝ) *
            (((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)) := by
        simpa [decide_eq_true_eq] using hf
      rw [hf', count_dvd_shift h w j hj_le]
      have hpow : ((2 ^ (h - j) : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) = (L : ℝ) := by
        dsimp only [L]; norm_cast; rw [← pow_add, Nat.sub_add_cancel hj_le]
      calc ((2 ^ (h - j) : ℕ) : ℝ) * (((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ))
          = (((2 ^ (h - j) : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ)) * ((fc.getD j 0 : ℕ) : ℝ) := by ring
        _ = (L : ℝ) * ((fc.getD j 0 : ℕ) : ℝ) := by rw [hpow]
    rw [List.map_congr_left h2, list_sum_map_mul_left_real, sum_range_getD_eq_sum hlen]
  have hr0_pos : (0 : ℝ) < ((r0 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r0 - 1 by omega)
  -- Split `shiftedExtraCost` into its 4 additive terms
  have hsplit4 :
      ((List.range L).map fun a =>
        ((List.range L).map fun b => shiftedExtraCost h r0 k_m H₀ a b).sum).sum =
      ((List.range L).map fun a => ((List.range L).map fun b =>
        ((List.range L).map fun u₀ => if 1 ≤ u₀ then
          ((List.range (lev2 h (u₀ + a) + 1)).map fun j =>
            4 * ((2 * 2 ^ j : ℕ) : ℝ) *
              (((axisPatchRun r0 L 2 ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ)))
                (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum).sum).sum +
      ((List.range L).map fun a => ((List.range L).map fun b =>
        ((List.range L).map fun v₀ => if 1 ≤ v₀ then
          ((List.range (lev2 h (v₀ + b) + 1)).map fun j =>
            4 * ((2 ^ j : ℕ) : ℝ) *
              (((axisPatchRun r0 L 1 ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ)))
                (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum).sum).sum +
      ((List.range L).map fun a => ((List.range L).map fun b =>
        ((List.range L).map fun u₀ => if 1 ≤ u₀ then
          ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
          else 0).sum).sum).sum +
      ((List.range L).map fun a => ((List.range L).map fun b =>
        ((List.range L).map fun v₀ => if 1 ≤ v₀ then
          ((hBase v₀).length : ℝ) * ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
          else 0).sum).sum).sum := by
    unfold shiftedExtraCost
    simp only [list_sum_map_add_real]; ring
  rw [hsplit4]
  -- Bound Term 1 (vertical patching)
  have hT1 :
      ((List.range L).map fun a => ((List.range L).map fun b =>
        ((List.range L).map fun u₀ => if 1 ≤ u₀ then
          ((List.range (lev2 h (u₀ + a) + 1)).map fun j =>
            4 * ((2 * 2 ^ j : ℕ) : ℝ) *
              (((axisPatchRun r0 L 2 ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ)))
                (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum).sum).sum ≤
      (L : ℝ) * (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) * vTot := by
    rw [list_sum_map_swap_real]
    have hfor_b : ∀ b ∈ List.range L,
        ((List.range L).map fun a =>
          ((List.range L).map fun u₀ => if 1 ≤ u₀ then
            ((List.range (lev2 h (u₀ + a) + 1)).map fun j =>
              4 * ((2 * 2 ^ j : ℕ) : ℝ) *
                (((axisPatchRun r0 L 2 ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ)))
                  (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum).sum ≤
        (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) * vTot := by
      intro b _
      rw [list_sum_map_swap_real]
      have hu : ∀ u₀ ∈ List.range L,
          ((List.range L).map fun a => if 1 ≤ u₀ then
            ((List.range (lev2 h (u₀ + a) + 1)).map fun j =>
              4 * ((2 * 2 ^ j : ℕ) : ℝ) *
                (((axisPatchRun r0 L 2 ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ)))
                  (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum ≤
          (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) *
            ((if 1 ≤ u₀ then (H₀.filter (isVBridgeOn u₀)).length else 0 : ℕ) : ℝ) := by
        intro u₀ _
        by_cases h1 : 1 ≤ u₀
        · simp only [h1, ↓reduceIte]
          set fc := (axisPatchRun r0 L 2 ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ)))
            (h + 1)).2
          have hfact : ∀ a ∈ List.range L,
              ((List.range (lev2 h (u₀ + a) + 1)).map fun j =>
                4 * ((2 * 2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)).sum =
              8 * ((List.range (lev2 h (u₀ + a) + 1)).map fun j =>
                ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)).sum := by
            intro a _
            rw [← list_sum_map_mul_left_real]; congr 1
            refine List.map_congr_left fun j _ => ?_; push_cast; ring
          rw [List.map_congr_left hfact, list_sum_map_mul_left_real,
            hline_avg u₀ fc (axisPatchRun_counts_length ..)]
          have hbud := axisPatchRun_count_budget hr0
            ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ))) (h + 1) (L := L) (step0 := 2)
          have hbud_r : ((r0 - 1 : ℕ) : ℝ) * (fc.sum : ℝ) ≤
              ((H₀.filter (isVBridgeOn u₀)).length : ℝ) := by
            have : (r0 - 1) * fc.sum ≤ (H₀.filter (isVBridgeOn u₀)).length := by
              have hlen_m : ((vBase u₀).map fun p => (p.1 + b, p.2 + (b : ℝ))).length =
                  (H₀.filter (isVBridgeOn u₀)).length := by simp [vBase]
              dsimp only [fc]; omega
            exact_mod_cast this
          have hfc_le : (fc.sum : ℝ) ≤
              ((H₀.filter (isVBridgeOn u₀)).length : ℝ) / ((r0 - 1 : ℕ) : ℝ) :=
            (le_div_iff₀' hr0_pos).mpr hbud_r
          calc 8 * ((L : ℝ) * (fc.sum : ℝ))
              ≤ 8 * ((L : ℝ) *
                (((H₀.filter (isVBridgeOn u₀)).length : ℝ) / ((r0 - 1 : ℕ) : ℝ))) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul_of_nonneg_left hfc_le (Nat.cast_nonneg L)
            _ = (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) *
                ((H₀.filter (isVBridgeOn u₀)).length : ℝ) := by ring
        · simp only [h1, ↓reduceIte, list_sum_map_const_real, mul_zero, Nat.cast_zero, le_refl]
      refine (list_sum_map_le_real _ hu).trans (le_of_eq ?_)
      rw [list_sum_map_mul_left_real, hcast_sum]
    refine (list_sum_map_le_real _ hfor_b).trans (le_of_eq ?_)
    rw [list_sum_map_const_real, List.length_range]; ring
  -- Bound Term 2 (horizontal patching)
  have hT2 :
      ((List.range L).map fun a => ((List.range L).map fun b =>
        ((List.range L).map fun v₀ => if 1 ≤ v₀ then
          ((List.range (lev2 h (v₀ + b) + 1)).map fun j =>
            4 * ((2 ^ j : ℕ) : ℝ) *
              (((axisPatchRun r0 L 1 ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ)))
                (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum).sum).sum ≤
      (L : ℝ) * (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) * hTot := by
    have hfor_a : ∀ a ∈ List.range L,
        ((List.range L).map fun b =>
          ((List.range L).map fun v₀ => if 1 ≤ v₀ then
            ((List.range (lev2 h (v₀ + b) + 1)).map fun j =>
              4 * ((2 ^ j : ℕ) : ℝ) *
                (((axisPatchRun r0 L 1 ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ)))
                  (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum).sum ≤
        (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) * hTot := by
      intro a _
      rw [list_sum_map_swap_real]
      have hv : ∀ v₀ ∈ List.range L,
          ((List.range L).map fun b => if 1 ≤ v₀ then
            ((List.range (lev2 h (v₀ + b) + 1)).map fun j =>
              4 * ((2 ^ j : ℕ) : ℝ) *
                (((axisPatchRun r0 L 1 ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ)))
                  (h + 1)).2.getD j 0 : ℕ) : ℝ)).sum else 0).sum ≤
          (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) *
            ((if 1 ≤ v₀ then (H₀.filter (isHBridgeOn v₀)).length else 0 : ℕ) : ℝ) := by
        intro v₀ _
        by_cases h1 : 1 ≤ v₀
        · simp only [h1, ↓reduceIte]
          set fc := (axisPatchRun r0 L 1 ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ)))
            (h + 1)).2
          have hfact : ∀ b ∈ List.range L,
              ((List.range (lev2 h (v₀ + b) + 1)).map fun j =>
                4 * ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)).sum =
              4 * ((List.range (lev2 h (v₀ + b) + 1)).map fun j =>
                ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)).sum := by
            intro b _
            rw [← list_sum_map_mul_left_real]; congr 1
            refine List.map_congr_left fun j _ => ?_; ring
          rw [List.map_congr_left hfact, list_sum_map_mul_left_real,
            hline_avg v₀ fc (axisPatchRun_counts_length ..)]
          have hbud := axisPatchRun_count_budget hr0
            ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ))) (h + 1) (L := L) (step0 := 1)
          have hbud_r : ((r0 - 1 : ℕ) : ℝ) * (fc.sum : ℝ) ≤
              ((H₀.filter (isHBridgeOn v₀)).length : ℝ) := by
            have : (r0 - 1) * fc.sum ≤ (H₀.filter (isHBridgeOn v₀)).length := by
              have hlen_m : ((hBase v₀).map fun p => (p.1 + a, p.2 + (a : ℝ))).length =
                  (H₀.filter (isHBridgeOn v₀)).length := by simp [hBase]
              dsimp only [fc]; omega
            exact_mod_cast this
          have hfc_le : (fc.sum : ℝ) ≤
              ((H₀.filter (isHBridgeOn v₀)).length : ℝ) / ((r0 - 1 : ℕ) : ℝ) :=
            (le_div_iff₀' hr0_pos).mpr hbud_r
          have h48 : 4 * ((L : ℝ) * (fc.sum : ℝ)) ≤ 8 * ((L : ℝ) * (fc.sum : ℝ)) := by
            have : (0 : ℝ) ≤ (L : ℝ) * (fc.sum : ℝ) := by positivity
            linarith
          calc 4 * ((L : ℝ) * (fc.sum : ℝ))
              ≤ 8 * ((L : ℝ) * (fc.sum : ℝ)) := h48
            _ ≤ 8 * ((L : ℝ) *
                (((H₀.filter (isHBridgeOn v₀)).length : ℝ) / ((r0 - 1 : ℕ) : ℝ))) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul_of_nonneg_left hfc_le (Nat.cast_nonneg L)
            _ = (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) *
                ((H₀.filter (isHBridgeOn v₀)).length : ℝ) := by ring
        · simp only [h1, ↓reduceIte, list_sum_map_const_real, mul_zero, Nat.cast_zero, le_refl]
      refine (list_sum_map_le_real _ hv).trans (le_of_eq ?_)
      rw [list_sum_map_mul_left_real, hcast_sum]
    refine (list_sum_map_le_real _ hfor_a).trans (le_of_eq ?_)
    rw [list_sum_map_const_real, List.length_range]; ring
  -- Bound Term 3 (vertical snapping)
  have hT3 :
      ((List.range L).map fun a => ((List.range L).map fun b =>
        ((List.range L).map fun u₀ => if 1 ≤ u₀ then
          ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
          else 0).sum).sum).sum ≤
      (L : ℝ) * (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) * vTot := by
    have hconst_b : ∀ a ∈ List.range L,
        ((List.range L).map fun _ =>
          ((List.range L).map fun u₀ => if 1 ≤ u₀ then
            ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
            else 0).sum).sum =
        (L : ℝ) * ((List.range L).map fun u₀ => if 1 ≤ u₀ then
          ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
          else 0).sum := fun a _ => by rw [list_sum_map_const_real, List.length_range]
    rw [List.map_congr_left hconst_b, list_sum_map_mul_left_real, list_sum_map_swap_real]
    have hu : ∀ u₀ ∈ List.range L,
        ((List.range L).map fun a => if 1 ≤ u₀ then
          ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
          else 0).sum ≤
        (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
          ((if 1 ≤ u₀ then (H₀.filter (isVBridgeOn u₀)).length else 0 : ℕ) : ℝ) := by
      intro u₀ _
      by_cases h1 : 1 ≤ u₀
      · simp only [h1, ↓reduceIte]
        have hfact : ∀ a ∈ List.range L,
            ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) =
            (((H₀.filter (isVBridgeOn u₀)).length : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) := fun a _ => by simp [vBase]; ring
        rw [List.map_congr_left hfact, list_sum_map_mul_left_real, hcast_sum]
        have havg : ((((List.range L).map fun a => (2 ^ lev2 h (u₀ + a) : ℕ)).sum : ℕ) : ℝ) ≤
            ((h + 1 : ℕ) : ℝ) * (L : ℝ) := by
          dsimp only [L]; rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (sum_pow_lev2_shift_le h u₀)
        calc (((H₀.filter (isVBridgeOn u₀)).length : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              ((((List.range L).map fun a => (2 ^ lev2 h (u₀ + a) : ℕ)).sum : ℕ) : ℝ)
            ≤ (((H₀.filter (isVBridgeOn u₀)).length : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              (((h + 1 : ℕ) : ℝ) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left havg (by positivity)
          _ = (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              ((H₀.filter (isVBridgeOn u₀)).length : ℝ) := by ring
      · simp only [h1, ↓reduceIte, list_sum_map_const_real, mul_zero, Nat.cast_zero, le_refl]
    have hsum_le := (list_sum_map_le_real _ hu).trans (le_of_eq (by
      rw [list_sum_map_mul_left_real, hcast_sum]))
    calc (L : ℝ) * ((List.range L).map fun u₀ =>
          ((List.range L).map fun a => if 1 ≤ u₀ then
            ((vBase u₀).length : ℝ) * ((2 ^ lev2 h (u₀ + a) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
            else 0).sum).sum
        ≤ (L : ℝ) * ((L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) * vTot) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg L)
      _ = (L : ℝ) * (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) * vTot := by ring
  -- Bound Term 4 (horizontal snapping)
  have hT4 :
      ((List.range L).map fun a => ((List.range L).map fun b =>
        ((List.range L).map fun v₀ => if 1 ≤ v₀ then
          ((hBase v₀).length : ℝ) * ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
          else 0).sum).sum).sum ≤
      (L : ℝ) * (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) * hTot := by
    rw [list_sum_map_const_real, List.length_range, list_sum_map_swap_real]
    have hv : ∀ v₀ ∈ List.range L,
        ((List.range L).map fun b => if 1 ≤ v₀ then
          ((hBase v₀).length : ℝ) * ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
          else 0).sum ≤
        (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
          ((if 1 ≤ v₀ then (H₀.filter (isHBridgeOn v₀)).length else 0 : ℕ) : ℝ) := by
      intro v₀ _
      by_cases h1 : 1 ≤ v₀
      · simp only [h1, ↓reduceIte]
        have hfact : ∀ b ∈ List.range L,
            ((hBase v₀).length : ℝ) * ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) /
              (2 * ((2 ^ k_m : ℕ) : ℝ)) ≤
            (((H₀.filter (isHBridgeOn v₀)).length : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) := by
          intro b _
          have hnn : (0 : ℝ) ≤ ((H₀.filter (isHBridgeOn v₀)).length : ℝ) *
              ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) := by positivity
          have heq : ((hBase v₀).length : ℝ) * ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) /
              (2 * ((2 ^ k_m : ℕ) : ℝ)) =
              (1 / 2) * (((H₀.filter (isHBridgeOn v₀)).length : ℝ) *
                ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) := by simp [hBase]; ring
          have heq2 : (((H₀.filter (isHBridgeOn v₀)).length : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) =
              ((H₀.filter (isHBridgeOn v₀)).length : ℝ) *
                ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) := by ring
          linarith
        refine (list_sum_map_le_real _ hfact).trans ?_
        rw [list_sum_map_mul_left_real, hcast_sum]
        have havg : ((((List.range L).map fun b => (2 ^ lev2 h (v₀ + b) : ℕ)).sum : ℕ) : ℝ) ≤
            ((h + 1 : ℕ) : ℝ) * (L : ℝ) := by
          dsimp only [L]; rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (sum_pow_lev2_shift_le h v₀)
        calc (((H₀.filter (isHBridgeOn v₀)).length : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              ((((List.range L).map fun b => (2 ^ lev2 h (v₀ + b) : ℕ)).sum : ℕ) : ℝ)
            ≤ (((H₀.filter (isHBridgeOn v₀)).length : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              (((h + 1 : ℕ) : ℝ) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left havg (by positivity)
          _ = (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
              ((H₀.filter (isHBridgeOn v₀)).length : ℝ) := by ring
      · simp only [h1, ↓reduceIte, list_sum_map_const_real, mul_zero, Nat.cast_zero, le_refl]
    have hsum_le := (list_sum_map_le_real _ hv).trans (le_of_eq (by
      rw [list_sum_map_mul_left_real, hcast_sum]))
    calc (L : ℝ) * ((List.range L).map fun v₀ =>
          ((List.range L).map fun b => if 1 ≤ v₀ then
            ((hBase v₀).length : ℝ) * ((2 ^ lev2 h (v₀ + b) : ℕ) : ℝ) /
              (2 * ((2 ^ k_m : ℕ) : ℝ)) else 0).sum).sum
        ≤ (L : ℝ) * ((L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) * hTot) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg L)
      _ = (L : ℝ) * (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) * hTot := by ring
  -- Combine all 4 terms via `vTot + hTot = bridgeCount H₀`
  have hrhs :
      (L : ℝ) * (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) * vTot +
      (L : ℝ) * (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ)) * hTot +
      (L : ℝ) * (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) * vTot +
      (L : ℝ) * (L : ℝ) * (((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) * hTot =
      (L : ℝ) * (L : ℝ) * (8 / ((r0 - 1 : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) *
        (bridgeCount H₀ : ℝ) := by
    rw [← hvh_sum]; ring
  linarith

/-! ### Multi-Tour Simultaneous Good-Shift Existence -/

private theorem exists_le_avg_list {α : Type*} {l : List α} (hne : l ≠ []) {f : α → ℝ} {B : ℝ}
    (hsum : (l.map f).sum ≤ (l.length : ℝ) * B) : ∃ x ∈ l, f x ≤ B := by
  by_contra hall
  push Not at hall
  have hgt : ∀ l' : List α, l' ≠ [] → (∀ x ∈ l', B < f x) →
      (l'.length : ℝ) * B < (l'.map f).sum := by
    intro l'
    induction l' with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
      intro _ ha
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      have h1 := ha a List.mem_cons_self
      cases as with
      | nil => simp; linarith
      | cons b bs =>
        have h2 := ih (List.cons_ne_nil b bs) fun x hx => ha x (List.mem_cons_of_mem a hx)
        linarith
  linarith [hgt l hne hall]

/-- Cell coordinates of `subdivideTour (p₀ :: ps)` stay strictly inside `{0, ..., 2^h - 1}²` when
every input leaf cell has coordinates `< 2^h`. -/
private theorem subdivideTour_cells_lt_pow2 {h : ℕ}
    {p₀ : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (hb : ∀ p ∈ p₀ :: ps, p.1 < 2 ^ h ∧ p.2 < 2 ^ h) :
    ∀ e ∈ subdivideTour (p₀ :: ps),
      (e.1.cell.1 < 2 ^ h ∧ e.1.cell.2 < 2 ^ h) ∧ (e.2.cell.1 < 2 ^ h ∧ e.2.cell.2 < 2 ^ h) := by
  have hmem_cp : ∀ (l : List (ℕ × ℕ)) (pq : (ℕ × ℕ) × (ℕ × ℕ)),
      pq ∈ l.consecutivePairs → pq.1 ∈ l ∧ pq.2 ∈ l := by
    intro l
    induction l with
    | nil => intro pq h; simp [List.consecutivePairs] at h
    | cons u us ih =>
      intro pq h
      cases us with
      | nil => simp [List.consecutivePairs] at h
      | cons v vs =>
        have hcp : (u :: v :: vs).consecutivePairs = (u, v) :: (v :: vs).consecutivePairs := rfl
        rw [hcp, List.mem_cons] at h
        rcases h with rfl | h'
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · obtain ⟨h1, h2⟩ := ih pq h'
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  cases h with
  | zero =>
    intro e he
    obtain ⟨pq, hpq, he'⟩ := List.mem_flatMap.mp he
    have ⟨h1, h2⟩ : pq.1 ∈ p₀ :: ps ∧ pq.2 ∈ p₀ :: ps := by
      rw [cyclePairs_cons] at hpq
      rcases List.mem_append.mp hpq with h | h
      · exact hmem_cp _ _ h
      · rw [List.mem_singleton] at h; rw [h]
        exact ⟨List.getLast_mem _, List.mem_cons_self⟩
    have hp1 := hb pq.1 h1
    have hp2 := hb pq.2 h2
    have hx1 : pq.1.1 = 0 := by omega
    have hy1 : pq.1.2 = 0 := by omega
    have hx2 : pq.2.1 = 0 := by omega
    have hy2 : pq.2.2 = 0 := by omega
    rw [hx1, hy1, hx2, hy2] at he'
    have he0 : e = (GVert.leaf 0 0, GVert.leaf 0 0) := by
      simpa [subdivideSeg_eq, Nat.dist, List.consecutivePairs] using he'
    rw [he0]; simp
  | succ h' =>
    classical
    have h2 : 2 * 2 ^ h' = 2 ^ (h' + 1) := by rw [pow_succ]; ring
    have hb' : ∀ p ∈ p₀ :: ps, p.1 < 2 * 2 ^ h' ∧ p.2 < 2 * 2 ^ h' := by
      intro p hp; rw [h2]; exact hb p hp
    have hval := (subdivideTour_spec (L := 2 ^ h') hb').2.1
    have hin_cell : ∀ v : GVert, v.inGrid (2 ^ h') →
        v.cell.1 < 2 ^ (h' + 1) ∧ v.cell.2 < 2 ^ (h' + 1) := by
      intro v hv
      cases v with
      | leaf cx cy => rw [← h2]; exact hv
      | port cx cy s c => rw [← h2]; exact ⟨hv.1, hv.2.1⟩
    intro e he
    exact ⟨hin_cell e.1 (hval e he).1, hin_cell e.2 (hval e he).2.1⟩

/-- Main multi-tour Arora–Asano shifted-dissection patching theorem:
Given any collection of nonempty cyclic tours `tours` on leaf cells `{0, ..., 2^h - 1}²`,
`r0 ≥ 3`, and `k_m : ℕ` (`m0 = 2^k_m`), there exists a single shift `(a, b) ∈ {0, ..., 2^h - 1}²`
and patched Eulerian grid multigraphs `H_i` (one per tour) that are simultaneously portal-aligned
(`m0 = 2^k_m`), crossing-bounded (`≤ r0` open + `≤ 2` per portal), visit every shifted leaf of
each tour, and satisfy the simultaneous total cost bound
`∑ cost(H_i) ≤ (1 + √2 * (8 / (r0 - 1) + (h + 1) / 2^k_m)) * ∑ tourCost(T_i)`. -/
theorem exists_good_shift_patched_tours {h r0 k_m : ℕ} (hr0 : 3 ≤ r0) [DecidableEq GVert]
    (tours : List ((ℕ × ℕ) × List (ℕ × ℕ)))
    (hb : ∀ t ∈ tours, ∀ p ∈ t.1 :: t.2, p.1 < 2 ^ h ∧ p.2 < 2 ^ h) :
    ∃ (a b : ℕ) (patched : List (List (GVert × GVert))),
      a < 2 ^ h ∧ b < 2 ^ h ∧
      patched.length = tours.length ∧
      (∀ (i : ℕ) (hi : i < tours.length) (hi' : i < patched.length),
        let t := tours[i]'hi
        let H := patched[i]'hi'
        let root := GVert.leaf (t.1.1 + a) (t.1.2 + b)
        (∀ x, Even (degree H x)) ∧
        (∀ e ∈ H, IsValidGridEdge (2 ^ h) e) ∧
        (∀ p ∈ t.1 :: t.2,
          Relation.EqvGen (fun u v => (u, v) ∈ H) (GVert.leaf (p.1 + a) (p.2 + b)) root) ∧
        (∀ e ∈ H, Relation.EqvGen (fun u v => (u, v) ∈ H) e.1 root) ∧
        IsPortalAligned (2 ^ k_m) h H ∧
        IsCrossingBounded r0 h H) ∧
      (patched.map fun H => (H.map gEdgeCost).sum).sum ≤
        (1 + Real.sqrt 2 *
          (8 / ((r0 - 1 : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ))) *
          (tours.map fun t =>
            ((cyclePairs (t.1 :: t.2)).map fun pq =>
              dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos).sum).sum := by
  set L := 2 ^ h
  set C : ℝ := 8 / ((r0 - 1 : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
  set tourLen : ((ℕ × ℕ) × List (ℕ × ℕ)) → ℝ := fun t =>
    ((cyclePairs (t.1 :: t.2)).map fun pq =>
      dist (GVert.leaf pq.1.1 pq.1.2).pos (GVert.leaf pq.2.1 pq.2.2).pos).sum
  set totExtra : ℕ → ℕ → ℝ := fun a b =>
    (tours.map fun t => shiftedExtraCost h r0 k_m (subdivideTour (t.1 :: t.2)) a b).sum
  have hL_pos : 0 < L := by positivity
  -- Average `totExtra a b` over `(a, b) ∈ range L × range L`
  have hdouble :
      ((List.range L).map fun a => ((List.range L).map fun b => totExtra a b).sum).sum ≤
        (L : ℝ) * (L : ℝ) * (Real.sqrt 2 * C) * (tours.map tourLen).sum := by
    have hswap1 : ∀ a, ((List.range L).map fun b => totExtra a b).sum =
        (tours.map fun t => ((List.range L).map fun b =>
          shiftedExtraCost h r0 k_m (subdivideTour (t.1 :: t.2)) a b).sum).sum :=
      fun a => list_sum_map_swap_real (List.range L) tours _
    simp only [hswap1]
    rw [list_sum_map_swap_real]
    have hper_t : ∀ t ∈ tours,
        ((List.range L).map fun a => ((List.range L).map fun b =>
          shiftedExtraCost h r0 k_m (subdivideTour (t.1 :: t.2)) a b).sum).sum ≤
        (L : ℝ) * (L : ℝ) * (Real.sqrt 2 * C) * tourLen t := by
      intro t ht
      have hbt := hb t ht
      have hbt2 : ∀ p ∈ t.1 :: t.2, p.1 < 2 * L ∧ p.2 < 2 * L := fun p hp =>
        ⟨by have := (hbt p hp).1; omega, by have := (hbt p hp).2; omega⟩
      have hsp := subdivideTour_spec (L := L) hbt2
      have hce := subdivideTour_cells_lt_pow2 hbt
      have h1 := sum_shiftedExtraCost_le (h := h) (k_m := k_m) hr0 hsp.2.1 hce
      have hbc : (bridgeCount (subdivideTour (t.1 :: t.2)) : ℝ) ≤ Real.sqrt 2 * tourLen t :=
        hsp.2.2.2.2.2
      calc ((List.range L).map fun a => ((List.range L).map fun b =>
            shiftedExtraCost h r0 k_m (subdivideTour (t.1 :: t.2)) a b).sum).sum
          ≤ (L : ℝ) * (L : ℝ) * C * (bridgeCount (subdivideTour (t.1 :: t.2)) : ℝ) := h1
        _ ≤ (L : ℝ) * (L : ℝ) * C * (Real.sqrt 2 * tourLen t) :=
            mul_le_mul_of_nonneg_left hbc (by positivity)
        _ = (L : ℝ) * (L : ℝ) * (Real.sqrt 2 * C) * tourLen t := by ring
    refine (list_sum_map_le_real tours hper_t).trans (le_of_eq ?_)
    rw [list_sum_map_mul_left_real]
  -- Extract a single good shift `(a, b)` via pigeonhole twice
  have hrange_ne : List.range L ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  have h1 : ((List.range L).map fun a => ((List.range L).map fun b => totExtra a b).sum).sum ≤
      ((List.range L).length : ℝ) * ((L : ℝ) * ((Real.sqrt 2 * C) * (tours.map tourLen).sum)) := by
    rw [List.length_range]; linarith
  obtain ⟨a, ha_mem, ha_le⟩ := exists_le_avg_list hrange_ne h1
  have ha_lt : a < L := List.mem_range.mp ha_mem
  have h2 : ((List.range L).map fun b => totExtra a b).sum ≤
      ((List.range L).length : ℝ) * ((Real.sqrt 2 * C) * (tours.map tourLen).sum) := by
    rw [List.length_range]; exact ha_le
  obtain ⟨b, hb_mem, hb_le⟩ := exists_le_avg_list hrange_ne h2
  have hb_lt : b < L := List.mem_range.mp hb_mem
  -- Apply `patch_shifted_multigraph` to each tour in `tours` using this fixed `(a, b)`
  have hbuild : ∀ (ts : List ((ℕ × ℕ) × List (ℕ × ℕ))),
      (∀ t ∈ ts, ∀ p ∈ t.1 :: t.2, p.1 < L ∧ p.2 < L) →
      ∃ patched : List (List (GVert × GVert)),
        patched.length = ts.length ∧
        (∀ (i : ℕ) (hi : i < ts.length) (hi' : i < patched.length),
          let t := ts[i]'hi
          let H := patched[i]'hi'
          let root := GVert.leaf (t.1.1 + a) (t.1.2 + b)
          (∀ x, Even (degree H x)) ∧
          (∀ e ∈ H, IsValidGridEdge L e) ∧
          (∀ p ∈ t.1 :: t.2,
            Relation.EqvGen (fun u v => (u, v) ∈ H) (GVert.leaf (p.1 + a) (p.2 + b)) root) ∧
          (∀ e ∈ H, Relation.EqvGen (fun u v => (u, v) ∈ H) e.1 root) ∧
          IsPortalAligned (2 ^ k_m) h H ∧
          IsCrossingBounded r0 h H) ∧
        (patched.map fun H => (H.map gEdgeCost).sum).sum ≤
          (ts.map tourLen).sum +
            (ts.map fun t => shiftedExtraCost h r0 k_m (subdivideTour (t.1 :: t.2)) a b).sum := by
    intro ts
    induction ts with
    | nil =>
      intro _; exact ⟨[], rfl, fun _ hi _ => by simp at hi, by simp⟩
    | cons t ts ih =>
      intro hts
      have hbt := hts t List.mem_cons_self
      have hbt2 : ∀ p ∈ t.1 :: t.2, p.1 < 2 * L ∧ p.2 < 2 * L := fun p hp =>
        ⟨by have := (hbt p hp).1; omega, by have := (hbt p hp).2; omega⟩
      have hsp := subdivideTour_spec (L := L) hbt2
      have hce := subdivideTour_cells_lt_pow2 hbt
      obtain ⟨Ht, hevt, hvalt, hcon1t, hcon2t, hcostt, hportt, hcbt⟩ :=
        patch_shifted_multigraph (h := h) (k_m := k_m) hr0 ha_lt hb_lt
          hsp.1 hsp.2.1 hce hsp.2.2.2.1
      obtain ⟨restP, hlen_r, hspec_r, hcost_r⟩ :=
        ih fun t' ht' => hts t' (List.mem_cons_of_mem t ht')
      refine ⟨Ht :: restP, by simp [hlen_r], ?_, ?_⟩
      · intro i hi hi'
        cases i with
        | zero =>
          refine ⟨hevt, hvalt, ?_, hcon2t, hportt, hcbt⟩
          intro p hp
          exact hcon1t (GVert.leaf p.1 p.2) (hsp.2.2.1 p hp)
        | succ i' =>
          exact hspec_r i' (by simpa using hi) (by simpa using hi')
      · simp only [List.map_cons, List.sum_cons]
        have hlen_eq : ((subdivideTour (t.1 :: t.2)).map gEdgeCost).sum = tourLen t :=
          hsp.2.2.2.2.1
        linarith
  obtain ⟨patched, hlen, hspec, hcost⟩ := hbuild tours hb
  refine ⟨a, b, patched, ha_lt, hb_lt, hlen, hspec, ?_⟩
  have hfinal : (tours.map tourLen).sum + totExtra a b ≤
      (1 + Real.sqrt 2 * C) * (tours.map tourLen).sum := by linarith
  exact hcost.trans hfinal

end Papers.arxiv_2209_05520
