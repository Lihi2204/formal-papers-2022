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

public import Papers.arxiv_2203_07898.SpaceFillingUpdates

/-!
# Simultaneous Parallel DFS for Globally Sorted Space-Filling Updates

This module formalizes the simultaneous parallel DFS over all `n * m` grid node pairs
(`main.tex:449-451`) that computes the globally z-curve-sorted stream of `(1 + ε)`-approximate
weight updates in total time `O_d((nm / ε^d) log (2^K))` without a sorting step.

## Main definitions

* `Papers.arxiv_2203_07898.ScheduledUpdate`:
  a scheduled node-weight update `(zIdx, node, weight)` emitted at z-curve index `zIdx`.
* `Papers.arxiv_2203_07898.parallelDFSAux`, `Papers.arxiv_2203_07898.parallelDFSActive`,
  `Papers.arxiv_2203_07898.parallelDFS`:
  simultaneous DFS maintaining the active node list `E`.
* `Papers.arxiv_2203_07898.maintainedWeight`:
  the active weight of node `(i, j)` at z-curve step `z`.

## Main results

* `Papers.arxiv_2203_07898.parallelDFSAux_sorted`,
  `Papers.arxiv_2203_07898.parallelDFS_sorted`:
  all emitted updates are already sorted in non-decreasing z-curve order.
* `Papers.arxiv_2203_07898.parallelDFSActive_time_le`,
  `Papers.arxiv_2203_07898.parallelDFS_time_le`:
  total DFS time and total update count are `O_d((nm / ε^d) log (2^K))`.
* `Papers.arxiv_2203_07898.parallelDFSAux_maintains_approx`,
  `Papers.arxiv_2203_07898.parallelDFSActive_maintains_approx`:
  at every z-curve step `z`, `maintainedWeight` gives a `(1 + ε)`-approximation to
  `‖gridPoint R origin (zCurve z) - gridPointInt R origin (pts ij)‖` for every active node `ij`.
-/

public section

namespace Papers.arxiv_2203_07898

open Cslib.Algorithms.Lean (TimeM)
open scoped ENNReal

/-- A single scheduled node-weight update `(zIdx, node, weight)` emitted at z-curve index
`zIdx`. -/
@[ext]
structure ScheduledUpdate (n m : ℕ) where
  /-- Index along the z-curve at which the update takes effect. -/
  zIdx : ℕ
  /-- Grid node `(i, j)` whose weight is updated. -/
  node : Fin n × Fin m
  /-- New approximate weight `w_{i,j} ≥ 0`. -/
  weight : ℝ

/-- Single simultaneous DFS over the `2^d`-tree maintaining the active set `E` of node pairs
(`main.tex:449-451`). Returns the globally z-order sorted list of updates and total work in
`TimeM`. -/
noncomputable def parallelDFSAux {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) :
    DyadicCell d → ℕ → List (Fin n × Fin m) → TimeM ℕ (List (ScheduledUpdate n m))
  | ⟨0, coord⟩, offset, active =>
    let emitted : List (ScheduledUpdate n m) :=
      active.filterMap fun ij =>
        match cellShell p R ε (pts ij) ⟨0, coord⟩ with
        | some e => some ⟨offset, ij, shellWeight ε (some e)⟩
        | none => some ⟨offset, ij, 0⟩
    ⟨emitted, active.length⟩
  | ⟨ℓ + 1, coord⟩, offset, active =>
    let c : DyadicCell d := ⟨ℓ + 1, coord⟩
    let emitted : List (ScheduledUpdate n m) :=
      active.filterMap fun ij =>
        match cellShell p R ε (pts ij) c with
        | some e => some ⟨offset, ij, shellWeight ε (some e)⟩
        | none => none
    let remaining : List (Fin n × Fin m) :=
      active.filter fun ij => (cellShell p R ε (pts ij) c).isNone
    let childSize := (2 ^ d) ^ ℓ
    let children := (List.finRange (2 ^ d)).map fun idx =>
      parallelDFSAux p R ε pts (c.child idx) (offset + idx.val * childSize) remaining
    ⟨emitted ++ (children.flatMap TimeM.ret),
      active.length + (children.map TimeM.time).sum⟩
termination_by c _ _ => c.level
decreasing_by
  simp only [DyadicCell.child_level]
  omega

private theorem parallelDFSAux_zero {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (coord : Fin d → ℕ) (offset : ℕ)
    (active : List (Fin n × Fin m)) :
    parallelDFSAux p R ε pts ⟨0, coord⟩ offset active =
      ⟨active.filterMap fun ij =>
        match cellShell p R ε (pts ij) ⟨0, coord⟩ with
        | some e => some ⟨offset, ij, shellWeight ε (some e)⟩
        | none => some ⟨offset, ij, 0⟩,
       active.length⟩ := by
  rw [parallelDFSAux]

private theorem parallelDFSAux_succ {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (ℓ : ℕ) (coord : Fin d → ℕ) (offset : ℕ)
    (active : List (Fin n × Fin m)) :
    parallelDFSAux p R ε pts ⟨ℓ + 1, coord⟩ offset active =
      let c : DyadicCell d := ⟨ℓ + 1, coord⟩
      let emitted : List (ScheduledUpdate n m) :=
        active.filterMap fun ij =>
          match cellShell p R ε (pts ij) c with
          | some e => some ⟨offset, ij, shellWeight ε (some e)⟩
          | none => none
      let remaining : List (Fin n × Fin m) :=
        active.filter fun ij => (cellShell p R ε (pts ij) c).isNone
      let children := (List.finRange (2 ^ d)).map fun idx =>
        parallelDFSAux p R ε pts (c.child idx) (offset + idx.val * (2 ^ d) ^ ℓ) remaining
      ⟨emitted ++ (children.flatMap TimeM.ret),
        active.length + (children.map TimeM.time).sum⟩ := by
  rw [parallelDFSAux]

/-- Parallel DFS starting at the root cell `⟨K, 0⟩` with a given initial active list `active`
(`main.tex:449-451`). -/
noncomputable def parallelDFSActive {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) (active : List (Fin n × Fin m)) :
    TimeM ℕ (List (ScheduledUpdate n m)) :=
  parallelDFSAux p R ε pts ⟨K, fun _ => 0⟩ 0 active

/-- Parallel DFS starting at the root cell `⟨K, 0⟩` with all `n * m` pairs active
(`main.tex:449-451`). -/
noncomputable def parallelDFS {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) :
    TimeM ℕ (List (ScheduledUpdate n m)) :=
  parallelDFSActive p R ε pts K
    ((List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i, j))

/-- Every update emitted by `parallelDFSAux` on cell `c` at `offset` has `zIdx` inside
`[offset, offset + (2^d)^c.level)`. -/
theorem parallelDFSAux_zIdx_bounds {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (c : DyadicCell d) (offset : ℕ)
    (active : List (Fin n × Fin m)) :
    ∀ u ∈ (parallelDFSAux p R ε pts c offset active).ret,
      offset ≤ u.zIdx ∧ u.zIdx < offset + (2 ^ d) ^ c.level := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord offset active with
  | zero =>
    intro u hu
    rw [parallelDFSAux_zero] at hu
    rcases List.mem_filterMap.mp hu with ⟨ij, _, hopt⟩
    cases hsh : cellShell p R ε (pts ij) ⟨0, coord⟩ with
    | none => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; simp
    | some e => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; simp
  | succ ℓ ih =>
    intro u hu
    rw [parallelDFSAux_succ] at hu
    rcases List.mem_append.mp hu with hem | hch
    · rcases List.mem_filterMap.mp hem with ⟨ij, _, hopt⟩
      cases hsh : cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩ with
      | none => rw [hsh] at hopt; simp at hopt
      | some e =>
        rw [hsh] at hopt
        obtain rfl := Option.some.inj hopt
        exact ⟨le_rfl, Nat.lt_add_of_pos_right (by positivity)⟩
    · rcases List.mem_flatMap.mp hch with ⟨res, hres_mem, hu_res⟩
      rcases List.mem_map.mp hres_mem with ⟨idx, _, rfl⟩
      have hb := ih (offset + idx.val * (2 ^ d) ^ ℓ) _
        (((DyadicCell.mk (ℓ + 1) coord).child idx).coord) u hu_res
      simp only [pow_succ'] at hb ⊢
      have hidx_le : idx.val + 1 ≤ 2 ^ d := idx.isLt
      have hmul : (idx.val + 1) * (2 ^ d) ^ ℓ ≤ 2 ^ d * (2 ^ d) ^ ℓ :=
        Nat.mul_le_mul_right _ hidx_le
      constructor
      · omega
      · linarith

/-- Every update emitted by `parallelDFSAux` has non-negative weight when `0 ≤ ε`. -/
theorem parallelDFSAux_weight_nonneg {d n m : ℕ} (p : ℝ≥0∞) (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (pts : Fin n × Fin m → Fin d → ℤ) (c : DyadicCell d) (offset : ℕ)
    (active : List (Fin n × Fin m)) :
    ∀ u ∈ (parallelDFSAux p R ε pts c offset active).ret, 0 ≤ u.weight := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord offset active with
  | zero =>
    intro u hu
    rw [parallelDFSAux_zero] at hu
    rcases List.mem_filterMap.mp hu with ⟨ij, _, hopt⟩
    cases hsh : cellShell p R ε (pts ij) ⟨0, coord⟩ with
    | none => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; exact le_rfl
    | some e => rw [hsh] at hopt; obtain rfl :=
      Option.some.inj hopt; exact shellWeight_nonneg hε (some e)
  | succ ℓ ih =>
    intro u hu
    rw [parallelDFSAux_succ] at hu
    rcases List.mem_append.mp hu with hem | hch
    · rcases List.mem_filterMap.mp hem with ⟨ij, _, hopt⟩
      cases hsh : cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩ with
      | none => rw [hsh] at hopt; simp at hopt
      | some e =>
        rw [hsh] at hopt
        obtain rfl := Option.some.inj hopt
        exact shellWeight_nonneg hε (some e)
    · rcases List.mem_flatMap.mp hch with ⟨res, hres, hu_res⟩
      rcases List.mem_map.mp hres with ⟨idx, _, rfl⟩
      exact ih _ _ _ u hu_res

/-- Every update emitted by `parallelDFSAux` refers to a node in `active`. -/
theorem parallelDFSAux_node_mem {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (c : DyadicCell d) (offset : ℕ)
    (active : List (Fin n × Fin m)) :
    ∀ u ∈ (parallelDFSAux p R ε pts c offset active).ret, u.node ∈ active := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord offset active with
  | zero =>
    intro u hu
    rw [parallelDFSAux_zero] at hu
    rcases List.mem_filterMap.mp hu with ⟨ab, hab, hopt⟩
    cases hsh : cellShell p R ε (pts ab) ⟨0, coord⟩ with
    | none => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; exact hab
    | some e => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; exact hab
  | succ ℓ ih =>
    intro u hu
    rw [parallelDFSAux_succ] at hu
    rcases List.mem_append.mp hu with hem | hch
    · rcases List.mem_filterMap.mp hem with ⟨ab, hab, hopt⟩
      cases hsh : cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩ with
      | none => rw [hsh] at hopt; simp at hopt
      | some e => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; exact hab
    · rcases List.mem_flatMap.mp hch with ⟨res, hres, hu_res⟩
      rcases List.mem_map.mp hres with ⟨idx, _, rfl⟩
      exact (List.mem_filter.mp (ih _ _ _ u hu_res)).1

/-- The parallel DFS emits all updates already sorted in non-decreasing z-curve order
(`main.tex:450-451`). -/
theorem parallelDFSAux_sorted {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (c : DyadicCell d) (offset : ℕ)
    (active : List (Fin n × Fin m)) :
    (parallelDFSAux p R ε pts c offset active).ret.Pairwise (fun u v => u.zIdx ≤ v.zIdx) := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord offset active with
  | zero =>
    rw [parallelDFSAux_zero]
    dsimp only
    have hall : ∀ u : ScheduledUpdate n m, u ∈ active.filterMap (fun ij =>
        match cellShell p R ε (pts ij) ⟨0, coord⟩ with
        | some e => some (⟨offset, ij, shellWeight ε (some e)⟩ : ScheduledUpdate n m)
        | none => some ⟨offset, ij, 0⟩) → u.zIdx = offset := by
      intro u hu
      rcases List.mem_filterMap.mp hu with ⟨ij, _, hopt⟩
      cases hsh : cellShell p R ε (pts ij) ⟨0, coord⟩ with
      | none => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; rfl
      | some e => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; rfl
    exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
      rw [hall _ (List.getElem_mem hi), hall _ (List.getElem_mem hj)]
  | succ ℓ ih =>
    rw [parallelDFSAux_succ]
    dsimp only
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · have hall : ∀ u : ScheduledUpdate n m, u ∈ active.filterMap (fun ij =>
          match cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩ with
          | some e => some (⟨offset, ij, shellWeight ε (some e)⟩ : ScheduledUpdate n m)
          | none => none) → u.zIdx = offset := by
        intro u hu
        rcases List.mem_filterMap.mp hu with ⟨ij, _, hopt⟩
        cases hsh : cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩ with
        | none => rw [hsh] at hopt; simp at hopt
        | some e => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; rfl
      exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
        rw [hall _ (List.getElem_mem hi), hall _ (List.getElem_mem hj)]
    · rw [List.pairwise_flatMap]
      refine ⟨fun res hres => ?_, ?_⟩
      · rcases List.mem_map.mp hres with ⟨idx, _, rfl⟩
        exact ih _ _ _
      · rw [List.pairwise_map]
        have hfin_pw : (List.finRange (2 ^ d)).Pairwise (fun i j => i.val < j.val) :=
          List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
            simp only [List.getElem_finRange]
            exact hab
        refine List.Pairwise.imp (fun {i j} hij => ?_) hfin_pw
        intro u hu v hv
        have hb1 := parallelDFSAux_zIdx_bounds p R ε pts _ _ _ u hu
        have hb2 := parallelDFSAux_zIdx_bounds p R ε pts _ _ _ v hv
        simp only [DyadicCell.child_level, Nat.add_sub_cancel] at hb1 hb2
        have hstep : (i.val + 1) * (2 ^ d) ^ ℓ ≤ j.val * (2 ^ d) ^ ℓ :=
          Nat.mul_le_mul_right _ (by omega)
        linarith
    · intro u hu v hv
      have hu_eq : u.zIdx = offset := by
        rcases List.mem_filterMap.mp hu with ⟨ij, _, hopt⟩
        cases hsh : cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩ with
        | none => rw [hsh] at hopt; simp at hopt
        | some e => rw [hsh] at hopt; obtain rfl := Option.some.inj hopt; rfl
      rcases List.mem_flatMap.mp hv with ⟨res, hres, hv_res⟩
      rcases List.mem_map.mp hres with ⟨idx, _, rfl⟩
      have hb := parallelDFSAux_zIdx_bounds p R ε pts _ _ _ v hv_res
      omega

/-- `parallelDFSActive` emits all updates sorted in non-decreasing z-curve order. -/
theorem parallelDFSActive_sorted {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) (active : List (Fin n × Fin m)) :
    (parallelDFSActive p R ε pts K active).ret.Pairwise (fun u v => u.zIdx ≤ v.zIdx) :=
  parallelDFSAux_sorted p R ε pts ⟨K, fun _ => 0⟩ 0 active

/-- `parallelDFS` emits all updates sorted in non-decreasing z-curve order. -/
theorem parallelDFS_sorted {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) :
    (parallelDFS p R ε pts K).ret.Pairwise (fun u v => u.zIdx ≤ v.zIdx) :=
  parallelDFSActive_sorted p R ε pts K _

/-- Exact work accounting: the work of `parallelDFSAux` equals the sum of `dfsNodes` over all
active node pairs (`main.tex:450-451`). -/
theorem parallelDFSAux_time_eq_sum {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (c : DyadicCell d) (offset : ℕ)
    (active : List (Fin n × Fin m)) :
    (parallelDFSAux p R ε pts c offset active).time =
      (active.map fun ij => dfsNodes p R ε (pts ij) c).sum := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord offset active with
  | zero =>
    rw [parallelDFSAux_zero]
    dsimp only
    have hall : ∀ ij ∈ active, dfsNodes p R ε (pts ij) ⟨0, coord⟩ = 1 := fun ij _ =>
      dfsNodes_zero p R ε (pts ij) coord
    rw [List.sum_eq_length_nsmul _ 1 (by
      intro x hx; rcases List.mem_map.mp hx with ⟨ij, hij, rfl⟩; exact hall ij hij),
      List.length_map, smul_eq_mul, mul_one]
  | succ ℓ ih =>
    rw [parallelDFSAux_succ]
    dsimp only
    rw [List.map_map]
    have hch_eq : ((List.finRange (2 ^ d)).map fun idx =>
        (parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
          (offset + idx.val * (2 ^ d) ^ ℓ)
          (active.filter fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone)).time).sum =
        ((active.filter fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone).map fun ij =>
          ((List.finRange (2 ^ d)).map fun idx =>
            dfsNodes p R ε (pts ij) ((DyadicCell.mk (ℓ + 1) coord).child idx)).sum).sum := by
      have h1 : ∀ idx : Fin (2 ^ d),
          (parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
            (offset + idx.val * (2 ^ d) ^ ℓ)
            (active.filter fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone)).time =
          ((active.filter fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone).map
            fun ij => dfsNodes p R ε (pts ij) ((DyadicCell.mk (ℓ + 1) coord).child idx)).sum :=
        fun idx => ih _ _ _
      simp only [h1]
      generalize active.filter (fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone) = rem
      induction rem with
      | nil => simp
      | cons a t ihr =>
        simp only [List.map_cons, List.sum_cons]
        rw [← ihr]
        clear ihr
        induction List.finRange (2 ^ d) with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.sum_cons]; omega
    change active.length + ((List.finRange (2 ^ d)).map fun idx =>
        (parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
          (offset + idx.val * (2 ^ d) ^ ℓ)
          (active.filter fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone)).time).sum = _
    rw [hch_eq]
    clear hch_eq ih
    induction active with
    | nil => simp
    | cons ij t iht =>
      simp only [List.length_cons, List.filter_cons, List.map_cons, List.sum_cons]
      rw [dfsNodes_succ]
      cases hsh : cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩ with
      | some e =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        omega
      | none =>
        simp only [Option.isNone_none, ↓reduceIte, List.map_cons, List.sum_cons]
        omega

/-- Exact count of emitted updates: `(parallelDFSAux).ret.length` equals the sum of
`(dfsPartition).length` over all active pairs. -/
theorem parallelDFSAux_ret_length_eq_sum {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (c : DyadicCell d) (offset : ℕ)
    (active : List (Fin n × Fin m)) :
    (parallelDFSAux p R ε pts c offset active).ret.length =
      (active.map fun ij => (dfsPartition p R ε (pts ij) c).length).sum := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord offset active with
  | zero =>
    rw [parallelDFSAux_zero]
    dsimp only
    have h1 : ∀ ij : Fin n × Fin m, (dfsPartition p R ε (pts ij) ⟨0, coord⟩).length = 1 := by
      intro ij; rw [dfsPartition_zero]; rfl
    have h2 : (active.filterMap fun ij =>
        match cellShell p R ε (pts ij) ⟨0, coord⟩ with
        | some e => some (⟨offset, ij, shellWeight ε (some e)⟩ : ScheduledUpdate n m)
        | none => some ⟨offset, ij, 0⟩).length = active.length := by
      induction active with
      | nil => simp
      | cons ij t iht =>
        simp only [List.filterMap_cons, List.length_cons]
        cases cellShell p R ε (pts ij) ⟨0, coord⟩ <;> simp [iht]
    rw [h2, List.sum_eq_length_nsmul _ 1 (by
      intro x hx; rcases List.mem_map.mp hx with ⟨ij, _, rfl⟩; exact h1 ij),
      List.length_map, smul_eq_mul, mul_one]
  | succ ℓ ih =>
    rw [parallelDFSAux_succ]
    dsimp only
    rw [List.length_append, List.length_flatMap, List.map_map]
    have hch_eq : ((List.finRange (2 ^ d)).map fun idx =>
        (parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
          (offset + idx.val * (2 ^ d) ^ ℓ)
          (active.filter fun ij =>
            (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone)).ret.length).sum =
        ((active.filter fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone).map fun ij =>
          ((List.finRange (2 ^ d)).map fun idx =>
            (dfsPartition p R ε (pts ij)
              ((DyadicCell.mk (ℓ + 1) coord).child idx)).length).sum).sum := by
      have h1 : ∀ idx : Fin (2 ^ d),
          (parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
            (offset + idx.val * (2 ^ d) ^ ℓ)
            (active.filter fun ij =>
              (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone)).ret.length =
          ((active.filter fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone).map
            fun ij => (dfsPartition p R ε (pts ij)
              ((DyadicCell.mk (ℓ + 1) coord).child idx)).length).sum :=
        fun idx => ih _ _ _
      simp only [h1]
      generalize active.filter (fun ij => (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone) = rem
      induction rem with
      | nil => simp
      | cons a t ihr =>
        simp only [List.map_cons, List.sum_cons]
        rw [← ihr]
        clear ihr
        induction List.finRange (2 ^ d) with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.sum_cons]; omega
    change (active.filterMap _).length + ((List.finRange (2 ^ d)).map fun idx =>
        (parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
          (offset + idx.val * (2 ^ d) ^ ℓ)
          (active.filter fun ij =>
            (cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩).isNone)).ret.length).sum = _
    rw [hch_eq]
    clear hch_eq ih
    induction active with
    | nil => simp
    | cons ij t iht =>
      simp only [List.filterMap_cons, List.filter_cons, List.map_cons, List.sum_cons]
      rw [dfsPartition_succ]
      cases hsh : cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩ with
      | some e =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          List.length_nil]
        omega
      | none =>
        simp only [Option.isNone_none, ↓reduceIte, List.map_cons, List.sum_cons,
          List.length_flatMap]
        omega

/-- Total time and update count of `parallelDFSActive`:
at most `active.length * O_d((1 / ε^d) log 2^K)`. -/
theorem parallelDFSActive_time_le {d n m : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) (active : List (Fin n × Fin m))
    (hpts : ∀ ij ∈ active, ∀ k, -(2 ^ K : ℤ) ≤ pts ij k ∧ pts ij k ≤ 2 * (2 ^ K : ℤ)) :
    ((parallelDFSActive p R ε pts K active).time : ℝ) ≤
      (active.length : ℝ) * (2 * (2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε ^ (d - 1)))) ∧
    ((parallelDFSActive p R ε pts K active).ret.length : ℝ) ≤
      (active.length : ℝ) * (2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε ^ (d - 1))) := by
  unfold parallelDFSActive
  constructor
  · rw [parallelDFSAux_time_eq_sum]
    set B := 2 * (2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
      (shellCountConst d / ε ^ (d - 1)))
    have h1 : ∀ L : List (Fin n × Fin m),
        (∀ ij ∈ L, ∀ k, -(2 ^ K : ℤ) ≤ pts ij k ∧ pts ij k ≤ 2 * (2 ^ K : ℤ)) →
        ((L.map fun ij => dfsNodes p R ε (pts ij) ⟨K, fun _ => 0⟩).sum : ℝ) ≤
          (L.length : ℝ) * B := by
      intro L hL
      induction L with
      | nil => simp
      | cons ij t iht =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
        have hij := dfsUpdatesTimed_time_le hd (p := p) hR hε hε1 K (pts ij)
          (hL ij (List.mem_cons_self ..))
        rw [dfsUpdatesTimed_time] at hij
        have ht := iht fun x hx => hL x (List.mem_cons_of_mem _ hx)
        linarith
    exact h1 active hpts
  · rw [parallelDFSAux_ret_length_eq_sum]
    set B := 2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
      (shellCountConst d / ε ^ (d - 1))
    have h1 : ∀ L : List (Fin n × Fin m),
        (∀ ij ∈ L, ∀ k, -(2 ^ K : ℤ) ≤ pts ij k ∧ pts ij k ≤ 2 * (2 ^ K : ℤ)) →
        ((L.map fun ij => (dfsPartition p R ε (pts ij) ⟨K, fun _ => 0⟩).length).sum : ℝ) ≤
          (L.length : ℝ) * B := by
      intro L hL
      induction L with
      | nil => simp
      | cons ij t iht =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
        have hij := dfsPartition_length_le hd (p := p) hR hε hε1 K (pts ij)
          (hL ij (List.mem_cons_self ..))
        have ht := iht fun x hx => hL x (List.mem_cons_of_mem _ hx)
        linarith
    exact h1 active hpts

/-- Total time and update count of `parallelDFS`: `O_d((nm / ε^d) log (2^K))`
(`main.tex:451`). -/
theorem parallelDFS_time_le {d n m : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ)
    (hpts : ∀ ij k, -(2 ^ K : ℤ) ≤ pts ij k ∧ pts ij k ≤ 2 * (2 ^ K : ℤ)) :
    ((parallelDFS p R ε pts K).time : ℝ) ≤
      (n * m : ℝ) * (2 * (2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε ^ (d - 1)))) ∧
    ((parallelDFS p R ε pts K).ret.length : ℝ) ≤
      (n * m : ℝ) * (2 + (2 / ε * Real.log (2 * (d : ℝ) * ((2 ^ K : ℕ) : ℝ)) + 5) *
        (shellCountConst d / ε ^ (d - 1))) := by
  unfold parallelDFS
  set allPairs := (List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i, j)
  have hall_len : allPairs.length = n * m := by
    simp [allPairs, List.length_flatMap, List.sum_replicate]
  have h := parallelDFSActive_time_le hd (p := p) hR hε hε1 pts K allPairs fun ij _ => hpts ij
  simpa [hall_len, Nat.cast_mul] using h

/-- The weight maintained for node `ij` at z-curve position `z` by applying all updates in `us`
with `u.zIdx ≤ z`. -/
@[expose] def maintainedWeight {n m : ℕ} (us : List (ScheduledUpdate n m)) (z : ℕ)
    (ij : Fin n × Fin m) : ℝ :=
  ((us.filter fun u => u.node = ij ∧ u.zIdx ≤ z).getLast?).elim 0 ScheduledUpdate.weight

/-- Last-update characterization of `maintainedWeight`. -/
theorem maintainedWeight_eq_getLast {n m : ℕ} (us : List (ScheduledUpdate n m)) (z : ℕ)
    (ij : Fin n × Fin m) :
    maintainedWeight us z ij =
      ((us.filter fun u => u.node = ij ∧ u.zIdx ≤ z).getLast?).elim 0 ScheduledUpdate.weight := rfl

/-- Soundness of `parallelDFSAux`: for every active pair `ij` and every z-curve step
`z ∈ [offset, offset + (2^d)^c.level)`, the latest emitted update for `ij` at or before `z`
maintains a `(1 + ε)`-approximation to `‖gridPoint R origin (c.points[z - offset]) -
gridPointInt R origin (pts ij)‖` (`main.tex:386, 449-451`). -/
theorem parallelDFSAux_maintains_approx {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (origin : LpPoint d p)
    (pts : Fin n × Fin m → Fin d → ℤ) (c : DyadicCell d) (offset : ℕ)
    (active : List (Fin n × Fin m)) {ij : Fin n × Fin m} (hij : ij ∈ active)
    (z : ℕ) (hz1 : offset ≤ z) (hz2 : z < offset + (2 ^ d) ^ c.level) :
    let x := c.points[z - offset]'(by rw [c.length_points]; omega)
    let w := maintainedWeight (parallelDFSAux p R ε pts c offset active).ret z ij
    ‖gridPoint R origin x - gridPointInt R origin (pts ij)‖ / (1 + ε) ≤ w ∧
      w ≤ (1 + ε) * ‖gridPoint R origin x - gridPointInt R origin (pts ij)‖ := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord offset active with
  | zero =>
    have hz_eq : z = offset := by simp at hz2; omega
    dsimp only [maintainedWeight]
    rw [parallelDFSAux_zero]
    dsimp only
    let emList : List (ScheduledUpdate n m) := active.filterMap fun ab =>
      match cellShell p R ε (pts ab) ⟨0, coord⟩ with
      | some e => some ⟨offset, ab, shellWeight ε (some e)⟩
      | none => some ⟨offset, ab, 0⟩
    let filtList : List (ScheduledUpdate n m) := emList.filter fun u => u.node = ij ∧ u.zIdx ≤ z
    have hmem_filt : ∀ u ∈ filtList,
        u.weight = shellWeight ε (cellShell p R ε (pts ij) ⟨0, coord⟩) := by
      intro u hu
      have hf := List.mem_filter.mp hu
      have hnode : u.node = ij := (of_decide_eq_true hf.2).1
      rcases List.mem_filterMap.mp hf.1 with ⟨ab, _, hopt⟩
      cases hsh : cellShell p R ε (pts ab) ⟨0, coord⟩ with
      | none =>
        rw [hsh] at hopt
        obtain rfl := Option.some.inj hopt
        dsimp at hnode; subst hnode; simp [hsh, shellWeight_none]
      | some e =>
        rw [hsh] at hopt
        obtain rfl := Option.some.inj hopt
        dsimp at hnode; subst hnode; simp [hsh]
    have hne : filtList ≠ [] := by
      intro hemp
      have hin : (⟨offset, ij, shellWeight ε (cellShell p R ε (pts ij) ⟨0, coord⟩)⟩ :
          ScheduledUpdate n m) ∈ filtList := by
        rw [List.mem_filter]
        refine ⟨List.mem_filterMap.mpr ⟨ij, hij, ?_⟩, decide_eq_true ⟨rfl, hz1⟩⟩
        cases cellShell p R ε (pts ij) ⟨0, coord⟩ <;> simp [shellWeight_none]
      rw [hemp] at hin; simp at hin
    have hlast : (filtList.getLast?).elim 0 ScheduledUpdate.weight =
        shellWeight ε (cellShell p R ε (pts ij) ⟨0, coord⟩) := by
      rw [List.getLast?_eq_some_getLast hne]
      exact hmem_filt _ (List.getLast_mem hne)
    change ‖gridPoint R origin ((DyadicCell.mk 0 coord).points[z - offset]'_) -
        gridPointInt R origin (pts ij)‖ / (1 + ε) ≤
        (filtList.getLast?).elim 0 ScheduledUpdate.weight ∧
      (filtList.getLast?).elim 0 ScheduledUpdate.weight ≤
        (1 + ε) * ‖gridPoint R origin ((DyadicCell.mk 0 coord).points[z - offset]'_) -
          gridPointInt R origin (pts ij)‖
    rw [hlast]
    have hx_eq :
        (DyadicCell.mk 0 coord).points[z - offset]'(by
          rw [DyadicCell.length_points]; simp at hz2 ⊢; omega) = coord := by
      have h0 : z - offset = 0 := by omega
      simp [DyadicCell.points_zero, h0]
    rw [hx_eq]
    have hcw : (⟨0, coord⟩, cellShell p R ε (pts ij) ⟨0, coord⟩) ∈
        dfsPartition p R ε (pts ij) ⟨0, coord⟩ := by
      rw [dfsPartition_zero]; simp
    exact dfsPartition_approx hR hε origin (pts ij) ⟨0, coord⟩ hcw (fun k => by simp)
  | succ ℓ ih =>
    dsimp only [maintainedWeight]
    rw [parallelDFSAux_succ]
    dsimp only
    cases hsh : cellShell p R ε (pts ij) ⟨ℓ + 1, coord⟩ with
    | some e =>
      have hno_child : ∀ u ∈ (((List.finRange (2 ^ d)).map fun idx =>
          parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
            (offset + idx.val * (2 ^ d) ^ ℓ)
            (active.filter fun ab =>
              (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone)).flatMap TimeM.ret),
          u.node ≠ ij := by
        intro u hu heq
        rcases List.mem_flatMap.mp hu with ⟨res, hres, hu_res⟩
        rcases List.mem_map.mp hres with ⟨idx, _, rfl⟩
        have hrem := parallelDFSAux_node_mem p R ε pts _ _ _ u hu_res
        rw [heq] at hrem
        have hnone := (List.mem_filter.mp hrem).2
        simp [hsh] at hnone
      rw [List.filter_append]
      have hfilt_ch : ((((List.finRange (2 ^ d)).map fun idx =>
          parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
            (offset + idx.val * (2 ^ d) ^ ℓ)
            (active.filter fun ab =>
              (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone)).flatMap TimeM.ret).filter
          fun u => u.node = ij ∧ u.zIdx ≤ z) = [] :=
        List.filter_eq_nil_iff.mpr fun u hu => by
          simp only [decide_eq_true_eq, not_and]
          intro hnode _
          exact hno_child u hu hnode
      rw [hfilt_ch, List.append_nil]
      set emFilt : List (ScheduledUpdate n m) := (active.filterMap fun ab =>
        match cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩ with
        | some e' => some ⟨offset, ab, shellWeight ε (some e')⟩
        | none => none).filter
        fun u => u.node = ij ∧ u.zIdx ≤ z
      have hem_ne : emFilt ≠ [] := by
        intro hemp
        have hin : (⟨offset, ij, shellWeight ε (some e)⟩ : ScheduledUpdate n m) ∈ emFilt := by
          rw [List.mem_filter]
          refine ⟨List.mem_filterMap.mpr ⟨ij, hij, by simp [hsh]⟩, decide_eq_true ⟨rfl, hz1⟩⟩
        rw [hemp] at hin; simp at hin
      have hem_w : ∀ u ∈ emFilt, u.weight = shellWeight ε (some e) := by
        intro u hu
        have hf := List.mem_filter.mp hu
        have hnode : u.node = ij := (of_decide_eq_true hf.2).1
        rcases List.mem_filterMap.mp hf.1 with ⟨ab, _, hopt⟩
        cases hsh' : cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩ with
        | none => rw [hsh'] at hopt; simp at hopt
        | some e' =>
          rw [hsh'] at hopt
          obtain rfl := Option.some.inj hopt
          dsimp at hnode; subst hnode
          have : some e' = some e := hsh'.symm.trans hsh
          rw [Option.some.inj this]
      rw [List.getLast?_eq_some_getLast hem_ne]
      dsimp only [Option.elim]
      rw [hem_w _ (List.getLast_mem hem_ne)]
      have hx_in : (DyadicCell.mk (ℓ + 1) coord).contains
          ((DyadicCell.mk (ℓ + 1) coord).points[z - offset]'(by
            rw [DyadicCell.length_points]; omega)) :=
        (DyadicCell.mem_points_iff _ _).mp (List.getElem_mem _)
      have hcw : (⟨ℓ + 1, coord⟩, some e) ∈ dfsPartition p R ε (pts ij) ⟨ℓ + 1, coord⟩ := by
        rw [dfsPartition_succ]; simp [hsh]
      exact dfsPartition_approx hR hε origin (pts ij) ⟨ℓ + 1, coord⟩ hcw hx_in
    | none =>
      simp only at hz2
      set cs := (2 ^ d) ^ ℓ
      have hcs_pos : 0 < cs := by positivity
      set t : ℕ := (z - offset) / cs
      set r : ℕ := (z - offset) % cs
      have hdm : t * cs + r = z - offset := by
        dsimp [t, r]; rw [mul_comm]; exact Nat.div_add_mod (z - offset) cs
      have ht : t < 2 ^ d := by
        have hpow : (2 ^ d) ^ (ℓ + 1) = cs * 2 ^ d := pow_succ _ _
        have : z - offset < cs * 2 ^ d := by omega
        exact Nat.div_lt_of_lt_mul this
      have hr : r < cs := Nat.mod_lt _ hcs_pos
      have hrem_in : ij ∈ active.filter fun ab =>
          (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone :=
        List.mem_filter.mpr ⟨hij, by simp [hsh]⟩
      have htz1 : offset + t * cs ≤ z := by omega
      have htz2 : z < offset + t * cs + cs := by omega
      have hz_sub : z - (offset + t * cs) = r := by omega
      have hfilt_eq :
          ((active.filterMap (fun ab =>
            match cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩ with
            | some e' => some (⟨offset, ab, shellWeight ε (some e')⟩ : ScheduledUpdate n m)
            | none => none) ++
          (((List.finRange (2 ^ d)).map fun idx =>
            parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
              (offset + idx.val * cs)
              (active.filter fun ab =>
                (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone)).flatMap TimeM.ret)).filter
            fun u => u.node = ij ∧ u.zIdx ≤ z).getLast? =
          (((parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child ⟨t, ht⟩)
            (offset + t * cs)
            (active.filter fun ab =>
              (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone)).ret).filter
            fun u => u.node = ij ∧ u.zIdx ≤ z).getLast? := by
        have hch_t_ne :
            (((parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child ⟨t, ht⟩)
              (offset + t * cs)
              (active.filter fun ab =>
                (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone)).ret).filter
              fun u => u.node = ij ∧ u.zIdx ≤ z) ≠ [] := by
          have hex : ∀ (c' : DyadicCell d) (off' : ℕ) (act' : List (Fin n × Fin m)),
              ij ∈ act' → ∃ u ∈ (parallelDFSAux p R ε pts c' off' act').ret,
                u.node = ij ∧ u.zIdx = off' := by
            intro c'
            rcases c' with ⟨m', crd'⟩
            induction m' generalizing crd' with
            | zero =>
              intro off' act' hij'
              rw [parallelDFSAux_zero]; dsimp only
              refine ⟨⟨off', ij, shellWeight ε (cellShell p R ε (pts ij) ⟨0, crd'⟩)⟩, ?_,
                rfl, rfl⟩
              exact List.mem_filterMap.mpr ⟨ij, hij', by
                cases cellShell p R ε (pts ij) ⟨0, crd'⟩ <;> simp [shellWeight_none]⟩
            | succ m'' ihm' =>
              intro off' act' hij'
              rw [parallelDFSAux_succ]; dsimp only
              cases hsh' : cellShell p R ε (pts ij) ⟨m'' + 1, crd'⟩ with
              | some e' =>
                refine ⟨⟨off', ij, shellWeight ε (some e')⟩, List.mem_append_left _ ?_, rfl, rfl⟩
                exact List.mem_filterMap.mpr ⟨ij, hij', by simp [hsh']⟩
              | none =>
                let c0 := (DyadicCell.mk (m'' + 1) crd').child ⟨0, by positivity⟩
                obtain ⟨u, hu, hnode, hz'⟩ := ihm' c0.coord off'
                  (act'.filter fun ab => (cellShell p R ε (pts ab) ⟨m'' + 1, crd'⟩).isNone)
                  (List.mem_filter.mpr ⟨hij', by simp [hsh']⟩)
                refine ⟨u, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ?_, hu⟩), hnode, hz'⟩
                have h0 : ⟨0, by positivity⟩ ∈ List.finRange (2 ^ d) := List.mem_finRange _
                exact List.mem_map.mpr ⟨⟨0, by positivity⟩, h0, by
                  have hc0 : c0 = ⟨m'', c0.coord⟩ :=
                    DyadicCell.ext (by simp [c0, DyadicCell.child_level]) rfl
                  simp only [zero_mul, add_zero]
                  exact congrArg (fun cell => parallelDFSAux p R ε pts cell off' _) hc0⟩
          obtain ⟨u, hu, hnode, hz'⟩ := hex _ (offset + t * cs) _ hrem_in
          intro hemp
          have hin : u ∈ ((parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child ⟨t, ht⟩)
              (offset + t * cs)
              (active.filter fun ab =>
                (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone)).ret).filter
              fun u => u.node = ij ∧ u.zIdx ≤ z :=
            List.mem_filter.mpr ⟨hu, decide_eq_true ⟨hnode, hz' ▸ htz1⟩⟩
          rw [hemp] at hin; simp at hin
        have hfin_split : List.finRange (2 ^ d) =
            (List.finRange (2 ^ d)).take t ++ [⟨t, ht⟩] ++ (List.finRange (2 ^ d)).drop (t +
              1) := by
          have h1 := (List.take_append_drop t (List.finRange (2 ^ d))).symm
          have h2 : (List.finRange (2 ^ d)).drop t =
              ⟨t, ht⟩ :: (List.finRange (2 ^ d)).drop (t + 1) := by
            have hlt : t < (List.finRange (2 ^ d)).length := by simpa using ht
            rw [List.drop_eq_getElem_cons hlt]
            simp
          conv_lhs => rw [h1, h2]
          rw [List.append_assoc, List.singleton_append]
        have hpost_empty : ∀ idx ∈ (List.finRange (2 ^ d)).drop (t + 1),
            ((parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
              (offset + idx.val * cs)
              (active.filter fun ab =>
                (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone)).ret.filter
              fun u => u.node = ij ∧ u.zIdx ≤ z) = [] := by
          intro idx hidx
          rw [List.mem_iff_getElem] at hidx
          rcases hidx with ⟨a, ha, rfl⟩
          rw [List.getElem_drop, List.getElem_finRange]
          refine List.filter_eq_nil_iff.mpr fun u hu => ?_
          simp only [decide_eq_true_eq, not_and]
          intro _ hle
          have hb := (parallelDFSAux_zIdx_bounds p R ε pts _ _ _ u hu).1
          simp only [Fin.val_cast] at hb
          have hmul : (t + 1) * cs ≤ (t + 1 + a) * cs := Nat.mul_le_mul_right cs (by omega)
          have h1 : offset + (t + 1) * cs ≤ z := by linarith
          have h2 : offset + t * cs + cs = offset + (t + 1) * cs := by ring
          omega
        conv_lhs => rw [hfin_split]
        simp only [List.map_append, List.flatMap_append, List.filter_append, List.map_singleton,
          List.flatMap_singleton]
        have hpost_nil : ((((List.finRange (2 ^ d)).drop (t + 1)).map fun idx =>
            parallelDFSAux p R ε pts ((DyadicCell.mk (ℓ + 1) coord).child idx)
              (offset + idx.val * cs)
              (active.filter fun ab =>
                (cellShell p R ε (pts ab) ⟨ℓ + 1, coord⟩).isNone)).flatMap TimeM.ret).filter
            (fun u => u.node = ij ∧ u.zIdx ≤ z) = [] := by
          rw [List.filter_flatMap]
          refine List.flatMap_eq_nil_iff.mpr fun res hres => ?_
          rcases List.mem_map.mp hres with ⟨idx, hidx, rfl⟩
          exact hpost_empty idx hidx
        rw [hpost_nil, List.append_nil, ← List.append_assoc,
          List.getLast?_append_of_ne_nil _ hch_t_ne]
      rw [hfilt_eq]
      have hx_child :
          (DyadicCell.mk (ℓ + 1) coord).points[z - offset]'(by
            rw [DyadicCell.length_points]; dsimp only; omega) =
          ((DyadicCell.mk (ℓ + 1) coord).child ⟨t, ht⟩).points[z - (offset + t * cs)]'(by
            rw [DyadicCell.length_points, DyadicCell.child_level, Nat.add_sub_cancel]
            omega) := by
        let blocks := (List.finRange (2 ^ d)).map fun idx =>
          ((DyadicCell.mk (ℓ + 1) coord).child idx).points
        have hbl : ∀ l ∈ blocks, l.length = cs := by
          intro l hl; rcases List.mem_map.mp hl with ⟨idx, _, rfl⟩
          simp [DyadicCell.length_points, DyadicCell.child_level, cs]
        have hpts : (DyadicCell.mk (ℓ + 1) coord).points = blocks.flatten := by
          rw [DyadicCell.points_succ]; rfl
        have hget := flatten_getElem_of_uniform_length blocks cs hbl t r
          (by simpa [blocks] using ht) hr
        have h1 : (DyadicCell.mk (ℓ + 1) coord).points[z - offset]'(by
            rw [DyadicCell.length_points]; dsimp only; omega) =
            blocks.flatten[t * cs + r]'(by
              have : blocks.flatten.length = (2 ^ d) ^ (ℓ + 1) := by
                rw [← hpts, DyadicCell.length_points]
              rw [this, hdm]; omega) := by
          congr 1
          exact hdm.symm
        rw [h1, hget]
        simp only [blocks, List.getElem_map, List.getElem_finRange]
        congr 1
        exact hz_sub.symm
      rw [hx_child]
      exact ih (offset + t * cs) _ hrem_in htz1
        (((DyadicCell.mk (ℓ + 1) coord).child ⟨t, ht⟩).coord) htz2

/-- Every active node `ij ∈ active` receives an initial update at `zIdx = offset`. -/
theorem parallelDFSAux_exists_zIdx_eq_offset {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (c : DyadicCell d) (offset : ℕ)
    (active : List (Fin n × Fin m)) {ij : Fin n × Fin m} (hij : ij ∈ active) :
    ∃ u ∈ (parallelDFSAux p R ε pts c offset active).ret,
      u.node = ij ∧ u.zIdx = offset := by
  rcases c with ⟨m', crd'⟩
  induction m' generalizing crd' offset active with
  | zero =>
    rw [parallelDFSAux_zero]; dsimp only
    refine ⟨⟨offset, ij, shellWeight ε (cellShell p R ε (pts ij) ⟨0, crd'⟩)⟩, ?_, rfl, rfl⟩
    exact List.mem_filterMap.mpr ⟨ij, hij, by
      cases cellShell p R ε (pts ij) ⟨0, crd'⟩ <;> simp [shellWeight_none]⟩
  | succ m'' ihm' =>
    rw [parallelDFSAux_succ]; dsimp only
    cases hsh' : cellShell p R ε (pts ij) ⟨m'' + 1, crd'⟩ with
    | some e' =>
      refine ⟨⟨offset, ij, shellWeight ε (some e')⟩, List.mem_append_left _ ?_, rfl, rfl⟩
      exact List.mem_filterMap.mpr ⟨ij, hij, by simp [hsh']⟩
    | none =>
      let c0 := (DyadicCell.mk (m'' + 1) crd').child ⟨0, by positivity⟩
      obtain ⟨u, hu, hnode, hz'⟩ := ihm' offset
        (active.filter fun ab => (cellShell p R ε (pts ab) ⟨m'' + 1, crd'⟩).isNone)
        (List.mem_filter.mpr ⟨hij, by simp [hsh']⟩) c0.coord
      refine ⟨u, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ?_, hu⟩), hnode, hz'⟩
      have h0 : ⟨0, by positivity⟩ ∈ List.finRange (2 ^ d) := List.mem_finRange _
      exact List.mem_map.mpr ⟨⟨0, by positivity⟩, h0, by
        have hc0 : c0 = ⟨m'', c0.coord⟩ :=
          DyadicCell.ext (by simp [c0, DyadicCell.child_level]) rfl
        simp only [zero_mul, add_zero]
        exact congrArg (fun cell => parallelDFSAux p R ε pts cell offset _) hc0⟩

/-- Every update emitted by `parallelDFSActive` has non-negative weight when `0 ≤ ε`. -/
theorem parallelDFSActive_weight_nonneg {d n m : ℕ} (p : ℝ≥0∞) (R : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) (active : List (Fin n × Fin m)) :
    ∀ u ∈ (parallelDFSActive p R ε pts K active).ret, 0 ≤ u.weight :=
  parallelDFSAux_weight_nonneg p R hε pts ⟨K, fun _ => 0⟩ 0 active

/-- Every update emitted by `parallelDFSActive` refers to a node in `active`. -/
theorem parallelDFSActive_node_mem {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) (active : List (Fin n × Fin m)) :
    ∀ u ∈ (parallelDFSActive p R ε pts K active).ret, u.node ∈ active :=
  parallelDFSAux_node_mem p R ε pts ⟨K, fun _ => 0⟩ 0 active

/-- Every active node `ij ∈ active` receives an initial update at `zIdx = 0` in
`parallelDFSActive`. -/
theorem parallelDFSActive_exists_zIdx_eq_zero {d n m : ℕ} (p : ℝ≥0∞) (R ε : ℝ)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) (active : List (Fin n × Fin m))
    {ij : Fin n × Fin m} (hij : ij ∈ active) :
    ∃ u ∈ (parallelDFSActive p R ε pts K active).ret,
      u.node = ij ∧ u.zIdx = 0 :=
  parallelDFSAux_exists_zIdx_eq_offset p R ε pts ⟨K, fun _ => 0⟩ 0 active hij

/-- Soundness of `parallelDFSActive` at the root cell `⟨K, 0⟩`. -/
theorem parallelDFSActive_maintains_approx {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (origin : LpPoint d p)
    (pts : Fin n × Fin m → Fin d → ℤ) (K : ℕ) (active : List (Fin n × Fin m))
    {ij : Fin n × Fin m} (hij : ij ∈ active) (z : ℕ) (hz : z < (2 ^ d) ^ K) :
    let root : DyadicCell d := ⟨K, fun _ => 0⟩
    let x := root.points[z]'(by simpa [DyadicCell.length_points] using hz)
    let w := maintainedWeight (parallelDFSActive p R ε pts K active).ret z ij
    ‖gridPoint R origin x - gridPointInt R origin (pts ij)‖ / (1 + ε) ≤ w ∧
      w ≤ (1 + ε) * ‖gridPoint R origin x - gridPointInt R origin (pts ij)‖ := by
  simpa [parallelDFSActive] using
    parallelDFSAux_maintains_approx hR hε origin pts ⟨K, fun _ => 0⟩ 0 active hij z (Nat.zero_le z)
      (by simpa using hz)

end Papers.arxiv_2203_07898
