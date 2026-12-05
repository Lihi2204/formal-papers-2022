module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08039.WhitneySubdivision

/-!
# Triadic Whitney Subdivision of the Unit Cube

Formalization of the unit cube generalized Whitney subdivision (, Section 4)
of Shusen Ding, Dylan Helliwell, Gavin Pandya, and Arya Yae, *Further Study on Domains and
Quasihyperbolic Distances*, `arXiv:2207.08039v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.unitCube`, `Papers.arxiv_2207_08039.unitCubeCenter`,
  `Papers.arxiv_2207_08039.unitCubeCenterBox`,
  `Papers.arxiv_2207_08039.unitCubeSubdivision`: the open unit cube $(0, 1)^n$, its center, the
  central layer-$0$ cube $[1/4, 3/4]^n$, and its explicit triadic generalized Whitney subdivision.
* `Papers.arxiv_2207_08039.isGeneralizedWhitneySubdivision_unitCube`: proof that
  `unitCubeSubdivision n` is a generalized Whitney subdivision of `unitCube n` with distance factor
  $2\sqrt{n}$ for every $n \ge 1$.
* `Papers.arxiv_2207_08039.volume_subdivisionLayer_unitCube_le`: layer measure estimate
  $\mathrm{volume}(L_j) \le n \cdot 3^{-j}$ for every $j \ge 0$ and $n \ge 1$.
* `Papers.arxiv_2207_08039.integral_quasihyperbolicDist_unitCube_le`,
  `Papers.arxiv_2207_08039.integral_quasihyperbolicDist_unitCube_lt_top`,
  `Papers.arxiv_2207_08039.isLsAveraging_unitCube`: quantitative $L^s$ quasihyperbolic bound,
  finiteness for all $s \ge 1$, and deduction that $(0, 1)^n$ is an $L^s$-averaging domain.

## Source correspondence

* Section 4 ( and  of
  `domains.tex`):
  `unitCube`, `unitCubeSubdivision`, `isGeneralizedWhitneySubdivision_unitCube`,
  `volume_subdivisionLayer_unitCube_le`, `integral_quasihyperbolicDist_unitCube_le`,
  `integral_quasihyperbolicDist_unitCube_lt_top`, `isLsAveraging_unitCube`.

## Formalization Notes

* A concrete counterexample witnessing the Section 4 measure-zero base-piece erratum is proved in
  `Papers.arxiv_2207_08039.WhitneyErrata`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_08039

/-! ### 1. Open Unit Cube and Triadic Subdivision -/

section UnitCubeGeometry

/-- The open unit cube `(0, 1)ⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  openBox (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (n : ℕ) :
    unitCube n = openBox (fun _ ↦ 0) (fun _ ↦ 1) :=
  rfl

/-- Membership characterization of `unitCube`. -/
@[simp, grind =]
theorem mem_unitCube {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ unitCube n ↔ ∀ i : Fin n, 0 < z i ∧ z i < 1 :=
  Iff.rfl

/-- `unitCube n` is open. -/
theorem isOpen_unitCube (n : ℕ) : IsOpen (unitCube n) :=
  isOpen_openBox _ _

/-- `unitCube n` is convex. -/
theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]
      exact hyi.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hxi.1) (mul_nonneg hb hyi.1.le)
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]
      exact hyi.2
    · have h1 : a * x i < a := mul_lt_of_lt_one_right ha_pos hxi.2
      have h2 : b * y i ≤ b := mul_le_of_le_one_right hb hyi.2.le
      linarith

/-- `unitCube n` is bounded. -/
theorem isBounded_unitCube (n : ℕ) : Bornology.IsBounded (unitCube n) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨√n, fun z hz ↦ ?_⟩
  have hz_box : z ∈ closedBox (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ 1) :=
    openBox_subset_closedBox _ _ hz
  have h0_box : (0 : EuclideanSpace ℝ (Fin n)) ∈
      closedBox (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ 1) :=
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  simpa only [dist_zero_right, mul_one] using
    dist_le_of_mem_closedBox zero_le_one (fun _ ↦ by norm_num) hz_box h0_box

/-- The center point `(1/2, ..., 1/2)` of `unitCube n`. -/
noncomputable def unitCubeCenter (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ 1 / 2)

/-- Coordinate evaluation of `unitCubeCenter`. -/
@[simp, grind =]
theorem unitCubeCenter_apply (n : ℕ) (i : Fin n) :
    unitCubeCenter n i = 1 / 2 :=
  rfl

/-- `unitCubeCenter n` belongs to `unitCube n`. -/
theorem unitCubeCenter_mem (n : ℕ) : unitCubeCenter n ∈ unitCube n := fun _ ↦ by
  simp only [unitCubeCenter_apply]
  constructor <;> norm_num

/-- `unitCube n` is nonempty. -/
theorem unitCube_nonempty (n : ℕ) : (unitCube n).Nonempty :=
  ⟨unitCubeCenter n, unitCubeCenter_mem n⟩

/-- `unitCube n` is connected. -/
theorem isConnected_unitCube (n : ℕ) : IsConnected (unitCube n) :=
  ((convex_unitCube n).isPathConnected (unitCube_nonempty n)).isConnected

/-- For `1 ≤ n`, `(unitCube n)ᶜ` is nonempty. -/
theorem unitCube_compl_nonempty {n : ℕ} (hn : 1 ≤ n) : (unitCube n)ᶜ.Nonempty := by
  refine ⟨0, fun h ↦ ?_⟩
  have h0 := (mem_unitCube.mp h ⟨0, hn⟩).1
  simp only [PiLp.zero_apply, lt_self_iff_false] at h0

/-- Lebesgue volume of `unitCube n` is `1`. -/
theorem volume_unitCube (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitCube n) = 1 := by
  rw [unitCube_def, volume_openBox]
  simp

/-- Closed box `∏ i, [c i, c i + s]` with uniform side length `s`. -/
def isoBox {n : ℕ} (c : Fin n → ℝ) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBox c (fun i ↦ c i + s)

lemma isoBox_nonempty {n : ℕ} (c : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (isoBox c s).Nonempty :=
  ⟨WithLp.toLp 2 c, fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right hs⟩⟩

lemma isClosed_isoBox {n : ℕ} (c : Fin n → ℝ) (s : ℝ) : IsClosed (isoBox c s) :=
  isClosed_closedBox _ _

lemma convex_isoBox {n : ℕ} (c : Fin n → ℝ) (s : ℝ) : Convex ℝ (isoBox c s) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · calc c i = a * c i + b * c i := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.1 ha) (mul_le_mul_of_nonneg_left hyi.1 hb)
  · calc a * x i + b * y i ≤ a * (c i + s) + b * (c i + s) :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha) (mul_le_mul_of_nonneg_left hyi.2 hb)
      _ = c i + s := by rw [← add_mul, hab, one_mul]

lemma volume_isoBox {n : ℕ} (c : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (isoBox c s) = ENNReal.ofReal (s ^ n) := by
  rw [isoBox, volume_closedBox]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_fin]
  rw [ENNReal.ofReal_pow hs]

lemma diam_isoBox_eq {n : ℕ} (c : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Metric.diam (isoBox c s) = √n * s := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg (Real.sqrt_nonneg n) hs) fun x hx y hy ↦ ?_
    exact dist_le_of_mem_closedBox hs (fun _ ↦ by ring_nf; rfl) hx hy
  · let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
    let b : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ c i + s)
    have ha : a ∈ isoBox c s := fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right hs⟩
    have hb : b ∈ isoBox c s := fun _ ↦ ⟨le_add_of_nonneg_right hs, le_rfl⟩
    have hdist : dist a b = √n * s := by
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin n, dist (a i) (b i) ^ 2 = n * s ^ 2 := by
        have hterm : ∀ i : Fin n, dist (a i) (b i) ^ 2 = s ^ 2 := fun i ↦ by
          simp [a, b, abs_of_nonneg hs]
        simp [hterm]
      rw [hsum, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hs]
    have hbdd : Bornology.IsBounded (isoBox c s) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨‖a‖ + √n * s, fun z hz ↦ ?_⟩
      have hzd : dist z a ≤ √n * s :=
        dist_le_of_mem_closedBox hs (fun _ ↦ by ring_nf; rfl) hz ha
      calc ‖z‖ ≤ ‖a‖ + dist z a := by
            rw [← dist_zero_right, ← dist_zero_right]
            linarith [dist_triangle z a 0]
        _ ≤ ‖a‖ + √n * s := add_le_add_right hzd (‖a‖)
    exact hdist ▸ Metric.dist_le_diam_of_mem hbdd ha hb

/-- Side length `1 / (2 * 3^j)` of cubes in the `j`-th triadic layer. -/
noncomputable def triadicSide (j : ℕ) : ℝ :=
  1 / (2 * (3 : ℝ) ^ j)

/-- Definitional unfolding of `triadicSide`. -/
theorem triadicSide_def (j : ℕ) : triadicSide j = 1 / (2 * (3 : ℝ) ^ j) := rfl

lemma triadicSide_pos (j : ℕ) : 0 < triadicSide j := by
  dsimp [triadicSide]; positivity

/-- Inner offset `1 / (4 * 3^j)` from the boundary of `(0, 1)ⁿ` to the `j`-th shell. -/
noncomputable def triadicOffset (j : ℕ) : ℝ :=
  1 / (4 * (3 : ℝ) ^ j)

/-- Definitional unfolding of `triadicOffset`. -/
theorem triadicOffset_def (j : ℕ) : triadicOffset j = 1 / (4 * (3 : ℝ) ^ j) := rfl

lemma triadicOffset_pos (j : ℕ) : 0 < triadicOffset j := by
  dsimp [triadicOffset]; positivity

lemma triadicOffset_succ_add_side (j : ℕ) :
    triadicOffset (j + 1) + triadicSide (j + 1) = triadicOffset j := by
  dsimp [triadicOffset, triadicSide]
  rw [pow_succ]
  ring

/-- Number of subintervals of side `triadicSide j` along one edge of the `j`-th shell box:
`e_j = 2 * 3^j - 1`. -/
def triadicEdgeCount (j : ℕ) : ℕ :=
  2 * 3 ^ j - 1

lemma triadicEdgeCount_pos (j : ℕ) : 0 < triadicEdgeCount j := by
  dsimp [triadicEdgeCount]
  have h := Nat.one_le_pow j 3 (by decide)
  omega

private lemma triadicEdgeCount_eq (j : ℕ) :
    (triadicEdgeCount j : ℝ) * triadicSide j = 1 - 2 * triadicOffset j := by
  have hge : 1 ≤ 2 * 3 ^ j := by
    have h := Nat.one_le_pow j 3 (by decide)
    omega
  rw [triadicEdgeCount, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_pow]
  norm_num [triadicSide, triadicOffset]
  have hp : (3 : ℝ) ^ j ≠ 0 := by positivity
  field_simp
  ring

private lemma triadicEdgeCount_succ (j : ℕ) :
    triadicEdgeCount (j + 1) = 3 * triadicEdgeCount j + 2 := by
  dsimp [triadicEdgeCount]
  have h := Nat.one_le_pow j 3 (by decide)
  rw [pow_succ']
  omega

/-- Coordinate start of the `k`-th subinterval in layer `j`. -/
noncomputable def triadicCoord (j k : ℕ) : ℝ :=
  triadicOffset j + (k : ℝ) * triadicSide j

/-- Definitional unfolding of `triadicCoord`. -/
theorem triadicCoord_def (j k : ℕ) :
    triadicCoord j k = triadicOffset j + (k : ℝ) * triadicSide j :=
  rfl

lemma triadicCoord_last (j : ℕ) :
    triadicCoord j (triadicEdgeCount j) = 1 - triadicOffset j := by
  rw [triadicCoord, triadicEdgeCount_eq]
  ring

private lemma triadicCoord_succ_mul_three (j k : ℕ) :
    triadicCoord (j + 1) (3 * k + 1) = triadicCoord j k := by
  dsimp [triadicCoord, triadicOffset, triadicSide]
  rw [pow_succ]
  push_cast
  ring

/-- A multi-index `κ : Fin n → Fin (triadicEdgeCount j)` is on the outer boundary shell of layer
`j` when `j = 0` or at least one coordinate equals `0` or `triadicEdgeCount j - 1`. -/
def IsShellIndex {n : ℕ} (j : ℕ) (κ : Fin n → Fin (triadicEdgeCount j)) : Prop :=
  j = 0 ∨ ∃ i : Fin n, (κ i).1 = 0 ∨ (κ i).1 = triadicEdgeCount j - 1

instance {n j : ℕ} : DecidablePred (IsShellIndex (n := n) j) := by
  intro κ
  unfold IsShellIndex
  infer_instance

/-- The cube in `(0, 1)ⁿ` indexed by `(j, κ)`. -/
noncomputable def unitCubeCell {n : ℕ} (j : ℕ)
    (κ : Fin n → Fin (triadicEdgeCount j)) : Set (EuclideanSpace ℝ (Fin n)) :=
  isoBox (fun i ↦ triadicCoord j (κ i).1) (triadicSide j)

/-- Definitional unfolding of `unitCubeCell`. -/
theorem unitCubeCell_def {n : ℕ} (j : ℕ) (κ : Fin n → Fin (triadicEdgeCount j)) :
    unitCubeCell j κ = isoBox (fun i ↦ triadicCoord j (κ i).1) (triadicSide j) :=
  rfl

/-- Membership characterization of `unitCubeCell`. -/
@[simp, grind =]
theorem mem_unitCubeCell {n j : ℕ} {κ : Fin n → Fin (triadicEdgeCount j)}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ unitCubeCell j κ ↔
      ∀ i : Fin n, triadicCoord j (κ i).1 ≤ z i ∧ z i ≤ triadicCoord j (κ i).1 + triadicSide j :=
  Iff.rfl

/-- Layer-0 cube `[1/4, 3/4]ⁿ`. -/
noncomputable def unitCubeCenterBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBox (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4)

/-- Definitional unfolding of `unitCubeCenterBox`. -/
theorem unitCubeCenterBox_def (n : ℕ) :
    unitCubeCenterBox n = closedBox (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4) :=
  rfl

lemma unitCubeCell_zero_eq (n : ℕ) (κ : Fin n → Fin (triadicEdgeCount 0)) :
    unitCubeCell 0 κ = unitCubeCenterBox n := by
  ext z
  simp only [mem_unitCubeCell, unitCubeCenterBox_def, mem_closedBox]
  refine forall_congr' fun i ↦ ?_
  have hk0 : (κ i).1 = 0 := by have := (κ i).isLt; dsimp [triadicEdgeCount] at this; omega
  rw [hk0]
  norm_num [triadicCoord, triadicOffset, triadicSide]

/-- Explicit triadic generalized Whitney subdivision of `unitCube n`. -/
def unitCubeSubdivision (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {S | ∃ (j : ℕ) (κ : Fin n → Fin (triadicEdgeCount j)), IsShellIndex j κ ∧ S = unitCubeCell j κ}

/-- `unitCubeCenterBox n` belongs to `unitCubeSubdivision n`. -/
theorem unitCubeCenterBox_mem_unitCubeSubdivision (n : ℕ) :
    unitCubeCenterBox n ∈ unitCubeSubdivision n := by
  let κ₀ : Fin n → Fin (triadicEdgeCount 0) := fun _ ↦ ⟨0, triadicEdgeCount_pos 0⟩
  exact ⟨0, κ₀, Or.inl rfl, (unitCubeCell_zero_eq n κ₀).symm⟩

/-- `unitCubeCenter n` belongs to `unitCubeCenterBox n`. -/
theorem unitCubeCenter_mem_unitCubeCenterBox (n : ℕ) :
    unitCubeCenter n ∈ unitCubeCenterBox n := fun _ ↦ by
  simp only [unitCubeCenter_apply]
  constructor <;> norm_num

private lemma unitCubeCell_subset_shell {n j : ℕ}
    {κ : Fin n → Fin (triadicEdgeCount j)} :
    unitCubeCell j κ ⊆
      closedBox (fun _ ↦ triadicOffset j) (fun _ ↦ 1 - triadicOffset j) := by
  intro z hz i
  have hzi := mem_unitCubeCell.mp hz i
  have hk_lt : (κ i).1 < triadicEdgeCount j := (κ i).isLt
  have hk_le : (κ i).1 + 1 ≤ triadicEdgeCount j := hk_lt
  have hlo : triadicOffset j ≤ triadicCoord j (κ i).1 := by
    rw [triadicCoord]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (triadicSide_pos j).le)
  have hhi : triadicCoord j (κ i).1 + triadicSide j ≤ 1 - triadicOffset j := by
    rw [← triadicCoord_last j, triadicCoord, triadicCoord]
    have h1 : ((κ i).1 : ℝ) * triadicSide j + triadicSide j =
        (((κ i).1 + 1 : ℕ) : ℝ) * triadicSide j := by
      push_cast; ring
    have h2 : (((κ i).1 + 1 : ℕ) : ℝ) * triadicSide j ≤
        (triadicEdgeCount j : ℝ) * triadicSide j :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) (triadicSide_pos j).le
    linarith
  exact ⟨hlo.trans hzi.1, hzi.2.trans hhi⟩

private lemma unitCubeCell_subset_unitCube {n j : ℕ}
    {κ : Fin n → Fin (triadicEdgeCount j)} :
    unitCubeCell j κ ⊆ unitCube n := by
  intro z hz i
  have hsh := unitCubeCell_subset_shell hz i
  have hoff := triadicOffset_pos j
  exact ⟨hoff.trans_le hsh.1, lt_of_le_of_lt hsh.2 (by linarith)⟩

private lemma boundaryDist_unitCube_ge {n : ℕ} (hn : 1 ≤ n) {z : EuclideanSpace ℝ (Fin n)}
    {δ : ℝ} (hδ : ∀ i : Fin n, δ ≤ z i ∧ z i ≤ 1 - δ) :
    δ ≤ boundaryDist (unitCube n) z := by
  rw [boundaryDist_def, Metric.le_infDist (unitCube_compl_nonempty hn)]
  intro w hw
  by_contra! hlt
  have hw_mem : w ∈ unitCube n := fun i ↦ by
    have hdist_i : |w i - z i| ≤ dist w z := by
      have hsq : (w i - z i) ^ 2 ≤ ∑ k : Fin n, dist (w k) (z k) ^ 2 := by
        simpa only [Real.dist_eq, sq_abs] using
          Finset.single_le_sum (fun k _ ↦ sq_nonneg (dist (w k) (z k))) (Finset.mem_univ i)
      have hnorm : |w i - z i| ≤ √(∑ k : Fin n, dist (w k) (z k) ^ 2) := by
        rw [← Real.sqrt_sq (abs_nonneg (w i - z i)), sq_abs]
        exact Real.sqrt_le_sqrt hsq
      rwa [EuclideanSpace.dist_eq]
    have hzw : |z i - w i| < δ := by
      rw [abs_sub_comm, dist_comm] at hdist_i
      exact hdist_i.trans_lt hlt
    rw [abs_lt] at hzw
    have hzi := hδ i
    constructor <;> linarith
  exact hw hw_mem

/-- Helper: a boundary point differing from `z ∈ unitCube n` in a single coordinate `i₀` where
`w i₀ ∈ {0, 1}` lies in `frontier (unitCube n)`. -/
private lemma mem_frontier_unitCube_of_coord_zero {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ unitCube n) (i₀ : Fin n) :
    (WithLp.toLp 2 (fun i ↦ if i = i₀ then 0 else z i)) ∈ frontier (unitCube n) := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 0 else z i)
  rw [(isOpen_unitCube n).frontier_eq]
  refine ⟨?_, fun hw_in ↦ ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then δ else z i)
    refine ⟨u, fun i ↦ ?_, ?_⟩
    · dsimp only [u]; split_ifs
      · exact ⟨hδ_pos, (min_le_right _ _).trans_lt (by norm_num)⟩
      · exact hz i
    · rw [EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin n, dist (w i) (u i) ^ 2 = δ ^ 2 := by
        have h0 : ∀ i : Fin n, i ≠ i₀ → dist (w i) (u i) ^ 2 = 0 := fun i hi ↦ by
          simp [w, u, hi]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ h0 i hi) (by simp)]
        simp [w, u, abs_of_nonneg hδ_pos.le]
      rw [hsum, Real.sqrt_sq hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · have h0 := (mem_unitCube.mp hw_in i₀).1
    dsimp only [w] at h0
    simp at h0

private lemma mem_frontier_unitCube_of_coord_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ unitCube n) (i₀ : Fin n) :
    (WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else z i)) ∈ frontier (unitCube n) := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else z i)
  rw [(isOpen_unitCube n).frontier_eq]
  refine ⟨?_, fun hw_in ↦ ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 - δ else z i)
    refine ⟨u, fun i ↦ ?_, ?_⟩
    · dsimp only [u]; split_ifs
      · exact ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩
      · exact hz i
    · rw [EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin n, dist (w i) (u i) ^ 2 = δ ^ 2 := by
        have h0 : ∀ i : Fin n, i ≠ i₀ → dist (w i) (u i) ^ 2 = 0 := fun i hi ↦ by
          simp [w, u, hi]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ h0 i hi) (by simp)]
        simp [w, u, abs_of_nonneg hδ_pos.le]
      rw [hsum, Real.sqrt_sq hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · have h0 := (mem_unitCube.mp hw_in i₀).2
    dsimp only [w] at h0
    simp at h0

private lemma boundaryDist_unitCube_shell_eq {n j : ℕ} (hn : 1 ≤ n)
    {κ : Fin n → Fin (triadicEdgeCount j)} (hsh : IsShellIndex j κ) :
    subdivisionBoundaryDist (unitCube n) (unitCubeCell j κ) = triadicOffset j := by
  have hne : (unitCubeCell j κ).Nonempty :=
    isoBox_nonempty (fun i ↦ triadicCoord j (κ i).1) (triadicSide_pos j).le
  have hF := frontier_nonempty_of_isOpen (isOpen_unitCube n) (unitCube_nonempty n)
    (unitCube_compl_nonempty hn)
  refine le_antisymm ?_ ?_
  · rcases hsh with rfl | ⟨i₀, hi₀ | hi₀⟩
    · let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
      have hz : z ∈ unitCubeCell 0 κ := by
        rw [unitCubeCell_zero_eq]
        intro _; simp only [z]; constructor <;> norm_num
      have hw_fr := mem_frontier_unitCube_of_coord_zero (unitCubeCell_subset_unitCube hz) ⟨0, hn⟩
      let w : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun i ↦ if i = ⟨0, hn⟩ then 0 else z i)
      have hdist : dist z w = 1 / 4 := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin n, dist (z i) (w i) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
          have h0 : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → dist (z i) (w i) ^ 2 = 0 := fun i hi ↦ by
            simp [w, hi]
          rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi ↦ h0 i hi) (by simp)]
          simp [z, w]
        rw [hsum, Real.sqrt_sq (by norm_num)]
      simpa [triadicOffset] using (subdivisionBoundaryDist_le_dist hz hw_fr).trans_eq hdist
    · let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ triadicCoord j (κ i).1)
      have hz : z ∈ unitCubeCell j κ :=
        mem_unitCubeCell.mpr fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right (triadicSide_pos j).le⟩
      have hw_fr := mem_frontier_unitCube_of_coord_zero (unitCubeCell_subset_unitCube hz) i₀
      let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 0 else z i)
      have hdist : dist z w = triadicOffset j := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin n, dist (z i) (w i) ^ 2 = triadicOffset j ^ 2 := by
          have h0 : ∀ i : Fin n, i ≠ i₀ → dist (z i) (w i) ^ 2 = 0 := fun i hi ↦ by
            simp [w, hi]
          rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ h0 i hi) (by simp)]
          simp [z, w, hi₀, triadicCoord, abs_of_nonneg (triadicOffset_pos j).le]
        rw [hsum, Real.sqrt_sq (triadicOffset_pos j).le]
      exact (subdivisionBoundaryDist_le_dist hz hw_fr).trans_eq hdist
    · let z : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun i ↦ triadicCoord j (κ i).1 + triadicSide j)
      have hz : z ∈ unitCubeCell j κ :=
        mem_unitCubeCell.mpr fun _ ↦ ⟨le_add_of_nonneg_right (triadicSide_pos j).le, le_rfl⟩
      have hzi₀ : z i₀ = 1 - triadicOffset j := by
        have hge : 1 ≤ triadicEdgeCount j := triadicEdgeCount_pos j
        have h1 : triadicCoord j (κ i₀).1 + triadicSide j =
            triadicCoord j (triadicEdgeCount j) := by
          rw [hi₀, triadicCoord, Nat.cast_sub hge, Nat.cast_one]
          dsimp [triadicCoord]; ring
        dsimp only [z]
        rw [h1, triadicCoord_last]
      have hw_fr := mem_frontier_unitCube_of_coord_one (unitCubeCell_subset_unitCube hz) i₀
      let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else z i)
      have hdist : dist z w = triadicOffset j := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin n, dist (z i) (w i) ^ 2 = triadicOffset j ^ 2 := by
          have h0 : ∀ i : Fin n, i ≠ i₀ → dist (z i) (w i) ^ 2 = 0 := fun i hi ↦ by
            simp [w, hi]
          rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ h0 i hi) (by simp)]
          have hz_i0 : dist (z i₀) (w i₀) = triadicOffset j := by
            have hwi₀ : w i₀ = 1 := by simp [w]
            rw [hzi₀, hwi₀, Real.dist_eq,
              show (1 - triadicOffset j) - 1 = -triadicOffset j by ring,
              abs_neg, abs_of_nonneg (triadicOffset_pos j).le]
          rw [hz_i0]
        rw [hsum, Real.sqrt_sq (triadicOffset_pos j).le]
      exact (subdivisionBoundaryDist_le_dist hz hw_fr).trans_eq hdist
  · refine le_subdivisionBoundaryDist hne hF fun x hx y hy ↦ ?_
    have hy_not : y ∉ unitCube n := ((isOpen_unitCube n).frontier_eq ▸ hy).2
    have hbd_x : triadicOffset j ≤ boundaryDist (unitCube n) x :=
      boundaryDist_unitCube_ge hn fun i ↦ unitCubeCell_subset_shell hx i
    exact hbd_x.trans (boundaryDist_le_dist_of_notMem hy_not)

private lemma unitCube_triadic_ratio (j : ℕ) (n : ℕ) :
    √n * triadicSide j = (2 * √n) * triadicOffset j := by
  dsimp [triadicSide, triadicOffset]
  ring

private lemma diam_le_two_sqrt_mul_boundaryDist_unitCube {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S ∈ unitCubeSubdivision n) :
    subdivisionDiam S ≤ (2 * √n) * subdivisionBoundaryDist (unitCube n) S := by
  obtain ⟨j, κ, hsh, rfl⟩ := hS
  rw [subdivisionDiam_def, unitCubeCell_def, diam_isoBox_eq _ (triadicSide_pos j).le,
    ← unitCubeCell_def, boundaryDist_unitCube_shell_eq hn hsh, unitCube_triadic_ratio]

/-- Hyperplane `{z | z i₀ = c₀}` has Lebesgue measure zero in `EuclideanSpace ℝ (Fin n)`. -/
private lemma volume_coordSlice_eq_zero {n : ℕ} (i₀ : Fin n) (c₀ : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {z | z i₀ = c₀} = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) i₀)
  have hH_proper : H ≠ ⊤ := fun htop ↦ by
    have he : EuclideanSpace.single i₀ (1 : ℝ) ∈ H := htop.symm ▸ Submodule.mem_top
    have hval : (EuclideanSpace.projₗ (𝕜 := ℝ) i₀) (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := he
    change (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 0 at hval
    simp only [PiLp.single_apply, ite_true] at hval
    exact one_ne_zero hval
  let v₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ c₀
  have hsub_aff : {z : EuclideanSpace ℝ (Fin n) | z i₀ = c₀} ⊆ (v₀ + ·) '' (H : Set _) := by
    intro z hz
    refine ⟨z - v₀, ?_, add_sub_cancel v₀ z⟩
    change z i₀ - v₀ i₀ = 0
    have hv : v₀ i₀ = c₀ := by simp [v₀]
    rw [hz, hv, sub_self]
  refine measure_mono_null hsub_aff ?_
  rw [image_add_left, measure_preimage_add]
  exact Measure.addHaar_submodule volume H hH_proper

private lemma volume_unitCubeCell_inter_same {n j : ℕ}
    {κ₁ κ₂ : Fin n → Fin (triadicEdgeCount j)} (hne : κ₁ ≠ κ₂) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitCubeCell j κ₁ ∩ unitCubeCell j κ₂) = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hk_ne : (κ₁ i₀).1 ≠ (κ₂ i₀).1 := fun h ↦ hi₀ (Fin.ext h)
  have hle_or : (κ₁ i₀).1 + 1 ≤ (κ₂ i₀).1 ∨ (κ₂ i₀).1 + 1 ≤ (κ₁ i₀).1 := by omega
  rcases hle_or with h12 | h21
  · have hcoord : triadicCoord j (κ₁ i₀).1 + triadicSide j ≤ triadicCoord j (κ₂ i₀).1 := by
      dsimp [triadicCoord]
      have hcast : ((κ₁ i₀).1 : ℝ) * triadicSide j + triadicSide j =
          (((κ₁ i₀).1 + 1 : ℕ) : ℝ) * triadicSide j := by push_cast; ring
      have hle : (((κ₁ i₀).1 + 1 : ℕ) : ℝ) ≤ ((κ₂ i₀).1 : ℝ) := Nat.cast_le.mpr h12
      linarith [mul_le_mul_of_nonneg_right hle (triadicSide_pos j).le]
    have hsub : unitCubeCell j κ₁ ∩ unitCubeCell j κ₂ ⊆
        {z : EuclideanSpace ℝ (Fin n) | z i₀ = triadicCoord j (κ₂ i₀).1} := fun z ⟨hz1, hz2⟩ ↦ by
      have h1 : z i₀ ≤ triadicCoord j (κ₁ i₀).1 + triadicSide j := (mem_unitCubeCell.mp hz1 i₀).2
      have h2 : triadicCoord j (κ₂ i₀).1 ≤ z i₀ := (mem_unitCubeCell.mp hz2 i₀).1
      exact le_antisymm (by linarith) h2
    exact measure_mono_null hsub (volume_coordSlice_eq_zero i₀ _)
  · have hcoord : triadicCoord j (κ₂ i₀).1 + triadicSide j ≤ triadicCoord j (κ₁ i₀).1 := by
      dsimp [triadicCoord]
      have hcast : ((κ₂ i₀).1 : ℝ) * triadicSide j + triadicSide j =
          (((κ₂ i₀).1 + 1 : ℕ) : ℝ) * triadicSide j := by push_cast; ring
      have hle : (((κ₂ i₀).1 + 1 : ℕ) : ℝ) ≤ ((κ₁ i₀).1 : ℝ) := Nat.cast_le.mpr h21
      linarith [mul_le_mul_of_nonneg_right hle (triadicSide_pos j).le]
    have hsub : unitCubeCell j κ₁ ∩ unitCubeCell j κ₂ ⊆
        {z : EuclideanSpace ℝ (Fin n) | z i₀ = triadicCoord j (κ₁ i₀).1} := fun z ⟨hz1, hz2⟩ ↦ by
      have h1 : triadicCoord j (κ₁ i₀).1 ≤ z i₀ := (mem_unitCubeCell.mp hz1 i₀).1
      have h2 : z i₀ ≤ triadicCoord j (κ₂ i₀).1 + triadicSide j := (mem_unitCubeCell.mp hz2 i₀).2
      exact le_antisymm (by linarith) h1
    exact measure_mono_null hsub (volume_coordSlice_eq_zero i₀ _)

private lemma volume_unitCubeCell_inter_lt {n j₁ j₂ : ℕ} (hj : j₁ < j₂)
    {κ₁ : Fin n → Fin (triadicEdgeCount j₁)}
    {κ₂ : Fin n → Fin (triadicEdgeCount j₂)} (hsh₂ : IsShellIndex j₂ κ₂) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (unitCubeCell j₁ κ₁ ∩ unitCubeCell j₂ κ₂) = 0 := by
  have hj₂_pos : 1 ≤ j₂ := by omega
  have hj₁_le : j₁ ≤ j₂ - 1 := by omega
  have hoff_le : triadicOffset (j₂ - 1) ≤ triadicOffset j₁ := by
    dsimp [triadicOffset]
    have hp : (3 : ℝ) ^ j₁ ≤ (3 : ℝ) ^ (j₂ - 1) :=
      pow_le_pow_right₀ (by norm_num) hj₁_le
    have : 4 * (3 : ℝ) ^ j₁ ≤ 4 * (3 : ℝ) ^ (j₂ - 1) := by linarith
    exact one_div_le_one_div_of_le (by positivity) this
  rcases hsh₂ with rfl | ⟨i₀, hi₀ | hi₀⟩
  · omega
  · have htop : triadicCoord j₂ (κ₂ i₀).1 + triadicSide j₂ = triadicOffset (j₂ - 1) := by
      rw [hi₀, triadicCoord]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hsucc : (j₂ - 1) + 1 = j₂ := Nat.sub_add_cancel hj₂_pos
      simpa [hsucc] using triadicOffset_succ_add_side (j₂ - 1)
    have hsub : unitCubeCell j₁ κ₁ ∩ unitCubeCell j₂ κ₂ ⊆
        {z : EuclideanSpace ℝ (Fin n) | z i₀ = triadicOffset (j₂ - 1)} := fun z ⟨hz1, hz2⟩ ↦ by
      have hsh1 : triadicOffset j₁ ≤ z i₀ := (unitCubeCell_subset_shell hz1 i₀).1
      have h2 : z i₀ ≤ triadicCoord j₂ (κ₂ i₀).1 + triadicSide j₂ :=
        (mem_unitCubeCell.mp hz2 i₀).2
      exact le_antisymm (by linarith) (hoff_le.trans hsh1)
    exact measure_mono_null hsub (volume_coordSlice_eq_zero i₀ _)
  · have hbot : triadicCoord j₂ (κ₂ i₀).1 = 1 - triadicOffset (j₂ - 1) := by
      have hge : 1 ≤ triadicEdgeCount j₂ := triadicEdgeCount_pos j₂
      have h1 : triadicCoord j₂ (κ₂ i₀).1 + triadicSide j₂ =
          triadicCoord j₂ (triadicEdgeCount j₂) := by
        rw [hi₀, triadicCoord, Nat.cast_sub hge, Nat.cast_one]
        dsimp [triadicCoord]; ring
      rw [triadicCoord_last] at h1
      have hsucc : (j₂ - 1) + 1 = j₂ := Nat.sub_add_cancel hj₂_pos
      have hadd := triadicOffset_succ_add_side (j₂ - 1)
      rw [hsucc] at hadd
      linarith
    have hsub : unitCubeCell j₁ κ₁ ∩ unitCubeCell j₂ κ₂ ⊆
        {z : EuclideanSpace ℝ (Fin n) | z i₀ = 1 - triadicOffset (j₂ - 1)} := fun z ⟨hz1, hz2⟩ ↦ by
      have hsh1 : z i₀ ≤ 1 - triadicOffset j₁ := (unitCubeCell_subset_shell hz1 i₀).2
      have h2 : triadicCoord j₂ (κ₂ i₀).1 ≤ z i₀ := (mem_unitCubeCell.mp hz2 i₀).1
      exact le_antisymm (by linarith) (by linarith)
    exact measure_mono_null hsub (volume_coordSlice_eq_zero i₀ _)

private lemma closedBox_triadicOffset_subset_union {n : ℕ} (j : ℕ) :
    closedBox (fun _ : Fin n ↦ triadicOffset j) (fun _ ↦ 1 - triadicOffset j) ⊆
      ⋃ (m ≤ j) (κ : Fin n → Fin (triadicEdgeCount m)) (_ : IsShellIndex m κ),
        unitCubeCell m κ := by
  induction j with
  | zero =>
    intro z hz
    let κ₀ : Fin n → Fin (triadicEdgeCount 0) := fun _ ↦ ⟨0, triadicEdgeCount_pos 0⟩
    refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨le_rfl, mem_iUnion.mpr ⟨κ₀,
      mem_iUnion.mpr ⟨Or.inl rfl, ?_⟩⟩⟩⟩
    rw [unitCubeCell_zero_eq]
    intro i
    have hzi := hz i
    dsimp [triadicOffset] at hzi
    constructor <;> linarith
  | succ j ih =>
    intro z hz
    by_cases hinner :
        z ∈ closedBox (fun _ : Fin n ↦ triadicOffset j) (fun _ ↦ 1 - triadicOffset j)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp (ih hinner)
      obtain ⟨hmj, hm'⟩ := mem_iUnion.mp hm
      obtain ⟨κ, hκ⟩ := mem_iUnion.mp hm'
      obtain ⟨hsh, hzκ⟩ := mem_iUnion.mp hκ
      refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmj.trans (Nat.le_succ j),
        mem_iUnion.mpr ⟨κ, mem_iUnion.mpr ⟨hsh, hzκ⟩⟩⟩⟩
    · have hex_idx : ∀ i : Fin n, ∃ k : Fin (triadicEdgeCount (j + 1)),
          triadicCoord (j + 1) k.1 ≤ z i ∧
          z i ≤ triadicCoord (j + 1) k.1 + triadicSide (j + 1) := by
        intro i
        have hzi := hz i
        have hlen : 0 < triadicSide (j + 1) := triadicSide_pos (j + 1)
        let r : ℕ := min (Nat.floor ((z i - triadicOffset (j + 1)) / triadicSide (j + 1)))
          (triadicEdgeCount (j + 1) - 1)
        have hr_lt : r < triadicEdgeCount (j + 1) := by
          have hpos := triadicEdgeCount_pos (j + 1)
          omega
        refine ⟨⟨r, hr_lt⟩, ?_, ?_⟩
        · dsimp [triadicCoord]
          have hfloor_nn : 0 ≤ (z i - triadicOffset (j + 1)) / triadicSide (j + 1) :=
            div_nonneg (sub_nonneg.mpr hzi.1) hlen.le
          have hr_le : (r : ℝ) ≤ (z i - triadicOffset (j + 1)) / triadicSide (j + 1) := by
            have h1 : (r : ℝ) ≤ Nat.floor ((z i - triadicOffset (j + 1)) / triadicSide (j + 1)) :=
              Nat.cast_le.mpr (min_le_left _ _)
            exact h1.trans (Nat.floor_le hfloor_nn)
          have hmul := (le_div_iff₀ hlen).mp hr_le
          linarith
        · dsimp [triadicCoord]
          by_cases hcap :
              Nat.floor ((z i - triadicOffset (j + 1)) / triadicSide (j + 1)) ≤
                triadicEdgeCount (j + 1) - 1
          · have hr_eq : r = Nat.floor ((z i - triadicOffset (j + 1)) / triadicSide (j + 1)) :=
              min_eq_left hcap
            have hlt_succ : (z i - triadicOffset (j + 1)) / triadicSide (j + 1) < (r : ℝ) + 1 := by
              rw [hr_eq]
              exact Nat.lt_floor_add_one _
            have hmul := (div_lt_iff₀ hlen).mp hlt_succ
            linarith
          · have hr_eq : r = triadicEdgeCount (j + 1) - 1 := min_eq_right (by omega)
            have hpos := triadicEdgeCount_pos (j + 1)
            have hr1 : (r : ℝ) + 1 = triadicEdgeCount (j + 1) := by
              rw [hr_eq, Nat.cast_sub hpos, Nat.cast_one]; ring
            have heq_last : triadicOffset (j + 1) + ((r : ℝ) * triadicSide (j + 1) +
                triadicSide (j + 1)) = 1 - triadicOffset (j + 1) := by
              have hfact : (r : ℝ) * triadicSide (j + 1) + triadicSide (j + 1) =
                  ((r : ℝ) + 1) * triadicSide (j + 1) := by ring
              rw [hfact, hr1, triadicEdgeCount_eq]
              ring
            linarith [hzi.2]
      classical
      let κ : Fin n → Fin (triadicEdgeCount (j + 1)) := fun i ↦ (hex_idx i).choose
      have hzκ : z ∈ unitCubeCell (j + 1) κ :=
        mem_unitCubeCell.mpr fun i ↦ (hex_idx i).choose_spec
      have hsh : IsShellIndex (j + 1) κ := by
        right
        simp only [mem_closedBox, not_forall, not_and_or, not_le] at hinner
        obtain ⟨i₀, hi₀_lt | hi₀_gt⟩ := hinner
        · refine ⟨i₀, Or.inl ?_⟩
          have hlow := (hex_idx i₀).choose_spec.1
          by_contra hk0
          have hk1 : 1 ≤ (κ i₀).1 := Nat.pos_of_ne_zero hk0
          have hcoord_ge : triadicOffset j ≤ triadicCoord (j + 1) (κ i₀).1 := by
            rw [triadicCoord, ← triadicOffset_succ_add_side j]
            have hmul : triadicSide (j + 1) ≤ ((κ i₀).1 : ℝ) * triadicSide (j + 1) :=
              le_mul_of_one_le_left (triadicSide_pos (j + 1)).le (by exact_mod_cast hk1)
            linarith
          linarith
        · refine ⟨i₀, Or.inr ?_⟩
          have hhigh := (hex_idx i₀).choose_spec.2
          by_contra hk_last
          have hk_le : (κ i₀).1 + 1 ≤ triadicEdgeCount (j + 1) - 1 := by
            have := (κ i₀).isLt; omega
          have hpos := triadicEdgeCount_pos (j + 1)
          have hcoord_le : triadicCoord (j + 1) (κ i₀).1 + triadicSide (j + 1) ≤
              1 - triadicOffset j := by
            rw [triadicCoord, ← triadicOffset_succ_add_side j]
            have h1 : ((triadicEdgeCount (j + 1) - 1 : ℕ) : ℝ) * triadicSide (j + 1) =
                (triadicEdgeCount (j + 1) : ℝ) * triadicSide (j + 1) - triadicSide (j + 1) := by
              rw [Nat.cast_sub hpos, Nat.cast_one]; ring
            have h2 : (((κ i₀).1 + 1 : ℕ) : ℝ) * triadicSide (j + 1) ≤
                ((triadicEdgeCount (j + 1) - 1 : ℕ) : ℝ) * triadicSide (j + 1) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) (triadicSide_pos (j + 1)).le
            have heq := triadicEdgeCount_eq (j + 1)
            push_cast at h2
            linarith
          linarith
      exact mem_iUnion.mpr ⟨j + 1, mem_iUnion.mpr ⟨le_rfl, mem_iUnion.mpr ⟨κ,
        mem_iUnion.mpr ⟨hsh, hzκ⟩⟩⟩⟩

/-- `unitCubeSubdivision n` covers the entire open unit cube `unitCube n`. -/
theorem unitCube_subset_sUnion_unitCubeSubdivision (n : ℕ) :
    unitCube n ⊆ ⋃₀ unitCubeSubdivision n := by
  intro z hz
  by_cases hn : n = 0
  · subst hn
    have h0 : z ∈ unitCubeCenterBox 0 := fun i ↦ Fin.elim0 i
    exact mem_sUnion_of_mem h0 (unitCubeCenterBox_mem_unitCubeSubdivision 0)
  have hfin : ∃ j : ℕ,
      z ∈ closedBox (fun _ : Fin n ↦ triadicOffset j) (fun _ ↦ 1 - triadicOffset j) := by
    let δ : ℝ := (Finset.univ : Finset (Fin n)).inf' (Finset.univ_nonempty_iff.mpr
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩) fun i ↦ min (z i) (1 - z i)
    have hδ_pos : 0 < δ := by
      refine (Finset.lt_inf'_iff _).mpr fun i _ ↦ ?_
      exact lt_min (hz i).1 (sub_pos.mpr (hz i).2)
    have htend : Tendsto (fun j : ℕ ↦ triadicOffset j) atTop (𝓝 0) := by
      have h : (fun j : ℕ ↦ triadicOffset j) = fun j ↦ (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ j := by
        ext j; dsimp [triadicOffset]; simp [one_div, mul_inv_rev, inv_pow]; ring
      rw [h]
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun j : ℕ ↦ (1 / 3 : ℝ) ^ j) atTop (𝓝 0)).const_mul (1 / 4 : ℝ))
    obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    refine ⟨j, fun i ↦ ?_⟩
    have hle : δ ≤ min (z i) (1 - z i) := Finset.inf'_le _ (Finset.mem_univ i)
    have h1 := le_trans hle (min_le_left _ _)
    have h2 := le_trans hle (min_le_right _ _)
    exact ⟨hj.le.trans h1, by linarith⟩
  obtain ⟨j, hj⟩ := hfin
  have hcov := closedBox_triadicOffset_subset_union j hj
  simp only [mem_iUnion] at hcov
  obtain ⟨m, _, κ, hsh, hzκ⟩ := hcov
  exact mem_sUnion_of_mem hzκ ⟨m, κ, hsh, rfl⟩

private lemma mem_frontier_isoBox_left {n : ℕ} {c : Fin n → ℝ} {s : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ isoBox c s) (i₀ : Fin n) (hxi₀ : x i₀ = c i₀) :
    x ∈ frontier (isoBox c s) := by
  rw [(isClosed_isoBox _ _).frontier_eq]
  refine ⟨hx, fun hx_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = i₀ then x i₀ - r / 2 else x i
  have hy_ball : y ∈ ball x r := by
    rw [mem_ball, EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (y i) (x i) ^ 2 = (r / 2) ^ 2 := by
      have h0 : ∀ i : Fin n, i ≠ i₀ → dist (y i) (x i) ^ 2 = 0 := fun i hi ↦ by simp [y, hi]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ h0 i hi) (by simp)]
      simp [y, abs_of_pos hr]
    rw [hsum, Real.sqrt_sq (half_pos hr).le]
    exact half_lt_self hr
  have hy_mem := (interior_subset (hball hy_ball)) i₀
  have hy_i0 : y i₀ = x i₀ - r / 2 := by simp [y]
  linarith [hy_mem.1]

private lemma mem_frontier_isoBox_right {n : ℕ} {c : Fin n → ℝ} {s : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ isoBox c s) (i₀ : Fin n) (hxi₀ : x i₀ = c i₀ + s) :
    x ∈ frontier (isoBox c s) := by
  rw [(isClosed_isoBox _ _).frontier_eq]
  refine ⟨hx, fun hx_int ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = i₀ then x i₀ + r / 2 else x i
  have hy_ball : y ∈ ball x r := by
    rw [mem_ball, EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (y i) (x i) ^ 2 = (r / 2) ^ 2 := by
      have h0 : ∀ i : Fin n, i ≠ i₀ → dist (y i) (x i) ^ 2 = 0 := fun i hi ↦ by simp [y, hi]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ h0 i hi) (by simp)]
      simp [y, abs_of_pos hr]
    rw [hsum, Real.sqrt_sq (half_pos hr).le]
    exact half_lt_self hr
  have hy_mem := (interior_subset (hball hy_ball)) i₀
  have hy_i0 : y i₀ = x i₀ + r / 2 := by simp [y]
  linarith [hy_mem.2]

private lemma exists_prev_layer_chain_unitCube {n : ℕ} :
    ∀ (j : ℕ) (κ : Fin n → Fin (triadicEdgeCount j)), IsShellIndex j κ →
      ∃ k ≤ j, HasSubdivisionChain (unitCubeSubdivision n)
        (unitCubeCenterBox n) (unitCubeCell j κ) k := by
  intro j
  induction j with
  | zero =>
    intro κ _
    refine ⟨0, le_rfl, ?_⟩
    rw [unitCubeCell_zero_eq]
    exact hasSubdivisionChain_self (unitCubeCenterBox_mem_unitCubeSubdivision n)
  | succ j ih =>
    intro κ hsh
    let e_prev := triadicEdgeCount j
    let e_curr := triadicEdgeCount (j + 1)
    have he_succ : e_curr = 3 * e_prev + 2 := triadicEdgeCount_succ j
    have he_prev_pos : 0 < e_prev := triadicEdgeCount_pos j
    have he_ge : 1 ≤ e_curr := triadicEdgeCount_pos (j + 1)
    have he_ne : e_curr - 1 ≠ 0 := by omega
    let p_val : Fin n → ℕ := fun i ↦
      if (κ i).1 = 0 then 0
      else if (κ i).1 = e_curr - 1 then e_prev - 1
      else ((κ i).1 - 1) / 3
    have hp_lt : ∀ i, p_val i < e_prev := fun i ↦ by
      dsimp only [p_val]
      split_ifs with h0 hlast
      · exact he_prev_pos
      · omega
      · have hi_lt := (κ i).isLt; omega
    let p : Fin n → Fin e_prev := fun i ↦ ⟨p_val i, hp_lt i⟩
    have hp_sh : IsShellIndex j p := by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact Or.inl rfl
      · right
        rcases hsh with h0 | ⟨i₀, hi₀ | hi₀⟩
        · omega
        · refine ⟨i₀, Or.inl ?_⟩
          simp [p, p_val, hi₀]
        · refine ⟨i₀, Or.inr ?_⟩
          change p_val i₀ = e_prev - 1
          dsimp only [p_val]
          have hκi : (κ i₀).1 = e_curr - 1 := hi₀
          simp [hκi, he_ne]
    obtain ⟨k, hk, hchain_p⟩ := ih p hp_sh
    let x_coord : Fin n → ℝ := fun i ↦
      if (κ i).1 = 0 then triadicOffset j
      else if (κ i).1 = e_curr - 1 then 1 - triadicOffset j
      else triadicCoord (j + 1) (κ i).1 + triadicSide (j + 1) / 2
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x_coord
    have hx_curr_mem : x ∈ unitCubeCell (j + 1) κ := mem_unitCubeCell.mpr fun i ↦ by
      change triadicCoord (j + 1) (κ i).1 ≤ x_coord i ∧
        x_coord i ≤ triadicCoord (j + 1) (κ i).1 + triadicSide (j + 1)
      dsimp only [x_coord]
      split_ifs with h0 hlast
      · rw [h0, triadicCoord]; simp only [Nat.cast_zero, zero_mul, add_zero]
        have hadd := triadicOffset_succ_add_side j
        exact ⟨by linarith [(triadicSide_pos (j + 1)).le], by linarith⟩
      · have h1 : triadicCoord (j + 1) (κ i).1 + triadicSide (j + 1) =
            triadicCoord (j + 1) e_curr := by
          rw [hlast, triadicCoord, Nat.cast_sub he_ge, Nat.cast_one]
          dsimp [triadicCoord]; ring
        rw [triadicCoord_last] at h1
        have hadd := triadicOffset_succ_add_side j
        exact ⟨by linarith, by linarith [(triadicSide_pos (j + 1)).le]⟩
      · exact ⟨by linarith [(triadicSide_pos (j + 1)).le],
          by linarith [(triadicSide_pos (j + 1)).le]⟩
    have hx_prev_mem : x ∈ unitCubeCell j p := mem_unitCubeCell.mpr fun i ↦ by
      change triadicCoord j (p i).1 ≤ x_coord i ∧
        x_coord i ≤ triadicCoord j (p i).1 + triadicSide j
      dsimp only [x_coord]
      split_ifs with h0 hlast
      · have hp0 : (p i).1 = 0 := by simp [p, p_val, h0]
        rw [hp0, triadicCoord]; simp only [Nat.cast_zero, zero_mul, add_zero]
        exact ⟨le_rfl, le_add_of_nonneg_right (triadicSide_pos j).le⟩
      · have hplast : (p i).1 = e_prev - 1 := by
          change p_val i = e_prev - 1
          dsimp only [p_val]
          simp [hlast, he_ne]
        have hcoord : triadicCoord j (p i).1 + triadicSide j = 1 - triadicOffset j := by
          rw [hplast, ← triadicCoord_last j, triadicCoord, triadicCoord,
            Nat.cast_sub he_prev_pos, Nat.cast_one]
          ring
        rw [hcoord]
        exact ⟨by linarith [(triadicSide_pos j).le], le_rfl⟩
      · have hpi : (p i).1 = ((κ i).1 - 1) / 3 := by simp [p, p_val, h0, hlast]
        have hi_lt := (κ i).isLt
        have hk1 : 1 ≤ (κ i).1 := Nat.pos_of_ne_zero h0
        have hk_le : (κ i).1 ≤ 3 * (p i).1 + 3 := by omega
        have h3k : 3 * (p i).1 + 1 ≤ (κ i).1 := by omega
        have hside_eq : triadicSide j = 3 * triadicSide (j + 1) := by
          dsimp [triadicSide]; rw [pow_succ]; ring
        have hbase : triadicCoord j (p i).1 = triadicCoord (j + 1) (3 * (p i).1 + 1) :=
          (triadicCoord_succ_mul_three j (p i).1).symm
        have h1 : triadicCoord (j + 1) (3 * (p i).1 + 1) ≤ triadicCoord (j + 1) (κ i).1 := by
          dsimp [triadicCoord]
          have : ((3 * (p i).1 + 1 : ℕ) : ℝ) ≤ ((κ i).1 : ℝ) := Nat.cast_le.mpr h3k
          linarith [mul_le_mul_of_nonneg_right this (triadicSide_pos (j + 1)).le]
        have h2 : triadicCoord (j + 1) (κ i).1 + triadicSide (j + 1) ≤
            triadicCoord (j + 1) (3 * (p i).1 + 1) + triadicSide j := by
          rw [hside_eq]; dsimp [triadicCoord]
          have : ((κ i).1 : ℝ) ≤ ((3 * (p i).1 + 3 : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
          have hm := mul_le_mul_of_nonneg_right this (triadicSide_pos (j + 1)).le
          push_cast at hm ⊢
          linarith
        have hpos := triadicSide_pos (j + 1)
        constructor <;> linarith
    rcases hsh with h0 | ⟨i₀, hi₀ | hi₀⟩
    · omega
    · have hxi₀ : x i₀ = triadicOffset j := by simp [x, x_coord, hi₀]
      have htop : triadicCoord (j + 1) (κ i₀).1 + triadicSide (j + 1) = triadicOffset j := by
        rw [hi₀, triadicCoord]; simp only [Nat.cast_zero, zero_mul, add_zero]
        exact triadicOffset_succ_add_side j
      have hx_fr_curr : x ∈ frontier (unitCubeCell (j + 1) κ) := by
        rw [unitCubeCell_def]
        exact mem_frontier_isoBox_right hx_curr_mem i₀ (by dsimp; rw [hxi₀, htop])
      have hp0 : (p i₀).1 = 0 := by simp [p, p_val, hi₀]
      have hbot : triadicCoord j (p i₀).1 = triadicOffset j := by
        rw [hp0, triadicCoord]; simp
      have hx_fr_prev : x ∈ frontier (unitCubeCell j p) := by
        rw [unitCubeCell_def]
        exact mem_frontier_isoBox_left hx_prev_mem i₀ (by dsimp; rw [hxi₀, hbot])
      have hmem_curr : unitCubeCell (j + 1) κ ∈ unitCubeSubdivision n :=
        ⟨j + 1, κ, Or.inr ⟨i₀, Or.inl hi₀⟩, rfl⟩
      exact ⟨k + 1, Nat.succ_le_succ hk,
        hasSubdivisionChain_snoc hmem_curr ⟨x, hx_fr_prev, hx_fr_curr⟩ hchain_p⟩
    · have hxi₀ : x i₀ = 1 - triadicOffset j := by
        change x_coord i₀ = 1 - triadicOffset j
        dsimp only [x_coord]
        have hκi : (κ i₀).1 = e_curr - 1 := hi₀
        simp [hκi, he_ne]
      have hbot : triadicCoord (j + 1) (κ i₀).1 = 1 - triadicOffset j := by
        have h1 : triadicCoord (j + 1) (κ i₀).1 + triadicSide (j + 1) =
            triadicCoord (j + 1) e_curr := by
          rw [hi₀, triadicCoord, Nat.cast_sub he_ge, Nat.cast_one]
          dsimp [triadicCoord]; ring
        rw [triadicCoord_last] at h1
        have hadd := triadicOffset_succ_add_side j
        linarith
      have hx_fr_curr : x ∈ frontier (unitCubeCell (j + 1) κ) := by
        rw [unitCubeCell_def]
        exact mem_frontier_isoBox_left hx_curr_mem i₀ (by dsimp; rw [hxi₀, hbot])
      have hplast : (p i₀).1 = e_prev - 1 := by
        change p_val i₀ = e_prev - 1
        dsimp only [p_val]
        have hκi : (κ i₀).1 = e_curr - 1 := hi₀
        simp [hκi, he_ne]
      have htop : triadicCoord j (p i₀).1 + triadicSide j = 1 - triadicOffset j := by
        rw [hplast, ← triadicCoord_last j, triadicCoord, triadicCoord,
          Nat.cast_sub he_prev_pos, Nat.cast_one]
        ring
      have hx_fr_prev : x ∈ frontier (unitCubeCell j p) := by
        rw [unitCubeCell_def]
        exact mem_frontier_isoBox_right hx_prev_mem i₀ (by dsimp; rw [hxi₀, htop])
      have hmem_curr : unitCubeCell (j + 1) κ ∈ unitCubeSubdivision n :=
        ⟨j + 1, κ, Or.inr ⟨i₀, Or.inr hi₀⟩, rfl⟩
      exact ⟨k + 1, Nat.succ_le_succ hk,
        hasSubdivisionChain_snoc hmem_curr ⟨x, hx_fr_prev, hx_fr_curr⟩ hchain_p⟩

private lemma validSubdivision_chain_unitCube (n : ℕ) :
    ∀ z₀ ∈ ⋃₀ unitCubeSubdivision n, ∀ z ∈ ⋃₀ unitCubeSubdivision n,
      ∃ (k : ℕ) (S : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin n))),
        (∀ i, S i ∈ unitCubeSubdivision n) ∧ z₀ ∈ S 0 ∧ z ∈ S (Fin.last k) ∧
        ∀ i : Fin k, (frontier (S i.castSucc) ∩ frontier (S i.succ)).Nonempty := by
  intro z₀ hz₀ z hz
  obtain ⟨S₀, ⟨j₀, κ₀, hsh₀, rfl⟩, hz₀S⟩ := mem_sUnion.mp hz₀
  obtain ⟨S₁, ⟨j₁, κ₁, hsh₁, rfl⟩, hz₁S⟩ := mem_sUnion.mp hz
  obtain ⟨k₀, _, hk₀⟩ := exists_prev_layer_chain_unitCube j₀ κ₀ hsh₀
  obtain ⟨k₁, _, hk₁⟩ := exists_prev_layer_chain_unitCube j₁ κ₁ hsh₁
  obtain ⟨C, hC_mem, hC0, hClast, hCstep⟩ :=
    hasSubdivisionChain_trans (hasSubdivisionChain_symm hk₀) hk₁
  exact ⟨k₀ + k₁, C, hC_mem, hC0.symm ▸ hz₀S, hClast.symm ▸ hz₁S, hCstep⟩

/-- `unitCubeSubdivision n` is a generalized Whitney subdivision of `unitCube n` with distance
factor `2 * √n` for every `1 ≤ n`. -/
theorem isGeneralizedWhitneySubdivision_unitCube {n : ℕ} (hn : 1 ≤ n) :
    IsGeneralizedWhitneySubdivision (unitCube n) (unitCubeSubdivision n) (2 * √n) := by
  refine ⟨⟨?_, ?_, ?_, ?_, validSubdivision_chain_unitCube n⟩, by positivity,
    fun S hS ↦ diam_le_two_sqrt_mul_boundaryDist_unitCube hn hS⟩
  · rintro S ⟨j, κ, _, rfl⟩
    exact ⟨isClosed_isoBox _ _, unitCubeCell_subset_unitCube⟩
  · rintro S ⟨j, κ, _, rfl⟩
    let zh : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ triadicCoord j (κ i).1)
    have hzh : zh ∈ unitCubeCell j κ :=
      mem_unitCubeCell.mpr fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right (triadicSide_pos j).le⟩
    exact ⟨zh, hzh, (convex_isoBox _ _).starConvex hzh⟩
  · rintro S ⟨j₁, κ₁, hsh₁, rfl⟩ T ⟨j₂, κ₂, hsh₂, rfl⟩ hne
    rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · exact volume_unitCubeCell_inter_lt hj hsh₂
    · have hk_ne : κ₁ ≠ κ₂ := fun h ↦ hne (congrArg (unitCubeCell j₁) h)
      exact volume_unitCubeCell_inter_same hk_ne
    · rw [inter_comm]
      exact volume_unitCubeCell_inter_lt hj hsh₁
  · have hsub : unitCube n \ ⋃₀ unitCubeSubdivision n = ∅ :=
      sdiff_eq_empty.mpr (unitCube_subset_sUnion_unitCubeSubdivision n)
    simp [hsub]

/-- The `j`-th triadic shell of `unitCube n`. -/
private noncomputable def unitCubeShell (n j : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ (κ : Fin n → Fin (triadicEdgeCount j)) (_ : IsShellIndex j κ), unitCubeCell j κ

lemma unitCubeCell_disjoint_of_add_two_le {n j m : ℕ} (hjm : j + 2 ≤ m)
    {κ₁ : Fin n → Fin (triadicEdgeCount j)} {κ₂ : Fin n → Fin (triadicEdgeCount m)}
    (hsh₂ : IsShellIndex m κ₂) :
    Disjoint (unitCubeCell j κ₁) (unitCubeCell m κ₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hm1 : 1 ≤ m := by omega
  have hlt_off : triadicOffset (m - 1) < triadicOffset j := by
    dsimp [triadicOffset]
    have hp : (3 : ℝ) ^ j < (3 : ℝ) ^ (m - 1) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have : 4 * (3 : ℝ) ^ j < 4 * (3 : ℝ) ^ (m - 1) := by linarith
    exact one_div_lt_one_div_of_lt (by positivity) this
  have h1 := unitCubeCell_subset_shell hz1
  rcases hsh₂ with rfl | ⟨i₀, hi₀ | hi₀⟩
  · omega
  · have hzi : z i₀ ≤ triadicCoord m (κ₂ i₀).1 + triadicSide m := (mem_unitCubeCell.mp hz2 i₀).2
    have hhi : triadicCoord m (κ₂ i₀).1 + triadicSide m = triadicOffset (m - 1) := by
      rw [hi₀, triadicCoord]; simp only [Nat.cast_zero, zero_mul, add_zero]
      have hsucc : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
      simpa [hsucc] using triadicOffset_succ_add_side (m - 1)
    have hlow : triadicOffset j ≤ z i₀ := (h1 i₀).1
    linarith
  · have hzi : triadicCoord m (κ₂ i₀).1 ≤ z i₀ := (mem_unitCubeCell.mp hz2 i₀).1
    have he_pos : 1 ≤ triadicEdgeCount m := triadicEdgeCount_pos m
    have hlo : triadicCoord m (κ₂ i₀).1 = 1 - triadicOffset (m - 1) := by
      have h1' : triadicCoord m (κ₂ i₀).1 + triadicSide m =
          triadicCoord m (triadicEdgeCount m) := by
        rw [hi₀, triadicCoord, Nat.cast_sub he_pos, Nat.cast_one]
        dsimp [triadicCoord]; ring
      rw [triadicCoord_last] at h1'
      have hsucc : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
      have hadd := triadicOffset_succ_add_side (m - 1)
      rw [hsucc] at hadd
      linarith
    have hhigh : z i₀ ≤ 1 - triadicOffset j := (h1 i₀).2
    linarith

private lemma level_le_length_of_hasSubdivisionChain_unitCube {n : ℕ} :
    ∀ {k : ℕ} {m : ℕ} {κ : Fin n → Fin (triadicEdgeCount m)}, IsShellIndex m κ →
      HasSubdivisionChain (unitCubeSubdivision n) (unitCubeCenterBox n) (unitCubeCell m κ) k →
      m ≤ k := by
  intro k
  induction k with
  | zero =>
    intro m κ hsh ⟨C, _, h0, hlast, _⟩
    have heq : unitCubeCell m κ = unitCubeCenterBox n := hlast.symm.trans (by simpa using h0)
    by_contra! hm
    have hm1 : 1 ≤ m := hm
    rcases eq_or_ne n 0 with rfl | hn0
    · rcases hsh with rfl | ⟨i₀, _⟩
      · omega
      · exact Fin.elim0 i₀
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hbd1 := boundaryDist_unitCube_shell_eq hn hsh
      let κ₀ : Fin n → Fin (triadicEdgeCount 0) := fun _ ↦ ⟨0, triadicEdgeCount_pos 0⟩
      have hsh₀ : IsShellIndex 0 κ₀ := Or.inl rfl
      have hbd0 := boundaryDist_unitCube_shell_eq hn hsh₀
      rw [unitCubeCell_zero_eq n κ₀, ← heq, hbd1] at hbd0
      dsimp [triadicOffset] at hbd0
      have hpow : (3 : ℝ) ^ 0 < (3 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) hm1
      rw [pow_zero, mul_one] at hbd0
      have hne : (1 / (4 : ℝ)) ≠ 1 / (4 * (3 : ℝ) ^ m) :=
        ne_of_gt (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
      exact hne hbd0.symm
  | succ k ih =>
    intro m κ hsh ⟨C, hmem, h0, hlast, hstep⟩
    have hfront :
        (frontier (C (Fin.last k).castSucc) ∩ frontier (C (Fin.last (k + 1)))).Nonempty := by
      have h1 : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) := Fin.succ_last k
      rw [← h1]
      exact hstep (Fin.last k)
    have hCk_mem : C (Fin.last k).castSucc ∈ unitCubeSubdivision n := hmem (Fin.last k).castSucc
    obtain ⟨m', κ', hsh', hCk_eq⟩ := hCk_mem
    have hCk_chain : HasSubdivisionChain (unitCubeSubdivision n) (unitCubeCenterBox n)
        (unitCubeCell m' κ') k := by
      refine ⟨fun i ↦ C i.castSucc, fun i ↦ hmem i.castSucc, ?_, ?_, fun i ↦ ?_⟩
      · simpa using h0
      · change C (Fin.last k).castSucc = unitCubeCell m' κ'
        exact hCk_eq
      · exact hstep i.castSucc
    have hm'_le : m' ≤ k := ih hsh' hCk_chain
    by_contra! hm_gt
    have hm_ge : m' + 2 ≤ m := by omega
    have hdisj := unitCubeCell_disjoint_of_add_two_le hm_ge hsh (κ₁ := κ')
    obtain ⟨p, hp1, hp2⟩ := hfront
    have hp_prev : p ∈ unitCubeCell m' κ' := by
      rw [hCk_eq, unitCubeCell_def] at hp1
      exact (isClosed_isoBox _ _).frontier_subset hp1
    have hp_curr : p ∈ unitCubeCell m κ := by
      rw [hlast, unitCubeCell_def] at hp2
      exact (isClosed_isoBox _ _).frontier_subset hp2
    exact (Set.disjoint_left.mp hdisj) hp_prev hp_curr

/-- Volume bound for `SubdivisionLayer (unitCubeSubdivision n) (unitCubeCenterBox n) j`:
`volume (L_j) ≤ ENNReal.ofReal (n * (1 / 3 : ℝ) ^ j)` for `1 ≤ n`. -/
theorem volume_subdivisionLayer_unitCube_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (SubdivisionLayer (unitCubeSubdivision n) (unitCubeCenterBox n) j) ≤
      ENNReal.ofReal ((n : ℝ) * (1 / 3 : ℝ) ^ j) := by
  have hsub : SubdivisionLayer (unitCubeSubdivision n) (unitCubeCenterBox n) j ⊆
      unitCubeShell n j := by
    intro z hz
    rw [mem_subdivisionLayer_iff] at hz
    obtain ⟨S, hS, ⟨hchain, hmin⟩, hzS⟩ := hz
    obtain ⟨m, κ, hsh, rfl⟩ := hS
    have hm_ge : m ≤ j := level_le_length_of_hasSubdivisionChain_unitCube hsh hchain
    have hm_le : j ≤ m := by
      obtain ⟨k, hk, hk_ch⟩ := exists_prev_layer_chain_unitCube m κ hsh
      by_contra! hm_lt
      exact hmin k (hk.trans_lt hm_lt) hk_ch
    have hm_eq : m = j := le_antisymm hm_ge hm_le
    subst hm_eq
    exact mem_iUnion.mpr ⟨κ, mem_iUnion.mpr ⟨hsh, hzS⟩⟩
  refine (measure_mono hsub).trans ?_
  let F : Finset (Fin n → Fin (triadicEdgeCount j)) :=
    Finset.univ.filter (IsShellIndex j)
  have hcov : unitCubeShell n j ⊆ ⋃ κ ∈ F, unitCubeCell j κ := by
    intro z hz
    simp only [unitCubeShell, mem_iUnion] at hz
    obtain ⟨κ, hsh, hzκ⟩ := hz
    exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ κ, hsh⟩) hzκ
  have hmeas_sum : (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitCubeShell n j) ≤
      ∑ κ ∈ F, volume (unitCubeCell j κ) :=
    (measure_mono hcov).trans (measure_biUnion_finset_le F _)
  have hcard : F.card ≤ 2 * n * triadicEdgeCount j ^ (n - 1) := by
    have he_pos : 0 < triadicEdgeCount j := triadicEdgeCount_pos j
    rcases eq_or_ne j 0 with rfl | hj0
    · have hF_le : F.card ≤ 1 := by
        have hsub1 : F ⊆ {fun _ ↦ ⟨0, triadicEdgeCount_pos 0⟩} := by
          intro κ _
          rw [Finset.mem_singleton]
          ext i
          have := (κ i).isLt
          dsimp [triadicEdgeCount] at this
          change (κ i).1 = 0
          omega
        exact (Finset.card_le_card hsub1).trans (by simp)
      have h1 : 1 ≤ 2 * n * triadicEdgeCount 0 ^ (n - 1) := by
        have hpow : 1 ≤ triadicEdgeCount 0 ^ (n - 1) := Nat.one_le_pow _ _ he_pos
        nlinarith
      exact hF_le.trans h1
    · have hslice_card : ∀ (i₀ : Fin n) (val : Fin (triadicEdgeCount j)),
          (Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦ κ i₀ = val)).card =
            triadicEdgeCount j ^ (n - 1) := fun i₀ val ↦ by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
        let e : {κ : Fin (m + 1) → Fin (triadicEdgeCount j) // κ i₀ = val} ≃
            (Fin m → Fin (triadicEdgeCount j)) :=
          { toFun := fun ⟨κ, _⟩ t ↦ κ (i₀.succAbove t)
            invFun := fun g ↦ ⟨i₀.insertNth val g, Fin.insertNth_apply_same _ _ _⟩
            left_inv := fun ⟨κ, hκ⟩ ↦ by
              ext i
              refine Fin.succAboveCases i₀ ?_ (fun t ↦ ?_) i
              · simp [hκ]
              · simp [Fin.insertNth_apply_succAbove]
            right_inv := fun g ↦ by
              ext t
              simp [Fin.insertNth_apply_succAbove] }
        have hcard1 :
            (Finset.univ.filter (fun κ : Fin (m + 1) → Fin (triadicEdgeCount j) ↦
              κ i₀ = val)).card =
              Fintype.card {κ : Fin (m + 1) → Fin (triadicEdgeCount j) // κ i₀ = val} := by
          rw [Fintype.card_subtype]
        rw [hcard1, Fintype.card_congr e]
        simp
      have hsub_union : F ⊆ (Finset.univ : Finset (Fin n)).biUnion fun i₀ ↦
          (Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦
            κ i₀ = ⟨0, he_pos⟩)) ∪
          (Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦
            κ i₀ = ⟨triadicEdgeCount j - 1, Nat.sub_lt he_pos one_pos⟩)) := by
        intro κ hκ
        have hsh := (Finset.mem_filter.mp hκ).2
        rcases hsh with rfl | ⟨i₀, hi₀ | hi₀⟩
        · exact absurd rfl hj0
        · exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀,
            Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ κ, Fin.ext hi₀⟩)⟩
        · exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀,
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ κ, Fin.ext hi₀⟩)⟩
      calc F.card
        _ ≤ ((Finset.univ : Finset (Fin n)).biUnion fun i₀ ↦
              (Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦
                κ i₀ = ⟨0, he_pos⟩)) ∪
              (Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦
                κ i₀ = ⟨triadicEdgeCount j - 1, Nat.sub_lt he_pos one_pos⟩))).card :=
            Finset.card_le_card hsub_union
        _ ≤ ∑ i₀ : Fin n,
              ((Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦
                κ i₀ = ⟨0, he_pos⟩)) ∪
              (Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦
                κ i₀ = ⟨triadicEdgeCount j - 1, Nat.sub_lt he_pos one_pos⟩))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i₀ : Fin n,
              ((Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦
                κ i₀ = ⟨0, he_pos⟩)).card +
              (Finset.univ.filter (fun κ : Fin n → Fin (triadicEdgeCount j) ↦
                κ i₀ = ⟨triadicEdgeCount j - 1, Nat.sub_lt he_pos one_pos⟩)).card) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _
        _ = ∑ _i₀ : Fin n, (triadicEdgeCount j ^ (n - 1) + triadicEdgeCount j ^ (n - 1)) := by
            refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
            rw [hslice_card, hslice_card]
        _ = 2 * n * triadicEdgeCount j ^ (n - 1) := by
            simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
            ring
  have hcell_vol : ∀ κ : Fin n → Fin (triadicEdgeCount j),
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitCubeCell j κ) =
        ENNReal.ofReal (triadicSide j ^ n) := fun κ ↦ by
    rw [unitCubeCell_def]
    exact volume_isoBox _ (triadicSide_pos j).le
  calc (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitCubeShell n j)
    _ ≤ ∑ κ ∈ F, volume (unitCubeCell j κ) := hmeas_sum
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (triadicSide j ^ n) := by
        simp only [hcell_vol, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * n * (triadicEdgeCount j : ℝ) ^ (n - 1)) *
          ENNReal.ofReal (triadicSide j ^ n) := by
        refine mul_le_mul_left ?_ _
        have hle_cast : (F.card : ℝ) ≤ 2 * (n : ℝ) * (triadicEdgeCount j : ℝ) ^ (n - 1) := by
          exact_mod_cast hcard
        simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hle_cast
    _ = ENNReal.ofReal ((2 * n * (triadicEdgeCount j : ℝ) ^ (n - 1)) * triadicSide j ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((n : ℝ) * (1 / 3 : ℝ) ^ j) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have he_le : (triadicEdgeCount j : ℝ) ≤ 2 * (3 : ℝ) ^ j := by
          dsimp [triadicEdgeCount]
          have hge : 1 ≤ 2 * 3 ^ j := by
            have := Nat.one_le_pow j 3 (by decide)
            omega
          rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_pow]
          norm_num
        have hpow_le : (triadicEdgeCount j : ℝ) ^ (n - 1) ≤ (2 * (3 : ℝ) ^ j) ^ (n - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) he_le _
        have h1 : (2 * (n : ℝ) * (triadicEdgeCount j : ℝ) ^ (n - 1)) * triadicSide j ^ n ≤
            (2 * (n : ℝ) * (2 * (3 : ℝ) ^ j) ^ (n - 1)) * triadicSide j ^ n := by
          gcongr
          exact pow_nonneg (triadicSide_pos j).le n
        refine h1.trans_eq ?_
        have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        have hside_pow : triadicSide j ^ n = (1 / (2 ^ n * (3 : ℝ) ^ (j * n))) := by
          dsimp [triadicSide]
          rw [one_div_pow, mul_pow, ← pow_mul]
        have h2pow : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by
          rw [← pow_succ, hn_eq]
        have h3pow : ((3 : ℝ) ^ j) ^ (n - 1) * (3 : ℝ) ^ j = (3 : ℝ) ^ (j * n) := by
          rw [← pow_succ, hn_eq, pow_mul]
        rw [mul_pow, hside_pow]
        calc 2 * (n : ℝ) * ((2 : ℝ) ^ (n - 1) * ((3 : ℝ) ^ j) ^ (n - 1)) *
              (1 / ((2 : ℝ) ^ n * (3 : ℝ) ^ (j * n)))
          _ = (n : ℝ) * ((2 : ℝ) ^ (n - 1) * 2) * ((3 : ℝ) ^ j) ^ (n - 1) /
                ((2 : ℝ) ^ n * (3 : ℝ) ^ (j * n)) := by ring
          _ = (n : ℝ) * (2 : ℝ) ^ n * ((3 : ℝ) ^ j) ^ (n - 1) /
                ((2 : ℝ) ^ n * (3 : ℝ) ^ (j * n)) := by rw [h2pow]
          _ = (n : ℝ) * (((3 : ℝ) ^ j) ^ (n - 1) / (3 : ℝ) ^ (j * n)) := by
                have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
                field_simp
          _ = (n : ℝ) * (1 / (3 : ℝ) ^ j) := by
                congr 1
                have h3ne : (3 : ℝ) ^ (j * n) ≠ 0 := by positivity
                rw [div_eq_div_iff h3ne (by positivity : (3 : ℝ) ^ j ≠ 0), one_mul, h3pow]
          _ = (n : ℝ) * (1 / 3 : ℝ) ^ j := by
                rw [one_div_pow]

/-- Quantitative $L^s$ integral bound for `quasihyperbolicDist (unitCube n) z (unitCubeCenter n)`:
bounded by `((4 * √n)^s * n) * ∑' j, (j + 1)^s * (1 / 3)^j` for `1 ≤ n` and `0 < s`. -/
theorem integral_quasihyperbolicDist_unitCube_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z in unitCube n,
        ENNReal.ofReal (quasihyperbolicDist (unitCube n) z (unitCubeCenter n)) ^ s ∂volume ≤
      ENNReal.ofReal ((4 * √n) ^ s * n) *
        ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j) := by
  have hGW := isGeneralizedWhitneySubdivision_unitCube hn
  have hS₀_mem := unitCubeCenterBox_mem_unitCubeSubdivision n
  have hz₀_mem := unitCubeCenter_mem_unitCubeCenterBox n
  have hS₀_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitCubeCenterBox n) := by
    rw [unitCubeCenterBox_def, volume_closedBox]
    have hpos : 0 < ENNReal.ofReal ((3 / 4 : ℝ) - 1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
    simp only [Finset.prod_const, Finset.card_fin]
    exact ENNReal.pow_pos hpos n
  have hmain := lintegral_quasihyperbolicDist_rpow_le_of_whitney
    (isOpen_unitCube n) (isConnected_unitCube n) (unitCube_compl_nonempty hn)
    (isBounded_unitCube n) hGW hS₀_mem hz₀_mem hS₀_pos hs
  have hcoef : (2 * (2 * √n)) ^ s = (4 * √n) ^ s := by congr 1; ring
  rw [hcoef] at hmain
  refine hmain.trans ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) s), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  calc ENNReal.ofReal ((j + 1 : ℝ) ^ s) *
        volume (SubdivisionLayer (unitCubeSubdivision n) (unitCubeCenterBox n) j)
    _ ≤ ENNReal.ofReal ((j + 1 : ℝ) ^ s) * ENNReal.ofReal ((n : ℝ) * (1 / 3 : ℝ) ^ j) :=
        mul_le_mul_right (volume_subdivisionLayer_unitCube_le hn j) _
    _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal ((j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) s)]
        ring

/-- Finiteness of the $L^s$ integral of `quasihyperbolicDist (unitCube n) z (unitCubeCenter n)`
for all `1 ≤ n` and `1 ≤ s`. -/
theorem integral_quasihyperbolicDist_unitCube_lt_top {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 1 ≤ s) :
    ∫⁻ z in unitCube n,
        ENNReal.ofReal (quasihyperbolicDist (unitCube n) z (unitCubeCenter n)) ^ s ∂volume < ⊤ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  refine (integral_quasihyperbolicDist_unitCube_le hn hs0).trans_lt ?_
  have hsum : Summable (fun j : ℕ ↦ (j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j) :=
    summable_nat_add_one_rpow_mul_pow (by norm_num) (by norm_num)
  have htsum_lt : (∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htsum_lt

/-- The open unit cube `unitCube n` is an `L^s`-averaging domain for all `1 ≤ n` and `1 ≤ s`,
proved directly via the generalized Whitney subdivision of `unitCubeSubdivision n` and the
quasihyperbolic integrability characterization. -/
theorem isLsAveraging_unitCube {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 1 ≤ s) :
    IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitCube n) s :=
  (isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top_haar volume hs
    (isOpen_unitCube n) (isConnected_unitCube n) (isBounded_unitCube n)
    (unitCube_compl_nonempty hn) (unitCubeCenter_mem n)).mpr
    (integral_quasihyperbolicDist_unitCube_lt_top hn hs)

end UnitCubeGeometry

end Papers.arxiv_2207_08039

end
