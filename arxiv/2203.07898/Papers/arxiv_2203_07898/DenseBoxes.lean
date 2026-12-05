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

public import Papers.arxiv_2203_07898.Defs
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Interval

/-!
# Dense Boxes, Candidate Translations, and the Cubic Approximate Decider

This module formalizes Section 3.1 (`sec:cubic_alg`, `main.tex:310-360`) of
Bringmann–Kisfaludi-Bak–Künnemann–Marx–Nusser (`arXiv:2203.07898`), together with its
`d`-dimensional counterpart used in Corollary 2 (`main.tex:476-481`).

## Main definitions

* `Papers.arxiv_2203_07898.roundToGrid`, `Papers.arxiv_2203_07898.roundCurve`:
  coordinate rounding to integer multiples of a grid resolution `R`.
* `Papers.arxiv_2203_07898.boxIndex`, `Papers.arxiv_2203_07898.IsNeighborBox`,
  `Papers.arxiv_2203_07898.IsDenseBox`, `Papers.arxiv_2203_07898.denseBoxes`:
  partition of `B = [-δ, δ]^d + τ_start` into `n^d` boxes of side `2δ/n`, box neighborhoods
  (`≤ 3^d`, i.e. `≤ 9` in `ℝ^2`), and dense boxes (`≥ n / (2 · 3^d)`, i.e. `≥ n / 18` in `ℝ^2`).
* `Papers.arxiv_2203_07898.candidateTranslations`:
  the candidate translation set `Q` (`main.tex:349`).
* `Papers.arxiv_2203_07898.cubicApproxDecider`:
  the deterministic `O(n m^2 / ε^2)` (`O_d(n m^2 / ε^d)`) approximate decider (`main.tex:353-358`).

## Main results

* `Papers.arxiv_2203_07898.abs_dtwt_roundCurve_sub_le`:
  coordinate rounding perturbs `d_DTW^T` by at most `(n + m - 1) * d * R`.
* `Papers.arxiv_2203_07898.card_denseBoxes_le`,
  `Papers.arxiv_2203_07898.card_denseBoxes_le_two` (`obs:dense_box`, `main.tex:332-334`):
  there are at most `2 * 3^d * m` (in `ℝ^2`: at most `18 * m`) dense boxes.
* `Papers.arxiv_2203_07898.exists_denseBox_neighbor_of_dtwt_le`
  (`lem:dense_cell`, `main.tex:339-341`):
  if `d_DTW^T(π, σ) ≤ δ`, some witness translation `τ` lies in a neighbor of a dense box.
* `Papers.arxiv_2203_07898.dtwt_gt_of_forall_candidate_gt`
  (`lem:correctness`, `main.tex:354-356`):
  if `d_DTW(π, σ + q) > (1 + ε) δ` for all `q ∈ Q`, then `d_DTW^T(π, σ) > δ`.
* `Papers.arxiv_2203_07898.cubicApproxDecider_spec`,
  `Papers.arxiv_2203_07898.cubicApproxDecider_time_le`:
  soundness and `O(n m^2 / ε^2)` (`O_d(n m^2 / ε^d)`) time bound for the deterministic decider.
-/

public section

namespace Papers.arxiv_2203_07898

open Cslib.Algorithms.Lean (TimeM)
open scoped ENNReal

/-! ### Grid rounding preprocessing (`main.tex:316-319`) -/

/-- Round each coordinate of `x ∈ ℝ^d` to the nearest integer multiple of `R`. -/
noncomputable def roundToGrid {d : ℕ} {p : ℝ≥0∞} (R : ℝ) (x : LpPoint d p) : LpPoint d p :=
  WithLp.toLp p fun k => (round (x k / R) : ℝ) * R

/-- Round every vertex of a curve `ρ` to the grid of spacing `R`. -/
noncomputable def roundCurve {d n : ℕ} {p : ℝ≥0∞} (R : ℝ) (ρ : Curve (LpPoint d p) n) :
    Curve (LpPoint d p) n :=
  fun i => roundToGrid R (ρ i)

/-- Coordinate evaluation of `roundToGrid`. -/
theorem roundToGrid_apply {d : ℕ} {p : ℝ≥0∞} (R : ℝ) (x : LpPoint d p) (k : Fin d) :
    roundToGrid R x k = (round (x k / R) : ℝ) * R := by
  unfold roundToGrid; rfl

/-- Vertex evaluation of `roundCurve`. -/
theorem roundCurve_apply {d n : ℕ} {p : ℝ≥0∞} (R : ℝ) (ρ : Curve (LpPoint d p) n) (i : Fin n) :
    roundCurve R ρ i = roundToGrid R (ρ i) := by
  unfold roundCurve; rfl

/-- Every coordinate of `roundToGrid R x` is an integer multiple of `R`. -/
theorem roundToGrid_is_multiple {d : ℕ} {p : ℝ≥0∞} (R : ℝ) (x : LpPoint d p) (k : Fin d) :
    ∃ z : ℤ, roundToGrid R x k = (z : ℝ) * R :=
  ⟨round (x k / R), rfl⟩

/-- Rounding changes each coordinate by at most `R / 2`. -/
theorem abs_roundToGrid_sub_le {d : ℕ} {p : ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (x : LpPoint d p) (k : Fin d) :
    |roundToGrid R x k - x k| ≤ R / 2 := by
  have hr : |x k / R - (round (x k / R) : ℝ)| ≤ 1 / 2 := abs_sub_round (x k / R)
  have heq : roundToGrid R x k - x k = -((x k / R - (round (x k / R) : ℝ)) * R) := by
    simp only [roundToGrid, PiLp.toLp_apply]
    field_simp [hR.ne']
    ring
  rw [heq, abs_neg, abs_mul, abs_of_pos hR]
  nlinarith

/-- Rounding perturbs a point in `(ℝ^d, L_p)` by at most `d * (R / 2)`. -/
theorem norm_roundToGrid_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ} (hR : 0 < R)
    (x : LpPoint d p) :
    ‖roundToGrid R x - x‖ ≤ (d : ℝ) * (R / 2) :=
  norm_lp_le_mul_of_forall_abs_le fun k => by
    simpa [PiLp.sub_apply] using abs_roundToGrid_sub_le hR x k

/-- Rounding `π` and `σ` to multiples of `R` perturbs `d_DTW(π, σ + τ)` by at most
`(n + m - 1) * d * R`. -/
theorem abs_dtw_roundCurve_sub_le {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hm : 0 < m) {R : ℝ} (hR : 0 < R)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ : LpPoint d p) :
    |dtw (roundCurve R π) (translateCurve (roundCurve R σ) τ) -
      dtw π (translateCurve σ τ)| ≤ ((n + m - 1 : ℕ) : ℝ) * ((d : ℝ) * R) := by
  have hpair : ∀ (i : Fin n) (j : Fin m),
      |‖roundCurve R π i - (roundCurve R σ j + τ)‖ - ‖π i - (σ j + τ)‖| ≤ (d : ℝ) * R := by
    intro i j
    have hdiff : (roundCurve R π i - (roundCurve R σ j + τ)) - (π i - (σ j + τ)) =
        (roundToGrid R (π i) - π i) - (roundToGrid R (σ j) - σ j) := by
      simp only [roundCurve]; abel
    calc
      |‖roundCurve R π i - (roundCurve R σ j + τ)‖ - ‖π i - (σ j + τ)‖|
          ≤ ‖(roundCurve R π i - (roundCurve R σ j + τ)) - (π i - (σ j + τ))‖ :=
            abs_norm_sub_norm_le _ _
      _ = ‖(roundToGrid R (π i) - π i) - (roundToGrid R (σ j) - σ j)‖ := by rw [hdiff]
      _ ≤ ‖roundToGrid R (π i) - π i‖ + ‖roundToGrid R (σ j) - σ j‖ := norm_sub_le _ _
      _ ≤ (d : ℝ) * (R / 2) + (d : ℝ) * (R / 2) :=
            add_le_add (norm_roundToGrid_sub_le hR _) (norm_roundToGrid_sub_le hR _)
      _ = (d : ℝ) * R := by ring
  have hcost : ∀ T : Traversal n m,
      |traversalCost (roundCurve R π) (translateCurve (roundCurve R σ) τ) T -
        traversalCost π (translateCurve σ τ) T| ≤ ((n + m - 1 : ℕ) : ℝ) * ((d : ℝ) * R) := by
    intro T
    have hlist : ∀ l : List (Fin n × Fin m),
        |(l.map fun q => ‖roundCurve R π q.1 - (roundCurve R σ q.2 + τ)‖).sum -
          (l.map fun q => ‖π q.1 - (σ q.2 + τ)‖).sum| ≤ (l.length : ℝ) * ((d : ℝ) * R) := by
      intro l
      induction l with
      | nil => simp
      | cons q t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hq := hpair q.1 q.2
        have hsplit : (‖roundCurve R π q.1 - (roundCurve R σ q.2 + τ)‖ +
            (t.map fun q => ‖roundCurve R π q.1 - (roundCurve R σ q.2 + τ)‖).sum) -
            (‖π q.1 - (σ q.2 + τ)‖ + (t.map fun q => ‖π q.1 - (σ q.2 + τ)‖).sum) =
            (‖roundCurve R π q.1 - (roundCurve R σ q.2 + τ)‖ - ‖π q.1 - (σ q.2 + τ)‖) +
            ((t.map fun q => ‖roundCurve R π q.1 - (roundCurve R σ q.2 + τ)‖).sum -
              (t.map fun q => ‖π q.1 - (σ q.2 + τ)‖).sum) := by ring
        rw [hsplit]
        calc
          |_ + _| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ (d : ℝ) * R + (t.length : ℝ) * ((d : ℝ) * R) := add_le_add hq ih
          _ = ((t.length : ℝ) + 1) * ((d : ℝ) * R) := by ring
    have hlen : (T.cells.length : ℝ) ≤ ((n + m - 1 : ℕ) : ℝ) := by exact_mod_cast T.length_le
    exact (hlist T.cells).trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  rw [abs_le]
  constructor
  · obtain ⟨T, hT⟩ := exists_optimal_traversal hn hm (roundCurve R π)
      (translateCurve (roundCurve R σ) τ)
    have hc := (abs_le.mp (hcost T)).1
    have hle := dtw_le_traversalCost π (translateCurve σ τ) T
    linarith
  · obtain ⟨T, hT⟩ := exists_optimal_traversal hn hm π (translateCurve σ τ)
    have hc := (abs_le.mp (hcost T)).2
    have hle := dtw_le_traversalCost (roundCurve R π) (translateCurve (roundCurve R σ) τ) T
    linarith

/-- Rounding `π` and `σ` to multiples of `R` perturbs `d_DTW^T(π, σ)` by at most
`(n + m - 1) * d * R`. -/
theorem abs_dtwt_roundCurve_sub_le {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hm : 0 < m) {R : ℝ} (hR : 0 < R)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) :
    |dtwt (roundCurve R π) (roundCurve R σ) - dtwt π σ| ≤
      ((n + m - 1 : ℕ) : ℝ) * ((d : ℝ) * R) := by
  rw [abs_le]
  constructor
  · obtain ⟨τ, hτ⟩ := exists_optimal_translation_lp hn hm (roundCurve R π) (roundCurve R σ)
    have h1 := (abs_le.mp (abs_dtw_roundCurve_sub_le hn hm hR π σ τ)).1
    have h2 := dtwt_le_dtw hn hm π σ τ
    linarith
  · obtain ⟨τ, hτ⟩ := exists_optimal_translation_lp hn hm π σ
    have h1 := (abs_le.mp (abs_dtw_roundCurve_sub_le hn hm hR π σ τ)).2
    have h2 := dtwt_le_dtw hn hm (roundCurve R π) (roundCurve R σ) τ
    linarith

/-! ### Partition of `B = [-δ, δ]^d + τ_start` into `n^d` boxes (`main.tex:325-338`) -/

/-- Membership in the bounding hypercube `B = [-δ, δ]^d + τ₀` (`main.tex:325`). -/
@[expose] def InBoundingBox {d : ℕ} {p : ℝ≥0∞} (δ : ℝ) (τ₀ x : LpPoint d p) : Prop :=
  ∀ k : Fin d, |x k - τ₀ k| ≤ δ

/-- Lower endpoint of the `idx`-th box interval along a single axis. -/
@[expose] noncomputable def boxLo (δ : ℝ) (n : ℕ) (c : ℝ) (idx : Fin n) : ℝ :=
  (c - δ) + (idx.val : ℝ) * (2 * δ / (n : ℝ))

/-- Upper endpoint of the `idx`-th box interval along a single axis. -/
@[expose] noncomputable def boxHi (δ : ℝ) (n : ℕ) (c : ℝ) (idx : Fin n) : ℝ :=
  (c - δ) + ((idx.val + 1 : ℕ) : ℝ) * (2 * δ / (n : ℝ))

/-- Unique 1D box index in `Fin n` for a coordinate `x` inside `[c - δ, c + δ]`. -/
noncomputable def coordBoxIdx (δ : ℝ) (n : ℕ) (hn : 0 < n) (c x : ℝ) : Fin n :=
  ⟨min (n - 1) (Int.toNat ⌊(x - (c - δ)) / (2 * δ / (n : ℝ))⌋), by omega⟩

/-- The `d`-dimensional box index in `Fin d → Fin n` assigned to a point `x`. -/
noncomputable def boxIndex {d : ℕ} {p : ℝ≥0∞} (δ : ℝ) (n : ℕ) (hn : 0 < n)
    (τ₀ x : LpPoint d p) : Fin d → Fin n :=
  fun k => coordBoxIdx δ n hn (τ₀ k) (x k)

/-- Membership in the closed box `B_b = ∏_k [boxLo (b k), boxHi (b k)]`. -/
@[expose] def InClosedBox {d : ℕ} {p : ℝ≥0∞} (δ : ℝ) (n : ℕ) (τ₀ : LpPoint d p)
    (b : Fin d → Fin n) (x : LpPoint d p) : Prop :=
  ∀ k : Fin d, boxLo δ n (τ₀ k) (b k) ≤ x k ∧ x k ≤ boxHi δ n (τ₀ k) (b k)

private theorem coordBoxIdx_bounds {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    {c x : ℝ} (hx : |x - c| ≤ δ) :
    let idx := coordBoxIdx δ n hn c x
    boxLo δ n c idx ≤ x ∧ x ≤ boxHi δ n c idx ∧
      (idx.val + 1 < n → x < boxHi δ n c idx) := by
  dsimp only
  set s : ℝ := 2 * δ / (n : ℝ)
  have hs : 0 < s := by positivity
  have hns : (n : ℝ) * s = 2 * δ := by
    dsimp [s]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn']
  have hx1 : c - δ ≤ x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ≤ c + δ := by linarith [(abs_le.mp hx).2]
  set t : ℝ := (x - (c - δ)) / s
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hs.le
  have htn : t ≤ (n : ℝ) := by
    rw [div_le_iff₀ hs]
    linarith [hns]
  set q : ℤ := ⌊t⌋
  have hq0 : 0 ≤ q := Int.floor_nonneg.mpr ht0
  have hq_le : (q : ℝ) ≤ t := Int.floor_le t
  have hlt_q1 : t < (q : ℝ) + 1 := Int.lt_floor_add_one t
  have hq_nat : (q.toNat : ℝ) = (q : ℝ) := by
    have : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    exact_mod_cast this
  by_cases hlt : q.toNat < n
  · have hidx : (coordBoxIdx δ n hn c x).val = q.toNat := by
      change min (n - 1) q.toNat = q.toNat
      exact Nat.min_eq_right (by omega)
    refine ⟨?_, ?_, ?_⟩
    · unfold boxLo
      rw [hidx, hq_nat]
      have h1 : (q : ℝ) * s ≤ t * s := mul_le_mul_of_nonneg_right hq_le hs.le
      have hts : t * s = x - (c - δ) := div_mul_cancel₀ _ hs.ne'
      linarith
    · unfold boxHi
      rw [hidx, Nat.cast_add, Nat.cast_one, hq_nat]
      have h1 : t * s < ((q : ℝ) + 1) * s := mul_lt_mul_of_pos_right hlt_q1 hs
      have hts : t * s = x - (c - δ) := div_mul_cancel₀ _ hs.ne'
      linarith
    · intro _
      unfold boxHi
      rw [hidx, Nat.cast_add, Nat.cast_one, hq_nat]
      have h1 : t * s < ((q : ℝ) + 1) * s := mul_lt_mul_of_pos_right hlt_q1 hs
      have hts : t * s = x - (c - δ) := div_mul_cancel₀ _ hs.ne'
      linarith
  · have hidx : (coordBoxIdx δ n hn c x).val = n - 1 := by
      change min (n - 1) q.toNat = n - 1
      exact Nat.min_eq_left (by omega)
    have hqn : (n : ℝ) ≤ (q : ℝ) := by
      rw [← hq_nat]
      exact_mod_cast (not_lt.mp hlt)
    have hteq : t = (n : ℝ) := le_antisymm htn (hqn.trans hq_le)
    have hxeq : x = c + δ := by
      have hts : t * s = x - (c - δ) := div_mul_cancel₀ _ hs.ne'
      rw [hteq, hns] at hts
      linarith
    refine ⟨?_, ?_, fun h => by omega⟩
    · unfold boxLo
      rw [hidx, hxeq]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hmul : ((n - 1 : ℕ) : ℝ) * s ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_right hle hs.le
      linarith [hns]
    · unfold boxHi
      rw [hidx, hxeq, show n - 1 + 1 = n by omega]
      linarith [hns]

/-- Every point `x ∈ B` belongs to the closed box of its assigned `boxIndex`. -/
theorem inClosedBox_boxIndex {d : ℕ} {p : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    {τ₀ x : LpPoint d p} (hx : InBoundingBox δ τ₀ x) :
    InClosedBox δ n τ₀ (boxIndex δ n hn τ₀ x) x := fun k =>
  let h := coordBoxIdx_bounds hδ hn (hx k)
  ⟨h.1, h.2.1⟩

/-- Every point in a closed box `B_b` lies in the bounding box `B = [-δ, δ]^d + τ₀`. -/
theorem inBoundingBox_of_inClosedBox {d : ℕ} {p : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    {τ₀ x : LpPoint d p} {b : Fin d → Fin n} (hx : InClosedBox δ n τ₀ b x) :
    InBoundingBox δ τ₀ x := by
  intro k
  obtain ⟨hlo, hhi⟩ := hx k
  have hs : 0 < 2 * δ / (n : ℝ) := by positivity
  have hns : (n : ℝ) * (2 * δ / (n : ℝ)) = 2 * δ := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn']
  have hb_lo : τ₀ k - δ ≤ boxLo δ n (τ₀ k) (b k) := by
    unfold boxLo
    have : 0 ≤ ((b k).val : ℝ) * (2 * δ / (n : ℝ)) := by positivity
    linarith
  have hb_hi : boxHi δ n (τ₀ k) (b k) ≤ τ₀ k + δ := by
    unfold boxHi
    have hle : (((b k).val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (b k).isLt
    have hmul := mul_le_mul_of_nonneg_right hle hs.le
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Two boxes `b₁, b₂` are neighbors iff their indices differ by at most `1` in every coordinate
(equivalently, their closures intersect; `main.tex:336-337`). -/
@[expose] def IsNeighborBox {d n : ℕ} (b₁ b₂ : Fin d → Fin n) : Prop :=
  ∀ k : Fin d, |((b₁ k).val : ℤ) - ((b₂ k).val : ℤ)| ≤ 1

instance {d n : ℕ} : DecidableRel (@IsNeighborBox d n) := fun b₁ b₂ => by
  unfold IsNeighborBox
  infer_instance

theorem isNeighborBox_symm {d n : ℕ} {b₁ b₂ : Fin d → Fin n} (h : IsNeighborBox b₁ b₂) :
    IsNeighborBox b₂ b₁ := fun k => by
  rw [abs_sub_comm]
  exact h k

/-- The finite set `N(b)` of neighboring boxes of `b` (including `b` itself; `main.tex:336`). -/
def neighborBoxes {d n : ℕ} (b : Fin d → Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter (IsNeighborBox b)

theorem mem_neighborBoxes_iff {d n : ℕ} {b₁ b₂ : Fin d → Fin n} :
    b₂ ∈ neighborBoxes b₁ ↔ IsNeighborBox b₁ b₂ := by
  simp [neighborBoxes]

/-- Every box has at most `3^d` neighbors (in `ℝ^2`, at most `9`; `main.tex:337`). -/
theorem card_neighborBoxes_le {d n : ℕ} (b : Fin d → Fin n) :
    (neighborBoxes b).card ≤ 3 ^ d := by
  let S : Fin d → Finset (Fin n) := fun k =>
    Finset.univ.filter fun j : Fin n => |((b k).val : ℤ) - (j.val : ℤ)| ≤ 1
  have hsub : neighborBoxes b ⊆ Fintype.piFinset S := by
    intro b' hb'
    rw [Fintype.mem_piFinset]
    intro k
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighborBoxes_iff.mp hb') k⟩
  have hcard_S : ∀ k : Fin d, (S k).card ≤ 3 := fun k => by
    let f : Fin n → Fin 3 := fun j =>
      if j.val + 1 = (b k).val then 0
      else if j.val = (b k).val then 1
      else 2
    have hinj : Set.InjOn f (S k : Set (Fin n)) := by
      intro x hx y hy hxy
      have hx' : |((b k).val : ℤ) - (x.val : ℤ)| ≤ 1 := (Finset.mem_filter.mp hx).2
      have hy' : |((b k).val : ℤ) - (y.val : ℤ)| ≤ 1 := (Finset.mem_filter.mp hy).2
      have hxc : x.val + 1 = (b k).val ∨ x.val = (b k).val ∨ x.val = (b k).val + 1 := by
        rw [abs_le] at hx'; omega
      have hyc : y.val + 1 = (b k).val ∨ y.val = (b k).val ∨ y.val = (b k).val + 1 := by
        rw [abs_le] at hy'; omega
      dsimp only [f] at hxy
      rcases hxc with hx1 | hx2 | hx3 <;> rcases hyc with hy1 | hy2 | hy3
      · exact Fin.ext (by omega)
      · rw [ite_eq_left hx1, ite_eq_right (by omega), ite_eq_left hy2] at hxy; simp at hxy
      · rw [ite_eq_left hx1, ite_eq_right (by omega), ite_eq_right (by omega)] at hxy; simp at hxy
      · rw [ite_eq_right (by omega), ite_eq_left hx2, ite_eq_left hy1] at hxy; simp at hxy
      · exact Fin.ext (by omega)
      · rw [ite_eq_right (by omega), ite_eq_left hx2, ite_eq_right (by omega),
          ite_eq_right (by omega)] at hxy
        simp at hxy
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hy1] at hxy
        simp at hxy
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left hy2] at hxy
        simp at hxy
      · exact Fin.ext (by omega)
    calc
      (S k).card = ((S k).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 := by simp
  calc
    (neighborBoxes b).card ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
    _ = ∏ k : Fin d, (S k).card := Fintype.card_piFinset S
    _ ≤ ∏ _k : Fin d, 3 := by gcongr with k _; exact hcard_S k
    _ = 3 ^ d := by simp

/-- If two points `x, y ∈ B` satisfy `‖x - y‖_p ≤ 2δ/n`, then their boxes are neighbors. -/
theorem isNeighborBox_of_norm_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 0 < n) {τ₀ x y : LpPoint d p}
    (hx : InBoundingBox δ τ₀ x) (hy : InBoundingBox δ τ₀ y)
    (hdist : ‖x - y‖ ≤ 2 * δ / (n : ℝ)) :
    IsNeighborBox (boxIndex δ n hn τ₀ x) (boxIndex δ n hn τ₀ y) := by
  intro k
  have habs_le : |x k - y k| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using abs_apply_le_norm_lp (x - y) k
  have hcoord : |x k - y k| ≤ 2 * δ / (n : ℝ) := habs_le.trans hdist
  have h1 := coordBoxIdx_bounds hδ hn (hx k)
  have h2 := coordBoxIdx_bounds hδ hn (hy k)
  set ix := coordBoxIdx δ n hn (τ₀ k) (x k)
  set iy := coordBoxIdx δ n hn (τ₀ k) (y k)
  have hs : 0 < 2 * δ / (n : ℝ) := by positivity
  have hxy : iy.val ≤ ix.val + 1 := by
    by_cases hlast : ix.val + 1 < n
    · have hxlt : x k < boxHi δ n (τ₀ k) ix := h1.2.2 hlast
      have hyle : y k ≤ x k + 2 * δ / (n : ℝ) := by linarith [(abs_le.mp hcoord).1]
      have hlo : boxLo δ n (τ₀ k) iy ≤ y k := h2.1
      unfold boxLo at hlo
      unfold boxHi at hxlt
      have hlt_mul : (iy.val : ℝ) * (2 * δ / (n : ℝ)) <
          ((ix.val + 2 : ℕ) : ℝ) * (2 * δ / (n : ℝ)) := by
        push_cast at hxlt ⊢; linarith
      have hlt_real : (iy.val : ℝ) < ((ix.val + 2 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hlt_mul hs.le
      have hlt_nat : iy.val < ix.val + 2 := by exact_mod_cast hlt_real
      omega
    · have := iy.isLt; omega
  have hyx : ix.val ≤ iy.val + 1 := by
    by_cases hlast : iy.val + 1 < n
    · have hylt : y k < boxHi δ n (τ₀ k) iy := h2.2.2 hlast
      have hxle : x k ≤ y k + 2 * δ / (n : ℝ) := by linarith [(abs_le.mp hcoord).2]
      have hlo : boxLo δ n (τ₀ k) ix ≤ x k := h1.1
      unfold boxLo at hlo
      unfold boxHi at hylt
      have hlt_mul : (ix.val : ℝ) * (2 * δ / (n : ℝ)) <
          ((iy.val + 2 : ℕ) : ℝ) * (2 * δ / (n : ℝ)) := by
        push_cast at hylt ⊢; linarith
      have hlt_real : (ix.val : ℝ) < ((iy.val + 2 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hlt_mul hs.le
      have hlt_nat : ix.val < iy.val + 2 := by exact_mod_cast hlt_real
      omega
    · have := ix.isLt; omega
  rw [abs_le]
  change -1 ≤ (ix.val : ℤ) - (iy.val : ℤ) ∧ (ix.val : ℤ) - (iy.val : ℤ) ≤ 1
  omega

/-! ### Dense boxes, Observation `obs:dense_box`, and Lemma `lem:dense_cell` -/

/-- Number of pairs `(i, j) ∈ [n] × [m]` whose difference `π_i - σ_j` lies in `B` and is assigned
to box `b`. -/
noncomputable def boxCount {d n m : ℕ} {p : ℝ≥0∞} (δ : ℝ) (hn : 0 < n)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p)
    (b : Fin d → Fin n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin m)).filter fun q =>
    InBoundingBox δ τ₀ (π q.1 - σ q.2) ∧ boxIndex δ n hn τ₀ (π q.1 - σ q.2) = b).card

/-- **Definition (Dense Box, `main.tex:328-330`)**:
a box `b` is dense iff at least `n / (2 · 3^d)` (for `d = 2`: `n / 18`) points of the multiset
`P = {π_i - σ_j}` lie in `b`. -/
def IsDenseBox {d n m : ℕ} {p : ℝ≥0∞} (δ : ℝ) (hn : 0 < n)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p)
    (b : Fin d → Fin n) : Prop :=
  n ≤ 2 * 3 ^ d * boxCount δ hn π σ τ₀ b

/-- The finite set of all dense boxes. -/
noncomputable def denseBoxes {d n m : ℕ} {p : ℝ≥0∞} (δ : ℝ) (hn : 0 < n)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p) :
    Finset (Fin d → Fin n) := by
  classical
  exact Finset.univ.filter (IsDenseBox δ hn π σ τ₀)

theorem mem_denseBoxes_iff {d n m : ℕ} {p : ℝ≥0∞} (δ : ℝ) (hn : 0 < n)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p)
    (b : Fin d → Fin n) :
    b ∈ denseBoxes δ hn π σ τ₀ ↔ IsDenseBox δ hn π σ τ₀ b := by
  classical
  simp [denseBoxes]

/-- Sum of `boxCount` over all `n^d` boxes is at most `n * m`. -/
theorem sum_boxCount_le {d n m : ℕ} {p : ℝ≥0∞} (δ : ℝ) (hn : 0 < n)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p) :
    ∑ b : Fin d → Fin n, boxCount δ hn π σ τ₀ b ≤ n * m := by
  classical
  let S : Finset (Fin n × Fin m) :=
    Finset.univ.filter fun q => InBoundingBox δ τ₀ (π q.1 - σ q.2)
  have hsum : ∑ b : Fin d → Fin n, boxCount δ hn π σ τ₀ b = S.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun q : Fin n × Fin m => boxIndex δ n hn τ₀ (π q.1 - σ q.2))
      (s := S) (t := (Finset.univ : Finset (Fin d → Fin n)))
      (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold boxCount S
    congr 1
    ext q
    simp
  rw [hsum]
  calc
    S.card ≤ (Finset.univ : Finset (Fin n × Fin m)).card := Finset.card_filter_le _ _
    _ = n * m := by simp [Fintype.card_prod]

/-- **Observation `obs:dense_box` (general dimension `d`, `main.tex:332-334`)**:
there are at most `2 * 3^d * m` dense boxes. -/
theorem card_denseBoxes_le {d n m : ℕ} {p : ℝ≥0∞} (δ : ℝ) (hn : 0 < n)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p) :
    (denseBoxes δ hn π σ τ₀).card ≤ 2 * 3 ^ d * m := by
  have h1 : (denseBoxes δ hn π σ τ₀).card * n ≤
      ∑ b ∈ denseBoxes δ hn π σ τ₀, 2 * 3 ^ d * boxCount δ hn π σ τ₀ b := by
    calc
      (denseBoxes δ hn π σ τ₀).card * n = ∑ _b ∈ denseBoxes δ hn π σ τ₀, n := by simp
      _ ≤ ∑ b ∈ denseBoxes δ hn π σ τ₀, 2 * 3 ^ d * boxCount δ hn π σ τ₀ b :=
        Finset.sum_le_sum fun b hb => (mem_denseBoxes_iff δ hn π σ τ₀ b).mp hb
  have h2 : ∑ b ∈ denseBoxes δ hn π σ τ₀, 2 * 3 ^ d * boxCount δ hn π σ τ₀ b ≤
      2 * 3 ^ d * (n * m) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans
      (sum_boxCount_le δ hn π σ τ₀)
  have h3 : (denseBoxes δ hn π σ τ₀).card * n ≤ (2 * 3 ^ d * m) * n := by
    calc
      (denseBoxes δ hn π σ τ₀).card * n ≤ 2 * 3 ^ d * (n * m) := h1.trans h2
      _ = (2 * 3 ^ d * m) * n := by ring
  exact Nat.le_of_mul_le_mul_right h3 hn

/-- **Observation `obs:dense_box` (`ℝ^2`, `main.tex:332-334`)**:
there are at most `18 * m` dense boxes. -/
theorem card_denseBoxes_le_two {n m : ℕ} {p : ℝ≥0∞} (δ : ℝ) (hn : 0 < n)
    (π : Curve (LpPoint 2 p) n) (σ : Curve (LpPoint 2 p) m) (τ₀ : LpPoint 2 p) :
    (denseBoxes δ hn π σ τ₀).card ≤ 18 * m := by
  simpa using card_denseBoxes_le δ hn π σ τ₀

/-- **Lemma `lem:dense_cell` (`main.tex:339-341`, proof `main.tex:521-523`)**:
if `d_DTW^T(π, σ) ≤ δ` (with `0 < m ≤ n` and `0 < δ`), then there exists a dense box `b_j`, a
neighbor `b_i ∈ N(b_j)`, and a translation `τ ∈ B_{b_i}` such that `d_DTW(π, σ + τ) ≤ δ`. -/
theorem exists_denseBox_neighbor_of_dtwt_le {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m)
    (hdtwt : dtwt π σ ≤ δ) :
    ∃ b_j ∈ denseBoxes δ hn π σ (tauStart hn hm π σ),
      ∃ b_i ∈ neighborBoxes b_j,
        ∃ τ : LpPoint d p,
          InClosedBox δ n (tauStart hn hm π σ) b_i τ ∧
          dtw π (translateCurve σ τ) ≤ δ := by
  classical
  let τ₀ := tauStart hn hm π σ
  obtain ⟨τ, hτ_eq⟩ := exists_optimal_translation_lp hn hm π σ
  have hτ_le : dtw π (translateCurve σ τ) ≤ δ := hτ_eq.symm ▸ hdtwt
  have hτ_in_B : InBoundingBox δ τ₀ τ := fun k => by
    have hfirst : ‖τ - τ₀‖ ≤ dtw π (translateCurve σ τ) := by
      have heq : ‖τ - τ₀‖ = ‖π ⟨0, hn⟩ - (σ ⟨0, hm⟩ + τ)‖ := by
        rw [norm_sub_rev]; congr 1; simp [τ₀, tauStart_eq, sub_sub]
      rw [heq]
      exact norm_start_le_dtw hn hm π (translateCurve σ τ)
    have habs : |τ k - τ₀ k| ≤ ‖τ - τ₀‖ := by
      simpa [PiLp.sub_apply] using abs_apply_le_norm_lp (τ - τ₀) k
    exact habs.trans (hfirst.trans hτ_le)
  let b_i := boxIndex δ n hn τ₀ τ
  by_contra hnone
  push Not at hnone
  -- No neighbor of `b_i` is dense.
  have hnot_dense : ∀ b_j ∈ neighborBoxes b_i, ¬ IsDenseBox δ hn π σ τ₀ b_j := by
    intro b_j hbj hdj
    have hbi_nb : b_i ∈ neighborBoxes b_j :=
      mem_neighborBoxes_iff.mpr (isNeighborBox_symm (mem_neighborBoxes_iff.mp hbj))
    have := hnone b_j ((mem_denseBoxes_iff δ hn π σ τ₀ b_j).mpr hdj) b_i hbi_nb τ
      (inClosedBox_boxIndex hδ hn hτ_in_B)
    linarith
  obtain ⟨T, hT⟩ := exists_optimal_traversal hn hm π (translateCurve σ τ)
  have hT_le : traversalCost π (translateCurve σ τ) T ≤ δ := hT.symm ▸ hτ_le
  -- Every pair in `T` at distance `≤ 2δ/n` from `τ` lies in `B` and falls in `neighborBoxes b_i`.
  let w : Fin n × Fin m → ℝ := fun q => ‖(π q.1 - σ q.2) - τ‖
  let S : Finset (Fin n × Fin m) := T.cells.toFinset
  let closePairs : Finset (Fin n × Fin m) := S.filter fun q => w q ≤ 2 * δ / (n : ℝ)
  let farPairs : Finset (Fin n × Fin m) := S.filter fun q => ¬ (w q ≤ 2 * δ / (n : ℝ))
  have hclose_sub : closePairs ⊆ (neighborBoxes b_i).biUnion fun b_j =>
      Finset.univ.filter fun q : Fin n × Fin m =>
        InBoundingBox δ τ₀ (π q.1 - σ q.2) ∧ boxIndex δ n hn τ₀ (π q.1 - σ q.2) = b_j := by
    intro q hq
    have hq_mem : q ∈ T.cells := List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
    have hq_dist : ‖(π q.1 - σ q.2) - τ‖ ≤ 2 * δ / (n : ℝ) := (Finset.mem_filter.mp hq).2
    have hq_B : InBoundingBox δ τ₀ (π q.1 - σ q.2) := fun k => by
      have habs : |(π q.1 - σ q.2) k - τ₀ k| ≤ ‖(π q.1 - σ q.2) - τ₀‖ := by
        simpa [PiLp.sub_apply] using abs_apply_le_norm_lp ((π q.1 - σ q.2) - τ₀) k
      exact habs.trans (norm_pair_sub_tauStart_le_of_traversalCost_le hn hm π σ τ T hT_le hq_mem)
    have hnb : IsNeighborBox b_i (boxIndex δ n hn τ₀ (π q.1 - σ q.2)) :=
      isNeighborBox_symm (isNeighborBox_of_norm_sub_le hδ hn hq_B hτ_in_B hq_dist)
    exact Finset.mem_biUnion.mpr ⟨boxIndex δ n hn τ₀ (π q.1 - σ q.2),
      mem_neighborBoxes_iff.mpr hnb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_B, rfl⟩⟩
  have hclose_card : 2 * closePairs.card < n := by
    have hcard_box : ∀ b_j : Fin d → Fin n,
        (Finset.univ.filter fun q : Fin n × Fin m =>
          InBoundingBox δ τ₀ (π q.1 - σ q.2) ∧ boxIndex δ n hn τ₀ (π q.1 - σ q.2) = b_j).card =
        boxCount δ hn π σ τ₀ b_j := fun b_j => by
      unfold boxCount
      congr 1
    have h1 : closePairs.card ≤ ∑ b_j ∈ neighborBoxes b_i, boxCount δ hn π σ τ₀ b_j := by
      refine (Finset.card_le_card hclose_sub).trans ?_
      refine Finset.card_biUnion_le.trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun b_j _ => hcard_box b_j
    have h2 : ∀ b_j ∈ neighborBoxes b_i, 2 * 3 ^ d * boxCount δ hn π σ τ₀ b_j < n :=
      fun b_j hbj => Nat.lt_of_not_ge (hnot_dense b_j hbj)
    have h3 : 2 * 3 ^ d * closePairs.card ≤
        ∑ b_j ∈ neighborBoxes b_i, 2 * 3 ^ d * boxCount δ hn π σ τ₀ b_j := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ h1
    have hnb_ne : (neighborBoxes b_i).Nonempty :=
      ⟨b_i, mem_neighborBoxes_iff.mpr fun k => by simp⟩
    have h4 : ∑ b_j ∈ neighborBoxes b_i, 2 * 3 ^ d * boxCount δ hn π σ τ₀ b_j <
        ∑ _b_j ∈ neighborBoxes b_i, n :=
      Finset.sum_lt_sum_of_nonempty hnb_ne h2
    have h5 : ∑ _b_j ∈ neighborBoxes b_i, n ≤ 3 ^ d * n := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right n (card_neighborBoxes_le b_i)
    have h6 : 2 * 3 ^ d * closePairs.card < 3 ^ d * n := lt_of_le_of_lt h3 (lt_of_lt_of_le h4 h5)
    have hpow : 0 < 3 ^ d := by positivity
    have h7 : 3 ^ d * (2 * closePairs.card) < 3 ^ d * n := by linarith
    exact Nat.lt_of_mul_lt_mul_left h7
  have htot_card : closePairs.card + farPairs.card = T.cells.length := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p :=
      fun q => w q ≤ 2 * δ / (n : ℝ))
    have hScard : S.card = T.cells.length := List.toFinset_card_of_nodup T.nodup
    exact hpart.trans hScard
  have hlen_ge : n ≤ T.cells.length := (le_max_left n m).trans T.max_le_length
  have hfar_card : n < 2 * farPairs.card := by omega
  have hfar_pos : 0 < farPairs.card := by omega
  -- Sum over `farPairs` strictly exceeds `δ`.
  have hsum_eq : traversalCost π (translateCurve σ τ) T = ∑ q ∈ S, w q := by
    rw [traversalCost_eq_sum, ← List.sum_toFinset _ T.nodup]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [translateCurve_apply, w]
    congr 1; abel
  have hfar_sum_gt : (farPairs.card : ℝ) * (2 * δ / (n : ℝ)) < ∑ q ∈ farPairs, w q := by
    have hne : farPairs.Nonempty := Finset.card_pos.mp hfar_pos
    have hq_gt : ∀ q ∈ farPairs, 2 * δ / (n : ℝ) < w q :=
      fun q hq => lt_of_not_ge (Finset.mem_filter.mp hq).2
    have hlt : ∑ _q ∈ farPairs, (2 * δ / (n : ℝ)) < ∑ q ∈ farPairs, w q :=
      Finset.sum_lt_sum_of_nonempty hne hq_gt
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    exact hlt
  have hfar_le_total : ∑ q ∈ farPairs, w q ≤ traversalCost π (translateCurve σ τ) T := by
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => norm_nonneg _
  have hdelta_lt : δ < (farPairs.card : ℝ) * (2 * δ / (n : ℝ)) := by
    have hfar_real : (n : ℝ) < 2 * (farPairs.card : ℝ) := by exact_mod_cast hfar_card
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [show (farPairs.card : ℝ) * (2 * δ / (n : ℝ)) = (2 * (farPairs.card : ℝ)) * δ / (n : ℝ)
      by ring]
    rw [lt_div_iff₀ hn_pos]
    nlinarith
  linarith

/-! ### Candidate translation grid `Q` and Lemma `lem:correctness` (`main.tex:344-356`) -/

/-- All grid points `R * ℤ^d` lying inside the closed box `B_b`. -/
noncomputable def gridPointsInBox {d : ℕ} {p : ℝ≥0∞} (R δ : ℝ) (n : ℕ) (τ₀ : LpPoint d p)
    (b : Fin d → Fin n) : Finset (LpPoint d p) := by
  classical
  let coordSet : Fin d → Finset ℝ := fun k =>
    (Finset.Icc ⌈boxLo δ n (τ₀ k) (b k) / R⌉ ⌊boxHi δ n (τ₀ k) (b k) / R⌋).image
      (fun z : ℤ => (z : ℝ) * R)
  exact (Fintype.piFinset coordSet).image (WithLp.toLp p)

theorem mem_gridPointsInBox_iff {d : ℕ} {p : ℝ≥0∞} {R : ℝ} (hR : 0 < R) (δ : ℝ) (n : ℕ)
    (τ₀ : LpPoint d p) (b : Fin d → Fin n) (q : LpPoint d p) :
    q ∈ gridPointsInBox R δ n τ₀ b ↔
      InClosedBox δ n τ₀ b q ∧ ∀ k : Fin d, ∃ z : ℤ, q k = (z : ℝ) * R := by
  classical
  unfold gridPointsInBox InClosedBox
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rcases hf k with ⟨z, ⟨hz1, hz2⟩, hfz⟩
      have h1 : boxLo δ n (τ₀ k) (b k) / R ≤ (z : ℝ) := Int.ceil_le.mp hz1
      have h2 : (z : ℝ) ≤ boxHi δ n (τ₀ k) (b k) / R := Int.le_floor.mp hz2
      simp only [← hfz]
      exact ⟨(div_le_iff₀ hR).mp h1, (le_div_iff₀ hR).mp h2⟩
    · rcases hf k with ⟨z, _, hfz⟩
      exact ⟨z, by simp only [← hfz]⟩
  · rintro ⟨hbox, hmult⟩
    refine ⟨WithLp.ofLp q, fun k => ?_, rfl⟩
    obtain ⟨z, hz⟩ := hmult k
    refine ⟨z, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, hz.symm⟩
    · exact (div_le_iff₀ hR).mpr (by simpa [hz] using (hbox k).1)
    · exact (le_div_iff₀ hR).mpr (by simpa [hz] using (hbox k).2)

/-- Every point `τ` in a closed box `B_b` of side `2δ/n ≥ R` is within `< R` in every coordinate
of some grid point `q ∈ gridPointsInBox R δ n τ₀ b`. -/
theorem exists_gridPoint_in_box_close {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R δ : ℝ} (hR : 0 < R) {n : ℕ} (hside : R ≤ 2 * δ / (n : ℝ))
    (τ₀ : LpPoint d p) (b : Fin d → Fin n) {τ : LpPoint d p}
    (hτ : InClosedBox δ n τ₀ b τ) :
    ∃ q ∈ gridPointsInBox R δ n τ₀ b,
      (∀ k : Fin d, |τ k - q k| < R) ∧ ‖τ - q‖ ≤ (d : ℝ) * R := by
  have hcoord : ∀ k : Fin d, ∃ z : ℤ,
      boxLo δ n (τ₀ k) (b k) ≤ (z : ℝ) * R ∧ (z : ℝ) * R ≤ boxHi δ n (τ₀ k) (b k) ∧
      |τ k - (z : ℝ) * R| < R := by
    intro k
    obtain ⟨hlo, hhi⟩ := hτ k
    have hwidth : boxHi δ n (τ₀ k) (b k) - boxLo δ n (τ₀ k) (b k) = 2 * δ / (n : ℝ) := by
      unfold boxHi boxLo; push_cast; ring
    let z0 : ℤ := ⌊τ k / R⌋
    have hz0_le : (z0 : ℝ) * R ≤ τ k := by
      have := Int.floor_le (τ k / R)
      exact (le_div_iff₀ hR).mp this
    have hz0_lt : τ k < ((z0 + 1 : ℤ) : ℝ) * R := by
      have := Int.lt_floor_add_one (τ k / R)
      push_cast
      exact (div_lt_iff₀ hR).mp this
    by_cases h1 : boxLo δ n (τ₀ k) (b k) ≤ (z0 : ℝ) * R
    · refine ⟨z0, h1, hz0_le.trans hhi, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      push_cast at hz0_lt
      linarith
    · refine ⟨z0 + 1, by linarith, ?_, ?_⟩
      · push_cast
        linarith
      · rw [abs_of_neg (by linarith)]
        push_cast
        linarith
  choose z hz using hcoord
  let q : LpPoint d p := WithLp.toLp p fun k => (z k : ℝ) * R
  have hq_mem : q ∈ gridPointsInBox R δ n τ₀ b :=
    (mem_gridPointsInBox_iff hR δ n τ₀ b q).mpr ⟨fun k => ⟨(hz k).1, (hz k).2.1⟩, fun k => ⟨z k,
      rfl⟩⟩
  have hq_coord : ∀ k : Fin d, |τ k - q k| < R := fun k => (hz k).2.2
  have hq_norm : ‖τ - q‖ ≤ (d : ℝ) * R :=
    norm_lp_le_mul_of_forall_abs_le fun k => by
      simpa [PiLp.sub_apply] using (hq_coord k).le
  exact ⟨q, hq_mem, hq_coord, hq_norm⟩

/-- Number of grid points of spacing `R` inside any single box `B_b` is at most
`(⌊(2δ/n) / R⌋₊ + 2)^d`. -/
theorem card_gridPointsInBox_le {d : ℕ} {p : ℝ≥0∞} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {n : ℕ} (hn : 0 < n) (τ₀ : LpPoint d p) (b : Fin d → Fin n) :
    ((gridPointsInBox R δ n τ₀ b).card : ℝ) ≤ ((2 * δ / (n : ℝ)) / R + 1) ^ d := by
  classical
  let coordSet : Fin d → Finset ℝ := fun k =>
    (Finset.Icc ⌈boxLo δ n (τ₀ k) (b k) / R⌉ ⌊boxHi δ n (τ₀ k) (b k) / R⌋).image
      (fun z : ℤ => (z : ℝ) * R)
  have hcard_k : ∀ k : Fin d, ((coordSet k).card : ℝ) ≤ (2 * δ / (n : ℝ)) / R + 1 := by
    intro k
    have hwidth : boxHi δ n (τ₀ k) (b k) - boxLo δ n (τ₀ k) (b k) = 2 * δ / (n : ℝ) := by
      unfold boxHi boxLo; push_cast; ring
    have hle1 : (coordSet k).card ≤
        (Finset.Icc ⌈boxLo δ n (τ₀ k) (b k) / R⌉ ⌊boxHi δ n (τ₀ k) (b k) / R⌋).card :=
      Finset.card_image_le
    set loI : ℤ := ⌈boxLo δ n (τ₀ k) (b k) / R⌉
    set hiI : ℤ := ⌊boxHi δ n (τ₀ k) (b k) / R⌋
    have hcard_icc : ((Finset.Icc loI hiI).card : ℝ) ≤ (2 * δ / (n : ℝ)) / R + 1 := by
      by_cases hle : loI ≤ hiI
      · rw [Int.card_Icc]
        have hnonneg : 0 ≤ hiI + 1 - loI := by omega
        have hcast : (((hiI + 1 - loI).toNat : ℕ) : ℝ) = (hiI : ℝ) + 1 - (loI : ℝ) := by
          have : ((hiI + 1 - loI).toNat : ℤ) = hiI + 1 - loI := Int.toNat_of_nonneg hnonneg
          exact_mod_cast this
        rw [hcast]
        have h1 : boxLo δ n (τ₀ k) (b k) / R ≤ (loI : ℝ) := Int.le_ceil _
        have h2 : (hiI : ℝ) ≤ boxHi δ n (τ₀ k) (b k) / R := Int.floor_le _
        have hdiff : boxHi δ n (τ₀ k) (b k) / R - boxLo δ n (τ₀ k) (b k) / R =
            (2 * δ / (n : ℝ)) / R := by rw [← sub_div, hwidth]
        linarith
      · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero]
        positivity
    exact (Nat.cast_le.mpr hle1).trans hcard_icc
  have h1 : (gridPointsInBox R δ n τ₀ b).card ≤ ∏ k : Fin d, (coordSet k).card := by
    unfold gridPointsInBox
    calc
      ((Fintype.piFinset coordSet).image (WithLp.toLp p)).card ≤
          (Fintype.piFinset coordSet).card := Finset.card_image_le
      _ = ∏ k : Fin d, (coordSet k).card := Fintype.card_piFinset coordSet
  calc
    ((gridPointsInBox R δ n τ₀ b).card : ℝ) ≤ (∏ k : Fin d, (coordSet k).card : ℕ) :=
      Nat.cast_le.mpr h1
    _ = ∏ k : Fin d, ((coordSet k).card : ℝ) := by rw [Nat.cast_prod]
    _ ≤ ∏ _k : Fin d, ((2 * δ / (n : ℝ)) / R + 1) := by
      gcongr with k _
      exact hcard_k k
    _ = ((2 * δ / (n : ℝ)) / R + 1) ^ d := by simp

/-- The candidate set of translations `Q = ⋃_{B_j dense} ⋃_{B_i ∈ N(B_j)} (𝒢_R ∩ B_i)`
(`main.tex:349`). -/
noncomputable def candidateTranslations {d n m : ℕ} {p : ℝ≥0∞} (R δ : ℝ) (hn : 0 < n)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p) :
    Finset (LpPoint d p) := by
  classical
  exact (denseBoxes δ hn π σ τ₀).biUnion fun b_j =>
    (neighborBoxes b_j).biUnion fun b_i => gridPointsInBox R δ n τ₀ b_i

/-- Every candidate translation `q ∈ Q` lies in `B = [-δ, δ]^d + τ₀` and on `R * ℤ^d`. -/
theorem mem_candidateTranslations_props {d n m : ℕ} {p : ℝ≥0∞} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hn : 0 < n)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p)
    {q : LpPoint d p} (hq : q ∈ candidateTranslations R δ hn π σ τ₀) :
    InBoundingBox δ τ₀ q ∧ ∀ k : Fin d, ∃ z : ℤ, q k = (z : ℝ) * R := by
  classical
  unfold candidateTranslations at hq
  rcases Finset.mem_biUnion.mp hq with ⟨_, _, hq1⟩
  rcases Finset.mem_biUnion.mp hq1 with ⟨b_i, _, hq2⟩
  obtain ⟨hbox, hgrid⟩ := (mem_gridPointsInBox_iff hR δ n τ₀ b_i q).mp hq2
  exact ⟨inBoundingBox_of_inClosedBox hδ hn hbox, hgrid⟩

/-- Cardinality bound on `Q`: for `R = δ * ε / (2 * d * n)` and `0 < ε ≤ 1`,
`|Q| ≤ 2 * 9^d * (4d + 1)^d * m / ε^d` (`O_d(m / ε^d)`, and in `ℝ^2`: `O(m / ε^2)`;
`main.tex:351`). -/
theorem card_candidateTranslations_le {d n m : ℕ} {p : ℝ≥0∞} (hd : 0 < d) (hn : 0 < n)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) (τ₀ : LpPoint d p) :
    ((candidateTranslations (δ * ε / (2 * (d : ℝ) * (n : ℝ))) δ hn π σ τ₀).card : ℝ) ≤
      (2 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d) * (m : ℝ) / ε ^ d := by
  classical
  set R : ℝ := δ * ε / (2 * (d : ℝ) * (n : ℝ))
  have hR : 0 < R := by positivity
  have hratio : (2 * δ / (n : ℝ)) / R = 4 * (d : ℝ) / ε := by
    dsimp [R]
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp [hδ.ne', hε.ne', hd', hn']
    ring
  have hbox : ∀ b : Fin d → Fin n,
      ((gridPointsInBox R δ n τ₀ b).card : ℝ) ≤ (4 * (d : ℝ) + 1) ^ d / ε ^ d := fun b => by
    have h1 := card_gridPointsInBox_le hR hδ hn τ₀ b
    rw [hratio] at h1
    have hle : 4 * (d : ℝ) / ε + 1 ≤ (4 * (d : ℝ) + 1) / ε := by
      rw [add_div]
      gcongr
      exact (le_div_iff₀ hε).mpr (by linarith)
    calc
      ((gridPointsInBox R δ n τ₀ b).card : ℝ) ≤ (4 * (d : ℝ) / ε + 1) ^ d := h1
      _ ≤ ((4 * (d : ℝ) + 1) / ε) ^ d := pow_le_pow_left₀ (by positivity) hle d
      _ = (4 * (d : ℝ) + 1) ^ d / ε ^ d := div_pow _ _ _
  have hbi : (candidateTranslations R δ hn π σ τ₀).card ≤
      ∑ b_j ∈ denseBoxes δ hn π σ τ₀,
        ∑ b_i ∈ neighborBoxes b_j, (gridPointsInBox R δ n τ₀ b_i).card := by
    unfold candidateTranslations
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  have hreal : ((candidateTranslations R δ hn π σ τ₀).card : ℝ) ≤
      ((denseBoxes δ hn π σ τ₀).card : ℝ) * ((3 ^ d : ℕ) : ℝ) *
        ((4 * (d : ℝ) + 1) ^ d / ε ^ d) := by
    calc
      ((candidateTranslations R δ hn π σ τ₀).card : ℝ)
          ≤ ∑ b_j ∈ denseBoxes δ hn π σ τ₀,
              ∑ b_i ∈ neighborBoxes b_j, ((gridPointsInBox R δ n τ₀ b_i).card : ℝ) := by
            have := Nat.cast_le (α := ℝ).mpr hbi
            simpa only [Nat.cast_sum] using this
      _ ≤ ∑ b_j ∈ denseBoxes δ hn π σ τ₀,
              ∑ _b_i ∈ neighborBoxes b_j, ((4 * (d : ℝ) + 1) ^ d / ε ^ d) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun b_i _ => hbox b_i
      _ ≤ ∑ _b_j ∈ denseBoxes δ hn π σ τ₀,
              ((3 ^ d : ℕ) : ℝ) * ((4 * (d : ℝ) + 1) ^ d / ε ^ d) := by
            refine Finset.sum_le_sum fun b_j _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_neighborBoxes_le b_j))
              (by positivity)
      _ = ((denseBoxes δ hn π σ τ₀).card : ℝ) *
            (((3 ^ d : ℕ) : ℝ) * ((4 * (d : ℝ) + 1) ^ d / ε ^ d)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by ring
  have hdense : ((denseBoxes δ hn π σ τ₀).card : ℝ) ≤ (2 * 3 ^ d : ℝ) * (m : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (card_denseBoxes_le δ hn π σ τ₀)
    push_cast at this ⊢
    exact this
  calc
    ((candidateTranslations R δ hn π σ τ₀).card : ℝ)
        ≤ ((2 * 3 ^ d : ℝ) * (m : ℝ)) * ((3 ^ d : ℕ) : ℝ) * ((4 * (d : ℝ) + 1) ^ d / ε ^ d) := by
          refine hreal.trans ?_
          gcongr
    _ = (2 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d) * (m : ℝ) / ε ^ d := by
          push_cast
          have h9 : (3 : ℝ) ^ d * (3 : ℝ) ^ d = (9 : ℝ) ^ d := by
            rw [← mul_pow]; norm_num
          calc
            2 * (3 : ℝ) ^ d * (m : ℝ) * (3 : ℝ) ^ d * ((4 * (d : ℝ) + 1) ^ d / ε ^ d)
                = 2 * ((3 : ℝ) ^ d * (3 : ℝ) ^ d) * (4 * (d : ℝ) + 1) ^ d * (m : ℝ) / ε ^ d := by
                  ring
            _ = (2 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d) * (m : ℝ) / ε ^ d := by rw [h9]

/-- **Lemma `lem:correctness` (`main.tex:354-356`, proof `main.tex:525-532`)**:
for `d ≥ 1`, `0 < m ≤ n`, `δ > 0`, `0 < ε ≤ 4 * d` (in particular `0 < ε ≤ 1`), and grid spacing
`R = δ * ε / (2 * d * n)` (which for `d = 2` is literally `δ * ε / (4 * n)`), if
`d_DTW(π, σ + q) > (1 + ε) * δ` for every `q ∈ Q`, then `d_DTW^T(π, σ) > δ`. -/
theorem dtwt_gt_of_forall_candidate_gt {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 0 < d) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε_le : ε ≤ 4 * (d : ℝ))
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m)
    (hQ : ∀ q ∈ candidateTranslations (δ * ε / (2 * (d : ℝ) * (n : ℝ))) δ hn π σ
        (tauStart hn hm π σ),
      (1 + ε) * δ < dtw π (translateCurve σ q)) :
    δ < dtwt π σ := by
  by_contra hle
  push Not at hle
  set R : ℝ := δ * ε / (2 * (d : ℝ) * (n : ℝ))
  have hR : 0 < R := by positivity
  have hside : R ≤ 2 * δ / (n : ℝ) := by
    dsimp [R]
    have hd' : (0 : ℝ) < (d : ℝ) := by positivity
    have hn' : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hn']
    calc
      δ * ε * (n : ℝ) ≤ δ * (4 * (d : ℝ)) * (n : ℝ) := by gcongr
      _ = 2 * δ * (2 * (d : ℝ) * (n : ℝ)) := by ring
  obtain ⟨b_j, hbj, b_i, hbi, τ, hτ_box, hτ_dtw⟩ :=
    exists_denseBox_neighbor_of_dtwt_le hn hm hδ π σ hle
  obtain ⟨q, hq_box, _, hq_norm⟩ :=
    exists_gridPoint_in_box_close hR hside (tauStart hn hm π σ) b_i hτ_box
  have hq_mem : q ∈ candidateTranslations R δ hn π σ (tauStart hn hm π σ) := by
    classical
    unfold candidateTranslations
    exact Finset.mem_biUnion.mpr ⟨b_j, hbj, Finset.mem_biUnion.mpr ⟨b_i, hbi, hq_box⟩⟩
  have hlip := (abs_le.mp (abs_dtw_translate_sub_le hn hm π σ q τ)).2
  rw [norm_sub_rev] at hlip
  have hnm : ((n + m - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show n + m - 1 ≤ 2 * n by omega)
  have hdR : (d : ℝ) * R = δ * ε / (2 * (n : ℝ)) := by
    dsimp [R]
    have hd' : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd']
  have hstep1 : ((n + m - 1 : ℕ) : ℝ) * ‖τ - q‖ ≤ (2 * (n : ℝ)) * ((d : ℝ) * R) :=
    mul_le_mul hnm hq_norm (norm_nonneg _) (by positivity)
  have hstep2 : (2 * (n : ℝ)) * ((d : ℝ) * R) = ε * δ := by
    rw [hdR]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn']
  have hq_gt := hQ q hq_mem
  linarith

/-- Specialization of `dtwt_gt_of_forall_candidate_gt` to `ℝ^2` with exact grid resolution
`R = δ * ε / (4 * n)` (`main.tex:345, 354-356`). -/
theorem dtwt_gt_of_forall_candidate_gt_two {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (π : Curve (LpPoint 2 p) n) (σ : Curve (LpPoint 2 p) m)
    (hQ : ∀ q ∈ candidateTranslations (δ * ε / (4 * (n : ℝ))) δ hn π σ
        (tauStart hn hm π σ),
      (1 + ε) * δ < dtw π (translateCurve σ q)) :
    δ < dtwt π σ := by
  have hR_eq : δ * ε / (2 * ((2 : ℕ) : ℝ) * (n : ℝ)) = δ * ε / (4 * (n : ℝ)) := by
    norm_num
  have hε_le : ε ≤ 4 * ((2 : ℕ) : ℝ) := by norm_num; linarith
  refine dtwt_gt_of_forall_candidate_gt (by decide : 0 < 2) hn hm hmn hδ hε hε_le π σ ?_
  rw [hR_eq]
  exact hQ

/-! ### Deterministic cubic approximate decider (`main.tex:353-358`) -/

/-- Deterministic approximate decider evaluating `dtwDP` at every `q ∈ Q` (`main.tex:353-358`).
Returns `true` if some `q ∈ Q` satisfies `d_DTW(π, σ + q) ≤ (1 + ε) δ`, and `false` otherwise,
recording the total DP operation count `|Q| * (3 * n * m)` in `TimeM`. -/
noncomputable def cubicApproxDecider {d n m : ℕ} {p : ℝ≥0∞}
    (hn : 0 < n) (hm : 0 < m) (δ ε : ℝ)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) : TimeM ℕ Bool := by
  classical
  let R : ℝ := δ * ε / (2 * (d : ℝ) * (n : ℝ))
  let Q := candidateTranslations R δ hn π σ (tauStart hn hm π σ)
  let verdict : Bool := decide (∃ q ∈ Q,
    dtwDP hn hm (fun idx => ‖π idx.1 - translateCurve σ q idx.2‖) ≤ (1 + ε) * δ)
  exact ⟨verdict, Q.card * (3 * n * m)⟩

/-- Soundness of `cubicApproxDecider` (`main.tex:353-356`):
if it returns `true`, `d_DTW^T(π, σ) ≤ (1 + ε) δ`; if it returns `false`, `d_DTW^T(π, σ) > δ`. -/
theorem cubicApproxDecider_spec {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 0 < d) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) :
    ((cubicApproxDecider hn hm δ ε π σ).ret = true → dtwt π σ ≤ (1 + ε) * δ) ∧
    ((cubicApproxDecider hn hm δ ε π σ).ret = false → δ < dtwt π σ) := by
  classical
  unfold cubicApproxDecider
  dsimp only
  constructor
  · intro ht
    obtain ⟨q, _, hq⟩ := of_decide_eq_true ht
    rw [dtwDP_eq_dtw hn hm π (translateCurve σ q)] at hq
    exact (dtwt_le_dtw hn hm π σ q).trans hq
  · intro hf
    have hnot := of_decide_eq_false hf
    push Not at hnot
    refine dtwt_gt_of_forall_candidate_gt hd hn hm hmn hδ hε (by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith) π σ fun q hq => ?_
    have := hnot q hq
    rwa [dtwDP_eq_dtw hn hm π (translateCurve σ q)] at this

/-- Running-time bound for `cubicApproxDecider` (`main.tex:358`):
`O_d(n m^2 / ε^d)`, and in `ℝ^2` specifically `O(n m^2 / ε^2)` (`O(n^3 / ε^2)` for `n = m`). -/
theorem cubicApproxDecider_time_le {d n m : ℕ} {p : ℝ≥0∞}
    (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) :
    ((cubicApproxDecider hn hm δ ε π σ).time : ℝ) ≤
      (6 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d) * (n : ℝ) * (m : ℝ) ^ 2 / ε ^ d := by
  classical
  unfold cubicApproxDecider
  dsimp only
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hQ := card_candidateTranslations_le hd hn hδ hε hε1 π σ (tauStart hn hm π σ)
  calc
    ((candidateTranslations _ _ _ _ _ _).card : ℝ) * (3 * (n : ℝ) * (m : ℝ))
        ≤ ((2 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d) * (m : ℝ) / ε ^ d) * (3 * (n : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = (6 * 9 ^ d * (4 * (d : ℝ) + 1) ^ d) * (n : ℝ) * (m : ℝ) ^ 2 / ε ^ d := by ring

end Papers.arxiv_2203_07898
