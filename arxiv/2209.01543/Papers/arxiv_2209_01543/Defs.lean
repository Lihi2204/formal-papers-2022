module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Algorithm for Finding an
   Exact Maximum Distance in E2 with Oexp(N) Complexity: Analysis and Experimental Results",
   arXiv:2209.01543, https://arxiv.org/abs/2209.01543, DOI: https://doi.org/10.1063/1.4826047.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Skala's Exact Maximum Distance Algorithm

This module defines the Euclidean distance-squared function, axis-aligned bounding boxes (AABBs)
in `EuclideanSpace ℝ (Fin k)`, the planar quadrant decomposition (`Ω₀`, `Ω₁`, …, `Ω₄`),
deterministic index-selection operators, and Algorithm 1 (Brute Force) with its comparison count,
following Vaclav Skala, *Algorithm for Finding an Exact Maximum Distance in E² with O_exp(N)
Complexity: Analysis and Experimental Results* (`arXiv:2209.01543`, Sections 2 and 4).

## Main definitions

- `Papers.arxiv_2209_01543.mkE2`, `distSq`: planar points and squared Euclidean distance
  (`distance_2` in Algorithms 1 and 2).
- `Papers.arxiv_2209_01543.AABB`: axis-aligned bounding box in `EuclideanSpace ℝ (Fin k)` with
  corners, center, orthant opposite corners, `omega0` pruning region, and tight `ofFinset`/`ofPts`
  constructors.
- `Papers.arxiv_2209_01543.Quadrant`: the four planar quadrants `Ω₁`, `Ω₂`, `Ω₃`, `Ω₄`.
- `Papers.arxiv_2209_01543.argminFin`, `argmaxFin`, `argmaxIn`, `sDistSqPts`: deterministic
  linear-scan extreme-point selectors and cross-set maximum squared distance (`S_Dist`).
- `Papers.arxiv_2209_01543.bruteForceDistSq`, `bruteForceDiam`, `bruteForceComparisons`:
  Algorithm 1 (Section 2) and its comparison count.
-/

namespace Papers.arxiv_2209_01543

public section

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
public def mkE2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
public lemma mkE2_apply_zero (x y : ℝ) : mkE2 x y 0 = x := by rfl

@[simp]
public lemma mkE2_apply_one (x y : ℝ) : mkE2 x y 1 = y := by rfl

/-- Squared Euclidean distance between two points in `EuclideanSpace ℝ (Fin k)`, matching
`distance_2(A, B)` in Algorithms 1 and 2 (`paper.md`, lines 39–41, 176–178). -/
public noncomputable def distSq {k : ℕ} (p q : EuclideanSpace ℝ (Fin k)) : ℝ :=
  dist p q ^ 2

public lemma distSq_eq_dist_sq {k : ℕ} (p q : EuclideanSpace ℝ (Fin k)) :
    distSq p q = dist p q ^ 2 := by rfl

public lemma distSq_nonneg {k : ℕ} (p q : EuclideanSpace ℝ (Fin k)) : 0 ≤ distSq p q :=
  sq_nonneg (dist p q)

public lemma distSq_comm {k : ℕ} (p q : EuclideanSpace ℝ (Fin k)) :
    distSq p q = distSq q p := by
  simp only [distSq, dist_comm]

@[simp]
public lemma distSq_self {k : ℕ} (p : EuclideanSpace ℝ (Fin k)) : distSq p p = 0 := by
  simp only [distSq, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

public lemma distSq_eq_sum {k : ℕ} (p q : EuclideanSpace ℝ (Fin k)) :
    distSq p q = ∑ i : Fin k, (p i - q i) ^ 2 := by
  rw [distSq, EuclideanSpace.dist_eq, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

public lemma distSq_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    distSq p q = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [distSq_eq_sum, Fin.sum_univ_two]

public lemma distSq_fin3 (p q : EuclideanSpace ℝ (Fin 3)) :
    distSq p q = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [distSq_eq_sum, Fin.sum_univ_three]

public lemma sqrt_distSq {k : ℕ} (p q : EuclideanSpace ℝ (Fin k)) :
    Real.sqrt (distSq p q) = dist p q :=
  Real.sqrt_sq dist_nonneg

public lemma distSq_le_distSq_iff {k : ℕ} {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin k)} :
    distSq p₁ q₁ ≤ distSq p₂ q₂ ↔ dist p₁ q₁ ≤ dist p₂ q₂ := by
  simp only [distSq]
  exact sq_le_sq₀ dist_nonneg dist_nonneg

public lemma distSq_lt_distSq_iff {k : ℕ} {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin k)} :
    distSq p₁ q₁ < distSq p₂ q₂ ↔ dist p₁ q₁ < dist p₂ q₂ := by
  simp only [distSq]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact not_lt.mpr (sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr hle) h
  · intro h
    exact sq_lt_sq' (by linarith [dist_nonneg (x := p₁) (y := q₁)]) h

public lemma le_distSq_iff_sqrt_le {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {p q : EuclideanSpace ℝ (Fin k)} :
    r ^ 2 ≤ distSq p q ↔ r ≤ dist p q := by
  simp only [distSq]
  exact sq_le_sq₀ hr dist_nonneg

public lemma distSq_le_iff_le_sqrt {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {p q : EuclideanSpace ℝ (Fin k)} :
    distSq p q ≤ r ^ 2 ↔ dist p q ≤ r := by
  simp only [distSq]
  exact sq_le_sq₀ dist_nonneg hr

/-! ### Axis-Aligned Bounding Boxes (AABBs) in `ℝ^k` -/

/-- An axis-aligned bounding box (AABB) `∏ i, [lo i, hi i]` in `EuclideanSpace ℝ (Fin k)`. -/
@[ext]
public structure AABB (k : ℕ) where
  /-- Lower coordinate bounds along each axis. -/
  lo : Fin k → ℝ
  /-- Upper coordinate bounds along each axis. -/
  hi : Fin k → ℝ
  /-- Each lower bound is at most the corresponding upper bound. -/
  lo_le_hi : ∀ i, lo i ≤ hi i

/-- The closed box `∏ i, [B.lo i, B.hi i]` in `EuclideanSpace ℝ (Fin k)`. -/
public def AABB.box {k : ℕ} (B : AABB k) : Set (EuclideanSpace ℝ (Fin k)) :=
  {p | ∀ i, B.lo i ≤ p i ∧ p i ≤ B.hi i}

public lemma AABB.mem_box_iff {k : ℕ} {B : AABB k} {p : EuclideanSpace ℝ (Fin k)} :
    p ∈ B.box ↔ ∀ i, B.lo i ≤ p i ∧ p i ≤ B.hi i := Iff.rfl

/-- Side length `B.hi i - B.lo i` along axis `i`. -/
public def AABB.side {k : ℕ} (B : AABB k) (i : Fin k) : ℝ :=
  B.hi i - B.lo i

public lemma AABB.side_eq_sub {k : ℕ} (B : AABB k) (i : Fin k) :
    B.side i = B.hi i - B.lo i := by rfl

public lemma AABB.side_nonneg {k : ℕ} (B : AABB k) (i : Fin k) : 0 ≤ B.side i :=
  sub_nonneg.mpr (B.lo_le_hi i)

/-- Geometric center of the bounding box `B`. -/
public noncomputable def AABB.center {k : ℕ} (B : AABB k) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ (B.lo i + B.hi i) / 2

@[simp]
public lemma AABB.center_apply {k : ℕ} (B : AABB k) (i : Fin k) :
    B.center i = (B.lo i + B.hi i) / 2 := by rfl

/-- The corner of `B` indexed by a sign pattern `s : Fin k → Bool` (`false` selects `lo`,
`true` selects `hi`). -/
public def AABB.corner {k : ℕ} (B : AABB k) (s : Fin k → Bool) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ if s i then B.hi i else B.lo i

@[simp]
public lemma AABB.corner_apply {k : ℕ} (B : AABB k) (s : Fin k → Bool) (i : Fin k) :
    B.corner s i = if s i then B.hi i else B.lo i := by rfl

public lemma AABB.corner_mem_box {k : ℕ} (B : AABB k) (s : Fin k → Bool) :
    B.corner s ∈ B.box := by
  intro i
  cases h : s i <;> simp [h, B.lo_le_hi i]

/-- Finite set of all `2^k` corners of `B`. -/
public noncomputable def AABB.corners {k : ℕ} (B : AABB k) :
    Finset (EuclideanSpace ℝ (Fin k)) :=
  Finset.univ.image B.corner

public lemma AABB.corner_mem_corners {k : ℕ} (B : AABB k) (s : Fin k → Bool) :
    B.corner s ∈ B.corners :=
  Finset.mem_image_of_mem B.corner (Finset.mem_univ s)

/-- The orthant sign of `p` relative to the center of `B` (`true` if `B.center i ≤ p i`). -/
public noncomputable def AABB.orthantSign {k : ℕ} (B : AABB k)
    (p : EuclideanSpace ℝ (Fin k)) : Fin k → Bool :=
  fun i ↦ decide (B.center i ≤ p i)

public lemma AABB.orthantSign_eq_true_iff {k : ℕ} (B : AABB k)
    (p : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    B.orthantSign p i = true ↔ B.center i ≤ p i := by
  simp only [AABB.orthantSign, decide_eq_true_eq]

public lemma AABB.orthantSign_eq_false_iff {k : ℕ} (B : AABB k)
    (p : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    B.orthantSign p i = false ↔ p i < B.center i := by
  simp only [AABB.orthantSign, decide_eq_false_iff_not, not_le]

/-- The corner of `B` opposite to orthant sign `s`. -/
public def AABB.oppositeCorner {k : ℕ} (B : AABB k) (s : Fin k → Bool) :
    EuclideanSpace ℝ (Fin k) :=
  B.corner (fun i ↦ !(s i))

public lemma AABB.oppositeCorner_eq_corner {k : ℕ} (B : AABB k) (s : Fin k → Bool) :
    B.oppositeCorner s = B.corner (fun i ↦ !(s i)) := by rfl

@[simp]
public lemma AABB.oppositeCorner_apply {k : ℕ} (B : AABB k) (s : Fin k → Bool) (i : Fin k) :
    B.oppositeCorner s i = if s i then B.lo i else B.hi i := by
  simp only [AABB.oppositeCorner, AABB.corner_apply]
  cases s i <;> rfl

/-- Squared length of the main diagonal of `B`, equal to `∑ i, (B.side i)^2`
(`d₂²` in Section 2, Table 1). -/
public def AABB.diagSq {k : ℕ} (B : AABB k) : ℝ :=
  ∑ i : Fin k, B.side i ^ 2

public lemma AABB.diagSq_eq_sum {k : ℕ} (B : AABB k) :
    B.diagSq = ∑ i : Fin k, B.side i ^ 2 := by rfl

/-- Length of the main diagonal of `B`. -/
public noncomputable def AABB.diagLength {k : ℕ} (B : AABB k) : ℝ :=
  Real.sqrt B.diagSq

public lemma AABB.diagSq_nonneg {k : ℕ} (B : AABB k) : 0 ≤ B.diagSq :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (B.side i)

public lemma AABB.diagLength_nonneg {k : ℕ} (B : AABB k) : 0 ≤ B.diagLength :=
  Real.sqrt_nonneg B.diagSq

public lemma AABB.diagLength_sq {k : ℕ} (B : AABB k) : B.diagLength ^ 2 = B.diagSq :=
  Real.sq_sqrt B.diagSq_nonneg

/-- The strict interior pruning region `Ω₀(d)` of points in `B` strictly closer than `d` to every
corner of `B` (`paper.md`, Sections 2 and 4). -/
public def AABB.omega0 {k : ℕ} (B : AABB k) (d : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {p ∈ B.box | ∀ s : Fin k → Bool, dist p (B.corner s) < d}

public lemma AABB.mem_omega0_iff {k : ℕ} {B : AABB k} {d : ℝ} {p : EuclideanSpace ℝ (Fin k)} :
    p ∈ B.omega0 d ↔ p ∈ B.box ∧ ∀ s : Fin k → Bool, dist p (B.corner s) < d := Iff.rfl

/-- The closed pruning region of points in `B` at distance at most `d` from every corner of `B`. -/
public def AABB.omega0Closed {k : ℕ} (B : AABB k) (d : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {p ∈ B.box | ∀ s : Fin k → Bool, dist p (B.corner s) ≤ d}

public lemma AABB.mem_omega0Closed_iff {k : ℕ} {B : AABB k} {d : ℝ}
    {p : EuclideanSpace ℝ (Fin k)} :
    p ∈ B.omega0Closed d ↔ p ∈ B.box ∧ ∀ s : Fin k → Bool, dist p (B.corner s) ≤ d := Iff.rfl

/-- Tight AABB of a nonempty finite point set `S ⊂ ℝ^k`. -/
public noncomputable def AABB.ofFinset {k : ℕ} (S : Finset (EuclideanSpace ℝ (Fin k)))
    (hS : S.Nonempty) : AABB k where
  lo i := S.inf' hS (fun p ↦ p i)
  hi i := S.sup' hS (fun p ↦ p i)
  lo_le_hi i := by
    obtain ⟨p, hp⟩ := hS
    exact le_trans (Finset.inf'_le (fun q ↦ q i) hp) (Finset.le_sup' (fun q ↦ q i) hp)

public lemma AABB.mem_box_ofFinset {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin k))}
    (hS : S.Nonempty) {p : EuclideanSpace ℝ (Fin k)} (hp : p ∈ S) :
    p ∈ (AABB.ofFinset S hS).box :=
  fun i ↦ ⟨Finset.inf'_le (fun q ↦ q i) hp, Finset.le_sup' (fun q ↦ q i) hp⟩

public lemma AABB.exists_ofFinset_lo {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin k))}
    (hS : S.Nonempty) (i : Fin k) :
    ∃ p ∈ S, p i = (AABB.ofFinset S hS).lo i := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hS (fun q : EuclideanSpace ℝ (Fin k) ↦ q i)
  exact ⟨p, hp, hpeq.symm⟩

public lemma AABB.exists_ofFinset_hi {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin k))}
    (hS : S.Nonempty) (i : Fin k) :
    ∃ p ∈ S, p i = (AABB.ofFinset S hS).hi i := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' hS (fun q : EuclideanSpace ℝ (Fin k) ↦ q i)
  exact ⟨p, hp, hpeq.symm⟩

/-- Tight AABB of a nonempty indexed point family `pts : Fin N → ℝ^k`. -/
public noncomputable def AABB.ofPts {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : AABB k where
  lo i := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun j ↦ pts j i)
  hi i := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun j ↦ pts j i)
  lo_le_hi i := by
    have h0 : (⟨0, hN⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
    exact le_trans (Finset.inf'_le (fun j ↦ pts j i) h0) (Finset.le_sup' (fun j ↦ pts j i) h0)

public lemma AABB.pts_mem_box_ofPts {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (j : Fin N) :
    pts j ∈ (AABB.ofPts hN pts).box :=
  fun i ↦ ⟨Finset.inf'_le (fun l ↦ pts l i) (Finset.mem_univ j),
    Finset.le_sup' (fun l ↦ pts l i) (Finset.mem_univ j)⟩

public lemma AABB.ofPts_lo_le {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (j : Fin N) (i : Fin k) :
    (AABB.ofPts hN pts).lo i ≤ pts j i :=
  (AABB.pts_mem_box_ofPts hN pts j i).1

public lemma AABB.le_ofPts_hi {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (j : Fin N) (i : Fin k) :
    pts j i ≤ (AABB.ofPts hN pts).hi i :=
  (AABB.pts_mem_box_ofPts hN pts j i).2

public lemma AABB.ofPts_lo_eq_inf' {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (AABB.ofPts hN pts).lo i =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun j ↦ pts j i) := by rfl

public lemma AABB.ofPts_hi_eq_sup' {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (AABB.ofPts hN pts).hi i =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun j ↦ pts j i) := by rfl

/-- Centered planar AABB `[-a/2, a/2] × [-b/2, b/2]` (`paper.md`, Section 2, line 69). -/
public noncomputable def AABB.centeredRect (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : AABB 2 where
  lo := ![-a / 2, -b / 2]
  hi := ![a / 2, b / 2]
  lo_le_hi i := by
    fin_cases i <;> simp <;> linarith

/-- Non-negative corner-anchored planar AABB `[0, a] × [0, b]`. -/
public def AABB.rect (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : AABB 2 where
  lo := ![0, 0]
  hi := ![a, b]
  lo_le_hi i := by
    fin_cases i <;> simp [ha, hb]

@[simp]
public lemma AABB.centeredRect_lo_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.centeredRect a b ha hb).lo 0 = -a / 2 := by rfl

@[simp]
public lemma AABB.centeredRect_lo_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.centeredRect a b ha hb).lo 1 = -b / 2 := by rfl

@[simp]
public lemma AABB.centeredRect_hi_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.centeredRect a b ha hb).hi 0 = a / 2 := by rfl

@[simp]
public lemma AABB.centeredRect_hi_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.centeredRect a b ha hb).hi 1 = b / 2 := by rfl

@[simp]
public lemma AABB.centeredRect_side_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.centeredRect a b ha hb).side 0 = a := by
  simp only [AABB.side, AABB.centeredRect, Matrix.cons_val_zero]
  ring

@[simp]
public lemma AABB.centeredRect_side_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.centeredRect a b ha hb).side 1 = b := by
  simp only [AABB.side, AABB.centeredRect, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

@[simp]
public lemma AABB.rect_side_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.rect a b ha hb).side 0 = a := by
  simp [AABB.side, AABB.rect]

@[simp]
public lemma AABB.rect_side_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.rect a b ha hb).side 1 = b := by
  simp [AABB.side, AABB.rect]

@[simp]
public lemma AABB.rect_lo_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.rect a b ha hb).lo 0 = 0 := by rfl

@[simp]
public lemma AABB.rect_lo_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.rect a b ha hb).lo 1 = 0 := by rfl

@[simp]
public lemma AABB.rect_hi_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.rect a b ha hb).hi 0 = a := by rfl

@[simp]
public lemma AABB.rect_hi_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (AABB.rect a b ha hb).hi 1 = b := by rfl

/-! ### Planar Quadrants (`Ω₁`, …, `Ω₄`) and Threshold `dd` -/

/-- The four planar quadrants `Ω₁`, `Ω₂`, `Ω₃`, `Ω₄` around the AABB center (`paper.md`, Fig. 1):
`q1` is `(+ , +)`, `q2` is `(- , +)`, `q3` is `(- , -)`, and `q4` is `(+ , -)`. -/
public inductive Quadrant : Type where
  /-- Top-right quadrant `(+ , +)`. -/
  | q1
  /-- Top-left quadrant `(- , +)`. -/
  | q2
  /-- Bottom-left quadrant `(- , -)`. -/
  | q3
  /-- Bottom-right quadrant `(+ , -)`. -/
  | q4
  deriving DecidableEq, Repr

public instance : Fintype Quadrant where
  elems := {.q1, .q2, .q3, .q4}
  complete q := by cases q <;> simp

/-- Orthant sign vector corresponding to a planar quadrant. -/
public def Quadrant.toSign : Quadrant → (Fin 2 → Bool)
  | .q1 => ![true, true]
  | .q2 => ![false, true]
  | .q3 => ![false, false]
  | .q4 => ![true, false]

@[simp]
public lemma Quadrant.toSign_q1_zero : Quadrant.q1.toSign 0 = true := by rfl

@[simp]
public lemma Quadrant.toSign_q1_one : Quadrant.q1.toSign 1 = true := by rfl

@[simp]
public lemma Quadrant.toSign_q2_zero : Quadrant.q2.toSign 0 = false := by rfl

@[simp]
public lemma Quadrant.toSign_q2_one : Quadrant.q2.toSign 1 = true := by rfl

@[simp]
public lemma Quadrant.toSign_q3_zero : Quadrant.q3.toSign 0 = false := by rfl

@[simp]
public lemma Quadrant.toSign_q3_one : Quadrant.q3.toSign 1 = false := by rfl

@[simp]
public lemma Quadrant.toSign_q4_zero : Quadrant.q4.toSign 0 = true := by rfl

@[simp]
public lemma Quadrant.toSign_q4_one : Quadrant.q4.toSign 1 = false := by rfl

/-- Diagonally opposite quadrant (`q1 ↔ q3`, `q2 ↔ q4`). -/
public def Quadrant.opposite : Quadrant → Quadrant
  | .q1 => .q3
  | .q2 => .q4
  | .q3 => .q1
  | .q4 => .q2

@[simp]
public lemma Quadrant.opposite_q1 : Quadrant.q1.opposite = .q3 := by rfl

@[simp]
public lemma Quadrant.opposite_q2 : Quadrant.q2.opposite = .q4 := by rfl

@[simp]
public lemma Quadrant.opposite_q3 : Quadrant.q3.opposite = .q1 := by rfl

@[simp]
public lemma Quadrant.opposite_q4 : Quadrant.q4.opposite = .q2 := by rfl

@[simp]
public lemma Quadrant.opposite_opposite (q : Quadrant) : q.opposite.opposite = q := by
  cases q <;> rfl

/-- Assign a point `p ∈ ℝ²` to its quadrant relative to the center of `B`. -/
public noncomputable def AABB.quadrantOf (B : AABB 2) (p : EuclideanSpace ℝ (Fin 2)) :
    Quadrant :=
  if B.center 0 ≤ p 0 then
    if B.center 1 ≤ p 1 then .q1 else .q4
  else
    if B.center 1 ≤ p 1 then .q2 else .q3

public lemma AABB.quadrantOf_toSign (B : AABB 2) (p : EuclideanSpace ℝ (Fin 2)) :
    (B.quadrantOf p).toSign = B.orthantSign p := by
  funext i
  simp only [AABB.quadrantOf, AABB.orthantSign]
  split_ifs with h0 h1 h1
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (decide_eq_true h0).symm
    · fin_cases j
      exact (decide_eq_true h1).symm
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (decide_eq_true h0).symm
    · fin_cases j
      exact (decide_eq_false h1).symm
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (decide_eq_false h0).symm
    · fin_cases j
      exact (decide_eq_true h1).symm
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (decide_eq_false h0).symm
    · fin_cases j
      exact (decide_eq_false h1).symm

public lemma AABB.quadrantOf_eq_iff (B : AABB 2) (p : EuclideanSpace ℝ (Fin 2)) (q : Quadrant) :
    B.quadrantOf p = q ↔
      (if q.toSign 0 then B.center 0 ≤ p 0 else p 0 < B.center 0) ∧
      (if q.toSign 1 then B.center 1 ≤ p 1 else p 1 < B.center 1) := by
  have hsign : B.quadrantOf p = q ↔ (B.quadrantOf p).toSign = q.toSign := by
    constructor
    · exact congrArg Quadrant.toSign
    · intro h
      have h0 := congrFun h 0
      have h2 := congrFun h 1
      cases h1 : B.quadrantOf p <;> cases q <;> simp_all [Quadrant.toSign]
  rw [hsign, AABB.quadrantOf_toSign, funext_iff, Fin.forall_fin_two]
  cases h0 : q.toSign 0 <;> cases h1 : q.toSign 1 <;>
    simp [AABB.orthantSign_eq_true_iff, AABB.orthantSign_eq_false_iff]

/-- Corner of `B` lying in quadrant `q`. -/
public def AABB.quadrantCorner (B : AABB 2) (q : Quadrant) : EuclideanSpace ℝ (Fin 2) :=
  B.corner q.toSign

public lemma AABB.quadrantCorner_eq_corner (B : AABB 2) (q : Quadrant) :
    B.quadrantCorner q = B.corner q.toSign := by rfl

/-- Corner of `B` diagonally opposite to quadrant `q`. -/
public def AABB.quadrantOppositeCorner (B : AABB 2) (q : Quadrant) :
    EuclideanSpace ℝ (Fin 2) :=
  B.corner q.opposite.toSign

public lemma AABB.quadrantOppositeCorner_eq_oppositeCorner (B : AABB 2) (q : Quadrant) :
    B.quadrantOppositeCorner q = B.oppositeCorner q.toSign := by
  ext i
  cases q <;> fin_cases i <;> simp [AABB.quadrantOppositeCorner, AABB.oppositeCorner,
    Quadrant.opposite, Quadrant.toSign]

public lemma AABB.quadrantOf_oppositeCorner (B : AABB 2) (p : EuclideanSpace ℝ (Fin 2)) :
    B.quadrantOppositeCorner (B.quadrantOf p) = B.oppositeCorner (B.orthantSign p) := by
  rw [AABB.quadrantOppositeCorner_eq_oppositeCorner, AABB.quadrantOf_toSign]

public lemma AABB.quadrantOf_mem_coord {B : AABB 2} {p : EuclideanSpace ℝ (Fin 2)} {q : Quadrant}
    (hq : B.quadrantOf p = q) (i : Fin 2) :
    if q.toSign i then B.center i ≤ p i else p i < B.center i := by
  have hs : q.toSign i = B.orthantSign p i := by
    rw [← hq, AABB.quadrantOf_toSign]
  rw [hs]
  unfold AABB.orthantSign
  by_cases h : B.center i ≤ p i
  · simp only [decide_eq_true h, ↓reduceIte]
    exact h
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact not_le.mp h

public lemma Quadrant.nonOpposite_share_coord {q₁ q₂ : Quadrant} (h : q₁ ≠ q₂.opposite) :
    q₁.toSign 0 = q₂.toSign 0 ∨ q₁.toSign 1 = q₂.toSign 1 := by
  cases q₁ <;> cases q₂ <;> simp [Quadrant.opposite, Quadrant.toSign] at h ⊢

/-- Symmetric squared neighbor-skip threshold
`max(a, b)² + (min(a, b) / 2)²` for a planar AABB with sides `a, b`. -/
public noncomputable def AABB.neighborThresholdSq (B : AABB 2) : ℝ :=
  max (B.side 0) (B.side 1) ^ 2 + (min (B.side 0) (B.side 1) / 2) ^ 2

public lemma AABB.neighborThresholdSq_eq (B : AABB 2) :
    B.neighborThresholdSq =
      max (B.side 0) (B.side 1) ^ 2 + (min (B.side 0) (B.side 1) / 2) ^ 2 := by rfl

/-- Symmetric neighbor-skip threshold `dd = √(max(a, b)² + (min(a, b) / 2)²)`,
above which no pair of points in adjacent quadrants can exceed the current distance. -/
public noncomputable def AABB.neighborThreshold (B : AABB 2) : ℝ :=
  Real.sqrt B.neighborThresholdSq

public lemma AABB.neighborThreshold_eq_sqrt (B : AABB 2) :
    B.neighborThreshold = Real.sqrt B.neighborThresholdSq := by rfl

public lemma AABB.neighborThresholdSq_nonneg (B : AABB 2) : 0 ≤ B.neighborThresholdSq := by
  unfold AABB.neighborThresholdSq
  positivity

public lemma AABB.neighborThreshold_sq (B : AABB 2) :
    B.neighborThreshold ^ 2 = B.neighborThresholdSq :=
  Real.sq_sqrt B.neighborThresholdSq_nonneg

/-- The unsymmetrized threshold `√(a² + (b / 2)²)` printed in `paper.md` (Section 4, line 157). -/
public noncomputable def AABB.paperNeighborThreshold (B : AABB 2) : ℝ :=
  Real.sqrt (B.side 0 ^ 2 + (B.side 1 / 2) ^ 2)

public lemma AABB.paperNeighborThreshold_eq (B : AABB 2) :
    B.paperNeighborThreshold = Real.sqrt (B.side 0 ^ 2 + (B.side 1 / 2) ^ 2) := by rfl

/-! ### Deterministic Argmin / Argmax and Pairwise Distance Helpers -/

/-- Deterministic index attaining the minimum of `f : Fin N → ℝ` (breaking ties by smallest
index). -/
public noncomputable def argminFin {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) : Fin N :=
  (List.finRange N).foldl (fun best j ↦ if f j < f best then j else best) ⟨0, hN⟩

/-- Deterministic index attaining the maximum of `f : Fin N → ℝ` (breaking ties by smallest
index). -/
public noncomputable def argmaxFin {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) : Fin N :=
  (List.finRange N).foldl (fun best j ↦ if f best < f j then j else best) ⟨0, hN⟩

private noncomputable def argmaxInStep {N : ℕ} (R : Finset (Fin N)) (f : Fin N → ℝ)
    (best : Option (Fin N)) (j : Fin N) : Option (Fin N) :=
  if j ∈ R then
    match best with
    | none => some j
    | some b => if f b < f j then some j else some b
  else best

/-- Deterministic index in `R : Finset (Fin N)` maximizing `f`, returning `none` if `R` is
empty. -/
public noncomputable def argmaxIn {N : ℕ} (R : Finset (Fin N)) (f : Fin N → ℝ) :
    Option (Fin N) :=
  (List.finRange N).foldl (argmaxInStep R f) none

private lemma foldl_argmin_inv {N : ℕ} (f : Fin N → ℝ) (l : List (Fin N)) (init : Fin N)
    (hsort : ∀ j ∈ l, init ≤ j)
    (hl : l.Pairwise (· < ·)) :
    let res := l.foldl (fun best j ↦ if f j < f best then j else best) init
    (f res ≤ f init ∧ (init < res → f res < f init)) ∧
    (∀ j ∈ l, f res ≤ f j ∧ (j < res → f res < f j)) := by
  induction l generalizing init with
  | nil =>
    simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hl
    have hinit_a : init ≤ a := hsort a (List.mem_cons_self ..)
    by_cases hfa : f a < f init
    · simp only [hfa, ↓reduceIte]
      obtain ⟨⟨hle, hlt⟩, htail⟩ := ih a (fun j hj ↦ le_of_lt (hat j hj)) ht
      refine ⟨⟨le_trans hle (le_of_lt hfa), fun _ ↦ lt_of_le_of_lt hle hfa⟩, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact ⟨hle, hlt⟩
      · exact htail j hjt
    · simp only [hfa, ↓reduceIte]
      obtain ⟨⟨hle, hlt⟩, htail⟩ :=
        ih init (fun j hj ↦ hsort j (List.mem_cons_of_mem a hj)) ht
      refine ⟨⟨hle, hlt⟩, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact ⟨le_trans hle (not_lt.mp hfa),
          fun ha_lt ↦ lt_of_lt_of_le (hlt (lt_of_le_of_lt hinit_a ha_lt)) (not_lt.mp hfa)⟩
      · exact htail j hjt

public lemma argminFin_le {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (j : Fin N) :
    f (argminFin hN f) ≤ f j :=
  ((foldl_argmin_inv f (List.finRange N) ⟨0, hN⟩ (fun _ _ ↦ Fin.mk_le_mk.mpr (Nat.zero_le _))
    (List.pairwise_lt_finRange N)).2 j (List.mem_finRange j)).1

public lemma argminFin_lt_of_lt {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) {j : Fin N}
    (hj : j < argminFin hN f) : f (argminFin hN f) < f j :=
  ((foldl_argmin_inv f (List.finRange N) ⟨0, hN⟩ (fun _ _ ↦ Fin.mk_le_mk.mpr (Nat.zero_le _))
    (List.pairwise_lt_finRange N)).2 j (List.mem_finRange j)).2 hj

public lemma argminFin_eq_iff {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (k : Fin N) :
    argminFin hN f = k ↔ (∀ j : Fin N, f k ≤ f j) ∧ ∀ j : Fin N, j < k → f k < f j := by
  constructor
  · rintro rfl
    exact ⟨argminFin_le hN f, fun _ h ↦ argminFin_lt_of_lt hN f h⟩
  · rintro ⟨hle, hlt⟩
    rcases lt_trichotomy (argminFin hN f) k with h1 | h2 | h3
    · exfalso
      exact not_lt.mpr (argminFin_le hN f k) (hlt _ h1)
    · exact h2
    · exfalso
      exact not_lt.mpr (hle (argminFin hN f)) (argminFin_lt_of_lt hN f h3)

private lemma foldl_argmax_inv {N : ℕ} (f : Fin N → ℝ) (l : List (Fin N)) (init : Fin N)
    (hsort : ∀ j ∈ l, init ≤ j)
    (hl : l.Pairwise (· < ·)) :
    let res := l.foldl (fun best j ↦ if f best < f j then j else best) init
    (f init ≤ f res ∧ (init < res → f init < f res)) ∧
    (∀ j ∈ l, f j ≤ f res ∧ (j < res → f j < f res)) := by
  induction l generalizing init with
  | nil =>
    simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hl
    have hinit_a : init ≤ a := hsort a (List.mem_cons_self ..)
    by_cases hfa : f init < f a
    · simp only [hfa, ↓reduceIte]
      obtain ⟨⟨hle, hlt⟩, htail⟩ := ih a (fun j hj ↦ le_of_lt (hat j hj)) ht
      refine ⟨⟨le_trans (le_of_lt hfa) hle, fun _ ↦ lt_of_lt_of_le hfa hle⟩, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact ⟨hle, hlt⟩
      · exact htail j hjt
    · simp only [hfa, ↓reduceIte]
      obtain ⟨⟨hle, hlt⟩, htail⟩ :=
        ih init (fun j hj ↦ hsort j (List.mem_cons_of_mem a hj)) ht
      refine ⟨⟨hle, hlt⟩, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact ⟨le_trans (not_lt.mp hfa) hle,
          fun ha_lt ↦ lt_of_le_of_lt (not_lt.mp hfa) (hlt (lt_of_le_of_lt hinit_a ha_lt))⟩
      · exact htail j hjt

public lemma le_argmaxFin {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (j : Fin N) :
    f j ≤ f (argmaxFin hN f) :=
  ((foldl_argmax_inv f (List.finRange N) ⟨0, hN⟩ (fun _ _ ↦ Fin.mk_le_mk.mpr (Nat.zero_le _))
    (List.pairwise_lt_finRange N)).2 j (List.mem_finRange j)).1

public lemma lt_argmaxFin_of_lt {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) {j : Fin N}
    (hj : j < argmaxFin hN f) : f j < f (argmaxFin hN f) :=
  ((foldl_argmax_inv f (List.finRange N) ⟨0, hN⟩ (fun _ _ ↦ Fin.mk_le_mk.mpr (Nat.zero_le _))
    (List.pairwise_lt_finRange N)).2 j (List.mem_finRange j)).2 hj

public lemma argmaxFin_eq_iff {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (k : Fin N) :
    argmaxFin hN f = k ↔ (∀ j : Fin N, f j ≤ f k) ∧ ∀ j : Fin N, j < k → f j < f k := by
  constructor
  · rintro rfl
    exact ⟨le_argmaxFin hN f, fun _ h ↦ lt_argmaxFin_of_lt hN f h⟩
  · rintro ⟨hle, hlt⟩
    rcases lt_trichotomy (argmaxFin hN f) k with h1 | h2 | h3
    · exfalso
      exact not_lt.mpr (le_argmaxFin hN f k) (hlt _ h1)
    · exact h2
    · exfalso
      exact not_lt.mpr (hle (argmaxFin hN f)) (lt_argmaxFin_of_lt hN f h3)

public lemma AABB.ofPts_lo_eq_argmin {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    pts (argminFin hN (fun j ↦ pts j i)) i = (AABB.ofPts hN pts).lo i := by
  apply le_antisymm
  · exact Finset.le_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) _
      fun j _ ↦ argminFin_le hN (fun l ↦ pts l i) j
  · exact AABB.ofPts_lo_le hN pts _ i

public lemma AABB.ofPts_hi_eq_argmax {k N : ℕ} (hN : 0 < N)
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    pts (argmaxFin hN (fun j ↦ pts j i)) i = (AABB.ofPts hN pts).hi i := by
  apply le_antisymm
  · exact AABB.le_ofPts_hi hN pts _ i
  · exact Finset.sup'_le (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) _
      fun j _ ↦ le_argmaxFin hN (fun l ↦ pts l i) j

private lemma foldl_argmaxIn_inv {N : ℕ} (R : Finset (Fin N)) (f : Fin N → ℝ)
    (l : List (Fin N)) (init : Option (Fin N))
    (hinit_mem : ∀ b, init = some b → b ∈ R)
    (hinit_le : ∀ b, init = some b → ∀ j ∈ l, b < j)
    (hl : l.Pairwise (· < ·)) :
    let res := l.foldl (argmaxInStep R f) init
    (∀ b, res = some b → b ∈ R) ∧
    (∀ a, init = some a → ∃ b, res = some b ∧ f a ≤ f b ∧ (a < b → f a < f b)) ∧
    (∀ j ∈ l, j ∈ R → ∃ b, res = some b ∧ f j ≤ f b ∧ (j < b → f j < f b)) := by
  induction l generalizing init with
  | nil =>
    refine ⟨hinit_mem, fun a ha ↦ ⟨a, ha, le_rfl, fun h ↦ False.elim (lt_irrefl a h)⟩,
      fun j hj ↦ by simp at hj⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hl
    by_cases haR : a ∈ R
    · cases init with
      | none =>
        simp only [argmaxInStep, haR, ↓reduceIte]
        obtain ⟨hmem, hfrom, htail⟩ :=
          ih (some a) (fun b hb ↦ by simp only [Option.some.injEq] at hb; exact hb ▸ haR)
            (fun b hb j hj ↦ by simp only [Option.some.injEq] at hb; exact hb ▸ hat j hj) ht
        refine ⟨hmem, fun _ h ↦ by simp at h, fun j hj hjR ↦ ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjt
        · exact hfrom j rfl
        · exact htail j hjt hjR
      | some c =>
        have hcR : c ∈ R := hinit_mem c rfl
        have hca : c < a := hinit_le c rfl a (List.mem_cons_self ..)
        by_cases hfa : f c < f a
        · simp only [argmaxInStep, haR, hfa, ↓reduceIte]
          obtain ⟨hmem, hfrom, htail⟩ :=
            ih (some a) (fun b hb ↦ by simp only [Option.some.injEq] at hb; exact hb ▸ haR)
              (fun b hb j hj ↦ by simp only [Option.some.injEq] at hb; exact hb ▸ hat j hj) ht
          refine ⟨hmem, fun a' ha' ↦ ?_, fun j hj hjR ↦ ?_⟩
          · simp only [Option.some.injEq] at ha'
            obtain ⟨b, hb, hle, _⟩ := hfrom a rfl
            exact ⟨b, hb, ha' ▸ le_trans (le_of_lt hfa) hle,
              fun _ ↦ ha' ▸ lt_of_lt_of_le hfa hle⟩
          · rcases List.mem_cons.mp hj with rfl | hjt
            · exact hfrom j rfl
            · exact htail j hjt hjR
        · simp only [argmaxInStep, haR, hfa, ↓reduceIte]
          obtain ⟨hmem, hfrom, htail⟩ :=
            ih (some c) (fun b hb ↦ by simp only [Option.some.injEq] at hb; exact hb ▸ hcR)
              (fun b hb j hj ↦ by
                simp only [Option.some.injEq] at hb
                exact hb ▸ hinit_le c rfl j (List.mem_cons_of_mem a hj)) ht
          refine ⟨hmem, hfrom, fun j hj hjR ↦ ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjt
          · obtain ⟨b, hb, hle, hlt⟩ := hfrom c rfl
            exact ⟨b, hb, le_trans (not_lt.mp hfa) hle,
              fun hjb ↦ lt_of_le_of_lt (not_lt.mp hfa) (hlt (lt_trans hca hjb))⟩
          · exact htail j hjt hjR
    · simp only [argmaxInStep, haR, ↓reduceIte]
      obtain ⟨hmem, hfrom, htail⟩ :=
        ih init hinit_mem (fun b hb j hj ↦ hinit_le b hb j (List.mem_cons_of_mem a hj)) ht
      refine ⟨hmem, hfrom, fun j hj hjR ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact False.elim (haR hjR)
      · exact htail j hjt hjR

public lemma argmaxIn_mem {N : ℕ} {R : Finset (Fin N)} {f : Fin N → ℝ} {b : Fin N}
    (hb : argmaxIn R f = some b) : b ∈ R :=
  (foldl_argmaxIn_inv R f (List.finRange N) none (fun _ h ↦ by simp at h)
    (fun _ h ↦ by simp at h) (List.pairwise_lt_finRange N)).1 b hb

public lemma argmaxIn_spec {N : ℕ} {R : Finset (Fin N)} {f : Fin N → ℝ} {j : Fin N}
    (hj : j ∈ R) : ∃ b, argmaxIn R f = some b ∧ f j ≤ f b := by
  obtain ⟨b, hb, hle, _⟩ :=
    (foldl_argmaxIn_inv R f (List.finRange N) none (fun _ h ↦ by simp at h)
      (fun _ h ↦ by simp at h) (List.pairwise_lt_finRange N)).2.2 j (List.mem_finRange j) hj
  exact ⟨b, hb, hle⟩

public lemma argmaxIn_eq_none_iff {N : ℕ} {R : Finset (Fin N)} {f : Fin N → ℝ} :
    argmaxIn R f = none ↔ R = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨b, hb, _⟩ := argmaxIn_spec (f := f) hj
    rw [h] at hb
    simp at hb
  · rintro rfl
    cases h : argmaxIn (∅ : Finset (Fin N)) f with
    | none => rfl
    | some b => exact False.elim (Finset.notMem_empty b (argmaxIn_mem h))

public lemma argmaxIn_eq_some_iff {N : ℕ} {R : Finset (Fin N)} {f : Fin N → ℝ} {k : Fin N} :
    argmaxIn R f = some k ↔
      k ∈ R ∧ (∀ j ∈ R, f j ≤ f k) ∧ ∀ j ∈ R, j < k → f j < f k := by
  have hinv := foldl_argmaxIn_inv R f (List.finRange N) none (fun _ h ↦ by simp at h)
    (fun _ h ↦ by simp at h) (List.pairwise_lt_finRange N)
  constructor
  · intro hk
    refine ⟨hinv.1 k hk, fun j hj ↦ ?_, fun j hj hjk ↦ ?_⟩
    · obtain ⟨b, hb, hle, _⟩ := hinv.2.2 j (List.mem_finRange j) hj
      change argmaxIn R f = some b at hb
      rw [hk] at hb
      simp only [Option.some.injEq] at hb
      exact hb ▸ hle
    · obtain ⟨b, hb, _, hlt⟩ := hinv.2.2 j (List.mem_finRange j) hj
      change argmaxIn R f = some b at hb
      rw [hk] at hb
      simp only [Option.some.injEq] at hb
      exact hb ▸ hlt (hb ▸ hjk)
  · rintro ⟨hkR, hle, hlt⟩
    obtain ⟨b, hb, hkb_le, hkb_lt⟩ := hinv.2.2 k (List.mem_finRange k) hkR
    change argmaxIn R f = some b at hb
    have hbR : b ∈ R := hinv.1 b hb
    rcases lt_trichotomy b k with h1 | h2 | h3
    · exfalso
      exact not_lt.mpr hkb_le (hlt b hbR h1)
    · exact h2 ▸ hb
    · exfalso
      exact not_lt.mpr (hle b hbR) (hkb_lt h3)

/-- Maximum squared distance between two index sets `A, B ⊆ Fin N` (`S_Dist` in Algorithm 2,
`paper.md`, lines 179–186), returning `0` when `A ×ˢ B` is empty. -/
public noncomputable def sDistSqPts {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k))
    (A B : Finset (Fin N)) : ℝ :=
  if h : (A ×ˢ B).Nonempty then
    (A ×ˢ B).sup' h (fun p ↦ distSq (pts p.1) (pts p.2))
  else
    0

public lemma sDistSqPts_nonneg {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k))
    (A B : Finset (Fin N)) : 0 ≤ sDistSqPts pts A B := by
  unfold sDistSqPts
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans (distSq_nonneg _ _) (Finset.le_sup' (fun q : Fin N × Fin N ↦
      distSq (pts q.1) (pts q.2)) hp)
  · exact le_rfl

public lemma distSq_le_sDistSqPts {k N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin k)}
    {A B : Finset (Fin N)} {i j : Fin N} (hi : i ∈ A) (hj : j ∈ B) :
    distSq (pts i) (pts j) ≤ sDistSqPts pts A B := by
  unfold sDistSqPts
  have hmem : (i, j) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨hi, hj⟩
  split_ifs with hne
  · exact Finset.le_sup' (fun q : Fin N × Fin N ↦ distSq (pts q.1) (pts q.2)) hmem
  · exact False.elim (hne ⟨(i, j), hmem⟩)

public lemma sDistSqPts_le_iff {k N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin k)}
    {A B : Finset (Fin N)} {M : ℝ} (hM : 0 ≤ M) :
    sDistSqPts pts A B ≤ M ↔ ∀ i ∈ A, ∀ j ∈ B, distSq (pts i) (pts j) ≤ M := by
  unfold sDistSqPts
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    constructor
    · intro hall i hi j hj
      exact hall (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
    · intro hall p hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
      exact hall p.1 hi p.2 hj
  · constructor
    · intro _ i hi j hj
      exact False.elim (h ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩)
    · intro _
      exact hM

public lemma sDistSqPts_eq_zero_or_exists {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k))
    (A B : Finset (Fin N)) :
    sDistSqPts pts A B = 0 ∨
      ∃ i ∈ A, ∃ j ∈ B, sDistSqPts pts A B = distSq (pts i) (pts j) := by
  unfold sDistSqPts
  split_ifs with h
  · right
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' h
      (fun q : Fin N × Fin N ↦ distSq (pts q.1) (pts q.2))
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    exact ⟨p.1, hi, p.2, hj, hpeq⟩
  · left
    rfl

/-! ### Algorithm 1: Standard Brute Force (`paper.md`, Section 2, lines 38–53) -/

/-- Squared maximum distance computed by Algorithm 1 (Brute Force, `paper.md`, lines 38–51),
evaluating `distance_2(X_i, X_j)` over all ordered index pairs `i < j`. -/
public noncomputable def bruteForceDistSq {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℝ :=
  let pairs := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2)
  if h : pairs.Nonempty then
    pairs.sup' h (fun p ↦ distSq (pts p.1) (pts p.2))
  else
    0

/-- Maximum Euclidean distance returned by Algorithm 1 (Brute Force, `paper.md`, line 49). -/
public noncomputable def bruteForceDiam {k N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.sqrt (bruteForceDistSq pts)

public lemma bruteForceDiam_eq_sqrt {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    bruteForceDiam pts = Real.sqrt (bruteForceDistSq pts) := by rfl

public lemma bruteForceDiam_nonneg {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    0 ≤ bruteForceDiam pts :=
  Real.sqrt_nonneg _

public lemma bruteForceDistSq_nonneg {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    0 ≤ bruteForceDistSq pts := by
  unfold bruteForceDistSq
  dsimp only
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans (distSq_nonneg _ _) (Finset.le_sup' (fun q : Fin N × Fin N ↦
      distSq (pts q.1) (pts q.2)) hp)
  · exact le_rfl

public lemma bruteForceDiam_sq {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    bruteForceDiam pts ^ 2 = bruteForceDistSq pts :=
  Real.sq_sqrt (bruteForceDistSq_nonneg pts)

public lemma distSq_le_bruteForceDistSq {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k))
    (i j : Fin N) : distSq (pts i) (pts j) ≤ bruteForceDistSq pts := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · unfold bruteForceDistSq
    dsimp only
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2) := by
      simp [hij]
    split_ifs with h
    · exact Finset.le_sup' (fun q : Fin N × Fin N ↦ distSq (pts q.1) (pts q.2)) hmem
    · exact False.elim (h ⟨(i, j), hmem⟩)
  · rw [distSq_self]
    exact bruteForceDistSq_nonneg pts
  · rw [distSq_comm]
    unfold bruteForceDistSq
    dsimp only
    have hmem : (j, i) ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2) := by
      simp [hji]
    split_ifs with h
    · exact Finset.le_sup' (fun q : Fin N × Fin N ↦ distSq (pts q.1) (pts q.2)) hmem
    · exact False.elim (h ⟨(j, i), hmem⟩)

public lemma bruteForceDistSq_le {k N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin k)} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i j : Fin N, distSq (pts i) (pts j) ≤ M) :
    bruteForceDistSq pts ≤ M := by
  unfold bruteForceDistSq
  dsimp only
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro p _
    exact h p.1 p.2
  · exact hM

/-- Exact number of `distance_2` evaluations performed by Algorithm 1 on `N` points. -/
public def bruteForceComparisons (N : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2)).card

public lemma bruteForceComparisons_eq (N : ℕ) :
    bruteForceComparisons N = N * (N - 1) / 2 := by
  unfold bruteForceComparisons
  have hdisj :
      Disjoint
        ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2))
        ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hswap :
      ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1)).card =
        ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hdiag :
      ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 = p.2)).card = N := by
    refine Eq.trans ?_ (Fintype.card_fin N)
    refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext heq (hp₁.symm.trans (heq.trans hp₂))
    · intro i _
      exact ⟨(i, i), by simp, rfl⟩
  have hunion :
      (Finset.univ : Finset (Fin N × Fin N)) =
        (((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2)) ∪
          ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1))) ∪
          ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 = p.2)) := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inr h3)
  have hdisj2 :
      Disjoint
        (((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2)) ∪
          ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1)))
        ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 = p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h <;> exact ne_of_lt h (by simp [hp2])
  have hcard :
      N * N =
        2 * ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2)).card + N := by
    have htot := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj,
      hswap, hdiag] at htot
    omega
  cases N with
  | zero => simp
  | succ m =>
    have hmul : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

end

end Papers.arxiv_2209_01543
