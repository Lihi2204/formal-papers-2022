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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Unsplittable Euclidean CVRP

Core geometric, combinatorial, and polynomial-time computational definitions for the
formalization of Grandoni, Mathieu, and Zhou, *Unsplittable Euclidean Capacitated Vehicle
Routing: A $(2+\epsilon)$-Approximation Algorithm* (`arXiv:2209.05520`).

## Main definitions

* `Papers.arxiv_2209_05520.Plane`: the two-dimensional Euclidean plane
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2209_05520.CVRPInstance`: an unsplittable Euclidean CVRP instance in `ℝ²`.
* `Papers.arxiv_2209_05520.Feasible`, `Papers.arxiv_2209_05520.solCost`,
  `Papers.arxiv_2209_05520.opt`: feasible tour collections, exact Euclidean tour cost, and
  optimal cost.
* `Papers.arxiv_2209_05520.IsBig`, `Papers.arxiv_2209_05520.IsSmall`,
  `Papers.arxiv_2209_05520.HasBoundedDistance`, `Papers.arxiv_2209_05520.gammaThreshold`:
  problem parameters and predicates from Sections 1, 3, and 5 (`main.tex`).
* `Papers.arxiv_2209_05520.RatCVRPInput`, `Papers.arxiv_2209_05520.encCVRPInput`,
  `Papers.arxiv_2209_05520.encCVRPSolution`, `Papers.arxiv_2209_05520.IsPolyTimeApprox`:
  binary-encoded rational instances and polynomial-time multi-tape Turing-machine approximation
  algorithms evaluated under exact Euclidean distance.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Euclidean plane and rational coordinates -/

/-- The two-dimensional Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A rational point in `ℚ²` used as finitely encodable input to polynomial-time algorithms. -/
abbrev RatPoint : Type := ℚ × ℚ

/-- Canonical embedding of a rational point `p ∈ ℚ²` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ratPointToPlane (p : RatPoint) : Plane :=
  WithLp.toLp 2 ![((p.1 : ℚ) : ℝ), ((p.2 : ℚ) : ℝ)]

/-- Construct a point in `Plane` from Cartesian coordinates `(x, y) ∈ ℝ²`. -/
noncomputable def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := by
  unfold mkPlane; rfl

@[simp]
theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := by
  unfold mkPlane; rfl

@[simp]
theorem ratPointToPlane_eq_mkPlane (p : RatPoint) :
    ratPointToPlane p = mkPlane (p.1 : ℝ) (p.2 : ℝ) := by
  unfold ratPointToPlane mkPlane; rfl

/-- Squared Euclidean distance formula in `Plane`. -/
theorem dist_sq_eq_plane (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]

/-- Euclidean distance formula in `Plane`. -/
theorem dist_eq_sqrt_plane (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]

/-- Exact rational squared distance between two rational points. -/
@[expose] def ratSqDist (p q : RatPoint) : ℚ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem ratSqDist_eq (p q : RatPoint) : ratSqDist p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := rfl

theorem ratSqDist_nonneg (p q : RatPoint) : 0 ≤ ratSqDist p q := by
  unfold ratSqDist
  positivity

/-- Exact squared Euclidean distance of embedded rational points equals `ratSqDist`. -/
theorem dist_ratPointToPlane_sq (p q : RatPoint) :
    dist (ratPointToPlane p) (ratPointToPlane q) ^ 2 = (ratSqDist p q : ℝ) := by
  rw [dist_sq_eq_plane]
  simp [ratPointToPlane, ratSqDist]

/-- Exact Euclidean distance of embedded rational points equals `√(ratSqDist p q)`. -/
theorem dist_ratPointToPlane_eq (p q : RatPoint) :
    dist (ratPointToPlane p) (ratPointToPlane q) = Real.sqrt (ratSqDist p q : ℝ) := by
  rw [← dist_ratPointToPlane_sq, Real.sqrt_sq dist_nonneg]

/-- Euclidean distance is bounded above by `ℓ₁` distance in `Plane`. -/
theorem dist_le_l1_plane (p q : Plane) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [dist_eq_sqrt_plane]
  have h1 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ (|p 0 - q 0| + |p 1 - q 1|) ^ 2 := by
    have hmul : 0 ≤ 2 * |p 0 - q 0| * |p 1 - q 1| := by positivity
    nlinarith [sq_abs (p 0 - q 0), sq_abs (p 1 - q 1)]
  calc
    Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)
      ≤ Real.sqrt ((|p 0 - q 0| + |p 1 - q 1|) ^ 2) := Real.sqrt_le_sqrt h1
    _ = |p 0 - q 0| + |p 1 - q 1| := Real.sqrt_sq (by positivity)

/-- `ℓ₁` distance is bounded above by `√2` times Euclidean distance in `Plane`. -/
theorem l1_le_sqrt_two_mul_dist_plane (p q : Plane) :
    |p 0 - q 0| + |p 1 - q 1| ≤ Real.sqrt 2 * dist p q := by
  rw [dist_eq_sqrt_plane, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : (|p 0 - q 0| + |p 1 - q 1|) ^ 2 ≤ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    have hsq : 0 ≤ (|p 0 - q 0| - |p 1 - q 1|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (p 0 - q 0), sq_abs (p 1 - q 1)]
  calc
    |p 0 - q 0| + |p 1 - q 1|
      = Real.sqrt ((|p 0 - q 0| + |p 1 - q 1|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) := Real.sqrt_le_sqrt h1

/-! ### Unsplittable Euclidean CVRP instances and solutions -/

/-- An instance of the unsplittable Euclidean capacitated vehicle routing problem (CVRP) in `ℝ²`.
Demands lie in `[0, 1]` to accommodate rounded instances in Algorithm 4 (`lem:Arora-modified`);
standard input instances additionally satisfy `HasPositiveDemands` (`demand v ∈ (0, 1]`). -/
@[ext]
structure CVRPInstance where
  /-- Number of terminals `n = |V|`. -/
  n : ℕ
  /-- Location of the depot `O ∈ ℝ²`. -/
  depot : Plane
  /-- Locations of the `n` terminals in `ℝ²`. -/
  pos : Fin n → Plane
  /-- Demand `demand(v) ∈ [0, 1]` of each terminal. -/
  demand : Fin n → ℝ
  /-- Nonnegativity of demands. -/
  demand_nonneg : ∀ v, 0 ≤ demand v
  /-- Unit tour capacity upper bound on each terminal demand. -/
  demand_le_one : ∀ v, demand v ≤ 1

namespace CVRPInstance

/-- Every terminal has strictly positive demand `demand(v) ∈ (0, 1]` (`main.tex:101`). -/
@[expose] def HasPositiveDemands (I : CVRPInstance) : Prop :=
  ∀ v : Fin I.n, 0 < I.demand v

/-- Euclidean distance from terminal `v` to the depot `O` (`dist(v)` in `main.tex:271`). -/
noncomputable def depotDist (I : CVRPInstance) (v : Fin I.n) : ℝ :=
  dist (I.pos v) I.depot

theorem depotDist_eq (I : CVRPInstance) (v : Fin I.n) :
    I.depotDist v = dist (I.pos v) I.depot := by
  unfold depotDist; rfl

theorem depotDist_nonneg (I : CVRPInstance) (v : Fin I.n) : 0 ≤ I.depotDist v :=
  dist_nonneg

/-- Total demand `Y = ∑_{v ∈ V} demand(v)` (`main.tex:270,421`). -/
noncomputable def totalDemand (I : CVRPInstance) : ℝ :=
  ∑ v : Fin I.n, I.demand v

theorem totalDemand_nonneg (I : CVRPInstance) : 0 ≤ I.totalDemand :=
  Finset.sum_nonneg fun v _ => I.demand_nonneg v

/-- Index-totalized position lookup for `i : ℕ` (returns `I.depot` when `i ≥ I.n`). -/
noncomputable def posNat (I : CVRPInstance) (i : ℕ) : Plane :=
  if h : i < I.n then I.pos ⟨i, h⟩ else I.depot

/-- Index-totalized demand lookup for `i : ℕ` (returns `0` when `i ≥ I.n`). -/
noncomputable def demandNat (I : CVRPInstance) (i : ℕ) : ℝ :=
  if h : i < I.n then I.demand ⟨i, h⟩ else 0

@[simp]
theorem posNat_of_lt (I : CVRPInstance) {i : ℕ} (h : i < I.n) :
    I.posNat i = I.pos ⟨i, h⟩ := by
  simp [posNat, h]

@[simp]
theorem demandNat_of_lt (I : CVRPInstance) {i : ℕ} (h : i < I.n) :
    I.demandNat i = I.demand ⟨i, h⟩ := by
  simp [demandNat, h]

theorem demandNat_nonneg (I : CVRPInstance) (i : ℕ) : 0 ≤ I.demandNat i := by
  unfold demandNat
  split_ifs with h
  · exact I.demand_nonneg ⟨i, h⟩
  · exact le_rfl

theorem demandNat_le_one (I : CVRPInstance) (i : ℕ) : I.demandNat i ≤ 1 := by
  unfold demandNat
  split_ifs with h
  · exact I.demand_le_one ⟨i, h⟩
  · norm_num

/-- Minimum terminal-to-depot distance `D_min` on a nonempty instance (`main.tex:276`). -/
noncomputable def minDist (I : CVRPInstance) (h : 0 < I.n) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) I.depotDist

/-- Maximum terminal-to-depot distance `D_max` on a nonempty instance (`main.tex:276`). -/
noncomputable def maxDist (I : CVRPInstance) (h : 0 < I.n) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) I.depotDist

theorem minDist_le (I : CVRPInstance) (h : 0 < I.n) (v : Fin I.n) :
    I.minDist h ≤ I.depotDist v :=
  Finset.inf'_le I.depotDist (Finset.mem_univ v)

theorem le_maxDist (I : CVRPInstance) (h : 0 < I.n) (v : Fin I.n) :
    I.depotDist v ≤ I.maxDist h :=
  Finset.le_sup' I.depotDist (Finset.mem_univ v)

theorem exists_depotDist_eq_minDist (I : CVRPInstance) (h : 0 < I.n) :
    ∃ v : Fin I.n, I.depotDist v = I.minDist h := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) I.depotDist
  exact ⟨v, hv.symm⟩

theorem exists_depotDist_eq_maxDist (I : CVRPInstance) (h : 0 < I.n) :
    ∃ v : Fin I.n, I.depotDist v = I.maxDist h := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) I.depotDist
  exact ⟨v, hv.symm⟩

theorem minDist_le_maxDist (I : CVRPInstance) (h : 0 < I.n) :
    I.minDist h ≤ I.maxDist h :=
  (I.minDist_le h ⟨0, h⟩).trans (I.le_maxDist h ⟨0, h⟩)

theorem minDist_nonneg (I : CVRPInstance) (h : 0 < I.n) : 0 ≤ I.minDist h := by
  obtain ⟨v, hv⟩ := I.exists_depotDist_eq_minDist h
  rw [← hv]
  exact I.depotDist_nonneg v

/-- Subinstance induced by a list of terminal indices `U : List (Fin I.n)`. -/
@[expose] noncomputable def subinstance (I : CVRPInstance) (U : List (Fin I.n)) : CVRPInstance where
  n := U.length
  depot := I.depot
  pos := fun i => I.pos (U.get i)
  demand := fun i => I.demand (U.get i)
  demand_nonneg := fun i => I.demand_nonneg (U.get i)
  demand_le_one := fun i => I.demand_le_one (U.get i)

@[simp]
theorem subinstance_n (I : CVRPInstance) (U : List (Fin I.n)) :
    (I.subinstance U).n = U.length := rfl

@[simp]
theorem subinstance_depot (I : CVRPInstance) (U : List (Fin I.n)) :
    (I.subinstance U).depot = I.depot := rfl

theorem subinstance_pos (I : CVRPInstance) (U : List (Fin I.n)) (i : Fin U.length) :
    (I.subinstance U).pos i = I.pos (U.get i) := rfl

theorem subinstance_demand (I : CVRPInstance) (U : List (Fin I.n)) (i : Fin U.length) :
    (I.subinstance U).demand i = I.demand (U.get i) := rfl

end CVRPInstance

/-! ### Tours, costs, feasibility, and optimal cost -/

/-- Length of a polygonal walk from `a` through intermediate points `l` to `b` in `Plane`. -/
noncomputable def walkCostPoints : Plane → List Plane → Plane → ℝ
  | a, [], b => dist a b
  | a, x :: xs, b => dist a x + walkCostPoints x xs b

@[simp]
theorem walkCostPoints_nil (a b : Plane) : walkCostPoints a [] b = dist a b := by
  simp [walkCostPoints]

@[simp]
theorem walkCostPoints_cons (a x : Plane) (xs : List Plane) (b : Plane) :
    walkCostPoints a (x :: xs) b = dist a x + walkCostPoints x xs b := by
  simp [walkCostPoints]

theorem walkCostPoints_nonneg (a : Plane) (l : List Plane) (b : Plane) :
    0 ≤ walkCostPoints a l b := by
  induction l generalizing a with
  | nil => exact dist_nonneg
  | cons x xs ih =>
    rw [walkCostPoints_cons]
    exact add_nonneg dist_nonneg (ih x)

theorem dist_le_walkCostPoints (a : Plane) (l : List Plane) (b : Plane) :
    dist a b ≤ walkCostPoints a l b := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [walkCostPoints_cons]
    linarith [dist_triangle a x b, ih x]

theorem walkCostPoints_append (a : Plane) (l₁ : List Plane) (x : Plane)
    (l₂ : List Plane) (b : Plane) :
    walkCostPoints a (l₁ ++ x :: l₂) b =
      walkCostPoints a l₁ x + walkCostPoints x l₂ b := by
  induction l₁ generalizing a with
  | nil => simp [walkCostPoints_nil, walkCostPoints_cons]
  | cons y ys ih =>
    simp only [List.cons_append, walkCostPoints_cons, ih, add_assoc]

theorem walkCostPoints_reverse (a : Plane) (l : List Plane) (b : Plane) :
    walkCostPoints a l.reverse b = walkCostPoints b l a := by
  induction l generalizing a b with
  | nil => simp [dist_comm]
  | cons x xs ih =>
    simp only [List.reverse_cons, walkCostPoints_append, walkCostPoints_nil, walkCostPoints_cons]
    rw [ih, dist_comm x b, add_comm]

theorem walkCostPoints_sublist_le {l₁ l₂ : List Plane} (h : l₁.Sublist l₂) (a b : Plane) :
    walkCostPoints a l₁ b ≤ walkCostPoints a l₂ b := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | @cons l₁ l₂ x _ ih =>
    rw [walkCostPoints_cons]
    calc
      walkCostPoints a l₁ b ≤ dist a x + walkCostPoints x l₁ b := by
        cases l₁ with
        | nil => exact dist_triangle a x b
        | cons y ys =>
          simp only [walkCostPoints_cons]
          linarith [dist_triangle a x y]
      _ ≤ dist a x + walkCostPoints x l₂ b := add_le_add_right (ih x) _
  | @cons_cons l₁ l₂ x _ ih =>
    simp only [walkCostPoints_cons]
    exact add_le_add_right (ih x) _

/-- Length of a closed tour starting and ending at `O` and visiting `pts` in order; empty tours
have cost `0`. -/
noncomputable def tourCostPoints (O : Plane) : List Plane → ℝ
  | [] => 0
  | p :: ps => dist O p + walkCostPoints p ps O

@[simp]
theorem tourCostPoints_nil (O : Plane) : tourCostPoints O [] = 0 := by
  simp [tourCostPoints]

theorem tourCostPoints_singleton (O p : Plane) :
    tourCostPoints O [p] = 2 * dist p O := by
  simp only [tourCostPoints, walkCostPoints_nil, dist_comm O p]
  ring

theorem tourCostPoints_cons (O p : Plane) (ps : List Plane) :
    tourCostPoints O (p :: ps) = walkCostPoints O (p :: ps) O := by
  simp [tourCostPoints]

theorem tourCostPoints_nonneg (O : Plane) (pts : List Plane) : 0 ≤ tourCostPoints O pts := by
  cases pts with
  | nil => rw [tourCostPoints_nil]
  | cons p ps =>
    rw [tourCostPoints_cons]
    exact walkCostPoints_nonneg O (p :: ps) O

theorem tourCostPoints_eq_walkCostPoints {O : Plane} {pts : List Plane} (h : pts ≠ []) :
    tourCostPoints O pts = walkCostPoints O pts O := by
  cases pts with
  | nil => exact absurd rfl h
  | cons p ps => exact tourCostPoints_cons O p ps

/-- Any point `p` visited by a tour `pts` satisfies `2 * dist p O ≤ tourCostPoints O pts`. -/
theorem two_mul_dist_le_tourCostPoints {O p : Plane} {pts : List Plane} (hp : p ∈ pts) :
    2 * dist p O ≤ tourCostPoints O pts := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
  have hne : l₁ ++ p :: l₂ ≠ [] := by simp
  rw [tourCostPoints_eq_walkCostPoints hne, walkCostPoints_append]
  have h1 : dist O p ≤ walkCostPoints O l₁ p := dist_le_walkCostPoints O l₁ p
  have h2 : dist p O ≤ walkCostPoints p l₂ O := dist_le_walkCostPoints p l₂ O
  rw [dist_comm O p] at h1
  linarith

/-- Shortcutting a tour to a sublist does not increase its length. -/
theorem tourCostPoints_sublist_le {O : Plane} {l₁ l₂ : List Plane} (h : l₁.Sublist l₂) :
    tourCostPoints O l₁ ≤ tourCostPoints O l₂ := by
  cases l₁ with
  | nil =>
    rw [tourCostPoints_nil]
    exact tourCostPoints_nonneg O l₂
  | cons p ps =>
    have hne : l₂ ≠ [] := by
      intro hnil
      subst hnil
      exact List.not_mem_nil (h.subset List.mem_cons_self)
    rw [tourCostPoints_cons, tourCostPoints_eq_walkCostPoints hne]
    exact walkCostPoints_sublist_le h O O

/-- Concatenating two tours (skipping the intermediate depot visit) does not exceed the sum of
their lengths. -/
theorem tourCostPoints_append_le (O : Plane) (l₁ l₂ : List Plane) :
    tourCostPoints O (l₁ ++ l₂) ≤ tourCostPoints O l₁ + tourCostPoints O l₂ := by
  cases l₁ with
  | nil => simp
  | cons p ps =>
    cases l₂ with
    | nil => simp
    | cons q qs =>
      have hne : (p :: ps) ++ q :: qs ≠ [] := by simp
      rw [tourCostPoints_eq_walkCostPoints hne, walkCostPoints_append]
      rw [tourCostPoints_cons, tourCostPoints_cons]
      have htri : walkCostPoints O (p :: ps) q ≤
          walkCostPoints O (p :: ps) O + dist O q := by
        have hstep : ∀ (a : Plane) (l : List Plane),
            walkCostPoints a l q ≤ walkCostPoints a l O + dist O q := by
          intro a l
          induction l generalizing a with
          | nil => exact dist_triangle a O q
          | cons x xs ih =>
            simp only [walkCostPoints_cons]
            linarith [ih x]
        exact hstep O (p :: ps)
      rw [walkCostPoints_cons O q qs O]
      linarith

/-- Moving points along a walk increases its cost by at most twice the sum of point shifts. -/
theorem walkCostPoints_zip_move_le :
    ∀ (a b : Plane) (l₁ l₂ : List Plane), l₁.length = l₂.length →
      walkCostPoints a l₁ b ≤
        walkCostPoints a l₂ b + 2 * ((l₁.zip l₂).map fun p => dist p.1 p.2).sum
  | a, b, [], [], _ => by simp
  | a, b, x :: xs, y :: ys, hlen => by
    have htail : xs.length = ys.length := by simpa using hlen
    have ih := walkCostPoints_zip_move_le x b xs ys htail
    have hshift : walkCostPoints x ys b ≤ dist x y + walkCostPoints y ys b := by
      cases ys with
      | nil => exact dist_triangle x y b
      | cons z zs =>
        simp only [walkCostPoints_cons]
        linarith [dist_triangle x y z]
    simp only [walkCostPoints_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    linarith [dist_triangle a y x, dist_comm x y]

/-- Moving every point of a tour changes its cost by at most twice the sum of shift distances. -/
theorem tourCostPoints_move_le {O : Plane} {l₁ l₂ : List Plane} (hlen : l₁.length = l₂.length) :
    tourCostPoints O l₁ ≤
      tourCostPoints O l₂ + 2 * ((l₁.zip l₂).map fun p => dist p.1 p.2).sum := by
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs =>
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      rw [tourCostPoints_cons, tourCostPoints_cons]
      exact walkCostPoints_zip_move_le O O (x :: xs) (y :: ys) hlen

/-- A CVRP solution is a list of tours, each tour being a list of terminal indices. -/
abbrev CVRPSolution : Type := List (List ℕ)

/-- Euclidean cost of a single tour `t` in instance `I`. -/
noncomputable def tourCost (I : CVRPInstance) (t : List ℕ) : ℝ :=
  tourCostPoints I.depot (t.map I.posNat)

/-- Total demand covered by a single tour `t` in instance `I`. -/
noncomputable def tourDemand (I : CVRPInstance) (t : List ℕ) : ℝ :=
  (t.map I.demandNat).sum

/-- Total Euclidean cost `cost(S) = ∑_{t ∈ S} cost(t)` of a solution `S` (`main.tex:103`). -/
noncomputable def solCost (I : CVRPInstance) (S : CVRPSolution) : ℝ :=
  (S.map (tourCost I)).sum

@[simp]
theorem solCost_nil (I : CVRPInstance) : solCost I [] = 0 := by
  unfold solCost; rfl

theorem solCost_cons (I : CVRPInstance) (t : List ℕ) (S : CVRPSolution) :
    solCost I (t :: S) = tourCost I t + solCost I S := by
  unfold solCost; rfl

theorem solCost_append (I : CVRPInstance) (S₁ S₂ : CVRPSolution) :
    solCost I (S₁ ++ S₂) = solCost I S₁ + solCost I S₂ := by
  simp [solCost, List.map_append, List.sum_append]

theorem tourCost_nil (I : CVRPInstance) : tourCost I [] = 0 := by
  unfold tourCost; simp

theorem tourCost_eq (I : CVRPInstance) (t : List ℕ) :
    tourCost I t = tourCostPoints I.depot (t.map I.posNat) := by
  unfold tourCost; rfl

theorem tourCost_singleton (I : CVRPInstance) (i : ℕ) :
    tourCost I [i] = 2 * dist (I.posNat i) I.depot := by
  rw [tourCost_eq, List.map_singleton, tourCostPoints_singleton]

theorem tourDemand_eq (I : CVRPInstance) (t : List ℕ) :
    tourDemand I t = (t.map I.demandNat).sum := by
  unfold tourDemand; rfl

theorem tourDemand_singleton (I : CVRPInstance) (i : ℕ) :
    tourDemand I [i] = I.demandNat i := by
  rw [tourDemand_eq, List.map_singleton, List.sum_singleton]

theorem solCost_eq (I : CVRPInstance) (S : CVRPSolution) :
    solCost I S = (S.map (tourCost I)).sum := by
  unfold solCost; rfl

theorem tourCost_nonneg (I : CVRPInstance) (t : List ℕ) : 0 ≤ tourCost I t :=
  tourCostPoints_nonneg I.depot _

theorem solCost_nonneg (I : CVRPInstance) (S : CVRPSolution) : 0 ≤ solCost I S :=
  List.sum_nonneg fun r hr => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    exact tourCost_nonneg I t

theorem tourDemand_nonneg (I : CVRPInstance) (t : List ℕ) : 0 ≤ tourDemand I t :=
  List.sum_nonneg fun r hr => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact I.demandNat_nonneg i

theorem tourDemand_append (I : CVRPInstance) (t₁ t₂ : List ℕ) :
    tourDemand I (t₁ ++ t₂) = tourDemand I t₁ + tourDemand I t₂ := by
  simp [tourDemand, List.map_append, List.sum_append]

/-- A solution `S` is feasible for the unsplittable CVRP instance `I` if every tour is nonempty,
each terminal `0, ..., n-1` is covered by exactly one tour (unsplittably), and every tour has
total demand at most `1` (`main.tex:102`). -/
structure Feasible (I : CVRPInstance) (S : CVRPSolution) : Prop where
  /-- Every tour in `S` visits at least one terminal. -/
  nonempty_tours : ∀ t ∈ S, t ≠ []
  /-- Every terminal is visited once across all tours. -/
  covers_exact : S.flatten.Perm (List.range I.n)
  /-- Every tour respects the unit vehicle capacity. -/
  cap : ∀ t ∈ S, tourDemand I t ≤ 1

/-- The trivial feasible solution placing each terminal in its own singleton tour. -/
@[expose] def singletonSol (n : ℕ) : CVRPSolution :=
  (List.range n).map fun i => [i]

theorem singletonSol_eq (n : ℕ) : singletonSol n = (List.range n).map fun i => [i] := rfl

private theorem flatten_map_singleton {α : Type*} (l : List α) :
    (l.map fun x => [x]).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem feasible_singletonSol (I : CVRPInstance) : Feasible I (singletonSol I.n) where
  nonempty_tours := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    simp
  covers_exact := by
    simp [singletonSol, flatten_map_singleton]
  cap := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    simp [tourDemand, I.demandNat_le_one i]

theorem Feasible.mem_lt {I : CVRPInstance} {S : CVRPSolution} (hS : Feasible I S)
    {t : List ℕ} (ht : t ∈ S) {i : ℕ} (hi : i ∈ t) : i < I.n := by
  have hmem : i ∈ S.flatten := List.mem_flatten.mpr ⟨t, ht, hi⟩
  exact List.mem_range.mp (hS.covers_exact.subset hmem)

theorem Feasible.length_le {I : CVRPInstance} {S : CVRPSolution} (hS : Feasible I S) :
    S.length ≤ I.n := by
  have hlen : S.length ≤ S.flatten.length := by
    have hne := hS.nonempty_tours
    clear hS
    induction S with
    | nil => simp
    | cons t ts ih =>
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      have ht : 1 ≤ t.length := List.length_pos_of_ne_nil (hne t List.mem_cons_self)
      have hts := ih fun u hu => hne u (List.mem_cons_of_mem t hu)
      omega
  calc
    S.length ≤ S.flatten.length := hlen
    _ = (List.range I.n).length := hS.covers_exact.length_eq
    _ = I.n := List.length_range

theorem Feasible.tour_length_le {I : CVRPInstance} {S : CVRPSolution} (hS : Feasible I S)
    {t : List ℕ} (ht : t ∈ S) : t.length ≤ I.n := by
  have hsub : t.length ≤ S.flatten.length := by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
    simp only [List.flatten_append, List.flatten_cons, List.length_append]
    omega
  calc
    t.length ≤ S.flatten.length := hsub
    _ = I.n := by rw [hS.covers_exact.length_eq, List.length_range]

/-- Every feasible solution has finitely many possibilities because each tour is a nonempty list
of length at most `n` with entries in `Fin n`, and there are at most `n` tours. -/
theorem finite_feasible (I : CVRPInstance) : Set.Finite {S : CVRPSolution | Feasible I S} := by
  let tourSet : Set (List ℕ) :=
    {t | t.length ≤ I.n ∧ ∀ i ∈ t, i < I.n}
  have htour : tourSet.Finite := by
    let f : (k : Fin (I.n + 1)) × (Fin k.1 → Fin I.n) → List ℕ :=
      fun p => List.ofFn fun j => (p.2 j).1
    refine (Set.finite_range f).subset fun t ht => ?_
    refine ⟨⟨⟨t.length, Nat.lt_succ_of_le ht.1⟩, fun j => ⟨t[j.1], ht.2 t[j.1] (by simp)⟩⟩, ?_⟩
    simp [f]
  let solSet : Set CVRPSolution :=
    {S | S.length ≤ I.n ∧ ∀ t ∈ S, t ∈ tourSet}
  have hsol : solSet.Finite := by
    have : Finite tourSet := htour.to_subtype
    let g : (k : Fin (I.n + 1)) × (Fin k.1 → tourSet) → CVRPSolution :=
      fun p => List.ofFn fun j => (p.2 j).1
    refine (Set.finite_range g).subset fun S hS => ?_
    refine ⟨⟨⟨S.length, Nat.lt_succ_of_le hS.1⟩,
      fun j => ⟨S[j.1], hS.2 S[j.1] (by simp)⟩⟩, ?_⟩
    simp [g]
  exact hsol.subset fun S hS =>
    ⟨hS.length_le, fun t ht => ⟨hS.tour_length_le ht, fun i hi => hS.mem_lt ht hi⟩⟩

/-- Optimal cost `opt(I)` over all feasible solutions to `I`. -/
noncomputable def opt (I : CVRPInstance) : ℝ :=
  sInf (solCost I '' {S | Feasible I S})

/-- A solution `S` is optimal for `I` if it is feasible and attains `opt I`. -/
@[expose] def IsOptimal (I : CVRPInstance) (S : CVRPSolution) : Prop :=
  Feasible I S ∧ solCost I S = opt I

theorem opt_le_solCost {I : CVRPInstance} {S : CVRPSolution} (hS : Feasible I S) :
    opt I ≤ solCost I S :=
  csInf_le ⟨0, fun _ ⟨_, _, hEq⟩ => hEq ▸ solCost_nonneg I _⟩ ⟨S, hS, rfl⟩

/-- Every CVRP instance admits an optimal feasible solution attaining `opt I`. -/
theorem exists_optimal (I : CVRPInstance) : ∃ S, IsOptimal I S := by
  have hne : (solCost I '' {S | Feasible I S}).Nonempty :=
    ⟨solCost I (singletonSol I.n), singletonSol I.n, feasible_singletonSol I, rfl⟩
  have hfin : (solCost I '' {S | Feasible I S}).Finite :=
    (finite_feasible I).image (solCost I)
  have hmem : opt I ∈ solCost I '' {S | Feasible I S} :=
    hfin.isClosed.csInf_mem hne hfin.bddBelow
  obtain ⟨S, hS, hEq⟩ := hmem
  exact ⟨S, hS, hEq⟩

theorem opt_nonneg (I : CVRPInstance) : 0 ≤ opt I := by
  obtain ⟨S, hS, hEq⟩ := exists_optimal I
  rw [← hEq]
  exact solCost_nonneg I S

private theorem flatten_filter_nonempty (S : CVRPSolution) :
    (S.filter fun t => !t.isEmpty).flatten = S.flatten := by
  induction S with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | nil => simpa using ih
    | cons x xs => simp [ih]

private theorem solCost_filter_nonempty (I : CVRPInstance) (S : CVRPSolution) :
    solCost I (S.filter fun t => !t.isEmpty) = solCost I S := by
  induction S with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | nil => simp [solCost_cons, tourCost_nil, ih]
    | cons x xs => simp [solCost_cons, ih]

/-- Removing empty tours from a solution preserves cost, flatten, and capacity bounds. -/
theorem feasible_filter_nonempty {I : CVRPInstance} {S : CVRPSolution}
    (hcov : S.flatten.Perm (List.range I.n)) (hcap : ∀ t ∈ S, tourDemand I t ≤ 1) :
    Feasible I (S.filter fun t => !t.isEmpty) ∧
      solCost I (S.filter fun t => !t.isEmpty) = solCost I S := by
  refine ⟨⟨?_, (flatten_filter_nonempty S).symm ▸ hcov, ?_⟩, solCost_filter_nonempty I S⟩
  · intro t ht
    have h := (List.mem_filter.mp ht).2
    cases t with
    | nil => simp at h
    | cons _ _ => simp
  · intro t ht
    exact hcap t (List.mem_filter.mp ht).1

/-! ### Fundamental CVRP lower bounds and tour-count bounds -/

private theorem sum_map_range_eq_fin_sum :
    ∀ {n : ℕ} (f : ℕ → ℝ) (g : Fin n → ℝ), (∀ i : Fin n, f i.1 = g i) →
      ((List.range n).map f).sum = ∑ i : Fin n, g i
  | 0, _, _, _ => by simp
  | n + 1, f, g, hfg => by
    have hlast : f n = g (Fin.last n) := hfg (Fin.last n)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Fin.sum_univ_castSucc, sum_map_range_eq_fin_sum f (fun i => g i.castSucc)
        (fun i => hfg i.castSucc), hlast]

private theorem sum_map_flatten {α : Type*} (f : α → ℝ) (S : List (List α)) :
    (S.flatten.map f).sum = (S.map fun t => (t.map f).sum).sum := by
  induction S with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

/-- Sum of `demandNat` over `List.range I.n` equals `I.totalDemand`. -/
theorem sum_map_demandNat_range (I : CVRPInstance) :
    ((List.range I.n).map I.demandNat).sum = I.totalDemand :=
  sum_map_range_eq_fin_sum I.demandNat I.demand fun i => I.demandNat_of_lt i.2

/-- The sum of tour demands across any feasible solution equals `I.totalDemand`. -/
theorem sum_tourDemand_eq_totalDemand {I : CVRPInstance} {S : CVRPSolution}
    (hS : Feasible I S) :
    (S.map (tourDemand I)).sum = I.totalDemand := by
  calc
    (S.map (tourDemand I)).sum
      = (S.flatten.map I.demandNat).sum := (sum_map_flatten I.demandNat S).symm
    _ = ((List.range I.n).map I.demandNat).sum := (hS.covers_exact.map I.demandNat).sum_eq
    _ = I.totalDemand := sum_map_demandNat_range I

/-- Every feasible solution uses at least `Y = I.totalDemand` tours (`main.tex:436`). -/
theorem totalDemand_le_length {I : CVRPInstance} {S : CVRPSolution} (hS : Feasible I S) :
    I.totalDemand ≤ (S.length : ℝ) := by
  rw [← sum_tourDemand_eq_totalDemand hS]
  have hsum : (S.map (tourDemand I)).sum ≤ (S.map fun _ => (1 : ℝ)).sum :=
    List.sum_le_sum fun t ht => hS.cap t ht
  have hone : (S.map fun _ => (1 : ℝ)).sum = (S.length : ℝ) := by
    simp
  linarith

/-- Lower bound `2 * ∑_v dist(v) * demand(v) ≤ solCost I S` for every feasible solution `S`. -/
theorem sum_two_mul_dist_mul_demand_le_solCost {I : CVRPInstance} {S : CVRPSolution}
    (hS : Feasible I S) :
    2 * ∑ v : Fin I.n, I.depotDist v * I.demand v ≤ solCost I S := by
  let f : ℕ → ℝ := fun i => 2 * dist (I.posNat i) I.depot * I.demandNat i
  have hrange : ((List.range I.n).map f).sum =
      2 * ∑ v : Fin I.n, I.depotDist v * I.demand v := by
    rw [Finset.mul_sum]
    refine sum_map_range_eq_fin_sum f (fun v => 2 * (I.depotDist v * I.demand v)) fun v => ?_
    simp [f, CVRPInstance.depotDist, mul_assoc]
  rw [← hrange, ← (hS.covers_exact.map f).sum_eq, sum_map_flatten f S, solCost]
  refine List.sum_le_sum fun t ht => ?_
  have hstep : ∀ i ∈ t, f i ≤ tourCost I t * I.demandNat i := by
    intro i hi
    have hdist : 2 * dist (I.posNat i) I.depot ≤ tourCost I t :=
      two_mul_dist_le_tourCostPoints (List.mem_map_of_mem hi)
    exact mul_le_mul_of_nonneg_right hdist (I.demandNat_nonneg i)
  calc
    (t.map f).sum ≤ (t.map fun i => tourCost I t * I.demandNat i).sum :=
      List.sum_le_sum hstep
    _ = tourCost I t * tourDemand I t := by
      rw [tourDemand, List.sum_map_mul_left]
    _ ≤ tourCost I t * 1 :=
      mul_le_mul_of_nonneg_left (hS.cap t ht) (tourCost_nonneg I t)
    _ = tourCost I t := mul_one _

/-- Radial demand lower bound `2 * ∑_v dist(v) * demand(v) ≤ opt I`. -/
theorem sum_two_mul_dist_mul_demand_le_opt (I : CVRPInstance) :
    2 * ∑ v : Fin I.n, I.depotDist v * I.demand v ≤ opt I := by
  obtain ⟨S, hS, hEq⟩ := exists_optimal I
  rw [← hEq]
  exact sum_two_mul_dist_mul_demand_le_solCost hS

/-- If every terminal lies at distance at least `Dmin` from the depot, then every feasible
solution `S` satisfies `|S| * (2 * Dmin) ≤ solCost I S`. -/
theorem length_mul_two_dist_le_solCost {I : CVRPInstance} {S : CVRPSolution}
    (hS : Feasible I S) {Dmin : ℝ} (hD : ∀ v : Fin I.n, Dmin ≤ I.depotDist v) :
    (S.length : ℝ) * (2 * Dmin) ≤ solCost I S := by
  have htour : ∀ t ∈ S, 2 * Dmin ≤ tourCost I t := by
    intro t ht
    obtain ⟨i, xs, rfl⟩ := List.exists_cons_of_ne_nil (hS.nonempty_tours t ht)
    have hilt : i < I.n := hS.mem_lt ht List.mem_cons_self
    have hd : Dmin ≤ dist (I.posNat i) I.depot := by
      simpa [CVRPInstance.depotDist, I.posNat_of_lt hilt] using hD ⟨i, hilt⟩
    have h2 : 2 * dist (I.posNat i) I.depot ≤ tourCost I (i :: xs) :=
      two_mul_dist_le_tourCostPoints (O := I.depot)
        (pts := (i :: xs).map I.posNat) (List.mem_map_of_mem List.mem_cons_self)
    linarith
  rw [solCost]
  have hsum : (S.map fun _ => 2 * Dmin).sum ≤ (S.map (tourCost I)).sum :=
    List.sum_le_sum htour
  simpa [List.sum_replicate, nsmul_eq_mul] using hsum

/-- Lower bound `2 * Dmin * Y ≤ opt I` whenever `∀ v, Dmin ≤ dist(v)` (`main.tex:529`). -/
theorem two_mul_dist_mul_totalDemand_le_opt {I : CVRPInstance} {Dmin : ℝ}
    (hDmin : 0 ≤ Dmin) (hD : ∀ v : Fin I.n, Dmin ≤ I.depotDist v) :
    2 * Dmin * I.totalDemand ≤ opt I := by
  obtain ⟨S, hS, hEq⟩ := exists_optimal I
  rw [← hEq]
  calc
    2 * Dmin * I.totalDemand ≤ 2 * Dmin * (S.length : ℝ) :=
      mul_le_mul_of_nonneg_left (totalDemand_le_length hS) (by linarith)
    _ = (S.length : ℝ) * (2 * Dmin) := by ring
    _ ≤ solCost I S := length_mul_two_dist_le_solCost hS hD

/-- Merging two tours whose combined demand is at most `1` yields a feasible solution with one
fewer tour and no greater cost (`main.tex:436` footnote). -/
private theorem merge_two_tours {I : CVRPInstance} {S : CVRPSolution} (hS : Feasible I S)
    {i j : ℕ} (hi : i < S.length) (hj : j < S.length) (hij : i < j)
    (hcap : tourDemand I S[i] + tourDemand I S[j] ≤ 1) :
    ∃ S' : CVRPSolution, Feasible I S' ∧ solCost I S' ≤ solCost I S ∧
      S'.length + 1 = S.length := by
  let A := S.take i
  let t₁ := S[i]
  let rest := S.drop (i + 1)
  have hS1 : S = A ++ t₁ :: rest := by
    have := List.take_append_drop i S
    rw [← this]
    congr 1
    exact (List.cons_getElem_drop_succ (h := hi)).symm
  have hj' : j - (i + 1) < rest.length := by
    simp only [rest, List.length_drop]
    omega
  let B := rest.take (j - (i + 1))
  let t₂ := rest[j - (i + 1)]
  let C := rest.drop (j - (i + 1) + 1)
  have hrest : rest = B ++ t₂ :: C := by
    have := List.take_append_drop (j - (i + 1)) rest
    rw [← this]
    congr 1
    exact (List.cons_getElem_drop_succ (h := hj')).symm
  have ht₂_eq : t₂ = S[j] := by
    simp only [t₂, rest, List.getElem_drop]
    congr 1
    omega
  let S' : CVRPSolution := A ++ (t₁ ++ t₂) :: (B ++ C)
  have hS_eq : S = A ++ t₁ :: (B ++ t₂ :: C) := by rw [hS1, hrest]
  have ht₁_mem : t₁ ∈ S := by rw [hS_eq]; simp
  have hfeas : Feasible I S' := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [S', List.mem_append, List.mem_cons] at ht
      rcases ht with hA | rfl | hB | hC
      · exact hS.nonempty_tours t (by rw [hS_eq]; simp [hA])
      · have hne := hS.nonempty_tours t₁ ht₁_mem
        simp [hne]
      · exact hS.nonempty_tours t (by rw [hS_eq]; simp [hB])
      · exact hS.nonempty_tours t (by rw [hS_eq]; simp [hC])
    · have hperm : S'.flatten.Perm S.flatten := by
        rw [hS_eq]
        simp only [S', List.flatten_append, List.flatten_cons, List.append_assoc]
        apply List.Perm.append_left
        apply List.Perm.append_left
        exact List.perm_append_comm_assoc t₂ B.flatten C.flatten
      exact hperm.trans hS.covers_exact
    · intro t ht
      simp only [S', List.mem_append, List.mem_cons] at ht
      rcases ht with hA | rfl | hB | hC
      · exact hS.cap t (by rw [hS_eq]; simp [hA])
      · rw [tourDemand_append, ht₂_eq]
        exact hcap
      · exact hS.cap t (by rw [hS_eq]; simp [hB])
      · exact hS.cap t (by rw [hS_eq]; simp [hC])
  have hcost : solCost I S' ≤ solCost I S := by
    rw [hS_eq]
    simp only [S', solCost_append, solCost_cons]
    have hmerge : tourCost I (t₁ ++ t₂) ≤ tourCost I t₁ + tourCost I t₂ := by
      unfold tourCost
      rw [List.map_append]
      exact tourCostPoints_append_le I.depot _ _
    linarith
  have hlen : S'.length + 1 = S.length := by
    rw [hS_eq]
    simp only [S', List.length_append, List.length_cons]
    omega
  exact ⟨S', hfeas, hcost, hlen⟩

/-- Whenever `Y = I.totalDemand ≥ 1`, there exists an optimal solution `OPT` whose number of
tours lies in `[Y, 2Y]` (`main.tex:436`). -/
theorem exists_optimal_numTours_bounds {I : CVRPInstance} (hY : 1 ≤ I.totalDemand) :
    ∃ OPT : CVRPSolution, IsOptimal I OPT ∧
      I.totalDemand ≤ (OPT.length : ℝ) ∧ (OPT.length : ℝ) ≤ 2 * I.totalDemand := by
  classical
  have hex : ∃ k : ℕ, ∃ S : CVRPSolution, IsOptimal I S ∧ S.length = k := by
    obtain ⟨S, hS⟩ := exists_optimal I
    exact ⟨S.length, S, hS, rfl⟩
  let kmin := Nat.find hex
  obtain ⟨OPT, hOPT, hklen⟩ := Nat.find_spec hex
  refine ⟨OPT, hOPT, totalDemand_le_length hOPT.1, ?_⟩
  by_cases hlen : OPT.length ≤ 1
  · have : (OPT.length : ℝ) ≤ 1 := by exact_mod_cast hlen
    linarith
  · push Not at hlen
    have hnomerge : ∀ i j : ℕ, (hi : i < OPT.length) → (hj : j < OPT.length) → i ≠ j →
        1 < tourDemand I OPT[i] + tourDemand I OPT[j] := by
      intro i j hi hj hne
      by_contra hle
      push Not at hle
      have hord : ∃ a b : ℕ, ∃ (ha : a < OPT.length) (hb : b < OPT.length),
          a < b ∧ tourDemand I OPT[a] + tourDemand I OPT[b] ≤ 1 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨i, j, hi, hj, hlt, hle⟩
        · exact ⟨j, i, hj, hi, hgt, by linarith⟩
      obtain ⟨a, b, ha, hb, hab, hcap⟩ := hord
      obtain ⟨S', hS'feas, hS'cost, hS'len⟩ := merge_two_tours hOPT.1 ha hb hab hcap
      have hS'opt : IsOptimal I S' :=
        ⟨hS'feas, le_antisymm (hS'cost.trans hOPT.2.le) (opt_le_solCost hS'feas)⟩
      have hlt_kmin : S'.length < kmin := by omega
      exact Nat.find_min hex hlt_kmin ⟨S', hS'opt, rfl⟩
    let m := OPT.length
    have hm : 2 ≤ m := hlen
    have hmod_lt : ∀ i : Fin m, (i.1 + 1) % m < OPT.length :=
      fun i => Nat.mod_lt _ (by omega)
    have hpair : ∀ i : Fin m,
        (1 : ℝ) < tourDemand I OPT[i.1] + tourDemand I (OPT[(i.1 + 1) % m]'(hmod_lt i)) := by
      intro i
      refine hnomerge i.1 ((i.1 + 1) % m) i.2 (hmod_lt i) ?_
      intro heq
      have : (i.1 + 1) % m = i.1 := heq.symm
      by_cases hlast : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlast] at this
        omega
      · have hi1 : i.1 + 1 = m := by omega
        rw [hi1, Nat.mod_self] at this
        omega
    have hsum1 : (m : ℝ) <
        ∑ i : Fin m, (tourDemand I OPT[i.1] + tourDemand I (OPT[(i.1 + 1) % m]'(hmod_lt i))) := by
      calc
        (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
        _ < ∑ i : Fin m,
            (tourDemand I OPT[i.1] + tourDemand I (OPT[(i.1 + 1) % m]'(hmod_lt i))) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            fun i _ => hpair i
    have hsum_opt : ∑ i : Fin m, tourDemand I OPT[i.1] = I.totalDemand := by
      rw [← sum_tourDemand_eq_totalDemand hOPT.1]
      have hlist : OPT.map (tourDemand I) =
          (List.range m).map fun k => if h : k < m then tourDemand I OPT[k] else 0 := by
        apply List.ext_getElem
        · simp [m]
        · intro i h1 h2
          simp only [List.length_map] at h1
          simp [m, h1]
      rw [hlist, sum_map_range_eq_fin_sum _ (fun i : Fin m => tourDemand I OPT[i.1])
        (fun i => by simp [i.2])]
    let rot : Equiv.Perm (Fin m) :=
      { toFun := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext
          dsimp
          by_cases h : i.1 + 1 < m
          · rw [Nat.mod_eq_of_lt h]
            have : i.1 + 1 + m - 1 = i.1 + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have hi1 : i.1 + 1 = m := by omega
            rw [hi1, Nat.mod_self]
            have : 0 + m - 1 = m - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
            omega
        right_inv := fun i => by
          ext
          dsimp
          by_cases h : i.1 = 0
          · rw [h]
            have h1 : 0 + m - 1 = m - 1 := by omega
            have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
            have h3 : m - 1 + 1 = m := by omega
            rw [h1, h2, h3, Nat.mod_self]
          · have : (i.1 + m - 1) % m = i.1 - 1 := by
              have h1 : i.1 + m - 1 = (i.1 - 1) + m := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this]
            have h2 : i.1 - 1 + 1 = i.1 := by omega
            rw [h2, Nat.mod_eq_of_lt i.2] }
    have hsum_rot :
        ∑ i : Fin m, tourDemand I (OPT[(i.1 + 1) % m]'(hmod_lt i)) = I.totalDemand := by
      have := Equiv.sum_comp rot (fun i : Fin m => tourDemand I OPT[i.1])
      simpa [rot, hsum_opt] using this
    rw [Finset.sum_add_distrib, hsum_opt, hsum_rot] at hsum1
    linarith

/-! ### Big/small terminals, bounded distance, and threshold `Γ` -/

/-- A terminal is *big* w.r.t. `ε` if `demand(v) ≥ ε` (Definition 1, `main.tex:124-126`). -/
@[expose] def IsBig (ε : ℝ) (I : CVRPInstance) (v : Fin I.n) : Prop :=
  ε ≤ I.demand v

/-- A terminal is *small* w.r.t. `ε` if `demand(v) < ε` (Definition 1, `main.tex:124-126`). -/
@[expose] def IsSmall (ε : ℝ) (I : CVRPInstance) (v : Fin I.n) : Prop :=
  I.demand v < ε

/-- All terminals of `I` are big w.r.t. `ε` (`main.tex:129`). -/
@[expose] def AllBig (ε : ℝ) (I : CVRPInstance) : Prop :=
  ∀ v : Fin I.n, IsBig ε I v

/-- Bounded-distance ratio `C := (1 / ε) ^ (1 / ε)` (Definition 2, `main.tex:274`). -/
noncomputable def boundedDistConst (ε : ℝ) : ℝ :=
  (1 / ε) ^ (1 / ε)

theorem boundedDistConst_eq (ε : ℝ) : boundedDistConst ε = (1 / ε) ^ (1 / ε) := by
  unfold boundedDistConst; rfl

theorem boundedDistConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < boundedDistConst ε := by
  unfold boundedDistConst
  exact Real.rpow_pos_of_pos (div_pos one_pos hε) _

theorem one_le_boundedDistConst {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ boundedDistConst ε := by
  unfold boundedDistConst
  have h1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
  exact Real.one_le_rpow h1 (by positivity)

/-- A CVRP instance has *bounded distance* (w.r.t. `ε`) if `0 < D_min` and
`D_max ≤ C * D_min` where `C = (1 / ε) ^ (1 / ε)` (Definition 2, `main.tex:272-277`). -/
@[expose] def HasBoundedDistance (ε : ℝ) (I : CVRPInstance) : Prop :=
  ∀ h : 0 < I.n, 0 < I.minDist h ∧ I.maxDist h ≤ boundedDistConst ε * I.minDist h

/-- Threshold `Γ = 32 * π * C^3 / ε^5` separating many-tour and few-tour cases
(`main.tex:417,434`). -/
noncomputable def gammaThreshold (ε : ℝ) : ℝ :=
  32 * Real.pi * boundedDistConst ε ^ 3 / ε ^ 5

theorem gammaThreshold_eq (ε : ℝ) :
    gammaThreshold ε = 32 * Real.pi * boundedDistConst ε ^ 3 / ε ^ 5 := by
  unfold gammaThreshold; rfl

theorem gammaThreshold_pos {ε : ℝ} (hε : 0 < ε) : 0 < gammaThreshold ε := by
  unfold gammaThreshold
  have hC := boundedDistConst_pos hε
  have hpi := Real.pi_pos
  positivity

/-! ### Rational input encoding and polynomial-time approximation model -/

/-- A finitely encodable rational Euclidean CVRP input `(depot, terminals)` where each terminal
specifies its rational coordinates in `ℚ²` and rational demand in `ℚ`. -/
abbrev RatCVRPInput : Type := RatPoint × List (RatPoint × ℚ)

/-- Binary encoding of rational points `ℚ²`. -/
abbrev encRatPoint : RatPoint ↪ List Bool :=
  encPair encRat encRat

/-- Binary encoding of a `(location, demand)` terminal entry. -/
abbrev encTerminal : (RatPoint × ℚ) ↪ List Bool :=
  encPair encRatPoint encRat

/-- Binary encoding of rational Euclidean CVRP inputs. -/
abbrev encCVRPInput : RatCVRPInput ↪ List Bool :=
  encPair encRatPoint (encList encTerminal)

/-- Binary encoding of CVRP solutions `List (List ℕ)`. -/
abbrev encCVRPSolution : CVRPSolution ↪ List Bool :=
  encList (encList encNat)

/-- Validity predicate for nonnegative-demand rational CVRP inputs (`demand ∈ [0, 1]`). -/
@[expose] def RatCVRPInput.ValidNonneg (x : RatCVRPInput) : Prop :=
  ∀ p ∈ x.2, (0 : ℚ) ≤ p.2 ∧ p.2 ≤ 1

/-- Standard validity predicate for unsplittable CVRP inputs (`demand ∈ (0, 1]`). -/
@[expose] def RatCVRPInput.Valid (x : RatCVRPInput) : Prop :=
  ∀ p ∈ x.2, (0 : ℚ) < p.2 ∧ p.2 ≤ 1

theorem RatCVRPInput.Valid.toValidNonneg {x : RatCVRPInput} (hx : x.Valid) : x.ValidNonneg :=
  fun p hp => ⟨(hx p hp).1.le, (hx p hp).2⟩

/-- Real Euclidean CVRP instance associated to a valid rational input `x`. -/
@[expose] noncomputable def RatCVRPInput.toInstance (x : RatCVRPInput) (hx : x.ValidNonneg) :
    CVRPInstance where
  n := x.2.length
  depot := ratPointToPlane x.1
  pos := fun i => ratPointToPlane (x.2.get i).1
  demand := fun i => ((x.2.get i).2 : ℝ)
  demand_nonneg := fun i => by
    have h := (hx _ (List.get_mem x.2 i)).1
    exact_mod_cast h
  demand_le_one := fun i => by
    have h := (hx _ (List.get_mem x.2 i)).2
    exact_mod_cast h

@[simp]
theorem RatCVRPInput.toInstance_n (x : RatCVRPInput) (hx : x.ValidNonneg) :
    (x.toInstance hx).n = x.2.length := rfl

@[simp]
theorem RatCVRPInput.toInstance_depot (x : RatCVRPInput) (hx : x.ValidNonneg) :
    (x.toInstance hx).depot = ratPointToPlane x.1 := rfl

theorem RatCVRPInput.toInstance_pos (x : RatCVRPInput) (hx : x.ValidNonneg) (i : Fin x.2.length) :
    (x.toInstance hx).pos i = ratPointToPlane (x.2.get i).1 := rfl

theorem RatCVRPInput.toInstance_demand (x : RatCVRPInput) (hx : x.ValidNonneg)
    (i : Fin x.2.length) :
    (x.toInstance hx).demand i = ((x.2.get i).2 : ℝ) := rfl

theorem RatCVRPInput.toInstance_hasPositiveDemands {x : RatCVRPInput} (hx : x.Valid) :
    (x.toInstance hx.toValidNonneg).HasPositiveDemands := by
  intro i
  change (0 : ℝ) < ((x.2.get i).2 : ℝ)
  have h := (hx _ (List.get_mem x.2 i)).1
  exact_mod_cast h

/-- A deterministic polynomial-time `ρ`-approximation algorithm on a class `P` of valid rational
Euclidean CVRP inputs: `alg` is computable in polynomial time on a multi-tape Turing machine
(`Turing.MultiTapeTM.ComputableInPolyTime`) and outputs a feasible solution whose exact Euclidean
cost is at most `ρ * opt(I)`. -/
@[expose] def IsPolyTimeApprox (P : RatCVRPInput → Prop) (ρ : ℝ)
    (alg : RatCVRPInput → CVRPSolution) : Prop :=
  ComputableInPolyTime alg encCVRPInput encCVRPSolution ∧
    ∀ x (hx : x.ValidNonneg), P x →
      Feasible (x.toInstance hx) (alg x) ∧
        solCost (x.toInstance hx) (alg x) ≤ ρ * opt (x.toInstance hx)

end Papers.arxiv_2209_05520
