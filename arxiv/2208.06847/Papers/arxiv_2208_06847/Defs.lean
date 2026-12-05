module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Exact Exponential Algorithms for Clustering Problems

Defines the clustering models from Fomin, Golovach, Inamdar, Purohit, and Saurabh,
*Exact Exponential Algorithms for Clustering Problems* (`arXiv:2208.06847`):

* Abstract `k`-clusterings (`KClustering`) and facility-location `k`-clusterings
  (`FacilityClustering`) on finite spaces, covering `k`-median, `k`-means, and `z`-th power
  clustering objectives, together with equivalence between partition cost and nearest-center cost.
* Encoded Turing-machine problem instances `KMedianInstance` (`encKMedian`) and
  `KMedianFacilityInstance` (`encKMedianFacility`), validity and finite-metric predicates
  (`IsValidDist`, `IsMetricDist`), and decision languages (`KMedian`, `MetricKMedian`, `KMeans`,
  `MetricKMeans`, `KMedianFacility`, `MetricKMedianFacility`, `MetricKMeansFacility`).
* The elementary binomial tail bound `sum_choose_le_189_pow`:
  `∑_{i=0}^{⌊n/3⌋} C(n, i) ≤ (1.89)^n` (used in `main.tex:621`).
-/

public section

namespace Papers.arxiv_2208_06847

open Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Abstract Clustering Definitions -/

/-- A `k`-clustering `(C, P)` of a finite point set `X` (`main.tex:455-460`): a set `centers` of
`k` points in `X` together with an assignment `assign : X → X` mapping every point to its cluster
center, with every center assigned to itself (`main.tex:483` footnote). -/
@[ext]
structure KClustering (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) where
  /-- The chosen set of `k` cluster centers. -/
  centers : Finset X
  /-- Exactly `k` centers are selected. -/
  card_centers : centers.card = k
  /-- Cluster assignment mapping each point to its center. -/
  assign : X → X
  /-- Every point is assigned to one of the chosen centers. -/
  assign_mem : ∀ x : X, assign x ∈ centers
  /-- Each center belongs to its own cluster. -/
  assign_center : ∀ c ∈ centers, assign c = c

namespace KClustering

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-- The cluster of points assigned to center `c`. -/
@[expose] def cluster (cl : KClustering X k) (c : X) : Finset X :=
  Finset.univ.filter fun x ↦ cl.assign x = c

/-- Every center belongs to its own cluster. -/
theorem mem_cluster_self (cl : KClustering X k) {c : X} (hc : c ∈ cl.centers) :
    c ∈ cl.cluster c := by
  simp only [cluster, mem_filter, mem_univ, true_and]
  exact cl.assign_center c hc

/-- Every cluster of a chosen center is nonempty. -/
theorem cluster_nonempty (cl : KClustering X k) {c : X} (hc : c ∈ cl.centers) :
    (cl.cluster c).Nonempty :=
  ⟨c, cl.mem_cluster_self hc⟩

/-- Distinct centers have disjoint clusters. -/
theorem pairwiseDisjoint_cluster (cl : KClustering X k) :
    (cl.centers : Set X).PairwiseDisjoint cl.cluster := by
  intro c₁ _ c₂ _ hne
  change Disjoint (cl.cluster c₁) (cl.cluster c₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [cluster, mem_filter, mem_univ, true_and] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- The clusters partition the point set `X`. -/
theorem biUnion_cluster (cl : KClustering X k) :
    cl.centers.biUnion cl.cluster = Finset.univ := by
  ext x
  simp only [mem_biUnion, cluster, mem_filter, mem_univ, true_and, iff_true]
  exact ⟨cl.assign x, cl.assign_mem x, rfl⟩

/-- The sum of cluster cardinalities equals `|X|`. -/
theorem sum_card_cluster (cl : KClustering X k) :
    ∑ c ∈ cl.centers, (cl.cluster c).card = Fintype.card X := by
  rw [← Finset.card_biUnion cl.pairwiseDisjoint_cluster, cl.biUnion_cluster, Finset.card_univ]

/-- The clustering cost `∑_{i=1}^k ∑_{x ∈ X_i} d(c_i, x)` under cost function `d`
(`main.tex:458`). -/
@[expose] def cost {W : Type*} [AddCommMonoid W] (cl : KClustering X k) (d : X → X → W) : W :=
  ∑ x : X, d (cl.assign x) x

/-- Pointwise-sum formula for `KClustering.cost`. -/
theorem cost_eq_sum {W : Type*} [AddCommMonoid W] (cl : KClustering X k) (d : X → X → W) :
    cl.cost d = ∑ x : X, d (cl.assign x) x :=
  rfl

/-- Partition-sum identity: `cl.cost d = ∑ c ∈ cl.centers, ∑ x ∈ cl.cluster c, d c x`. -/
theorem cost_eq_sum_clusters {W : Type*} [AddCommMonoid W]
    (cl : KClustering X k) (d : X → X → W) :
    cl.cost d = ∑ c ∈ cl.centers, ∑ x ∈ cl.cluster c, d c x := by
  unfold cost
  have hpart :
      ∑ x : X, d (cl.assign x) x =
        ∑ x ∈ cl.centers.biUnion cl.cluster, d (cl.assign x) x := by
    rw [cl.biUnion_cluster]
  rw [hpart, Finset.sum_biUnion cl.pairwiseDisjoint_cluster]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [cluster, mem_filter, mem_univ, true_and] at hx
  rw [hx]

/-- Every clustering cost is at least the sum of nearest-center distances. -/
theorem sum_min_le_cost {W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] (cl : KClustering X k) (d : X → X → W)
    (hne : cl.centers.Nonempty) :
    ∑ x : X, cl.centers.inf' hne (fun c ↦ d c x) ≤ cl.cost d := by
  unfold cost
  exact Finset.sum_le_sum fun x _ ↦ Finset.inf'_le (fun c ↦ d c x) (cl.assign_mem x)

/-- Given any `k`-subset `C ⊆ X` (`k > 0`) and nonnegative `d` with `d c c = 0`, there is a
`KClustering` with center set `C` attaining the nearest-center cost `∑ x, min_{c ∈ C} d c x`. -/
theorem exists_of_centers {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (d : X → X → W) (hd0 : ∀ x, d x x = 0)
    (hd_nonneg : ∀ x y, 0 ≤ d x y) {C : Finset X} (hC : C.card = k) (hne : C.Nonempty) :
    ∃ cl : KClustering X k, cl.centers = C ∧
      cl.cost d = ∑ x : X, C.inf' hne (fun c ↦ d c x) := by
  classical
  have hex : ∀ x : X, ∃ c ∈ C, C.inf' hne (fun c ↦ d c x) = d c x := fun x ↦
    Finset.exists_mem_eq_inf' hne (fun c ↦ d c x)
  let assign : X → X := fun x ↦ if hx : x ∈ C then x else (hex x).choose
  refine ⟨⟨C, hC, assign, fun x ↦ ?_, fun c hc ↦ by simp [assign, hc]⟩, rfl, ?_⟩
  · dsimp only [assign]
    split_ifs with hx
    · exact hx
    · exact (hex x).choose_spec.1
  · unfold cost
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [assign]
    split_ifs with hx
    · rw [hd0 x]
      refine le_antisymm ?_ ?_
      · exact Finset.le_inf' hne _ fun c _ ↦ hd_nonneg c x
      · exact (Finset.inf'_le (fun c ↦ d c x) hx).trans_eq (hd0 x)
    · exact (hex x).choose_spec.2.symm

/-- Reassigning any arbitrary map `f : X → C` (not necessarily fixing `C`) to a `KClustering`
cannot increase the cost when `d x x = 0` and `d ≥ 0`. -/
theorem exists_le_of_arbitrary_assign {W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] (d : X → X → W) (hd0 : ∀ x, d x x = 0)
    (hd_nonneg : ∀ x y, 0 ≤ d x y) {C : Finset X} (hC : C.card = k)
    (f : X → X) (hf : ∀ x, f x ∈ C) :
    ∃ cl : KClustering X k, cl.centers = C ∧ cl.cost d ≤ ∑ x : X, d (f x) x := by
  let assign : X → X := fun x ↦ if x ∈ C then x else f x
  refine ⟨⟨C, hC, assign, fun x ↦ ?_, fun c hc ↦ by simp [assign, hc]⟩, rfl, ?_⟩
  · dsimp only [assign]
    split_ifs with hx
    · exact hx
    · exact hf x
  · unfold cost
    refine Finset.sum_le_sum fun x _ ↦ ?_
    dsimp only [assign]
    split_ifs with hx
    · rw [hd0 x]
      exact hd_nonneg (f x) x
    · exact le_rfl

end KClustering

/-- Existence of a `KClustering X k` holds whenever `1 ≤ k ≤ |X|`. -/
theorem nonempty_kClustering {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card X) : Nonempty (KClustering X k) := by
  obtain ⟨C, -, hCcard⟩ := Finset.exists_subset_card_eq (by simpa using hkn : k ≤ Finset.univ.card)
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (hCcard ▸ hk1)
  exact ⟨⟨C, hCcard, fun x ↦ if x ∈ C then x else c₀, fun x ↦ by split_ifs <;> assumption,
    fun c hc ↦ by simp [hc]⟩⟩

/-- Optimal `k`-median cost on a finite point set `X` with `ℕ`-valued distances (`main.tex:458`).
Returns `0` outside the valid range `1 ≤ k ≤ |X|`. -/
noncomputable def optKMedianNat {X : Type*} [Fintype X] [DecidableEq X]
    (d : X → X → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ cl : KClustering X k, True then
    Nat.find (⟨h.choose.cost d, h.choose, le_rfl⟩ :
      ∃ b : ℕ, ∃ cl : KClustering X k, cl.cost d ≤ b)
  else 0

/-- Every `k`-clustering has cost at least `optKMedianNat`. -/
theorem optKMedianNat_le {X : Type*} [Fintype X] [DecidableEq X]
    (d : X → X → ℕ) {k : ℕ} (cl : KClustering X k) :
    optKMedianNat d k ≤ cl.cost d := by
  classical
  have h : ∃ cl : KClustering X k, True := ⟨cl, trivial⟩
  rw [optKMedianNat, dite_eq_left h]
  exact Nat.find_min' _ ⟨cl, le_rfl⟩

/-- When `1 ≤ k ≤ |X|`, some `k`-clustering attains `optKMedianNat`. -/
theorem exists_kClustering_optKMedianNat {X : Type*} [Fintype X] [DecidableEq X]
    (d : X → X → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card X) :
    ∃ cl : KClustering X k, cl.cost d = optKMedianNat d k := by
  classical
  obtain ⟨cl₀⟩ := nonempty_kClustering (X := X) hk1 hkn
  have h : ∃ cl : KClustering X k, True := ⟨cl₀, trivial⟩
  rw [optKMedianNat, dite_eq_left h]
  generalize_proofs hspec
  obtain ⟨cl, hle⟩ := Nat.find_spec hspec
  exact ⟨cl, le_antisymm hle (Nat.find_min' hspec ⟨cl, le_rfl⟩)⟩

/-- Optimal `k`-median cost is at most `b` iff some `k`-clustering has cost at most `b`. -/
theorem optKMedianNat_le_iff {X : Type*} [Fintype X] [DecidableEq X]
    (d : X → X → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card X) (b : ℕ) :
    optKMedianNat d k ≤ b ↔ ∃ cl : KClustering X k, cl.cost d ≤ b := by
  constructor
  · intro h
    obtain ⟨cl, hcl⟩ := exists_kClustering_optKMedianNat d hk1 hkn
    exact ⟨cl, hcl.le.trans h⟩
  · rintro ⟨cl, hcl⟩
    exact (optKMedianNat_le d cl).trans hcl

/-- A facility-location `k`-clustering of clients `X` using at most `k` centers from `F`
(`main.tex:491-494`). -/
@[ext]
structure FacilityClustering (X F : Type*) [Fintype X] [DecidableEq F] (k : ℕ) where
  /-- The chosen subset of at most `k` facilities. -/
  centers : Finset F
  /-- At most `k` facilities are opened. -/
  card_centers_le : centers.card ≤ k
  /-- Assignment of each client to an opened facility. -/
  assign : X → F
  /-- Every client is assigned to an opened facility. -/
  assign_mem : ∀ x : X, assign x ∈ centers

namespace FacilityClustering

variable {X F : Type*} [Fintype X] [DecidableEq F] {k : ℕ}

/-- The cluster of clients assigned to facility `f`. -/
@[expose] def cluster (cl : FacilityClustering X F k) (f : F) : Finset X :=
  Finset.univ.filter fun x ↦ cl.assign x = f

/-- The total connection cost `∑_{x ∈ X} d(x, assign(x))` (`main.tex:494`). -/
@[expose] def cost {W : Type*} [AddCommMonoid W] (cl : FacilityClustering X F k)
    (d : X → F → W) : W :=
  ∑ x : X, d x (cl.assign x)

/-- Pointwise-sum formula for `FacilityClustering.cost`. -/
theorem cost_eq_sum {W : Type*} [AddCommMonoid W] (cl : FacilityClustering X F k)
    (d : X → F → W) : cl.cost d = ∑ x : X, d x (cl.assign x) :=
  rfl

/-- Partition-sum identity for facility clustering cost. -/
theorem cost_eq_sum_clusters {W : Type*} [AddCommMonoid W]
    (cl : FacilityClustering X F k) (d : X → F → W) :
    cl.cost d = ∑ f ∈ cl.centers, ∑ x ∈ cl.cluster f, d x f := by
  classical
  have hdisj : (cl.centers : Set F).PairwiseDisjoint cl.cluster := by
    intro f₁ _ f₂ _ hne
    change Disjoint (cl.cluster f₁) (cl.cluster f₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [cluster, mem_filter, mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hcov : cl.centers.biUnion cl.cluster = Finset.univ := by
    ext x
    simp only [mem_biUnion, cluster, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨cl.assign x, cl.assign_mem x, rfl⟩
  unfold cost
  have hpart : ∑ x : X, d x (cl.assign x) =
      ∑ x ∈ cl.centers.biUnion cl.cluster, d x (cl.assign x) := by rw [hcov]
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [cluster, mem_filter, mem_univ, true_and] at hx
  rw [hx]

end FacilityClustering

/-! ### Distance Matrix Helpers & Metric Predicates -/

/-- Entry `(i, j)` of a matrix stored as a list of rows (missing entries default to `0`). -/
@[expose] def matDist (D : List (List ℕ)) (i j : ℕ) : ℕ :=
  (D.getD i []).getD j 0

/-- Safe-lookup equation for `matDist`. -/
theorem matDist_eq_getD (D : List (List ℕ)) (i j : ℕ) :
    matDist D i j = (D.getD i []).getD j 0 :=
  rfl

/-- Squared distance entry `(matDist D i j)^2` for `k`-means (`main.tex:459`). -/
@[expose] def sqDist (D : List (List ℕ)) (i j : ℕ) : ℕ :=
  matDist D i j * matDist D i j

/-- Multiplicative formula for `sqDist`. -/
theorem sqDist_eq_mul (D : List (List ℕ)) (i j : ℕ) :
    sqDist D i j = matDist D i j * matDist D i j :=
  rfl

/-- A distance matrix `D` is valid if it is square, zero on the diagonal, and symmetric. -/
def IsValidDist (D : List (List ℕ)) : Prop :=
  (∀ row ∈ D, row.length = D.length) ∧
    (∀ i < D.length, matDist D i i = 0) ∧
    (∀ i < D.length, ∀ j < D.length, matDist D i j = matDist D j i)

/-- A distance matrix `D` defines a finite metric space on `Fin D.length`: valid, strictly
positive off the diagonal, and satisfying the triangle inequality (`main.tex:456, 492`). -/
def IsMetricDist (D : List (List ℕ)) : Prop :=
  IsValidDist D ∧
    (∀ i < D.length, ∀ j < D.length, i ≠ j → 0 < matDist D i j) ∧
    (∀ i < D.length, ∀ j < D.length, ∀ l < D.length,
      matDist D i l ≤ matDist D i j + matDist D j l)

/-- Characterization of `IsValidDist`. -/
theorem isValidDist_iff {D : List (List ℕ)} :
    IsValidDist D ↔
      (∀ row ∈ D, row.length = D.length) ∧
        (∀ i < D.length, matDist D i i = 0) ∧
        (∀ i < D.length, ∀ j < D.length, matDist D i j = matDist D j i) :=
  Iff.rfl

/-- Characterization of `IsMetricDist`. -/
theorem isMetricDist_iff {D : List (List ℕ)} :
    IsMetricDist D ↔
      IsValidDist D ∧
        (∀ i < D.length, ∀ j < D.length, i ≠ j → 0 < matDist D i j) ∧
        (∀ i < D.length, ∀ j < D.length, ∀ l < D.length,
          matDist D i l ≤ matDist D i j + matDist D j l) :=
  Iff.rfl

/-- `IsMetricDist` implies `IsValidDist`. -/
theorem IsMetricDist.isValidDist {D : List (List ℕ)} (h : IsMetricDist D) : IsValidDist D :=
  h.1

/-- Boolean validity check for a distance matrix. -/
@[expose] def isValidDistBool (D : List (List ℕ)) : Bool :=
  let n := D.length
  D.all (fun row ↦ decide (row.length = n)) &&
    (List.range n).all (fun i ↦ decide (matDist D i i = 0)) &&
    (List.range n).all (fun i ↦ (List.range n).all (fun j ↦ decide (matDist D i j = matDist D j i)))

/-- `isValidDistBool` decides `IsValidDist`. -/
theorem isValidDistBool_eq_true_iff (D : List (List ℕ)) :
    isValidDistBool D = true ↔ IsValidDist D := by
  simp only [isValidDistBool, IsValidDist, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc]

/-- Boolean positivity check off the diagonal. -/
@[expose] def isPosOffDiagBool (D : List (List ℕ)) : Bool :=
  (List.range D.length).all fun i ↦ (List.range D.length).all fun j ↦
    decide (i = j) || decide (0 < matDist D i j)

/-- Boolean triangle-inequality check for a distance matrix. -/
@[expose] def isTriangleBool (D : List (List ℕ)) : Bool :=
  (List.range D.length).all fun i ↦ (List.range D.length).all fun j ↦
    (List.range D.length).all fun l ↦
      decide (matDist D i l ≤ matDist D i j + matDist D j l)

/-- Boolean metric check for a distance matrix. -/
@[expose] def isMetricDistBool (D : List (List ℕ)) : Bool :=
  isValidDistBool D && isPosOffDiagBool D && isTriangleBool D

/-- `isMetricDistBool` decides `IsMetricDist`. -/
theorem isMetricDistBool_eq_true_iff (D : List (List ℕ)) :
    isMetricDistBool D = true ↔ IsMetricDist D := by
  simp only [isMetricDistBool, isPosOffDiagBool, isTriangleBool, IsMetricDist, Bool.and_eq_true,
    Bool.or_eq_true, isValidDistBool_eq_true_iff, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hval, hpos, htri⟩
    exact ⟨hval, fun i hi j hj hne ↦ (hpos i hi j hj).resolve_left hne, htri⟩
  · rintro ⟨hval, hpos, htri⟩
    refine ⟨hval, fun i hi j hj ↦ ?_, htri⟩
    by_cases h : i = j
    · exact Or.inl h
    · exact Or.inr (hpos i hi j hj h)

/-- Matrix lookup `matDist` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_matDist :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ matDist p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encNat := by
  unfold matDist
  fun_prop

/-- `isValidDistBool` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_isValidDistBool :
    ComputableInPolyTime isValidDistBool (encList (encList encNat)) encBool := by
  unfold isValidDistBool matDist
  fun_prop

/-- `isPosOffDiagBool` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_isPosOffDiagBool :
    ComputableInPolyTime isPosOffDiagBool (encList (encList encNat)) encBool := by
  unfold isPosOffDiagBool matDist
  fun_prop

private theorem computableInPolyTime_triangleCheck :
    ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦
        decide (matDist q.1.1.1 q.1.1.2 q.2 ≤
          matDist q.1.1.1 q.1.1.2 q.1.2 + matDist q.1.1.1 q.1.2 q.2))
      (encPair (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary)
      encBool := by
  have h1 : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦ matDist q.1.1.1 q.1.1.2 q.2)
      (encPair (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary)
      encNat :=
    computableInPolyTime_matDist.comp
      (show ComputableInPolyTime
          (fun q : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦ ((q.1.1.1, q.1.1.2), q.2))
          (encPair (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary)
          (encPair (encPair (encList (encList encNat)) encUnary) encUnary) by fun_prop)
  have h2 : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦ matDist q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary)
      encNat :=
    computableInPolyTime_matDist.comp
      (show ComputableInPolyTime
          (fun q : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦ ((q.1.1.1, q.1.1.2), q.1.2))
          (encPair (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary)
          (encPair (encPair (encList (encList encNat)) encUnary) encUnary) by fun_prop)
  have h3 : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦ matDist q.1.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary)
      encNat :=
    computableInPolyTime_matDist.comp
      (show ComputableInPolyTime
          (fun q : ((List (List ℕ) × ℕ) × ℕ) × ℕ ↦ ((q.1.1.1, q.1.2), q.2))
          (encPair (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encUnary)
          (encPair (encPair (encList (encList encNat)) encUnary) encUnary) by fun_prop)
  exact ComputableInPolyTime.binary_le' h1 (ComputableInPolyTime.binary_add' h2 h3)

private theorem computableInPolyTime_triangleInner :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ ↦
        (List.range p.1.1.length).all fun l ↦
          decide (matDist p.1.1 p.1.2 l ≤ matDist p.1.1 p.1.2 p.2 + matDist p.1.1 p.2 l))
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encBool :=
  ComputableInPolyTime.allWithInput (by fun_prop) computableInPolyTime_triangleCheck

/-- `isTriangleBool` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_isTriangleBool :
    ComputableInPolyTime isTriangleBool (encList (encList encNat)) encBool := by
  have hmid : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ ↦
        (List.range p.1.length).all fun j ↦
          (List.range p.1.length).all fun l ↦
            decide (matDist p.1 p.2 l ≤ matDist p.1 p.2 j + matDist p.1 j l))
      (encPair (encList (encList encNat)) encUnary) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) computableInPolyTime_triangleInner
  exact ComputableInPolyTime.allWithInput (by fun_prop) hmid

/-- `isMetricDistBool` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_isMetricDistBool :
    ComputableInPolyTime isMetricDistBool (encList (encList encNat)) encBool := by
  unfold isMetricDistBool
  fun_prop

/-! ### Encoded Problem Instances -/

/-- An instance of `$k$-median` / `$k$-means` (`main.tex:455-460`): a distance matrix `dist` on
`n = dist.length` points, a center count `k`, and a cost budget `bound`. -/
@[ext]
structure KMedianInstance where
  /-- Pairwise distance matrix of size `n × n`. -/
  dist : List (List ℕ)
  /-- Number of clusters `k`. -/
  k : ℕ
  /-- Target upper bound on clustering cost (for decision formulations). -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `KMedianInstance`. -/
enc_structure encKMedian : KMedianInstance where
  dist : (encList (encList encNat)),
  k : encNat,
  bound : encNat

/-- Number of points `n = x.dist.length` in a `KMedianInstance`. -/
@[expose] def KMedianInstance.numPoints (x : KMedianInstance) : ℕ :=
  x.dist.length

/-- Point-count equation for `KMedianInstance.numPoints`. -/
theorem KMedianInstance.numPoints_eq (x : KMedianInstance) : x.numPoints = x.dist.length :=
  rfl

/-- Decision problem `$k$-median` on symmetric nonnegative distance matrices with zero diagonal
(`main.tex:455-458, 441`). -/
def KMedian : Set KMedianInstance :=
  {x | IsValidDist x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
    ∃ cl : KClustering (Fin x.dist.length) x.k,
      cl.cost (fun i j ↦ matDist x.dist i j) ≤ x.bound}

/-- Membership characterization for `KMedian`. -/
theorem mem_kMedian_iff {x : KMedianInstance} :
    x ∈ KMedian ↔ IsValidDist x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
      ∃ cl : KClustering (Fin x.dist.length) x.k,
        cl.cost (fun i j ↦ matDist x.dist i j) ≤ x.bound :=
  Iff.rfl

/-- Decision problem `$k$-median` restricted to finite metric spaces (`main.tex:455-458`). -/
def MetricKMedian : Set KMedianInstance :=
  {x | IsMetricDist x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
    ∃ cl : KClustering (Fin x.dist.length) x.k,
      cl.cost (fun i j ↦ matDist x.dist i j) ≤ x.bound}

/-- Membership characterization for `MetricKMedian`. -/
theorem mem_metricKMedian_iff {x : KMedianInstance} :
    x ∈ MetricKMedian ↔ IsMetricDist x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
      ∃ cl : KClustering (Fin x.dist.length) x.k,
        cl.cost (fun i j ↦ matDist x.dist i j) ≤ x.bound :=
  Iff.rfl

/-- Decision problem `$k$-means` on symmetric nonnegative distance matrices (`main.tex:459`). -/
def KMeans : Set KMedianInstance :=
  {x | IsValidDist x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
    ∃ cl : KClustering (Fin x.dist.length) x.k,
      cl.cost (fun i j ↦ sqDist x.dist i j) ≤ x.bound}

/-- Membership characterization for `KMeans`. -/
theorem mem_kMeans_iff {x : KMedianInstance} :
    x ∈ KMeans ↔ IsValidDist x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
      ∃ cl : KClustering (Fin x.dist.length) x.k,
        cl.cost (fun i j ↦ sqDist x.dist i j) ≤ x.bound :=
  Iff.rfl

/-- Decision problem `$k$-means` restricted to finite metric spaces (`main.tex:459`). -/
def MetricKMeans : Set KMedianInstance :=
  {x | IsMetricDist x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
    ∃ cl : KClustering (Fin x.dist.length) x.k,
      cl.cost (fun i j ↦ sqDist x.dist i j) ≤ x.bound}

/-- Membership characterization for `MetricKMeans`. -/
theorem mem_metricKMeans_iff {x : KMedianInstance} :
    x ∈ MetricKMeans ↔ IsMetricDist x.dist ∧ 1 ≤ x.k ∧ x.k ≤ x.dist.length ∧
      ∃ cl : KClustering (Fin x.dist.length) x.k,
        cl.cost (fun i j ↦ sqDist x.dist i j) ≤ x.bound :=
  Iff.rfl

/-- Metric `$k$-median` is the restriction of `$k$-median` to metric distance matrices. -/
theorem metricKMedian_eq_inter :
    MetricKMedian = {x : KMedianInstance | isMetricDistBool x.dist = true} ∩ KMedian := by
  ext x
  simp only [MetricKMedian, KMedian, Set.mem_inter_iff, Set.mem_ofPred_eq,
    isMetricDistBool_eq_true_iff]
  exact ⟨fun ⟨hm, h⟩ ↦ ⟨hm, hm.isValidDist, h⟩, fun ⟨hm, _, h⟩ ↦ ⟨hm, h⟩⟩

/-- Metric `$k$-means` is the restriction of `$k$-means` to metric distance matrices. -/
theorem metricKMeans_eq_inter :
    MetricKMeans = {x : KMedianInstance | isMetricDistBool x.dist = true} ∩ KMeans := by
  ext x
  simp only [MetricKMeans, KMeans, Set.mem_inter_iff, Set.mem_ofPred_eq,
    isMetricDistBool_eq_true_iff]
  exact ⟨fun ⟨hm, h⟩ ↦ ⟨hm, hm.isValidDist, h⟩, fun ⟨hm, _, h⟩ ↦ ⟨hm, h⟩⟩

/-- An instance of `$k$-median Facility Location` (`main.tex:491-494`): `numClients` clients
(`0 .. n - 1`), `numFacilities` facilities (`n .. n + m - 1`), a distance matrix `dist` on the
joint space `X ∪ F` of size `n + m`, a center limit `k`, and a cost budget `bound`. -/
@[ext]
structure KMedianFacilityInstance where
  /-- Number of clients `n = |X|`. -/
  numClients : ℕ
  /-- Number of candidate facilities `m = |F|`. -/
  numFacilities : ℕ
  /-- Distance matrix on `X ∪ F` of size `(n + m) × (n + m)`. -/
  dist : List (List ℕ)
  /-- Maximum number of facilities `k` that may be opened. -/
  k : ℕ
  /-- Target upper bound on clustering cost. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `KMedianFacilityInstance`. -/
enc_structure encKMedianFacility : KMedianFacilityInstance where
  numClients : encNat,
  numFacilities : encNat,
  dist : (encList (encList encNat)),
  k : encNat,
  bound : encNat

/-- Distance from client `i : Fin x.numClients` to facility `j : Fin x.numFacilities`. -/
@[expose] def KMedianFacilityInstance.clientFacDist (x : KMedianFacilityInstance)
    (i : Fin x.numClients) (j : Fin x.numFacilities) : ℕ :=
  matDist x.dist i.1 (x.numClients + j.1)

/-- Maximum distance entry in a matrix `D`. -/
@[expose] def maxMatDist (D : List (List ℕ)) : ℕ :=
  D.foldl (fun acc row ↦ max acc (row.foldl max 0)) 0

/-- `maxMatDist` vanishes on the empty matrix. -/
theorem maxMatDist_nil : maxMatDist [] = 0 :=
  rfl

/-- Either `maxMatDist D = 0` or it is attained at some entry of some row of `D`. -/
theorem maxMatDist_eq_zero_or_mem (D : List (List ℕ)) :
    maxMatDist D = 0 ∨ ∃ row ∈ D, maxMatDist D ∈ row := by
  have hfold_mem : ∀ (l : List ℕ) (a : ℕ), l.foldl max a = a ∨ l.foldl max a ∈ l := by
    intro l; induction l with
    | nil => intro _; exact Or.inl rfl
    | cons v vs ih =>
      intro a; simp only [List.foldl_cons]
      rcases ih (max a v) with h | h
      · rw [h]; rcases max_cases a v with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · rw [hm]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
  have houter : ∀ (M : List (List ℕ)) (a : ℕ),
      M.foldl (fun acc row ↦ max acc (row.foldl max 0)) a = a ∨
        ∃ row ∈ M, M.foldl (fun acc row ↦ max acc (row.foldl max 0)) a = row.foldl max 0 := by
    intro M; induction M with
    | nil => intro _; exact Or.inl rfl
    | cons r rs ih =>
      intro a; simp only [List.foldl_cons]
      rcases ih (max a (r.foldl max 0)) with h | ⟨row, hrow, heq⟩
      · rw [h]; rcases max_cases a (r.foldl max 0) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨r, List.mem_cons_self, hm⟩
      · exact Or.inr ⟨row, List.mem_cons_of_mem _ hrow, heq⟩
  unfold maxMatDist
  rcases houter D 0 with h0 | ⟨row, hrow, heq⟩
  · exact Or.inl h0
  · rw [heq]
    rcases hfold_mem row 0 with h0 | hv
    · exact Or.inl h0
    · exact Or.inr ⟨row, hrow, hv⟩

private theorem le_foldl_max {α : Type} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ l.foldl (fun acc x ↦ max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a (f x)).trans (ih (max a (f x)))

private theorem mem_le_foldl_max {α : Type} (f : α → ℕ) (l : List α) (a : ℕ) {x : α}
    (hx : x ∈ l) : f x ≤ l.foldl (fun acc y ↦ max acc (f y)) a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right a (f x)).trans (le_foldl_max f ys (max a (f x)))
    · exact ih (max a (f y)) hx

/-- Every entry `matDist D i j` is at most `maxMatDist D`. -/
theorem matDist_le_maxMatDist (D : List (List ℕ)) (i j : ℕ) :
    matDist D i j ≤ maxMatDist D := by
  unfold matDist maxMatDist
  by_cases hi : i < D.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hj : j < D[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      have h1 : D[i][j] ≤ D[i].foldl max 0 :=
        mem_le_foldl_max id D[i] 0 (List.getElem_mem hj)
      have h2 : D[i].foldl max 0 ≤ D.foldl (fun acc row ↦ max acc (row.foldl max 0)) 0 :=
        mem_le_foldl_max (fun row ↦ row.foldl max 0) D 0 (List.getElem_mem hi)
      exact h1.trans h2
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
      exact Nat.zero_le _
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), List.getD_nil]
    exact Nat.zero_le _

/-- Decision problem `$k$-median Facility Location` on general nonnegative integer distances
(`main.tex:491-494, 1081, 1101`). -/
def KMedianFacility : Set KMedianFacilityInstance :=
  {x | x.dist.length = x.numClients + x.numFacilities ∧ 1 ≤ x.k ∧
    ∃ cl : FacilityClustering (Fin x.numClients) (Fin x.numFacilities) x.k,
      cl.cost x.clientFacDist ≤ x.bound}

/-- Membership characterization for `KMedianFacility`. -/
theorem mem_kMedianFacility_iff {x : KMedianFacilityInstance} :
    x ∈ KMedianFacility ↔ x.dist.length = x.numClients + x.numFacilities ∧ 1 ≤ x.k ∧
      ∃ cl : FacilityClustering (Fin x.numClients) (Fin x.numFacilities) x.k,
        cl.cost x.clientFacDist ≤ x.bound :=
  Iff.rfl

/-- Decision problem `$k$-median Facility Location` on finite metric spaces `(X ∪ F, d)`
(`main.tex:491-494, 898`). -/
def MetricKMedianFacility : Set KMedianFacilityInstance :=
  {x | IsMetricDist x.dist ∧ x.dist.length = x.numClients + x.numFacilities ∧ 1 ≤ x.k ∧
    ∃ cl : FacilityClustering (Fin x.numClients) (Fin x.numFacilities) x.k,
      cl.cost x.clientFacDist ≤ x.bound}

/-- Membership characterization for `MetricKMedianFacility`. -/
theorem mem_metricKMedianFacility_iff {x : KMedianFacilityInstance} :
    x ∈ MetricKMedianFacility ↔
      IsMetricDist x.dist ∧ x.dist.length = x.numClients + x.numFacilities ∧ 1 ≤ x.k ∧
      ∃ cl : FacilityClustering (Fin x.numClients) (Fin x.numFacilities) x.k,
        cl.cost x.clientFacDist ≤ x.bound :=
  Iff.rfl

/-- Decision problem `$k$-means Facility Location` on finite metric spaces (`main.tex:495, 973`). -/
def MetricKMeansFacility : Set KMedianFacilityInstance :=
  {x | IsMetricDist x.dist ∧ x.dist.length = x.numClients + x.numFacilities ∧ 1 ≤ x.k ∧
    ∃ cl : FacilityClustering (Fin x.numClients) (Fin x.numFacilities) x.k,
      cl.cost (fun i j ↦ x.clientFacDist i j * x.clientFacDist i j) ≤ x.bound}

/-- Membership characterization for `MetricKMeansFacility`. -/
theorem mem_metricKMeansFacility_iff {x : KMedianFacilityInstance} :
    x ∈ MetricKMeansFacility ↔
      IsMetricDist x.dist ∧ x.dist.length = x.numClients + x.numFacilities ∧ 1 ≤ x.k ∧
      ∃ cl : FacilityClustering (Fin x.numClients) (Fin x.numFacilities) x.k,
        cl.cost (fun i j ↦ x.clientFacDist i j * x.clientFacDist i j) ≤ x.bound :=
  Iff.rfl

/-! ### Elementary Binomial Tail Bound for `n / 3` (`main.tex:621`) -/

/-- Exact natural-number cube bound `S^3 * 4^n ≤ 27^n` for `S = ∑_{i=0}^{⌊n/3⌋} C(n, i)`. -/
theorem sum_choose_cube_mul_four_pow_le (n : ℕ) :
    (∑ i ∈ Finset.range (n / 3 + 1), n.choose i) ^ 3 * 4 ^ n ≤ 27 ^ n := by
  have hbinom : ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ (n - i) = 3 ^ n := by
    have h := add_pow (1 : ℕ) 2 n
    rw [show (1 : ℕ) + 2 = 3 by decide] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hsub : Finset.range (n / 3 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  have hpart : ∑ i ∈ Finset.range (n / 3 + 1), n.choose i * 2 ^ (n - i) ≤ 3 ^ n := by
    rw [← hbinom]
    exact Finset.sum_le_sum_of_subset hsub
  have hmin :
      (∑ i ∈ Finset.range (n / 3 + 1), n.choose i) * 2 ^ (n - n / 3) ≤
        ∑ i ∈ Finset.range (n / 3 + 1), n.choose i * 2 ^ (n - i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
    have hi_le : i ≤ n / 3 := by have := Finset.mem_range.mp hi; omega
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hle3 : (∑ i ∈ Finset.range (n / 3 + 1), n.choose i) * 2 ^ (n - n / 3) ≤ 3 ^ n :=
    hmin.trans hpart
  have hcube := Nat.pow_le_pow_left hle3 3
  rw [mul_pow, ← pow_mul, ← pow_mul, show n * 3 = 3 * n by ring, pow_mul 3 3 n,
    show (3 : ℕ) ^ 3 = 27 by decide] at hcube
  have h4le : 4 ^ n ≤ 2 ^ ((n - n / 3) * 3) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_left _ h4le).trans hcube

/-- **Binomial tail bound (`main.tex:621`)**: the number of subsets of an `n`-element set of size
at most `⌊n / 3⌋` is at most `(1.89)^n`. Proved from `sum_choose_cube_mul_four_pow_le` and
`27 < 4 * (1.89)^3`. -/
theorem sum_choose_le_189_pow (n : ℕ) :
    (∑ i ∈ Finset.range (n / 3 + 1), (n.choose i : ℝ)) ≤ (1.89 : ℝ) ^ n := by
  set S : ℝ := ∑ i ∈ Finset.range (n / 3 + 1), (n.choose i : ℝ)
  have hnat : S ^ 3 * (4 : ℝ) ^ n ≤ (27 : ℝ) ^ n := by
    have h := sum_choose_cube_mul_four_pow_le n
    have hcast : ((∑ i ∈ Finset.range (n / 3 + 1), n.choose i : ℕ) : ℝ) = S := by
      simp only [S, Nat.cast_sum]
    rw [← hcast]
    exact_mod_cast h
  have hstep : (27 : ℝ) ^ n ≤ ((1.89 : ℝ) ^ n) ^ 3 * (4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm n 3, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (27 : ℝ) ≤ (1.89 : ℝ) ^ 3 * 4) n
  have hcube : S ^ 3 ≤ ((1.89 : ℝ) ^ n) ^ 3 :=
    le_of_mul_le_mul_right (hnat.trans hstep) (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)
  by_contra hlt
  push Not at hlt
  have : ((1.89 : ℝ) ^ n) ^ 3 < S ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  linarith

end Papers.arxiv_2208_06847
