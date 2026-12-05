module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric $1$-Median Selection and Local-to-Global Approximation Bounds

Formalization under standard Lean axioms of the metric $1$-median objective, exact and
$\beta$-approximate $1$-medians on finite metric spaces and finite subsets, the folklore
$(n - 1)$-approximation bound, average subset distances, and the Section 2 local-to-global
approximation analysis from Ching-Lueh Chang, *Deterministic metric $1$-median selection with very
few queries* (`arXiv:2201.01436`).

## Main definitions

* `Papers.arxiv_2201_01436.medianCost`, `Papers.arxiv_2201_01436.subsetMedianCost`,
  `Papers.arxiv_2201_01436.minMedianCost`: global and subset $1$-median objectives and optimal
  $1$-median cost on finite metric spaces.
* `Papers.arxiv_2201_01436.IsOneMedian`, `Papers.arxiv_2201_01436.oneMedian`,
  `Papers.arxiv_2201_01436.IsSubsetOneMedian`, `Papers.arxiv_2201_01436.subsetOneMedian`: exact
  $1$-medians and chosen minimizers on $M$ and on $(S, d|_{S \times S})$.
* `Papers.arxiv_2201_01436.IsApproxOneMedian`,
  `Papers.arxiv_2201_01436.IsSubsetApproxOneMedian`: $\beta$-approximate $1$-medians on $M$ and
  on $(S, d|_{S \times S})$.
* `Papers.arxiv_2201_01436.avgSubsetDist`: average pairwise subset distance
  $\bar{r}_S = |S|^{-2} \sum_{u, v \in S} d(u, v)$.

## Main results

* `Papers.arxiv_2201_01436.isApproxOneMedian_card_sub_one`: folklore $(n - 1)$-approximation for
  $|M| \ge 2$ (`median_lower_bound_few_queries.tex:327`).
* `Papers.arxiv_2201_01436.half_card_mul_avgSubsetDist_le_subsetMedianCost`,
  `Papers.arxiv_2201_01436.half_card_mul_avgSubsetDist_le_subsetMedianCost_oneMedian`: Lemma 1
  (, lines 594–596).
* `Papers.arxiv_2201_01436.IsSubsetOneMedian.subsetMedianCost_le_card_mul_avgSubsetDist`,
  `Papers.arxiv_2201_01436.subsetMedianCost_subsetOneMedian_le_card_mul_avgSubsetDist`: Lemma 2
  (, lines 613–617).
* `Papers.arxiv_2201_01436.medianCost_le_card_mul_dist_add_medianCost`: Eq. (1)
  (, lines 642–649).
* `Papers.arxiv_2201_01436.isApproxOneMedian_of_dist_le_two_mul_avgSubsetDist`: Lemma 3
  (, lines 653–662).
* `Papers.arxiv_2201_01436.isApproxOneMedian_of_two_mul_avgSubsetDist_lt_dist`: Lemma 4
  (, lines 687–696).
* `Papers.arxiv_2201_01436.IsSubsetApproxOneMedian.isApproxOneMedian`,
  `Papers.arxiv_2201_01436.isApproxOneMedian_of_subtype`,
  `Papers.arxiv_2201_01436.exists_const_local_to_global_approx`: Lemma 5
  (, lines 746–751).
-/

public section

open scoped Finset BigOperators

namespace Papers.arxiv_2201_01436

/-! ### Total distance objective on a finite metric space -/

/-- The $1$-median objective cost $\sum_{y \in M} d(x, y)$ of a point $x$ in a finite metric
space $M$. -/
noncomputable def medianCost {M : Type*} [MetricSpace M] [Fintype M] (x : M) : ℝ :=
  ∑ y : M, dist x y

/-- Sum formula for `medianCost x` over all points of `M`. -/
theorem medianCost_eq_sum {M : Type*} [MetricSpace M] [Fintype M] (x : M) :
    medianCost x = ∑ y : M, dist x y := by
  rfl

/-- The $1$-median objective cost of any point is nonnegative. -/
theorem medianCost_nonneg {M : Type*} [MetricSpace M] [Fintype M] (x : M) :
    0 ≤ medianCost x :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- In a subsingleton metric space, every point has zero $1$-median cost. -/
@[simp]
theorem medianCost_eq_zero_of_subsingleton {M : Type*} [MetricSpace M] [Fintype M]
    [Subsingleton M] (x : M) : medianCost x = 0 :=
  Finset.sum_eq_zero fun y _ ↦ by rw [Subsingleton.elim x y, dist_self]

/-- In a finite metric space with at least two distinct points, every point has strictly positive
$1$-median cost. -/
theorem medianCost_pos {M : Type*} [MetricSpace M] [Fintype M] [Nontrivial M] (x : M) :
    0 < medianCost x := by
  obtain ⟨y, hy⟩ := exists_ne x
  have hxy : 0 < dist x y := dist_pos.mpr hy.symm
  have hle : dist x y ≤ medianCost x :=
    Finset.single_le_sum (f := fun z ↦ dist x z) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ y)
  linarith

/-- Isometric equivalences preserve $1$-median objective cost. -/
@[simp]
theorem medianCost_isometryEquiv {M N : Type*}
    [MetricSpace M] [Fintype M] [MetricSpace N] [Fintype N]
    (e : M ≃ᵢ N) (x : M) : medianCost (e x) = medianCost x := by
  rw [medianCost_eq_sum, medianCost_eq_sum, ← e.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun y _ ↦ e.dist_eq x y

/-- Pulling back a metric along an equivalence preserves `medianCost`. -/
theorem medianCost_induced_equiv {α N : Type*} [Fintype α] [Fintype N]
    (e : α ≃ N) (m : MetricSpace N) (p : α) :
    @medianCost α (MetricSpace.induced e e.injective m) _ p =
      @medianCost N m _ (e p) := by
  let _ : MetricSpace N := m
  let _ : MetricSpace α := MetricSpace.induced e e.injective m
  let iso : α ≃ᵢ N := { toEquiv := e, isometry_toFun := fun _ _ ↦ rfl }
  exact (medianCost_isometryEquiv iso p).symm

/-! ### Restricted $1$-median cost on finite subsets -/

/-- The restricted $1$-median cost $\sum_{y \in S} d(x, y)$ of $x \in M$ with respect to a finite
subset $S \subseteq M$. -/
noncomputable def subsetMedianCost {M : Type*} [MetricSpace M] (S : Finset M) (x : M) : ℝ :=
  ∑ y ∈ S, dist x y

/-- Sum formula for `subsetMedianCost S x` over `y ∈ S`. -/
theorem subsetMedianCost_eq_sum {M : Type*} [MetricSpace M] (S : Finset M) (x : M) :
    subsetMedianCost S x = ∑ y ∈ S, dist x y := by
  rfl

/-- Restricted $1$-median cost to the empty set is `0`. -/
@[simp]
theorem subsetMedianCost_empty {M : Type*} [MetricSpace M] (x : M) :
    subsetMedianCost ∅ x = 0 :=
  Finset.sum_empty

/-- Restricted $1$-median cost to a singleton `{y}` is `dist x y`. -/
@[simp]
theorem subsetMedianCost_singleton {M : Type*} [MetricSpace M] (y x : M) :
    subsetMedianCost {y} x = dist x y :=
  Finset.sum_singleton _ _

/-- Restricted $1$-median cost to `Finset.univ` equals `medianCost x`. -/
@[simp]
theorem subsetMedianCost_univ {M : Type*} [MetricSpace M] [Fintype M] (x : M) :
    subsetMedianCost Finset.univ x = medianCost x := by
  rfl

/-- The restricted $1$-median cost to any finite subset is nonnegative. -/
theorem subsetMedianCost_nonneg {M : Type*} [MetricSpace M] (S : Finset M) (x : M) :
    0 ≤ subsetMedianCost S x :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Enlarging the target subset increases the restricted $1$-median cost. -/
@[gcongr]
theorem subsetMedianCost_mono {M : Type*} [MetricSpace M] {S₁ S₂ : Finset M}
    (h : S₁ ⊆ S₂) (x : M) :
    subsetMedianCost S₁ x ≤ subsetMedianCost S₂ x :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ dist_nonneg

/-- The restricted $1$-median cost to any subset is at most the global $1$-median cost. -/
theorem subsetMedianCost_le_medianCost {M : Type*} [MetricSpace M] [Fintype M]
    (S : Finset M) (x : M) :
    subsetMedianCost S x ≤ medianCost x :=
  subsetMedianCost_mono (Finset.subset_univ S) x

/-- For $x \in S$, the restricted $1$-median cost of $x$ to $S$ coincides with the global
$1$-median cost of $x$ in the induced finite metric space `{y // y ∈ S}`. -/
@[simp]
theorem subsetMedianCost_coe_eq_medianCost {M : Type*} [MetricSpace M]
    (S : Finset M) (x : {y // y ∈ S}) :
    subsetMedianCost S x.1 = medianCost x := by
  rw [subsetMedianCost_eq_sum, medianCost_eq_sum, Finset.univ_eq_attach]
  exact (Finset.sum_attach S fun y ↦ dist x.1 y).symm

/-- For an injection `emb : N ↪ M` with image `S = Finset.univ.map emb`, the restricted cost to `S`
equals the global cost in the pullback metric on `N`. -/
theorem subsetMedianCost_map_eq_medianCost {M N : Type*} [MetricSpace M] [Fintype N]
    (emb : N ↪ M) (p : N) :
    subsetMedianCost (Finset.univ.map emb) (emb p) =
      @medianCost N (MetricSpace.induced emb emb.injective inferInstance) _ p := by
  rw [subsetMedianCost_eq_sum, Finset.sum_map]
  rfl

/-! ### Optimal $1$-median cost and exact $1$-medians -/

/-- The minimum $1$-median objective cost $\min_{q \in M} \sum_{y \in M} d(q, y)$ of a nonempty
finite metric space $M$. -/
noncomputable def minMedianCost (M : Type*) [MetricSpace M] [Fintype M] [Nonempty M] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (medianCost (M := M))

/-- The minimum $1$-median cost is at most the $1$-median cost of any point. -/
theorem minMedianCost_le {M : Type*} [MetricSpace M] [Fintype M] [Nonempty M] (x : M) :
    minMedianCost M ≤ medianCost x :=
  Finset.inf'_le _ (Finset.mem_univ x)

/-- A real number bounds `minMedianCost M` from below iff it bounds every point's cost from
below. -/
theorem le_minMedianCost_iff {M : Type*} [MetricSpace M] [Fintype M] [Nonempty M] {c : ℝ} :
    c ≤ minMedianCost M ↔ ∀ x : M, c ≤ medianCost x := by
  simp [minMedianCost]

/-- Every nonempty finite metric space attains `minMedianCost M` at some point. -/
theorem exists_medianCost_eq_minMedianCost (M : Type*) [MetricSpace M] [Fintype M] [Nonempty M] :
    ∃ p : M, medianCost p = minMedianCost M := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (medianCost (M := M))
  exact ⟨p, hp.symm⟩

/-- The minimum $1$-median cost of a nonempty finite metric space is nonnegative. -/
theorem minMedianCost_nonneg (M : Type*) [MetricSpace M] [Fintype M] [Nonempty M] :
    0 ≤ minMedianCost M :=
  le_minMedianCost_iff.mpr medianCost_nonneg

/-- In a finite metric space with at least two distinct points, the minimum $1$-median cost is
strictly positive. -/
theorem minMedianCost_pos (M : Type*) [MetricSpace M] [Fintype M] [Nontrivial M] :
    0 < minMedianCost M := by
  obtain ⟨p, hp⟩ := exists_medianCost_eq_minMedianCost M
  linarith [medianCost_pos p]

/-- A point $p \in M$ is an exact $1$-median of $M$ if it minimizes `medianCost` over all points of
$M$. -/
def IsOneMedian {M : Type*} [MetricSpace M] [Fintype M] (p : M) : Prop :=
  ∀ q : M, medianCost p ≤ medianCost q

/-- Characterization of `IsOneMedian`. -/
theorem isOneMedian_iff {M : Type*} [MetricSpace M] [Fintype M] {p : M} :
    IsOneMedian p ↔ ∀ q : M, medianCost p ≤ medianCost q :=
  Iff.rfl

/-- In a nonempty finite metric space, $p$ is a $1$-median iff its cost equals `minMedianCost M`. -/
theorem isOneMedian_iff_medianCost_eq_minMedianCost {M : Type*} [MetricSpace M] [Fintype M]
    [Nonempty M] {p : M} :
    IsOneMedian p ↔ medianCost p = minMedianCost M := by
  rw [isOneMedian_iff, ← le_minMedianCost_iff]
  exact ⟨fun h ↦ le_antisymm h (minMedianCost_le p), fun h ↦ h.le⟩

/-- Every nonempty finite metric space admits an exact $1$-median. -/
theorem exists_isOneMedian (M : Type*) [MetricSpace M] [Fintype M] [Nonempty M] :
    ∃ p : M, IsOneMedian p := by
  obtain ⟨p, hp⟩ := exists_medianCost_eq_minMedianCost M
  exact ⟨p, isOneMedian_iff_medianCost_eq_minMedianCost.mpr hp⟩

/-- Canonical choice of an exact $1$-median $x^*$ of a nonempty finite metric space $M$
(`median_lower_bound_few_queries.tex:581`). -/
noncomputable def oneMedian (M : Type*) [MetricSpace M] [Fintype M] [Nonempty M] : M :=
  (exists_isOneMedian M).choose

/-- The chosen point `oneMedian M` is an exact $1$-median of $M$. -/
theorem oneMedian_isOneMedian (M : Type*) [MetricSpace M] [Fintype M] [Nonempty M] :
    IsOneMedian (oneMedian M) :=
  (exists_isOneMedian M).choose_spec

/-- The objective cost of `oneMedian M` equals `minMedianCost M`. -/
@[simp]
theorem medianCost_oneMedian (M : Type*) [MetricSpace M] [Fintype M] [Nonempty M] :
    medianCost (oneMedian M) = minMedianCost M :=
  isOneMedian_iff_medianCost_eq_minMedianCost.mp (oneMedian_isOneMedian M)

/-! ### Exact $1$-medians of finite subsets -/

/-- A point $p$ is an exact $1$-median of $(S, d|_{S \times S})$ if $p \in S$ and $p$ minimizes
`subsetMedianCost S` among all points of $S$. -/
def IsSubsetOneMedian {M : Type*} [MetricSpace M] (S : Finset M) (p : M) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, subsetMedianCost S p ≤ subsetMedianCost S q

/-- Characterization of `IsSubsetOneMedian`. -/
theorem isSubsetOneMedian_iff {M : Type*} [MetricSpace M] {S : Finset M} {p : M} :
    IsSubsetOneMedian S p ↔ p ∈ S ∧ ∀ q ∈ S, subsetMedianCost S p ≤ subsetMedianCost S q :=
  Iff.rfl

/-- Every nonempty finite subset $S \subseteq M$ admits an exact subset $1$-median. -/
theorem exists_isSubsetOneMedian {M : Type*} [MetricSpace M] {S : Finset M} (hS : S.Nonempty) :
    ∃ p, IsSubsetOneMedian S p :=
  S.exists_min_image (subsetMedianCost S) hS

/-- Canonical choice of an exact $1$-median $x^*_S$ of $(S, d|_{S \times S})$ for nonempty $S$
(`median_lower_bound_few_queries.tex:582`). -/
noncomputable def subsetOneMedian {M : Type*} [MetricSpace M] (S : Finset M) (hS : S.Nonempty) :
    M :=
  (exists_isSubsetOneMedian hS).choose

/-- `subsetOneMedian S hS` belongs to `S`. -/
@[simp]
theorem subsetOneMedian_mem {M : Type*} [MetricSpace M] {S : Finset M} (hS : S.Nonempty) :
    subsetOneMedian S hS ∈ S :=
  (exists_isSubsetOneMedian hS).choose_spec.1

/-- `subsetOneMedian S hS` is an exact subset $1$-median of $S$. -/
theorem subsetOneMedian_isSubsetOneMedian {M : Type*} [MetricSpace M] {S : Finset M}
    (hS : S.Nonempty) :
    IsSubsetOneMedian S (subsetOneMedian S hS) :=
  (exists_isSubsetOneMedian hS).choose_spec

/-- A point $p \in M$ is a subset $1$-median of $S$ iff $p \in S$ and `⟨p, hp⟩` is an exact
$1$-median of the subtype metric space `{x // x ∈ S}`. -/
theorem isSubsetOneMedian_iff_subtype {M : Type*} [MetricSpace M] {S : Finset M} {p : M} :
    IsSubsetOneMedian S p ↔ ∃ hp : p ∈ S, IsOneMedian (⟨p, hp⟩ : {x // x ∈ S}) := by
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, fun q ↦ ?_⟩
    simpa only [← subsetMedianCost_coe_eq_medianCost] using hmin q.1 q.2
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    simpa only [← subsetMedianCost_coe_eq_medianCost] using hmin ⟨q, hq⟩

/-! ### $\beta$-approximate $1$-medians and invariance -/

/-- A point $p \in M$ is a $\beta$-approximate $1$-median of $M$ if $\beta \ge 1$ and
$\sum_{y \in M} d(p, y) \le \beta \sum_{y \in M} d(q, y)$ for every $q \in M$
(`median_lower_bound_few_queries.tex:184-186`). -/
def IsApproxOneMedian {M : Type*} [MetricSpace M] [Fintype M] (β : ℝ) (p : M) : Prop :=
  1 ≤ β ∧ ∀ q : M, medianCost p ≤ β * medianCost q

/-- Characterization of `IsApproxOneMedian`. -/
theorem isApproxOneMedian_iff {M : Type*} [MetricSpace M] [Fintype M] {β : ℝ} {p : M} :
    IsApproxOneMedian β p ↔ 1 ≤ β ∧ ∀ q : M, medianCost p ≤ β * medianCost q :=
  Iff.rfl

/-- In a nonempty finite metric space, $p$ is a $\beta$-approximate $1$-median iff $\beta \ge 1$
and `medianCost p ≤ β * minMedianCost M`. -/
theorem isApproxOneMedian_iff_minMedianCost {M : Type*} [MetricSpace M] [Fintype M] [Nonempty M]
    {β : ℝ} {p : M} :
    IsApproxOneMedian β p ↔ 1 ≤ β ∧ medianCost p ≤ β * minMedianCost M := by
  constructor
  · rintro ⟨hβ, hp⟩
    exact ⟨hβ, by simpa only [medianCost_oneMedian] using hp (oneMedian M)⟩
  · rintro ⟨hβ, hp⟩
    exact ⟨hβ, fun q ↦ hp.trans (mul_le_mul_of_nonneg_left (minMedianCost_le q) (by linarith))⟩

/-- The approximation ratio `β` of a `β`-approximate $1$-median satisfies `1 ≤ β`. -/
theorem IsApproxOneMedian.one_le {M : Type*} [MetricSpace M] [Fintype M] {β : ℝ} {p : M}
    (h : IsApproxOneMedian β p) : 1 ≤ β :=
  h.1

/-- A `β`-approximate $1$-median has objective cost at most `β * medianCost q` for every `q`. -/
theorem IsApproxOneMedian.medianCost_le {M : Type*} [MetricSpace M] [Fintype M] {β : ℝ} {p : M}
    (h : IsApproxOneMedian β p) (q : M) : medianCost p ≤ β * medianCost q :=
  h.2 q

/-- Every exact $1$-median is a $1$-approximate $1$-median. -/
theorem IsOneMedian.isApproxOneMedian_one {M : Type*} [MetricSpace M] [Fintype M] {p : M}
    (hp : IsOneMedian p) : IsApproxOneMedian 1 p :=
  ⟨le_rfl, fun q ↦ by simpa only [one_mul] using hp q⟩

/-- Monotonicity of $\beta$-approximate $1$-medians in the approximation factor $\beta$. -/
theorem IsApproxOneMedian.mono {M : Type*} [MetricSpace M] [Fintype M] {β₁ β₂ : ℝ} {p : M}
    (h : IsApproxOneMedian β₁ p) (hβ : β₁ ≤ β₂) : IsApproxOneMedian β₂ p :=
  ⟨h.1.trans hβ, fun q ↦ (h.2 q).trans (mul_le_mul_of_nonneg_right hβ (medianCost_nonneg q))⟩

/-- Isometric equivalences preserve and reflect $\beta$-approximate $1$-medians. -/
theorem isApproxOneMedian_isometryEquiv_iff {M N : Type*}
    [MetricSpace M] [Fintype M] [MetricSpace N] [Fintype N]
    (e : M ≃ᵢ N) {β : ℝ} {p : M} :
    IsApproxOneMedian β (e p) ↔ IsApproxOneMedian β p := by
  constructor
  · rintro ⟨hβ, hp⟩
    exact ⟨hβ, fun q ↦ by simpa only [medianCost_isometryEquiv] using hp (e q)⟩
  · rintro ⟨hβ, hp⟩
    refine ⟨hβ, fun q ↦ ?_⟩
    simpa only [medianCost_isometryEquiv, e.apply_symm_apply] using hp (e.symm q)

/-- Pulling back a metric along an equivalence transports `IsApproxOneMedian`. -/
theorem isApproxOneMedian_induced_equiv {α N : Type*} [Fintype α] [Fintype N]
    (e : α ≃ N) (m : MetricSpace N) {β : ℝ} {p : α} :
    @IsApproxOneMedian α (MetricSpace.induced e e.injective m) _ β p ↔
      @IsApproxOneMedian N m _ β (e p) := by
  let _ : MetricSpace N := m
  let _ : MetricSpace α := MetricSpace.induced e e.injective m
  let iso : α ≃ᵢ N := { toEquiv := e, isometry_toFun := fun _ _ ↦ rfl }
  exact (isApproxOneMedian_isometryEquiv_iff iso).symm

/-- Folklore $(n - 1)$-approximation (`median_lower_bound_few_queries.tex:327`): in any finite
metric space $M$ with $|M| \ge 2$, every point $p \in M$ is a $(|M| - 1)$-approximate
$1$-median. -/
theorem isApproxOneMedian_card_sub_one {M : Type*} [MetricSpace M] [Fintype M]
    (hM : 2 ≤ Fintype.card M) (p : M) :
    IsApproxOneMedian ((Fintype.card M : ℝ) - 1) p := by
  classical
  have hcard : (2 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hM
  refine ⟨by linarith, fun q ↦ ?_⟩
  have hp_erase : medianCost p = ∑ y ∈ Finset.univ.erase p, dist p y := by
    rw [medianCost_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), dist_self, zero_add]
  have hq_erase : medianCost q = dist q p + ∑ y ∈ Finset.univ.erase p, dist q y := by
    rw [medianCost_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have htri : ∑ y ∈ Finset.univ.erase p, dist p y ≤
      ∑ y ∈ Finset.univ.erase p, (dist p q + dist q y) :=
    Finset.sum_le_sum fun y _ ↦ dist_triangle p q y
  have herase_card : (#(Finset.univ.erase p) : ℝ) = (Fintype.card M : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Nat.cast_sub (by omega)]
    norm_num
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, herase_card, dist_comm p q] at htri
  have hqp_le : dist q p ≤ medianCost q :=
    Finset.single_le_sum (f := fun y ↦ dist q y) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ p)
  have hmul :
      ((Fintype.card M : ℝ) - 2) * dist q p ≤ ((Fintype.card M : ℝ) - 2) * medianCost q :=
    mul_le_mul_of_nonneg_left hqp_le (by linarith)
  linarith

/-! ### $\beta$-approximate $1$-medians of finite subsets and average subset distance -/

/-- A point $p$ is a $\beta$-approximate $1$-median of $(S, d|_{S \times S})$ if $p \in S$,
$\beta \ge 1$, and $\sum_{y \in S} d(p, y) \le \beta \sum_{y \in S} d(q, y)$ for all $q \in S$. -/
def IsSubsetApproxOneMedian {M : Type*} [MetricSpace M] (S : Finset M) (β : ℝ) (p : M) : Prop :=
  p ∈ S ∧ 1 ≤ β ∧ ∀ q ∈ S, subsetMedianCost S p ≤ β * subsetMedianCost S q

/-- Characterization of `IsSubsetApproxOneMedian`. -/
theorem isSubsetApproxOneMedian_iff {M : Type*} [MetricSpace M] {S : Finset M} {β : ℝ} {p : M} :
    IsSubsetApproxOneMedian S β p ↔
      p ∈ S ∧ 1 ≤ β ∧ ∀ q ∈ S, subsetMedianCost S p ≤ β * subsetMedianCost S q :=
  Iff.rfl

/-- Given an exact subset $1$-median $x^*_S$ of $S$, a point $x'$ is a $\beta$-approximate subset
$1$-median of $S$ iff $x' \in S$, $\beta \ge 1$, and
`subsetMedianCost S x' ≤ β * subsetMedianCost S xStarS`. -/
theorem IsSubsetOneMedian.isSubsetApproxOneMedian_iff {M : Type*} [MetricSpace M]
    {S : Finset M} {xStarS : M} (hxStarS : IsSubsetOneMedian S xStarS) {β : ℝ} {x' : M} :
    IsSubsetApproxOneMedian S β x' ↔
      x' ∈ S ∧ 1 ≤ β ∧ subsetMedianCost S x' ≤ β * subsetMedianCost S xStarS := by
  constructor
  · rintro ⟨hx', hβ, hle⟩
    exact ⟨hx', hβ, hle xStarS hxStarS.1⟩
  · rintro ⟨hx', hβ, hle⟩
    exact ⟨hx', hβ, fun q hq ↦ hle.trans (mul_le_mul_of_nonneg_left (hxStarS.2 q hq) (by linarith))⟩

/-- A point $p \in M$ is a $\beta$-approximate subset $1$-median of $S$ iff $p \in S$ and
`⟨p, hp⟩` is a $\beta$-approximate $1$-median of the subtype metric space `{x // x ∈ S}`. -/
theorem isSubsetApproxOneMedian_iff_subtype {M : Type*} [MetricSpace M]
    {S : Finset M} {β : ℝ} {p : M} :
    IsSubsetApproxOneMedian S β p ↔
      ∃ hp : p ∈ S, IsApproxOneMedian β (⟨p, hp⟩ : {x // x ∈ S}) := by
  constructor
  · rintro ⟨hp, hβ, hle⟩
    refine ⟨hp, hβ, fun q ↦ ?_⟩
    simpa only [← subsetMedianCost_coe_eq_medianCost] using hle q.1 q.2
  · rintro ⟨hp, hβ, hle⟩
    refine ⟨hp, hβ, fun q hq ↦ ?_⟩
    simpa only [← subsetMedianCost_coe_eq_medianCost] using hle ⟨q, hq⟩

/-- Embedding a $\beta$-approximate $1$-median of a pullback finite metric space `N` along
`emb : N ↪ M` produces a $\beta$-approximate subset $1$-median of `Finset.univ.map emb`. -/
theorem isSubsetApproxOneMedian_map_of_induced {M N : Type*} [MetricSpace M] [Fintype N]
    (emb : N ↪ M) {β : ℝ} {p : N}
    (hp : @IsApproxOneMedian N (MetricSpace.induced emb emb.injective inferInstance) _ β p) :
    IsSubsetApproxOneMedian (Finset.univ.map emb) β (emb p) := by
  refine ⟨Finset.mem_map_of_mem emb (Finset.mem_univ p), hp.1, fun q hq ↦ ?_⟩
  rcases Finset.mem_map.mp hq with ⟨q', -, rfl⟩
  rw [subsetMedianCost_map_eq_medianCost, subsetMedianCost_map_eq_medianCost]
  exact hp.2 q'

/-- The average pairwise distance $\bar{r}_S = |S|^{-2} \sum_{u \in S} \sum_{v \in S} d(u, v)$
between two independent uniform points of $S$ (`median_lower_bound_few_queries.tex:590`). -/
noncomputable def avgSubsetDist {M : Type*} [MetricSpace M] (S : Finset M) : ℝ :=
  (∑ u ∈ S, ∑ v ∈ S, dist u v) / ((#S : ℝ) ^ 2)

/-- The average pairwise distance on any finite subset is nonnegative. -/
theorem avgSubsetDist_nonneg {M : Type*} [MetricSpace M] (S : Finset M) :
    0 ≤ avgSubsetDist S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (sq_nonneg _)

/-- For a nonempty subset $S$, $|S|^2 \bar{r}_S = \sum_{u \in S} \sum_{v \in S} d(u, v)$. -/
theorem card_sq_mul_avgSubsetDist {M : Type*} [MetricSpace M] {S : Finset M}
    (hS : S.Nonempty) :
    ((#S : ℝ) ^ 2) * avgSubsetDist S = ∑ u ∈ S, ∑ v ∈ S, dist u v := by
  have hcard : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  exact mul_div_cancel₀ _ (pow_ne_zero 2 hcard)

/-! ### Section 2: Local-to-global $1$-median approximation bounds (Lemmas 1–5) -/

/-- **Lemma 1** (, general point form): for every finite subset
$S \subseteq M$ and point $x \in M$, $\sum_{y \in S} d(x, y) \ge \frac{1}{2} |S| \bar{r}_S$. -/
theorem half_card_mul_avgSubsetDist_le_subsetMedianCost {M : Type*} [MetricSpace M]
    (S : Finset M) (x : M) :
    (#S : ℝ) * avgSubsetDist S / 2 ≤ subsetMedianCost S x := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [avgSubsetDist]
  · have hc : 0 < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have htri :
        ∑ u ∈ S, ∑ v ∈ S, dist u v ≤ ∑ u ∈ S, ∑ v ∈ S, (dist x u + dist x v) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ dist_triangle_left u v x
    have hrhs :
        (∑ u ∈ S, ∑ v ∈ S, (dist x u + dist x v)) = 2 * (#S : ℝ) * subsetMedianCost S x := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← subsetMedianCost_eq_sum,
        ← Finset.mul_sum]
      ring
    rw [avgSubsetDist]
    rw [show (#S : ℝ) * ((∑ u ∈ S, ∑ v ∈ S, dist u v) / (#S : ℝ) ^ 2) / 2 =
        (∑ u ∈ S, ∑ v ∈ S, dist u v) / (2 * (#S : ℝ)) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- **Lemma 1** (, `median_lower_bound_few_queries.tex:594-596`):
for the global $1$-median $x^* = \mathrm{oneMedian}(M)$ and any finite subset $S \subseteq M$,
$\sum_{y \in S} d(x^*, y) \ge |S| \bar{r}_S / 2$. -/
theorem half_card_mul_avgSubsetDist_le_subsetMedianCost_oneMedian
    {M : Type*} [MetricSpace M] [Fintype M] [Nonempty M] (S : Finset M) :
    (#S : ℝ) * avgSubsetDist S / 2 ≤ subsetMedianCost S (oneMedian M) :=
  half_card_mul_avgSubsetDist_le_subsetMedianCost S (oneMedian M)

/-- **Lemma 2** (, `median_lower_bound_few_queries.tex:613-617`):
every exact subset $1$-median $x^*_S$ of $S$ satisfies
$\sum_{y \in S} d(x^*_S, y) \le |S| \bar{r}_S$. -/
theorem IsSubsetOneMedian.subsetMedianCost_le_card_mul_avgSubsetDist
    {M : Type*} [MetricSpace M] {S : Finset M} {xStarS : M}
    (hxStarS : IsSubsetOneMedian S xStarS) :
    subsetMedianCost S xStarS ≤ (#S : ℝ) * avgSubsetDist S := by
  have hS : S.Nonempty := ⟨xStarS, hxStarS.1⟩
  have hc : 0 < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : (#S : ℝ) * subsetMedianCost S xStarS ≤ ∑ u ∈ S, ∑ v ∈ S, dist u v := calc
    (#S : ℝ) * subsetMedianCost S xStarS
        = ∑ _u ∈ S, subsetMedianCost S xStarS := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ S, subsetMedianCost S u := Finset.sum_le_sum fun u hu ↦ hxStarS.2 u hu
    _ = ∑ u ∈ S, ∑ v ∈ S, dist u v := rfl
  have hsq := card_sq_mul_avgSubsetDist hS
  nlinarith

/-- **Lemma 2** instantiated at the chosen subset $1$-median `subsetOneMedian S hS`. -/
theorem subsetMedianCost_subsetOneMedian_le_card_mul_avgSubsetDist
    {M : Type*} [MetricSpace M] {S : Finset M} (hS : S.Nonempty) :
    subsetMedianCost S (subsetOneMedian S hS) ≤ (#S : ℝ) * avgSubsetDist S :=
  (subsetOneMedian_isSubsetOneMedian hS).subsetMedianCost_le_card_mul_avgSubsetDist

/-- **Equation (1)** (, `median_lower_bound_few_queries.tex:642-649`):
for all points $x, y \in M$, $\sum_{z \in M} d(x, z) \le |M| d(x, y) + \sum_{z \in M} d(y, z)$. -/
theorem medianCost_le_card_mul_dist_add_medianCost
    {M : Type*} [MetricSpace M] [Fintype M] (x y : M) :
    medianCost x ≤ (Fintype.card M : ℝ) * dist x y + medianCost y := calc
  medianCost x = ∑ z : M, dist x z := rfl
  _ ≤ ∑ z : M, (dist x y + dist y z) := Finset.sum_le_sum fun z _ ↦ dist_triangle x y z
  _ = (Fintype.card M : ℝ) * dist x y + medianCost y := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, medianCost_eq_sum]

/-- **Lemma 3** (,
`median_lower_bound_few_queries.tex:653-662`): if $x'$ is a $\beta$-approximate subset $1$-median
of $S$ satisfying $d(x', x^*) \le 2 \beta \bar{r}_S$ for an exact global $1$-median $x^*$, then
$x'$ is a $(5 \beta |M| / |S|)$-approximate $1$-median of $M$. -/
theorem isApproxOneMedian_of_dist_le_two_mul_avgSubsetDist
    {M : Type*} [MetricSpace M] [Fintype M] {S : Finset M}
    {xStar x' : M} {β : ℝ}
    (hxStar : IsOneMedian xStar)
    (hx' : IsSubsetApproxOneMedian S β x')
    (hclose : dist x' xStar ≤ 2 * β * avgSubsetDist S) :
    IsApproxOneMedian (5 * β * (Fintype.card M : ℝ) / (#S : ℝ)) x' := by
  have hS : S.Nonempty := ⟨x', hx'.1⟩
  have hβ : 1 ≤ β := hx'.2.1
  have hs_pos : 0 < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hs_le_n : (#S : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Finset.card_le_univ S
  have hn_nonneg : 0 ≤ (Fintype.card M : ℝ) := Nat.cast_nonneg _
  refine ⟨(one_le_div hs_pos).mpr (by nlinarith), fun q ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]
  have heq1 := medianCost_le_card_mul_dist_add_medianCost x' xStar
  have hlem1 : (#S : ℝ) * avgSubsetDist S / 2 ≤ medianCost xStar :=
    (half_card_mul_avgSubsetDist_le_subsetMedianCost S xStar).trans
      (subsetMedianCost_le_medianCost S xStar)
  have hdist_bound :
      (#S : ℝ) * ((Fintype.card M : ℝ) * dist x' xStar) ≤
        4 * β * (Fintype.card M : ℝ) * medianCost xStar := by
    have h1 : (#S : ℝ) * dist x' xStar ≤ 4 * β * ((#S : ℝ) * avgSubsetDist S / 2) := by nlinarith
    have h2 : 4 * β * ((#S : ℝ) * avgSubsetDist S / 2) ≤ 4 * β * medianCost xStar :=
      mul_le_mul_of_nonneg_left hlem1 (by positivity)
    have h3 : (#S : ℝ) * dist x' xStar ≤ 4 * β * medianCost xStar := h1.trans h2
    nlinarith
  have hcost_nonneg : 0 ≤ medianCost xStar := medianCost_nonneg xStar
  have hterm2 : (#S : ℝ) * medianCost xStar ≤ β * (Fintype.card M : ℝ) * medianCost xStar :=
    mul_le_mul_of_nonneg_right (by nlinarith) hcost_nonneg
  have htotal : medianCost x' * (#S : ℝ) ≤ 5 * β * (Fintype.card M : ℝ) * medianCost xStar := by
    nlinarith
  exact htotal.trans (mul_le_mul_of_nonneg_left (hxStar q) (by positivity))

/-- **Lemma 4** (,
`median_lower_bound_few_queries.tex:687-696`): if $x'$ is a $\beta$-approximate subset $1$-median
of $S$ satisfying $2 \beta \bar{r}_S < d(x', x^*)$ for an exact global $1$-median $x^*$, then
$x'$ is a $(3 |M| / |S|)$-approximate $1$-median of $M$. -/
theorem isApproxOneMedian_of_two_mul_avgSubsetDist_lt_dist
    {M : Type*} [MetricSpace M] [Fintype M] {S : Finset M}
    {xStar x' : M} {β : ℝ}
    (hxStar : IsOneMedian xStar)
    (hx' : IsSubsetApproxOneMedian S β x')
    (hfar : 2 * β * avgSubsetDist S < dist x' xStar) :
    IsApproxOneMedian (3 * (Fintype.card M : ℝ) / (#S : ℝ)) x' := by
  have hS : S.Nonempty := ⟨x', hx'.1⟩
  have hxStarS := subsetOneMedian_isSubsetOneMedian hS
  have hβ : 1 ≤ β := hx'.2.1
  have hloc : subsetMedianCost S x' ≤ β * subsetMedianCost S (subsetOneMedian S hS) :=
    hx'.2.2 _ hxStarS.1
  have hs_pos : 0 < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hs_le_n : (#S : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Finset.card_le_univ S
  have hn_nonneg : 0 ≤ (Fintype.card M : ℝ) := Nat.cast_nonneg _
  refine ⟨(one_le_div hs_pos).mpr (by linarith), fun q ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]
  have hrev : (#S : ℝ) * dist x' xStar ≤ subsetMedianCost S x' + subsetMedianCost S xStar := by
    have hsum : ∑ y ∈ S, dist x' xStar ≤ ∑ y ∈ S, (dist x' y + dist xStar y) :=
      Finset.sum_le_sum fun y _ ↦ by linarith [dist_triangle x' y xStar, dist_comm y xStar]
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, subsetMedianCost_eq_sum]
      using hsum
  have hlem2 : subsetMedianCost S x' ≤ β * ((#S : ℝ) * avgSubsetDist S) :=
    hloc.trans (mul_le_mul_of_nonneg_left
      hxStarS.subsetMedianCost_le_card_mul_avgSubsetDist (by linarith))
  have hsub_le : subsetMedianCost S xStar ≤ medianCost xStar :=
    subsetMedianCost_le_medianCost S xStar
  have hs_dist_lt : (#S : ℝ) * dist x' xStar < 2 * medianCost xStar := by nlinarith
  have heq1 := medianCost_le_card_mul_dist_add_medianCost x' xStar
  have hcost_nonneg : 0 ≤ medianCost xStar := medianCost_nonneg xStar
  have htotal : medianCost x' * (#S : ℝ) ≤ 3 * (Fintype.card M : ℝ) * medianCost xStar := by
    nlinarith
  exact htotal.trans (mul_le_mul_of_nonneg_left (hxStar q) (by positivity))

/-- **Lemma 5** (, `median_lower_bound_few_queries.tex:746-751`):
for any subset $S \subseteq M$ and $\beta \ge 1$, every $\beta$-approximate $1$-median of
$(S, d|_{S \times S})$ is a $(5 \beta |M| / |S|)$-approximate $1$-median of $M$. -/
theorem IsSubsetApproxOneMedian.isApproxOneMedian
    {M : Type*} [MetricSpace M] [Fintype M] {S : Finset M}
    {β : ℝ} {x' : M} (hx' : IsSubsetApproxOneMedian S β x') :
    IsApproxOneMedian (5 * β * (Fintype.card M : ℝ) / (#S : ℝ)) x' := by
  let _ : Nonempty M := ⟨x'⟩
  have hxStar : IsOneMedian (oneMedian M) := oneMedian_isOneMedian M
  rcases le_or_gt (dist x' (oneMedian M)) (2 * β * avgSubsetDist S) with hclose | hfar
  · exact isApproxOneMedian_of_dist_le_two_mul_avgSubsetDist hxStar hx' hclose
  · refine (isApproxOneMedian_of_two_mul_avgSubsetDist_lt_dist hxStar hx' hfar).mono ?_
    have hS : S.Nonempty := ⟨x', hx'.1⟩
    have hs_pos : 0 < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hβ : 1 ≤ β := hx'.2.1
    have hn_nonneg : 0 ≤ (Fintype.card M : ℝ) := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (by nlinarith) hs_pos.le

/-- Subtype form of **Lemma 5**: a $\beta$-approximate $1$-median $p$ of `{x // x ∈ S}` embeds as a
$(5 \beta |M| / |S|)$-approximate $1$-median `p.1` of $M$. -/
theorem isApproxOneMedian_of_subtype
    {M : Type*} [MetricSpace M] [Fintype M] (S : Finset M)
    {β : ℝ} {p : {x // x ∈ S}} (hp : IsApproxOneMedian β p) :
    IsApproxOneMedian (5 * β * (Fintype.card M : ℝ) / (#S : ℝ)) p.1 :=
  (isSubsetApproxOneMedian_iff_subtype.mpr ⟨p.2, hp⟩).isApproxOneMedian

/-- Pullback-embedding form of **Lemma 5**: for any injection `emb : N ↪ M` with `0 < card N`,
a $\beta$-approximate $1$-median `p` of the pullback metric on `N` embeds as a
`(5 * β * card M / card N)`-approximate $1$-median `emb p` of `M`. -/
theorem isApproxOneMedian_of_embedding
    {M N : Type*} [MetricSpace M] [Fintype M] [Fintype N] (emb : N ↪ M)
    {β : ℝ} {p : N}
    (hp : @IsApproxOneMedian N (MetricSpace.induced emb emb.injective inferInstance) _ β p) :
    IsApproxOneMedian (5 * β * (Fintype.card M : ℝ) / (Fintype.card N : ℝ)) (emb p) := by
  have h := (isSubsetApproxOneMedian_map_of_induced emb hp).isApproxOneMedian
  simpa only [Finset.card_map, Finset.card_univ] using h

/-- Universal $O(\beta |M| / |S|)$ form of **Lemma 5**: there exists
an absolute constant $c > 0$ such that every $\beta$-approximate $1$-median of
$(S, d|_{S \times S})$ is a $(c \beta |M| / |S|)$-approximate $1$-median of $M$. -/
theorem exists_const_local_to_global_approx :
    ∃ c : ℝ, 0 < c ∧ ∀ {M : Type*} [MetricSpace M] [Fintype M]
      (S : Finset M) {β : ℝ} {x' : M},
        IsSubsetApproxOneMedian S β x' →
        IsApproxOneMedian (c * β * (Fintype.card M : ℝ) / (#S : ℝ)) x' := by
  refine ⟨5, by norm_num, ?_⟩
  intro M _ _ S β x' hx'
  exact hx'.isApproxOneMedian

/-! ### Concrete `Fin 4` non-vacuity witnesses for Lemmas 3 and 4 -/

private theorem fin4_univ_eq : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | i <;> first | omega | simp [Fin.ext_iff]

@[instance_reducible]
private noncomputable def fin4LineMetric (f : Fin 4 → ℝ) (hf : Function.Injective f) :
    MetricSpace (Fin 4) :=
  MetricSpace.induced f hf inferInstance

private theorem fin4LineMetric_dist (f : Fin 4 → ℝ) (hf : Function.Injective f) (i j : Fin 4) :
    @dist (Fin 4) (fin4LineMetric f hf).toDist i j = |f i - f j| :=
  Real.dist_eq _ _

private theorem fin4LineMetric_medianCost (f : Fin 4 → ℝ) (hf : Function.Injective f)
    (x : Fin 4) :
    @medianCost (Fin 4) (fin4LineMetric f hf) _ x =
      |f x - f 0| + |f x - f 1| + |f x - f 2| + |f x - f 3| := by
  let _ : MetricSpace (Fin 4) := fin4LineMetric f hf
  rw [medianCost_eq_sum, fin4_univ_eq, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [fin4LineMetric_dist]
  ring

private theorem fin4LineMetric_subsetMedianCost_pair01 (f : Fin 4 → ℝ) (hf : Function.Injective f)
    (x : Fin 4) :
    @subsetMedianCost (Fin 4) (fin4LineMetric f hf) {0, 1} x =
      |f x - f 0| + |f x - f 1| := by
  let _ : MetricSpace (Fin 4) := fin4LineMetric f hf
  rw [subsetMedianCost_eq_sum, Finset.sum_pair (by decide)]
  simp only [fin4LineMetric_dist]

private theorem fin4LineMetric_avgSubsetDist_pair01 (f : Fin 4 → ℝ) (hf : Function.Injective f) :
    @avgSubsetDist (Fin 4) (fin4LineMetric f hf) {0, 1} = |f 0 - f 1| / 2 := by
  let _ : MetricSpace (Fin 4) := fin4LineMetric f hf
  rw [avgSubsetDist, Finset.card_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp only [fin4LineMetric_dist, sub_self, abs_zero]
  rw [abs_sub_comm (f 1) (f 0)]
  norm_num
  ring

private def fin4CloseEmbed : Fin 4 → ℝ := fun i ↦ (i.val : ℝ)

private theorem fin4CloseEmbed_injective : Function.Injective fin4CloseEmbed :=
  fun _ _ hij ↦ Fin.ext (Nat.cast_injective (R := ℝ) hij)

private def fin4FarEmbed : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 11

private theorem fin4FarEmbed_injective : Function.Injective fin4FarEmbed := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  by_cases h : i = j
  · subst h
    rfl
  · exfalso
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      first | omega | norm_num [fin4FarEmbed] at hij

/-- Non-vacuity witness on `Fin 4` for the close-to-optimal regime (Lemma 3) with
`0 < avgSubsetDist S` and `x' ≠ xStar`. -/
theorem exists_fin4_closer_to_optimal_nonvacuous :
    ∃ (m : MetricSpace (Fin 4)) (S : Finset (Fin 4)) (xStar xStarS x' : Fin 4) (β : ℝ),
      let _ : MetricSpace (Fin 4) := m
      S.Nonempty ∧ 0 < avgSubsetDist S ∧ x' ≠ xStar ∧
      IsOneMedian xStar ∧ IsSubsetOneMedian S xStarS ∧ IsSubsetApproxOneMedian S β x' ∧
      dist x' xStar ≤ 2 * β * avgSubsetDist S ∧
      IsApproxOneMedian (5 * β * (Fintype.card (Fin 4) : ℝ) / (#S : ℝ)) x' := by
  let m := fin4LineMetric fin4CloseEmbed fin4CloseEmbed_injective
  refine ⟨m, {0, 1}, 1, 0, 0, 1, ?_⟩
  let _ : MetricSpace (Fin 4) := m
  have hS : ({0, 1} : Finset (Fin 4)).Nonempty := ⟨0, by simp⟩
  have havg : avgSubsetDist ({0, 1} : Finset (Fin 4)) = 1 / 2 := by
    rw [fin4LineMetric_avgSubsetDist_pair01]
    norm_num [fin4CloseEmbed]
  have hxStar : IsOneMedian (1 : Fin 4) := by
    rintro ⟨q, hq⟩
    rw [fin4LineMetric_medianCost, fin4LineMetric_medianCost]
    rcases q with _ | _ | _ | _ | q <;> first | omega | norm_num [fin4CloseEmbed]
  have hxStarS : IsSubsetOneMedian ({0, 1} : Finset (Fin 4)) 0 := by
    refine ⟨by simp, fun q hq ↦ ?_⟩
    rw [fin4LineMetric_subsetMedianCost_pair01, fin4LineMetric_subsetMedianCost_pair01]
    rcases Finset.mem_insert.mp hq with rfl | hq1
    · norm_num [fin4CloseEmbed]
    · rw [Finset.mem_singleton.mp hq1]
      norm_num [fin4CloseEmbed]
  have hx' : IsSubsetApproxOneMedian ({0, 1} : Finset (Fin 4)) 1 0 :=
    hxStarS.isSubsetApproxOneMedian_iff.mpr ⟨by simp, le_rfl, by linarith⟩
  have hclose : dist (0 : Fin 4) 1 ≤ 2 * 1 * avgSubsetDist ({0, 1} : Finset (Fin 4)) := by
    rw [havg, fin4LineMetric_dist]
    norm_num [fin4CloseEmbed]
  exact ⟨hS, by linarith, by decide, hxStar, hxStarS, hx', hclose,
    isApproxOneMedian_of_dist_le_two_mul_avgSubsetDist hxStar hx' hclose⟩

/-- Non-vacuity witness on `Fin 4` for the far-from-optimal regime (Lemma 4) with
`0 < avgSubsetDist S`. -/
theorem exists_fin4_further_from_optimal_nonvacuous :
    ∃ (m : MetricSpace (Fin 4)) (S : Finset (Fin 4)) (xStar xStarS x' : Fin 4) (β : ℝ),
      let _ : MetricSpace (Fin 4) := m
      S.Nonempty ∧ 0 < avgSubsetDist S ∧
      IsOneMedian xStar ∧ IsSubsetOneMedian S xStarS ∧ IsSubsetApproxOneMedian S β x' ∧
      2 * β * avgSubsetDist S < dist x' xStar ∧
      IsApproxOneMedian (3 * (Fintype.card (Fin 4) : ℝ) / (#S : ℝ)) x' := by
  let m := fin4LineMetric fin4FarEmbed fin4FarEmbed_injective
  refine ⟨m, {0, 1}, 2, 0, 0, 2, ?_⟩
  let _ : MetricSpace (Fin 4) := m
  have hS : ({0, 1} : Finset (Fin 4)).Nonempty := ⟨0, by simp⟩
  have havg : avgSubsetDist ({0, 1} : Finset (Fin 4)) = 1 / 2 := by
    rw [fin4LineMetric_avgSubsetDist_pair01]
    norm_num [fin4FarEmbed]
  have hxStar : IsOneMedian (2 : Fin 4) := by
    rintro ⟨q, hq⟩
    rw [fin4LineMetric_medianCost, fin4LineMetric_medianCost]
    rcases q with _ | _ | _ | _ | q <;> first | omega | norm_num [fin4FarEmbed]
  have hxStarS : IsSubsetOneMedian ({0, 1} : Finset (Fin 4)) 0 := by
    refine ⟨by simp, fun q hq ↦ ?_⟩
    rw [fin4LineMetric_subsetMedianCost_pair01, fin4LineMetric_subsetMedianCost_pair01]
    rcases Finset.mem_insert.mp hq with rfl | hq1
    · norm_num [fin4FarEmbed]
    · rw [Finset.mem_singleton.mp hq1]
      norm_num [fin4FarEmbed]
  have hx' : IsSubsetApproxOneMedian ({0, 1} : Finset (Fin 4)) 2 0 := by
    refine hxStarS.isSubsetApproxOneMedian_iff.mpr ⟨by simp, by norm_num, ?_⟩
    have hnn := subsetMedianCost_nonneg ({0, 1} : Finset (Fin 4)) 0
    linarith
  have hfar : 2 * 2 * avgSubsetDist ({0, 1} : Finset (Fin 4)) < dist (0 : Fin 4) 2 := by
    rw [havg, fin4LineMetric_dist]
    norm_num [fin4FarEmbed]
  exact ⟨hS, by linarith, hxStar, hxStarS, hx', hfar,
    isApproxOneMedian_of_two_mul_avgSubsetDist_lt_dist hxStar hx' hfar⟩

end Papers.arxiv_2201_01436
