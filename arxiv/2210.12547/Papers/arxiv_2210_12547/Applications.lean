module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Ferber, Taoan Huang, Daochen Zha,
   Martin Schubert, Benoit Steiner, Bistra Dilkina, Yuandong Tian, "SurCo: Learning Linear
   Surrogates For Combinatorial Nonlinear Optimization Problems", arXiv:2210.12547 (v1),
   https://arxiv.org/abs/2210.12547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_12547.Formulation

/-!
# Evaluation Domains: Table Sharding, Inverse Photonic Design, and Nonlinear Route Planning

This module formalizes the three combinatorial nonlinear optimization domains studied in Section 5
and Appendix D of Ferber et al., *SurCo: Learning Linear Surrogates For Combinatorial Nonlinear
Optimization Problems* (`arXiv:2210.12547v1`):

1. **Embedding Table Sharding** (Section 5.1, Appendix D): binary assignment of `T` tables with
   memory demands `m` onto `D` devices of capacity `M`, assignment-map equivalence, compactness,
   extreme-point structure, and the Appendix D 3-table, 2-device greedy-stall theorem.
2. **Inverse Photonic Design** (Section 5.2, Appendix B.2.2): 3-by-3 cross brush `crossBrush3x3`,
   exact cross-brush unions `IsExactCrossBrushUnion` on `ℤ × ℤ`, feasible pixel designs
   `photonicFeasibleSet H W`, extreme-point and compactness properties, manufacturable split
   waveguides, and non-manufacturability of single-pixel islands.
3. **Nonlinear Route Planning** (Section 5.3): walks and paths in `G : SimpleGraph V` with
   independent Gaussian edge travel times `t_e ~ N(μ_e, σ_e²)`, path travel-time law
   `N(∑ μ_e, ∑ σ_e²)`, arrival probability `Φ((T - ∑ μ_e) / √(∑ σ_e²))`, extreme-point and
   linear-surrogate properties of path incidence vectors, and a concrete product-measure check.

## Main declarations

- `shardingFeasibleSet`, `shardingIndicator`, `mem_shardingFeasibleSet_iff_exists_assignment`,
  `isCompact_shardingFeasibleSet`, `shardingFeasibleSet_subset_extremePoints`,
  `nonempty_shardingFeasibleSet_appendixD`, `not_mem_shardingFeasibleSet_appendixD_of_split_small`,
  `appendixD_sharding_stall`.
- `crossBrush3x3`, `IsExactCrossBrushUnion`, `not_isExactCrossBrushUnion_singleton_zero`,
  `photonicFeasibleSet`, `photonicFeasibleSet_subset_extremePoints`,
  `isCompact_photonicFeasibleSet`, `splitWaveguideDesign`,
  `exists_nontrivial_split_photonicFeasibleSet`.
- `pathEdgeFinset`, `pathTravelTime`, `pathMean`, `pathVariance`, `standardGaussianCDF`,
  `hasLaw_pathTravelTime`, `routeArrivalProb_eq_standardGaussianCDF`,
  `routeArrivalProb_eq_standardGaussianCDF_of_ne`, `pathIncidenceVec`, `stPathFeasibleSet`,
  `stPathFeasibleSet_subset_extremePoints`, `edgeGaussianProductMeasure`,
  `twoHopRouteArrivalProb_eq`.

## Source correspondence

- Section 5.1 (`05_settings.tex:34-57`) and Appendix D (`00_main.tex:655`): `shardingFeasibleSet`,
  `shardingIndicator`, `mem_shardingFeasibleSet_iff_exists_assignment`,
  `isCompact_shardingFeasibleSet`, `shardingFeasibleSet_subset_extremePoints`,
  `nonempty_shardingFeasibleSet_appendixD`, `not_mem_shardingFeasibleSet_appendixD_of_split_small`,
  `appendixD_sharding_stall`.
- Section 5.2 (`05_settings.tex:114-116`) and Appendix B.2.2 (`00_main.tex:360`): `crossBrush3x3`,
  `IsExactCrossBrushUnion`, `not_isExactCrossBrushUnion_singleton_zero`, `photonicFeasibleSet`,
  `photonicFeasibleSet_subset_extremePoints`, `isCompact_photonicFeasibleSet`,
  `splitWaveguideDesign`, `exists_nontrivial_split_photonicFeasibleSet`.
- Section 5.3 (`05_settings.tex:169-176`): `pathEdgeFinset`, `pathTravelTime`, `pathMean`,
  `pathVariance`, `standardGaussianCDF`, `hasLaw_pathTravelTime`,
  `routeArrivalProb_eq_standardGaussianCDF`, `routeArrivalProb_eq_standardGaussianCDF_of_ne`,
  `pathIncidenceVec`, `inner_pathIncidenceVec`, `stPathFeasibleSet`,
  `stPathFeasibleSet_subset_extremePoints`, `isCompact_stPathFeasibleSet`,
  `edgeGaussianProductMeasure`, `twoHopRouteArrivalProb_eq`.

## Formalization Notes

Formalization note on Section 5.1 (`05_settings.tex:40-42`): the display formula writes
`∀ t, ∑_t x_{t,d} = 1` and the following sentence writes `∑_d m_t x_{t,d} ≤ M`, swapping the bound
summation index in each case; as stated in the accompanying prose (`∑_d x_{t,d} = 1` so each table
`t` is assigned to one device, and `∑_t m_t x_{t,d} ≤ M` so device `d` respects capacity `M`),
`shardingFeasibleSet` sums over `d` for assignment and over `t` for device memory capacity.
-/

public section

namespace Papers.arxiv_2210_12547

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

private lemma finite_of_binary {ι : Type*} [Finite ι] {Ω : Set (EuclideanSpace ℝ ι)}
    (hbin : ∀ x ∈ Ω, ∀ i : ι, x i = 0 ∨ x i = 1) : Ω.Finite := by
  classical
  let φ : (ι → Bool) → EuclideanSpace ℝ ι :=
    fun b ↦ WithLp.toLp 2 (fun i ↦ if b i then (1 : ℝ) else 0)
  refine (Set.finite_range φ).subset fun x hx ↦ ⟨fun i ↦ decide (x i = 1), PiLp.ext fun i ↦ ?_⟩
  rcases hbin x hx i with h0 | h1 <;> simp [φ, *]

private lemma isCompact_of_binary {ι : Type*} [Finite ι] {Ω : Set (EuclideanSpace ℝ ι)}
    (hbin : ∀ x ∈ Ω, ∀ i : ι, x i = 0 ∨ x i = 1) : IsCompact Ω :=
  (finite_of_binary hbin).isCompact

section EmbeddingTableSharding

/-- Feasible region `Ω(m, M)` for embedding table sharding: binary assignment matrices
`x ∈ {0, 1}^{T × D}` assigning each table `t` to exactly one device (`∑ d, x (t, d) = 1`) while
respecting each device's memory limit (`∑ t, m t * x (t, d) ≤ M`). -/
def shardingFeasibleSet {T D : ℕ} (m : Fin T → ℝ) (M : ℝ) :
    Set (EuclideanSpace ℝ (Fin T × Fin D)) :=
  {x | (∀ p : Fin T × Fin D, x p = 0 ∨ x p = 1) ∧
       (∀ t : Fin T, (∑ d : Fin D, x (t, d)) = 1) ∧
       (∀ d : Fin D, (∑ t : Fin T, m t * x (t, d)) ≤ M)}

@[simp]
lemma mem_shardingFeasibleSet_iff {T D : ℕ} (m : Fin T → ℝ) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin T × Fin D)) :
    x ∈ shardingFeasibleSet m M ↔
      (∀ p : Fin T × Fin D, x p = 0 ∨ x p = 1) ∧
      (∀ t : Fin T, (∑ d : Fin D, x (t, d)) = 1) ∧
      (∀ d : Fin D, (∑ t : Fin T, m t * x (t, d)) ≤ M) := by
  unfold shardingFeasibleSet; rfl

/-- Binary indicator vector in `EuclideanSpace ℝ (Fin T × Fin D)` associated with a table-to-device
assignment map `α : Fin T → Fin D`. -/
noncomputable def shardingIndicator {T D : ℕ} (α : Fin T → Fin D) :
    EuclideanSpace ℝ (Fin T × Fin D) :=
  WithLp.toLp 2 (fun p : Fin T × Fin D ↦ if α p.1 = p.2 then 1 else 0)

@[simp]
lemma shardingIndicator_apply {T D : ℕ} (α : Fin T → Fin D) (p : Fin T × Fin D) :
    shardingIndicator α p = if α p.1 = p.2 then 1 else 0 := by
  unfold shardingIndicator; rfl

/-- `shardingIndicator α` is a feasible sharding plan if and only if for every device `d`, the
total memory of tables assigned to `d` is at most `M`. -/
theorem shardingIndicator_mem_shardingFeasibleSet_iff {T D : ℕ} {m : Fin T → ℝ} {M : ℝ}
    (α : Fin T → Fin D) :
    shardingIndicator α ∈ shardingFeasibleSet m M ↔
      ∀ d : Fin D, (∑ t ∈ Finset.univ.filter (fun t ↦ α t = d), m t) ≤ M := by
  rw [mem_shardingFeasibleSet_iff]
  have hsum : ∀ d : Fin D, (∑ t : Fin T, m t * shardingIndicator α (t, d)) =
      ∑ t ∈ Finset.univ.filter (fun t ↦ α t = d), m t := fun d ↦ by
    simp [shardingIndicator_apply, mul_ite, Finset.sum_filter]
  refine ⟨fun h d ↦ hsum d ▸ h.2.2 d, fun h ↦ ⟨?_, fun t ↦ ?_, fun d ↦ (hsum d).symm ▸ h d⟩⟩
  · intro p; by_cases hp : α p.1 = p.2 <;> simp [hp]
  · simp [shardingIndicator_apply]

/-- Equivalence between feasible binary sharding matrices `x ∈ shardingFeasibleSet m M` and
memory-feasible assignment maps `α : Fin T → Fin D`. -/
theorem mem_shardingFeasibleSet_iff_exists_assignment {T D : ℕ} {m : Fin T → ℝ} {M : ℝ}
    (x : EuclideanSpace ℝ (Fin T × Fin D)) :
    x ∈ shardingFeasibleSet m M ↔
      ∃ α : Fin T → Fin D, x = shardingIndicator α ∧
        ∀ d : Fin D, (∑ t ∈ Finset.univ.filter (fun t ↦ α t = d), m t) ≤ M := by
  refine ⟨fun ⟨hbin, hrow, hcap⟩ ↦ ?_, fun ⟨α, hxeq, hα⟩ ↦
    hxeq ▸ (shardingIndicator_mem_shardingFeasibleSet_iff α).mpr hα⟩
  have hnonneg : ∀ t : Fin T, ∀ d : Fin D, 0 ≤ x (t, d) := fun t d ↦ by
    rcases hbin (t, d) with h0 | h1 <;> linarith
  have hex : ∀ t : Fin T, ∃ d : Fin D, x (t, d) = 1 := fun t ↦ by
    by_contra hall
    push Not at hall
    have hzero : ∀ d : Fin D, x (t, d) = 0 := fun d ↦ (hbin (t, d)).resolve_right (hall d)
    have hsum0 : (∑ d : Fin D, x (t, d)) = 0 := by simp [hzero]
    linarith [hrow t]
  let α : Fin T → Fin D := fun t ↦ Classical.choose (hex t)
  have hα : ∀ t : Fin T, x (t, α t) = 1 := fun t ↦ Classical.choose_spec (hex t)
  have hx_eq : x = shardingIndicator α := by
    ext ⟨t, d⟩
    simp only [shardingIndicator_apply]
    split_ifs with htd
    · rw [← htd, hα t]
    · refine (hbin (t, d)).resolve_right fun h1 ↦ ?_
      have hpair := Finset.add_le_sum (fun d' _ ↦ hnonneg t d') (Finset.mem_univ _)
        (Finset.mem_univ _) htd
      linarith [hα t, hrow t]
  exact ⟨α, hx_eq, (shardingIndicator_mem_shardingFeasibleSet_iff α).mp
    (hx_eq ▸ ⟨hbin, hrow, hcap⟩)⟩

/-- The sharding feasible set is finite. -/
theorem finite_shardingFeasibleSet {T : ℕ} (D : ℕ) (m : Fin T → ℝ) (M : ℝ) :
    (shardingFeasibleSet (D := D) m M).Finite :=
  finite_of_binary fun _ hx ↦ hx.1

/-- The sharding feasible set is compact. -/
theorem isCompact_shardingFeasibleSet {T : ℕ} (D : ℕ) (m : Fin T → ℝ) (M : ℝ) :
    IsCompact (shardingFeasibleSet (D := D) m M) :=
  isCompact_of_binary fun _ hx ↦ hx.1

/-- Every feasible embedding-table sharding plan is an extreme point of the convex hull of
`shardingFeasibleSet m M`. -/
theorem shardingFeasibleSet_subset_extremePoints {T : ℕ} (D : ℕ) (m : Fin T → ℝ) (M : ℝ) :
    shardingFeasibleSet (D := D) m M ⊆
      (convexHull ℝ (shardingFeasibleSet (D := D) m M)).extremePoints ℝ := by
  refine fun _ hx ↦ mem_extremePoints_convexHull_of_binary ?_ hx
  exact fun _ hz ↦ hz.1

/-- The 3-table (`![1, 1, 2]`), 2-device (`M = 2`) sharding instance is nonempty (placing both
small tables of size `1` on device `0` and the large table of size `2` on device `1` is
feasible). -/
theorem nonempty_shardingFeasibleSet_appendixD :
    (shardingFeasibleSet (D := 2) ![1, 1, 2] 2).Nonempty := by
  refine ⟨shardingIndicator ![0, 0, 1], (mem_shardingFeasibleSet_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨t, d⟩; fin_cases t <;> fin_cases d <;> simp [shardingIndicator_apply]
  · intro t; fin_cases t <;> simp [Fin.sum_univ_two, shardingIndicator_apply]
  · intro d; fin_cases d <;> norm_num [Fin.sum_univ_three, shardingIndicator_apply]

/-- In the 3-table (`![1, 1, 2]`), 2-device (`M = 2`) sharding instance, any partial assignment
placing small table `0` on device `0` (`x (0, 0) = 1`) and small table `1` on device `1`
(`x (1, 1) = 1`) admits no feasible completion, because neither device has enough remaining
capacity to hold the size-`2` table `2`. -/
theorem not_mem_shardingFeasibleSet_appendixD_of_split_small :
    ∀ x ∈ shardingFeasibleSet (D := 2) ![1, 1, 2] 2, ¬ (x (0, 0) = 1 ∧ x (1, 1) = 1) := by
  rintro x ⟨hbin, hrow, hcap⟩ ⟨hx00, hx11⟩
  have h10 : 0 ≤ x (1, 0) := by rcases hbin (1, 0) with h | h <;> linarith
  have h01 : 0 ≤ x (0, 1) := by rcases hbin (0, 1) with h | h <;> linarith
  have hcap0 : x (0, 0) + x (1, 0) + 2 * x (2, 0) ≤ 2 := by
    have h0 := hcap 0; rw [Fin.sum_univ_three] at h0; simpa using h0
  have hcap1 : x (0, 1) + x (1, 1) + 2 * x (2, 1) ≤ 2 := by
    have h1 := hcap 1; rw [Fin.sum_univ_three] at h1; simpa using h1
  have hx20 : x (2, 0) = 0 := (hbin (2, 0)).resolve_right fun h ↦ by linarith
  have hx21 : x (2, 1) = 0 := (hbin (2, 1)).resolve_right fun h ↦ by linarith
  have hrow2 : x (2, 0) + x (2, 1) = 1 := by simpa [Fin.sum_univ_two] using hrow 2
  linarith

/-- Combined greedy-stall theorem for the 3-table, 2-device sharding instance:
`shardingFeasibleSet ![1, 1, 2] 2` is nonempty and admits an extreme-point surrogate optimizer
returning feasible sharding plans for all linear costs `c`, whereas greedy iterative assignment
stalls irreparably after assigning `x (0, 0) = 1` and `x (1, 1) = 1`. -/
theorem appendixD_sharding_stall :
    (shardingFeasibleSet (D := 2) ![1, 1, 2] 2).Nonempty ∧
      (∃ g, IsSurrogateOptimizer (shardingFeasibleSet (D := 2) ![1, 1, 2] 2) g ∧
        ∀ c, g c ∈ shardingFeasibleSet (D := 2) ![1, 1, 2] 2) ∧
      (∀ x ∈ shardingFeasibleSet (D := 2) ![1, 1, 2] 2, ¬ (x (0, 0) = 1 ∧ x (1, 1) = 1)) := by
  have hcomp := isCompact_shardingFeasibleSet 2 ![1, 1, 2] 2
  have hne := nonempty_shardingFeasibleSet_appendixD
  have hg := isSurrogateOptimizer_extremeSurrogateOptimizer _ hcomp hne
  exact ⟨hne, ⟨_, hg, surrogateOptimizer_mem hg⟩,
    not_mem_shardingFeasibleSet_appendixD_of_split_small⟩

end EmbeddingTableSharding

section InversePhotonicDesign

/-- The 5-pixel 3-by-3 cross fabrication brush centered at the origin in `ℤ × ℤ`. -/
def crossBrush3x3 : Set (ℤ × ℤ) :=
  {(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)}

/-- Characterization of `crossBrush3x3` as the discrete `ℓ¹` unit ball `{q | |q.1| + |q.2| ≤ 1}`. -/
lemma mem_crossBrush3x3_iff (q : ℤ × ℤ) :
    q ∈ crossBrush3x3 ↔ |q.1| + |q.2| ≤ 1 := by
  rcases q with ⟨x, y⟩
  simp only [crossBrush3x3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    Int.abs_eq_natAbs]
  omega

/-- A subset `S ⊆ ℤ × ℤ` is an exact union of 3-by-3 cross brushes if there exists a set of brush
centers `C ⊆ ℤ × ℤ` whose translated `crossBrush3x3` shapes have union `S`. -/
def IsExactCrossBrushUnion (S : Set (ℤ × ℤ)) : Prop :=
  ∃ C : Set (ℤ × ℤ), S = ⋃ c ∈ C, (fun q ↦ (c.1 + q.1, c.2 + q.2)) '' crossBrush3x3

/-- Unfolding lemma for `IsExactCrossBrushUnion`. -/
lemma isExactCrossBrushUnion_def (S : Set (ℤ × ℤ)) :
    IsExactCrossBrushUnion S ↔
      ∃ C : Set (ℤ × ℤ), S = ⋃ c ∈ C, (fun q ↦ (c.1 + q.1, c.2 + q.2)) '' crossBrush3x3 := by
  unfold IsExactCrossBrushUnion; rfl

private lemma isExactCrossBrushUnion_iff_forall_mem (S : Set (ℤ × ℤ)) :
    IsExactCrossBrushUnion S ↔
      ∀ p ∈ S, ∃ c : ℤ × ℤ,
        p ∈ (fun q ↦ (c.1 + q.1, c.2 + q.2)) '' crossBrush3x3 ∧
          (fun q ↦ (c.1 + q.1, c.2 + q.2)) '' crossBrush3x3 ⊆ S := by
  refine ⟨?_, fun h ↦ ⟨{c | (fun q ↦ (c.1 + q.1, c.2 + q.2)) '' crossBrush3x3 ⊆ S}, ?_⟩⟩
  · rintro ⟨C, rfl⟩ p hp
    simp only [Set.mem_iUnion, exists_prop] at hp
    obtain ⟨c, hcC, hpc⟩ := hp
    exact ⟨c, hpc, fun _ hz ↦ Set.mem_biUnion hcC hz⟩
  · ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hp ↦ by obtain ⟨c, hpc, hcS⟩ := h p hp; exact ⟨c, hcS, hpc⟩,
      fun ⟨c, hcS, hpc⟩ ↦ hcS hpc⟩

/-- Negative fabrication check: an isolated single-pixel island `{(0, 0)}` cannot be expressed as a
union of 3-by-3 cross brushes. -/
theorem not_isExactCrossBrushUnion_singleton_zero :
    ¬ IsExactCrossBrushUnion {(0, 0)} := by
  intro h
  obtain ⟨c, _, hc_sub⟩ := (isExactCrossBrushUnion_iff_forall_mem _).mp h (0, 0) (by simp)
  have hc0 : (c.1, c.2) ∈ ({(0, 0)} : Set (ℤ × ℤ)) :=
    hc_sub ⟨(0, 0), by simp [crossBrush3x3], by simp⟩
  have hc1 : (c.1 + 1, c.2) ∈ ({(0, 0)} : Set (ℤ × ℤ)) :=
    hc_sub ⟨(1, 0), by simp [crossBrush3x3], by simp⟩
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hc0 hc1
  omega

/-- Every discrete left half-plane `{p : ℤ × ℤ | p.1 < k}` is an exact union of 3-by-3 cross
brushes. -/
theorem isExactCrossBrushUnion_halfspace_lt (k : ℤ) :
    IsExactCrossBrushUnion {p : ℤ × ℤ | p.1 < k} := by
  rw [isExactCrossBrushUnion_iff_forall_mem]
  rintro ⟨x, y⟩ (hx : x < k)
  by_cases hxk : x ≤ k - 2
  · refine ⟨(x, y), ⟨(0, 0), by simp [crossBrush3x3], by simp⟩, ?_⟩
    rintro _ ⟨⟨q₁, q₂⟩, hq, rfl⟩
    simp only [crossBrush3x3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
    change x + q₁ < k; omega
  · refine ⟨(k - 2, y), ⟨(1, 0), by simp [crossBrush3x3], by simp; omega⟩, ?_⟩
    rintro _ ⟨⟨q₁, q₂⟩, hq, rfl⟩
    simp only [crossBrush3x3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
    change k - 2 + q₁ < k; omega

/-- Every discrete right half-plane `{p : ℤ × ℤ | p.1 < k}ᶜ = {p : ℤ × ℤ | k ≤ p.1}` is an exact
union of 3-by-3 cross brushes. -/
theorem isExactCrossBrushUnion_halfspace_ge (k : ℤ) :
    IsExactCrossBrushUnion {p : ℤ × ℤ | p.1 < k}ᶜ := by
  rw [isExactCrossBrushUnion_iff_forall_mem]
  rintro ⟨x, y⟩ hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx
  by_cases hxk : k + 1 ≤ x
  · refine ⟨(x, y), ⟨(0, 0), by simp [crossBrush3x3], by simp⟩, ?_⟩
    rintro _ ⟨⟨q₁, q₂⟩, hq, rfl⟩
    simp only [crossBrush3x3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]; omega
  · refine ⟨(k + 1, y), ⟨(-1, 0), by simp [crossBrush3x3], by simp; omega⟩, ?_⟩
    rintro _ ⟨⟨q₁, q₂⟩, hq, rfl⟩
    simp only [crossBrush3x3, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hq
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]; omega

/-- Feasible region `photonicFeasibleSet H W` on an `H × W` design rectangle: binary pixel arrays
induced by partitions `F ⊔ Fᶜ = ℤ × ℤ` where both the filled pixel set `F` and the void pixel set
`Fᶜ` are exact unions of 3-by-3 cross brushes. -/
def photonicFeasibleSet (H W : ℕ) : Set (EuclideanSpace ℝ (Fin H × Fin W)) :=
  {x | (∀ p : Fin H × Fin W, x p = 0 ∨ x p = 1) ∧
    ∃ F : Set (ℤ × ℤ), IsExactCrossBrushUnion F ∧ IsExactCrossBrushUnion Fᶜ ∧
      ∀ p : Fin H × Fin W, x p = 1 ↔ ((p.1 : ℤ), (p.2 : ℤ)) ∈ F}

@[simp]
lemma mem_photonicFeasibleSet_iff (H W : ℕ) (x : EuclideanSpace ℝ (Fin H × Fin W)) :
    x ∈ photonicFeasibleSet H W ↔
      (∀ p : Fin H × Fin W, x p = 0 ∨ x p = 1) ∧
      ∃ F : Set (ℤ × ℤ), IsExactCrossBrushUnion F ∧ IsExactCrossBrushUnion Fᶜ ∧
        ∀ p : Fin H × Fin W, x p = 1 ↔ ((p.1 : ℤ), (p.2 : ℤ)) ∈ F := by
  unfold photonicFeasibleSet; rfl

/-- Every feasible photonic design is an extreme point of the convex hull of
`photonicFeasibleSet H W`. -/
theorem photonicFeasibleSet_subset_extremePoints (H W : ℕ) :
    photonicFeasibleSet H W ⊆ (convexHull ℝ (photonicFeasibleSet H W)).extremePoints ℝ := by
  refine fun _ hx ↦ mem_extremePoints_convexHull_of_binary ?_ hx
  exact fun _ hz ↦ hz.1

/-- `photonicFeasibleSet H W` is finite. -/
theorem finite_photonicFeasibleSet (H W : ℕ) :
    (photonicFeasibleSet H W).Finite :=
  finite_of_binary fun _ hx ↦ hx.1

/-- `photonicFeasibleSet H W` is compact. -/
theorem isCompact_photonicFeasibleSet (H W : ℕ) :
    IsCompact (photonicFeasibleSet H W) :=
  isCompact_of_binary fun _ hx ↦ hx.1

/-- Split waveguide binary design on `Fin H × Fin W` with filled pixels on rows `< k` and void
pixels on rows `≥ k`. -/
noncomputable def splitWaveguideDesign (H W k : ℕ) : EuclideanSpace ℝ (Fin H × Fin W) :=
  WithLp.toLp 2 (fun p : Fin H × Fin W ↦ if (p.1 : ℕ) < k then 1 else 0)

@[simp]
lemma splitWaveguideDesign_apply (H W k : ℕ) (p : Fin H × Fin W) :
    splitWaveguideDesign H W k p = if (p.1 : ℕ) < k then 1 else 0 := by
  unfold splitWaveguideDesign; rfl

/-- Every `splitWaveguideDesign H W k` satisfies the 3-by-3 cross fabrication constraint on both
filled and void regions. -/
theorem splitWaveguideDesign_mem_photonicFeasibleSet (H W k : ℕ) :
    splitWaveguideDesign H W k ∈ photonicFeasibleSet H W := by
  rw [mem_photonicFeasibleSet_iff]
  refine ⟨fun p ↦ ?_, {p : ℤ × ℤ | p.1 < (k : ℤ)}, isExactCrossBrushUnion_halfspace_lt k,
    isExactCrossBrushUnion_halfspace_ge k, fun p ↦ by simp [splitWaveguideDesign_apply]⟩
  by_cases hp : (p.1 : ℕ) < k <;> simp [hp]

/-- `photonicFeasibleSet H W` is nonempty for all grid dimensions `H, W`. -/
theorem nonempty_photonicFeasibleSet (H W : ℕ) :
    (photonicFeasibleSet H W).Nonempty :=
  ⟨splitWaveguideDesign H W 0, splitWaveguideDesign_mem_photonicFeasibleSet H W 0⟩

/-- Nontrivial split waveguide feasibility: for any split index `1 ≤ k ∧ k < H` on a grid of
positive width `0 < W`, `splitWaveguideDesign H W k` is a manufacturable design in
`photonicFeasibleSet H W` containing both filled (`1`) and void (`0`) pixels. -/
theorem exists_nontrivial_split_photonicFeasibleSet {H W k : ℕ}
    (hk1 : 1 ≤ k) (hkH : k < H) (hW : 0 < W) :
    ∃ x ∈ photonicFeasibleSet H W,
      (∃ p₁ : Fin H × Fin W, x p₁ = 1) ∧ (∃ p₀ : Fin H × Fin W, x p₀ = 0) := by
  refine ⟨splitWaveguideDesign H W k, splitWaveguideDesign_mem_photonicFeasibleSet H W k,
    ⟨(⟨0, by omega⟩, ⟨0, hW⟩), ?_⟩, ⟨(⟨k, hkH⟩, ⟨0, hW⟩), by simp [splitWaveguideDesign_apply]⟩⟩
  simp [splitWaveguideDesign_apply]; omega

end InversePhotonicDesign

section NonlinearRoutePlanning

/-- Finset of graph edges in `G.edgeSet` traversed by a walk `p : G.Walk s t`. -/
def pathEdgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) : Finset G.edgeSet :=
  (p.edges.attach.map fun e ↦ ⟨e.1, p.edges_subset_edgeSet e.2⟩).toFinset

@[simp]
lemma mem_pathEdgeFinset_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (e : G.edgeSet) :
    e ∈ pathEdgeFinset p ↔ (e : Sym2 V) ∈ p.edges := by
  simp only [pathEdgeFinset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
    Subtype.ext_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun he ↦ ⟨⟨e.1, he⟩, rfl⟩⟩

/-- On a simple `s`–`t` path `p`, `pathEdgeFinset p` has cardinality equal to `p.length` (no edge
is traversed more than once). -/
theorem card_pathEdgeFinset_of_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    {p : G.Walk s t} (hp : p.IsPath) :
    (pathEdgeFinset p).card = p.length := by
  unfold pathEdgeFinset
  have hnodup : (p.edges.attach.map fun e ↦
      (⟨e.1, p.edges_subset_edgeSet e.2⟩ : G.edgeSet)).Nodup :=
    List.Nodup.map (fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab))
      hp.isTrail.edges_nodup.attach
  rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_attach, p.length_edges]

/-- Random travel time along a walk `p : G.Walk s t` under random edge weights `tEdge`. -/
def pathTravelTime {V Ω : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (tEdge : G.edgeSet → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ e ∈ pathEdgeFinset p, tEdge e ω

/-- Unfolding lemma for `pathTravelTime`. -/
lemma pathTravelTime_def {V Ω : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (tEdge : G.edgeSet → Ω → ℝ) (ω : Ω) :
    pathTravelTime p tEdge ω = ∑ e ∈ pathEdgeFinset p, tEdge e ω := by
  unfold pathTravelTime; rfl

/-- Mean travel time `∑_{e ∈ p} μ_e` along a walk `p : G.Walk s t`. -/
def pathMean {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (μ : G.edgeSet → ℝ) : ℝ :=
  ∑ e ∈ pathEdgeFinset p, μ e

/-- Unfolding lemma for `pathMean`. -/
lemma pathMean_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (μ : G.edgeSet → ℝ) :
    pathMean p μ = ∑ e ∈ pathEdgeFinset p, μ e := by
  unfold pathMean; rfl

/-- Travel-time variance `∑_{e ∈ p} σ_e²` along a walk `p : G.Walk s t`. -/
def pathVariance {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (σSq : G.edgeSet → ℝ≥0) : ℝ≥0 :=
  ∑ e ∈ pathEdgeFinset p, σSq e

/-- Unfolding lemma for `pathVariance`. -/
lemma pathVariance_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (σSq : G.edgeSet → ℝ≥0) :
    pathVariance p σSq = ∑ e ∈ pathEdgeFinset p, σSq e := by
  unfold pathVariance; rfl

/-- Cumulative distribution function `Φ` of the standard Gaussian distribution `N(0, 1)`. -/
noncomputable def standardGaussianCDF : ℝ → ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

/-- Unfolding lemma for `standardGaussianCDF`. -/
lemma standardGaussianCDF_def (z : ℝ) :
    standardGaussianCDF z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by
  unfold standardGaussianCDF; rfl

/-- If `s ≠ t` and every edge has strictly positive variance (`σSq e ≠ 0`), then any `s`–`t` walk
`p` has nonzero total variance `pathVariance p σSq ≠ 0`. -/
theorem pathVariance_ne_zero_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (hst : s ≠ t) (p : G.Walk s t) {σSq : G.edgeSet → ℝ≥0}
    (hσ : ∀ e : G.edgeSet, σSq e ≠ 0) :
    pathVariance p σSq ≠ 0 := by
  obtain ⟨w, hadj, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hst p
  let e₀ : G.edgeSet := ⟨s(s, w), hadj⟩
  have he₀ : e₀ ∈ pathEdgeFinset (.cons hadj p') := by simp [e₀]
  have hle : σSq e₀ ≤ pathVariance (.cons hadj p') σSq :=
    Finset.single_le_sum (fun _ _ ↦ zero_le) he₀
  exact ((pos_iff_ne_zero.mpr (hσ e₀)).trans_le hle).ne'

private lemma hasLaw_finset_sum_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μ : ι → ℝ} {σSq : ι → ℝ≥0}
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hLaw : ∀ i : ι,
      ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal (μ i) (σSq i)) P)
    (S : Finset ι) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ i ∈ S, X i ω)
      (ProbabilityTheory.gaussianReal (∑ i ∈ S, μ i) (∑ i ∈ S, σSq i)) P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, ProbabilityTheory.gaussianReal_zero_var]
  | @insert a s ha ih =>
    have hind : ProbabilityTheory.IndepFun (∑ j ∈ s, X j) (X a) P :=
      hIndep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hLaw i).aemeasurable) ha
    have hsum_fn : (∑ j ∈ s, X j) = fun ω ↦ ∑ j ∈ s, X j ω :=
      funext fun ω ↦ Finset.sum_apply ω s X
    rw [hsum_fn] at hind
    have hmap : P.map (X a + fun ω ↦ ∑ j ∈ s, X j ω) =
        ProbabilityTheory.gaussianReal (μ a + ∑ j ∈ s, μ j) (σSq a + ∑ j ∈ s, σSq j) :=
      ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind.symm (hLaw a) ih
    have hfn_insert : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = X a + fun ω ↦ ∑ j ∈ s, X j ω :=
      funext fun ω ↦ Finset.sum_insert ha
    refine ⟨hfn_insert ▸ (hLaw a).aemeasurable.add ih.aemeasurable, ?_⟩
    rw [hfn_insert, Finset.sum_insert ha, Finset.sum_insert ha, hmap]

/-- Under independent Gaussian edge travel times `tEdge e ~ N(μ e, σSq e)`, the total travel time
`pathTravelTime p tEdge` along `p` has Gaussian law `N(pathMean p μ, pathVariance p σSq)`. -/
theorem hasLaw_pathTravelTime {V Ω : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {tEdge : G.edgeSet → Ω → ℝ} {μ : G.edgeSet → ℝ} {σSq : G.edgeSet → ℝ≥0}
    (hIndep : ProbabilityTheory.iIndepFun tEdge P)
    (hLaw : ∀ e : G.edgeSet,
      ProbabilityTheory.HasLaw (tEdge e) (ProbabilityTheory.gaussianReal (μ e) (σSq e)) P) :
    ProbabilityTheory.HasLaw (pathTravelTime p tEdge)
      (ProbabilityTheory.gaussianReal (pathMean p μ) (pathVariance p σSq)) P :=
  hasLaw_finset_sum_gaussianReal hIndep hLaw (pathEdgeFinset p)

/-- Nonlinear route-planning arrival probability formula: for independent Gaussian edge travel times
`tEdge e ~ N(μ e, σSq e)` and nonzero path variance `pathVariance p σSq ≠ 0`, the probability of
arriving on or before deadline `T` equals `Φ((T - pathMean p μ) / √(pathVariance p σSq))`. -/
theorem routeArrivalProb_eq_standardGaussianCDF {V Ω : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s t : V} (p : G.Walk s t) [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {tEdge : G.edgeSet → Ω → ℝ} {μ : G.edgeSet → ℝ}
    {σSq : G.edgeSet → ℝ≥0} (hIndep : ProbabilityTheory.iIndepFun tEdge P)
    (hLaw : ∀ e : G.edgeSet,
      ProbabilityTheory.HasLaw (tEdge e) (ProbabilityTheory.gaussianReal (μ e) (σSq e)) P)
    (hv : pathVariance p σSq ≠ 0) (T : ℝ) :
    P.real {ω | pathTravelTime p tEdge ω ≤ T} =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((T - pathMean p μ) / √(pathVariance p σSq : ℝ)) := by
  have hPath := hasLaw_pathTravelTime p hIndep hLaw
  have hv_pos : 0 < (pathVariance p σSq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_pos : 0 < √(pathVariance p σSq : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hCentered : ProbabilityTheory.HasLaw
      (fun ω ↦ pathTravelTime p tEdge ω - pathMean p μ)
      (ProbabilityTheory.gaussianReal 0 (pathVariance p σSq)) P := by
    simpa using ProbabilityTheory.gaussianReal_sub_const hPath (pathMean p μ)
  have hSq : NNReal.mk (√(pathVariance p σSq : ℝ) ^ 2) (sq_nonneg _) = pathVariance p σSq := by
    ext; exact Real.sq_sqrt (pathVariance p σSq).coe_nonneg
  have hStd : ProbabilityTheory.HasLaw
      (fun ω ↦ (pathTravelTime p tEdge ω - pathMean p μ) / √(pathVariance p σSq : ℝ))
      (ProbabilityTheory.gaussianReal 0 1) P := by
    have hdiv := ProbabilityTheory.gaussianReal_div_const hCentered √(pathVariance p σSq : ℝ)
    rw [zero_div, hSq, div_self hv] at hdiv
    exact hdiv
  let z : ℝ := (T - pathMean p μ) / √(pathVariance p σSq : ℝ)
  have hevent : {ω : Ω | pathTravelTime p tEdge ω ≤ T} =
      (fun ω ↦ (pathTravelTime p tEdge ω - pathMean p μ) / √(pathVariance p σSq : ℝ)) ⁻¹'
        Set.Iic z := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, z]
    rw [div_le_div_iff_of_pos_right hsqrt_pos, sub_le_sub_iff_right]
  rw [ProbabilityTheory.cdf_eq_real, ← hStd.map_eq, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def,
    MeasureTheory.Measure.map_apply_of_aemeasurable hStd.aemeasurable measurableSet_Iic, hevent]

/-- Specialization of `routeArrivalProb_eq_standardGaussianCDF` when `s ≠ t` and every edge has
nonzero variance (`∀ e, σSq e ≠ 0`), automatically discharging `pathVariance p σSq ≠ 0`. -/
theorem routeArrivalProb_eq_standardGaussianCDF_of_ne {V Ω : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s t : V} (hst : s ≠ t) (p : G.Walk s t) [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {tEdge : G.edgeSet → Ω → ℝ}
    {μ : G.edgeSet → ℝ} {σSq : G.edgeSet → ℝ≥0}
    (hIndep : ProbabilityTheory.iIndepFun tEdge P)
    (hLaw : ∀ e : G.edgeSet,
      ProbabilityTheory.HasLaw (tEdge e) (ProbabilityTheory.gaussianReal (μ e) (σSq e)) P)
    (hσ : ∀ e : G.edgeSet, σSq e ≠ 0) (T : ℝ) :
    P.real {ω | pathTravelTime p tEdge ω ≤ T} =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((T - pathMean p μ) / √(pathVariance p σSq : ℝ)) :=
  routeArrivalProb_eq_standardGaussianCDF p hIndep hLaw (pathVariance_ne_zero_of_ne hst p hσ) T

/-- Binary edge-incidence vector in `EuclideanSpace ℝ G.edgeSet` of a walk `p : G.Walk s t`. -/
noncomputable def pathIncidenceVec {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) : EuclideanSpace ℝ G.edgeSet :=
  WithLp.toLp 2 (fun e : G.edgeSet ↦ if e ∈ pathEdgeFinset p then 1 else 0)

@[simp]
lemma pathIncidenceVec_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (e : G.edgeSet) :
    pathIncidenceVec p e = if e ∈ pathEdgeFinset p then 1 else 0 := by
  unfold pathIncidenceVec; rfl

/-- Evaluating a linear surrogate edge-cost vector `cHat` on `pathIncidenceVec p` equals the total
surrogate length `∑_{e ∈ p} cHat e` minimized by shortest-path solvers. -/
theorem inner_pathIncidenceVec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {s t : V} (cHat : EuclideanSpace ℝ G.edgeSet) (p : G.Walk s t) :
    ⟪cHat, pathIncidenceVec p⟫_ℝ = ∑ e ∈ pathEdgeFinset p, cHat e := by
  rw [PiLp.inner_apply]
  simp only [pathIncidenceVec_apply, RCLike.inner_apply, conj_trivial, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- Feasible region `Ω(G, s, t)` of binary edge-incidence vectors of simple `s`–`t` paths in `G`. -/
def stPathFeasibleSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s t : V) :
    Set (EuclideanSpace ℝ G.edgeSet) :=
  {x | ∃ p : G.Walk s t, p.IsPath ∧ x = pathIncidenceVec p}

/-- Unfolding lemma for `stPathFeasibleSet`. -/
lemma stPathFeasibleSet_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s t : V) :
    stPathFeasibleSet G s t = {x | ∃ p : G.Walk s t, p.IsPath ∧ x = pathIncidenceVec p} := by
  unfold stPathFeasibleSet; rfl

@[simp]
lemma mem_stPathFeasibleSet_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s t : V)
    (x : EuclideanSpace ℝ G.edgeSet) :
    x ∈ stPathFeasibleSet G s t ↔ ∃ p : G.Walk s t, p.IsPath ∧ x = pathIncidenceVec p :=
  Iff.rfl

/-- Every `s`–`t` path edge-incidence vector is an extreme point of the convex hull of
`stPathFeasibleSet G s t`. -/
theorem stPathFeasibleSet_subset_extremePoints {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (s t : V) :
    stPathFeasibleSet G s t ⊆ (convexHull ℝ (stPathFeasibleSet G s t)).extremePoints ℝ := by
  refine fun _ hx ↦ mem_extremePoints_convexHull_of_binary (fun z hz e ↦ ?_) hx
  obtain ⟨p, _, rfl⟩ := hz
  by_cases he : (e : Sym2 V) ∈ p.edges <;> simp [he]

/-- On any graph with finitely many edges, `stPathFeasibleSet G s t` is compact. -/
theorem isCompact_stPathFeasibleSet {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Finite G.edgeSet] (s t : V) :
    IsCompact (stPathFeasibleSet G s t) := by
  refine isCompact_of_binary fun z hz e ↦ ?_
  obtain ⟨p, _, rfl⟩ := hz
  by_cases he : (e : Sym2 V) ∈ p.edges <;> simp [he]

/-- Canonical product probability measure `∏_e N(μ_e, σ_e²)` on the sample space `G.edgeSet → ℝ` of
edge travel-time realizations for a finite-edge graph `G`. -/
noncomputable def edgeGaussianProductMeasure {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (μ : G.edgeSet → ℝ) (σSq : G.edgeSet → ℝ≥0) : Measure (G.edgeSet → ℝ) :=
  Measure.pi fun e : G.edgeSet ↦ ProbabilityTheory.gaussianReal (μ e) (σSq e)

/-- Unfolding lemma for `edgeGaussianProductMeasure`. -/
lemma edgeGaussianProductMeasure_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (μ : G.edgeSet → ℝ) (σSq : G.edgeSet → ℝ≥0) :
    edgeGaussianProductMeasure G μ σSq =
      Measure.pi fun e : G.edgeSet ↦ ProbabilityTheory.gaussianReal (μ e) (σSq e) := by
  unfold edgeGaussianProductMeasure; rfl

/-- `edgeGaussianProductMeasure G μ σSq` is a probability measure. -/
instance instIsProbabilityMeasureEdgeGaussianProduct {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (μ : G.edgeSet → ℝ) (σSq : G.edgeSet → ℝ≥0) :
    IsProbabilityMeasure (edgeGaussianProductMeasure G μ σSq) := by
  unfold edgeGaussianProductMeasure; infer_instance

/-- Coordinate projections `ω ↦ ω e` are mutually independent under `edgeGaussianProductMeasure`. -/
theorem iIndepFun_edgeCoord {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (μ : G.edgeSet → ℝ) (σSq : G.edgeSet → ℝ≥0) :
    ProbabilityTheory.iIndepFun (fun (e : G.edgeSet) (ω : G.edgeSet → ℝ) ↦ ω e)
      (edgeGaussianProductMeasure G μ σSq) :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Each coordinate projection `ω ↦ ω e` has Gaussian law `N(μ e, σSq e)` under
`edgeGaussianProductMeasure`. -/
theorem hasLaw_edgeCoord {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (μ : G.edgeSet → ℝ) (σSq : G.edgeSet → ℝ≥0) (e : G.edgeSet) :
    ProbabilityTheory.HasLaw (fun ω : G.edgeSet → ℝ ↦ ω e)
      (ProbabilityTheory.gaussianReal (μ e) (σSq e))
      (edgeGaussianProductMeasure G μ σSq) :=
  ⟨(measurable_pi_apply e).aemeasurable,
    (MeasureTheory.measurePreserving_eval
      (fun e' : G.edgeSet ↦ ProbabilityTheory.gaussianReal (μ e') (σSq e')) e).map_eq⟩

/-- Concrete 2-hop walk `0 → 1 → 2` in `SimpleGraph.completeGraph (Fin 3)` for non-vacuous
verification of the stochastic route-planning model. -/
def twoHopExampleWalk : (SimpleGraph.completeGraph (Fin 3)).Walk 0 2 :=
  SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (SimpleGraph.completeGraph (Fin 3)).Adj 1 2)
      SimpleGraph.Walk.nil)

/-- `twoHopExampleWalk` is a simple `0`–`2` path in `SimpleGraph.completeGraph (Fin 3)`. -/
theorem isPath_twoHopExampleWalk : twoHopExampleWalk.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]; decide

/-- Concrete intended-domain verification for stochastic route planning: on
`SimpleGraph.completeGraph (Fin 3)` equipped with the product probability measure of independent
`N(1, 1)` edge travel times, the 2-hop path `0 → 1 → 2` satisfies all hypotheses of
`routeArrivalProb_eq_standardGaussianCDF` with mean `2`, variance `2`, and arrival probability
`Φ((T - 2) / √2)`. -/
theorem twoHopRouteArrivalProb_eq (T : ℝ) :
    let G := SimpleGraph.completeGraph (Fin 3)
    let P := edgeGaussianProductMeasure G (fun _ ↦ 1) (fun _ ↦ 1)
    let tEdge : G.edgeSet → (G.edgeSet → ℝ) → ℝ := fun e ω ↦ ω e
    twoHopExampleWalk.IsPath ∧
      ProbabilityTheory.iIndepFun tEdge P ∧
      (∀ e : G.edgeSet,
        ProbabilityTheory.HasLaw (tEdge e) (ProbabilityTheory.gaussianReal 1 1) P) ∧
      pathVariance twoHopExampleWalk (fun _ ↦ (1 : ℝ≥0)) = 2 ∧
      P.real {ω | pathTravelTime twoHopExampleWalk tEdge ω ≤ T} =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((T - 2) / √2) := by
  intro G P tEdge
  have hIndep := iIndepFun_edgeCoord G (fun _ ↦ 1) (fun _ ↦ 1)
  have hLaw := hasLaw_edgeCoord G (fun _ ↦ 1) (fun _ ↦ 1)
  have hcard : (pathEdgeFinset twoHopExampleWalk).card = 2 := by
    rw [card_pathEdgeFinset_of_isPath isPath_twoHopExampleWalk]; rfl
  have hMean : pathMean twoHopExampleWalk (fun _ ↦ (1 : ℝ)) = 2 := by simp [pathMean, hcard]
  have hVar : pathVariance twoHopExampleWalk (fun _ ↦ (1 : ℝ≥0)) = 2 := by
    simp [pathVariance, hcard]
  have hProb := routeArrivalProb_eq_standardGaussianCDF_of_ne (by decide : (0 : Fin 3) ≠ 2)
    twoHopExampleWalk hIndep hLaw (fun _ ↦ one_ne_zero) T
  rw [hMean, hVar] at hProb
  norm_num at hProb
  exact ⟨isPath_twoHopExampleWalk, hIndep, hLaw, hVar, hProb⟩

end NonlinearRoutePlanning

end Papers.arxiv_2210_12547
