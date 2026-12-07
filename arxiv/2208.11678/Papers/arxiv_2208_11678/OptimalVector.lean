module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wouter Kager, "A Short Simple Proof of Closedness of Convex Cones and Farkas' Lemma",
arXiv:2208.11678, https://arxiv.org/abs/2208.11678. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Optimal Vectors and Closedness of Finitely Generated Convex Cones

Formalization of the optimal-vector construction, the Bolzano--Weierstrass closedness lemma, and the
Bonnans--Shapiro uniform lower-bound remark in Wouter Kager, *A Short Simple Proof of Closedness of
Convex Cones and Farkas' Lemma* (`arXiv:2208.11678v2`).

Given a real `m × n` matrix `A`, a vector `u ∈ [0, 1] ^ n` with `‖u‖ = 1` is called *optimal* for
`A` if there is no vector `z ∈ ℝ₊ ^ n` satisfying `A z = A u` with strictly fewer non-zero
components than `u`. Every point in the cone `K = {A x | x ∈ ℝ₊ ^ n}` can be represented as
`λ • A u` with `λ ≥ 0` and `u` optimal (whenever `A ≠ 0`). Applying Bolzano--Weierstrass to a
sequence of optimal vectors yields `A u₀ ≠ 0` for any subsequential limit `u₀`, proving both
closedness of `K` and strict positivity of `inf {‖A u‖ | IsOptimal A u}` when `A ≠ 0`.

## Main declarations

- `Papers.arxiv_2208_11678.colVec`, `Papers.arxiv_2208_11678.colVec_def`,
  `Papers.arxiv_2208_11678.colVec_apply`,
  `Papers.arxiv_2208_11678.toEuclideanLin_eq_sum_colVec`:
  columns of `A` in `EuclideanSpace ℝ (Fin m)` and expansion of `A.toEuclideanLin`.
- `Papers.arxiv_2208_11678.nonnegOrthant`, `Papers.arxiv_2208_11678.unitCube`: the nonnegative
  orthant and unit cube in `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2208_11678.matrixCone`, `Papers.arxiv_2208_11678.matrixCone_def`,
  `Papers.arxiv_2208_11678.mem_matrixCone_iff`,
  `Papers.arxiv_2208_11678.coe_pointedCone_hull_colVec`: the finitely generated convex cone
  `{A x | x ∈ nonnegOrthant n}` and its identification with
  `PointedCone.hull ℝ (Set.range (colVec A))`.
- `Papers.arxiv_2208_11678.supportCard`, `Papers.arxiv_2208_11678.supportCard_eq_card_filter`,
  `Papers.arxiv_2208_11678.IsOptimal`, `Papers.arxiv_2208_11678.isOptimal_def`,
  `Papers.arxiv_2208_11678.isOptimal_iff`,
  `Papers.arxiv_2208_11678.isOptimal_iff_not_exists_lt`,
  `Papers.arxiv_2208_11678.exists_unitCube_norm_one_not_isOptimal`: number of nonzero coordinates,
  optimal vectors, and positive/negative optimality benchmark.
- `Papers.arxiv_2208_11678.map_ne_zero_of_isOptimal`,
  `Papers.arxiv_2208_11678.exists_optimal_of_ne_zero`,
  `Papers.arxiv_2208_11678.exists_optimal_representation`: representation `v = λ • A u` via
  optimal vectors.
- `Papers.arxiv_2208_11678.map_limit_ne_zero_of_isOptimal_seq`: any limit of optimal vectors has
  nonzero image under `A`.
- `Papers.arxiv_2208_11678.mem_matrixCone_of_tendsto`,
  `Papers.arxiv_2208_11678.isClosed_matrixCone`,
  `Papers.arxiv_2208_11678.isClosed_pointedCone_hull_colVec`: closedness of the finitely generated
  cone `matrixCone A` and `PointedCone.hull ℝ (Set.range (colVec A))`.
- `Papers.arxiv_2208_11678.pos_sInf_norm_image_isOptimal`,
  `Papers.arxiv_2208_11678.exists_pos_le_norm_of_isOptimal`: strict positivity of the infimum of
  `‖A u‖` over optimal vectors `u` when `A ≠ 0`.

## Source correspondence

- `main.tex` (lines 32–36, 62–72): matrix columns, convex cone `K`,
  definition of optimal vector, `A u ≠ 0`, and decomposition `v = λ A u`.
- `main.tex` (lines 73–93): Lemma (sequential closedness of `K`).
- `main.tex` (lines 144–149): Remark 2 (Bonnans--Shapiro lower
  bound `inf_{u optimal} ‖A u‖ > 0`).

## Formalization notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2208_11678

/-- The `j`-th column vector of an `m × n` real matrix `A` in `EuclideanSpace ℝ (Fin m)`. -/
def colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ A i j)

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colVec A j = WithLp.toLp 2 (fun i ↦ A i j) :=
  rfl

/-- Coordinate evaluation of a column vector `colVec A j`. -/
@[simp, grind =]
lemma colVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    colVec A j i = A i j :=
  rfl

/-- If a matrix `A` is nonzero, then some column vector `colVec A j` is nonzero. -/
theorem exists_colVec_ne_zero_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) : ∃ j : Fin n, colVec A j ≠ 0 := by
  by_contra h
  push Not at h
  apply hA
  ext i j
  have hj : colVec A j i = (0 : EuclideanSpace ℝ (Fin m)) i :=
    congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) (h j)
  simpa [colVec_apply] using hj

/-- Expansion of `A.toEuclideanLin x` as the linear combination of the columns of `A`. -/
theorem toEuclideanLin_eq_sum_colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin x = ∑ j : Fin n, x j • colVec A j := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, colVec_apply, mul_comm]

/-- The nonnegative orthant `ℝ₊ ^ n` in `EuclideanSpace ℝ (Fin n)`, as the carrier of the
canonical `ProperCone.nonnegOrthant (Fin n)`. -/
abbrev nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership characterization for `nonnegOrthant`. -/
lemma mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Zero lies in `nonnegOrthant n`. -/
lemma zero_mem_nonnegOrthant (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegOrthant n :=
  (ProperCone.nonnegOrthant (Fin n)).zero_mem

/-- Nonnegative scalar multiplication preserves `nonnegOrthant n`. -/
lemma smul_mem_nonnegOrthant {n : ℕ} {c : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hc : 0 ≤ c) (hx : x ∈ nonnegOrthant n) : c • x ∈ nonnegOrthant n :=
  (ProperCone.nonnegOrthant (Fin n)).toPointedCone.smul_mem hc hx

/-- Addition preserves `nonnegOrthant n`. -/
lemma add_mem_nonnegOrthant {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n) : x + y ∈ nonnegOrthant n :=
  (ProperCone.nonnegOrthant (Fin n)).add_mem hx hy

/-- The unit cube `[0, 1] ^ n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (n : ℕ) :
    unitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `unitCube`. -/
@[simp, grind =]
lemma mem_unitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
  Iff.rfl

/-- Every vector in `unitCube n` lies in `nonnegOrthant n`. -/
lemma unitCube_subset_nonnegOrthant (n : ℕ) : unitCube n ⊆ nonnegOrthant n :=
  fun _ hx i ↦ (hx i).1

/-- Standard basis vectors lie in `unitCube n`. -/
lemma single_one_mem_unitCube {n : ℕ} (j : Fin n) :
    EuclideanSpace.single j (1 : ℝ) ∈ unitCube n := by
  classical
  intro i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [EuclideanSpace.single, hij]

/-- The unit cube `unitCube n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have heq :
      unitCube n = (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm ''
        Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies]
    constructor
    · intro hx
      exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [heq]
  have hpi : IsCompact (Set.pi (Set.univ : Set (Fin n)) (fun _ ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hpi.image (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm.continuous

/-- The finitely generated convex cone `{A x | x ∈ nonnegOrthant n}` associated to `A`. -/
def matrixCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {v | ∃ x ∈ nonnegOrthant n, A.toEuclideanLin x = v}

/-- Definitional unfolding of `matrixCone`. -/
theorem matrixCone_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixCone A = {v : EuclideanSpace ℝ (Fin m) | ∃ x ∈ nonnegOrthant n, A.toEuclideanLin x = v} :=
  rfl

/-- Membership characterization for `matrixCone`. -/
@[simp, grind =]
lemma mem_matrixCone_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ matrixCone A ↔ ∃ x ∈ nonnegOrthant n, A.toEuclideanLin x = v :=
  Iff.rfl

/-- Zero lies in `matrixCone A`. -/
lemma zero_mem_matrixCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ matrixCone A :=
  ⟨0, zero_mem_nonnegOrthant n, map_zero _⟩

/-- Nonnegative scaling preserves `matrixCone A`. -/
lemma smul_mem_matrixCone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    {v : EuclideanSpace ℝ (Fin m)} (hc : 0 ≤ c) (hv : v ∈ matrixCone A) :
    c • v ∈ matrixCone A := by
  obtain ⟨x, hx, rfl⟩ := hv
  exact ⟨c • x, smul_mem_nonnegOrthant hc hx, map_smul _ _ _⟩

/-- Addition preserves `matrixCone A`. -/
lemma add_mem_matrixCone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v w : EuclideanSpace ℝ (Fin m)} (hv : v ∈ matrixCone A) (hw : w ∈ matrixCone A) :
    v + w ∈ matrixCone A := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, rfl⟩ := hw
  exact ⟨x + y, add_mem_nonnegOrthant hx hy, map_add _ _ _⟩

/-- The cone `matrixCone A` is convex over `ℝ`. -/
theorem convex_matrixCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Convex ℝ (matrixCone A) := by
  intro v hv w hw a b ha hb _
  exact add_mem_matrixCone (smul_mem_matrixCone ha hv) (smul_mem_matrixCone hb hw)

/-- Each column vector `colVec A j` lies in `matrixCone A`. -/
lemma colVec_mem_matrixCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colVec A j ∈ matrixCone A := by
  classical
  refine ⟨EuclideanSpace.single j (1 : ℝ),
    unitCube_subset_nonnegOrthant n (single_one_mem_unitCube j), ?_⟩
  rw [toEuclideanLin_eq_sum_colVec]
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- The pointed convex cone hull of the columns of `A` equals `matrixCone A`. -/
theorem coe_pointedCone_hull_colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (PointedCone.hull ℝ (Set.range (colVec A)) : Set (EuclideanSpace ℝ (Fin m))) =
      matrixCone A := by
  refine Set.Subset.antisymm ?_ ?_
  · let K : PointedCone ℝ (EuclideanSpace ℝ (Fin m)) :=
      PointedCone.ofConeComb (matrixCone A) ⟨0, zero_mem_matrixCone A⟩
        fun _ hx _ hy _ ha _ hb ↦
          add_mem_matrixCone (smul_mem_matrixCone ha hx) (smul_mem_matrixCone hb hy)
    have hsub : Set.range (colVec A) ⊆ (K : Set (EuclideanSpace ℝ (Fin m))) := by
      rintro _ ⟨j, rfl⟩
      exact colVec_mem_matrixCone A j
    exact Submodule.span_le.mpr hsub
  · rintro v ⟨x, hx, rfl⟩
    rw [toEuclideanLin_eq_sum_colVec]
    exact Submodule.sum_mem (PointedCone.hull ℝ (Set.range (colVec A))) fun j _ ↦
      (PointedCone.hull ℝ (Set.range (colVec A))).smul_mem (hx j)
        (PointedCone.subset_hull ⟨j, rfl⟩)

/-- Number of nonzero coordinates of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def supportCard {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  ({i : Fin n | x i ≠ 0}).ncard

/-- Definitional unfolding of `supportCard`. -/
theorem supportCard_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    supportCard x = ({i : Fin n | x i ≠ 0}).ncard :=
  rfl

/-- On `EuclideanSpace ℝ (Fin n)`, `supportCard x` equals the cardinality of the `Finset` of
coordinates where `x i ≠ 0`. -/
theorem supportCard_eq_card_filter {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    supportCard x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
  have hcoe :
      ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 : Finset (Fin n)) : Set (Fin n)) =
        {i : Fin n | x i ≠ 0} := by
    ext i
    simp
  rw [supportCard_def, ← hcoe, Set.ncard_coe_finset]

/-- The zero vector has zero nonzero coordinates. -/
@[simp]
lemma supportCard_zero (n : ℕ) : supportCard (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [supportCard_def]

/-- Nonzero scalar multiplication preserves `supportCard`. -/
lemma supportCard_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    supportCard (c • x) = supportCard x := by
  simp only [supportCard_def]
  congr 1
  ext i
  simp [hc]

/-- A vector has zero nonzero coordinates iff it is zero. -/
lemma supportCard_eq_zero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    supportCard x = 0 ↔ x = 0 := by
  simp only [supportCard_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    ext i
    simpa using h i
  · rintro rfl i
    simp

/-- A nonzero vector has strictly positive `supportCard`. -/
lemma supportCard_pos_of_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < supportCard x :=
  Nat.pos_of_ne_zero fun h ↦ hx (supportCard_eq_zero_iff.mp h)

/-- A vector `u ∈ [0, 1] ^ n` of Euclidean norm `1` is *optimal* for `A` if no nonnegative
vector `z` with `A z = A u` has fewer nonzero components than `u`. -/
def IsOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ unitCube n ∧ ‖u‖ = 1 ∧
    ∀ z ∈ nonnegOrthant n, A.toEuclideanLin z = A.toEuclideanLin u →
      supportCard u ≤ supportCard z

/-- Definitional unfolding of `IsOptimal`. -/
theorem isOptimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    IsOptimal A u ↔
      u ∈ unitCube n ∧ ‖u‖ = 1 ∧
        ∀ z ∈ nonnegOrthant n, A.toEuclideanLin z = A.toEuclideanLin u →
          supportCard u ≤ supportCard z :=
  Iff.rfl

/-- Characterization of `IsOptimal` matching the minimality condition. -/
@[simp, grind =]
lemma isOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} :
    IsOptimal A u ↔
      u ∈ unitCube n ∧ ‖u‖ = 1 ∧
        ∀ z ∈ nonnegOrthant n, A.toEuclideanLin z = A.toEuclideanLin u →
          supportCard u ≤ supportCard z :=
  Iff.rfl

/-- Negative formulation of `IsOptimal`: no `z ∈ nonnegOrthant n` with `A z = A u` has strictly
fewer nonzero coordinates than `u`. -/
theorem isOptimal_iff_not_exists_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} :
    IsOptimal A u ↔
      u ∈ unitCube n ∧ ‖u‖ = 1 ∧
        ¬ ∃ z ∈ nonnegOrthant n, A.toEuclideanLin z = A.toEuclideanLin u ∧
          supportCard z < supportCard u := by
  simp [isOptimal_def]

/-- Every optimal vector `u` for `A` satisfies `A u ≠ 0`. -/
theorem map_ne_zero_of_isOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : IsOptimal A u) :
    A.toEuclideanLin u ≠ 0 := by
  intro hzero
  obtain ⟨_, hnorm, hmin⟩ := isOptimal_iff.mp hu
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hnorm
  have hle : supportCard u ≤ supportCard (0 : EuclideanSpace ℝ (Fin n)) :=
    hmin 0 (zero_mem_nonnegOrthant n) (by simp [hzero])
  have hpos := supportCard_pos_of_ne_zero hu_ne
  rw [supportCard_zero] at hle
  omega

/-- Standard basis vector `EuclideanSpace.single j 1` is optimal whenever `colVec A j ≠ 0`. -/
lemma isOptimal_single {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hj : colVec A j ≠ 0) : IsOptimal A (EuclideanSpace.single j (1 : ℝ)) := by
  classical
  refine isOptimal_iff.mpr ⟨single_one_mem_unitCube j, ?_, ?_⟩
  · simp
  · intro z _ hz
    have hmap : A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) = colVec A j := by
      rw [toEuclideanLin_eq_sum_colVec]
      simp [EuclideanSpace.single, PiLp.single_apply]
    have hz_ne : z ≠ 0 := by
      intro hzero
      apply hj
      rw [← hmap, ← hz, hzero, map_zero]
    have hsupp_single : supportCard (EuclideanSpace.single j (1 : ℝ)) = 1 := by
      have hset :
          ({i : Fin n | (EuclideanSpace.single j (1 : ℝ)) i ≠ 0} : Set (Fin n)) = {j} := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [EuclideanSpace.single]
        · simp [EuclideanSpace.single, hij]
      rw [supportCard_def, hset, Set.ncard_singleton]
    rw [hsupp_single]
    exact supportCard_pos_of_ne_zero hz_ne

/-- Positive and negative benchmark for `IsOptimal`: there exist a nonzero `2 × 2` matrix `A`
with `colVec A 0 ≠ 0` and a unit vector `u ∈ unitCube 2` such that
`EuclideanSpace.single 0 1` is optimal for `A`, `A.toEuclideanLin u ≠ 0`, yet `u` is not optimal
for `A`. -/
theorem exists_unitCube_norm_one_not_isOptimal :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ colVec A 0 ≠ 0 ∧ IsOptimal A (EuclideanSpace.single 0 (1 : ℝ)) ∧
        u ∈ unitCube 2 ∧ ‖u‖ = 1 ∧ A.toEuclideanLin u ≠ 0 ∧ ¬ IsOptimal A u := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let s : ℝ := (Real.sqrt 2)⁻¹
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, s]
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hs_le_one : s ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    exact inv_le_one_of_one_le₀ h1
  have hs_sq : s ^ 2 = 2⁻¹ := by
    simp [s, inv_pow]
  have hcol0 : colVec A 0 ≠ 0 := by
    intro hzero
    have h0 : colVec A 0 0 = 0 := by rw [hzero]; rfl
    simp [colVec_apply, A] at h0
  have hA_ne : A ≠ 0 := by
    intro hzero
    apply hcol0
    ext i
    simp [colVec_apply, hzero]
  have hu_cube : u ∈ unitCube 2 := by
    intro i
    fin_cases i <;> exact ⟨hs_pos.le, hs_le_one⟩
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖u i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      have h0 : u 0 = s := rfl
      have h1 : u 1 = s := rfl
      rw [h0, h1, Real.norm_eq_abs, sq_abs, hs_sq]
      norm_num
    rw [hsum, Real.sqrt_one]
  have hAu_0 : (A.toEuclideanLin u) 0 = 2 * s := by
    rw [toEuclideanLin_eq_sum_colVec, Fin.sum_univ_two]
    have hu0 : u 0 = s := rfl
    have hu1 : u 1 = s := rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, colVec_apply, hu0, hu1, A,
      Matrix.of_apply, ↓reduceIte]
    ring
  have hAu_ne : A.toEuclideanLin u ≠ 0 := by
    intro hzero
    have h0 : (A.toEuclideanLin u) 0 = 0 := by rw [hzero]; rfl
    linarith [hAu_0, hs_pos]
  have hnot_opt : ¬ IsOptimal A u := by
    intro hopt
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * s, 0]
    have hz_nn : z ∈ nonnegOrthant 2 := by
      intro i
      fin_cases i
      · exact (mul_pos (by norm_num) hs_pos).le
      · exact le_rfl
    have hAz : A.toEuclideanLin z = A.toEuclideanLin u := by
      ext i
      rw [toEuclideanLin_eq_sum_colVec, toEuclideanLin_eq_sum_colVec, Fin.sum_univ_two,
        Fin.sum_univ_two]
      fin_cases i
      · have hz0 : z 0 = 2 * s := rfl
        have hz1 : z 1 = 0 := rfl
        have hu0 : u 0 = s := rfl
        have hu1 : u 1 = s := rfl
        simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, colVec_apply,
          hz0, hz1, hu0, hu1, A, Matrix.of_apply, ↓reduceIte]
        ring
      · simp [A]
    have hle : supportCard u ≤ supportCard z := (isOptimal_iff.mp hopt).2.2 z hz_nn hAz
    have hsupp_u : supportCard u = 2 := by
      have hset : ({i : Fin 2 | u i ≠ 0} : Set (Fin 2)) = Set.univ := by
        ext i
        fin_cases i <;> exact iff_of_true hs_pos.ne' trivial
      rw [supportCard_def, hset, Set.ncard_univ, Nat.card_fin]
    have hsupp_z : supportCard z ≤ 1 := by
      have hsub : ({i : Fin 2 | z i ≠ 0} : Set (Fin 2)) ⊆ {0} := by
        intro i hi
        fin_cases i
        · rfl
        · exact False.elim (hi rfl)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    omega
  exact ⟨A, u, hA_ne, hcol0, isOptimal_single hcol0, hu_cube, hu_norm, hAu_ne, hnot_opt⟩

/-- Coordinate upper bound by the Euclidean norm: `|x i| ≤ ‖x‖`. -/
private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Any nonzero vector `v ∈ matrixCone A` has a representation `v = lam • A u` with `0 ≤ lam` and
`u` optimal for `A`. -/
theorem exists_optimal_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ matrixCone A) (hv0 : v ≠ 0) :
    ∃ (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)), 0 ≤ lam ∧ IsOptimal A u ∧
      v = lam • A.toEuclideanLin u := by
  classical
  let S : Set ℕ :=
    {k | ∃ z ∈ nonnegOrthant n, A.toEuclideanLin z = v ∧ supportCard z = k}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx, hAx⟩ := mem_matrixCone_iff.mp hv
    exact ⟨supportCard x, x, hx, hAx, rfl⟩
  let k₀ : ℕ := Nat.find hS_ne
  obtain ⟨z, hz_nn, hz_eq, hz_card⟩ := Nat.find_spec hS_ne
  have hz_ne : z ≠ 0 := fun hzero ↦ hv0 (by rw [← hz_eq, hzero, map_zero])
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  refine ⟨‖z‖, ‖z‖⁻¹ • z, hz_norm_pos.le, ?_, ?_⟩
  · refine isOptimal_iff.mpr ⟨?_, ?_, ?_⟩
    · intro i
      have hcoord : (‖z‖⁻¹ • z) i = ‖z‖⁻¹ * z i := rfl
      rw [hcoord]
      refine ⟨mul_nonneg (inv_nonneg.mpr hz_norm_pos.le) (hz_nn i), ?_⟩
      have hzi_le : z i ≤ ‖z‖ := (le_abs_self (z i)).trans (abs_coord_le_norm z i)
      calc
        ‖z‖⁻¹ * z i ≤ ‖z‖⁻¹ * ‖z‖ :=
          mul_le_mul_of_nonneg_left hzi_le (inv_nonneg.mpr hz_norm_pos.le)
        _ = 1 := inv_mul_cancel₀ hz_norm_pos.ne'
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_norm_pos),
        inv_mul_cancel₀ hz_norm_pos.ne']
    · intro w hw hAw
      have hw_scale_eq : A.toEuclideanLin (‖z‖ • w) = v := by
        rw [map_smul, hAw, map_smul, smul_smul, mul_inv_cancel₀ hz_norm_pos.ne', one_smul, hz_eq]
      have hmem : supportCard (‖z‖ • w) ∈ S :=
        ⟨‖z‖ • w, smul_mem_nonnegOrthant hz_norm_pos.le hw, hw_scale_eq, rfl⟩
      have hfind : k₀ ≤ supportCard (‖z‖ • w) := Nat.find_min' hS_ne hmem
      rw [supportCard_smul (inv_ne_zero hz_norm_pos.ne'), hz_card]
      rwa [supportCard_smul hz_norm_pos.ne'] at hfind
  · rw [map_smul, smul_smul, mul_inv_cancel₀ hz_norm_pos.ne', one_smul, hz_eq]

/-- When `A ≠ 0`, every `v ∈ matrixCone A` can be written as `lam • A u` with `0 ≤ lam` and `u`
optimal for `A`. -/
theorem exists_optimal_representation {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ matrixCone A) :
    ∃ (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)), 0 ≤ lam ∧ IsOptimal A u ∧
      v = lam • A.toEuclideanLin u := by
  by_cases hv0 : v = 0
  · obtain ⟨j, hj⟩ := exists_colVec_ne_zero_of_ne_zero hA
    refine ⟨0, EuclideanSpace.single j (1 : ℝ), le_rfl, isOptimal_single hj, ?_⟩
    simp [hv0]
  · exact exists_optimal_of_ne_zero hv hv0

/-- Core Bolzano--Weierstrass lemma: if a sequence of optimal vectors `u k` converges to `u₀`, then
`A u₀ ≠ 0`. -/
theorem map_limit_ne_zero_of_isOptimal_seq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n)} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hu : ∀ k, IsOptimal A (u k)) (htend : Tendsto u atTop (𝓝 u₀)) :
    A.toEuclideanLin u₀ ≠ 0 := by
  classical
  have hu₀_cube : u₀ ∈ unitCube n := (isCompact_unitCube n).isClosed.mem_of_tendsto htend
    (Eventually.of_forall fun k ↦ (isOptimal_iff.mp (hu k)).1)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖u₀‖) := htend.norm
    have hconst : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 (1 : ℝ)) := by
      simp_rw [fun k ↦ (isOptimal_iff.mp (hu k)).2.1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hnorm hconst
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < u₀ i
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    apply hu₀_ne
    ext i
    have hi_not : i ∉ I := fun hi ↦ hI_empty ⟨i, hi⟩
    have hi_le : u₀ i ≤ 0 := by
      simpa [I] using hi_not
    have hi_ge : 0 ≤ u₀ i := (hu₀_cube i).1
    exact le_antisymm hi_le hi_ge
  have hcoord : ∀ i ∈ I, ∃ N : ℕ, ∀ k ≥ N, 0 < u k i := by
    intro i hi
    have hi_pos : 0 < u₀ i := (Finset.mem_filter.mp hi).2
    have htend_i : Tendsto (fun k ↦ u k i) atTop (𝓝 (u₀ i)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt.tendsto.comp htend
    exact (eventually_atTop.mp (htend_i.eventually (Ioi_mem_nhds hi_pos)))
  choose N hN using fun i (hi : i ∈ I) ↦ hcoord i hi
  let k : ℕ := I.sup' hI_ne fun i ↦ if hi : i ∈ I then N i hi else 0
  have hk_pos : ∀ i ∈ I, 0 < u k i := by
    intro i hi
    have hle : N i hi ≤ k := by
      have hsup := Finset.le_sup' (fun j ↦ if hj : j ∈ I then N j hj else 0) hi
      simpa [hi] using hsup
    exact hN i hi k hle
  let ratio : Fin n → ℝ := fun i ↦ u k i / u₀ i
  have hr_exists : ∃ j ∈ I, ∀ i ∈ I, ratio j ≤ ratio i :=
    Finset.exists_min_image I ratio hI_ne
  obtain ⟨j₀, hj₀, hj₀_min⟩ := hr_exists
  let μ : ℝ := ratio j₀
  have hμ_pos : 0 < μ := div_pos (hk_pos j₀ hj₀) (Finset.mem_filter.mp hj₀).2
  let z : EuclideanSpace ℝ (Fin n) := u k - μ • u₀
  have hz_nn : z ∈ nonnegOrthant n := by
    intro i
    by_cases hi : i ∈ I
    · have hi_pos : 0 < u₀ i := (Finset.mem_filter.mp hi).2
      have hratio : μ ≤ u k i / u₀ i := hj₀_min i hi
      have hmul : μ * u₀ i ≤ u k i := (le_div_iff₀ hi_pos).mp hratio
      have hz_i : z i = u k i - μ * u₀ i := rfl
      linarith
    · have hi_eq : u₀ i = 0 := by
        have hle : u₀ i ≤ 0 := by simpa [I] using hi
        exact le_antisymm hle (hu₀_cube i).1
      have hz_i : z i = u k i - μ * u₀ i := rfl
      rw [hz_i, hi_eq, mul_zero, sub_zero]
      exact ((isOptimal_iff.mp (hu k)).1 i).1
  have hz_card : supportCard z < supportCard (u k) := by
    let S₁ : Set (Fin n) := {i : Fin n | z i ≠ 0}
    let S₂ : Set (Fin n) := {i : Fin n | u k i ≠ 0}
    have hsub : S₁ ⊂ S₂ := by
      refine ⟨fun i hi ↦ ?_, fun hsup ↦ ?_⟩
      · by_cases hiI : i ∈ I
        · exact (hk_pos i hiI).ne'
        · have hi_eq : u₀ i = 0 := by
            have hle : u₀ i ≤ 0 := by simpa [I] using hiI
            exact le_antisymm hle (hu₀_cube i).1
          have hz_i : z i = u k i := by
            change u k i - μ * u₀ i = u k i
            rw [hi_eq, mul_zero, sub_zero]
          simpa [S₁, S₂, hz_i] using hi
      · have hj₀_S₂ : j₀ ∈ S₂ := (hk_pos j₀ hj₀).ne'
        have hj₀_S₁ : j₀ ∈ S₁ := hsup hj₀_S₂
        have hj₀_u₀ : u₀ j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2.ne'
        have hj₀_zero : z j₀ = 0 := by
          change u k j₀ - (u k j₀ / u₀ j₀) * u₀ j₀ = 0
          rw [div_mul_cancel₀ _ hj₀_u₀, sub_self]
        exact hj₀_S₁ hj₀_zero
    exact Set.ncard_lt_ncard hsub (Set.toFinite S₂)
  have hAz_ne : A.toEuclideanLin z ≠ A.toEuclideanLin (u k) := by
    intro hAz
    have hle := (isOptimal_iff.mp (hu k)).2.2 z hz_nn hAz
    omega
  intro hAu₀
  apply hAz_ne
  have hz_def : z = u k - μ • u₀ := rfl
  rw [hz_def, map_sub, map_smul, hAu₀, smul_zero, sub_zero]

/-- Sequential closedness of `matrixCone A` (Kager's closedness lemma). -/
theorem mem_matrixCone_of_tendsto {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {v : ℕ → EuclideanSpace ℝ (Fin m)} {v₀ : EuclideanSpace ℝ (Fin m)}
    (hv : ∀ k, v k ∈ matrixCone A) (htend : Tendsto v atTop (𝓝 v₀)) :
    v₀ ∈ matrixCone A := by
  by_cases hA : A = 0
  · subst hA
    have hv_zero : ∀ k, v k = 0 := fun k ↦ by
      obtain ⟨x, _, hx⟩ := mem_matrixCone_iff.mp (hv k)
      rw [← hx]
      ext i
      simp
    have hconst : Tendsto v atTop (𝓝 (0 : EuclideanSpace ℝ (Fin m))) := by
      have hfun : v = fun _ ↦ (0 : EuclideanSpace ℝ (Fin m)) := funext hv_zero
      rw [hfun]
      exact tendsto_const_nhds
    have hv₀_zero : v₀ = 0 := tendsto_nhds_unique htend hconst
    rw [hv₀_zero]
    exact zero_mem_matrixCone _
  · choose lam u hlam hu hv_eq using fun k ↦ exists_optimal_representation hA (hv k)
    obtain ⟨u₀, hu₀_cube, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_unitCube n).tendsto_subseq fun k ↦ (isOptimal_iff.mp (hu k)).1
    have hAu₀_ne : A.toEuclideanLin u₀ ≠ 0 :=
      map_limit_ne_zero_of_isOptimal_seq (fun j ↦ hu (φ j)) hφ_tend
    have hAu_tend : Tendsto (fun j ↦ A.toEuclideanLin (u (φ j))) atTop (𝓝 (A.toEuclideanLin u₀)) :=
      (A.toEuclideanLin.continuous_of_finiteDimensional).continuousAt.tendsto.comp hφ_tend
    have hnorm_Au : Tendsto (fun j ↦ ‖A.toEuclideanLin (u (φ j))‖) atTop
        (𝓝 ‖A.toEuclideanLin u₀‖) := hAu_tend.norm
    have hnorm_v : Tendsto (fun j ↦ ‖v (φ j)‖) atTop (𝓝 ‖v₀‖) :=
      (htend.comp hφ_mono.tendsto_atTop).norm
    have hnorm_prod :
        Tendsto (fun j ↦ lam (φ j) * ‖A.toEuclideanLin (u (φ j))‖) atTop (𝓝 ‖v₀‖) := by
      have h_eq :
          (fun j ↦ lam (φ j) * ‖A.toEuclideanLin (u (φ j))‖) = fun j ↦ ‖v (φ j)‖ := by
        ext j
        rw [hv_eq (φ j), norm_smul, Real.norm_of_nonneg (hlam (φ j))]
      rwa [h_eq]
    have hAu₀_norm_pos : 0 < ‖A.toEuclideanLin u₀‖ := norm_pos_iff.mpr hAu₀_ne
    have hlam_tend :
        Tendsto (fun j ↦ lam (φ j)) atTop (𝓝 (‖v₀‖ / ‖A.toEuclideanLin u₀‖)) := by
      have hdiv := hnorm_prod.div hnorm_Au hAu₀_norm_pos.ne'
      have h_ev :
          ∀ᶠ j in atTop,
            lam (φ j) * ‖A.toEuclideanLin (u (φ j))‖ / ‖A.toEuclideanLin (u (φ j))‖ =
              lam (φ j) := by
        refine (hnorm_Au.eventually (Ioi_mem_nhds hAu₀_norm_pos)).mono fun j hj ↦ ?_
        exact mul_div_cancel_right₀ _ hj.ne'
      exact hdiv.congr' h_ev
    let lam₀ : ℝ := ‖v₀‖ / ‖A.toEuclideanLin u₀‖
    have hlam₀_nn : 0 ≤ lam₀ := div_nonneg (norm_nonneg _) hAu₀_norm_pos.le
    have hprod_tend :
        Tendsto (fun j ↦ lam (φ j) • A.toEuclideanLin (u (φ j))) atTop
          (𝓝 (lam₀ • A.toEuclideanLin u₀)) :=
      hlam_tend.smul hAu_tend
    have hv_sub_tend :
        Tendsto (fun j ↦ lam (φ j) • A.toEuclideanLin (u (φ j))) atTop (𝓝 v₀) := by
      have h_eq : (fun j ↦ lam (φ j) • A.toEuclideanLin (u (φ j))) = fun j ↦ v (φ j) :=
        funext fun j ↦ (hv_eq (φ j)).symm
      rw [h_eq]
      exact htend.comp hφ_mono.tendsto_atTop
    have hv₀_eq : v₀ = lam₀ • A.toEuclideanLin u₀ := tendsto_nhds_unique hv_sub_tend hprod_tend
    rw [hv₀_eq, ← map_smul]
    exact mem_matrixCone_iff.mpr
      ⟨lam₀ • u₀, smul_mem_nonnegOrthant hlam₀_nn (unitCube_subset_nonnegOrthant n hu₀_cube), rfl⟩

/-- The finitely generated convex cone `matrixCone A` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_matrixCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed (matrixCone A) :=
  isSeqClosed_iff_isClosed.mp fun _ _ hv htend ↦ mem_matrixCone_of_tendsto A hv htend

/-- The pointed convex cone hull of the columns of `A` is closed in
`EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_pointedCone_hull_colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed ((PointedCone.hull ℝ (Set.range (colVec A)) : Set (EuclideanSpace ℝ (Fin m)))) := by
  rw [coe_pointedCone_hull_colVec]
  exact isClosed_matrixCone A

/-- The set of optimal vectors for `A` is nonempty whenever `A ≠ 0`. -/
theorem optimalSet_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    {u : EuclideanSpace ℝ (Fin n) | IsOptimal A u}.Nonempty := by
  obtain ⟨j, hj⟩ := exists_colVec_ne_zero_of_ne_zero hA
  exact ⟨EuclideanSpace.single j (1 : ℝ), isOptimal_single hj⟩

/-- The image `{‖A u‖ | IsOptimal A u}` is bounded below by `0`. -/
theorem bddBelow_norm_image_isOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    BddBelow
      ((fun u ↦ ‖A.toEuclideanLin u‖) '' {u : EuclideanSpace ℝ (Fin n) | IsOptimal A u}) :=
  ⟨0, by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg _⟩

/-- Bonnans--Shapiro lower bound: when `A ≠ 0`, the infimum of `‖A u‖` over all optimal vectors
`u` is strictly positive. -/
theorem pos_sInf_norm_image_isOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < sInf
      ((fun u ↦ ‖A.toEuclideanLin u‖) '' {u : EuclideanSpace ℝ (Fin n) | IsOptimal A u}) := by
  let S : Set ℝ :=
    (fun u ↦ ‖A.toEuclideanLin u‖) '' {u : EuclideanSpace ℝ (Fin n) | IsOptimal A u}
  have hS_ne : S.Nonempty := (optimalSet_nonempty hA).image _
  have hS_bdd : BddBelow S := bddBelow_norm_image_isOptimal A
  obtain ⟨f, _, hf_tend, hf_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  choose u hu_opt hu_eq using hf_mem
  obtain ⟨u₀, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_unitCube n).tendsto_subseq fun k ↦ (isOptimal_iff.mp (hu_opt k)).1
  have hAu₀_ne : A.toEuclideanLin u₀ ≠ 0 :=
    map_limit_ne_zero_of_isOptimal_seq (fun j ↦ hu_opt (φ j)) hφ_tend
  have hAu_norm :
      Tendsto (fun j ↦ ‖A.toEuclideanLin (u (φ j))‖) atTop (𝓝 ‖A.toEuclideanLin u₀‖) :=
    ((A.toEuclideanLin.continuous_of_finiteDimensional).continuousAt.tendsto.comp hφ_tend).norm
  have hsub_tend : Tendsto (fun j ↦ ‖A.toEuclideanLin (u (φ j))‖) atTop (𝓝 (sInf S)) := by
    have h_eq : (fun j ↦ ‖A.toEuclideanLin (u (φ j))‖) = fun j ↦ f (φ j) := by
      ext j
      exact hu_eq (φ j)
    rw [h_eq]
    exact hf_tend.comp hφ_mono.tendsto_atTop
  have hsInf_eq : sInf S = ‖A.toEuclideanLin u₀‖ := tendsto_nhds_unique hsub_tend hAu_norm
  rw [hsInf_eq]
  exact norm_pos_iff.mpr hAu₀_ne

/-- Equivalent existential form of `pos_sInf_norm_image_isOptimal`: when `A ≠ 0`, there is a
constant `c > 0` bounding `‖A u‖` from below for all optimal vectors `u`. -/
theorem exists_pos_le_norm_of_isOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    ∃ c > 0, ∀ u : EuclideanSpace ℝ (Fin n), IsOptimal A u → c ≤ ‖A.toEuclideanLin u‖ :=
  ⟨_, pos_sInf_norm_image_isOptimal hA, fun _ hu ↦
    csInf_le (bddBelow_norm_image_isOptimal A) ⟨_, hu, rfl⟩⟩

end Papers.arxiv_2208_11678
