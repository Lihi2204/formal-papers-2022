module

/- Source paper attribution (adapted work):
   Adapted from: Vladimir Zolotov, "Scalar product and distance in barycentric
   coordinates", arXiv:2212.11712, https://arxiv.org/abs/2212.11712.
   Copyright (c) 2022 Vladimir Zolotov. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11712.Defs

/-!
# Generalized Barycentric Coordinates, Displacement Vectors, and Distance Matrices

This module develops the bilinear-geometric and affine foundations of generalized barycentric
coordinates and generalized displacement vectors on real modules equipped with symmetric bilinear
forms:

1. **Bilinear squared-norm functional and pairwise distance matrix**:
   `Papers.arxiv_2212_11712.sqNorm` and `Papers.arxiv_2212_11712.sqDistMatrix`
   ($D_{ij} = B(x_i - x_j, x_i - x_j)$) for any real module $M$ and bilinear form $B$, polarization
   and difference-square identities under symmetry `B.IsSymm`, and specializations to Euclidean
   inner-product spaces (`innerₗ E`) and pseudo-Euclidean spaces
   (`PseudoEuclidean.signedBilinForm`).
2. **Generalized barycentric coordinates**: `Papers.arxiv_2212_11712.IsNonnormBaryCoords` and
   `Papers.arxiv_2212_11712.IsNormBaryCoords` relative to a finite point family $x : \iota \to M$,
   normalization and rescaling, equivalence with `Finset.univ.affineCombination`, affine-span
   existence (`Papers.arxiv_2212_11712.exists_isNormBaryCoords_of_mem_affineSpan`,
   `Papers.arxiv_2212_11712.exists_isNormBaryCoords_of_affineSpan_eq_top`), general-position
   uniqueness and `AffineBasis` coordinate identification
   (`Papers.arxiv_2212_11712.eq_of_isNormBaryCoords`,
   `Papers.arxiv_2212_11712.isNormBaryCoords_iff_eq_affineBasis_coords`,
   `Papers.arxiv_2212_11712.exists_smul_eq_of_isNonnormBaryCoords`), and coordinate
   multiplicity in affinely dependent or overcomplete
   ($\mathrm{finrank}_{\mathbb{R}}(M) + 1 < |\iota|$) configurations.
3. **Generalized displacement vectors**: `Papers.arxiv_2212_11712.IsDispVector`, zero-sum and
   linear combination laws (`Papers.arxiv_2212_11712.sum_eq_zero_of_isDispVector`,
   `Papers.arxiv_2212_11712.linearCombination_eq_of_isDispVector`), characterization under
   `[Nonempty ι]` (`Papers.arxiv_2212_11712.isDispVector_iff_sum_eq_zero_and_sum_smul`),
   existence on spanning configurations
   (`Papers.arxiv_2212_11712.exists_isDispVector_of_affineSpan_eq_top`), general-position
   uniqueness (`Papers.arxiv_2212_11712.eq_of_isDispVector`), and non-uniqueness when $x$ is
   affinely dependent (`Papers.arxiv_2212_11712.exists_ne_isDispVector_of_not_affineIndependent`).

## Main declarations

- `Papers.arxiv_2212_11712.sqNorm_zero`, `Papers.arxiv_2212_11712.sqNorm_neg`,
  `Papers.arxiv_2212_11712.sqNorm_smul`, `Papers.arxiv_2212_11712.sqNorm_sub`,
  `Papers.arxiv_2212_11712.two_mul_apply_eq`, `Papers.arxiv_2212_11712.sqDistMatrix_diag`,
  `Papers.arxiv_2212_11712.isSymm_sqDistMatrix`, `Papers.arxiv_2212_11712.sqDistMatrix_innerₗ`,
  `Papers.arxiv_2212_11712.sqDistMatrix_signedBilinForm`
- `Papers.arxiv_2212_11712.exists_isNormBaryCoords_of_mem_affineSpan`,
  `Papers.arxiv_2212_11712.exists_isNormBaryCoords_of_affineSpan_eq_top`,
  `Papers.arxiv_2212_11712.eq_of_isNormBaryCoords`,
  `Papers.arxiv_2212_11712.isNormBaryCoords_iff_eq_affineBasis_coords`,
  `Papers.arxiv_2212_11712.exists_smul_eq_of_isNonnormBaryCoords`,
  `Papers.arxiv_2212_11712.exists_ne_isNormBaryCoords_of_not_affineIndependent`,
  `Papers.arxiv_2212_11712.not_affineIndependent_of_finrank_add_one_lt`
- `Papers.arxiv_2212_11712.sum_eq_zero_of_isDispVector`,
  `Papers.arxiv_2212_11712.linearCombination_eq_of_isDispVector`,
  `Papers.arxiv_2212_11712.isDispVector_iff_sum_eq_zero_and_sum_smul`,
  `Papers.arxiv_2212_11712.exists_isDispVector_of_affineSpan_eq_top`,
  `Papers.arxiv_2212_11712.eq_of_isDispVector`,
  `Papers.arxiv_2212_11712.exists_ne_isDispVector_of_not_affineIndependent`

## Source correspondence

- `BaryProduct.tex`, Section 2 (Fixed objects, lines 167–182):
  `sqNorm_zero`, `sqNorm_neg`, `sqNorm_smul`, `sqNorm_sub`, `two_mul_apply_eq`, `sqDistMatrix_diag`,
  `isSymm_sqDistMatrix`, `sqDistMatrix_innerₗ`, `sqDistMatrix_signedBilinForm`.
- `BaryProduct.tex`, Section 3 (Generalized barycentric coordinates, Definition & Remark,
  lines 185–206):
  `IsNonnormBaryCoords.normalize`, `IsNormBaryCoords.toNonnorm`,
  `exists_isNormBaryCoords_of_mem_affineSpan`, `exists_isNormBaryCoords_of_affineSpan_eq_top`,
  `eq_of_isNormBaryCoords`, `isNormBaryCoords_iff_eq_affineBasis_coords`,
  `exists_smul_eq_of_isNonnormBaryCoords`, `exists_ne_isNormBaryCoords_of_not_affineIndependent`,
  `exists_not_smul_isNonnormBaryCoords_of_not_affineIndependent`,
  `not_affineIndependent_of_finrank_add_one_lt`.
- `BaryProduct.tex`, Section 4 (Generalized displacement vector, Definition & Remarks,
  lines 214–240):
  `sum_eq_zero_of_isDispVector`, `linearCombination_eq_of_isDispVector`,
  `isDispVector_iff_sum_eq_zero_and_sum_smul`, `exists_isDispVector_of_affineSpan_eq_top`,
  `eq_of_isDispVector`, `exists_ne_isDispVector_of_not_affineIndependent`,
  `exists_pair_isDispVector_of_finrank_add_one_lt`.
-/

public section

namespace Papers.arxiv_2212_11712

open scoped BigOperators InnerProductSpace Matrix

section DistanceMatrix

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- `sqNorm B` vanishes at zero. -/
theorem sqNorm_zero (B : LinearMap.BilinForm ℝ M) :
    sqNorm B 0 = 0 := by
  simp

/-- `sqNorm B` is invariant under negation. -/
theorem sqNorm_neg (B : LinearMap.BilinForm ℝ M) (v : M) :
    sqNorm B (-v) = sqNorm B v := by
  simp

/-- Quadratic homogeneity `sqNorm B (c • v) = c ^ 2 * sqNorm B v` under scalar multiplication. -/
theorem sqNorm_smul (B : LinearMap.BilinForm ℝ M) (c : ℝ) (v : M) :
    sqNorm B (c • v) = c ^ 2 * sqNorm B v := by
  rw [sqNorm_apply, sqNorm_apply, map_smul, B.map_smul₂, smul_eq_mul, smul_eq_mul]
  ring

/-- Expansion `B (u - v) (u - v) = B u u + B v v - 2 * B u v` for a symmetric bilinear form `B`. -/
theorem bilin_sub_self {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (u v : M) :
    B (u - v) (u - v) = B u u + B v v - 2 * B u v := by
  rw [LinearMap.map_sub₂, map_sub, map_sub, hB.eq v u]
  ring

/-- Symmetry `B (u - v) (u - v) = B (v - u) (v - u)` of the diagonal difference pairing. -/
theorem bilin_sub_comm (B : LinearMap.BilinForm ℝ M) (u v : M) :
    B (u - v) (u - v) = B (v - u) (v - u) := by
  have h : u - v = -(v - u) := by abel
  rw [h, LinearMap.map_neg₂, map_neg, neg_neg]

/-- Difference expansion for `sqNorm B (u - v)` when `B` is symmetric. -/
theorem sqNorm_sub {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (u v : M) :
    sqNorm B (u - v) = sqNorm B u + sqNorm B v - 2 * B u v := by
  simpa only [sqNorm_apply] using bilin_sub_self hB u v

/-- Polarization identity `2 * B u v = sqNorm B u + sqNorm B v - sqNorm B (u - v)` for a symmetric
bilinear form `B`. -/
theorem two_mul_apply_eq {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (u v : M) :
    2 * B u v = sqNorm B u + sqNorm B v - sqNorm B (u - v) := by
  have h := sqNorm_sub hB u v
  linarith

/-- Every diagonal entry of `sqDistMatrix B x` vanishes. -/
theorem sqDistMatrix_diag {ι : Type*} (B : LinearMap.BilinForm ℝ M) (x : ι → M) (i : ι) :
    sqDistMatrix B x i i = 0 := by
  simp

/-- The pairwise squared-distance matrix `sqDistMatrix B x` is symmetric. -/
theorem isSymm_sqDistMatrix {ι : Type*} (B : LinearMap.BilinForm ℝ M) (x : ι → M) :
    (sqDistMatrix B x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sqDistMatrix_apply]
  exact bilin_sub_comm B (x j) (x i)

end DistanceMatrix

section DistanceMatrixSpecializations

/-- On a real inner-product space `E`, `sqNorm (innerₗ E) v` equals `‖v‖ ^ 2`. -/
theorem sqNorm_innerₗ {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    sqNorm (innerₗ E) v = ‖v‖ ^ 2 := by
  rw [sqNorm_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq]

/-- On a real inner-product space `E`, the `(i, j)` entry of `sqDistMatrix (innerₗ E) x` is the
squared norm `‖x i - x j‖ ^ 2`. -/
theorem sqDistMatrix_innerₗ {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ι → E) (i j : ι) :
    sqDistMatrix (innerₗ E) x i j = ‖x i - x j‖ ^ 2 := by
  rw [sqDistMatrix_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq]

/-- On a normed real inner-product space `E`, `sqDistMatrix (innerₗ E) x i j` equals
`dist (x i) (x j) ^ 2`. -/
theorem sqDistMatrix_innerₗ_eq_dist_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ι → E) (i j : ι) :
    sqDistMatrix (innerₗ E) x i j = dist (x i) (x j) ^ 2 := by
  rw [sqDistMatrix_innerₗ, dist_eq_norm]

/-- Coordinate sum formula for `sqNorm` under `PseudoEuclidean.signedBilinForm ε`. -/
theorem sqNorm_signedBilinForm {m : ℕ} (ε v : Fin m → ℝ) :
    sqNorm (PseudoEuclidean.signedBilinForm ε) v = ∑ k : Fin m, ε k * v k ^ 2 := by
  rw [sqNorm_apply, PseudoEuclidean.signedBilinForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Coordinate sum formula for `sqDistMatrix` under `PseudoEuclidean.signedBilinForm ε`. -/
theorem sqDistMatrix_signedBilinForm {ι : Type*} {m : ℕ} (ε : Fin m → ℝ) (x : ι → Fin m → ℝ)
    (i j : ι) :
    sqDistMatrix (PseudoEuclidean.signedBilinForm ε) x i j =
      ∑ k : Fin m, ε k * (x i k - x j k) ^ 2 := by
  rw [sqDistMatrix_apply, PseudoEuclidean.signedBilinForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

end DistanceMatrixSpecializations

section AffineSpanNonempty

/-- Any point configuration whose affine span is `⊤` has a nonempty index type `ι`. -/
theorem nonempty_of_affineSpan_eq_top {ι M : Type*} [AddCommGroup M] [Module ℝ M] {x : ι → M}
    (hspan : affineSpan ℝ (Set.range x) = ⊤) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hmem : (0 : M) ∈ affineSpan ℝ (Set.range x) := hspan ▸ AffineSubspace.mem_top ℝ M 0
  rw [mem_affineSpan_iff_eq_affineCombination] at hmem
  obtain ⟨s, w, hw, -⟩ := hmem
  simp [Subsingleton.elim s ∅] at hw

end AffineSpanNonempty

section BarycentricCoordinates

variable {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Nonzero weight-sum projection from `IsNonnormBaryCoords`. -/
theorem IsNonnormBaryCoords.sum_ne_zero {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNonnormBaryCoords x p a) : ∑ i, a i ≠ 0 :=
  (isNonnormBaryCoords_iff.mp ha).1

/-- Weighted vector identity `(∑ i, a i) • p = ∑ i, a i • x i` from `IsNonnormBaryCoords`. -/
theorem IsNonnormBaryCoords.sum_smul_eq {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNonnormBaryCoords x p a) : (∑ i, a i) • p = ∑ i, a i • x i :=
  (isNonnormBaryCoords_iff.mp ha).2

/-- Nonzero scalar multiples of generalized non-normalized barycentric coordinates remain
generalized non-normalized barycentric coordinates of the same point. -/
theorem IsNonnormBaryCoords.smul {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNonnormBaryCoords x p a) {k : ℝ} (hk : k ≠ 0) :
    IsNonnormBaryCoords x p (k • a) := by
  rw [isNonnormBaryCoords_iff] at ha ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  refine ⟨mul_ne_zero hk ha.1, ?_⟩
  rw [mul_smul, ha.2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (mul_smul k (a i) (x i)).symm

/-- Unit weight-sum projection from `IsNormBaryCoords`. -/
theorem IsNormBaryCoords.sum_eq_one {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNormBaryCoords x p a) : ∑ i, a i = 1 :=
  (isNormBaryCoords_iff.mp ha).1

/-- Linear combination identity `∑ i, a i • x i = p` from `IsNormBaryCoords`. -/
theorem IsNormBaryCoords.sum_smul_eq {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNormBaryCoords x p a) : ∑ i, a i • x i = p :=
  (isNormBaryCoords_iff.mp ha).2.symm

/-- Every tuple of generalized normalized barycentric coordinates is also a tuple of generalized
non-normalized barycentric coordinates. -/
theorem IsNormBaryCoords.toNonnorm {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNormBaryCoords x p a) : IsNonnormBaryCoords x p a := by
  rw [isNormBaryCoords_iff] at ha
  exact isNonnormBaryCoords_iff.mpr
    ⟨by rw [ha.1]; exact one_ne_zero, by rw [ha.1, one_smul, ha.2]⟩

/-- Normalizing generalized non-normalized barycentric coordinates by `(∑ i, a i)⁻¹` yields
generalized normalized barycentric coordinates of the same point. -/
theorem IsNonnormBaryCoords.normalize {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNonnormBaryCoords x p a) :
    IsNormBaryCoords x p ((∑ i, a i)⁻¹ • a) := by
  rw [isNonnormBaryCoords_iff] at ha
  rw [isNormBaryCoords_iff]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ ha.1, true_and]
  calc p = (∑ i, a i)⁻¹ • ((∑ i, a i) • p) := (inv_smul_smul₀ ha.1 p).symm
    _ = (∑ i, a i)⁻¹ • ∑ i, a i • x i := by rw [ha.2]
    _ = ∑ i, ((∑ j, a j)⁻¹ * a i) • x i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm

/-- Characterization of `IsNormBaryCoords` via `Finset.univ.affineCombination`. -/
theorem isNormBaryCoords_iff_affineCombination {x : ι → M} {p : M} {a : ι → ℝ} :
    IsNormBaryCoords x p a ↔
      (∑ i, a i = 1) ∧ Finset.univ.affineCombination ℝ x a = p := by
  rw [isNormBaryCoords_iff]
  refine and_congr_right fun hsum ↦ ?_
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, eq_comm]

/-- The `i`-th Kronecker basis weight `Pi.single i 1` gives normalized barycentric coordinates of
the generator `x i`. -/
theorem isNormBaryCoords_single [DecidableEq ι] (x : ι → M) (i : ι) :
    IsNormBaryCoords x (x i) (Pi.single i 1) := by
  rw [isNormBaryCoords_iff]
  refine ⟨by simp, ?_⟩
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]

/-- Any point admitting generalized normalized barycentric coordinates lies in
`affineSpan ℝ (Set.range x)`. -/
theorem IsNormBaryCoords.mem_affineSpan {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNormBaryCoords x p a) : p ∈ affineSpan ℝ (Set.range x) := by
  obtain ⟨hsum, hcomb⟩ := isNormBaryCoords_iff_affineCombination.mp ha
  rw [mem_affineSpan_iff_eq_affineCombination]
  exact ⟨Finset.univ, a, hsum, hcomb.symm⟩

/-- Any point admitting generalized non-normalized barycentric coordinates lies in
`affineSpan ℝ (Set.range x)`. -/
theorem IsNonnormBaryCoords.mem_affineSpan {x : ι → M} {p : M} {a : ι → ℝ}
    (ha : IsNonnormBaryCoords x p a) : p ∈ affineSpan ℝ (Set.range x) :=
  ha.normalize.mem_affineSpan

/-- Every point `p ∈ affineSpan ℝ (Set.range x)` admits generalized normalized barycentric
coordinates with respect to `x`. -/
theorem exists_isNormBaryCoords_of_mem_affineSpan {x : ι → M} {p : M}
    (hp : p ∈ affineSpan ℝ (Set.range x)) :
    ∃ a : ι → ℝ, IsNormBaryCoords x p a := by
  classical
  rw [mem_affineSpan_iff_eq_affineCombination] at hp
  obtain ⟨s, w, hw, hp_eq⟩ := hp
  simp only [isNormBaryCoords_iff]
  refine ⟨fun i ↦ if i ∈ s then w i else 0,
    by rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw, ?_⟩
  rw [hp_eq, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Membership in `affineSpan ℝ (Set.range x)` is equivalent to admitting generalized normalized
barycentric coordinates with respect to `x`. -/
theorem mem_affineSpan_iff_exists_isNormBaryCoords {x : ι → M} {p : M} :
    p ∈ affineSpan ℝ (Set.range x) ↔ ∃ a : ι → ℝ, IsNormBaryCoords x p a :=
  ⟨exists_isNormBaryCoords_of_mem_affineSpan, fun ⟨_, ha⟩ ↦ ha.mem_affineSpan⟩

/-- When `x` affinely spans `M` (`affineSpan ℝ (Set.range x) = ⊤`), every point `p : M` admits
generalized normalized barycentric coordinates with respect to `x`. -/
theorem exists_isNormBaryCoords_of_affineSpan_eq_top {x : ι → M}
    (hspan : affineSpan ℝ (Set.range x) = ⊤) (p : M) :
    ∃ a : ι → ℝ, IsNormBaryCoords x p a :=
  exists_isNormBaryCoords_of_mem_affineSpan (hspan ▸ AffineSubspace.mem_top ℝ M p)

/-- When `x` is in general position (`AffineIndependent ℝ x`), generalized normalized barycentric
coordinates of any point `p : M` are unique. -/
theorem eq_of_isNormBaryCoords {x : ι → M} (hx : AffineIndependent ℝ x) {p : M}
    {a₁ a₂ : ι → ℝ} (ha₁ : IsNormBaryCoords x p a₁) (ha₂ : IsNormBaryCoords x p a₂) :
    a₁ = a₂ := by
  ext i
  exact hx.eq_of_sum_eq_sum (s := Finset.univ) (ha₁.sum_eq_one.trans ha₂.sum_eq_one.symm)
    (ha₁.sum_smul_eq.trans ha₂.sum_smul_eq.symm) i (Finset.mem_univ i)

/-- For an affinely independent spanning family `x`, the coordinate map
`(AffineBasis.mk x hx hspan).coords p` furnishes generalized normalized barycentric coordinates of
`p`. -/
theorem isNormBaryCoords_affineBasis_coords {x : ι → M} (hx : AffineIndependent ℝ x)
    (hspan : affineSpan ℝ (Set.range x) = ⊤) (p : M) :
    IsNormBaryCoords x p ((AffineBasis.mk x hx hspan).coords p) := by
  let b : AffineBasis ι ℝ M := AffineBasis.mk x hx hspan
  rw [isNormBaryCoords_iff_affineCombination]
  refine ⟨b.sum_coord_apply_eq_one p, ?_⟩
  change Finset.univ.affineCombination ℝ (⇑b) (fun i ↦ b.coord i p) = p
  exact b.affineCombination_coord_eq_self p

/-- For an affinely independent spanning family `x`, a tuple `a : ι → ℝ` is a generalized
normalized barycentric coordinate tuple of `p` if and only if it equals
`(AffineBasis.mk x hx hspan).coords p`. -/
theorem isNormBaryCoords_iff_eq_affineBasis_coords {x : ι → M} (hx : AffineIndependent ℝ x)
    (hspan : affineSpan ℝ (Set.range x) = ⊤) (p : M) (a : ι → ℝ) :
    IsNormBaryCoords x p a ↔ a = (AffineBasis.mk x hx hspan).coords p :=
  ⟨fun ha ↦ eq_of_isNormBaryCoords hx ha (isNormBaryCoords_affineBasis_coords hx hspan p),
    fun h ↦ h ▸ isNormBaryCoords_affineBasis_coords hx hspan p⟩

/-- Existence and uniqueness of generalized normalized barycentric coordinates for every point of
`M` when `x` is affinely independent and affinely spans `M`. -/
theorem existsUnique_isNormBaryCoords_of_affineBasis {x : ι → M} (hx : AffineIndependent ℝ x)
    (hspan : affineSpan ℝ (Set.range x) = ⊤) (p : M) :
    ∃! a : ι → ℝ, IsNormBaryCoords x p a :=
  ⟨(AffineBasis.mk x hx hspan).coords p, isNormBaryCoords_affineBasis_coords hx hspan p,
    fun _ ha ↦ eq_of_isNormBaryCoords hx ha (isNormBaryCoords_affineBasis_coords hx hspan p)⟩

/-- Explicit scaling relation between two tuples of generalized non-normalized barycentric
coordinates of the same point when `x` is affinely independent. -/
theorem eq_div_smul_of_isNonnormBaryCoords {x : ι → M} (hx : AffineIndependent ℝ x) {p : M}
    {a₁ a₂ : ι → ℝ} (ha₁ : IsNonnormBaryCoords x p a₁) (ha₂ : IsNonnormBaryCoords x p a₂) :
    a₁ = ((∑ i, a₁ i) / (∑ i, a₂ i)) • a₂ := by
  have hnorm : (∑ i, a₁ i)⁻¹ • a₁ = (∑ i, a₂ i)⁻¹ • a₂ :=
    eq_of_isNormBaryCoords hx ha₁.normalize ha₂.normalize
  ext j
  have hj := congrArg (fun f : ι → ℝ ↦ (∑ i, a₁ i) * f j) hnorm
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  rw [← mul_assoc, mul_inv_cancel₀ ha₁.sum_ne_zero, one_mul, ← mul_assoc, ← div_eq_mul_inv] at hj
  exact hj

/-- When `x` is in general position (`AffineIndependent ℝ x`), generalized non-normalized
barycentric coordinates of any point `p : M` are unique up to a nonzero scalar factor. -/
theorem exists_smul_eq_of_isNonnormBaryCoords {x : ι → M} (hx : AffineIndependent ℝ x) {p : M}
    {a₁ a₂ : ι → ℝ} (ha₁ : IsNonnormBaryCoords x p a₁) (ha₂ : IsNonnormBaryCoords x p a₂) :
    ∃ k : ℝ, k ≠ 0 ∧ a₁ = k • a₂ :=
  ⟨(∑ i, a₁ i) / (∑ i, a₂ i), div_ne_zero ha₁.sum_ne_zero ha₂.sum_ne_zero,
    eq_div_smul_of_isNonnormBaryCoords hx ha₁ ha₂⟩

/-- Failure of `AffineIndependent ℝ x` on a `Fintype`-indexed family is equivalent to the existence
of a nonzero zero-sum weight vector `w : ι → ℝ` with `∑ i, w i • x i = 0`. -/
theorem not_affineIndependent_iff_exists_ne_zero {x : ι → M} :
    ¬ AffineIndependent ℝ x ↔
      ∃ w : ι → ℝ, w ≠ 0 ∧ (∑ i, w i = 0) ∧ ∑ i, w i • x i = 0 := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro h
    push Not at h
    obtain ⟨w, hw0, hcomb, i, hwi⟩ := h
    rw [Finset.univ.weightedVSub_eq_linear_combination hw0] at hcomb
    exact ⟨w, fun hw ↦ hwi (by simp [hw]), hw0, hcomb⟩
  · rintro ⟨w, hw_ne, hw0, hcomb⟩ h
    apply hw_ne
    ext i
    rw [← Finset.univ.weightedVSub_eq_linear_combination hw0] at hcomb
    exact h w hw0 hcomb i

/-- When `x` is not affinely independent, every generalized normalized barycentric coordinate tuple
`a` of `p` admits a distinct generalized normalized barycentric coordinate tuple `a' ≠ a` of `p`. -/
theorem exists_ne_isNormBaryCoords_of_not_affineIndependent {x : ι → M}
    (hdep : ¬ AffineIndependent ℝ x) {p : M} {a : ι → ℝ} (ha : IsNormBaryCoords x p a) :
    ∃ a' : ι → ℝ, a' ≠ a ∧ IsNormBaryCoords x p a' := by
  rw [isNormBaryCoords_iff] at ha
  obtain ⟨w, hw_ne, hw0, hw_comb⟩ := not_affineIndependent_iff_exists_ne_zero.mp hdep
  simp only [isNormBaryCoords_iff]
  refine ⟨a + w, fun h ↦ hw_ne (by simpa using h),
    by simp [Finset.sum_add_distrib, ha.1, hw0],
    by simp [add_smul, Finset.sum_add_distrib, ← ha.2, hw_comb]⟩

/-- When `x` is not affinely independent, every generalized non-normalized barycentric coordinate
tuple `a` of `p` admits a generalized non-normalized coordinate tuple `a'` of `p` that is not a
scalar multiple of `a`. -/
theorem exists_not_smul_isNonnormBaryCoords_of_not_affineIndependent {x : ι → M}
    (hdep : ¬ AffineIndependent ℝ x) {p : M} {a : ι → ℝ} (ha : IsNonnormBaryCoords x p a) :
    ∃ a' : ι → ℝ, (∀ k : ℝ, a' ≠ k • a) ∧ IsNonnormBaryCoords x p a' := by
  rw [isNonnormBaryCoords_iff] at ha
  obtain ⟨w, hw_ne, hw0, hw_comb⟩ := not_affineIndependent_iff_exists_ne_zero.mp hdep
  simp only [isNonnormBaryCoords_iff]
  refine ⟨a + w, fun k hk ↦ ?_, by simp [Finset.sum_add_distrib, hw0, ha.1],
    by simp [Finset.sum_add_distrib, hw0, add_smul, ha.2, hw_comb]⟩
  have hsum := congrArg (fun f : ι → ℝ ↦ ∑ i, f i) hk
  simp only [Pi.add_apply, Finset.sum_add_distrib, hw0, add_zero, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hk1 : k = 1 := mul_right_cancel₀ ha.1 (by linarith)
  rw [hk1, one_smul] at hk
  exact hw_ne (by simpa using hk)

/-- On a finite-dimensional real module `M`, any family `x : ι → M` with
`Module.finrank ℝ M + 1 < Fintype.card ι` fails to be affinely independent. -/
theorem not_affineIndependent_of_finrank_add_one_lt [FiniteDimensional ℝ M]
    (hcard : Module.finrank ℝ M + 1 < Fintype.card ι) (x : ι → M) :
    ¬ AffineIndependent ℝ x := by
  intro hx
  have hle1 : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range x)) + 1 :=
    hx.card_le_finrank_succ
  have hle2 : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) ≤ Module.finrank ℝ M :=
    Submodule.finrank_le (vectorSpan ℝ (Set.range x))
  omega

/-- On a finite-dimensional real module `M` with `Module.finrank ℝ M + 1 < Fintype.card ι`, every
point `p ∈ affineSpan ℝ (Set.range x)` admits at least two distinct generalized normalized
barycentric coordinate tuples. -/
theorem exists_pair_isNormBaryCoords_of_finrank_add_one_lt [FiniteDimensional ℝ M]
    (hcard : Module.finrank ℝ M + 1 < Fintype.card ι) {x : ι → M} {p : M}
    (hp : p ∈ affineSpan ℝ (Set.range x)) :
    ∃ a₁ a₂ : ι → ℝ, a₁ ≠ a₂ ∧ IsNormBaryCoords x p a₁ ∧ IsNormBaryCoords x p a₂ := by
  obtain ⟨a₁, ha₁⟩ := exists_isNormBaryCoords_of_mem_affineSpan hp
  obtain ⟨a₂, hne, ha₂⟩ := exists_ne_isNormBaryCoords_of_not_affineIndependent
    (not_affineIndependent_of_finrank_add_one_lt hcard x) ha₁
  exact ⟨a₁, a₂, hne.symm, ha₁, ha₂⟩

end BarycentricCoordinates

section DisplacementVectors

variable {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The coordinate sum `∑ i, vbar i` of any generalized displacement vector vanishes. -/
theorem sum_eq_zero_of_isDispVector {x : ι → M} {v : M} {vbar : ι → ℝ}
    (hv : IsDispVector x v vbar) : ∑ i, vbar i = 0 := by
  rw [isDispVector_iff] at hv
  obtain ⟨_, a, ha, hav⟩ := hv
  have h1 := ha.sum_eq_one
  have h2 := hav.sum_eq_one
  simp only [Pi.add_apply, Finset.sum_add_distrib] at h2
  linarith

/-- Dot-notation alias for `sum_eq_zero_of_isDispVector`. -/
theorem IsDispVector.sum_eq_zero {x : ι → M} {v : M} {vbar : ι → ℝ}
    (hv : IsDispVector x v vbar) : ∑ i, vbar i = 0 :=
  sum_eq_zero_of_isDispVector hv

/-- Any generalized displacement vector `vbar` of `v` reconstructs `v` via
`∑ i, vbar i • x i = v`. -/
theorem linearCombination_eq_of_isDispVector {x : ι → M} {v : M} {vbar : ι → ℝ}
    (hv : IsDispVector x v vbar) : ∑ i, vbar i • x i = v := by
  rw [isDispVector_iff] at hv
  obtain ⟨p, a, ha, hav⟩ := hv
  rw [isNormBaryCoords_iff] at ha hav
  have hvp : v + p = (∑ i, vbar i • x i) + p := by
    calc
      v + p = ∑ i, (a + vbar) i • x i := hav.2
      _ = (∑ i, a i • x i) + ∑ i, vbar i • x i := by
        simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      _ = p + ∑ i, vbar i • x i := by rw [← ha.2]
      _ = (∑ i, vbar i • x i) + p := add_comm p _
  exact add_right_cancel hvp.symm

/-- Dot-notation alias for `linearCombination_eq_of_isDispVector`. -/
theorem IsDispVector.sum_smul_eq {x : ι → M} {v : M} {vbar : ι → ℝ}
    (hv : IsDispVector x v vbar) : ∑ i, vbar i • x i = v :=
  linearCombination_eq_of_isDispVector hv

/-- Differences of generalized normalized barycentric coordinates of two points `p, q : M` yield a
generalized displacement vector of `p - q`. -/
theorem IsNormBaryCoords.sub_isDispVector {x : ι → M} {p q : M} {a b : ι → ℝ}
    (ha : IsNormBaryCoords x p a) (hb : IsNormBaryCoords x q b) :
    IsDispVector x (p - q) (a - b) :=
  isDispVector_iff.mpr ⟨q, b, hb, by simpa [sub_add_cancel] using ha⟩

/-- Negating a generalized displacement vector of `v` yields a generalized displacement vector of
`-v`. -/
theorem IsDispVector.neg {x : ι → M} {v : M} {vbar : ι → ℝ}
    (hv : IsDispVector x v vbar) : IsDispVector x (-v) (-vbar) := by
  rw [isDispVector_iff] at hv ⊢
  obtain ⟨p, a, ha, hav⟩ := hv
  exact ⟨v + p, a + vbar, hav, by simpa using ha⟩

/-- When `ι` is nonempty, the zero coordinate vector is a generalized displacement vector of `0`. -/
theorem isDispVector_zero [Nonempty ι] (x : ι → M) : IsDispVector x 0 0 := by
  rw [isDispVector_iff]
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨x i₀, Pi.single i₀ 1, isNormBaryCoords_single x i₀, by simp⟩

/-- When `ι` is nonempty, `vbar` is a generalized displacement vector of `v` if and only if
`∑ i, vbar i = 0` and `∑ i, vbar i • x i = v`. -/
theorem isDispVector_iff_sum_eq_zero_and_sum_smul [Nonempty ι] {x : ι → M} {v : M}
    {vbar : ι → ℝ} :
    IsDispVector x v vbar ↔ (∑ i, vbar i = 0) ∧ ∑ i, vbar i • x i = v := by
  constructor
  · exact fun hv ↦ ⟨hv.sum_eq_zero, hv.sum_smul_eq⟩
  · rintro ⟨hsum, hcomb⟩
    rw [isDispVector_iff]
    classical
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have ha : IsNormBaryCoords x (x i₀) (Pi.single i₀ 1) := isNormBaryCoords_single x i₀
    refine ⟨x i₀, Pi.single i₀ 1, ha, isNormBaryCoords_iff.mpr ⟨?_, ?_⟩⟩
    · simp [Pi.add_apply, Finset.sum_add_distrib, ha.sum_eq_one, hsum]
    · simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha.sum_smul_eq, hcomb, add_comm]

/-- When `x` affinely spans `M` (`affineSpan ℝ (Set.range x) = ⊤`), every vector `v : M` admits a
generalized displacement vector with respect to `x`. -/
theorem exists_isDispVector_of_affineSpan_eq_top {x : ι → M}
    (hspan : affineSpan ℝ (Set.range x) = ⊤) (v : M) :
    ∃ vbar : ι → ℝ, IsDispVector x v vbar := by
  obtain ⟨a, ha⟩ := exists_isNormBaryCoords_of_affineSpan_eq_top hspan 0
  obtain ⟨b, hb⟩ := exists_isNormBaryCoords_of_affineSpan_eq_top hspan v
  exact ⟨b - a, by simpa using hb.sub_isDispVector ha⟩

/-- When `x` is in general position (`AffineIndependent ℝ x`), the generalized displacement vector
of any `v : M` is unique. -/
theorem eq_of_isDispVector {x : ι → M} (hx : AffineIndependent ℝ x) {v : M}
    {vbar₁ vbar₂ : ι → ℝ} (hv₁ : IsDispVector x v vbar₁) (hv₂ : IsDispVector x v vbar₂) :
    vbar₁ = vbar₂ := by
  ext i
  exact hx.eq_of_sum_eq_sum (s := Finset.univ)
    (hv₁.sum_eq_zero.trans hv₂.sum_eq_zero.symm)
    (hv₁.sum_smul_eq.trans hv₂.sum_smul_eq.symm) i (Finset.mem_univ i)

/-- Existence and uniqueness of generalized displacement vectors for every `v : M` when `x` is
affinely independent and affinely spans `M`. -/
theorem existsUnique_isDispVector_of_affineBasis {x : ι → M} (hx : AffineIndependent ℝ x)
    (hspan : affineSpan ℝ (Set.range x) = ⊤) (v : M) :
    ∃! vbar : ι → ℝ, IsDispVector x v vbar := by
  obtain ⟨vbar, hv⟩ := exists_isDispVector_of_affineSpan_eq_top hspan v
  exact ⟨vbar, hv, fun _ hv' ↦ eq_of_isDispVector hx hv' hv⟩

/-- When `x` is not affinely independent, every generalized displacement vector `vbar` of `v`
admits a distinct generalized displacement vector `vbar' ≠ vbar` of the same vector `v`. -/
theorem exists_ne_isDispVector_of_not_affineIndependent {x : ι → M}
    (hdep : ¬ AffineIndependent ℝ x) {v : M} {vbar : ι → ℝ} (hv : IsDispVector x v vbar) :
    ∃ vbar' : ι → ℝ, vbar' ≠ vbar ∧ IsDispVector x v vbar' := by
  have hv0 : ∑ i, vbar i = 0 := hv.sum_eq_zero
  simp only [isDispVector_iff] at hv ⊢
  obtain ⟨p, a, ha, hav⟩ := hv
  rw [isNormBaryCoords_iff] at ha hav
  obtain ⟨w, hw_ne, hw0, hw_comb⟩ := not_affineIndependent_iff_exists_ne_zero.mp hdep
  refine ⟨vbar + w, fun h ↦ hw_ne (by simpa using h),
    p, a, isNormBaryCoords_iff.mpr ha, isNormBaryCoords_iff.mpr ⟨?_, ?_⟩⟩
  · simp [Pi.add_apply, Finset.sum_add_distrib, ha.1, hv0, hw0]
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have h1 : ∑ i, a i • x i + ∑ i, vbar i • x i = v + p := by
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using hav.2.symm
    rw [← add_assoc, h1, hw_comb, add_zero]

/-- On a finite-dimensional real module `M` with `Module.finrank ℝ M + 1 < Fintype.card ι` and
`affineSpan ℝ (Set.range x) = ⊤`, every vector `v : M` admits at least two distinct generalized
displacement vectors. -/
theorem exists_pair_isDispVector_of_finrank_add_one_lt [FiniteDimensional ℝ M]
    (hcard : Module.finrank ℝ M + 1 < Fintype.card ι) {x : ι → M}
    (hspan : affineSpan ℝ (Set.range x) = ⊤) (v : M) :
    ∃ vbar₁ vbar₂ : ι → ℝ,
      vbar₁ ≠ vbar₂ ∧ IsDispVector x v vbar₁ ∧ IsDispVector x v vbar₂ := by
  obtain ⟨vbar₁, hv₁⟩ := exists_isDispVector_of_affineSpan_eq_top hspan v
  obtain ⟨vbar₂, hne, hv₂⟩ := exists_ne_isDispVector_of_not_affineIndependent
    (not_affineIndependent_of_finrank_add_one_lt hcard x) hv₁
  exact ⟨vbar₁, vbar₂, hne.symm, hv₁, hv₂⟩

end DisplacementVectors

end Papers.arxiv_2212_11712
