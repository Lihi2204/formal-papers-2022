module

/- Source paper attribution (adapted work):
   Adapted from: Brett Leroux, Luis Rademacher, "Expansion of random 0/1 polytopes",
   arXiv:2207.03627 (https://arxiv.org/abs/2207.03627; published in Random Structures &
   Algorithms, 2023, https://doi.org/10.1002/rsa.21184). Copyright © 2022–2023 Brett Leroux
   and Luis Rademacher, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2207_03627.Polytope

/-!
# Coordinate Projection Lemmas for Edge and Vertex Expansion of $0/1$ Polytopes

Orthogonal coordinate projections of $0/1$ polytopes in `EuclideanSpace ℝ (Fin d)` onto $k$
coordinates, characterization of full cube coverage under coordinate projection, an interior
vertex-boundary lower bound for finite simple graphs, and the projection lemmas transferring edge
expansion and vertex expansion of the $k$-dimensional hypercube $C^k$ to any $0/1$ polytope
covering $C^k$ with bounded fiber sizes.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2207_03627`:

- **Interior vertex-boundary bound**: `vertexIsoperimetric_interior_bound`.
- **Coordinate projections and cube coverage**: `coordProjCLM`, `coordProjCLM_def`,
  `coordProjCLM_apply`, `coordProjCLM_boolToVec`, `prefixProjCLM`,
  `prefixProjCLM_def`, `prefixProjCLM_apply`, `prefixProjCLM_boolToVec`,
  `coordProjCLM_image_zeroOnePolytope`,
  `coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff`,
  `IsZeroOnePolytope.coordProjCLM_image_eq_unitCube_iff`.
- **Edge-expansion projection lemma**: `hasPolytopeEdgeExpansion_of_coordProj`,
  `one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj`,
  `IsZeroOnePolytope.hasPolytopeEdgeExpansion_of_coordProj`,
  `IsZeroOnePolytope.one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj`.
- **Vertex-expansion projection lemma**: `hasPolytopeVertexExpansion_of_coordProj`,
  `one_div_eight_mul_sqrt_le_polytopeVertexExpansion_of_coordProj`,
  `IsZeroOnePolytope.hasPolytopeVertexExpansion_of_coordProj`,
  `IsZeroOnePolytope.one_div_eight_mul_sqrt_le_polytopeVertexExpansion_of_coordProj`.
- **Concrete non-vacuity witnesses**:
  `one_div_four_le_polytopeEdgeExpansion_unitCube_two`,
  `one_div_sixteen_le_polytopeVertexExpansion_unitCube_two`.

## Source correspondence

- `main.tex` (`arXiv:2207.03627`):
  - : `coordProjCLM`, `prefixProjCLM`,
    `coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff`,
    `IsZeroOnePolytope.coordProjCLM_image_eq_unitCube_iff`,
    `hasPolytopeEdgeExpansion_of_coordProj`,
    `one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj`,
    `IsZeroOnePolytope.hasPolytopeEdgeExpansion_of_coordProj`,
    `IsZeroOnePolytope.one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj`.
  -  (vertex-expansion counterpart of the projection lemma):
    `vertexIsoperimetric_interior_bound`,
    `hasPolytopeVertexExpansion_of_coordProj`,
    `one_div_eight_mul_sqrt_le_polytopeVertexExpansion_of_coordProj`,
    `IsZeroOnePolytope.hasPolytopeVertexExpansion_of_coordProj`,
    `IsZeroOnePolytope.one_div_eight_mul_sqrt_le_polytopeVertexExpansion_of_coordProj`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Convex

namespace Papers.arxiv_2207_03627

/-! ### Interior vertex-boundary lower bound for finite simple graphs -/

section InteriorBoundary

/-- If every nonempty vertex subset `A` of a finite simple graph `G` with `2 * |A| ≤ |V|` has
exterior vertex boundary of size at least `α * |A|` (`0 ≤ α`), then every vertex subset `W` with
`2 * |W| ≤ |V|` contains at least `(α / (1 + α)) * |W|` vertices in the exterior vertex boundary of
its complement `(W : Set V)ᶜ`. -/
theorem vertexIsoperimetric_interior_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ A : Finset V, 0 < A.card → 2 * A.card ≤ Fintype.card V →
      α * (A.card : ℝ) ≤ ((G.extBoundarySet (A : Set V)).ncard : ℝ))
    {W : Finset V} (hWhalf : 2 * W.card ≤ Fintype.card V) :
    (α / (1 + α)) * (W.card : ℝ) ≤
      ((G.extBoundarySet ((W : Set V)ᶜ)).ncard : ℝ) := by
  classical
  let B : Finset V := (G.extBoundarySet ((W : Set V)ᶜ)).toFinset
  have hBcard : B.card = (G.extBoundarySet ((W : Set V)ᶜ)).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hBW : B ⊆ W := by
    intro v hv
    have hvnot : v ∉ ((W : Set V)ᶜ) :=
      (SimpleGraph.mem_extBoundarySet_iff.mp (Set.mem_toFinset.mp hv)).2
    exact Finset.mem_coe.mp (not_not.mp hvnot)
  let W' : Finset V := W \ B
  have hcard_split : W'.card + B.card = W.card := Finset.card_sdiff_add_card_eq_card hBW
  have hbdry_sub : G.extBoundarySet (W' : Set V) ⊆ (B : Set V) := by
    intro y hy
    obtain ⟨⟨x, hxW', hxy⟩, hyW'⟩ := SimpleGraph.mem_extBoundarySet_iff.mp hy
    obtain ⟨hxW, hxB⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hxW')
    have hyW : y ∈ W := by
      by_contra hyW
      have hx_in_B : x ∈ B :=
        Set.mem_toFinset.mpr (SimpleGraph.mem_extBoundarySet_iff.mpr
          ⟨⟨y, hyW, hxy.symm⟩, not_not.mpr hxW⟩)
      exact hxB hx_in_B
    have hyB : y ∈ B := by
      by_contra hyB
      exact hyW' (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hyW, hyB⟩))
    exact Finset.mem_coe.mpr hyB
  have hbdry_le : (G.extBoundarySet (W' : Set V)).ncard ≤ B.card := by
    have h := Set.ncard_le_ncard hbdry_sub B.finite_toSet
    rwa [Set.ncard_coe_finset] at h
  rw [← hBcard]
  have h1α : (0 : ℝ) < 1 + α := by linarith
  rcases Nat.eq_zero_or_pos W'.card with hW'0 | hW'pos
  · have hBW_eq : B.card = W.card := by omega
    rw [hBW_eq]
    have hfrac : α / (1 + α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) W.card]
  · have hW'half : 2 * W'.card ≤ Fintype.card V := by omega
    have hαW' : α * (W'.card : ℝ) ≤ (B.card : ℝ) :=
      (hα W' hW'pos hW'half).trans (by exact_mod_cast hbdry_le)
    have hsplitR : (W'.card : ℝ) + (B.card : ℝ) = (W.card : ℝ) := by exact_mod_cast hcard_split
    have hmul : α * (W.card : ℝ) ≤ (1 + α) * (B.card : ℝ) := by nlinarith
    calc (α / (1 + α)) * (W.card : ℝ)
        = (α * (W.card : ℝ)) / (1 + α) := by ring
      _ ≤ ((1 + α) * (B.card : ℝ)) / (1 + α) := by gcongr
      _ = (B.card : ℝ) := by field_simp [h1α.ne']

end InteriorBoundary

/-! ### Coordinate projections and unit-cube coverage -/

section CoordProjection

/-- Orthogonal coordinate projection from `EuclideanSpace ℝ (Fin d)` onto the `k` coordinates
indexed by an embedding `ι : Fin k ↪ Fin d`. -/
def coordProjCLM {k d : ℕ} (ι : Fin k ↪ Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 (fun j ↦ x (ι j))
  map_add' x y := by ext j; rfl
  map_smul' r x := by ext j; rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
    (continuous_pi fun j ↦ (EuclideanSpace.proj (ι j)).continuous)

/-- Definitional unfolding of `coordProjCLM`. -/
theorem coordProjCLM_def {k d : ℕ} (ι : Fin k ↪ Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProjCLM ι x = WithLp.toLp 2 (fun j ↦ x (ι j)) := rfl

/-- Coordinate evaluation of `coordProjCLM`. -/
@[simp, grind =]
theorem coordProjCLM_apply {k d : ℕ} (ι : Fin k ↪ Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    coordProjCLM ι x j = x (ι j) := rfl

/-- Action of `coordProjCLM` on canonical `{0, 1}`-vectors `boolToVec v`. -/
@[simp]
theorem coordProjCLM_boolToVec {k d : ℕ} (ι : Fin k ↪ Fin d) (v : Fin d → Bool) :
    coordProjCLM ι (boolToVec v) = boolToVec (v ∘ ι) := by
  ext j
  simp [coordProjCLM_apply, boolToVec_apply]

/-- Orthogonal projection from `EuclideanSpace ℝ (Fin d)` onto the first `k` coordinates (`k ≤ d`).
-/
def prefixProjCLM {k d : ℕ} (hkd : k ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  coordProjCLM (Fin.castLEEmb hkd)

/-- Definitional unfolding of `prefixProjCLM`. -/
theorem prefixProjCLM_def {k d : ℕ} (hkd : k ≤ d) :
    prefixProjCLM hkd = coordProjCLM (Fin.castLEEmb hkd) := rfl

/-- Coordinate evaluation of `prefixProjCLM`. -/
@[simp, grind =]
theorem prefixProjCLM_apply {k d : ℕ} (hkd : k ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    prefixProjCLM hkd x j = x (Fin.castLE hkd j) := rfl

/-- Action of `prefixProjCLM` on canonical `{0, 1}`-vectors `boolToVec v`. -/
@[simp]
theorem prefixProjCLM_boolToVec {k d : ℕ} (hkd : k ≤ d) (v : Fin d → Bool) :
    prefixProjCLM hkd (boolToVec v) = boolToVec (v ∘ Fin.castLE hkd) :=
  coordProjCLM_boolToVec (Fin.castLEEmb hkd) v

/-- The image of a $0/1$ polytope `zeroOnePolytope V` under `coordProjCLM ι` is the $0/1$ polytope
generated by the restricted Boolean vectors `(· ∘ ι) '' V`. -/
theorem coordProjCLM_image_zeroOnePolytope {k d : ℕ} (ι : Fin k ↪ Fin d)
    (V : Set (Fin d → Bool)) :
    coordProjCLM ι '' zeroOnePolytope V = zeroOnePolytope ((· ∘ ι) '' V) := by
  rw [zeroOnePolytope_def, zeroOnePolytope_def]
  have hlin := (coordProjCLM ι).toLinearMap.image_convexHull (boolToVec '' V)
  change coordProjCLM ι '' convexHull ℝ (boolToVec '' V) =
    convexHull ℝ (coordProjCLM ι '' (boolToVec '' V)) at hlin
  rw [hlin]
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v ∘ ι, ⟨v, hv, rfl⟩, (coordProjCLM_boolToVec ι v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨boolToVec v, ⟨v, hv, rfl⟩, coordProjCLM_boolToVec ι v⟩

/-- A coordinate projection of `zeroOnePolytope V` equals `unitCube k` if and only if every
Boolean vector `u : Fin k → Bool` arises as `v ∘ ι` for some `v ∈ V`. -/
theorem coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff {k d : ℕ} (ι : Fin k ↪ Fin d)
    (V : Set (Fin d → Bool)) :
    coordProjCLM ι '' zeroOnePolytope V = unitCube k ↔
      ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u := by
  rw [coordProjCLM_image_zeroOnePolytope, ← zeroOnePolytope_univ_eq_unitCube k]
  constructor
  · intro h u
    have he := congrArg (Set.extremePoints ℝ) h
    rw [extremePoints_zeroOnePolytope, extremePoints_zeroOnePolytope] at he
    have hu : boolToVec u ∈ boolToVec '' ((· ∘ ι) '' V) := he.symm ▸ ⟨u, mem_univ u, rfl⟩
    obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := hu
    exact ⟨v, hv, boolToVec_injective hw⟩
  · intro h
    have huniv : (· ∘ ι) '' V = Set.univ := Set.eq_univ_iff_forall.mpr h
    rw [huniv]

/-- For any $0/1$ polytope `P ⊆ EuclideanSpace ℝ (Fin d)`, its coordinate projection
`coordProjCLM ι '' P` equals `unitCube k` if and only if every vertex of `unitCube k` appears in
`coordProjCLM ι '' P.extremePoints ℝ`. -/
theorem IsZeroOnePolytope.coordProjCLM_image_eq_unitCube_iff {k d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsZeroOnePolytope P) (ι : Fin k ↪ Fin d) :
    coordProjCLM ι '' P = unitCube k ↔
      (unitCube k).extremePoints ℝ ⊆ coordProjCLM ι '' P.extremePoints ℝ := by
  obtain ⟨V, rfl⟩ := hP
  rw [coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff, extremePoints_unitCube,
    extremePoints_zeroOnePolytope]
  constructor
  · intro h x hx
    obtain ⟨u, rfl⟩ := Set.mem_range.mp hx
    obtain ⟨v, hv, rfl⟩ := h u
    exact ⟨boolToVec v, ⟨v, hv, rfl⟩, coordProjCLM_boolToVec ι v⟩
  · intro h u
    obtain ⟨_, ⟨v, hv, rfl⟩, hvu⟩ := h (Set.mem_range_self u)
    rw [coordProjCLM_boolToVec] at hvu
    exact ⟨v, hv, boolToVec_injective hvu⟩

end CoordProjection

/-! ### Private lifting and fiber-counting helpers -/

section ProjectionHelpers

private lemma pos_of_cov_and_fiber {k d : ℕ} (ι : Fin k ↪ Fin d) {V : Set (Fin d → Bool)}
    {c : ℝ} (hcov : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u)
    (hfib : ∀ u : Fin k → Bool, ({v ∈ V | v ∘ ι = u}.ncard : ℝ) ≤ c) : 0 < c := by
  obtain ⟨v, hv, hvu⟩ := hcov (fun _ ↦ false)
  have hpos : 1 ≤ {w ∈ V | w ∘ ι = fun _ ↦ false}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv, hvu⟩
  have h1 : (1 : ℝ) ≤ ({w ∈ V | w ∘ ι = fun _ ↦ false}.ncard : ℝ) := by exact_mod_cast hpos
  exact lt_of_lt_of_le zero_lt_one (h1.trans (hfib _))

private lemma ncard_bool_fiber_eq_ncard_preimage_extremePoints {k d : ℕ} (ι : Fin k ↪ Fin d)
    (V : Set (Fin d → Bool)) (u : Fin k → Bool) :
    {v ∈ V | v ∘ ι = u}.ncard =
      (coordProjCLM ι ⁻¹' {boolToVec u} ∩ (zeroOnePolytope V).extremePoints ℝ).ncard := by
  have himg : boolToVec '' {v ∈ V | v ∘ ι = u} =
      coordProjCLM ι ⁻¹' {boolToVec u} ∩ (zeroOnePolytope V).extremePoints ℝ := by
    ext x
    rw [extremePoints_zeroOnePolytope]
    simp only [Set.mem_image, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, ⟨hv, rfl⟩, rfl⟩
      exact ⟨coordProjCLM_boolToVec ι v, v, hv, rfl⟩
    · rintro ⟨hx, v, hv, rfl⟩
      rw [coordProjCLM_boolToVec] at hx
      exact ⟨v, ⟨hv, boolToVec_injective hx⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ boolToVec_injective]

private lemma two_le_ncard_of_cov {k d : ℕ} (hk : 1 ≤ k) (ι : Fin k ↪ Fin d)
    {V : Set (Fin d → Bool)} (hcov : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u) :
    2 ≤ V.ncard := by
  obtain ⟨v₀, hv₀, hv₀u⟩ := hcov (fun _ ↦ false)
  obtain ⟨v₁, hv₁, hv₁u⟩ := hcov (fun _ ↦ true)
  have hne : v₀ ≠ v₁ := fun h ↦ by
    have h0 : (v₀ ∘ ι) ⟨0, hk⟩ = (v₁ ∘ ι) ⟨0, hk⟩ := by rw [h]
    rw [hv₀u, hv₁u] at h0
    simp at h0
  have hsub : ({v₀, v₁} : Set (Fin d → Bool)) ⊆ V := Set.pair_subset hv₀ hv₁
  calc 2 = ({v₀, v₁} : Set (Fin d → Bool)).ncard := (Set.ncard_pair hne).symm
    _ ≤ V.ncard := Set.ncard_le_ncard hsub (Set.toFinite V)

private lemma card_le_card_of_forall_exists_fiber {α β : Type*}
    (A : Finset α) (B : Finset β) (f : β → α)
    (h : ∀ a ∈ A, ∃ b ∈ B, f b = a) : A.card ≤ B.card := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · refine Finset.card_le_card_of_injOn
      (fun a ↦ if ha : a ∈ A then (h a ha).choose else (h a₀ ha₀).choose)
      (fun a ha ↦ by
        have haA : a ∈ A := Finset.mem_coe.mp ha
        simp only [haA, ↓reduceDIte]
        exact Finset.mem_coe.mpr (h a haA).choose_spec.1)
      (fun a₁ ha₁ a₂ ha₂ heq ↦ by
        have ha₁A : a₁ ∈ A := Finset.mem_coe.mp ha₁
        have ha₂A : a₂ ∈ A := Finset.mem_coe.mp ha₂
        simp only [ha₁A, ha₂A, ↓reduceDIte] at heq
        rw [← (h a₁ ha₁A).choose_spec.2, ← (h a₂ ha₂A).choose_spec.2, heq])

private lemma boolToVec_mem_extremePoints_zeroOnePolytope {d : ℕ} {V : Set (Fin d → Bool)}
    {v : Fin d → Bool} (hv : v ∈ V) :
    boolToVec v ∈ (zeroOnePolytope V).extremePoints ℝ := by
  rw [extremePoints_zeroOnePolytope]
  exact ⟨v, hv, rfl⟩

private noncomputable def vertToBool {d : ℕ} {V : Set (Fin d → Bool)}
    (x : (zeroOnePolytope V).extremePoints ℝ) : Fin d → Bool :=
  (show x.1 ∈ boolToVec '' V by rw [← extremePoints_zeroOnePolytope]; exact x.2).choose

private lemma vertToBool_mem {d : ℕ} {V : Set (Fin d → Bool)}
    (x : (zeroOnePolytope V).extremePoints ℝ) : vertToBool x ∈ V :=
  (show x.1 ∈ boolToVec '' V by rw [← extremePoints_zeroOnePolytope]; exact x.2).choose_spec.1

private lemma boolToVec_vertToBool {d : ℕ} {V : Set (Fin d → Bool)}
    (x : (zeroOnePolytope V).extremePoints ℝ) : boolToVec (vertToBool x) = x.1 :=
  (show x.1 ∈ boolToVec '' V by rw [← extremePoints_zeroOnePolytope]; exact x.2).choose_spec.2

private lemma vertToBool_injective {d : ℕ} {V : Set (Fin d → Bool)} :
    Function.Injective (vertToBool (V := V)) := by
  intro x y h
  apply Subtype.ext
  rw [← boolToVec_vertToBool x, ← boolToVec_vertToBool y, h]

private lemma coordProjCLM_vertToBool {k d : ℕ} (ι : Fin k ↪ Fin d) {V : Set (Fin d → Bool)}
    (x : (zeroOnePolytope V).extremePoints ℝ) :
    coordProjCLM ι x.1 = boolToVec (vertToBool x ∘ ι) := by
  rw [← boolToVec_vertToBool x, coordProjCLM_boolToVec]

private lemma card_le_card_image_mul_of_fiber_bound {k d : ℕ} (ι : Fin k ↪ Fin d)
    {V : Set (Fin d → Bool)} {c : ℝ}
    (hfib : ∀ u : Fin k → Bool, ({v ∈ V | v ∘ ι = u}.ncard : ℝ) ≤ c)
    (S : Finset ((zeroOnePolytope V).extremePoints ℝ)) :
    (S.card : ℝ) ≤ ((S.image (fun x ↦ vertToBool x ∘ ι)).card : ℝ) * c := by
  classical
  have hsum : S.card =
      ∑ u ∈ S.image (fun x ↦ vertToBool x ∘ ι),
        (S.filter fun x ↦ vertToBool x ∘ ι = u).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ hx ↦ Finset.mem_image_of_mem _ hx)
  have hfib_le : ∀ u : Fin k → Bool,
      ((S.filter fun x ↦ vertToBool x ∘ ι = u).card : ℝ) ≤ c := fun u ↦ by
    have hnat : (S.filter fun x ↦ vertToBool x ∘ ι = u).card ≤
        {v ∈ V | v ∘ ι = u}.ncard := by
      rw [← Set.coe_toFinset {v ∈ V | v ∘ ι = u}, Set.ncard_coe_finset]
      refine Finset.card_le_card_of_injOn vertToBool (fun x hx ↦ ?_)
        (fun x _ y _ h ↦ vertToBool_injective h)
      exact Finset.mem_coe.mpr (Set.mem_toFinset.mpr
        ⟨vertToBool_mem x, (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2⟩)
    exact (Nat.cast_le.mpr hnat).trans (hfib u)
  calc (S.card : ℝ)
      = ∑ u ∈ S.image (fun x ↦ vertToBool x ∘ ι),
          ((S.filter fun x ↦ vertToBool x ∘ ι = u).card : ℝ) := by
            rw [hsum]; push_cast; rfl
    _ ≤ ∑ _u ∈ S.image (fun x ↦ vertToBool x ∘ ι), c :=
          Finset.sum_le_sum fun u _ ↦ hfib_le u
    _ = ((S.image (fun x ↦ vertToBool x ∘ ι)).card : ℝ) * c := by
          rw [Finset.sum_const, nsmul_eq_mul]

private lemma exists_adj_of_walk_mem_notMem {α : Type*} {G : SimpleGraph α} (P : α → Prop)
    {u w : α} (p : G.Walk u w) (hu : P u) (hw : ¬ P w) :
    ∃ x y, P x ∧ ¬ P y ∧ G.Adj x y := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons a b c hadj p' ih =>
    by_cases hb : P b
    · exact ih hb hw
    · exact ⟨a, b, hu, hb, hadj⟩

private lemma exists_adj_within_fiber {k d : ℕ} (ι : Fin k ↪ Fin d) {V : Set (Fin d → Bool)}
    (hcov : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u)
    (S : Finset ((zeroOnePolytope V).extremePoints ℝ)) {u : Fin k → Bool}
    (ha : ∃ a ∈ S, vertToBool a ∘ ι = u) (hb : ∃ b ∉ S, vertToBool b ∘ ι = u) :
    ∃ x ∈ S, ∃ y ∉ S, vertToBool x ∘ ι = u ∧ vertToBool y ∘ ι = u ∧
      (polytopeGraph (zeroOnePolytope V)).Adj x y := by
  have hP : IsPolytope (zeroOnePolytope V) := isPolytope_zeroOnePolytope V
  have himg : coordProjCLM ι '' zeroOnePolytope V = unitCube k :=
    (coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff ι V).mpr hcov
  have hu_face : IsFace (coordProjCLM ι '' zeroOnePolytope V) {boolToVec u} := by
    rw [himg]
    exact ((isPolytope_unitCube k).isFace_iff_isExtreme (convex_singleton _)).mpr
      (isExtreme_singleton.mpr (boolToVec_mem_extremePoints_unitCube u))
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    zeroOnePolytope V ∩ coordProjCLM ι ⁻¹' {boolToVec u}
  have hF : IsFace (zeroOnePolytope V) F :=
    isFace_preimage_inter_of_isFace_image (coordProjCLM ι) hu_face
  have hFpoly : IsPolytope F := hP.of_isFace hF
  obtain ⟨a, haS, hau⟩ := ha
  obtain ⟨b, hbS, hbu⟩ := hb
  have haF : a.1 ∈ F.extremePoints ℝ := by
    rw [hF.extremePoints_eq]
    exact ⟨a.2, extremePoints_subset a.2, by
      rw [Set.mem_preimage, mem_singleton_iff, coordProjCLM_vertToBool, hau]⟩
  have hbF : b.1 ∈ F.extremePoints ℝ := by
    rw [hF.extremePoints_eq]
    exact ⟨b.2, extremePoints_subset b.2, by
      rw [Set.mem_preimage, mem_singleton_iff, coordProjCLM_vertToBool, hbu]⟩
  have hconn : (polytopeGraph F).Connected :=
    hFpoly.connected_polytopeGraph ⟨a.1, extremePoints_subset haF⟩
  obtain ⟨p⟩ := hconn ⟨a.1, haF⟩ ⟨b.1, hbF⟩
  let Q : F.extremePoints ℝ → Prop := fun z ↦
    (⟨z.1, (hF.extremePoints_eq.subset z.2).1⟩ : (zeroOnePolytope V).extremePoints ℝ) ∈ S
  obtain ⟨z₁, z₂, hz₁, hz₂, hadjF⟩ := exists_adj_of_walk_mem_notMem Q p haS hbS
  let x : (zeroOnePolytope V).extremePoints ℝ := ⟨z₁.1, (hF.extremePoints_eq.subset z₁.2).1⟩
  let y : (zeroOnePolytope V).extremePoints ℝ := ⟨z₂.1, (hF.extremePoints_eq.subset z₂.2).1⟩
  have hx_proj : vertToBool x ∘ ι = u := by
    have h1 : coordProjCLM ι x.1 = boolToVec u :=
      mem_singleton_iff.mp (hF.extremePoints_eq.subset z₁.2).2.2
    rw [coordProjCLM_vertToBool] at h1
    exact boolToVec_injective h1
  have hy_proj : vertToBool y ∘ ι = u := by
    have h2 : coordProjCLM ι y.1 = boolToVec u :=
      mem_singleton_iff.mp (hF.extremePoints_eq.subset z₂.2).2.2
    rw [coordProjCLM_vertToBool] at h2
    exact boolToVec_injective h2
  exact ⟨x, hz₁, y, hz₂, hx_proj, hy_proj, (hF.polytopeGraph_adj_iff hP z₁ z₂).mp hadjF⟩

private lemma exists_adj_lift_hypercube_edge {k d : ℕ} (ι : Fin k ↪ Fin d) {V : Set (Fin d → Bool)}
    (hcov : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u)
    {u m : Fin k → Bool} (hadj : (SimpleGraph.hypercubeGraph k).Adj u m)
    {t : (zeroOnePolytope V).extremePoints ℝ} (ht : vertToBool t ∘ ι = m) :
    ∃ s : (zeroOnePolytope V).extremePoints ℝ,
      vertToBool s ∘ ι = u ∧ (polytopeGraph (zeroOnePolytope V)).Adj s t := by
  have hP : IsPolytope (zeroOnePolytope V) := isPolytope_zeroOnePolytope V
  have himg : coordProjCLM ι '' zeroOnePolytope V = unitCube k :=
    (coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff ι V).mpr hcov
  have hne : boolToVec u ≠ boolToVec m := boolToVec_injective.ne hadj.ne
  have he : IsFace (coordProjCLM ι '' zeroOnePolytope V) (segment ℝ (boolToVec u) (boolToVec m)) :=
    by
    rw [himg]
    have hcube := (unitCubeGraphIso k).symm.map_rel_iff.mpr hadj
    rw [unitCubeGraphIso_symm_apply, unitCubeGraphIso_symm_apply, polytopeGraph_adj] at hcube
    exact hcube.2
  have hu_mem : boolToVec u ∈ coordProjCLM ι '' zeroOnePolytope V :=
    himg.symm ▸ boolToVec_mem_unitCube u
  have hverts : ∀ x ∈ (zeroOnePolytope V).extremePoints ℝ,
      coordProjCLM ι x ∈ segment ℝ (boolToVec u) (boolToVec m) →
        coordProjCLM ι x = boolToVec u ∨ coordProjCLM ι x = boolToVec m := by
    intro x hx hseg
    let w : Fin k → Bool := vertToBool ⟨x, hx⟩ ∘ ι
    have hxw : coordProjCLM ι x = boolToVec w := coordProjCLM_vertToBool ι ⟨x, hx⟩
    rw [hxw] at hseg ⊢
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_smul, zero_add, one_smul] at hcomb
      exact Or.inr hcomb.symm
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        rw [ha1, zero_smul, add_zero, one_smul] at hcomb
        exact Or.inl hcomb.symm
      · exact Or.inl <|
          ((mem_extremePoints_iff_left.mp (boolToVec_mem_extremePoints_unitCube w)).2
            (boolToVec u) (boolToVec_mem_unitCube u)
            (boolToVec m) (boolToVec_mem_unitCube m)
            ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩).symm
  have htπ : coordProjCLM ι t.1 = boolToVec m := by
    rw [coordProjCLM_vertToBool, ht]
  obtain ⟨s, hs, hsπ, hadjP⟩ :=
    hP.exists_adj_mem_preimage_of_isFace_image (coordProjCLM ι) hne he hu_mem hverts t.2 htπ
  have hs_proj : vertToBool ⟨s, hs⟩ ∘ ι = u :=
    boolToVec_injective ((coordProjCLM_vertToBool ι ⟨s, hs⟩).symm.trans hsπ)
  exact ⟨⟨s, hs⟩, hs_proj, hadjP.symm⟩

private lemma outCutArcCount_compl {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) :
    G.toDigraph.outCutArcCount Sᶜ = G.toDigraph.outCutArcCount S := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter, Digraph.outCutArcCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      not_not, SimpleGraph.toDigraph_adj] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.toDigraph_adj] at hq
    exact ⟨(q.2, q.1), by simp [hq.1, hq.2.1, hq.2.2.symm], rfl⟩

private lemma exists_notMem_with_proj {k d : ℕ} (ι : Fin k ↪ Fin d) {V : Set (Fin d → Bool)}
    (hcov : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u)
    (S₁ S₂ : Finset ((zeroOnePolytope V).extremePoints ℝ))
    (hS₂ : ∀ x, x ∈ S₂ ↔ x ∉ S₁)
    {m : Fin k → Bool}
    (hm : m ∉ S₁.image (fun x ↦ vertToBool x ∘ ι) \ S₂.image (fun x ↦ vertToBool x ∘ ι)) :
    ∃ t : (zeroOnePolytope V).extremePoints ℝ, t ∉ S₁ ∧ vertToBool t ∘ ι = m := by
  obtain ⟨v, hvV, hvm⟩ := hcov m
  let x₀ : (zeroOnePolytope V).extremePoints ℝ :=
    ⟨boolToVec v, boolToVec_mem_extremePoints_zeroOnePolytope hvV⟩
  have hx₀_proj : vertToBool x₀ ∘ ι = m := by
    have h1 : vertToBool x₀ = v := boolToVec_injective (boolToVec_vertToBool x₀)
    rw [h1, hvm]
  by_cases hx₀S : x₀ ∈ S₁
  · have hmS : m ∈ S₁.image (fun x ↦ vertToBool x ∘ ι) :=
      Finset.mem_image.mpr ⟨x₀, hx₀S, hx₀_proj⟩
    have hmT : m ∈ S₂.image (fun x ↦ vertToBool x ∘ ι) := by
      by_contra hnot
      exact hm (Finset.mem_sdiff.mpr ⟨hmS, hnot⟩)
    obtain ⟨t, htT, htm⟩ := Finset.mem_image.mp hmT
    exact ⟨t, (hS₂ t).mp htT, htm⟩
  · exact ⟨x₀, hx₀S, hx₀_proj⟩

private lemma edge_cut_ge_of_half_pure {k d : ℕ} (ι : Fin k ↪ Fin d) {V : Set (Fin d → Bool)}
    {c s : ℝ} (hc : 0 < c) (hcov : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u)
    (hfib : ∀ u : Fin k → Bool, ({v ∈ V | v ∘ ι = u}.ncard : ℝ) ≤ c)
    (S₁ S₂ : Finset ((zeroOnePolytope V).extremePoints ℝ))
    (hS₂ : ∀ x, x ∈ S₂ ↔ x ∉ S₁)
    (hs : s ≤ (S₁.card : ℝ))
    (hU : 2 * (S₁.image (fun x ↦ vertToBool x ∘ ι) \
      S₂.image (fun x ↦ vertToBool x ∘ ι)).card ≤ 2 ^ k) :
    s / (2 * c) ≤
      (@Digraph.outCutArcCount _ (isPolytope_zeroOnePolytope V).extremePoints_finite.fintype
        (polytopeGraph (zeroOnePolytope V)).toDigraph S₁ : ℝ) := by
  classical
  let _ : Fintype ((zeroOnePolytope V).extremePoints ℝ) :=
    (isPolytope_zeroOnePolytope V).extremePoints_finite.fintype
  let proj : (zeroOnePolytope V).extremePoints ℝ → (Fin k → Bool) := fun x ↦ vertToBool x ∘ ι
  let π₁ : Finset (Fin k → Bool) := S₁.image proj
  let π₂ : Finset (Fin k → Bool) := S₂.image proj
  let M : Finset (Fin k → Bool) := π₁ ∩ π₂
  let U₁ : Finset (Fin k → Bool) := π₁ \ π₂
  let cutP : Finset (((zeroOnePolytope V).extremePoints ℝ) ×
      ((zeroOnePolytope V).extremePoints ℝ)) :=
    Finset.univ.filter fun p ↦ p.1 ∈ S₁ ∧ p.2 ∉ S₁ ∧ (polytopeGraph (zeroOnePolytope V)).Adj p.1 p.2
  have hcutP_eq :
      @Digraph.outCutArcCount _ (isPolytope_zeroOnePolytope V).extremePoints_finite.fintype
        (polytopeGraph (zeroOnePolytope V)).toDigraph S₁ = cutP.card := by
    rw [Digraph.outCutArcCount_eq_card_filter]
    refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
    simp [cutP]
  rw [hcutP_eq]
  have hπ₁_ge : s / c ≤ (π₁.card : ℝ) := by
    rw [div_le_iff₀ hc]
    exact hs.trans (card_le_card_image_mul_of_fiber_bound ι hfib S₁)
  by_cases hM : s / (2 * c) ≤ (M.card : ℝ)
  · have hstep : ∀ u ∈ M, ∃ p ∈ cutP, proj p.1 = u := fun u hu ↦ by
      obtain ⟨hu₁, hu₂⟩ := Finset.mem_inter.mp hu
      obtain ⟨a, ha₁, hau⟩ := Finset.mem_image.mp hu₁
      obtain ⟨b, hb₂, hbu⟩ := Finset.mem_image.mp hu₂
      obtain ⟨x, hx₁, y, hy₁, hxu, _, hadj⟩ :=
        exists_adj_within_fiber ι hcov S₁ ⟨a, ha₁, hau⟩ ⟨b, (hS₂ b).mp hb₂, hbu⟩
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁, hy₁, hadj⟩, hxu⟩
    have hcard_le : M.card ≤ cutP.card :=
      card_le_card_of_forall_exists_fiber M cutP (fun p ↦ proj p.1) hstep
    exact hM.trans (by exact_mod_cast hcard_le)
  · push Not at hM
    have hsplit : U₁.card + M.card = π₁.card := Finset.card_sdiff_add_card_inter π₁ π₂
    have hU₁_ge : s / (2 * c) ≤ (U₁.card : ℝ) := by
      have hsplitR : (U₁.card : ℝ) + (M.card : ℝ) = (π₁.card : ℝ) := by exact_mod_cast hsplit
      have hhalf : s / (2 * c) + s / (2 * c) = s / c := by ring
      linarith
    have hQcut : U₁.card ≤ (SimpleGraph.hypercubeGraph k).toDigraph.outCutArcCount U₁ :=
      PaperLib.SimpleGraph.card_le_outCutArcCount_hypercubeGraph hU
    let cutQ : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
      Finset.univ.filter fun q ↦ q.1 ∈ U₁ ∧ q.2 ∉ U₁ ∧ (SimpleGraph.hypercubeGraph k).Adj q.1 q.2
    have hcutQ_eq : (SimpleGraph.hypercubeGraph k).toDigraph.outCutArcCount U₁ = cutQ.card := by
      rw [Digraph.outCutArcCount_eq_card_filter]
      refine congrArg Finset.card (Finset.ext fun q ↦ ?_)
      simp [cutQ]
    have hlift : ∀ q ∈ cutQ, ∃ p ∈ cutP, (proj p.1, proj p.2) = q := fun q hq ↦ by
      obtain ⟨hq₁, hq₂, hadjQ⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨t, ht₁, htm⟩ := exists_notMem_with_proj ι hcov S₁ S₂ hS₂ hq₂
      obtain ⟨s', hs'u, hadjP⟩ := exists_adj_lift_hypercube_edge ι hcov hadjQ htm
      have hs'₁ : s' ∈ S₁ := by
        by_contra hs'not
        have hu₂ : q.1 ∈ π₂ := Finset.mem_image.mpr ⟨s', (hS₂ s').mpr hs'not, hs'u⟩
        exact (Finset.mem_sdiff.mp hq₁).2 hu₂
      exact ⟨(s', t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'₁, ht₁, hadjP⟩,
        Prod.ext hs'u htm⟩
    have hcard_le : cutQ.card ≤ cutP.card :=
      card_le_card_of_forall_exists_fiber cutQ cutP (fun p ↦ (proj p.1, proj p.2)) hlift
    rw [hcutQ_eq] at hQcut
    exact hU₁_ge.trans (by exact_mod_cast hQcut.trans hcard_le)

end ProjectionHelpers

/-! ### Edge-expansion projection lemma -/

section EdgeExpansionProjection

/-- **Edge-expansion projection lemma**: if a coordinate projection `coordProjCLM ι` onto `k`
coordinates maps `V` surjectively onto `Fin k → Bool` and every fiber in `V` has size at most `c`,
then `zeroOnePolytope V` has edge expansion at least `1 / (2 * c)`. -/
theorem hasPolytopeEdgeExpansion_of_coordProj {d k : ℕ} (ι : Fin k ↪ Fin d)
    {V : Set (Fin d → Bool)} {c : ℝ}
    (hcov : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u)
    (hfib : ∀ u : Fin k → Bool, ({v ∈ V | v ∘ ι = u}.ncard : ℝ) ≤ c) :
    HasPolytopeEdgeExpansion (zeroOnePolytope V) (isPolytope_zeroOnePolytope V) (1 / (2 * c)) := by
  classical
  have hc : 0 < c := pos_of_cov_and_fiber ι hcov hfib
  let _ : Fintype ((zeroOnePolytope V).extremePoints ℝ) :=
    (isPolytope_zeroOnePolytope V).extremePoints_finite.fintype
  intro S hSpos hShalf
  let proj : (zeroOnePolytope V).extremePoints ℝ → (Fin k → Bool) := fun x ↦ vertToBool x ∘ ι
  let T : Finset ((zeroOnePolytope V).extremePoints ℝ) := Sᶜ
  have hT : ∀ x, x ∈ T ↔ x ∉ S := fun x ↦ Finset.mem_compl
  have hS : ∀ x, x ∈ S ↔ x ∉ T := fun x ↦ by simp [T]
  let U_S : Finset (Fin k → Bool) := S.image proj \ T.image proj
  let U_T : Finset (Fin k → Bool) := T.image proj \ S.image proj
  have hdisj : Disjoint U_S U_T := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsum_le : U_S.card + U_T.card ≤ 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_pi] using Finset.card_le_univ (U_S ∪ U_T)
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hcut_ge : (S.card : ℝ) / (2 * c) ≤
      (@Digraph.outCutArcCount _ (isPolytope_zeroOnePolytope V).extremePoints_finite.fintype
        (polytopeGraph (zeroOnePolytope V)).toDigraph S : ℝ) := by
    by_cases hUS : 2 * U_S.card ≤ 2 ^ k
    · exact edge_cut_ge_of_half_pure ι hc hcov hfib S T hT le_rfl hUS
    · have hUT : 2 * U_T.card ≤ 2 ^ k := by omega
      have hfc : Fintype.card ((zeroOnePolytope V).extremePoints ℝ) =
          ((zeroOnePolytope V).extremePoints ℝ).ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hST : S.card ≤ T.card := by
        have hadd : S.card + T.card = Fintype.card ((zeroOnePolytope V).extremePoints ℝ) :=
          Finset.card_add_card_compl S
        omega
      have hSTR : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hST
      have hcutT := edge_cut_ge_of_half_pure ι hc hcov hfib T S hS hSTR hUT
      rwa [outCutArcCount_compl (polytopeGraph (zeroOnePolytope V)) S] at hcutT
  rw [le_div_iff₀ hSposR]
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hcut_ge

/-- **Edge-expansion projection lemma (numerical form)**: if `2 ≤ V.ncard`, the coordinate
projection `coordProjCLM ι` maps `zeroOnePolytope V` onto `unitCube k`, and every fiber in `V` has
cardinality at most `c`, then `1 / (2 * c) ≤ polytopeEdgeExpansion (zeroOnePolytope V) _`. -/
theorem one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj {d k : ℕ} (ι : Fin k ↪ Fin d)
    {V : Set (Fin d → Bool)} (hV : 2 ≤ V.ncard) {c : ℝ}
    (hproj : coordProjCLM ι '' zeroOnePolytope V = unitCube k)
    (hfib : ∀ u : Fin k → Bool, ({v ∈ V | v ∘ ι = u}.ncard : ℝ) ≤ c) :
    1 / (2 * c) ≤ polytopeEdgeExpansion (zeroOnePolytope V) (isPolytope_zeroOnePolytope V) := by
  have hcard : 2 ≤ ((zeroOnePolytope V).extremePoints ℝ).ncard := by
    rwa [ncard_extremePoints_zeroOnePolytope]
  rw [← hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
    (isPolytope_zeroOnePolytope V) hcard]
  exact hasPolytopeEdgeExpansion_of_coordProj ι
    ((coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff ι V).mp hproj) hfib

/-- **Edge-expansion projection lemma on $0/1$ polytopes**: if `P ⊆ EuclideanSpace ℝ (Fin d)` is a
$0/1$ polytope whose coordinate projection `coordProjCLM ι '' P` onto `k` coordinates equals
`unitCube k`, and every vertex fiber `coordProjCLM ι ⁻¹' {v} ∩ P.extremePoints ℝ` over
`v ∈ (unitCube k).extremePoints ℝ` has cardinality at most `c`, then the graph of `P` has edge
expansion at least `1 / (2 * c)`. -/
theorem IsZeroOnePolytope.hasPolytopeEdgeExpansion_of_coordProj {d k : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsZeroOnePolytope P) (ι : Fin k ↪ Fin d)
    {c : ℝ} (hproj : coordProjCLM ι '' P = unitCube k)
    (hfib : ∀ v ∈ (unitCube k).extremePoints ℝ,
      ((coordProjCLM ι ⁻¹' {v} ∩ P.extremePoints ℝ).ncard : ℝ) ≤ c) :
    HasPolytopeEdgeExpansion P hP.isPolytope (1 / (2 * c)) := by
  obtain ⟨V, rfl⟩ := hP
  refine Papers.arxiv_2207_03627.hasPolytopeEdgeExpansion_of_coordProj ι
    ((coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff ι V).mp hproj) fun u ↦ ?_
  rw [ncard_bool_fiber_eq_ncard_preimage_extremePoints]
  exact hfib (boolToVec u) (boolToVec_mem_extremePoints_unitCube u)

/-- **Edge-expansion projection lemma on $0/1$ polytopes (numerical form)**: for `1 ≤ k`, if
`P ⊆ EuclideanSpace ℝ (Fin d)` is a $0/1$ polytope with `coordProjCLM ι '' P = unitCube k` and
every vertex fiber over `(unitCube k).extremePoints ℝ` has cardinality at most `c`, then
`1 / (2 * c) ≤ polytopeEdgeExpansion P hP.isPolytope`. -/
theorem IsZeroOnePolytope.one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj {d k : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsZeroOnePolytope P) (hk : 1 ≤ k)
    (ι : Fin k ↪ Fin d) {c : ℝ} (hproj : coordProjCLM ι '' P = unitCube k)
    (hfib : ∀ v ∈ (unitCube k).extremePoints ℝ,
      ((coordProjCLM ι ⁻¹' {v} ∩ P.extremePoints ℝ).ncard : ℝ) ≤ c) :
    1 / (2 * c) ≤ polytopeEdgeExpansion P hP.isPolytope := by
  have hcard : 2 ≤ (P.extremePoints ℝ).ncard := by
    obtain ⟨V, rfl⟩ := hP
    rw [ncard_extremePoints_zeroOnePolytope]
    exact two_le_ncard_of_cov hk ι
      ((coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff ι V).mp hproj)
  exact (hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion hP.isPolytope hcard).mp
    (hP.hasPolytopeEdgeExpansion_of_coordProj ι hproj hfib)

end EdgeExpansionProjection

/-! ### Vertex-expansion projection lemma -/

section VertexExpansionProjection

/-- **Vertex-expansion projection lemma**: for `1 ≤ k`, if a coordinate projection `coordProjCLM ι`
onto `k` coordinates maps `V` surjectively onto `Fin k → Bool` and every fiber in `V` has size at
most `c`, then `zeroOnePolytope V` has vertex expansion at least `1 / (8 * c * Real.sqrt k)`. -/
theorem hasPolytopeVertexExpansion_of_coordProj {d k : ℕ} (hk : 1 ≤ k) (ι : Fin k ↪ Fin d)
    {V : Set (Fin d → Bool)} {c : ℝ}
    (hcov : ∀ u : Fin k → Bool, ∃ v ∈ V, v ∘ ι = u)
    (hfib : ∀ u : Fin k → Bool, ({v ∈ V | v ∘ ι = u}.ncard : ℝ) ≤ c) :
    HasPolytopeVertexExpansion (zeroOnePolytope V) (isPolytope_zeroOnePolytope V)
      (1 / (8 * c * Real.sqrt k)) := by
  classical
  have hc : 0 < c := pos_of_cov_and_fiber ι hcov hfib
  let _ : Fintype ((zeroOnePolytope V).extremePoints ℝ) :=
    (isPolytope_zeroOnePolytope V).extremePoints_finite.fintype
  rw [hasPolytopeVertexExpansion_iff]
  intro S hSpos hShalf
  let proj : (zeroOnePolytope V).extremePoints ℝ → (Fin k → Bool) := fun x ↦ vertToBool x ∘ ι
  let T : Finset ((zeroOnePolytope V).extremePoints ℝ) := Sᶜ
  have hT : ∀ x, x ∈ T ↔ x ∉ S := fun x ↦ Finset.mem_compl
  let πS : Finset (Fin k → Bool) := S.image proj
  let πT : Finset (Fin k → Bool) := T.image proj
  let M : Finset (Fin k → Bool) := πS ∩ πT
  let U_S : Finset (Fin k → Bool) := πS \ πT
  let B_P : Finset ((zeroOnePolytope V).extremePoints ℝ) :=
    ((polytopeGraph (zeroOnePolytope V)).extBoundarySet (S : Set _)).toFinset
  have hB_P_card :
      B_P.card = ((polytopeGraph (zeroOnePolytope V)).extBoundarySet (S : Set _)).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt k := by linarith
  have hπS_ge : (S.card : ℝ) / c ≤ (πS.card : ℝ) := by
    rw [div_le_iff₀ hc]
    exact card_le_card_image_mul_of_fiber_bound ι hfib S
  have hbdry_ge : (S.card : ℝ) / (8 * c * Real.sqrt k) ≤ (B_P.card : ℝ) := by
    by_cases hM : (S.card : ℝ) / (2 * c) ≤ (M.card : ℝ)
    · have hstep : ∀ u ∈ M, ∃ y ∈ B_P, proj y = u := fun u hu ↦ by
        obtain ⟨huS, huT⟩ := Finset.mem_inter.mp hu
        obtain ⟨a, haS, hau⟩ := Finset.mem_image.mp huS
        obtain ⟨b, hbT, hbu⟩ := Finset.mem_image.mp huT
        obtain ⟨x, hxS, y, hyS, _, hyu, hadj⟩ :=
          exists_adj_within_fiber ι hcov S ⟨a, haS, hau⟩ ⟨b, (hT b).mp hbT, hbu⟩
        exact ⟨y, Set.mem_toFinset.mpr
          (SimpleGraph.mem_extBoundarySet_iff.mpr ⟨⟨x, hxS, hadj⟩, hyS⟩), hyu⟩
      have hMle : M.card ≤ B_P.card :=
        card_le_card_of_forall_exists_fiber M B_P proj hstep
      have hden : 2 * c ≤ 8 * c * Real.sqrt k := by nlinarith
      calc (S.card : ℝ) / (8 * c * Real.sqrt k)
          ≤ (S.card : ℝ) / (2 * c) :=
            div_le_div_of_nonneg_left hSposR.le (by positivity) hden
        _ ≤ (M.card : ℝ) := hM
        _ ≤ (B_P.card : ℝ) := by exact_mod_cast hMle
    · push Not at hM
      let B_Q : Finset (Fin k → Bool) :=
        ((SimpleGraph.hypercubeGraph k).extBoundarySet (U_S : Set (Fin k → Bool))).toFinset
      have hB_Q_card :
          B_Q.card =
            ((SimpleGraph.hypercubeGraph k).extBoundarySet (U_S : Set (Fin k → Bool))).ncard := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      have hlift : ∀ m ∈ B_Q, ∃ y ∈ B_P, proj y = m := fun m hm ↦ by
        obtain ⟨⟨u, huU, hadjQ⟩, hmU⟩ :=
          SimpleGraph.mem_extBoundarySet_iff.mp (Set.mem_toFinset.mp hm)
        obtain ⟨t, htS, htm⟩ := exists_notMem_with_proj ι hcov S T hT hmU
        obtain ⟨s', hs'u, hadjP⟩ := exists_adj_lift_hypercube_edge ι hcov hadjQ htm
        have hs'S : s' ∈ S := by
          by_contra hs'not
          have huT : u ∈ πT := Finset.mem_image.mpr ⟨s', (hT s').mpr hs'not, hs'u⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp huU)).2 huT
        exact ⟨t, Set.mem_toFinset.mpr
          (SimpleGraph.mem_extBoundarySet_iff.mpr ⟨⟨s', hs'S, hadjP⟩, htS⟩), htm⟩
      have hBQ_le_BP : B_Q.card ≤ B_P.card :=
        card_le_card_of_forall_exists_fiber B_Q B_P proj hlift
      let α : ℝ := 1 / (4 * Real.sqrt k)
      have hα_nonneg : 0 ≤ α := by positivity
      have hα_le_one : α ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hharper : ∀ A : Finset (Fin k → Bool), 0 < A.card →
          2 * A.card ≤ Fintype.card (Fin k → Bool) →
          α * (A.card : ℝ) ≤
            (((SimpleGraph.hypercubeGraph k).extBoundarySet (A : Set (Fin k → Bool))).ncard : ℝ) :=
        fun A hApos hAhalf ↦ by
          have h1 : α ≤ (SimpleGraph.hypercubeGraph k).vertexIsoperimetric :=
            PaperLib.SimpleGraph.one_div_four_sqrt_le_vertexIsoperimetric_hypercubeGraph hk
          have h2 := h1.trans ((SimpleGraph.hypercubeGraph k).vertexIsoperimetric_le_div
            hApos hAhalf)
          rwa [le_div_iff₀ (by exact_mod_cast hApos)] at h2
      have hBQ_ge : (S.card : ℝ) / (8 * c * Real.sqrt k) ≤ (B_Q.card : ℝ) := by
        rw [hB_Q_card]
        by_cases hUS : 2 * U_S.card ≤ 2 ^ k
        · have hsplit : U_S.card + M.card = πS.card := Finset.card_sdiff_add_card_inter πS πT
          have hUS_ge : (S.card : ℝ) / (2 * c) < (U_S.card : ℝ) := by
            have hsplitR : (U_S.card : ℝ) + (M.card : ℝ) = (πS.card : ℝ) := by exact_mod_cast hsplit
            have hhalf : (S.card : ℝ) / (2 * c) + (S.card : ℝ) / (2 * c) = (S.card : ℝ) / c := by
              ring
            linarith
          have hUS_pos : 0 < U_S.card := by
            have h0 : (0 : ℝ) < (U_S.card : ℝ) := lt_trans (by positivity) hUS_ge
            exact_mod_cast h0
          have hUS_half : 2 * U_S.card ≤ Fintype.card (Fin k → Bool) := by
            simpa [Fintype.card_pi] using hUS
          have hb := hharper U_S hUS_pos hUS_half
          calc (S.card : ℝ) / (8 * c * Real.sqrt k)
              = α * ((S.card : ℝ) / (2 * c)) := by dsimp only [α]; ring
            _ ≤ α * (U_S.card : ℝ) := by gcongr
            _ ≤ (((SimpleGraph.hypercubeGraph k).extBoundarySet
                  (U_S : Set (Fin k → Bool))).ncard : ℝ) := hb
        · push Not at hUS
          let W : Finset (Fin k → Bool) := U_Sᶜ
          have hWcompl : ((W : Set (Fin k → Bool))ᶜ) = (U_S : Set (Fin k → Bool)) := by
            simp [W]
          have hW_half : 2 * W.card ≤ Fintype.card (Fin k → Bool) := by
            have hadd : U_S.card + W.card = Fintype.card (Fin k → Bool) :=
              Finset.card_add_card_compl U_S
            have hpow : Fintype.card (Fin k → Bool) = 2 ^ k := by simp [Fintype.card_pi]
            omega
          have hπT_sub : πT ⊆ W := fun u hu ↦
            Finset.mem_compl.mpr fun hU ↦ (Finset.mem_sdiff.mp hU).2 hu
          have hfc : Fintype.card ((zeroOnePolytope V).extremePoints ℝ) =
              ((zeroOnePolytope V).extremePoints ℝ).ncard := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          have hST : S.card ≤ T.card := by
            have hadd : S.card + T.card = Fintype.card ((zeroOnePolytope V).extremePoints ℝ) :=
              Finset.card_add_card_compl S
            omega
          have hπT_ge : (S.card : ℝ) / c ≤ (πT.card : ℝ) := by
            rw [div_le_iff₀ hc]
            exact (by exact_mod_cast hST : (S.card : ℝ) ≤ (T.card : ℝ)).trans
              (card_le_card_image_mul_of_fiber_bound ι hfib T)
          have hW_ge : (S.card : ℝ) / c ≤ (W.card : ℝ) :=
            hπT_ge.trans (by exact_mod_cast Finset.card_le_card hπT_sub)
          have hint := vertexIsoperimetric_interior_bound
            (SimpleGraph.hypercubeGraph k) hα_nonneg hharper hW_half
          rw [hWcompl] at hint
          have hα_half : α / 2 ≤ α / (1 + α) :=
            div_le_div_of_nonneg_left hα_nonneg (by linarith) (by linarith)
          calc (S.card : ℝ) / (8 * c * Real.sqrt k)
              = (α / 2) * ((S.card : ℝ) / c) := by dsimp only [α]; ring
            _ ≤ (α / (1 + α)) * (W.card : ℝ) := by gcongr
            _ ≤ (((SimpleGraph.hypercubeGraph k).extBoundarySet
                  (U_S : Set (Fin k → Bool))).ncard : ℝ) := hint
      exact hBQ_ge.trans (by exact_mod_cast hBQ_le_BP)
  rw [← hB_P_card, le_div_iff₀ hSposR]
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hbdry_ge

/-- **Vertex-expansion projection lemma (numerical form)**: for `1 ≤ k`, if `2 ≤ V.ncard`, the
coordinate projection `coordProjCLM ι` maps `zeroOnePolytope V` onto `unitCube k`, and every fiber
in `V` has cardinality at most `c`, then
`1 / (8 * c * Real.sqrt k) ≤ polytopeVertexExpansion (zeroOnePolytope V) _`. -/
theorem one_div_eight_mul_sqrt_le_polytopeVertexExpansion_of_coordProj {d k : ℕ} (hk : 1 ≤ k)
    (ι : Fin k ↪ Fin d) {V : Set (Fin d → Bool)} (hV : 2 ≤ V.ncard) {c : ℝ}
    (hproj : coordProjCLM ι '' zeroOnePolytope V = unitCube k)
    (hfib : ∀ u : Fin k → Bool, ({v ∈ V | v ∘ ι = u}.ncard : ℝ) ≤ c) :
    1 / (8 * c * Real.sqrt k) ≤
      polytopeVertexExpansion (zeroOnePolytope V) (isPolytope_zeroOnePolytope V) := by
  have hcard : 2 ≤ ((zeroOnePolytope V).extremePoints ℝ).ncard := by
    rwa [ncard_extremePoints_zeroOnePolytope]
  rw [← hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion
    (isPolytope_zeroOnePolytope V) hcard]
  exact hasPolytopeVertexExpansion_of_coordProj hk ι
    ((coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff ι V).mp hproj) hfib

/-- **Vertex-expansion projection lemma on $0/1$ polytopes**: for `1 ≤ k`, if
`P ⊆ EuclideanSpace ℝ (Fin d)` is a $0/1$ polytope with `coordProjCLM ι '' P = unitCube k` and
every vertex fiber `coordProjCLM ι ⁻¹' {v} ∩ P.extremePoints ℝ` over
`v ∈ (unitCube k).extremePoints ℝ` has cardinality at most `c`, then `P` has vertex expansion at
least `1 / (8 * c * Real.sqrt k)`. -/
theorem IsZeroOnePolytope.hasPolytopeVertexExpansion_of_coordProj {d k : ℕ} (hk : 1 ≤ k)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsZeroOnePolytope P) (ι : Fin k ↪ Fin d)
    {c : ℝ} (hproj : coordProjCLM ι '' P = unitCube k)
    (hfib : ∀ v ∈ (unitCube k).extremePoints ℝ,
      ((coordProjCLM ι ⁻¹' {v} ∩ P.extremePoints ℝ).ncard : ℝ) ≤ c) :
    HasPolytopeVertexExpansion P hP.isPolytope (1 / (8 * c * Real.sqrt k)) := by
  obtain ⟨V, rfl⟩ := hP
  refine Papers.arxiv_2207_03627.hasPolytopeVertexExpansion_of_coordProj hk ι
    ((coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff ι V).mp hproj) fun u ↦ ?_
  rw [ncard_bool_fiber_eq_ncard_preimage_extremePoints]
  exact hfib (boolToVec u) (boolToVec_mem_extremePoints_unitCube u)

/-- **Vertex-expansion projection lemma on $0/1$ polytopes (numerical form)**: for `1 ≤ k`, if
`P ⊆ EuclideanSpace ℝ (Fin d)` is a $0/1$ polytope with `coordProjCLM ι '' P = unitCube k` and
every vertex fiber over `(unitCube k).extremePoints ℝ` has cardinality at most `c`, then
`1 / (8 * c * Real.sqrt k) ≤ polytopeVertexExpansion P hP.isPolytope`. -/
theorem IsZeroOnePolytope.one_div_eight_mul_sqrt_le_polytopeVertexExpansion_of_coordProj {d k : ℕ}
    (hk : 1 ≤ k) {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsZeroOnePolytope P)
    (ι : Fin k ↪ Fin d) {c : ℝ} (hproj : coordProjCLM ι '' P = unitCube k)
    (hfib : ∀ v ∈ (unitCube k).extremePoints ℝ,
      ((coordProjCLM ι ⁻¹' {v} ∩ P.extremePoints ℝ).ncard : ℝ) ≤ c) :
    1 / (8 * c * Real.sqrt k) ≤ polytopeVertexExpansion P hP.isPolytope := by
  have hcard : 2 ≤ (P.extremePoints ℝ).ncard := by
    obtain ⟨V, rfl⟩ := hP
    rw [ncard_extremePoints_zeroOnePolytope]
    exact two_le_ncard_of_cov hk ι
      ((coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff ι V).mp hproj)
  exact (hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion hP.isPolytope hcard).mp
    (hP.hasPolytopeVertexExpansion_of_coordProj hk ι hproj hfib)

end VertexExpansionProjection

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private lemma unitCube_two_proj_one_hypotheses :
    IsZeroOnePolytope (unitCube 2) ∧
      coordProjCLM (Fin.castLEEmb (by decide : 1 ≤ 2)) '' unitCube 2 = unitCube 1 ∧
      ∀ v ∈ (unitCube 1).extremePoints ℝ,
        ((coordProjCLM (Fin.castLEEmb (by decide : 1 ≤ 2)) ⁻¹' {v} ∩
          (unitCube 2).extremePoints ℝ).ncard : ℝ) ≤ 2 := by
  refine ⟨⟨Set.univ, (zeroOnePolytope_univ_eq_unitCube 2).symm⟩, ?_, ?_⟩
  · rw [← zeroOnePolytope_univ_eq_unitCube 2, coordProjCLM_image_zeroOnePolytope_eq_unitCube_iff]
    intro u
    refine ⟨fun _ ↦ u 0, mem_univ _, ?_⟩
    funext j
    fin_cases j
    rfl
  · intro v hv
    rw [extremePoints_unitCube] at hv
    obtain ⟨u, rfl⟩ := Set.mem_range.mp hv
    rw [← zeroOnePolytope_univ_eq_unitCube 2, ← ncard_bool_fiber_eq_ncard_preimage_extremePoints]
    classical
    let F : Set (Fin 2 → Bool) :=
      {v ∈ (Set.univ : Set (Fin 2 → Bool)) | v ∘ Fin.castLEEmb (by decide : 1 ≤ 2) = u}
    have hcard : F.ncard ≤ 2 := by
      rw [← Set.coe_toFinset F, Set.ncard_coe_finset]
      have hle : F.toFinset.card ≤ (Finset.univ : Finset Bool).card := by
        refine Finset.card_le_card_of_injOn (fun v : Fin 2 → Bool ↦ v 1)
          (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro v₁ hv₁ v₂ hv₂ h1
        have hv₁' := (Set.mem_toFinset.mp (Finset.mem_coe.mp hv₁)).2
        have hv₂' := (Set.mem_toFinset.mp (Finset.mem_coe.mp hv₂)).2
        funext i
        fin_cases i
        · have h0₁ := congrFun hv₁' 0
          have h0₂ := congrFun hv₂' 0
          exact h0₁.trans h0₂.symm
        · exact h1
      simpa using hle
    exact_mod_cast hcard

/-- Concrete non-vacuity witness for the edge-expansion projection lemma: projecting `unitCube 2`
onto its first coordinate (`k = 1`, fiber bound `c = 2`) yields
`1 / 4 ≤ polytopeEdgeExpansion (unitCube 2) _`. -/
theorem one_div_four_le_polytopeEdgeExpansion_unitCube_two :
    (1 / 4 : ℝ) ≤ polytopeEdgeExpansion (unitCube 2) (isPolytope_unitCube 2) := by
  obtain ⟨hP, hproj, hfib⟩ := unitCube_two_proj_one_hypotheses
  have h := hP.one_div_two_mul_le_polytopeEdgeExpansion_of_coordProj (by decide : 1 ≤ 1)
    (Fin.castLEEmb (by decide : 1 ≤ 2)) hproj hfib
  have hconst : (1 / 4 : ℝ) = 1 / (2 * 2) := by norm_num
  exact hconst ▸ h

/-- Concrete non-vacuity witness for the vertex-expansion projection lemma: projecting `unitCube 2`
onto its first coordinate (`k = 1`, fiber bound `c = 2`) yields
`1 / 16 ≤ polytopeVertexExpansion (unitCube 2) _`. -/
theorem one_div_sixteen_le_polytopeVertexExpansion_unitCube_two :
    (1 / 16 : ℝ) ≤ polytopeVertexExpansion (unitCube 2) (isPolytope_unitCube 2) := by
  obtain ⟨hP, hproj, hfib⟩ := unitCube_two_proj_one_hypotheses
  have h := hP.one_div_eight_mul_sqrt_le_polytopeVertexExpansion_of_coordProj (by decide : 1 ≤ 1)
    (Fin.castLEEmb (by decide : 1 ≤ 2)) hproj hfib
  have hconst : (1 / 16 : ℝ) = 1 / (8 * 2 * Real.sqrt ((1 : ℕ) : ℝ)) := by norm_num
  exact hconst ▸ h

end Witnesses

end Papers.arxiv_2207_03627
