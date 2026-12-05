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

public import PaperLib.Analysis.PolyhedralBanach.Skeleton
public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.HypercubeExpansion
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Canonical $0/1$ Polytopes, Hypercube 1-Skeleton, Polytope Expansion, and Non-Coplanarity

Foundational geometric and graph-expansion definitions for $0/1$ polytopes in
`EuclideanSpace ℝ (Fin d)`, the graph isomorphism between the 1-skeleton of the unit hypercube
$[0, 1]^d$ and the binary hypercube graph $Q_d$, edge and vertex expansion invariants of arbitrary
convex polytopes, the Mihail–Vazirani and weak (polynomial) Mihail–Vazirani conjectures, and
Euclidean non-coplanarity of edges incident to a vertex of a full-dimensional polytope.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2207_03627`:

- **Canonical $0/1$ polytopes and unit hypercube**: `boolToVec`, `unitCube`,
  `zeroOnePolytope`, `IsZeroOnePolytope`, `isPolytope_zeroOnePolytope`,
  `zeroOnePolytope_subset_unitCube`, `zeroOnePolytope_univ_eq_unitCube`,
  `isPolytope_unitCube`, `boolToVec_mem_extremePoints_unitCube`,
  `extremePoints_zeroOnePolytope`, `extremePoints_unitCube`,
  `ncard_extremePoints_zeroOnePolytope`, `ncard_extremePoints_unitCube`,
  `affineSpan_unitCube_eq_top`.
- **Hypercube 1-skeleton isomorphism**: `unitCubeGraphIso`,
  `unitCubeGraphIso_symm_apply`, `unitCubeGraphIso_apply_boolToVec`.
- **Polytope edge and vertex expansion**: `polytopeEdgeExpansion`,
  `polytopeVertexExpansion`, `HasPolytopeEdgeExpansion`,
  `HasPolytopeVertexExpansion`, `HasPolytopeEdgeExpansion.mono`,
  `HasPolytopeVertexExpansion.mono`,
  `HasPolytopeVertexExpansion.hasPolytopeEdgeExpansion`,
  `polytopeVertexExpansion_le_polytopeEdgeExpansion`,
  `hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion`,
  `hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion`,
  `polytopeEdgeExpansion_unitCube`, `hasPolytopeEdgeExpansion_unitCube`,
  `one_div_four_sqrt_le_polytopeVertexExpansion_unitCube`,
  `hasPolytopeVertexExpansion_unitCube`, `hasPolytopeVertexExpansion_of_ncard_le`,
  `hasPolytopeEdgeExpansion_of_ncard_le`.
- **Conjectures and non-coplanarity**: `MihailVaziraniConjecture`,
  `WeakMihailVaziraniConjecture`,
  `weakMihailVaziraniConjecture_of_mihailVaziraniConjecture`,
  `incident_edges_not_subset_hyperplane_euclidean`.
- **Concrete witnesses**: `unitCube_two_witness`,
  `polytopeEdgeExpansion_unitCube_zero`.

## Source correspondence

- `main.tex` (`arXiv:2207.03627`):
  - Introduction &  (edge and vertex expansion definitions):
    `polytopeEdgeExpansion`, `polytopeVertexExpansion`,
    `HasPolytopeEdgeExpansion`, `HasPolytopeVertexExpansion`,
    `HasPolytopeVertexExpansion.hasPolytopeEdgeExpansion`.
  - : `MihailVaziraniConjecture`,
    `WeakMihailVaziraniConjecture`,
    `weakMihailVaziraniConjecture_of_mihailVaziraniConjecture`.
  -  (unit cube $C^d$ and $0/1$ polytopes $\mathrm{conv}\, S$):
    `boolToVec`, `unitCube`, `zeroOnePolytope`, `IsZeroOnePolytope`,
    `zeroOnePolytope_univ_eq_unitCube`, `extremePoints_zeroOnePolytope`,
    `unitCubeGraphIso`, `polytopeEdgeExpansion_unitCube`,
    `one_div_four_sqrt_le_polytopeVertexExpansion_unitCube`.
  - : `incident_edges_not_subset_hyperplane_euclidean`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Convex

namespace Papers.arxiv_2207_03627

/-! ### Canonical $0/1$ polytopes and the unit hypercube -/

section ZeroOnePolytopes

/-- Embeds a Boolean vector `v : Fin d → Bool` as the canonical `{0, 1}`-vertex in
`EuclideanSpace ℝ (Fin d)`. -/
def boolToVec {d : ℕ} (v : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ if v i then (1 : ℝ) else 0)

/-- Definitional unfolding of `boolToVec`. -/
theorem boolToVec_def {d : ℕ} (v : Fin d → Bool) :
    boolToVec v = WithLp.toLp 2 (fun i ↦ if v i then (1 : ℝ) else 0) := rfl

/-- Coordinate evaluation of `boolToVec`. -/
@[simp, grind =]
theorem boolToVec_apply {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    boolToVec v i = if v i then (1 : ℝ) else 0 := rfl

/-- The all-`false` Boolean vector maps to `0 : EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem boolToVec_const_false (d : ℕ) :
    boolToVec (fun _ : Fin d ↦ false) = 0 := by
  ext i
  simp [boolToVec_apply]

/-- The canonical Boolean-to-Euclidean embedding `boolToVec` is injective. -/
theorem boolToVec_injective {d : ℕ} : Function.Injective (boolToVec (d := d)) := by
  intro u v h
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h
  simp only [boolToVec_apply] at hi
  cases hu : u i <;> cases hv : v i <;> simp_all

/-- The canonical $d$-dimensional unit hypercube $[0, 1]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `unitCube`. -/
@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The unit hypercube `[0, 1]^d` is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i
  have hxi := mem_unitCube_iff.mp hx i
  have hyi := mem_unitCube_iff.mp hy i
  have hcoord : (a • x + b • y) i = a * x i + b * y i := by simp
  rw [hcoord]
  exact ⟨by nlinarith [hxi.1, hyi.1], by nlinarith [hxi.2, hyi.2]⟩

/-- Every `{0, 1}`-vector `boolToVec v` belongs to `unitCube d`. -/
theorem boolToVec_mem_unitCube {d : ℕ} (v : Fin d → Bool) : boolToVec v ∈ unitCube d := by
  intro i
  cases hv : v i <;> simp [boolToVec_apply, hv]

/-- The $0/1$ polytope generated by a set of Boolean vectors `S ⊆ (Fin d → Bool)`, defined as the
convex hull of `boolToVec '' S` in `EuclideanSpace ℝ (Fin d)`. -/
def zeroOnePolytope {d : ℕ} (S : Set (Fin d → Bool)) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (boolToVec '' S)

/-- Definitional unfolding of `zeroOnePolytope`. -/
theorem zeroOnePolytope_def {d : ℕ} (S : Set (Fin d → Bool)) :
    zeroOnePolytope S = convexHull ℝ (boolToVec '' S) := rfl

/-- Every `zeroOnePolytope S` is a convex polytope. -/
theorem isPolytope_zeroOnePolytope {d : ℕ} (S : Set (Fin d → Bool)) :
    IsPolytope (zeroOnePolytope S) := by
  classical
  refine ⟨S.toFinset.image boolToVec, ?_⟩
  rw [Finset.coe_image, Set.coe_toFinset, zeroOnePolytope_def]

/-- Every `zeroOnePolytope S` is contained in `unitCube d`. -/
theorem zeroOnePolytope_subset_unitCube {d : ℕ} (S : Set (Fin d → Bool)) :
    zeroOnePolytope S ⊆ unitCube d :=
  convexHull_min (by rintro _ ⟨v, _, rfl⟩; exact boolToVec_mem_unitCube v) (convex_unitCube d)

/-- The convex hull of all `{0, 1}`-vectors in `EuclideanSpace ℝ (Fin d)` equals `unitCube d`. -/
theorem zeroOnePolytope_univ_eq_unitCube (d : ℕ) :
    zeroOnePolytope (Set.univ : Set (Fin d → Bool)) = unitCube d := by
  refine Subset.antisymm (zeroOnePolytope_subset_unitCube Set.univ) fun x hx ↦ ?_
  let w : (Fin d → Bool) → ℝ := fun v ↦ ∏ i : Fin d, if v i then x i else 1 - x i
  have hw_nonneg : ∀ v ∈ (Finset.univ : Finset (Fin d → Bool)), 0 ≤ w v := fun v _ ↦
    Finset.prod_nonneg fun i _ ↦ by
      have hxi := mem_unitCube_iff.mp hx i
      cases v i <;> simp <;> linarith [hxi.1, hxi.2]
  have hw_sum : ∑ v ∈ (Finset.univ : Finset (Fin d → Bool)), w v = 1 := by
    have hprod := Fintype.prod_sum (fun (i : Fin d) (b : Bool) ↦ if b then x i else 1 - x i)
    have h1 : ∀ i : Fin d, ∑ b : Bool, (if b then x i else 1 - x i) = 1 := fun i ↦ by
      simp
    simpa [w, h1] using hprod.symm
  have hx_eq : ∑ v ∈ (Finset.univ : Finset (Fin d → Bool)), w v • boolToVec v = x := by
    ext j
    have hsum_apply :
        (∑ v ∈ (Finset.univ : Finset (Fin d → Bool)), w v • boolToVec v) j =
          ∑ v : Fin d → Bool, w v * boolToVec v j := by
      change (EuclideanSpace.proj j) (∑ v ∈ Finset.univ, w v • boolToVec v) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp
    rw [hsum_apply]
    let f : Fin d → Bool → ℝ := fun i b ↦
      if i = j then (if b then x i else 0) else (if b then x i else 1 - x i)
    have hterm : ∀ v : Fin d → Bool, w v * boolToVec v j = ∏ i : Fin d, f i (v i) := fun v ↦ by
      cases hvj : v j
      · simp only [boolToVec_apply, hvj, Bool.false_eq_true, ↓reduceIte, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, hvj])).symm
      · simp only [boolToVec_apply, hvj, ↓reduceIte, mul_one, w]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [f, hvj]
        · simp [f, hij]
    have hprod := Fintype.prod_sum f
    have hfac : ∀ i : Fin d, ∑ b : Bool, f i b = if i = j then x j else 1 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [f]
      · simp [f, hij]
    calc ∑ v : Fin d → Bool, w v * boolToVec v j
        = ∑ v : Fin d → Bool, ∏ i : Fin d, f i (v i) := Finset.sum_congr rfl fun v _ ↦ hterm v
      _ = ∏ i : Fin d, ∑ b : Bool, f i b := hprod.symm
      _ = ∏ i : Fin d, if i = j then x j else 1 := Finset.prod_congr rfl fun i _ ↦ hfac i
      _ = x j := by simp
  rw [← hx_eq, zeroOnePolytope_def]
  exact (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum fun v _ ↦
    subset_convexHull ℝ _ ⟨v, mem_univ v, rfl⟩

/-- The unit hypercube `unitCube d` is a convex polytope. -/
theorem isPolytope_unitCube (d : ℕ) : IsPolytope (unitCube d) :=
  zeroOnePolytope_univ_eq_unitCube d ▸ isPolytope_zeroOnePolytope (Set.univ : Set (Fin d → Bool))

/-- A subset `P ⊆ EuclideanSpace ℝ (Fin d)` is a **$0/1$ polytope** if it equals
`zeroOnePolytope S` for some subset `S ⊆ (Fin d → Bool)`. -/
def IsZeroOnePolytope {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ S : Set (Fin d → Bool), P = zeroOnePolytope S

/-- Definitional unfolding of `IsZeroOnePolytope`. -/
theorem isZeroOnePolytope_def {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroOnePolytope P = ∃ S : Set (Fin d → Bool), P = zeroOnePolytope S := rfl

/-- Characterization of `IsZeroOnePolytope`. -/
@[simp, grind =]
theorem isZeroOnePolytope_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsZeroOnePolytope P ↔ ∃ S : Set (Fin d → Bool), P = zeroOnePolytope S := Iff.rfl

/-- Every $0/1$ polytope is a convex polytope. -/
theorem IsZeroOnePolytope.isPolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsZeroOnePolytope P) : IsPolytope P := by
  obtain ⟨S, rfl⟩ := hP
  exact isPolytope_zeroOnePolytope S

/-- Every `{0, 1}`-vector `boolToVec v` is an extreme point of `unitCube d`. -/
theorem boolToVec_mem_extremePoints_unitCube {d : ℕ} (v : Fin d → Bool) :
    boolToVec v ∈ (unitCube d).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨boolToVec_mem_unitCube v, fun x hx y hy hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
  ext i
  have hcoord : a * x i + b * y i = boolToVec v i := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hmix
    simpa using h
  have hxi := mem_unitCube_iff.mp hx i
  have hyi := mem_unitCube_iff.mp hy i
  cases hvi : v i
  · simp only [boolToVec_apply, hvi, Bool.false_eq_true, ↓reduceIte] at hcoord ⊢
    nlinarith [hxi.1, hyi.1]
  · simp only [boolToVec_apply, hvi, ↓reduceIte] at hcoord ⊢
    nlinarith [hxi.2, hyi.2]

/-- The extreme points of `zeroOnePolytope S` are precisely `boolToVec '' S`. -/
theorem extremePoints_zeroOnePolytope {d : ℕ} (S : Set (Fin d → Bool)) :
    (zeroOnePolytope S).extremePoints ℝ = boolToVec '' S := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨v, hv, rfl⟩
  refine mem_extremePoints_iff_left.mpr
    ⟨subset_convexHull ℝ _ ⟨v, hv, rfl⟩, fun a ha b hb hseg ↦ ?_⟩
  exact (mem_extremePoints_iff_left.mp (boolToVec_mem_extremePoints_unitCube v)).2
    a (zeroOnePolytope_subset_unitCube S ha) b (zeroOnePolytope_subset_unitCube S hb) hseg

/-- The extreme points of `unitCube d` are precisely `Set.range (boolToVec (d := d))`. -/
theorem extremePoints_unitCube (d : ℕ) :
    (unitCube d).extremePoints ℝ = Set.range (boolToVec (d := d)) := by
  rw [← zeroOnePolytope_univ_eq_unitCube, extremePoints_zeroOnePolytope, Set.image_univ]

/-- The number of extreme points of `zeroOnePolytope S` equals `S.ncard`. -/
theorem ncard_extremePoints_zeroOnePolytope {d : ℕ} (S : Set (Fin d → Bool)) :
    ((zeroOnePolytope S).extremePoints ℝ).ncard = S.ncard := by
  rw [extremePoints_zeroOnePolytope, Set.ncard_image_of_injective S boolToVec_injective]

/-- The unit hypercube `unitCube d` has `2 ^ d` extreme points. -/
theorem ncard_extremePoints_unitCube (d : ℕ) :
    ((unitCube d).extremePoints ℝ).ncard = 2 ^ d := by
  rw [← zeroOnePolytope_univ_eq_unitCube, ncard_extremePoints_zeroOnePolytope, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  simp

/-- The unit hypercube `unitCube d` is full-dimensional: `affineSpan ℝ (unitCube d) = ⊤`. -/
theorem affineSpan_unitCube_eq_top (d : ℕ) : affineSpan ℝ (unitCube d) = ⊤ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d := by
    rw [← boolToVec_const_false d]
    exact boolToVec_mem_unitCube _
  let e : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ boolToVec (Function.update (fun _ : Fin d ↦ false) i true)
  have he_mem : ∀ i : Fin d, e i ∈ unitCube d := fun i ↦ boolToVec_mem_unitCube _
  have he_vspan : ∀ i : Fin d, e i ∈ vectorSpan ℝ (unitCube d) := fun i ↦ by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (he_mem i) h0
  have hdir : (affineSpan ℝ (unitCube d)).direction = ⊤ := by
    rw [direction_affineSpan, eq_top_iff]
    intro x _
    have hx_decomp : x = ∑ i : Fin d, x i • e i := by
      ext j
      change x j = (EuclideanSpace.proj j) (∑ i : Fin d, x i • e i)
      rw [map_sum, Finset.sum_eq_single j]
      · simp [e]
      · intro i _ hij
        simp [e, Function.update_of_ne (Ne.symm hij)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hx_decomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (he_vspan i)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hxdir : x ∈ (affineSpan ℝ (unitCube d)).direction := hdir ▸ Submodule.mem_top
  simpa [vadd_eq_add] using
    AffineSubspace.vadd_mem_of_mem_direction hxdir (subset_affineSpan ℝ _ h0)

end ZeroOnePolytopes

/-! ### Hypercube 1-skeleton isomorphism -/

section HypercubeGraphIso

private lemma polytopeGraph_unitCube_adj_boolToVec_iff {d : ℕ} (u v : Fin d → Bool) :
    (polytopeGraph (unitCube d)).Adj
        ⟨boolToVec u, boolToVec_mem_extremePoints_unitCube u⟩
        ⟨boolToVec v, boolToVec_mem_extremePoints_unitCube v⟩ ↔
      (SimpleGraph.hypercubeGraph d).Adj u v := by
  rw [polytopeGraph_adj, SimpleGraph.hypercubeGraph_adj]
  constructor
  · rintro ⟨hne, hF⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg boolToVec h)
    obtain ⟨r₁, hr₁⟩ := Function.ne_iff.mp huv
    refine ⟨r₁, hr₁, fun r₂ hr₂ ↦ ?_⟩
    by_contra hr₂_ne
    let w₁ : Fin d → Bool := Function.update u r₁ (v r₁)
    let w₂ : Fin d → Bool := Function.update v r₁ (u r₁)
    have hmid :
        (1 - (1 / 2 : ℝ)) • boolToVec w₁ + (1 / 2 : ℝ) • boolToVec w₂ =
          (1 / 2 : ℝ) • boolToVec u + (1 / 2 : ℝ) • boolToVec v := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, boolToVec_apply, w₁, w₂]
      by_cases hi : i = r₁
      · subst hi; simp only [Function.update_self]; ring
      · simp only [Function.update_of_ne hi]; ring
    have hmid_mem :
        (1 - (1 / 2 : ℝ)) • boolToVec w₁ + (1 / 2 : ℝ) • boolToVec w₂ ∈
          segment ℝ (boolToVec u) (boolToVec v) := by
      rw [hmid]
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hw₁_seg : boolToVec w₁ ∈ segment ℝ (boolToVec u) (boolToVec v) :=
      hF.mem_left_of_open_combo (boolToVec_mem_unitCube w₁) (boolToVec_mem_unitCube w₂)
        ⟨by norm_num, by norm_num⟩ hmid_mem
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hw₁_seg
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x r₁) hcomb
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x r₂) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, boolToVec_apply, w₁,
      Function.update_self, Function.update_of_ne hr₂] at h1 h2
    have ha0 : a = 0 := by
      cases hu1 : u r₁ <;> cases hv1 : v r₁ <;> simp_all
    have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_mul, zero_add, one_mul] at h2
    cases hu2 : u r₂ <;> cases hv2 : v r₂ <;> simp_all
  · rintro ⟨r, hur, hagree⟩
    refine ⟨fun h ↦ hur (congrFun (boolToVec_injective h) r), ?_⟩
    rw [isFace_iff]
    intro _
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
      ∑ i ∈ Finset.univ.erase r,
        (if u i then (1 : ℝ) else (-1 : ℝ)) • (EuclideanSpace.proj i)
    let c : ℝ := ∑ i ∈ Finset.univ.erase r, if u i then (1 : ℝ) else 0
    have hℓ_apply : ∀ x : EuclideanSpace ℝ (Fin d),
        ℓ x = ∑ i ∈ Finset.univ.erase r, (if u i then (1 : ℝ) else (-1 : ℝ)) * x i := fun x ↦ by
      simp only [ℓ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        EuclideanSpace.coe_proj]
    have hterm_le : ∀ x ∈ unitCube d, ∀ i ∈ Finset.univ.erase r,
        (if u i then (1 : ℝ) else (-1 : ℝ)) * x i ≤ if u i then (1 : ℝ) else 0 := by
      intro x hx i _
      have hxi := mem_unitCube_iff.mp hx i
      cases u i <;> simp <;> linarith [hxi.1, hxi.2]
    have hℓ_le : ∀ x ∈ unitCube d, ℓ x ≤ c := fun x hx ↦ by
      rw [hℓ_apply]
      exact Finset.sum_le_sum (hterm_le x hx)
    have hℓ_u : ℓ (boolToVec u) = c := by
      rw [hℓ_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hui : u i <;> simp [boolToVec_apply, hui]
    refine ⟨ℓ, Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
      have hxC : a • boolToVec u + b • boolToVec v ∈ unitCube d :=
        convex_unitCube d (boolToVec_mem_unitCube u) (boolToVec_mem_unitCube v) ha hb hab
      refine ⟨hxC, fun y hy ↦ (hℓ_le y hy).trans ?_⟩
      have hℓ_x : ℓ (a • boolToVec u + b • boolToVec v) = c := by
        rw [hℓ_apply]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir : i ≠ r := (Finset.mem_erase.mp hi).1
        have huv_i : u i = v i := hagree i hir
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, boolToVec_apply, ← huv_i]
        cases u i <;> simp; nlinarith
      rw [hℓ_x]
    · rintro x ⟨hxC, hxmax⟩
      have hℓx_eq : ℓ x = c := le_antisymm (hℓ_le x hxC) (hℓ_u ▸ hxmax _ (boolToVec_mem_unitCube u))
      have hcoord_eq : ∀ i ∈ Finset.univ.erase r,
          (if u i then (1 : ℝ) else (-1 : ℝ)) * x i = if u i then (1 : ℝ) else 0 := by
        rw [hℓ_apply] at hℓx_eq
        exact (Finset.sum_eq_sum_iff_of_le (hterm_le x hxC)).mp hℓx_eq
      have hx_off : ∀ i : Fin d, i ≠ r → x i = boolToVec u i := fun i hir ↦ by
        have hi := hcoord_eq i (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
        cases hui : u i <;> simp [boolToVec_apply, hui] at hi ⊢ <;> linarith
      have hxr := mem_unitCube_iff.mp hxC r
      cases hur_val : u r <;> cases hvr_val : v r
      · exact (hur (hur_val.trans hvr_val.symm)).elim
      · refine ⟨1 - x r, x r, sub_nonneg.mpr hxr.2, hxr.1, sub_add_cancel 1 (x r), ?_⟩
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hir : i = r
        · subst hir; simp [boolToVec_apply, hur_val, hvr_val]
        · rw [hx_off i hir, boolToVec_apply, boolToVec_apply, ← hagree i hir]
          ring
      · refine ⟨x r, 1 - x r, hxr.1, sub_nonneg.mpr hxr.2, add_sub_cancel (x r) 1, ?_⟩
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hir : i = r
        · subst hir; simp [boolToVec_apply, hur_val, hvr_val]
        · rw [hx_off i hir, boolToVec_apply, boolToVec_apply, ← hagree i hir]
          ring
      · exact (hur (hur_val.trans hvr_val.symm)).elim

/-- The canonical graph isomorphism between the 1-skeleton `polytopeGraph (unitCube d)` of the
unit hypercube $[0, 1]^d$ and the binary hypercube graph `SimpleGraph.hypercubeGraph d`. -/
noncomputable def unitCubeGraphIso (d : ℕ) :
    polytopeGraph (unitCube d) ≃g SimpleGraph.hypercubeGraph d where
  toFun x := (Set.mem_range.mp ((extremePoints_unitCube d).subset x.2)).choose
  invFun v := ⟨boolToVec v, boolToVec_mem_extremePoints_unitCube v⟩
  left_inv x := Subtype.ext (Set.mem_range.mp ((extremePoints_unitCube d).subset x.2)).choose_spec
  right_inv v :=
    boolToVec_injective
      (Set.mem_range.mp
        ((extremePoints_unitCube d).subset (boolToVec_mem_extremePoints_unitCube v))).choose_spec
  map_rel_iff' {x y} := by
    let u := (Set.mem_range.mp ((extremePoints_unitCube d).subset x.2)).choose
    let v := (Set.mem_range.mp ((extremePoints_unitCube d).subset y.2)).choose
    have hx : x = ⟨boolToVec u, boolToVec_mem_extremePoints_unitCube u⟩ :=
      Subtype.ext (Set.mem_range.mp ((extremePoints_unitCube d).subset x.2)).choose_spec.symm
    have hy : y = ⟨boolToVec v, boolToVec_mem_extremePoints_unitCube v⟩ :=
      Subtype.ext (Set.mem_range.mp ((extremePoints_unitCube d).subset y.2)).choose_spec.symm
    dsimp only [Equiv.coe_fn_mk]
    change (SimpleGraph.hypercubeGraph d).Adj u v ↔ (polytopeGraph (unitCube d)).Adj x y
    rw [hx, hy]
    exact (polytopeGraph_unitCube_adj_boolToVec_iff u v).symm

/-- Inverse application of `unitCubeGraphIso`. -/
@[simp]
theorem unitCubeGraphIso_symm_apply (d : ℕ) (v : Fin d → Bool) :
    (unitCubeGraphIso d).symm v = ⟨boolToVec v, boolToVec_mem_extremePoints_unitCube v⟩ := rfl

/-- Forward application of `unitCubeGraphIso` on `boolToVec v`. -/
@[simp]
theorem unitCubeGraphIso_apply_boolToVec (d : ℕ) (v : Fin d → Bool)
    (hv : boolToVec v ∈ (unitCube d).extremePoints ℝ) :
    unitCubeGraphIso d ⟨boolToVec v, hv⟩ = v :=
  (unitCubeGraphIso d).apply_symm_apply v

end HypercubeGraphIso

/-! ### Edge expansion and vertex expansion of polytopes -/

private lemma fintype_card_extremePoints_eq_ncard {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : IsPolytope P) :
    @Fintype.card (P.extremePoints ℝ) hP.extremePoints_finite.fintype =
      (P.extremePoints ℝ).ncard := by
  let _ : Fintype (P.extremePoints ℝ) := hP.extremePoints_finite.fintype
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

section ExpansionDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private lemma ncard_extBoundarySet_le_outCutArcCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A : Finset V) :
    (G.extBoundarySet (A : Set V)).ncard ≤ G.toDigraph.outCutArcCount A := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter,
    ← Set.coe_toFinset (G.extBoundarySet (A : Set V)), Set.ncard_coe_finset]
  let C : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ G.toDigraph.Adj p.1 p.2
  refine (Finset.card_le_card (t := C.image Prod.snd) fun v hv ↦ ?_).trans Finset.card_image_le
  obtain ⟨⟨u, hu, huv⟩, hvA⟩ := Set.mem_toFinset.mp hv
  exact Finset.mem_image.mpr ⟨(u, v),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hvA, (SimpleGraph.toDigraph_adj G u v).mpr huv⟩,
    rfl⟩

/-- The **edge expansion** of a convex polytope `P`, defined as the unnormalized edge-isoperimetric
number `SimpleGraph.edgeIsoperimetric` of its 1-skeleton `polytopeGraph P`. -/
noncomputable def polytopeEdgeExpansion (P : Set E) (hP : IsPolytope P) : ℝ :=
  @SimpleGraph.edgeIsoperimetric _ hP.extremePoints_finite.fintype (polytopeGraph P)

/-- Definitional unfolding of `polytopeEdgeExpansion`. -/
theorem polytopeEdgeExpansion_def (P : Set E) (hP : IsPolytope P) :
    polytopeEdgeExpansion P hP =
      @SimpleGraph.edgeIsoperimetric _ hP.extremePoints_finite.fintype (polytopeGraph P) := rfl

/-- The **vertex expansion** of a convex polytope `P`, defined as the vertex-isoperimetric number
`SimpleGraph.vertexIsoperimetric` of its 1-skeleton `polytopeGraph P`. -/
noncomputable def polytopeVertexExpansion (P : Set E) (hP : IsPolytope P) : ℝ :=
  @SimpleGraph.vertexIsoperimetric _ hP.extremePoints_finite.fintype (polytopeGraph P)

/-- Definitional unfolding of `polytopeVertexExpansion`. -/
theorem polytopeVertexExpansion_def (P : Set E) (hP : IsPolytope P) :
    polytopeVertexExpansion P hP =
      @SimpleGraph.vertexIsoperimetric _ hP.extremePoints_finite.fintype (polytopeGraph P) := rfl

/-- Predicate asserting that every nonempty vertex subset `A` of `polytopeGraph P` with
`2 * A.card ≤ (P.extremePoints ℝ).ncard` has edge-expansion ratio at least `α`. -/
def HasPolytopeEdgeExpansion (P : Set E) (hP : IsPolytope P) (α : ℝ) : Prop :=
  ∀ A : Finset (P.extremePoints ℝ), 0 < A.card →
    2 * A.card ≤ (P.extremePoints ℝ).ncard →
    α ≤ (@Digraph.outCutArcCount _ hP.extremePoints_finite.fintype
      (polytopeGraph P).toDigraph A : ℝ) / A.card

/-- Definitional unfolding of `HasPolytopeEdgeExpansion`. -/
theorem hasPolytopeEdgeExpansion_def (P : Set E) (hP : IsPolytope P) (α : ℝ) :
    HasPolytopeEdgeExpansion P hP α =
      (∀ A : Finset (P.extremePoints ℝ), 0 < A.card →
        2 * A.card ≤ (P.extremePoints ℝ).ncard →
        α ≤ (@Digraph.outCutArcCount _ hP.extremePoints_finite.fintype
          (polytopeGraph P).toDigraph A : ℝ) / A.card) := rfl

/-- Predicate asserting that every nonempty vertex subset `A` of `polytopeGraph P` with at most
half the vertices of `P` has vertex-expansion ratio at least `α`. -/
def HasPolytopeVertexExpansion (P : Set E) (hP : IsPolytope P) (α : ℝ) : Prop :=
  ∀ A : Finset (P.extremePoints ℝ), 0 < A.card →
    2 * A.card ≤ @Fintype.card _ hP.extremePoints_finite.fintype →
    α ≤ (((polytopeGraph P).extBoundarySet (A : Set _)).ncard : ℝ) / A.card

/-- Definitional unfolding of `HasPolytopeVertexExpansion`. -/
theorem hasPolytopeVertexExpansion_def (P : Set E) (hP : IsPolytope P) (α : ℝ) :
    HasPolytopeVertexExpansion P hP α =
      (∀ A : Finset (P.extremePoints ℝ), 0 < A.card →
        2 * A.card ≤ @Fintype.card _ hP.extremePoints_finite.fintype →
        α ≤ (((polytopeGraph P).extBoundarySet (A : Set _)).ncard : ℝ) / A.card) := rfl

/-- Characterization of `HasPolytopeVertexExpansion` in terms of
`(P.extremePoints ℝ).ncard`. -/
theorem hasPolytopeVertexExpansion_iff {P : Set E} {hP : IsPolytope P} {α : ℝ} :
    HasPolytopeVertexExpansion P hP α ↔
      ∀ A : Finset (P.extremePoints ℝ), 0 < A.card →
        2 * A.card ≤ (P.extremePoints ℝ).ncard →
        α ≤ (((polytopeGraph P).extBoundarySet (A : Set _)).ncard : ℝ) / A.card := by
  simp only [hasPolytopeVertexExpansion_def, fintype_card_extremePoints_eq_ncard hP]

/-- Monotonicity of `HasPolytopeEdgeExpansion` in the expansion lower bound `α`. -/
theorem HasPolytopeEdgeExpansion.mono {P : Set E} {hP : IsPolytope P} {α β : ℝ}
    (h : HasPolytopeEdgeExpansion P hP β) (hαβ : α ≤ β) :
    HasPolytopeEdgeExpansion P hP α :=
  fun A hpos hhalf ↦ hαβ.trans (h A hpos hhalf)

/-- Monotonicity of `HasPolytopeVertexExpansion` in the expansion lower bound `α`. -/
theorem HasPolytopeVertexExpansion.mono {P : Set E} {hP : IsPolytope P} {α β : ℝ}
    (h : HasPolytopeVertexExpansion P hP β) (hαβ : α ≤ β) :
    HasPolytopeVertexExpansion P hP α :=
  fun A hpos hhalf ↦ hαβ.trans (h A hpos hhalf)

/-- Vertex expansion at least `α` implies edge expansion at least `α`. -/
theorem HasPolytopeVertexExpansion.hasPolytopeEdgeExpansion {P : Set E} {hP : IsPolytope P} {α : ℝ}
    (h : HasPolytopeVertexExpansion P hP α) :
    HasPolytopeEdgeExpansion P hP α := by
  let _ : Fintype (P.extremePoints ℝ) := hP.extremePoints_finite.fintype
  intro A hpos hhalf
  have hv := (hasPolytopeVertexExpansion_iff.mp h) A hpos hhalf
  have hle : (((polytopeGraph P).extBoundarySet (A : Set _)).ncard : ℝ) ≤
      (@Digraph.outCutArcCount _ hP.extremePoints_finite.fintype
        (polytopeGraph P).toDigraph A : ℝ) := by
    exact_mod_cast ncard_extBoundarySet_le_outCutArcCount (polytopeGraph P) A
  exact hv.trans (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _))

/-- When `P` has at least two vertices, `HasPolytopeEdgeExpansion P hP α` is equivalent to
`α ≤ polytopeEdgeExpansion P hP`. -/
theorem hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion {P : Set E} (hP : IsPolytope P)
    (hcard : 2 ≤ (P.extremePoints ℝ).ncard) {α : ℝ} :
    HasPolytopeEdgeExpansion P hP α ↔ α ≤ polytopeEdgeExpansion P hP := by
  let _ : Fintype (P.extremePoints ℝ) := hP.extremePoints_finite.fintype
  have hfc : Fintype.card (P.extremePoints ℝ) = (P.extremePoints ℝ).ncard :=
    fintype_card_extremePoints_eq_ncard hP
  have hcard' : 2 ≤ Fintype.card (P.extremePoints ℝ) := hfc.symm ▸ hcard
  rw [hasPolytopeEdgeExpansion_def, polytopeEdgeExpansion_def]
  constructor
  · intro h
    obtain ⟨A, hpos, hhalf, hEq⟩ := (polytopeGraph P).exists_finset_edgeIsoperimetric_eq hcard'
    rw [hEq]
    exact h A hpos (hfc ▸ hhalf)
  · intro hα A hpos hhalf
    exact hα.trans ((polytopeGraph P).edgeIsoperimetric_le_div hpos (hfc.symm ▸ hhalf))

/-- When `P` has at least two vertices, `HasPolytopeVertexExpansion P hP α` is equivalent to
`α ≤ polytopeVertexExpansion P hP`. -/
theorem hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion {P : Set E} (hP : IsPolytope P)
    (hcard : 2 ≤ (P.extremePoints ℝ).ncard) {α : ℝ} :
    HasPolytopeVertexExpansion P hP α ↔ α ≤ polytopeVertexExpansion P hP := by
  let _ : Fintype (P.extremePoints ℝ) := hP.extremePoints_finite.fintype
  have hfc : Fintype.card (P.extremePoints ℝ) = (P.extremePoints ℝ).ncard :=
    fintype_card_extremePoints_eq_ncard hP
  have hcard' : 2 ≤ Fintype.card (P.extremePoints ℝ) := hfc.symm ▸ hcard
  rw [hasPolytopeVertexExpansion_def, polytopeVertexExpansion_def,
    SimpleGraph.vertexIsoperimetric_def,
    Digraph.le_outVertexIsoperimetric_iff (polytopeGraph P).toDigraph hcard']
  rfl

/-- For every convex polytope `P`, its vertex expansion is at most its edge expansion. -/
theorem polytopeVertexExpansion_le_polytopeEdgeExpansion {P : Set E} (hP : IsPolytope P) :
    polytopeVertexExpansion P hP ≤ polytopeEdgeExpansion P hP := by
  by_cases hcard : 2 ≤ (P.extremePoints ℝ).ncard
  · have hv : HasPolytopeVertexExpansion P hP (polytopeVertexExpansion P hP) :=
      (hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion hP hcard).mpr le_rfl
    exact (hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion hP hcard).mp
      hv.hasPolytopeEdgeExpansion
  · let _ : Fintype (P.extremePoints ℝ) := hP.extremePoints_finite.fintype
    have hfc : Fintype.card (P.extremePoints ℝ) = (P.extremePoints ℝ).ncard :=
      fintype_card_extremePoints_eq_ncard hP
    have hempty_v :
        {r : ℝ | ∃ A : Finset (P.extremePoints ℝ), 0 < A.card ∧
          2 * A.card ≤ Fintype.card (P.extremePoints ℝ) ∧
          r = (((polytopeGraph P).toDigraph.extBoundary (A : Set _)).ncard : ℝ) / A.card} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
    have hempty_e :
        {r : ℝ | ∃ A : Finset (P.extremePoints ℝ), 0 < A.card ∧
          2 * A.card ≤ Fintype.card (P.extremePoints ℝ) ∧
          r = ((polytopeGraph P).toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
    rw [polytopeVertexExpansion_def, SimpleGraph.vertexIsoperimetric_def,
      Digraph.outVertexIsoperimetric_def, polytopeEdgeExpansion_def,
      SimpleGraph.edgeIsoperimetric_def, hempty_v, hempty_e, Real.sInf_empty]

end ExpansionDefs

/-! ### Hypercube expansion corollaries -/

section HypercubeExpansionCorollaries

/-- For every `d ≥ 1`, the edge expansion of the unit hypercube `unitCube d` equals `1`. -/
theorem polytopeEdgeExpansion_unitCube {d : ℕ} (hd : 1 ≤ d) :
    polytopeEdgeExpansion (unitCube d) (isPolytope_unitCube d) = 1 := by
  let _ : Fintype ((unitCube d).extremePoints ℝ) :=
    (isPolytope_unitCube d).extremePoints_finite.fintype
  have hiso : (SimpleGraph.hypercubeGraph d).edgeIsoperimetric =
      polytopeEdgeExpansion (unitCube d) (isPolytope_unitCube d) :=
    (unitCubeGraphIso d).edgeIsoperimetric_eq
  rw [← hiso, PaperLib.SimpleGraph.edgeIsoperimetric_hypercubeGraph hd]

/-- For every dimension `d : ℕ`, the unit hypercube `unitCube d` has edge expansion at least `1`.
-/
theorem hasPolytopeEdgeExpansion_unitCube (d : ℕ) :
    HasPolytopeEdgeExpansion (unitCube d) (isPolytope_unitCube d) 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro A hpos hhalf
    rw [ncard_extremePoints_unitCube] at hhalf
    omega
  · have hcard : 2 ≤ ((unitCube d).extremePoints ℝ).ncard := by
      rw [ncard_extremePoints_unitCube]
      exact Nat.le_self_pow hd.ne' 2
    rw [hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion (isPolytope_unitCube d) hcard,
      polytopeEdgeExpansion_unitCube hd]

/-- For every `d ≥ 1`, the vertex expansion of `unitCube d` is at least `1 / (4 * Real.sqrt d)`. -/
theorem one_div_four_sqrt_le_polytopeVertexExpansion_unitCube {d : ℕ} (hd : 1 ≤ d) :
    1 / (4 * Real.sqrt d) ≤ polytopeVertexExpansion (unitCube d) (isPolytope_unitCube d) := by
  let _ : Fintype ((unitCube d).extremePoints ℝ) :=
    (isPolytope_unitCube d).extremePoints_finite.fintype
  have hiso : (SimpleGraph.hypercubeGraph d).vertexIsoperimetric =
      polytopeVertexExpansion (unitCube d) (isPolytope_unitCube d) :=
    (unitCubeGraphIso d).vertexIsoperimetric_eq
  rw [← hiso]
  exact PaperLib.SimpleGraph.one_div_four_sqrt_le_vertexIsoperimetric_hypercubeGraph hd

/-- For every `d ≥ 1`, the unit hypercube `unitCube d` has vertex expansion at least
`1 / (4 * Real.sqrt d)`. -/
theorem hasPolytopeVertexExpansion_unitCube {d : ℕ} (hd : 1 ≤ d) :
    HasPolytopeVertexExpansion (unitCube d) (isPolytope_unitCube d) (1 / (4 * Real.sqrt d)) := by
  have hcard : 2 ≤ ((unitCube d).extremePoints ℝ).ncard := by
    rw [ncard_extremePoints_unitCube]
    exact Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hd) 2
  rw [hasPolytopeVertexExpansion_iff_le_polytopeVertexExpansion (isPolytope_unitCube d) hcard]
  exact one_div_four_sqrt_le_polytopeVertexExpansion_unitCube hd

end HypercubeExpansionCorollaries

/-! ### Small-vertex-count deterministic lower bounds -/

section ExpansionSmallCard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_mem_extBoundarySet_of_walk {V : Type*} {G : SimpleGraph V} {A : Set V}
    {u w : V} (p : G.Walk u w) (hu : u ∈ A) (hw : w ∉ A) :
    ∃ y ∈ G.extBoundarySet A, True := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons u v w hadj p' ih =>
    by_cases hv : v ∈ A
    · exact ih hv hw
    · exact ⟨v, SimpleGraph.mem_extBoundarySet_iff.mpr ⟨⟨u, hu, hadj⟩, hv⟩, trivial⟩

/-- Any polytope with at most `m` extreme points satisfies `HasPolytopeVertexExpansion P hP α`
whenever `α * (m / 2) ≤ 1`, by connectivity of its 1-skeleton. -/
theorem hasPolytopeVertexExpansion_of_ncard_le {P : Set E} (hP : IsPolytope P) {m : ℕ} {α : ℝ}
    (hm : (P.extremePoints ℝ).ncard ≤ m) (hα : α * ((m : ℝ) / 2) ≤ 1) :
    HasPolytopeVertexExpansion P hP α := by
  rw [hasPolytopeVertexExpansion_iff]
  intro A hpos hhalf
  by_cases hα0 : α ≤ 0
  · exact hα0.trans (by positivity)
  · push Not at hα0
    obtain ⟨u, huA⟩ := Finset.card_pos.mp hpos
    have hPne : P.Nonempty := ⟨u.1, extremePoints_subset u.2⟩
    have hconn : (polytopeGraph P).Connected := hP.connected_polytopeGraph hPne
    let _ : Fintype (P.extremePoints ℝ) := hP.extremePoints_finite.fintype
    have hfc : Fintype.card (P.extremePoints ℝ) = (P.extremePoints ℝ).ncard :=
      fintype_card_extremePoints_eq_ncard hP
    have hA_lt : A.card < Fintype.card (P.extremePoints ℝ) := by omega
    obtain ⟨w, hwA⟩ : ∃ w : P.extremePoints ℝ, w ∉ A := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (P.extremePoints ℝ)) ⊆ A := fun x _ ↦ hall x
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨p⟩ := hconn u w
    obtain ⟨y, hy, -⟩ := exists_mem_extBoundarySet_of_walk p (Finset.mem_coe.mpr huA) hwA
    have hbdry_pos : 1 ≤ ((polytopeGraph P).extBoundarySet (A : Set _)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hy⟩
    have hA_le : (A.card : ℝ) ≤ (m : ℝ) / 2 := by
      have : (2 * A.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhalf.trans hm
      linarith
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    rw [le_div_iff₀ hA_pos]
    calc α * (A.card : ℝ) ≤ α * ((m : ℝ) / 2) := by gcongr
      _ ≤ 1 := hα
      _ ≤ (((polytopeGraph P).extBoundarySet (A : Set _)).ncard : ℝ) := by exact_mod_cast hbdry_pos

/-- Any polytope with at most `m` extreme points satisfies `HasPolytopeEdgeExpansion P hP α`
whenever `α * (m / 2) ≤ 1`, by connectivity of its 1-skeleton. -/
theorem hasPolytopeEdgeExpansion_of_ncard_le {P : Set E} (hP : IsPolytope P) {m : ℕ} {α : ℝ}
    (hm : (P.extremePoints ℝ).ncard ≤ m) (hα : α * ((m : ℝ) / 2) ≤ 1) :
    HasPolytopeEdgeExpansion P hP α :=
  (hasPolytopeVertexExpansion_of_ncard_le hP hm hα).hasPolytopeEdgeExpansion

end ExpansionSmallCard

/-! ### Mihail–Vazirani conjectures and Euclidean non-coplanarity -/

section ConjecturesAndNonCoplanarity

/-- The **Mihail–Vazirani conjecture**: the 1-skeleton of every $0/1$ polytope in
`EuclideanSpace ℝ (Fin d)` has edge expansion at least `1`. -/
def MihailVaziraniConjecture : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → Bool)),
    HasPolytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S) 1

/-- Definitional unfolding of `MihailVaziraniConjecture`. -/
theorem mihailVaziraniConjecture_def :
    MihailVaziraniConjecture =
      ∀ (d : ℕ) (S : Set (Fin d → Bool)),
        HasPolytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S) 1 := rfl

/-- The **weak (polynomial) Mihail–Vazirani conjecture**: there exists a polynomial `f : ℝ[X]`,
strictly positive on positive integers, such that every $0/1$ polytope in
`EuclideanSpace ℝ (Fin d)` ($d \ge 1$) with at least two vertices has edge expansion strictly
greater than `1 / f(d)`. -/
def WeakMihailVaziraniConjecture : Prop :=
  ∃ f : Polynomial ℝ, (∀ d : ℕ, 1 ≤ d → 0 < f.eval (d : ℝ)) ∧
    ∀ (d : ℕ) (S : Set (Fin d → Bool)), 1 ≤ d → 2 ≤ S.ncard →
      1 / f.eval (d : ℝ) <
        polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S)

/-- Definitional unfolding of `WeakMihailVaziraniConjecture`. -/
theorem weakMihailVaziraniConjecture_def :
    WeakMihailVaziraniConjecture =
      ∃ f : Polynomial ℝ, (∀ d : ℕ, 1 ≤ d → 0 < f.eval (d : ℝ)) ∧
        ∀ (d : ℕ) (S : Set (Fin d → Bool)), 1 ≤ d → 2 ≤ S.ncard →
          1 / f.eval (d : ℝ) <
            polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S) := rfl

/-- The Mihail–Vazirani conjecture implies the weak (polynomial) Mihail–Vazirani conjecture. -/
theorem weakMihailVaziraniConjecture_of_mihailVaziraniConjecture :
    MihailVaziraniConjecture → WeakMihailVaziraniConjecture := by
  intro hMV
  refine ⟨Polynomial.C 2, fun _ _ ↦ by simp, fun d S _ hS ↦ ?_⟩
  have hcard : 2 ≤ ((zeroOnePolytope S).extremePoints ℝ).ncard := by
    rwa [ncard_extremePoints_zeroOnePolytope]
  have hge : (1 : ℝ) ≤ polytopeEdgeExpansion (zeroOnePolytope S) (isPolytope_zeroOnePolytope S) :=
    (hasPolytopeEdgeExpansion_iff_le_polytopeEdgeExpansion
      (isPolytope_zeroOnePolytope S) hcard).mp (hMV d S)
  simp only [Polynomial.eval_C]
  linarith

/-- **Non-coplanarity of incident edges in Euclidean space**: at any vertex `v` of a
full-dimensional convex polytope `P ⊆ EuclideanSpace ℝ (Fin d)` (`affineSpan ℝ P = ⊤`), the union
of all edges of `P` incident to `v` is not contained in any affine hyperplane
`{x | inner ℝ c x = c₀}` with `c ≠ 0`. -/
theorem incident_edges_not_subset_hyperplane_euclidean {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P)
    (hfull : affineSpan ℝ P = ⊤) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ P.extremePoints ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (hc : c ≠ 0) (c₀ : ℝ) :
    ¬ (⋃ (e : Set (EuclideanSpace ℝ (Fin d))) (_ : IsEdge P e ∧ v ∈ e), e ⊆
        {x : EuclideanSpace ℝ (Fin d) | inner ℝ c x = c₀}) := by
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ c
  have hℓ : ℓ ≠ 0 := fun h ↦ hc (by simpa [ℓ] using DFunLike.congr_fun h c)
  simpa [ℓ] using hP.incident_edges_not_subset_hyperplane hfull hv ℓ hℓ c₀

end ConjecturesAndNonCoplanarity

/-! ### Concrete witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on the $2$-dimensional unit square `unitCube 2`: its edge
expansion is `1`, it is full-dimensional (`affineSpan ℝ (unitCube 2) = ⊤`), `0` is a vertex, and
the edges incident to `0` are not contained in any affine hyperplane `{x | inner ℝ c x = c₀}`
with `c ≠ 0`. -/
theorem unitCube_two_witness :
    polytopeEdgeExpansion (unitCube 2) (isPolytope_unitCube 2) = 1 ∧
      affineSpan ℝ (unitCube 2) = ⊤ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ (unitCube 2).extremePoints ℝ ∧
      ∀ (c : EuclideanSpace ℝ (Fin 2)), c ≠ 0 → ∀ c₀ : ℝ,
        ¬ (⋃ (e : Set (EuclideanSpace ℝ (Fin 2)))
            (_ : IsEdge (unitCube 2) e ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ e), e ⊆
            {x : EuclideanSpace ℝ (Fin 2) | inner ℝ c x = c₀}) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (unitCube 2).extremePoints ℝ := by
    rw [← boolToVec_const_false 2]
    exact boolToVec_mem_extremePoints_unitCube (fun _ : Fin 2 ↦ false)
  exact ⟨polytopeEdgeExpansion_unitCube (by decide), affineSpan_unitCube_eq_top 2, h0,
    fun c hc c₀ ↦ incident_edges_not_subset_hyperplane_euclidean (isPolytope_unitCube 2)
      (affineSpan_unitCube_eq_top 2) h0 c hc c₀⟩

/-- Boundary sharpness at `d = 0`: `unitCube 0` has a single vertex, so its edge-isoperimetric
infimum is taken over an empty set and equals `0`. -/
theorem polytopeEdgeExpansion_unitCube_zero :
    polytopeEdgeExpansion (unitCube 0) (isPolytope_unitCube 0) = 0 := by
  let _ : Fintype ((unitCube 0).extremePoints ℝ) :=
    (isPolytope_unitCube 0).extremePoints_finite.fintype
  have hiso : (SimpleGraph.hypercubeGraph 0).edgeIsoperimetric =
      polytopeEdgeExpansion (unitCube 0) (isPolytope_unitCube 0) :=
    (unitCubeGraphIso 0).edgeIsoperimetric_eq
  rw [← hiso, PaperLib.SimpleGraph.edgeIsoperimetric_hypercubeGraph_zero]

end Witnesses

end Papers.arxiv_2207_03627
