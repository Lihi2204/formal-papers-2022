module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Xin Liu, "The Exactness of the
   $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
   Complementarity Constraints", arXiv:2206.04844, https://arxiv.org/abs/2206.04844, DOI:
   https://doi.org/10.1016/j.fmre.2023.04.006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Polyhedral Product Sets and Extreme-Point Minimization

This module develops convex-geometric and polyhedral infrastructure for nonnegative orthant slices
and block-product domains `Optimization.productSet` in the formalization of Hu--Liu
(`arXiv:2206.04844`), *The Exactness of the $\ell_1$ Penalty Function for a Class of Mathematical
Programs with Generalized Complementarity Constraints*:

- **Nonnegative orthant slices and polytopality**: `nonnegSlice`, compactness and convexity
  preservation, polyhedrality of the nonnegative orthant (`isConvexPolyhedron_nonnegOrthant`), and
  compactness-to-polytopality bridges (`isPolytope_of_isConvexPolyhedron_isCompact`,
  `isCompactPolyhedron_of_isConvexPolyhedron_isCompact`, `isCompactPolyhedron_nonnegSlice`,
  `isPolytope_nonnegSlice`, `isPolytope_nonnegSlice_of_isPolytope`).
- **Extreme-point decomposition on `Optimization.productSet`**: blockwise decomposition and
  finiteness of extreme points (`extremePoints_productSet`, `extremePoints_productSet_finite`).
- **Bauer minimum principle and optimal-face hull elimination**: attainment of the minimum of a
  continuous affine functional on a compact set at an extreme point
  (`exists_extremePoint_isMinOn_affine`), representation of optimal points of a polytope in the
  convex hull of optimal extreme points (`mem_convexHull_extremePoints_isMinOn`), and vanishing of
  affine maps on optimal faces (`affine_eq_zero_of_mem_convexHull_extremePoints_isMinOn`).

## Main declarations

- `Papers.arxiv_2206_04844.nonnegSlice`,
  `Papers.arxiv_2206_04844.isConvexPolyhedron_nonnegOrthant`,
  `Papers.arxiv_2206_04844.isPolytope_of_isConvexPolyhedron_isCompact`,
  `Papers.arxiv_2206_04844.isCompactPolyhedron_of_isConvexPolyhedron_isCompact`,
  `Papers.arxiv_2206_04844.isCompactPolyhedron_nonnegSlice`,
  `Papers.arxiv_2206_04844.isPolytope_nonnegSlice`,
  `Papers.arxiv_2206_04844.extremePoints_productSet`,
  `Papers.arxiv_2206_04844.extremePoints_productSet_finite`
- `Papers.arxiv_2206_04844.exists_extremePoint_isMinOn_affine`,
  `Papers.arxiv_2206_04844.mem_convexHull_extremePoints_isMinOn`,
  `Papers.arxiv_2206_04844.affine_eq_zero_of_mem_convexHull_extremePoints_isMinOn`
- `Papers.arxiv_2206_04844.nonnegSlice_optimal_face_witness`

## Source correspondence

Source: `L1EP-submit.tex` (`arXiv:2206.04844v1`):
- Section 1 (`L1EP-submit.tex:150`, Eq. (P)): `nonnegSlice`,
  `isConvexPolyhedron_nonnegOrthant`.
- Assumption 1 (`L1EP-submit.tex:321–323`): `isCompact_nonnegSlice`,
  `isCompactPolyhedron_nonnegSlice`, `isPolytope_nonnegSlice`.
- Lemma 1 (`L1EP-submit.tex:338`): `exists_extremePoint_isMinOn_affine`.
- Lemma 1 (`L1EP-submit.tex:344`), Theorem 2 (`L1EP-submit.tex:354`): `extremePoints_productSet`,
  `extremePoints_productSet_finite`.
- Lemma 2 (`L1EP-submit.tex:377–382`), Theorem 3 (`L1EP-submit.tex:398`):
  `mem_convexHull_extremePoints_isMinOn`,
  `affine_eq_zero_of_mem_convexHull_extremePoints_isMinOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_04844

open Set
open Optimization (productSet mem_productSet_iff)

/-! ### Polyhedral product sets and extreme-point decomposition -/

section PolyhedralProducts

/-- The nonnegative orthant slice `Ω ∩ (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))`. -/
@[expose, nolint defsWithUnderscore]
def nonnegSlice {ι : Type*} (Ω : Set (EuclideanSpace ℝ ι)) :
    Set (EuclideanSpace ℝ ι) :=
  Ω ∩ (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))

/-- Definitional unfolding of `nonnegSlice`. -/
theorem nonnegSlice_def {ι : Type*} (Ω : Set (EuclideanSpace ℝ ι)) :
    nonnegSlice Ω = Ω ∩ (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) :=
  rfl

/-- Membership characterization for `nonnegSlice`. -/
@[simp, grind =]
theorem mem_nonnegSlice_iff {ι : Type*} {Ω : Set (EuclideanSpace ℝ ι)}
    {x : EuclideanSpace ℝ ι} :
    x ∈ nonnegSlice Ω ↔ x ∈ Ω ∧ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Every element of `nonnegSlice Ω` lies in `Ω`. -/
theorem nonnegSlice_subset {ι : Type*} (Ω : Set (EuclideanSpace ℝ ι)) :
    nonnegSlice Ω ⊆ Ω :=
  Set.inter_subset_left

/-- Every element of `nonnegSlice Ω` lies in `ProperCone.nonnegOrthant ι`. -/
theorem nonnegSlice_subset_nonnegOrthant {ι : Type*}
    (Ω : Set (EuclideanSpace ℝ ι)) :
    nonnegSlice Ω ⊆ (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) :=
  Set.inter_subset_right

/-- Intersecting `nonnegSlice Ω` with `ProperCone.nonnegOrthant ι` leaves `nonnegSlice Ω`
unchanged. -/
@[simp]
theorem nonnegSlice_inter_nonnegOrthant {ι : Type*}
    (Ω : Set (EuclideanSpace ℝ ι)) :
    nonnegSlice Ω ∩ (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = nonnegSlice Ω :=
  Set.inter_eq_left.mpr (nonnegSlice_subset_nonnegOrthant Ω)

/-- The nonnegative slice of a compact set in `EuclideanSpace ℝ ι` is compact. -/
theorem isCompact_nonnegSlice {ι : Type*} {Ω : Set (EuclideanSpace ℝ ι)}
    (hcomp : IsCompact Ω) : IsCompact (nonnegSlice Ω) :=
  hcomp.inter_right (ProperCone.nonnegOrthant ι).isClosed

/-- The nonnegative slice of a convex set in `EuclideanSpace ℝ ι` is convex. -/
theorem convex_nonnegSlice {ι : Type*} {Ω : Set (EuclideanSpace ℝ ι)}
    (hconv : Convex ℝ Ω) : Convex ℝ (nonnegSlice Ω) :=
  hconv.inter (ProperCone.nonnegOrthant ι).convex

/-- The nonnegative orthant in `EuclideanSpace ℝ ι` is a convex polyhedron. -/
theorem isConvexPolyhedron_nonnegOrthant (ι : Type*) [Finite ι] :
    TauCeti.IsConvexPolyhedron (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
  let g : ι → (EuclideanSpace ℝ ι →ᴬ[ℝ] ℝ) := fun i ↦
    (-(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : ι ↦ ℝ) i)).toContinuousAffineMap
  have hset : (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = {x | ∀ i, g i x ≤ 0} := by
    ext x
    simp only [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff, Set.mem_ofPred_eq, g]
    refine forall_congr' fun i ↦ ?_
    change 0 ≤ x.ofLp i ↔ (-PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : ι ↦ ℝ) i) x ≤ 0
    simp only [neg_apply, PiLp.proj_apply, Left.neg_nonpos_iff]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The nonnegative slice of a convex polyhedron in `EuclideanSpace ℝ ι` is a convex
polyhedron. -/
theorem isConvexPolyhedron_nonnegSlice {ι : Type*} [Finite ι] {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : TauCeti.IsConvexPolyhedron Ω) :
    TauCeti.IsConvexPolyhedron (nonnegSlice Ω) :=
  hΩ.inter (isConvexPolyhedron_nonnegOrthant ι)

/-- In a real topological vector space, any nonempty compact convex polyhedron is a
`Convex.IsCompactPolyhedron`. -/
theorem isCompactPolyhedron_of_isConvexPolyhedron_isCompact {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {P : Set E} (hne : P.Nonempty) (hcomp : IsCompact P)
    (hP : TauCeti.IsConvexPolyhedron P) : Convex.IsCompactPolyhedron P :=
  Convex.isCompactPolyhedron_iff.mpr ⟨hne, hcomp, hP⟩

/-- In a finite-dimensional real normed space, every compact convex polyhedron is a convex
polytope. -/
theorem isPolytope_of_isConvexPolyhedron_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hcomp : IsCompact P) : Convex.IsPolytope P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact Convex.isPolytope_empty
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      ⟨hne, hcomp, hP⟩).2

/-- A nonempty nonnegative slice of a compact convex polyhedron in `EuclideanSpace ℝ ι` is a
`Convex.IsCompactPolyhedron`. -/
theorem isCompactPolyhedron_nonnegSlice {ι : Type*} [Finite ι] {Ω : Set (EuclideanSpace ℝ ι)}
    (hne : (nonnegSlice Ω).Nonempty) (hcomp : IsCompact Ω)
    (hΩ : TauCeti.IsConvexPolyhedron Ω) :
    Convex.IsCompactPolyhedron (nonnegSlice Ω) :=
  isCompactPolyhedron_of_isConvexPolyhedron_isCompact hne (isCompact_nonnegSlice hcomp)
    (isConvexPolyhedron_nonnegSlice hΩ)

/-- The nonnegative slice of a compact convex polyhedron in `EuclideanSpace ℝ ι` is a convex
polytope. -/
theorem isPolytope_nonnegSlice {ι : Type*} [Finite ι] {Ω : Set (EuclideanSpace ℝ ι)}
    (hcomp : IsCompact Ω) (hΩ : TauCeti.IsConvexPolyhedron Ω) :
    Convex.IsPolytope (nonnegSlice Ω) := by
  let _ := Fintype.ofFinite ι
  exact isPolytope_of_isConvexPolyhedron_isCompact (isConvexPolyhedron_nonnegSlice hΩ)
    (isCompact_nonnegSlice hcomp)

/-- The nonnegative slice of a convex polytope in `EuclideanSpace ℝ ι` is a convex polytope. -/
theorem isPolytope_nonnegSlice_of_isPolytope {ι : Type*} [Finite ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : Convex.IsPolytope Ω) :
    Convex.IsPolytope (nonnegSlice Ω) := by
  let _ := Fintype.ofFinite ι
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · rw [nonnegSlice_def, Set.empty_inter]
    exact Convex.isPolytope_empty
  · have hcp : Convex.IsCompactPolyhedron Ω :=
      Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hne, hΩ⟩
    exact isPolytope_nonnegSlice hcp.isCompact hcp.isConvexPolyhedron

private lemma image_toLp_pi {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (S : ∀ i, Set (E i)) :
    (WithLp.linearEquiv 2 ℝ (∀ i, E i)).symm '' (Set.univ.pi S) = productSet S := by
  ext x
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
    WithLp.linearEquiv_symm_apply, mem_productSet_iff]
  refine ⟨?_, fun hx ↦ ⟨x.ofLp, hx, WithLp.toLp_ofLp 2 x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

/-- Extreme points of `Optimization.productSet Ω` decompose coordinatewise across all blocks. -/
theorem extremePoints_productSet {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (Ω : ∀ i, Set (E i)) :
    (productSet Ω).extremePoints ℝ = productSet (fun i ↦ (Ω i).extremePoints ℝ) := by
  let e : (∀ i, E i) ≃ₗ[ℝ] PiLp 2 E := (WithLp.linearEquiv 2 ℝ (∀ i, E i)).symm
  rw [← image_toLp_pi Ω, ← image_extremePoints e (Set.univ.pi Ω), extremePoints_pi,
    image_toLp_pi (fun i ↦ (Ω i).extremePoints ℝ)]

/-- If every factor set `Ω i` has finitely many extreme points and `ι` is finite, then
`Optimization.productSet Ω` has finitely many extreme points. -/
theorem extremePoints_productSet_finite {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] {Ω : ∀ i, Set (E i)}
    (hfin : ∀ i, ((Ω i).extremePoints ℝ).Finite) :
    ((productSet Ω).extremePoints ℝ).Finite := by
  rw [extremePoints_productSet, ← image_toLp_pi (fun i ↦ (Ω i).extremePoints ℝ)]
  exact (Set.Finite.pi hfin).image _

end PolyhedralProducts

/-! ### Bauer minimum principle and optimal-face hull elimination -/

section BauerAndOptimalFaces

private lemma isExposed_isMinOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (φ : E →ᵃ[ℝ] ℝ) (hcont : Continuous φ) {x₀ : E}
    (hx₀ : x₀ ∈ P) (hmin : IsMinOn φ P x₀) :
    IsExposed ℝ P {y ∈ P | φ y = φ x₀} := by
  let l : StrongDual ℝ E :=
    { toLinearMap := -φ.linear
      cont := by
        have heq : (fun y : E ↦ (-φ.linear) y) = fun y ↦ -(φ y - φ 0) := funext fun y ↦ by
          simpa [vsub_eq_sub] using congrArg Neg.neg (φ.linear_apply_vsub y 0)
        change Continuous fun y : E ↦ (-φ.linear) y
        rw [heq]
        exact (hcont.sub continuous_const).neg }
  intro _
  refine ⟨l, ?_⟩
  ext y
  refine and_congr_right fun hyP ↦ ⟨fun hy z hzP ↦ ?_, fun hmax ↦ ?_⟩
  · change -φ.linear z ≤ -φ.linear y
    have hdiff : φ.linear (z - y) = φ z - φ y := by
      simpa [vsub_eq_sub] using φ.linear_apply_vsub z y
    rw [neg_le_neg_iff, ← sub_nonneg, ← map_sub, hdiff, sub_nonneg, hy]
    exact hmin hzP
  · have hle : l x₀ ≤ l y := hmax x₀ hx₀
    change -φ.linear x₀ ≤ -φ.linear y at hle
    have hdiff : φ.linear (x₀ - y) = φ x₀ - φ y := by
      simpa [vsub_eq_sub] using φ.linear_apply_vsub x₀ y
    rw [neg_le_neg_iff, ← sub_nonneg, ← map_sub, hdiff, sub_nonneg] at hle
    exact le_antisymm hle (hmin hyP)

/-- **Bauer minimum principle**: any continuous `ℝ`-affine functional on a nonempty compact subset
`P` of a real normed space attains its minimum over `P` at an extreme point of `P`. -/
theorem exists_extremePoint_isMinOn_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hne : P.Nonempty) (hcomp : IsCompact P)
    (φ : E →ᵃ[ℝ] ℝ) (hcont : Continuous φ) :
    ∃ v ∈ P.extremePoints ℝ, IsMinOn φ P v := by
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  let F : Set E := {y ∈ P | φ y = φ x₀}
  have hFne : F.Nonempty := ⟨x₀, hx₀, rfl⟩
  have hFcomp : IsCompact F := hcomp.inter_right (isClosed_singleton.preimage hcont)
  obtain ⟨v, hvF⟩ := hFcomp.extremePoints_nonempty hFne
  have hFexp : IsExposed ℝ P F := isExposed_isMinOn φ hcont hx₀ hmin
  have hv_mem : v ∈ F := extremePoints_subset hvF
  exact ⟨v, hFexp.isExtreme.extremePoints_subset_extremePoints hvF,
    fun y hy ↦ hv_mem.2.symm ▸ hmin hy⟩

/-- Every minimizer `x ∈ P` of an `ℝ`-affine functional `φ` over a convex polytope `P` in a
finite-dimensional real normed space lies in the convex hull of the extreme points of `P` that
achieve the same minimum value `φ x`. -/
theorem mem_convexHull_extremePoints_isMinOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    (φ : E →ᵃ[ℝ] ℝ) {x : E} (hx : x ∈ P) (hmin : IsMinOn φ P x) :
    x ∈ convexHull ℝ {v ∈ P.extremePoints ℝ | φ v = φ x} := by
  let F : Set E := {y ∈ P | φ y = φ x}
  have hF : Convex.IsFace P F :=
    Convex.isFace_iff.mpr (isExposed_isMinOn φ φ.continuous_of_finiteDimensional hx hmin)
  have hhull : F = convexHull ℝ (P.extremePoints ℝ ∩ F) :=
    Convex.IsFace.eq_convexHull_extremePoints hP hF
  have hinter : P.extremePoints ℝ ∩ F = {v ∈ P.extremePoints ℝ | φ v = φ x} := by
    ext v
    exact ⟨fun ⟨hv, _, hvφ⟩ ↦ ⟨hv, hvφ⟩, fun ⟨hv, hvφ⟩ ↦ ⟨hv, extremePoints_subset hv, hvφ⟩⟩
  rw [hinter] at hhull
  exact hhull ▸ ⟨hx, rfl⟩

/-- If an `ℝ`-affine functional `φ` is minimized over a convex polytope `P` at `x ∈ P` and an
`ℝ`-affine functional `ψ` vanishes on every extreme point `v ∈ P.extremePoints ℝ` with
`φ v = φ x`, then `ψ x = 0`. -/
theorem affine_eq_zero_of_mem_convexHull_extremePoints_isMinOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) (φ ψ : E →ᵃ[ℝ] ℝ) {x : E}
    (hx : x ∈ P) (hmin : IsMinOn φ P x)
    (hψ : ∀ v ∈ P.extremePoints ℝ, φ v = φ x → ψ v = 0) :
    ψ x = 0 := by
  have hx_hull := mem_convexHull_extremePoints_isMinOn hP φ hx hmin
  have hsub : {v ∈ P.extremePoints ℝ | φ v = φ x} ⊆ {u : E | ψ u = 0} :=
    fun v ⟨hv, hvφ⟩ ↦ hψ v hv hvφ
  have hconv : Convex ℝ {u : E | ψ u = 0} :=
    (convex_singleton (0 : ℝ)).affine_preimage ψ
  exact convexHull_min hsub hconv hx_hull

end BauerAndOptimalFaces

/-! ### Concrete optimal-face witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete optimal-face witness on the unit box `[-1, 1]²` intersected with the nonnegative
orthant in `EuclideanSpace ℝ (Fin 2)`: minimizing the first coordinate along the bottom-right edge
gives `φ x = 0` at `x = (0, 1/2)`. -/
theorem nonnegSlice_optimal_face_witness :
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, -1 ≤ x i ∧ x i ≤ 1};
    let P : Set (EuclideanSpace ℝ (Fin 2)) := nonnegSlice B;
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, (1 / 2 : ℝ)];
    let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap.toAffineMap;
    Convex.IsPolytope P ∧ x ∈ P ∧ IsMinOn φ P x ∧ φ x = 0 := by
  intro B P x φ
  let p0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![p0.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1,
      (-p0).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1,
      p1.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1,
      (-p1).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1]
  have hB_poly : TauCeti.IsConvexPolyhedron B := by
    rw [show B = {y | ∀ i : Fin 4, g i y ≤ 0} from by
      ext y
      simp only [B, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
        IsEmpty.forall_iff, and_true, g, Matrix.cons_val_zero, Matrix.cons_val_succ,
        ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        neg_apply, PiLp.proj_apply, ContinuousAffineMap.coe_const, Function.const_apply,
        sub_nonpos, p0, p1]
      refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.2, by linarith, h1.2, by linarith⟩,
        fun ⟨h0u, h0l, h1u, h1l⟩ ↦ ⟨⟨by linarith, h0u⟩, ⟨by linarith, h1u⟩⟩⟩]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hB_sub : B ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg y) (by positivity),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : y.ofLp 0 ^ 2 ≤ 1 := by nlinarith [(hy 0).1, (hy 0).2]
    have h1 : y.ofLp 1 ^ 2 ≤ 1 := by nlinarith [(hy 1).1, (hy 1).2]
    linarith
  have hB_closed : IsClosed B := hB_poly.isClosed
  have hB_comp : IsCompact B :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hB_closed hB_sub
  have hP_poly : Convex.IsPolytope P := isPolytope_nonnegSlice hB_comp hB_poly
  have hxP : x ∈ P := by
    rw [mem_nonnegSlice_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], fun i ↦ by fin_cases i <;> norm_num [x]⟩
  have hmin : IsMinOn φ P x := fun y hy ↦ by
    have hy0 := (mem_nonnegSlice_iff.mp hy).2 0
    simpa [φ, x] using hy0
  have hx0 : φ x = 0 := by simp [φ, x]
  have hzero : φ x = 0 :=
    affine_eq_zero_of_mem_convexHull_extremePoints_isMinOn hP_poly φ φ hxP hmin
      fun v _ hv ↦ hv.trans hx0
  exact ⟨hP_poly, hxP, hmin, hzero⟩

end Witness

end Papers.arxiv_2206_04844
