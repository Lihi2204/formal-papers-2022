module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11104.PolytopeFan

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# H-Representation and V-Representation Simple Polytope Fan Builder

Reusable builder constructing the inward normal fan, simpliciality, ray generators, maximal cones,
active-ray sets, and `FundamentalTriple n d` directly from a simple polytope's H-representation
`P = {x | ∀ j, b j ≤ ⟪x, X j⟫_ℝ}` and V-representation `P = convexHull ℝ (Set.range V)` using an
elementary dual-basis argument.

## Main declarations

- `Papers.arxiv_2212_11104.isPolytope_of_eq_convexHull_range`,
  `interior_nonempty_of_strict_ineq`, `isFace_singleton_of_hrep`,
  `inwardNormalPointedCone_singleton_eq_hull`, `activeRays_inwardNormalPointedCone_vertex`,
  `extremePoints_eq_range`, `inwardNormalFan_isSimplicial_of_hrep`, `isSimplePolytope_of_hrep`,
  `inwardNormalFan_hasRayGenerators_of_hrep`, `mem_maximalCones_inwardNormalFan_iff_hrep`.
- `Papers.arxiv_2212_11104.fundamentalTripleOfHRep`, `fundamentalTripleOfHRep_fan`,
  `fundamentalTripleOfHRep_quasilattice`, `fundamentalTripleOfHRep_rays`,
  `fundamentalTripleOfHRep_indexSet_vertex`, `fundamentalTripleOfHRep_mem_maximalCones_iff`,
  `fundamentalTripleOfHRep_isQuasirationalPolytope`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`).
- Section 2.1–2.2 and Section 3 examples: reusable H/V-representation simple polytope fan and
  fundamental triple constructor.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan
open scoped Pointwise InnerProductSpace

section HRepBuilder

/-- A set equal to the convex hull of the range of a finite vertex list `V : Fin m → ℝ^n` is a
convex polytope. -/
theorem isPolytope_of_eq_convexHull_range {n m : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} (hP_hull : P = convexHull ℝ (Set.range V)) :
    Convex.IsPolytope P := by
  classical
  refine ⟨Finset.univ.image V, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← hP_hull]

/-- A finite intersection of closed half-spaces `{x | ∀ j, b j ≤ ⟪x, X j⟫_ℝ}` admitting a strictly
feasible point `x₀` has nonempty interior. -/
theorem interior_nonempty_of_strict_ineq {n d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ) :
    (interior P).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hStrict
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ j : Fin d, {x | b j < ⟪x, X j⟫_ℝ}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hU_sub : U ⊆ P := by
    intro x hx
    rw [hP_eq]
    intro j
    exact (Set.mem_iInter.mp hx j).le
  have hx₀U : x₀ ∈ U := Set.mem_iInter.mpr hx₀
  exact ⟨x₀, interior_maximal hU_sub hU_open hx₀U⟩

/-- Existence of a positive step size `t > 0` keeping strict inequalities `b k < ⟪p, X k⟫_ℝ`
satisfied upon perturbing `p` in direction `w` across a finite index set `S`. -/
private lemma exists_pos_step_preserving_strict {n d : ℕ}
    {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    {p w : EuclideanSpace ℝ (Fin n)} (S : Finset (Fin d))
    (hS : ∀ k ∈ S, b k < ⟪p, X k⟫_ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ k ∈ S, b k ≤ ⟪p + t • w, X k⟫_ℝ := by
  classical
  by_cases hSne : S.Nonempty
  · let δ : Fin d → ℝ := fun k ↦ (⟪p, X k⟫_ℝ - b k) / (|⟪w, X k⟫_ℝ| + 1)
    let t : ℝ := S.inf' hSne δ
    have ht_pos : 0 < t := by
      rw [Finset.lt_inf'_iff]
      intro k hk
      exact div_pos (sub_pos.mpr (hS k hk)) (by positivity)
    refine ⟨t, ht_pos, fun k hk ↦ ?_⟩
    have htle : t ≤ δ k := Finset.inf'_le δ hk
    rw [inner_add_left, real_inner_smul_left]
    have hmul : t * |⟪w, X k⟫_ℝ| ≤ ⟪p, X k⟫_ℝ - b k := by
      calc t * |⟪w, X k⟫_ℝ|
          ≤ δ k * |⟪w, X k⟫_ℝ| := mul_le_mul_of_nonneg_right htle (abs_nonneg _)
        _ ≤ δ k * (|⟪w, X k⟫_ℝ| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (div_nonneg (sub_nonneg.mpr (hS k hk).le) (by positivity))
        _ = ⟪p, X k⟫_ℝ - b k := by
            dsimp [δ]
            exact div_mul_cancel₀ _ (by positivity)
    linarith [neg_abs_le ⟪w, X k⟫_ℝ,
      mul_le_mul_of_nonneg_left (neg_abs_le ⟪w, X k⟫_ℝ) ht_pos.le]
  · refine ⟨1, zero_lt_one, fun k hk ↦ (hSne ⟨k, hk⟩).elim⟩

/-- At a simple vertex `v ∈ P` where `n` linearly independent inequalities `X j` (`j ∈ I`) are
tight, `{v}` is a face of `P` (exposed by `-∑_{j ∈ I} X j`). -/
theorem isFace_singleton_of_hrep {n d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    {v : EuclideanSpace ℝ (Fin n)} (hvP : v ∈ P)
    (hVert :
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪v, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1)) :
    Convex.IsFace P {v} := by
  let I : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ ⟪v, X j⟫_ℝ = b j)
  have hcard : I.card = n := hVert.1
  have hli : LinearIndependent ℝ (fun j : I ↦ X j.1) := hVert.2
  let B : Module.Basis I ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.Basis.mk hli (by
      have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ X j.1)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, finrank_euclideanSpace_fin]
      exact (Submodule.eq_top_of_finrank_eq hfin).ge)
  let u₀ : EuclideanSpace ℝ (Fin n) := ∑ j ∈ I, X j
  have hsupp : Convex.supportFaceSet P (-u₀) = {v} := by
    ext y
    rw [Convex.mem_supportFaceSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyP, hmax⟩
      have hge_all : ∀ j ∈ I, b j ≤ ⟪y, X j⟫_ℝ := fun j _ ↦ by
        rw [hP_eq] at hyP
        exact hyP j
      have hv_eq : ∀ j ∈ I, ⟪v, X j⟫_ℝ = b j := fun j hj ↦ (Finset.mem_filter.mp hj).2
      have hle_sum : ⟪y, u₀⟫_ℝ ≤ ⟪v, u₀⟫_ℝ := by
        have h1 := hmax v hvP
        rw [inner_neg_right, inner_neg_right, neg_le_neg_iff] at h1
        exact h1
      have hsum_diff : ∑ j ∈ I, (⟪y, X j⟫_ℝ - b j) ≤ 0 := by
        have hrew : ∑ j ∈ I, (⟪y, X j⟫_ℝ - b j) = ⟪y, u₀⟫_ℝ - ⟪v, u₀⟫_ℝ := by
          simp only [u₀, inner_sum, Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ (hv_eq j hj).symm
        linarith
      have hdiff_zero : ∀ j ∈ I, ⟪y, X j⟫_ℝ = b j := by
        intro j hj
        have hzero :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦ sub_nonneg.mpr (hge_all k hk))).mp
            (le_antisymm hsum_diff
              (Finset.sum_nonneg fun k hk ↦ sub_nonneg.mpr (hge_all k hk)))
            j hj
        linarith
      have horth : ∀ z : EuclideanSpace ℝ (Fin n), ⟪y - v, z⟫_ℝ = 0 := by
        intro z
        have hz : z = ∑ j : I, B.repr z j • B j := (B.sum_repr z).symm
        rw [hz, inner_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hBj : B j = X j.1 := by simp [B]
        rw [real_inner_smul_right, hBj, inner_sub_left,
          hdiff_zero j.1 j.2, hv_eq j.1 j.2, sub_self, mul_zero]
      have hnorm0 : ⟪y - v, y - v⟫_ℝ = 0 := horth (y - v)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)
    · rintro rfl
      refine ⟨hvP, fun y hyP ↦ ?_⟩
      rw [inner_neg_right, inner_neg_right, neg_le_neg_iff]
      simp only [u₀, inner_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
      rw [hP_eq] at hyP
      exact hyP j
  rw [← hsupp]
  exact Convex.isFace_supportFaceSet P (-u₀)

/-- Elementary dual-basis computation of the inward normal cone at a simple vertex `v`:
`inwardNormalPointedCone P {v} _ = PointedCone.hull ℝ (X '' I)`. -/
theorem inwardNormalPointedCone_singleton_eq_hull {n d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    {v : EuclideanSpace ℝ (Fin n)} (hvP : {v} ⊆ P)
    (hVert :
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪v, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1)) :
    inwardNormalPointedCone P {v} hvP =
      PointedCone.hull ℝ
        (X '' ((Finset.univ.filter (fun j : Fin d ↦ ⟪v, X j⟫_ℝ = b j) : Finset (Fin d)) :
          Set (Fin d))) := by
  let I : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ ⟪v, X j⟫_ℝ = b j)
  have hcard : I.card = n := hVert.1
  have hli : LinearIndependent ℝ (fun j : I ↦ X j.1) := hVert.2
  have hv_mem : v ∈ P := hvP rfl
  let B : Module.Basis I ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.Basis.mk hli (by
      have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : I ↦ X j.1)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, finrank_euclideanSpace_fin]
      exact (Submodule.eq_top_of_finrank_eq hfin).ge)
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [mem_inwardNormalPointedCone_iff_forall] at hu
    have hcoeff_nn : ∀ j₀ : I, 0 ≤ B.repr u j₀ := by
      intro j₀
      let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (B.coord j₀).toContinuousLinearMap
      let w : EuclideanSpace ℝ (Fin n) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
      have hw_inner : ∀ z : EuclideanSpace ℝ (Fin n), ⟪w, z⟫_ℝ = B.repr z j₀ := fun z ↦ by
        simp [w, φ]
      have hw_X : ∀ j : I, ⟪w, X j.1⟫_ℝ = if j = j₀ then 1 else 0 := by
        intro j
        rw [hw_inner]
        have hBj : X j.1 = B j := by
          simp [B]
        rw [hBj, Module.Basis.repr_self, Finsupp.single_apply]
      have hstrict_out : ∀ k ∈ Finset.univ \ I, b k < ⟪v, X k⟫_ℝ := by
        intro k hk
        have hknotI : k ∉ I := (Finset.mem_sdiff.mp hk).2
        have hle : b k ≤ ⟪v, X k⟫_ℝ := by
          rw [hP_eq] at hv_mem
          exact hv_mem k
        have hne : ⟪v, X k⟫_ℝ ≠ b k := by
          intro heq
          exact hknotI (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩)
        exact lt_of_le_of_ne hle hne.symm
      obtain ⟨t, ht_pos, ht_out⟩ :=
        exists_pos_step_preserving_strict (Finset.univ \ I) hstrict_out
      have hstep_mem : v + t • w ∈ P := by
        rw [hP_eq]
        intro k
        by_cases hkI : k ∈ I
        · rw [inner_add_left, real_inner_smul_left, (Finset.mem_filter.mp hkI).2,
            hw_X ⟨k, hkI⟩]
          split_ifs
          · linarith
          · linarith
        · exact ht_out k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkI⟩)
      have hle := hu v rfl (v + t • w) hstep_mem
      rw [inner_add_left, real_inner_smul_left, hw_inner u] at hle
      nlinarith
    have hu_sum : u = ∑ j : I, (⟨B.repr u j, hcoeff_nn j⟩ : NNReal) • X j.1 := by
      have h := (B.sum_repr u).symm
      conv_lhs => rw [h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change B.repr u j • B j = B.repr u j • X j.1
      simp [B]
    rw [hu_sum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact PointedCone.subset_hull ⟨j.1, j.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, hjI, rfl⟩
    rw [SetLike.mem_coe, mem_inwardNormalPointedCone_iff_forall]
    rintro x rfl y hyP
    rw [(Finset.mem_filter.mp hjI).2]
    rw [hP_eq] at hyP
    exact hyP j

/-- The active ray indices of the inward normal cone at a simple vertex `v` are precisely the
indices of the tight inequalities `⟪v, X j⟫_ℝ = b j`. -/
theorem activeRays_inwardNormalPointedCone_vertex {n d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hvP : {v} ⊆ P) :
    activeRays X (inwardNormalPointedCone P {v} hvP) =
      Finset.univ.filter (fun j : Fin d ↦ ⟪v, X j⟫_ℝ = b j) := by
  ext j
  rw [mem_activeRays_iff, mem_inwardNormalPointedCone_iff_forall, Finset.mem_filter]
  have hv_mem : v ∈ P := hvP rfl
  constructor
  · intro h
    obtain ⟨p, hpP, hpj, _⟩ := hTight j
    have hle1 : ⟪v, X j⟫_ℝ ≤ b j := hpj ▸ h v rfl p hpP
    have hle2 : b j ≤ ⟪v, X j⟫_ℝ := by
      rw [hP_eq] at hv_mem
      exact hv_mem j
    exact ⟨Finset.mem_univ j, le_antisymm hle1 hle2⟩
  · rintro ⟨_, hvj⟩ x hx y hyP
    rw [Set.mem_singleton_iff.mp hx, hvj]
    rw [hP_eq] at hyP
    exact hyP j

/-- The extreme points of a simple H/V-represented polytope are precisely `Set.range V`. -/
theorem extremePoints_eq_range {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1)) :
    P.extremePoints ℝ = Set.range V := by
  have hP : Convex.IsPolytope P := isPolytope_of_eq_convexHull_range hP_hull
  refine Set.Subset.antisymm ?_ ?_
  · rw [hP_hull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    have hvP : V i ∈ P := hP_hull ▸ subset_convexHull ℝ (Set.range V) ⟨i, rfl⟩
    have hface : Convex.IsFace P {V i} := isFace_singleton_of_hrep hP_eq hvP (hVert i)
    rw [← Convex.minimalFace_eq_singleton_iff hP hvP]
    exact Set.Subset.antisymm (Convex.minimalFace_subset hface rfl)
      (Set.singleton_subset_iff.mpr (Convex.mem_minimalFace P (V i)))

/-- Every cone of the inward normal fan of an H/V-represented simple polytope is a face of the
inward normal cone at some vertex `V i`, and hence equals `PointedCone.hull ℝ (X '' {k | X k ∈ σ})`
and is simplicial. -/
private lemma hrep_cone_eq_hull_and_isSimplicial {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ (inwardNormalFan (isPolytope_of_eq_convexHull_range hP_hull)
      (interior_nonempty_of_strict_ineq hP_eq hStrict)).cones) :
    (∃ i : Fin m, ∃ hVi : {V i} ⊆ P, σ ≤ inwardNormalPointedCone P {V i} hVi) ∧
      σ = PointedCone.hull ℝ (X '' {k : Fin d | X k ∈ σ}) ∧ σ.IsSimplicial := by
  have hP := isPolytope_of_eq_convexHull_range hP_hull
  have hInt := interior_nonempty_of_strict_ineq hP_eq hStrict
  obtain ⟨F, hF, hFne, rfl⟩ := mem_inwardNormalFan_cones.mp hσ
  have hF_poly : Convex.IsPolytope F := hP.of_isFace hF
  have hF_ext_ne : (F.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hFconv := hF_poly.convexHull_extremePoints
    rw [hemp, convexHull_empty] at hFconv
    exact hFne.ne_empty hFconv
  obtain ⟨v, hvF_ext⟩ := hF_ext_ne
  have hvP_ext : v ∈ P.extremePoints ℝ := by
    rw [hF.extremePoints_eq] at hvF_ext
    exact hvF_ext.1
  rw [extremePoints_eq_range hP_hull hP_eq hVert] at hvP_ext
  obtain ⟨i, rfl⟩ := hvP_ext
  have hVi_mem_F : V i ∈ F := extremePoints_subset hvF_ext
  have hVi_sub : {V i} ⊆ P := Set.singleton_subset_iff.mpr (hF.subset hVi_mem_F)
  have hVi_face : Convex.IsFace P {V i} :=
    isFace_singleton_of_hrep hP_eq (hF.subset hVi_mem_F) (hVert i)
  set τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) := inwardNormalPointedCone P {V i} hVi_sub
  have hτ_mem : τ ∈ (inwardNormalFan hP hInt).cones :=
    mem_inwardNormalFan_cones.mpr ⟨{V i}, hVi_face, Set.singleton_nonempty _, rfl⟩
  have hle : inwardNormalPointedCone P F hF.subset ≤ τ :=
    (inwardNormalPointedCone_le_iff hP hVi_face hF hFne).mpr
      (Set.singleton_subset_iff.mpr hVi_mem_F)
  have hface_cone : (inwardNormalPointedCone P F hF.subset).IsFaceOf τ :=
    (inwardNormalFan hP hInt).isFaceOf_of_le hτ_mem hσ hle
  let I : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
  have hτ_hull : τ = PointedCone.hull ℝ (Set.range (fun j : I ↦ X j.1)) := by
    change inwardNormalPointedCone P {V i} hVi_sub = _
    rw [inwardNormalPointedCone_singleton_eq_hull hP_eq hVi_sub (hVert i)]
    congr 1
    ext x
    simp [I]
  let faceObj : τ.Face := ⟨inwardNormalPointedCone P F hF.subset, hface_cone⟩
  have hcone_img : inwardNormalPointedCone P F hF.subset =
      PointedCone.hull ℝ ((fun j : I ↦ X j.1) '' {j : I | X j.1 ∈ faceObj}) :=
    PointedCone.Face.eq_hull_image faceObj hτ_hull
  have hset_eq : (fun j : I ↦ X j.1) '' {j : I | X j.1 ∈ faceObj} =
      X '' {k : Fin d | X k ∈ inwardNormalPointedCone P F hF.subset} := by
    ext x
    constructor
    · rintro ⟨⟨k, _⟩, hk_mem, rfl⟩
      exact ⟨k, hk_mem, rfl⟩
    · rintro ⟨k, hk_mem, rfl⟩
      have hkτ : X k ∈ τ := hle hk_mem
      have hkI : k ∈ I := by
        have hact := activeRays_inwardNormalPointedCone_vertex hP_eq hTight hVi_sub
        change k ∈ Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
        rw [← hact, mem_activeRays_iff]
        exact hkτ
      exact ⟨⟨k, hkI⟩, hk_mem, rfl⟩
  refine ⟨⟨i, hVi_sub, hle⟩, ?_, ?_⟩
  · rw [← hset_eq]
    exact hcone_img
  · rw [hcone_img]
    have hfin : ((fun j : I ↦ X j.1) '' {j : I | X j.1 ∈ faceObj}).Finite :=
      (Set.toFinite _).image _
    have hli : LinearIndepOn ℝ id ((fun j : I ↦ X j.1) '' {j : I | X j.1 ∈ faceObj}) := by
      have hliI : LinearIndependent ℝ (fun j : I ↦ X j.1) := (hVert i).2
      let S : Set I := {j : I | X j.1 ∈ faceObj}
      have hliS : LinearIndependent ℝ (fun j : S ↦ X j.1.1) :=
        hliI.comp (fun j : S ↦ j.1) Subtype.val_injective
      have hbij : Set.BijOn (fun j : I ↦ X j.1) S ((fun j : I ↦ X j.1) '' S) :=
        ⟨Set.mapsTo_image _ _, fun a _ b _ hab ↦ hliI.injective hab, Set.surjOn_image _ _⟩
      let e : ((fun j : I ↦ X j.1) '' S) ≃ S := (Equiv.ofBijective _ hbij.bijective).symm
      have he_eq : (fun x : ((fun j : I ↦ X j.1) '' S) ↦ x.1) =
          (fun j : S ↦ X j.1.1) ∘ e := by
        funext x
        have h := (Equiv.ofBijective _ hbij.bijective).apply_symm_apply x
        exact (congrArg Subtype.val h).symm
      rw [LinearIndepOn]
      change LinearIndependent ℝ (fun x : ((fun j : I ↦ X j.1) '' S) ↦ x.1)
      rw [he_eq]
      exact hliS.comp e e.injective
    exact PointedCone.IsSimplicial.hull hfin hli

/-- The inward normal fan of a simple H/V-represented polytope is simplicial. -/
theorem inwardNormalFan_isSimplicial_of_hrep {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1)) :
    (inwardNormalFan (isPolytope_of_eq_convexHull_range hP_hull)
      (interior_nonempty_of_strict_ineq hP_eq hStrict)).IsSimplicial :=
  fun _ hσ ↦ (hrep_cone_eq_hull_and_isSimplicial hP_hull hP_eq hStrict hTight hVert hσ).2.2

/-- A simple H/V-represented polytope is a simple polytope in the sense of
`Convex.IsSimplePolytope`. -/
theorem isSimplePolytope_of_hrep {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1)) :
    Convex.IsSimplePolytope P :=
  (isSimplicial_inwardNormalFan_iff_isSimplePolytope
    (isPolytope_of_eq_convexHull_range hP_hull)
    (interior_nonempty_of_strict_ineq hP_eq hStrict)).mp
    (inwardNormalFan_isSimplicial_of_hrep hP_hull hP_eq hStrict hTight hVert)

/-- The irredundant inward facet normals `X : Fin d → ℝ^n` are ray generators for the inward
normal fan of a simple H/V-represented polytope. -/
theorem inwardNormalFan_hasRayGenerators_of_hrep {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1)) :
    (inwardNormalFan (isPolytope_of_eq_convexHull_range hP_hull)
      (interior_nonempty_of_strict_ineq hP_eq hStrict)).HasRayGenerators X := by
  have hP := isPolytope_of_eq_convexHull_range hP_hull
  have hInt := interior_nonempty_of_strict_ineq hP_eq hStrict
  rw [Convex.PolyhedralFan.hasRayGenerators_iff]
  have hne : ∀ j : Fin d, X j ≠ 0 := by
    intro j h0
    obtain ⟨x₀, hx₀⟩ := hStrict
    obtain ⟨p, _, hpj, _⟩ := hTight j
    have hlt := hx₀ j
    rw [h0, inner_zero_right] at hpj hlt
    linarith
  refine ⟨hne, ?_, ?_, ?_⟩
  · intro j₁ j₂ heq
    dsimp only at heq
    by_contra hne_idx
    have hmem : X j₁ ∈ PointedCone.hull ℝ ({X j₂} : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← heq]
      exact PointedCone.subset_hull rfl
    rw [PointedCone.mem_hull_singleton] at hmem
    obtain ⟨r, hr_nn, hr_eq⟩ := hmem
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn fun h0 ↦
      hne j₁ (by rw [← hr_eq, ← h0, zero_smul])
    obtain ⟨p₁, _, hp₁_eq, hp₁_gt⟩ := hTight j₁
    obtain ⟨p₂, _, hp₂_eq, hp₂_gt⟩ := hTight j₂
    have h1 : b j₁ = r * ⟪p₁, X j₂⟫_ℝ := by
      rw [← hp₁_eq, ← hr_eq, real_inner_smul_right]
    have h2 : ⟪p₂, X j₁⟫_ℝ = r * b j₂ := by
      rw [← hp₂_eq, ← hr_eq, real_inner_smul_right]
    have hlt1 : b j₂ < ⟪p₁, X j₂⟫_ℝ := hp₁_gt j₂ (Ne.symm hne_idx)
    have hlt2 : b j₁ < ⟪p₂, X j₁⟫_ℝ := hp₂_gt j₁ hne_idx
    nlinarith
  · intro σ hσ
    exact (hrep_cone_eq_hull_and_isSimplicial hP_hull hP_eq hStrict hTight hVert hσ).2.1
  · intro j
    obtain ⟨x₀, hx₀⟩ := hStrict
    have hx₀P : x₀ ∈ P := by
      rw [hP_eq]
      intro k
      exact (hx₀ k).le
    obtain ⟨p, hpP, hpj, hp_gt⟩ := hTight j
    let F : Set (EuclideanSpace ℝ (Fin n)) := Convex.supportFaceSet P (-X j)
    have hF_face : Convex.IsFace P F := Convex.isFace_supportFaceSet P (-X j)
    have hpF : p ∈ F := by
      rw [Convex.mem_supportFaceSet_iff]
      refine ⟨hpP, fun y hyP ↦ ?_⟩
      rw [inner_neg_right, inner_neg_right, neg_le_neg_iff, hpj]
      rw [hP_eq] at hyP
      exact hyP j
    have hF_eq : inwardNormalPointedCone P F hF_face.subset =
        PointedCone.hull ℝ ({X j} : Set (EuclideanSpace ℝ (Fin n))) := by
      refine le_antisymm ?_ ?_
      · intro u hu
        rw [mem_inwardNormalPointedCone_iff_forall] at hu
        have horth : ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, X j⟫_ℝ = 0 → ⟪w, u⟫_ℝ = 0 := by
          intro w hw
          have hS : ∀ k ∈ Finset.univ.erase j, b k < ⟪p, X k⟫_ℝ := fun k hk ↦
            hp_gt k (Finset.ne_of_mem_erase hk)
          obtain ⟨t₁, ht₁_pos, ht₁⟩ :=
            exists_pos_step_preserving_strict (w := w) (Finset.univ.erase j) hS
          obtain ⟨t₂, ht₂_pos, ht₂⟩ :=
            exists_pos_step_preserving_strict (w := -w) (Finset.univ.erase j) hS
          have hmem1 : p + t₁ • w ∈ P := by
            rw [hP_eq]
            intro k
            by_cases hkj : k = j
            · subst hkj
              rw [inner_add_left, real_inner_smul_left, hpj, hw, mul_zero, add_zero]
            · exact ht₁ k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
          have hmem2 : p + t₂ • (-w) ∈ P := by
            rw [hP_eq]
            intro k
            by_cases hkj : k = j
            · subst hkj
              rw [inner_add_left, real_inner_smul_left, inner_neg_left, hpj, hw, neg_zero,
                mul_zero, add_zero]
            · exact ht₂ k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
          have hle1 := hu p hpF (p + t₁ • w) hmem1
          have hle2 := hu p hpF (p + t₂ • (-w)) hmem2
          rw [inner_add_left, real_inner_smul_left] at hle1
          rw [inner_add_left, real_inner_smul_left, inner_neg_left] at hle2
          nlinarith
        have hu_mem_span : u ∈ Submodule.span ℝ ({X j} : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ ({X j} : Set _))]
          rw [Submodule.mem_orthogonal]
          intro w hw
          have hwX : ⟪w, X j⟫_ℝ = 0 := by
            rw [Submodule.mem_orthogonal] at hw
            have h := hw (X j) (Submodule.subset_span rfl)
            rwa [real_inner_comm] at h
          exact horth w hwX
        rw [Submodule.mem_span_singleton] at hu_mem_span
        obtain ⟨c, rfl⟩ := hu_mem_span
        have hc_nn : 0 ≤ c := by
          have hle := hu p hpF x₀ hx₀P
          rw [real_inner_smul_right, real_inner_smul_right, hpj] at hle
          have hpos : 0 < ⟪x₀, X j⟫_ℝ - b j := sub_pos.mpr (hx₀ j)
          nlinarith
        rw [PointedCone.mem_hull_singleton]
        exact ⟨c, hc_nn, rfl⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
          mem_inwardNormalPointedCone_iff_forall]
        intro x hxF y hyP
        have hxj : ⟪x, X j⟫_ℝ = b j := by
          have h1 := (Convex.mem_supportFaceSet_iff.mp hxF).2 p hpP
          rw [inner_neg_right, inner_neg_right, neg_le_neg_iff, hpj] at h1
          have h2 : b j ≤ ⟪x, X j⟫_ℝ := by
            have hxP : x ∈ P := (Convex.mem_supportFaceSet_iff.mp hxF).1
            rw [hP_eq] at hxP
            exact hxP j
          exact le_antisymm h1 h2
        rw [hxj]
        rw [hP_eq] at hyP
        exact hyP j
    rw [← hF_eq]
    exact mem_inwardNormalFan_cones.mpr ⟨F, hF_face, ⟨p, hpF⟩, rfl⟩

/-- The maximal cones of the inward normal fan of a simple H/V-represented polytope are precisely
the inward normal cones at the vertices `V i`. -/
theorem mem_maximalCones_inwardNormalFan_iff_hrep {n m d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} {V : Fin m → EuclideanSpace ℝ (Fin n)}
    {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} :
    σ ∈ maximalCones (inwardNormalFan (isPolytope_of_eq_convexHull_range hP_hull)
      (interior_nonempty_of_strict_ineq hP_eq hStrict)) ↔
      ∃ i : Fin m, σ = inwardNormalPointedCone P {V i}
        (Set.singleton_subset_iff.mpr (hP_hull ▸ subset_convexHull ℝ (Set.range V) ⟨i, rfl⟩)) := by
  have hP := isPolytope_of_eq_convexHull_range hP_hull
  have hInt := interior_nonempty_of_strict_ineq hP_eq hStrict
  have hSimp := inwardNormalFan_isSimplicial_of_hrep hP_hull hP_eq hStrict hTight hVert
  have hRay := inwardNormalFan_hasRayGenerators_of_hrep hP_hull hP_eq hStrict hTight hVert
  constructor
  · intro hσ
    rw [mem_maximalCones_iff_card_activeRays hSimp hRay, finrank_euclideanSpace_fin] at hσ
    obtain ⟨⟨i, hVi, hle⟩, hσ_hull, _⟩ :=
      hrep_cone_eq_hull_and_isSimplicial hP_hull hP_eq hStrict hTight hVert hσ.1
    have hsub : activeRays X σ ⊆ activeRays X (inwardNormalPointedCone P {V i} hVi) := by
      intro k hk
      rw [mem_activeRays_iff] at hk ⊢
      exact hle hk
    have hcard_eq : (activeRays X σ).card =
        (activeRays X (inwardNormalPointedCone P {V i} hVi)).card := by
      rw [hσ.2, activeRays_inwardNormalPointedCone_vertex hP_eq hTight hVi, (hVert i).1]
    have hact_eq : activeRays X σ = activeRays X (inwardNormalPointedCone P {V i} hVi) :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    refine ⟨i, ?_⟩
    rw [hσ_hull, inwardNormalPointedCone_singleton_eq_hull hP_eq _ (hVert i)]
    congr 1
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k ∈ activeRays X (inwardNormalPointedCone P {V i} hVi) :=
        hact_eq ▸ mem_activeRays_iff.mpr hk
      rw [activeRays_inwardNormalPointedCone_vertex hP_eq hTight hVi] at hk'
      exact ⟨k, hk', rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' : k ∈ activeRays X σ := by
        rw [hact_eq, activeRays_inwardNormalPointedCone_vertex hP_eq hTight hVi]
        exact hk
      exact ⟨k, mem_activeRays_iff.mp hk', rfl⟩
  · rintro ⟨i, rfl⟩
    have hVi_mem : V i ∈ P := hP_hull ▸ subset_convexHull ℝ (Set.range V) ⟨i, rfl⟩
    have hVi_face : Convex.IsFace P {V i} := isFace_singleton_of_hrep hP_eq hVi_mem (hVert i)
    rw [mem_maximalCones_iff_card_activeRays hSimp hRay, finrank_euclideanSpace_fin]
    refine ⟨mem_inwardNormalFan_cones.mpr ⟨{V i}, hVi_face, Set.singleton_nonempty _, rfl⟩, ?_⟩
    rw [activeRays_inwardNormalPointedCone_vertex hP_eq hTight]
    exact (hVert i).1

/-- Convenience constructor building a `FundamentalTriple n d` directly from a simple
H/V-represented polytope and a quasilattice `Q` containing its inward facet normals `X`. -/
noncomputable def fundamentalTripleOfHRep {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hQ : IsQuasilattice Q) (hXQ : ∀ j : Fin d, X j ∈ Q) :
    FundamentalTriple n d where
  fan := inwardNormalFan (isPolytope_of_eq_convexHull_range hP_hull)
    (interior_nonempty_of_strict_ineq hP_eq hStrict)
  isSimplicial := inwardNormalFan_isSimplicial_of_hrep hP_hull hP_eq hStrict hTight hVert
  hasConvexFullSupport := hasConvexFullSupport_inwardNormalFan
    (isPolytope_of_eq_convexHull_range hP_hull) (interior_nonempty_of_strict_ineq hP_eq hStrict)
  quasilattice := Q
  isQuasilattice := hQ
  rays := X
  hasRayGenerators := inwardNormalFan_hasRayGenerators_of_hrep hP_hull hP_eq hStrict hTight hVert
  rays_mem_quasilattice := hXQ

/-- The fan of `fundamentalTripleOfHRep` is the inward normal fan of `P`. -/
@[simp]
theorem fundamentalTripleOfHRep_fan {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hQ : IsQuasilattice Q) (hXQ : ∀ j : Fin d, X j ∈ Q) :
    (fundamentalTripleOfHRep hP_hull hP_eq hStrict hTight hVert Q hQ hXQ).fan =
      inwardNormalFan (isPolytope_of_eq_convexHull_range hP_hull)
        (interior_nonempty_of_strict_ineq hP_eq hStrict) := by rfl

/-- The quasilattice of `fundamentalTripleOfHRep` is `Q`. -/
@[simp]
theorem fundamentalTripleOfHRep_quasilattice {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hQ : IsQuasilattice Q) (hXQ : ∀ j : Fin d, X j ∈ Q) :
    (fundamentalTripleOfHRep hP_hull hP_eq hStrict hTight hVert Q hQ hXQ).quasilattice = Q := by rfl

/-- The ray generators of `fundamentalTripleOfHRep` are `X`. -/
@[simp]
theorem fundamentalTripleOfHRep_rays {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hQ : IsQuasilattice Q) (hXQ : ∀ j : Fin d, X j ∈ Q) :
    (fundamentalTripleOfHRep hP_hull hP_eq hStrict hTight hVert Q hQ hXQ).rays = X := by rfl

/-- The index set of the vertex cone at `V i` in `fundamentalTripleOfHRep` is the set of tight
facet indices at `V i`. -/
theorem fundamentalTripleOfHRep_indexSet_vertex {n m d : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {V : Fin m → EuclideanSpace ℝ (Fin n)} {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hQ : IsQuasilattice Q) (hXQ : ∀ j : Fin d, X j ∈ Q)
    (i : Fin m) (hVi : {V i} ⊆ P) :
    (fundamentalTripleOfHRep hP_hull hP_eq hStrict hTight hVert Q hQ hXQ).indexSet
        (inwardNormalPointedCone P {V i} hVi) =
      Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j) := by
  rw [FundamentalTriple.indexSet_def, fundamentalTripleOfHRep_rays]
  exact activeRays_inwardNormalPointedCone_vertex hP_eq hTight hVi

/-- The maximal cones of `fundamentalTripleOfHRep` are precisely the inward normal cones at the
vertices `V i`. -/
theorem fundamentalTripleOfHRep_mem_maximalCones_iff {n m d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} {V : Fin m → EuclideanSpace ℝ (Fin n)}
    {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hQ : IsQuasilattice Q) (hXQ : ∀ j : Fin d, X j ∈ Q)
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} :
    σ ∈ maximalCones
        (fundamentalTripleOfHRep hP_hull hP_eq hStrict hTight hVert Q hQ hXQ).fan ↔
      ∃ i : Fin m, σ = inwardNormalPointedCone P {V i}
        (Set.singleton_subset_iff.mpr (hP_hull ▸ subset_convexHull ℝ (Set.range V) ⟨i, rfl⟩)) :=
  mem_maximalCones_inwardNormalFan_iff_hrep hP_hull hP_eq hStrict hTight hVert

/-- The polytope underlying `fundamentalTripleOfHRep` is quasirational with respect to `Q`. -/
theorem fundamentalTripleOfHRep_isQuasirationalPolytope {n m d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} {V : Fin m → EuclideanSpace ℝ (Fin n)}
    {X : Fin d → EuclideanSpace ℝ (Fin n)} {b : Fin d → ℝ}
    (hP_hull : P = convexHull ℝ (Set.range V))
    (hP_eq : P = {x | ∀ j : Fin d, b j ≤ ⟪x, X j⟫_ℝ})
    (hStrict : ∃ x₀, ∀ j : Fin d, b j < ⟪x₀, X j⟫_ℝ)
    (hTight : ∀ j : Fin d, ∃ p ∈ P, ⟪p, X j⟫_ℝ = b j ∧ ∀ k ≠ j, b k < ⟪p, X k⟫_ℝ)
    (hVert : ∀ i : Fin m,
      let I := Finset.univ.filter (fun j : Fin d ↦ ⟪V i, X j⟫_ℝ = b j)
      I.card = n ∧ LinearIndependent ℝ (fun j : I ↦ X j.1))
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hQ : IsQuasilattice Q) (hXQ : ∀ j : Fin d, X j ∈ Q) :
    IsQuasirationalPolytope (isPolytope_of_eq_convexHull_range hP_hull)
      (interior_nonempty_of_strict_ineq hP_eq hStrict) Q := by
  rw [isQuasirationalPolytope_iff]
  exact (fundamentalTripleOfHRep hP_hull hP_eq hStrict hTight hVert Q hQ hXQ).isQuasirationalFan

end HRepBuilder

end Papers.arxiv_2212_11104
