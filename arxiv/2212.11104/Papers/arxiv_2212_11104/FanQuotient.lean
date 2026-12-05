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

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2212_11104.FundamentalTriple

import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Open Sets, Ray Linear Maps, Lie Algebras, and Torus Kernels

Section 2.2 linear-algebraic and open-set setup for complex toric quasifolds in Battaglia–Prato
(`arXiv:2212.11104`):

- **Open sets `U_σ` and `U_Σ`** (`openConeSet`, `openFanSet`) and the disjoint-union
  stratification of `U_σ` over subsets `J ⊆ I_σ`.
- **Ray linear maps, restricted isomorphisms, and Lie algebras** (`rayLinearMap`,
  `rayLinearMapComplex`, `piRestricted`, `piRestrictedComplex`, `realLieAlg`, `complexLieAlg`)
  together with `finrank = d - n`.
- **Quasitorus homomorphisms and kernels** (`piRealHom`, `piComplexHom`, `realKernel`,
  `complexKernel`) with explicit descriptions `N = {exp(X) | π(X) ∈ Q}`,
  `N_ℂ = {exp(Z) | π_ℂ(Z) ∈ Q}`, and the isomorphism `(ℂ*)^d / N_ℂ ≃* ℂ^n / Q`.

## Main declarations

- `Papers.arxiv_2212_11104.FundamentalTriple.openConeSet`, `openFanSet`,
  `openConeSet_eq_biUnion`, `mem_openFanSet_iff_exists_cone`.
- `Papers.arxiv_2212_11104.FundamentalTriple.rayLinearMap`, `rayLinearMapComplex`,
  `piRestricted`, `piRestrictedComplex`, `realLieAlg`, `complexLieAlg`, `finrank_realLieAlg`,
  `finrank_complexLieAlg`.
- `Papers.arxiv_2212_11104.FundamentalTriple.piRealHom`, `piComplexHom`, `realKernel`,
  `complexKernel`, `mem_realKernel_iff`, `mem_complexKernel_iff`, `complexTorusQuotientEquiv`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 2.2 (lines 458–500) and Section 2.4 (lines 536–548).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan

private theorem unit_coe_apply_ne_zero {ι : Type*} (u : (ι → ℂ)ˣ) (j : ι) :
    (u : ι → ℂ) j ≠ 0 :=
  left_ne_zero_of_mul_eq_one (congrFun u.val_inv j)

private theorem torusExp_ofReal {ι : Type*} (x : ι → ℝ) :
    torusExp (fun j ↦ (x j : ℂ)) = realTorusExp x := by
  ext j; simp

private noncomputable def extendByZero {d : ℕ} {α : Type*} [Zero α] (I : Finset (Fin d))
    (x : I → α) : Fin d → α := by
  classical
  exact fun j ↦ if h : j ∈ I then x ⟨j, h⟩ else 0

private theorem extendByZero_of_mem {d : ℕ} {α : Type*} [Zero α] {I : Finset (Fin d)}
    (x : I → α) {j : Fin d} (hj : j ∈ I) : extendByZero I x j = x ⟨j, hj⟩ := by
  classical
  simp only [extendByZero, hj, ↓reduceDIte]

private theorem extendByZero_of_notMem {d : ℕ} {α : Type*} [Zero α] {I : Finset (Fin d)}
    (x : I → α) {j : Fin d} (hj : j ∉ I) : extendByZero I x j = 0 := by
  classical
  simp only [extendByZero, hj, ↓reduceDIte]

namespace FundamentalTriple

variable {n d : ℕ} (T : FundamentalTriple n d)

/-! ### 1. Open Sets `U_σ` and `U_Σ` -/

section OpenSets

/-- The open subset `U_σ = {z ∈ ℂ^d | z_j ≠ 0 for all j ∉ I_σ}` attached to a cone `σ`. -/
def openConeSet (σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) : Set (Fin d → ℂ) :=
  {z | ∀ j, j ∉ T.indexSet σ → z j ≠ 0}

/-- Definitional unfolding of `FundamentalTriple.openConeSet`. -/
theorem openConeSet_def (σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    T.openConeSet σ = {z | ∀ j, j ∉ T.indexSet σ → z j ≠ 0} := by rfl

/-- Membership in `T.openConeSet σ`. -/
@[simp]
theorem mem_openConeSet_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} {z : Fin d → ℂ} :
    z ∈ T.openConeSet σ ↔ ∀ j, j ∉ T.indexSet σ → z j ≠ 0 := by rfl

/-- Every cone open set `U_σ ⊆ ℂ^d` is open. -/
theorem isOpen_openConeSet (σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    IsOpen (T.openConeSet σ) := by
  have heq : T.openConeSet σ = ⋂ j ∈ (T.indexSet σ)ᶜ, {z : Fin d → ℂ | z j ≠ 0} := by
    ext z; simp
  rw [heq]
  exact isOpen_biInter_finset fun j _ ↦ isOpen_compl_singleton.preimage (continuous_apply j)

/-- Disjoint-union decomposition of `U_σ` by zero-coordinate sets `J ⊆ I_σ`. -/
theorem openConeSet_eq_biUnion (σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    T.openConeSet σ =
      ⋃ J ∈ (T.indexSet σ).powerset, {z : Fin d → ℂ | ∀ j, z j = 0 ↔ j ∈ J} := by
  classical
  ext z
  simp only [mem_openConeSet_iff, Set.mem_iUnion, Finset.mem_powerset, Set.mem_ofPred_eq]
  constructor
  · intro hz
    refine ⟨Finset.univ.filter (fun j ↦ z j = 0), fun j hj ↦ ?_, fun j ↦ by simp⟩
    rw [Finset.mem_filter] at hj
    by_contra hnot
    exact hz j hnot hj.2
  · rintro ⟨J, hJ, hzJ⟩ j hj hz0
    exact hj (hJ ((hzJ j).mp hz0))

/-- The strata `{z ∈ ℂ^d | z_j = 0 ↔ j ∈ J}` for distinct subsets `J ⊆ I_σ` are pairwise
disjoint. -/
theorem pairwiseDisjoint_zeroSet (σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    Set.PairwiseDisjoint (↑(T.indexSet σ).powerset : Set (Finset (Fin d)))
      (fun J ↦ {z : Fin d → ℂ | ∀ j, z j = 0 ↔ j ∈ J}) := by
  intro J₁ _ J₂ _ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
  ext j
  exact (hz₁ j).symm.trans (hz₂ j)

/-- Multiplying by a unit in `(ℂ*)^d` preserves `U_σ`. -/
theorem unit_smul_mem_openConeSet_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    {u : (Fin d → ℂ)ˣ} {z : Fin d → ℂ} :
    (u : Fin d → ℂ) * z ∈ T.openConeSet σ ↔ z ∈ T.openConeSet σ := by
  simp only [mem_openConeSet_iff, Pi.mul_apply]
  exact forall₂_congr fun j _ ↦
    ⟨fun h hz ↦ h (by simp [hz]), fun h ↦ mul_ne_zero (unit_coe_apply_ne_zero u j) h⟩

/-- The open subset `U_Σ = ⋃_{σ maximal} U_σ` of `ℂ^d`. -/
def openFanSet : Set (Fin d → ℂ) :=
  ⋃ σ ∈ maximalCones T.fan, T.openConeSet σ

/-- Definitional unfolding of `FundamentalTriple.openFanSet`. -/
theorem openFanSet_def :
    T.openFanSet = ⋃ σ ∈ maximalCones T.fan, T.openConeSet σ := by rfl

/-- Membership in `T.openFanSet`. -/
@[simp]
theorem mem_openFanSet_iff {z : Fin d → ℂ} :
    z ∈ T.openFanSet ↔ ∃ σ ∈ maximalCones T.fan, z ∈ T.openConeSet σ := by
  simp [openFanSet_def]

/-- For every maximal cone `σ`, `U_σ ⊆ U_Σ`. -/
theorem openConeSet_subset_openFanSet {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    T.openConeSet σ ⊆ T.openFanSet := fun _ hz ↦ T.mem_openFanSet_iff.mpr ⟨σ, hσ, hz⟩

/-- The fan open set `U_Σ ⊆ ℂ^d` is open. -/
theorem isOpen_openFanSet : IsOpen T.openFanSet :=
  isOpen_biUnion fun σ _ ↦ T.isOpen_openConeSet σ

/-- Multiplying by a unit in `(ℂ*)^d` preserves `U_Σ`. -/
theorem unit_smul_mem_openFanSet_iff {u : (Fin d → ℂ)ˣ} {z : Fin d → ℂ} :
    (u : Fin d → ℂ) * z ∈ T.openFanSet ↔ z ∈ T.openFanSet := by
  simp only [mem_openFanSet_iff, T.unit_smul_mem_openConeSet_iff]

/-- Every point with all coordinates nonzero belongs to `U_Σ`. -/
theorem mem_openFanSet_of_forall_ne_zero {z : Fin d → ℂ} (hz : ∀ j, z j ≠ 0) :
    z ∈ T.openFanSet := by
  obtain ⟨σ, hσ⟩ := T.exists_maximalCone
  exact T.openConeSet_subset_openFanSet hσ fun j _ ↦ hz j

/-- The active index map `τ ↦ I_τ` is injective on `T.fan.cones`. -/
theorem indexSet_injOn_cones : Set.InjOn T.indexSet T.fan.cones := by
  intro τ₁ hτ₁ τ₂ hτ₂ heq
  have hset : {j : Fin d | T.rays j ∈ τ₁} = {j : Fin d | T.rays j ∈ τ₂} := by
    ext j
    simp only [Set.mem_ofPred_eq, ← T.mem_indexSet_iff, heq]
  rw [T.hasRayGenerators.cone_eq_hull hτ₁, T.hasRayGenerators.cone_eq_hull hτ₂, hset]

/-- The zero cone `⊥` belongs to `T.fan.cones`. -/
theorem bot_mem_cones : (⊥ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) ∈ T.fan.cones := by
  obtain ⟨σ, hσ⟩ := T.exists_maximalCone
  have hσc := (mem_maximalCones_iff.mp hσ).1
  have hface :=
    ((faceEquivPowersetActiveRays T.isSimplicial T.hasRayGenerators hσc).symm
      ⟨∅, Finset.empty_subset _⟩).2
  rw [faceEquivPowersetActiveRays_bot] at hface
  exact T.fan.mem_of_isFaceOf hσc hface

/-- The active index set of the zero cone `⊥` is empty. -/
@[simp]
theorem indexSet_bot : T.indexSet ⊥ = ∅ := by
  ext j
  simp only [mem_indexSet_iff, Finset.notMem_empty, iff_false]
  exact fun h ↦ T.hasRayGenerators.ne_zero j h

/-- A vector `z ∈ ℂ^d` lies in `U_Σ` iff its zero-coordinate set is `I_τ` for some `τ ∈ Σ`. -/
theorem mem_openFanSet_iff_exists_cone {z : Fin d → ℂ} :
    z ∈ T.openFanSet ↔ ∃ τ ∈ T.fan.cones, ∀ j, z j = 0 ↔ j ∈ T.indexSet τ := by
  classical
  constructor
  · intro hz
    obtain ⟨σ, hσ, hzσ⟩ := T.mem_openFanSet_iff.mp hz
    have hσc := (mem_maximalCones_iff.mp hσ).1
    let J : Finset (Fin d) := Finset.univ.filter (fun j ↦ z j = 0)
    have hJ : J ⊆ activeRays T.rays σ := by
      rw [← T.indexSet_def σ]
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hnot
      exact hzσ j hnot hj.2
    let τ := PointedCone.hull ℝ (T.rays '' (J : Set (Fin d)))
    have hface : τ.IsFaceOf σ := hull_subset_isFaceOf T.isSimplicial T.hasRayGenerators hσc hJ
    refine ⟨τ, T.fan.mem_of_isFaceOf hσc hface, fun j ↦ ?_⟩
    have hidx : T.indexSet τ = J := by
      rw [T.indexSet_def τ]
      exact activeRays_hull_eq T.isSimplicial T.hasRayGenerators hσc hJ
    rw [hidx]; simp [J]
  · rintro ⟨τ, hτ, hzτ⟩
    obtain ⟨σ, hσ, hle⟩ := T.exists_le_maximalCone hτ
    refine T.openConeSet_subset_openFanSet hσ fun j hj hz0 ↦ hj ?_
    exact T.mem_indexSet_iff.mpr (hle (T.mem_indexSet_iff.mp ((hzτ j).mp hz0)))

end OpenSets

/-! ### 2. Ray Linear Maps, Restricted Isomorphisms, and Lie Algebras -/

section LinearMapsAndLieAlgebras

/-- The real linear map `π : ℝ^d → ℝ^n` sending `e_j ↦ X_j`. -/
noncomputable def rayLinearMap : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := ∑ j : Fin d, x j • T.rays j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Evaluation of `T.rayLinearMap`. -/
@[simp]
theorem rayLinearMap_apply (x : Fin d → ℝ) :
    T.rayLinearMap x = ∑ j : Fin d, x j • T.rays j := by rfl

/-- Evaluation of `T.rayLinearMap` on a single-coordinate vector. -/
theorem rayLinearMap_single (j : Fin d) (r : ℝ) :
    T.rayLinearMap (Pi.single j r) = r • T.rays j := by
  rw [rayLinearMap_apply, Fintype.sum_eq_single j]
  · simp
  · intro k hk; simp [Pi.single_eq_of_ne hk]

/-- The complexified linear map `π_ℂ : ℂ^d → ℂ^n` sending `e_j ↦ X_j`. -/
noncomputable def rayLinearMapComplex : (Fin d → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun z := ∑ j : Fin d, z j • ofRealVec (T.rays j)
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Evaluation of `T.rayLinearMapComplex`. -/
@[simp]
theorem rayLinearMapComplex_apply (z : Fin d → ℂ) :
    T.rayLinearMapComplex z = ∑ j : Fin d, z j • ofRealVec (T.rays j) := by rfl

/-- Evaluation of `T.rayLinearMapComplex` on a single-coordinate vector. -/
theorem rayLinearMapComplex_single (j : Fin d) (c : ℂ) :
    T.rayLinearMapComplex (Pi.single j c) = c • ofRealVec (T.rays j) := by
  rw [rayLinearMapComplex_apply, Fintype.sum_eq_single j]
  · simp
  · intro k hk; simp [Pi.single_eq_of_ne hk]

/-- Compatibility of `rayLinearMapComplex` and `rayLinearMap` under real-vector inclusion. -/
theorem rayLinearMapComplex_ofReal (x : Fin d → ℝ) :
    T.rayLinearMapComplex (fun j ↦ (x j : ℂ)) = ofRealVec (T.rayLinearMap x) := by
  rw [rayLinearMapComplex_apply, rayLinearMap_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]; ext i; simp [Complex.real_smul]

private theorem rayLinearMapComplex_decomp (z : Fin d → ℂ) :
    T.rayLinearMapComplex z =
      ofRealVec (T.rayLinearMap (fun j ↦ (z j).re)) +
        Complex.I • ofRealVec (T.rayLinearMap (fun j ↦ (z j).im)) := by
  have hz : z = (fun j ↦ ((z j).re : ℂ)) + Complex.I • (fun j ↦ ((z j).im : ℂ)) :=
    funext fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]
      exact (Complex.re_add_im (z j)).symm
  conv_lhs => rw [hz]
  rw [map_add, map_smul, T.rayLinearMapComplex_ofReal, T.rayLinearMapComplex_ofReal]

/-- Real part of `T.rayLinearMapComplex z`. -/
theorem re_rayLinearMapComplex (z : Fin d → ℂ) (i : Fin n) :
    (T.rayLinearMapComplex z i).re = T.rayLinearMap (fun j ↦ (z j).re) i := by
  rw [T.rayLinearMapComplex_decomp z]; simp

/-- Imaginary part of `T.rayLinearMapComplex z`. -/
theorem im_rayLinearMapComplex (z : Fin d → ℂ) (i : Fin n) :
    (T.rayLinearMapComplex z i).im = T.rayLinearMap (fun j ↦ (z j).im) i := by
  rw [T.rayLinearMapComplex_decomp z]; simp

/-- For a maximal cone `σ`, the restricted linear isomorphism `π_σ : ℝ^{I_σ} ≃ₗ[ℝ] ℝ^n`. -/
noncomputable def piRestricted {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    (T.indexSet σ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (T.basisOfMaximalCone hσ).equivFun.symm

/-- Evaluation of `T.piRestricted hσ`. -/
@[simp]
theorem piRestricted_apply {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (x : T.indexSet σ → ℝ) :
    T.piRestricted hσ x = ∑ i : T.indexSet σ, x i • T.rays i.1 := by
  simp [piRestricted, Module.Basis.equivFun_symm_apply]

/-- Evaluating `T.rayLinearMap` on a vector supported on `I_σ` agrees with `T.piRestricted hσ`. -/
theorem rayLinearMap_eq_piRestricted {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) {x : Fin d → ℝ} (hx : ∀ j, j ∉ T.indexSet σ → x j = 0) :
    T.rayLinearMap x = T.piRestricted hσ (fun i ↦ x i.1) := by
  rw [rayLinearMap_apply, piRestricted_apply]
  have hsum : ∑ j : Fin d, x j • T.rays j = ∑ j ∈ T.indexSet σ, x j • T.rays j := by
    symm; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hx j hj]
  rw [hsum, ← Finset.sum_coe_sort (T.indexSet σ)]

/-- For a maximal cone `σ`, the restricted complex linear isomorphism
`(π_σ)_ℂ : ℂ^{I_σ} ≃ₗ[ℂ] ℂ^n`. -/
noncomputable def piRestrictedComplex {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    (T.indexSet σ → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun z := ∑ i : T.indexSet σ, z i • ofRealVec (T.rays i.1)
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
  invFun w i :=
    ((T.piRestricted hσ).symm (WithLp.toLp 2 fun k ↦ (w k).re) i : ℂ) +
      Complex.I * ((T.piRestricted hσ).symm (WithLp.toLp 2 fun k ↦ (w k).im) i : ℂ)
  left_inv z := by
    have hsum_eq : ∀ k : Fin n,
        ∑ i : T.indexSet σ, (z i • ofRealVec (T.rays i.1)) k =
          T.rayLinearMapComplex (extendByZero (T.indexSet σ) z) k := fun k ↦ by
      rw [rayLinearMapComplex_apply, Finset.sum_apply]
      have hs : ∑ j : Fin d, (extendByZero (T.indexSet σ) z j • ofRealVec (T.rays j)) k =
          ∑ j ∈ T.indexSet σ, (extendByZero (T.indexSet σ) z j • ofRealVec (T.rays j)) k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp [extendByZero_of_notMem z hj]
      rw [hs, ← Finset.sum_coe_sort (T.indexSet σ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [extendByZero_of_mem z i.2]
    have hre : (WithLp.toLp 2 fun k ↦ (∑ i : T.indexSet σ, z i • ofRealVec (T.rays i.1) k).re) =
        T.piRestricted hσ (fun i ↦ (z i).re) := by
      have hval := T.re_rayLinearMapComplex (extendByZero (T.indexSet σ) z)
      have h2 : T.rayLinearMap (fun j ↦ (extendByZero (T.indexSet σ) z j).re) =
          T.piRestricted hσ (fun i ↦ (z i).re) := by
        rw [T.rayLinearMap_eq_piRestricted hσ (fun j hj ↦ by simp [extendByZero_of_notMem z hj])]
        congr 1; ext i; simp [extendByZero_of_mem z i.2]
      ext k
      change (∑ i : T.indexSet σ, (z i • ofRealVec (T.rays i.1)) k).re = _
      rw [hsum_eq k, hval k, h2]
    have him : (WithLp.toLp 2 fun k ↦ (∑ i : T.indexSet σ, z i • ofRealVec (T.rays i.1) k).im) =
        T.piRestricted hσ (fun i ↦ (z i).im) := by
      have hval := T.im_rayLinearMapComplex (extendByZero (T.indexSet σ) z)
      have h2 : T.rayLinearMap (fun j ↦ (extendByZero (T.indexSet σ) z j).im) =
          T.piRestricted hσ (fun i ↦ (z i).im) := by
        rw [T.rayLinearMap_eq_piRestricted hσ (fun j hj ↦ by simp [extendByZero_of_notMem z hj])]
        congr 1; ext i; simp [extendByZero_of_mem z i.2]
      ext k
      change (∑ i : T.indexSet σ, (z i • ofRealVec (T.rays i.1)) k).im = _
      rw [hsum_eq k, hval k, h2]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hre him ⊢
    rw [hre, him, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, mul_comm Complex.I]
    exact Complex.re_add_im (z i)
  right_inv w := by
    let xr := (T.piRestricted hσ).symm (WithLp.toLp 2 fun k ↦ (w k).re)
    let xi := (T.piRestricted hσ).symm (WithLp.toLp 2 fun k ↦ (w k).im)
    have hofReal : ∀ x : T.indexSet σ → ℝ,
        (∑ i : T.indexSet σ, (x i : ℂ) • ofRealVec (T.rays i.1)) =
          ofRealVec (T.piRestricted hσ x) := fun x ↦ by
      rw [piRestricted_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]; ext k; simp [Complex.real_smul]
    have hsum : (∑ i : T.indexSet σ,
        ((xr i : ℂ) + Complex.I * (xi i : ℂ)) • ofRealVec (T.rays i.1)) =
        ofRealVec (T.piRestricted hσ xr) + Complex.I • ofRealVec (T.piRestricted hσ xi) := by
      simp_rw [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hofReal]
    ext k
    change (∑ i : T.indexSet σ,
      ((xr i : ℂ) + Complex.I * (xi i : ℂ)) • ofRealVec (T.rays i.1)) k = w k
    rw [hsum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, ofRealVec_apply, ofRealVec_apply, mul_comm Complex.I]
    exact Complex.re_add_im (w k)

/-- Evaluation of `T.piRestrictedComplex hσ`. -/
@[simp]
theorem piRestrictedComplex_apply {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (z : T.indexSet σ → ℂ) :
    T.piRestrictedComplex hσ z = ∑ i : T.indexSet σ, z i • ofRealVec (T.rays i.1) := by rfl

/-- Compatibility of `T.piRestrictedComplex hσ` with real vectors. -/
theorem piRestrictedComplex_ofReal {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (x : T.indexSet σ → ℝ) :
    T.piRestrictedComplex hσ (fun i ↦ (x i : ℂ)) = ofRealVec (T.piRestricted hσ x) := by
  rw [piRestrictedComplex_apply, piRestricted_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; ext k; simp [Complex.real_smul]

/-- The inverse `(π_σ)_ℂ⁻¹` sends real vectors to real vectors via `π_σ⁻¹`. -/
theorem piRestrictedComplex_symm_ofRealVec {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (v : EuclideanSpace ℝ (Fin n)) :
    (T.piRestrictedComplex hσ).symm (ofRealVec v) =
      fun i ↦ ((T.piRestricted hσ).symm v i : ℂ) := by
  apply (T.piRestrictedComplex hσ).injective
  rw [LinearEquiv.apply_symm_apply, piRestrictedComplex_ofReal, LinearEquiv.apply_symm_apply]

/-- Evaluating `T.rayLinearMapComplex` on a vector supported on `I_σ` agrees with
`T.piRestrictedComplex hσ`. -/
theorem rayLinearMapComplex_eq_piRestrictedComplex
    {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ maximalCones T.fan)
    {z : Fin d → ℂ} (hz : ∀ j, j ∉ T.indexSet σ → z j = 0) :
    T.rayLinearMapComplex z = T.piRestrictedComplex hσ (fun i ↦ z i.1) := by
  rw [rayLinearMapComplex_apply, piRestrictedComplex_apply]
  have hsum : ∑ j : Fin d, z j • ofRealVec (T.rays j) =
      ∑ j ∈ T.indexSet σ, z j • ofRealVec (T.rays j) := by
    symm; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hz j hj]
  rw [hsum, ← Finset.sum_coe_sort (T.indexSet σ)]

/-- The real ray linear map `π : ℝ^d → ℝ^n` is surjective. -/
theorem rayLinearMap_surjective : Function.Surjective T.rayLinearMap := by
  obtain ⟨σ, hσ⟩ := T.exists_maximalCone
  intro v
  refine ⟨extendByZero (T.indexSet σ) ((T.piRestricted hσ).symm v), ?_⟩
  rw [T.rayLinearMap_eq_piRestricted hσ (fun _ hj ↦ extendByZero_of_notMem _ hj)]
  have heq : (fun i : T.indexSet σ ↦ extendByZero (T.indexSet σ) ((T.piRestricted hσ).symm v) i.1) =
      (T.piRestricted hσ).symm v := funext fun i ↦ extendByZero_of_mem _ i.2
  rw [heq, LinearEquiv.apply_symm_apply]

/-- The complex ray linear map `π_ℂ : ℂ^d → ℂ^n` is surjective. -/
theorem rayLinearMapComplex_surjective : Function.Surjective T.rayLinearMapComplex := by
  obtain ⟨σ, hσ⟩ := T.exists_maximalCone
  intro w
  refine ⟨extendByZero (T.indexSet σ) ((T.piRestrictedComplex hσ).symm w), ?_⟩
  rw [T.rayLinearMapComplex_eq_piRestrictedComplex hσ (fun _ hj ↦ extendByZero_of_notMem _ hj)]
  have heq : (fun i : T.indexSet σ ↦
      extendByZero (T.indexSet σ) ((T.piRestrictedComplex hσ).symm w) i.1) =
      (T.piRestrictedComplex hσ).symm w := funext fun i ↦ extendByZero_of_mem _ i.2
  rw [heq, LinearEquiv.apply_symm_apply]

/-- The real Lie algebra `𝔫 = ker π ⊆ ℝ^d`. -/
noncomputable def realLieAlg : Submodule ℝ (Fin d → ℝ) :=
  LinearMap.ker T.rayLinearMap

/-- Definitional unfolding of `FundamentalTriple.realLieAlg`. -/
theorem realLieAlg_def : T.realLieAlg = LinearMap.ker T.rayLinearMap := by rfl

/-- Membership in `T.realLieAlg`. -/
@[simp]
theorem mem_realLieAlg_iff {x : Fin d → ℝ} : x ∈ T.realLieAlg ↔ T.rayLinearMap x = 0 := by rfl

/-- The complex Lie algebra `𝔫_ℂ = ker π_ℂ ⊆ ℂ^d`. -/
noncomputable def complexLieAlg : Submodule ℂ (Fin d → ℂ) :=
  LinearMap.ker T.rayLinearMapComplex

/-- Definitional unfolding of `FundamentalTriple.complexLieAlg`. -/
theorem complexLieAlg_def : T.complexLieAlg = LinearMap.ker T.rayLinearMapComplex := by rfl

/-- Membership in `T.complexLieAlg`. -/
@[simp]
theorem mem_complexLieAlg_iff {z : Fin d → ℂ} :
    z ∈ T.complexLieAlg ↔ T.rayLinearMapComplex z = 0 := by rfl

/-- The real Lie algebra `𝔫 = ker π` has dimension `d - n`. -/
theorem finrank_realLieAlg : Module.finrank ℝ T.realLieAlg = d - n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker T.rayLinearMap
  have hrange : LinearMap.range T.rayLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr T.rayLinearMap_surjective
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hrn
  change Module.finrank ℝ (LinearMap.ker T.rayLinearMap) = d - n
  omega

/-- The complex Lie algebra `𝔫_ℂ = ker π_ℂ` has dimension `d - n`. -/
theorem finrank_complexLieAlg : Module.finrank ℂ T.complexLieAlg = d - n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker T.rayLinearMapComplex
  have hrange : LinearMap.range T.rayLinearMapComplex = ⊤ :=
    LinearMap.range_eq_top.mpr T.rayLinearMapComplex_surjective
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  change Module.finrank ℂ (LinearMap.ker T.rayLinearMapComplex) = d - n
  omega

end LinearMapsAndLieAlgebras

/-! ### 3. Quasitorus Homomorphisms `Π`, `Π_ℂ` and Kernels `N`, `N_ℂ` -/

section HomomorphismsAndKernels

/-- `π(ℤ^d) ⊆ Q`. -/
theorem rayLinearMap_mem_quasilattice_of_mem_realIntLattice {x : Fin d → ℝ}
    (hx : x ∈ realIntLattice (Fin d)) :
    T.rayLinearMap x ∈ T.quasilattice := by
  choose k hk using mem_realIntLattice_iff.mp hx
  rw [rayLinearMap_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [hk j, Int.cast_smul_eq_zsmul ℝ]
  exact Submodule.smul_mem _ (k j) (T.rays_mem_quasilattice j)

/-- `π_ℂ(ℤ^d) ⊆ Q ⊆ ℂ^n`. -/
theorem rayLinearMapComplex_mem_complexifyQuasilattice_of_mem_intLattice {z : Fin d → ℂ}
    (hz : z ∈ intLattice (Fin d)) :
    T.rayLinearMapComplex z ∈ complexifyQuasilattice T.quasilattice := by
  choose k hk using mem_intLattice_iff.mp hz
  refine mem_complexifyQuasilattice_iff.mpr ⟨T.rayLinearMap (fun j ↦ (k j : ℝ)),
    T.rayLinearMap_mem_quasilattice_of_mem_realIntLattice
      (mem_realIntLattice_iff.mpr fun j ↦ ⟨k j, rfl⟩), ?_⟩
  rw [← T.rayLinearMapComplex_ofReal]
  congr 1; ext j; simp [hk j]

/-- The induced group homomorphism `Π : (S¹)^d → ℝ^n / Q`. -/
noncomputable def piRealHom :
    unitTorusSubgroup (Fin d) →* Multiplicative (RealQuasitorus T.quasilattice) :=
  (AddMonoidHom.toMultiplicative
    (QuotientAddGroup.map (realIntLattice (Fin d)) T.quasilattice.toAddSubgroup
      T.rayLinearMap.toAddMonoidHom
      (fun _ hx ↦ T.rayLinearMap_mem_quasilattice_of_mem_realIntLattice hx))).comp
    (realExpQuotientEquiv (Fin d)).symm.toMonoidHom

/-- Evaluation of `T.piRealHom` on `realTorusExp x`. -/
@[simp]
theorem piRealHom_realTorusExp (x : Fin d → ℝ) :
    T.piRealHom ⟨realTorusExp x, realTorusExp_mem_unitTorusSubgroup x⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk (T.rayLinearMap x)) := by
  have hmk : realExpQuotientEquiv (Fin d) (Multiplicative.ofAdd (QuotientAddGroup.mk x)) =
      ⟨realTorusExp x, realTorusExp_mem_unitTorusSubgroup x⟩ :=
    Subtype.ext (realExpQuotientEquiv_mk x)
  rw [piRealHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← hmk, MulEquiv.symm_apply_apply]
  rfl

/-- `T.piRealHom` is surjective onto `ℝ^n / Q`. -/
theorem piRealHom_surjective : Function.Surjective T.piRealHom := by
  intro q
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd q)
  obtain ⟨x, rfl⟩ := T.rayLinearMap_surjective v
  refine ⟨⟨realTorusExp x, realTorusExp_mem_unitTorusSubgroup x⟩, ?_⟩
  rw [piRealHom_realTorusExp, hv]; rfl

/-- The induced group homomorphism `Π_ℂ : (ℂ*)^d → ℂ^n / Q`. -/
noncomputable def piComplexHom :
    (Fin d → ℂ)ˣ →* Multiplicative (ComplexQuasitorus T.quasilattice) :=
  (AddMonoidHom.toMultiplicative
    (QuotientAddGroup.map (intLattice (Fin d)) (complexifyQuasilattice T.quasilattice)
      T.rayLinearMapComplex.toAddMonoidHom
      (fun _ hz ↦ T.rayLinearMapComplex_mem_complexifyQuasilattice_of_mem_intLattice hz))).comp
    (expQuotientEquiv (Fin d)).symm.toMonoidHom

/-- Evaluation of `T.piComplexHom` on `torusExp z`. -/
@[simp]
theorem piComplexHom_torusExp (z : Fin d → ℂ) :
    T.piComplexHom (torusExp z) =
      Multiplicative.ofAdd (QuotientAddGroup.mk (T.rayLinearMapComplex z)) := by
  rw [piComplexHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← expQuotientEquiv_mk z, MulEquiv.symm_apply_apply]
  rfl

/-- `T.piComplexHom` is surjective onto `ℂ^n / Q`. -/
theorem piComplexHom_surjective : Function.Surjective T.piComplexHom := by
  intro q
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd q)
  obtain ⟨z, rfl⟩ := T.rayLinearMapComplex_surjective v
  exact ⟨torusExp z, by rw [piComplexHom_torusExp, hv]; rfl⟩

/-- The kernel `N = ker Π ≤ (S¹)^d ≤ (ℂ*)^d`. -/
noncomputable def realKernel : Subgroup (Fin d → ℂ)ˣ :=
  T.piRealHom.ker.map (unitTorusSubgroup (Fin d)).subtype

/-- The kernel `N_ℂ = ker Π_ℂ ≤ (ℂ*)^d`. -/
noncomputable def complexKernel : Subgroup (Fin d → ℂ)ˣ :=
  T.piComplexHom.ker

/-- Definitional unfolding of `FundamentalTriple.complexKernel`. -/
theorem complexKernel_def : T.complexKernel = T.piComplexHom.ker := by rfl

/-- Membership in `T.complexKernel` in terms of `T.piComplexHom`. -/
theorem mem_complexKernel_iff_piComplexHom_eq_one {u : (Fin d → ℂ)ˣ} :
    u ∈ T.complexKernel ↔ T.piComplexHom u = 1 := by rfl

/-- Explicit description `N = {exp(X) | X ∈ ℝ^d, π(X) ∈ Q}`. -/
theorem mem_realKernel_iff {u : (Fin d → ℂ)ˣ} :
    u ∈ T.realKernel ↔ ∃ x : Fin d → ℝ, realTorusExp x = u ∧ T.rayLinearMap x ∈ T.quasilattice := by
  constructor
  · rintro ⟨⟨v, hv⟩, hker, rfl⟩
    obtain ⟨x, hx⟩ := mem_unitTorusSubgroup_iff_exists_realTorusExp.mp hv
    refine ⟨x, hx, ?_⟩
    have hv' : (⟨v, hv⟩ : unitTorusSubgroup (Fin d)) =
        ⟨realTorusExp x, realTorusExp_mem_unitTorusSubgroup x⟩ := Subtype.ext hx.symm
    have hker' : T.piRealHom ⟨v, hv⟩ = 1 := hker
    rw [hv', piRealHom_realTorusExp] at hker'
    exact (QuotientAddGroup.eq_zero_iff _).mp (congrArg Multiplicative.toAdd hker')
  · rintro ⟨x, rfl, hq⟩
    refine ⟨⟨realTorusExp x, realTorusExp_mem_unitTorusSubgroup x⟩, ?_, rfl⟩
    change T.piRealHom ⟨realTorusExp x, realTorusExp_mem_unitTorusSubgroup x⟩ = 1
    rw [piRealHom_realTorusExp, (QuotientAddGroup.eq_zero_iff _).mpr hq]; rfl

/-- Explicit description `N_ℂ = {exp(Z) | Z ∈ ℂ^d, π_ℂ(Z) ∈ Q}`. -/
theorem mem_complexKernel_iff {u : (Fin d → ℂ)ˣ} :
    u ∈ T.complexKernel ↔
      ∃ z : Fin d → ℂ, torusExp z = u ∧
        T.rayLinearMapComplex z ∈ complexifyQuasilattice T.quasilattice := by
  constructor
  · intro hu
    obtain ⟨z, rfl⟩ := torusExp_surjective (Fin d) u
    refine ⟨z, rfl, ?_⟩
    rw [mem_complexKernel_iff_piComplexHom_eq_one, piComplexHom_torusExp] at hu
    exact (QuotientAddGroup.eq_zero_iff _).mp (congrArg Multiplicative.toAdd hu)
  · rintro ⟨z, rfl, hq⟩
    rw [mem_complexKernel_iff_piComplexHom_eq_one, piComplexHom_torusExp,
      (QuotientAddGroup.eq_zero_iff _).mpr hq]; rfl

/-- `N ≤ (S¹)^d`. -/
theorem realKernel_le_unitTorusSubgroup : T.realKernel ≤ unitTorusSubgroup (Fin d) := by
  intro u hu
  obtain ⟨x, rfl, _⟩ := T.mem_realKernel_iff.mp hu
  exact realTorusExp_mem_unitTorusSubgroup x

/-- `N ≤ N_ℂ`. -/
theorem realKernel_le_complexKernel : T.realKernel ≤ T.complexKernel := by
  intro u hu
  obtain ⟨x, rfl, hx⟩ := T.mem_realKernel_iff.mp hu
  exact T.mem_complexKernel_iff.mpr ⟨fun j ↦ (x j : ℂ), torusExp_ofReal x,
    T.rayLinearMapComplex_ofReal x ▸ mem_complexifyQuasilattice_iff.mpr ⟨T.rayLinearMap x, hx, rfl⟩⟩

/-- The induced isomorphism `(ℂ*)^d / N_ℂ ≃* ℂ^n / Q`. -/
noncomputable def complexTorusQuotientEquiv :
    ((Fin d → ℂ)ˣ ⧸ T.complexKernel) ≃* Multiplicative (ComplexQuasitorus T.quasilattice) :=
  QuotientGroup.quotientKerEquivOfSurjective T.piComplexHom T.piComplexHom_surjective

/-- Evaluation of `T.complexTorusQuotientEquiv` on a coset representative. -/
@[simp]
theorem complexTorusQuotientEquiv_mk (u : (Fin d → ℂ)ˣ) :
    T.complexTorusQuotientEquiv (QuotientGroup.mk u) = T.piComplexHom u := by rfl

end HomomorphismsAndKernels

end FundamentalTriple

end Papers.arxiv_2212_11104
