/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunru Bai, Nicusor Costea, Shengda Zeng,
   "Existence results for variational-hemivariational inequality systems with nonlinear
   couplings", arXiv:2207.07076, https://arxiv.org/abs/2207.07076, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07076.Preliminaries
public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.TraceGreen
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Contact Mechanics Function Spaces, Green's Formula, and Admissible Sets

In Lean with standard axioms, this module formalizes the function spaces, symmetric-tensor Green
formula, compact boundary traces, and admissible displacement and stress sets in Section 3
("Applications to Contact Mechanics") of Yunru Bai, Nicușor Costea, and Shengda Zeng, *Existence
results for variational-quasi-hemivariational inequality systems with nonlinear couplings*
(`arXiv:2207.07076v3`, `ERVHIS.tex`, lines 992–1113):

1. **Symmetric tensor and vector `L²` Hilbert identifications**: identifies
   `PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ)` isometrically with `Lp (EuclideanSpace ℝ (Fin m)) 2 μ`
   (`piLp2EquivLpEuclid`), lifts `sobolevSymmStrainL` to `Lp (SymmMat m) 2 (volume.restrict Ω)`
   (`symmStrainToL2SymmL`), and reformulates the symmetric-tensor Green formula
   (`green_formula_h1Symm`).
2. **Boundary traces and admissible sets**: constructs the compact vector trace `contactTraceL`,
   normal trace `normalTraceL`, and compact tangential trace `tangentialTraceL` on boundary
   subsets of a bounded Lipschitz domain `Ω ⊆ ℝ^m`, and establishes closedness and convexity of
   the admissible displacement cone `admissibleDispSet` ($\mathcal{K}_0$) and admissible stress
   set `contactAdmissibleStressSet` ($\Theta(w)$).

## Main declarations
* `Papers.arxiv_2207_07076.SymmMat`, `Papers.arxiv_2207_07076.L2OmegaVec`,
  `Papers.arxiv_2207_07076.L2OmegaSymm`, `Papers.arxiv_2207_07076.L2GammaVec`,
  `Papers.arxiv_2207_07076.L2GammaReal`, `Papers.arxiv_2207_07076.piLp2EquivLpEuclid`,
  `Papers.arxiv_2207_07076.symmStrainToL2SymmL`, `Papers.arxiv_2207_07076.h1SymmToL2Symm`,
  `Papers.arxiv_2207_07076.h1SymmDiv`, `Papers.arxiv_2207_07076.h1SymmTraction`,
  `Papers.arxiv_2207_07076.green_formula_h1Symm`.
* `Papers.arxiv_2207_07076.memLp_top_euclideanOuterNormal`,
  `Papers.arxiv_2207_07076.contactTraceL`,
  `Papers.arxiv_2207_07076.isCompactOperator_contactTraceL`,
  `Papers.arxiv_2207_07076.normalTraceL`, `Papers.arxiv_2207_07076.tangentialTraceL`,
  `Papers.arxiv_2207_07076.isCompactOperator_tangentialTraceL`,
  `Papers.arxiv_2207_07076.admissibleDispSet`,
  `Papers.arxiv_2207_07076.isClosed_admissibleDispSet`,
  `Papers.arxiv_2207_07076.convex_admissibleDispSet`,
  `Papers.arxiv_2207_07076.contactAdmissibleStressSet`,
  `Papers.arxiv_2207_07076.isClosed_contactAdmissibleStressSet`,
  `Papers.arxiv_2207_07076.convex_contactAdmissibleStressSet`.

## Source correspondence
`ERVHIS.tex` (`arXiv:2207.07076v3`, Section 3, lines 992–1113):
* Function spaces and `\label{GreenEqn1}` (998–1027): `SymmMat`, `L2OmegaVec`, `L2OmegaSymm`,
  `L2GammaVec`, `L2GammaReal`, `piLp2EquivLpEuclid`, `symmStrainToL2SymmL`, `h1SymmToL2Symm`,
  `h1SymmDiv`, `h1SymmTraction`, `green_formula_h1Symm`.
* Boundary trace operators and normal/tangential decompositions (1024): `contactTraceL`,
  `isCompactOperator_contactTraceL`, `normalTraceL`, `tangentialTraceL`,
  `isCompactOperator_tangentialTraceL`.
* Admissible displacement cone `\mathcal{K}_0` (1086–1090) and admissible stress set `\Theta(\bw)`
  (1109–1113): `admissibleDispSet`, `isClosed_admissibleDispSet`, `convex_admissibleDispSet`,
  `contactAdmissibleStressSet`, `isClosed_contactAdmissibleStressSet`,
  `convex_contactAdmissibleStressSet`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal
open TauCeti TauCeti.PDE VariationalAnalysis ConvexAnalysis
open PaperLib.Analysis.Sobolev (euclideanFrontierTraceL)

namespace Papers.arxiv_2207_07076

/-! ### 1. Symmetric Tensor and Vector `L²` Hilbert Identifications -/

section TensorAndVectorL2

/-- Space $\mathcal{S}^m = \mathbb{R}^{m \times m}_s$ of real $m \times m$ symmetric matrices
equipped with the Frobenius inner product. -/
abbrev SymmMat (m : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)

/-- Vector-valued `L²(Ω; ℝ^m)` space on an open domain `Ω ⊆ ℝ^m`. -/
abbrev L2OmegaVec {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m))) :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))

/-- Symmetric-tensor-valued `L²(Ω; 𝒮^m)` space on an open domain `Ω ⊆ ℝ^m`. -/
abbrev L2OmegaSymm {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m))) :=
  Lp (SymmMat m) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))

/-- Vector-valued `L²(Γ; ℝ^m)` boundary space with respect to `euclideanSurfaceMeasure Ω`. -/
abbrev L2GammaVec {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (Γ : Set (EuclideanSpace ℝ (Fin m))) :=
  Lp (EuclideanSpace ℝ (Fin m)) 2
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ)

/-- Scalar `L²(Γ)` boundary space with respect to `euclideanSurfaceMeasure Ω`. -/
abbrev L2GammaReal {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (Γ : Set (EuclideanSpace ℝ (Fin m))) :=
  Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ)

private lemma sum_smul_symmetricEntry_apply {m : ℕ} (c : Fin m → Fin m → ℝ)
    (hc : ∀ i j, c i j = c j i) (k l : Fin m) :
    (((∑ i : Fin m, ∑ j : Fin m, c i j • symmetricEntry i j : SymmMat m) :
      Matrix (Fin m) (Fin m) ℝ) k l) = c k l := by
  have h1 : (((∑ i : Fin m, ∑ j : Fin m, c i j • symmetricEntry i j : SymmMat m) :
      Matrix (Fin m) (Fin m) ℝ) k l) =
      ∑ i : Fin m, ∑ j : Fin m, c i j * ((symmetricEntry i j : SymmMat m) :
        Matrix (Fin m) (Fin m) ℝ) k l := by
    simp [Matrix.sum_apply, smul_eq_mul]
  rw [h1]
  have hterm (i j : Fin m) :
      c i j * ((symmetricEntry i j : SymmMat m) : Matrix (Fin m) (Fin m) ℝ) k l =
        (if i = k ∧ j = l then (1 / 2 : ℝ) * c k l else 0) +
          (if j = k ∧ i = l then (1 / 2 : ℝ) * c l k else 0) := by
    rw [coe_symmetricEntry, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases h1' : i = k ∧ j = l
    · rcases h1' with ⟨rfl, rfl⟩
      by_cases h2' : j = i
      · subst h2'; simp; ring
      · simp [h2', Ne.symm h2']; ring
    · by_cases h2' : j = k ∧ i = l
      · rcases h2' with ⟨rfl, rfl⟩
        simp [h1']; ring
      · simp [h1', h2']
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin m, ∑ j : Fin m, if i = k ∧ j = l then (1 / 2 : ℝ) * c k l else 0) =
      (1 / 2 : ℝ) * c k l := by
    rw [Finset.sum_eq_single k (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp
  have hs2 : (∑ i : Fin m, ∑ j : Fin m, if j = k ∧ i = l then (1 / 2 : ℝ) * c l k else 0) =
      (1 / 2 : ℝ) * c l k := by
    rw [Finset.sum_eq_single l (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hl ↦ (hl (Finset.mem_univ l)).elim)]
    simp
  rw [hs1, hs2, hc l k]; ring

private lemma euclid_sum_apply {m : ℕ} (s : Finset (Fin m))
    (f : Fin m → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private def piLp2ToLpEuclidL (m : ℕ) {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ) →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ where
  toFun u := ∑ i : Fin m,
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 μ (u i)
  map_add' u v := by simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by simp only [PiLp.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

private lemma piLp2ToLpEuclidL_apply_ae (m : ℕ) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ)) :
    ∀ᵐ x ∂μ, ∀ i : Fin m, piLp2ToLpEuclidL m μ u x i = u i x := by
  have hcoord (i : Fin m) :
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 μ
        (u i) =ᵐ[μ] fun x ↦ (u i x) • EuclideanSpace.single i (1 : ℝ) := by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (u i)] with x hx
    rw [hx, ContinuousLinearMap.toSpanSingleton_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 μ (u i)),
    ae_all_iff.mpr hcoord] with x hsum hcoords i
  change (∑ j : Fin m, (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single j (1 : ℝ))).compLpL 2 μ (u j)) x i = u i x
  rw [hsum, euclid_sum_apply]
  have hterm (j : Fin m) : ((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single j (1 : ℝ))).compLpL 2 μ (u j)) x i =
      if i = j then u j x else 0 := by
    rw [hcoords j, PiLp.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hij]
  simp_rw [hterm]
  simp

/-- Canonical linear isometry equivalence
`PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ) ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ`. -/
def piLp2EquivLpEuclid (m : ℕ) {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ) ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 μ where
  toLinearMap := piLp2ToLpEuclidL m μ
  invFun f := WithLp.toLp 2 (fun i : Fin m ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ f)
  left_inv u := PiLp.ext fun i ↦ Lp.ext <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL (piLp2ToLpEuclidL m μ u),
      piLp2ToLpEuclidL_apply_ae m μ u] with x hx1 hx2
    change ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ (piLp2ToLpEuclidL m μ u)) x = u i x
    rw [hx1]; exact hx2 i
  right_inv f := Lp.ext <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hproj (i : Fin m) : (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ f =ᵐ[μ]
        fun x ↦ f x i := by
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL f] with x hx; exact hx
    filter_upwards [piLp2ToLpEuclidL_apply_ae m μ
        (WithLp.toLp 2 (fun i : Fin m ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ f)),
      ae_all_iff.mpr hproj] with x hx1 hx2
    refine PiLp.ext fun i ↦ ?_
    change (piLp2ToLpEuclidL m μ
      (WithLp.toLp 2 (fun j : Fin m ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 μ f))) x i = f x i
    rw [hx1 i, WithLp.ofLp_toLp, hx2 i]
  norm_map' u := by
    change ‖piLp2ToLpEuclidL m μ u‖ = ‖u‖
    have hsq : ‖piLp2ToLpEuclidL m μ u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
      have hsum_int : ∫ x, ‖piLp2ToLpEuclidL m μ u x‖ ^ 2 ∂μ =
          ∫ x, ∑ i : Fin m, (u i x) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [piLp2ToLpEuclidL_apply_ae m μ u] with x hx
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, Real.norm_eq_abs, sq_abs]
      have hterm (i : Fin m) : ‖u i‖ ^ 2 = ∫ x, (u i x) ^ 2 ∂μ := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
      rw [hsum_int, integral_finsetSum Finset.univ (fun i _ ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (u i)).norm.integrable_sq)]
      simp_rw [hterm]
    nlinarith [norm_nonneg (piLp2ToLpEuclidL m μ u), norm_nonneg u]

/-- Almost-everywhere coordinate evaluation of `piLp2EquivLpEuclid`. -/
theorem piLp2EquivLpEuclid_apply_ae (m : ℕ) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ)) :
    ∀ᵐ x ∂μ, ∀ i : Fin m, piLp2EquivLpEuclid m μ u x i = u i x :=
  piLp2ToLpEuclidL_apply_ae m μ u

/-- Almost-everywhere coordinate evaluation of `(piLp2EquivLpEuclid m μ).symm`. -/
theorem piLp2EquivLpEuclid_symm_apply_ae (m : ℕ) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) (i : Fin m) :
    ((piLp2EquivLpEuclid m μ).symm f i : α → ℝ) =ᵐ[μ] fun x ↦ f x i := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL f] with x hx; exact hx

/-- `piLp2EquivLpEuclid` preserves the Hilbert inner product. -/
theorem inner_piLp2EquivLpEuclid_eq (m : ℕ) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v : PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ)) :
    ⟪piLp2EquivLpEuclid m μ u, piLp2EquivLpEuclid m μ v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (piLp2EquivLpEuclid m μ).inner_map_map u v

section StrainAndGreen

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}

/-- Linearized symmetric strain operator valued in symmetric-matrix `L²(Ω; 𝒮^m)`. -/
def symmStrainToL2SymmL : SobolevH1Vec Ω →L[ℝ] L2OmegaSymm Ω :=
  ∑ i : Fin m, ∑ j : Fin m,
    ((ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))).comp
      ((PiLp.proj 2 _ j).comp ((PiLp.proj 2 _ i).comp sobolevSymmStrainL))

/-- Definitional unfolding of `symmStrainToL2SymmL`. -/
theorem symmStrainToL2SymmL_def :
    symmStrainToL2SymmL (Ω := Ω) =
      ∑ i : Fin m, ∑ j : Fin m,
        ((ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))).comp
          ((PiLp.proj 2 _ j).comp ((PiLp.proj 2 _ i).comp sobolevSymmStrainL)) := by rfl

/-- Almost-everywhere entrywise identity between `symmStrainToL2SymmL u` and
`sobolevSymmStrainL u`. -/
theorem symmStrainToL2SymmL_apply_ae (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))), ∀ i j : Fin m,
      ((symmStrainToL2SymmL u x : SymmMat m) : Matrix (Fin m) (Fin m) ℝ) i j =
        sobolevSymmStrainL u i j x := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hterm (i j : Fin m) :
      ((ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2 μ
        (sobolevSymmStrainL u i j)) =ᵐ[μ]
        fun x ↦ (sobolevSymmStrainL u i j x) • symmetricEntry i j := by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).coeFn_compLpL
      (sobolevSymmStrainL u i j)] with x hx
    rw [hx, ContinuousLinearMap.toSpanSingleton_apply]
  have hsum_i :
      (∑ i : Fin m, ∑ j : Fin m,
        (ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2 μ
          (sobolevSymmStrainL u i j)) =ᵐ[μ]
        fun x ↦ ∑ i : Fin m, ∑ j : Fin m,
          (sobolevSymmStrainL u i j x) • symmetricEntry i j := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m ↦ ∑ j : Fin m,
        (ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2 μ
          (sobolevSymmStrainL u i j)),
      ae_all_iff.mpr fun i : Fin m ↦ Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin m ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2 μ
          (sobolevSymmStrainL u i j)),
      ae_all_iff.mpr fun i : Fin m ↦ ae_all_iff.mpr fun j : Fin m ↦ hterm i j]
      with x hsi hsj hts
    rw [hsi]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsj i]; exact Finset.sum_congr rfl fun j _ ↦ hts i j
  have hsym (i j : Fin m) : sobolevSymmStrainL u i j =ᵐ[μ] sobolevSymmStrainL u j i :=
    sobolevSymmStrainL_symm u i j ▸ Filter.EventuallyEq.rfl
  filter_upwards [hsum_i, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hsym i j]
    with x hx hsym_x k l
  have hval : symmStrainToL2SymmL u x =
      ∑ i : Fin m, ∑ j : Fin m, (sobolevSymmStrainL u i j x) • symmetricEntry i j := by
    simpa [symmStrainToL2SymmL_def] using hx
  rw [hval]
  exact sum_smul_symmetricEntry_apply (fun i j ↦ sobolevSymmStrainL u i j x)
    (fun i j ↦ hsym_x i j) k l

private lemma symmMat_inner_eq_sum_mul (A B : SymmMat m) :
    @inner ℝ (SymmMat m) InnerProductSpace.toInner A B = ∑ i : Fin m, ∑ j : Fin m,
      (A : Matrix (Fin m) (Fin m) ℝ) i j * (B : Matrix (Fin m) (Fin m) ℝ) i j := by
  rw [selfAdjoint.inner_eq_trace_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [selfAdjoint.coe_apply_comm A i j, mul_comm]

private lemma inner_symmStrainToL2SymmL_eq_integral (u v : SobolevH1Vec Ω) :
    ⟪symmStrainToL2SymmL u, symmStrainToL2SymmL v⟫_ℝ =
      ∫ x, ∑ i : Fin m, ∑ j : Fin m,
        sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [symmStrainToL2SymmL_apply_ae u, symmStrainToL2SymmL_apply_ae v] with x hxu hxv
  rw [symmMat_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hxu i j, hxv i j]

/-- `symmStrainToL2SymmL` preserves the `L²` inner product with `sobolevSymmStrainL`. -/
theorem inner_symmStrainToL2SymmL_eq (u v : SobolevH1Vec Ω) :
    ⟪symmStrainToL2SymmL u, symmStrainToL2SymmL v⟫_ℝ =
      ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hint_ij (i j : Fin m) :
      Integrable (fun x ↦ sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (sobolevSymmStrainL u i j) (sobolevSymmStrainL v i j)).congr
      (Eventually.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
  have h_inner_ij (i j : Fin m) :
      ∫ x, sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x ∂μ =
        ⟪sobolevSymmStrainL u i j, sobolevSymmStrainL v i j⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
  have hsum1 : ∫ x, ∑ i : Fin m, ∑ j : Fin m,
      sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x ∂μ =
      ∑ i : Fin m, ∫ x, ∑ j : Fin m,
        sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x ∂μ :=
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  have hsum2 (i : Fin m) : ∫ x, ∑ j : Fin m,
      sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x ∂μ =
      ∑ j : Fin m, ∫ x, sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x ∂μ :=
    integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  have hrhs : ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ =
      ∑ i : Fin m, ∑ j : Fin m, ⟪sobolevSymmStrainL u i j, sobolevSymmStrainL v i j⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ PiLp.inner_apply _ _
  refine (inner_symmStrainToL2SymmL_eq_integral u v).trans
    (hsum1.trans ((Finset.sum_congr rfl (fun i _ ↦ ?_)).trans hrhs.symm))
  exact (hsum2 i).trans (Finset.sum_congr rfl fun j _ ↦ h_inner_ij i j)

/-- `symmStrainToL2SymmL` preserves the `L²` norm of `sobolevSymmStrainL`. -/
theorem norm_symmStrainToL2SymmL_eq (u : SobolevH1Vec Ω) :
    ‖symmStrainToL2SymmL u‖ = ‖sobolevSymmStrainL u‖ := by
  have hsq : ‖symmStrainToL2SymmL u‖ ^ 2 = ‖sobolevSymmStrainL u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_symmStrainToL2SymmL_eq, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (symmStrainToL2SymmL u), norm_nonneg (sobolevSymmStrainL u)]

/-- Assembles a symmetric `H¹` tensor field `σ : Fin m → Fin m → W1p volume Ω 2` into
`L2OmegaSymm Ω`. -/
def h1SymmToL2Symm (σ : Fin m → Fin m → W1p volume Ω 2) : L2OmegaSymm Ω :=
  ∑ i : Fin m, ∑ j : Fin m,
    (ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) (W1p.value (σ i j))

/-- Definitional unfolding of `h1SymmToL2Symm`. -/
theorem h1SymmToL2Symm_def (σ : Fin m → Fin m → W1p volume Ω 2) :
    h1SymmToL2Symm σ = ∑ i : Fin m, ∑ j : Fin m,
      (ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) (W1p.value (σ i j)) := by rfl

/-- Almost-everywhere entrywise representation of `h1SymmToL2Symm σ` when `σ` is symmetric. -/
theorem h1SymmToL2Symm_apply_ae {σ : Fin m → Fin m → W1p volume Ω 2}
    (hσ : ∀ i j : Fin m, σ i j = σ j i) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))), ∀ i j : Fin m,
      ((h1SymmToL2Symm σ x : SymmMat m) : Matrix (Fin m) (Fin m) ℝ) i j =
        W1p.value (σ i j) x := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hterm (i j : Fin m) :
      ((ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2 μ
        (W1p.value (σ i j))) =ᵐ[μ] fun x ↦ (W1p.value (σ i j) x) • symmetricEntry i j := by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).coeFn_compLpL
      (W1p.value (σ i j))] with x hx
    rw [hx, ContinuousLinearMap.toSpanSingleton_apply]
  have hsum_i :
      (∑ i : Fin m, ∑ j : Fin m,
        (ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2 μ
          (W1p.value (σ i j))) =ᵐ[μ]
        fun x ↦ ∑ i : Fin m, ∑ j : Fin m, (W1p.value (σ i j) x) • symmetricEntry i j := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m ↦ ∑ j : Fin m,
        (ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2 μ
          (W1p.value (σ i j))),
      ae_all_iff.mpr fun i : Fin m ↦ Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin m ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (symmetricEntry i j)).compLpL 2 μ
          (W1p.value (σ i j))),
      ae_all_iff.mpr fun i : Fin m ↦ ae_all_iff.mpr fun j : Fin m ↦ hterm i j]
      with x hsi hsj hts
    rw [hsi]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsj i]; exact Finset.sum_congr rfl fun j _ ↦ hts i j
  filter_upwards [hsum_i] with x hx k l
  have hval : h1SymmToL2Symm σ x =
      ∑ i : Fin m, ∑ j : Fin m, (W1p.value (σ i j) x) • symmetricEntry i j := by
    simpa [h1SymmToL2Symm_def] using hx
  rw [hval]
  exact sum_smul_symmetricEntry_apply (fun i j ↦ W1p.value (σ i j) x)
    (fun i j ↦ by rw [hσ i j]) k l

/-- Tensor divergence `Div σ ∈ L²(Ω; ℝ^m)` with components `(Div σ)_i = ∑ j, ∂_j σ_{ij}`. -/
def h1SymmDiv (σ : Fin m → Fin m → W1p volume Ω 2) : L2OmegaVec Ω :=
  piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin m, w1pPartialDerivL j (σ i j)))

/-- Definitional unfolding of `h1SymmDiv`. -/
theorem h1SymmDiv_def (σ : Fin m → Fin m → W1p volume Ω 2) :
    h1SymmDiv σ = piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin m, w1pPartialDerivL j (σ i j))) := by rfl

/-- Boundary Cauchy traction vector `(σ ν)_i(y) = ∑ j, σ_{ij}(y) ν_j(y)` on `∂Ω`. -/
def h1SymmTraction (hd : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (σ : Fin m → Fin m → W1p volume Ω 2) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin m,
    frontierTraceEuclidL hd hΩ (σ i j) y * euclideanOuterNormal (Ω : Set _) y j)

/-- Definitional unfolding of `h1SymmTraction`. -/
theorem h1SymmTraction_def (hd : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (σ : Fin m → Fin m → W1p volume Ω 2) (y : EuclideanSpace ℝ (Fin m)) :
    h1SymmTraction hd hΩ σ y = WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin m,
      frontierTraceEuclidL hd hΩ (σ i j) y * euclideanOuterNormal (Ω : Set _) y j) := by rfl

private lemma inner_h1SymmToL2Symm_symmStrain_eq
    (σ : Fin m → Fin m → W1p volume Ω 2) (hσ : ∀ i j : Fin m, σ i j = σ j i)
    (v : SobolevH1Vec Ω) :
    ⟪h1SymmToL2Symm σ, symmStrainToL2SymmL v⟫_ℝ =
      ∑ i : Fin m, ∑ j : Fin m, ⟪W1p.value (σ i j), sobolevSymmStrainL v i j⟫_ℝ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hint_ij (i j : Fin m) :
      Integrable (fun x ↦ W1p.value (σ i j) x * sobolevSymmStrainL v i j x) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (W1p.value (σ i j)) (sobolevSymmStrainL v i j)).congr
      (Eventually.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
  have h_inner_ij (i j : Fin m) :
      ∫ x, W1p.value (σ i j) x * sobolevSymmStrainL v i j x ∂μ =
        ⟪W1p.value (σ i j), sobolevSymmStrainL v i j⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
  have hint : ⟪h1SymmToL2Symm σ, symmStrainToL2SymmL v⟫_ℝ =
      ∫ x, ∑ i : Fin m, ∑ j : Fin m, W1p.value (σ i j) x * sobolevSymmStrainL v i j x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1SymmToL2Symm_apply_ae hσ, symmStrainToL2SymmL_apply_ae v] with x hxσ hxv
    rw [symmMat_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hxσ i j, hxv i j]
  have hsum1 : ∫ x, ∑ i : Fin m, ∑ j : Fin m,
      W1p.value (σ i j) x * sobolevSymmStrainL v i j x ∂μ =
      ∑ i : Fin m, ∫ x, ∑ j : Fin m,
        W1p.value (σ i j) x * sobolevSymmStrainL v i j x ∂μ :=
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  have hsum2 (i : Fin m) : ∫ x, ∑ j : Fin m,
      W1p.value (σ i j) x * sobolevSymmStrainL v i j x ∂μ =
      ∑ j : Fin m, ∫ x, W1p.value (σ i j) x * sobolevSymmStrainL v i j x ∂μ :=
    integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  refine hint.trans (hsum1.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  exact (hsum2 i).trans (Finset.sum_congr rfl fun j _ ↦ h_inner_ij i j)

/-- Symmetric-tensor Green's formula written in `L²` Hilbert inner
products and boundary Cauchy traction pairing. -/
theorem green_formula_h1Symm (hd : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (σ : Fin m → Fin m → W1p volume Ω 2) (hσ : ∀ i j : Fin m, σ i j = σ j i)
    (v : SobolevH1Vec Ω) :
    ⟪h1SymmToL2Symm σ, symmStrainToL2SymmL v⟫_ℝ +
        ⟪h1SymmDiv σ, piLp2EquivLpEuclid m
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
          (sobolevH1VecValueL v)⟫_ℝ =
      ∫ y, ⟪h1SymmTraction hd hΩ σ y,
          WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hd hΩ (v i) y)⟫_ℝ
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  have h2 : ⟪h1SymmDiv σ, piLp2EquivLpEuclid m
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) (sobolevH1VecValueL v)⟫_ℝ =
      ∑ i : Fin m, ⟪∑ j : Fin m, w1pPartialDerivL j (σ i j), sobolevH1VecValueL v i⟫_ℝ := by
    rw [h1SymmDiv_def, inner_piLp2EquivLpEuclid_eq, PiLp.inner_apply]
  have htr_eq : frontierTraceEuclidL hd hΩ = euclideanFrontierTraceL hΩ :=
    frontierTraceEuclidL_eq_euclideanFrontierTraceL hd hΩ
  have h12 : ⟪h1SymmToL2Symm σ, symmStrainToL2SymmL v⟫_ℝ +
      ⟪h1SymmDiv σ, piLp2EquivLpEuclid m
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) (sobolevH1VecValueL v)⟫_ℝ =
      ∑ i : Fin m, ∑ j : Fin m, ⟪W1p.value (σ i j), sobolevSymmStrainL v i j⟫_ℝ +
        ∑ i : Fin m, ⟪∑ j : Fin m, w1pPartialDerivL j (σ i j), sobolevH1VecValueL v i⟫_ℝ :=
    congrArg₂ (· + ·) (inner_h1SymmToL2Symm_symmStrain_eq σ hσ v) h2
  refine h12.trans ((green_formula_symmTensor_H1 hΩ σ hσ v).trans (integral_congr_ae ?_))
  refine Eventually.of_forall fun y ↦ ?_
  dsimp only
  rw [PiLp.inner_apply, h1SymmTraction_def, htr_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _

end StrainAndGreen
end TensorAndVectorL2

/-! ### 2. Boundary Traces and Admissible Displacement and Stress Sets -/

section TracesAndAdmissibleSets

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}

/-- Essential boundedness (`L^∞`) of the unit outer normal field `euclideanOuterNormal Ω`. -/
theorem memLp_top_euclideanOuterNormal (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (μ : Measure (EuclideanSpace ℝ (Fin m))) : MemLp (euclideanOuterNormal Ω) ∞ μ :=
  memLp_top_of_bound (measurable_euclideanOuterNormal Ω).aestronglyMeasurable 1
    (Eventually.of_forall (norm_euclideanOuterNormal_le_one Ω))

/-- Vector-valued partial boundary trace `MixedDirichletH1Vec Γ₁ →L[ℝ] L2GammaVec Ω Γ`. -/
def contactTraceL (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) :
    MixedDirichletH1Vec hm_pos hΩ Γ₁ →L[ℝ] L2GammaVec Ω Γ :=
  (LinearIsometry.toContinuousLinearMap (LinearIsometryEquiv.toLinearIsometry
    (piLp2EquivLpEuclid m
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ)))).comp
    ((vecPartialBoundaryTraceL hm_pos hΩ Γ).comp (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL)

/-- Definitional unfolding of `contactTraceL`. -/
theorem contactTraceL_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) :
    contactTraceL hm_pos hΩ Γ₁ Γ =
      (LinearIsometry.toContinuousLinearMap (LinearIsometryEquiv.toLinearIsometry
        (piLp2EquivLpEuclid m
          ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ)))).comp
        ((vecPartialBoundaryTraceL hm_pos hΩ Γ).comp
          (MixedDirichletH1Vec hm_pos hΩ Γ₁).subtypeL) := by
  rfl

/-- Almost-everywhere coordinate evaluation of `contactTraceL` via `frontierTraceEuclidL`. -/
theorem contactTraceL_apply_ae (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ,
      ∀ i : Fin m, contactTraceL hm_pos hΩ Γ₁ Γ w y i =
        frontierTraceEuclidL hm_pos hΩ ((w : SobolevH1Vec Ω) i) y := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ
  filter_upwards [piLp2EquivLpEuclid_apply_ae m μΓ
      (vecPartialBoundaryTraceL hm_pos hΩ Γ (w : SobolevH1Vec Ω)),
    ae_all_iff.mpr fun i : Fin m ↦
      partialBoundaryTraceL_ae_eq hm_pos hΩ Γ ((w : SobolevH1Vec Ω) i)]
    with y hy1 hy2 i
  have heval : contactTraceL hm_pos hΩ Γ₁ Γ w =
      piLp2EquivLpEuclid m μΓ (vecPartialBoundaryTraceL hm_pos hΩ Γ (w : SobolevH1Vec Ω)) := rfl
  rw [heval, hy1 i, vecPartialBoundaryTraceL_apply]
  exact hy2 i

/-- Compactness of the vector-valued partial boundary trace `contactTraceL`. -/
theorem isCompactOperator_contactTraceL (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) :
    IsCompactOperator (contactTraceL hm_pos hΩ Γ₁ Γ) := by
  rw [contactTraceL_def]
  exact (isCompactOperator_vecPartialBoundaryTraceL_mixedDirichlet hm_pos hΩ Γ₁ Γ).clm_comp
    (LinearIsometry.toContinuousLinearMap (LinearIsometryEquiv.toLinearIsometry
      (piLp2EquivLpEuclid m
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ))))

/-- Pointwise inner product with the outer unit normal `ν` as a bounded linear map on
`L²(Γ; ℝ^m)`. -/
def innerOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (Γ : Set (EuclideanSpace ℝ (Fin m))) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 ((euclideanSurfaceMeasure Ω).restrict Γ) →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure Ω).restrict Γ) :=
  let μΓ := (euclideanSurfaceMeasure Ω).restrict Γ
  (innerSL ℝ).holderL μΓ ∞ 2 2
    ((memLp_top_euclideanOuterNormal Ω μΓ).toLp (euclideanOuterNormal Ω))

/-- Almost-everywhere evaluation of `innerOuterNormalL`. -/
theorem innerOuterNormalL_apply_ae (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (Γ : Set (EuclideanSpace ℝ (Fin m)))
    (f : Lp (EuclideanSpace ℝ (Fin m)) 2 ((euclideanSurfaceMeasure Ω).restrict Γ)) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure Ω).restrict Γ,
      innerOuterNormalL Ω Γ f y = normalComp (euclideanOuterNormal Ω y) (f y) := by
  let μΓ := (euclideanSurfaceMeasure Ω).restrict Γ
  let νLp := (memLp_top_euclideanOuterNormal Ω μΓ).toLp (euclideanOuterNormal Ω)
  filter_upwards [(innerSL ℝ).coeFn_holder (r := 2) νLp f,
    (memLp_top_euclideanOuterNormal Ω μΓ).coeFn_toLp] with y hy hνy
  change ((innerSL ℝ).holderL μΓ ∞ 2 2 νLp f) y = _
  rw [ContinuousLinearMap.holderL_apply_apply, hy]
  change ⟪νLp y, f y⟫_ℝ = _
  rw [hνy, real_inner_comm, normalComp_def]

/-- Pointwise scalar multiplication by the outer unit normal `ν` as a bounded linear map from
`L²(Γ)` to `L²(Γ; ℝ^m)`. -/
def mulOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (Γ : Set (EuclideanSpace ℝ (Fin m))) :
    Lp ℝ 2 ((euclideanSurfaceMeasure Ω).restrict Γ) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 ((euclideanSurfaceMeasure Ω).restrict Γ) :=
  let μΓ := (euclideanSurfaceMeasure Ω).restrict Γ
  let smulR : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  smulR.holderL μΓ ∞ 2 2
    ((memLp_top_euclideanOuterNormal Ω μΓ).toLp (euclideanOuterNormal Ω))

/-- Almost-everywhere evaluation of `mulOuterNormalL`. -/
theorem mulOuterNormalL_apply_ae (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (Γ : Set (EuclideanSpace ℝ (Fin m)))
    (g : Lp ℝ 2 ((euclideanSurfaceMeasure Ω).restrict Γ)) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure Ω).restrict Γ,
      mulOuterNormalL Ω Γ g y = g y • euclideanOuterNormal Ω y := by
  let μΓ := (euclideanSurfaceMeasure Ω).restrict Γ
  let smulR : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let νLp := (memLp_top_euclideanOuterNormal Ω μΓ).toLp (euclideanOuterNormal Ω)
  filter_upwards [smulR.coeFn_holder (r := 2) νLp g,
    (memLp_top_euclideanOuterNormal Ω μΓ).coeFn_toLp] with y hy hνy
  change (smulR.holderL μΓ ∞ 2 2 νLp g) y = _
  rw [ContinuousLinearMap.holderL_apply_apply, hy]
  have hsmul_val : smulR (νLp y) (g y) = g y • νLp y := rfl
  rw [hsmul_val, hνy]

/-- Normal boundary trace operator `w ↦ w_ν = ⟪w, ν⟫_ℝ` in `L2GammaReal Ω Γ` via `holderL`. -/
def normalTraceL (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) :
    MixedDirichletH1Vec hm_pos hΩ Γ₁ →L[ℝ] L2GammaReal Ω Γ :=
  (innerOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ).comp
    (contactTraceL hm_pos hΩ Γ₁ Γ)

/-- Definitional unfolding of `normalTraceL`. -/
theorem normalTraceL_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) :
    normalTraceL hm_pos hΩ Γ₁ Γ =
      (innerOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ).comp
        (contactTraceL hm_pos hΩ Γ₁ Γ) := by rfl

/-- Almost-everywhere representation of `normalTraceL` as
`normalComp (euclideanOuterNormal Ω y)`. -/
theorem normalTraceL_apply_ae (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ,
      normalTraceL hm_pos hΩ Γ₁ Γ w y =
        normalComp (euclideanOuterNormal (Ω : Set _) y) (contactTraceL hm_pos hΩ Γ₁ Γ w y) :=
  innerOuterNormalL_apply_ae (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ
    (contactTraceL hm_pos hΩ Γ₁ Γ w)

/-- Tangential boundary trace operator `w ↦ w_τ = w - w_ν ν` in `L2GammaVec Ω Γ` via `holderL`. -/
def tangentialTraceL (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) :
    MixedDirichletH1Vec hm_pos hΩ Γ₁ →L[ℝ] L2GammaVec Ω Γ :=
  contactTraceL hm_pos hΩ Γ₁ Γ -
    ((mulOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ).comp
      (normalTraceL hm_pos hΩ Γ₁ Γ))

/-- Definitional unfolding of `tangentialTraceL`. -/
theorem tangentialTraceL_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) :
    tangentialTraceL hm_pos hΩ Γ₁ Γ =
      contactTraceL hm_pos hΩ Γ₁ Γ -
        ((mulOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ).comp
          (normalTraceL hm_pos hΩ Γ₁ Γ)) := by rfl

private lemma tangentialProj_apply_ae (Γ : Set (EuclideanSpace ℝ (Fin m)))
    (g : L2GammaVec Ω Γ) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ,
      (g - mulOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ
        (innerOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ g)) y =
        tangentialComp (euclideanOuterNormal (Ω : Set (EuclideanSpace ℝ (Fin m))) y) (g y) := by
  filter_upwards [Lp.coeFn_sub g (mulOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ
      (innerOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ g)),
    mulOuterNormalL_apply_ae (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ
      (innerOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ g),
    innerOuterNormalL_apply_ae (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ g] with y hsub hmul hnorm
  rw [hsub, Pi.sub_apply, hmul, hnorm, tangentialComp_def, normalComp_def]

/-- Almost-everywhere representation of `tangentialTraceL` as
`tangentialComp (euclideanOuterNormal Ω y)`. -/
theorem tangentialTraceL_apply_ae (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ,
      tangentialTraceL hm_pos hΩ Γ₁ Γ w y =
        tangentialComp (euclideanOuterNormal (Ω : Set _) y)
          (contactTraceL hm_pos hΩ Γ₁ Γ w y) :=
  tangentialProj_apply_ae Γ (contactTraceL hm_pos hΩ Γ₁ Γ w)

/-- Compactness of the tangential boundary trace `tangentialTraceL`. -/
theorem isCompactOperator_tangentialTraceL (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ : Set (EuclideanSpace ℝ (Fin m))) :
    IsCompactOperator (tangentialTraceL hm_pos hΩ Γ₁ Γ) := by
  let P : L2GammaVec Ω Γ →L[ℝ] L2GammaVec Ω Γ := ContinuousLinearMap.id ℝ _ -
    ((mulOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ).comp
      (innerOuterNormalL (Ω : Set (EuclideanSpace ℝ (Fin m))) Γ))
  have heq : tangentialTraceL hm_pos hΩ Γ₁ Γ = P.comp (contactTraceL hm_pos hΩ Γ₁ Γ) := by
    rw [tangentialTraceL_def, normalTraceL_def]
    ext1 w; rfl
  rw [heq]; exact (isCompactOperator_contactTraceL hm_pos hΩ Γ₁ Γ).clm_comp P

/-- Admissible displacement cone $\mathcal{K}_0 = \{w \in X \mid w_\nu = 0 \text{ on } \Gamma_3^a
\text{ and } w_\nu \le 0 \text{ on } \Gamma_3^b\}$. -/
def admissibleDispSet (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))) :
    Set (MixedDirichletH1Vec hm_pos hΩ Γ₁) :=
  {w | normalTraceL hm_pos hΩ Γ₁ Γ₃a w = 0 ∧ normalTraceL hm_pos hΩ Γ₁ Γ₃b w ≤ 0}

/-- Definitional unfolding of `admissibleDispSet`. -/
theorem admissibleDispSet_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))) :
    admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b =
      {w | normalTraceL hm_pos hΩ Γ₁ Γ₃a w = 0 ∧ normalTraceL hm_pos hΩ Γ₁ Γ₃b w ≤ 0} := by rfl

@[simp, grind =] theorem mem_admissibleDispSet_iff (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))} {w : MixedDirichletH1Vec hm_pos hΩ Γ₁} :
    w ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b ↔
      normalTraceL hm_pos hΩ Γ₁ Γ₃a w = 0 ∧ normalTraceL hm_pos hΩ Γ₁ Γ₃b w ≤ 0 := by
  unfold admissibleDispSet; exact Iff.rfl

/-- `0 ∈ admissibleDispSet`. -/
theorem zero_mem_admissibleDispSet (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))) :
    (0 : MixedDirichletH1Vec hm_pos hΩ Γ₁) ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b := by
  rw [mem_admissibleDispSet_iff]
  exact ⟨map_zero _, by rw [map_zero]⟩

/-- `admissibleDispSet` is closed under addition. -/
theorem add_mem_admissibleDispSet (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))} {w₁ w₂ : MixedDirichletH1Vec hm_pos hΩ Γ₁}
    (hw₁ : w₁ ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    (hw₂ : w₂ ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) :
    w₁ + w₂ ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b := by
  rw [mem_admissibleDispSet_iff] at hw₁ hw₂ ⊢
  exact ⟨by rw [map_add, hw₁.1, hw₂.1, add_zero],
    by rw [map_add]; exact add_nonpos hw₁.2 hw₂.2⟩

/-- `admissibleDispSet` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_admissibleDispSet (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))} {c : ℝ} (hc : 0 ≤ c)
    {w : MixedDirichletH1Vec hm_pos hΩ Γ₁} (hw : w ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) :
    c • w ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b := by
  rw [mem_admissibleDispSet_iff] at hw ⊢
  have hsmul_b : normalTraceL hm_pos hΩ Γ₁ Γ₃b (c • w) =
      c • normalTraceL hm_pos hΩ Γ₁ Γ₃b w := map_smul _ c w
  refine ⟨by rw [map_smul, hw.1, smul_zero], ?_⟩
  rw [hsmul_b]
  refine (Lp.coeFn_le _ _).mp ?_
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃b
  filter_upwards [Lp.coeFn_smul c (normalTraceL hm_pos hΩ Γ₁ Γ₃b w), Lp.coeFn_zero ℝ 2 μΓ,
    (Lp.coeFn_le _ _).mpr hw.2] with y hsmul hzero hle
  rw [hsmul, Pi.smul_apply]
  rw [hzero, Pi.zero_apply] at hle ⊢
  exact mul_nonpos_of_nonneg_of_nonpos hc hle

/-- `admissibleDispSet` is norm-closed in `MixedDirichletH1Vec`. -/
theorem isClosed_admissibleDispSet (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))) :
    IsClosed (admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) := by
  rw [admissibleDispSet_def]
  exact (isClosed_eq (normalTraceL hm_pos hΩ Γ₁ Γ₃a).continuous continuous_const).inter
    (isClosed_le (normalTraceL hm_pos hΩ Γ₁ Γ₃b).continuous continuous_const)

/-- `admissibleDispSet` is convex. -/
theorem convex_admissibleDispSet (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))) :
    Convex ℝ (admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b) := fun _ hw₁ _ hw₂ _ _ ha hb _ ↦
  add_mem_admissibleDispSet hm_pos (smul_mem_admissibleDispSet hm_pos ha hw₁)
    (smul_mem_admissibleDispSet hm_pos hb hw₂)

/-- Admissible stress set $\Theta(w)$ with respect to a displacement $w \in X$. -/
def contactAdmissibleStressSet (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) : Set (L2OmegaSymm Ω) :=
  {μ | ∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
    ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
        (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
      ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ ≤
    ⟪μ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ +
      ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))}

/-- Definitional unfolding of `contactAdmissibleStressSet`. -/
theorem contactAdmissibleStressSet_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j w =
      {μ | ∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
        ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
            (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
          ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ ≤
        ⟪μ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ +
          ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
            (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))} := by rfl

@[simp, grind =] theorem mem_contactAdmissibleStressSet_iff (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {w : MixedDirichletH1Vec hm_pos hΩ Γ₁} {μ : L2OmegaSymm Ω} :
    μ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j w ↔
      ∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
        ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
            (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
          ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ ≤
        ⟪μ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ +
          ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
            (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  unfold contactAdmissibleStressSet; exact Iff.rfl

/-- `contactAdmissibleStressSet` is norm-closed. -/
theorem isClosed_contactAdmissibleStressSet (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    IsClosed (contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j w) := by
  have heq : contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j w =
      ⋂ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
        {μ | ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
            (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
          ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ ≤
        ⟪μ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ +
          ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
            (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))} := by
    ext μ; simp [mem_contactAdmissibleStressSet_iff]
  rw [heq]
  exact isClosed_biInter fun v _ ↦
    isClosed_le continuous_const ((continuous_id.inner continuous_const).add continuous_const)

/-- `contactAdmissibleStressSet` is convex. -/
theorem convex_contactAdmissibleStressSet (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    Convex ℝ (contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j w) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  rw [mem_contactAdmissibleStressSet_iff] at hμ₁ hμ₂ ⊢
  intro v hv
  let lhs : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ +
    ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ v⟫_ℝ
  let R₁ : ℝ := ⟪μ₁, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ
  let R₂ : ℝ := ⟪μ₂, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ
  let J : ℝ := ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x)
      (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a v x)
    ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have h1 : a * lhs ≤ a * (R₁ + J) := mul_le_mul_of_nonneg_left (hμ₁ v hv) ha
  have h2 : b * lhs ≤ b * (R₂ + J) := mul_le_mul_of_nonneg_left (hμ₂ v hv) hb
  have hab_lhs : a * lhs + b * lhs = lhs := by
    calc a * lhs + b * lhs = (a + b) * lhs := by ring
      _ = 1 * lhs := by rw [hab]
      _ = lhs := one_mul lhs
  have hab_J : a * J + b * J = J := by
    calc a * J + b * J = (a + b) * J := by ring
      _ = 1 * J := by rw [hab]
      _ = J := one_mul J
  have hinner :
      ⟪a • μ₁ + b • μ₂, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ = a * R₁ + b * R₂ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hinner]
  linarith

end TracesAndAdmissibleSets

end Papers.arxiv_2207_07076
