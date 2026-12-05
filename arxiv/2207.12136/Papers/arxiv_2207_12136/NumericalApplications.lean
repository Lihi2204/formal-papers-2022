module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12136.ConvergenceRates
public import Papers.arxiv_2207_12136.NumericalModels
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Section 4 Applications: Boundary-Preserving MRFs, Poisson BVPs, MINS, and Non-Vacuity

Formalization of the Section 4 Dirichlet boundary setup, quadratic/convex
optimization bridges, convergence rate guarantees, and explicit non-vacuity witnesses for Donat and
López-Ureña, `arXiv:2207.12136`:

1. **1D Dirichlet Boundary-Preserving MRF (, lines 1236–1244)**:
   zero-extension and interior-restriction operators `dirichlet1DExtCLM` and `dirichlet1DResCLM`,
   the interior multiresolution framework `interp1DDirichletMRF` (`dim k = gridCount J₀ k - 1`),
   intertwining of `predIter` and `detailMap` with `interp1DMRF`,
   `interp1DDirichletMRF_hasPropertyS`, and boundary-zero preservation for `interp1DMRF`.
2. **2D Dirichlet Boundary-Preserving MRF**: interior 2D framework `interp2DDirichletMRF`
   (`dim k = (gridCount J₀ k - 1)^2`), intertwining with `interp2DMRF`,
   `interp2DDirichletMRF_hasPropertyS`, and boundary invariance for MINS
   (`mins_mrOptIter_boundary`).
3. **1D and 2D Poisson BVP Bridges**:
   `poisson1DObj_eq_quadObj`, `poisson1DObj_hessianPosDef`, `poisson1DObj_tendsto_cobounded`,
   `poisson1DObj_mrOpt_convergence`, `poisson2DFlatObj_eq_quadObj`,
   `poisson2DFlatObj_hessianPosDef`, `poisson2DFlatObj_tendsto_cobounded`, and
   `poisson2DFlatObj_mrOpt_convergence`.
4. **Non-Vacuity Witnesses**: concrete nontrivial instantiations of `mrOpt_dist_iter_le_infDist`,
   `mrOpt_dist_iter_le_detail_norm`, `mrOpt_interp1D_convergence`, and
   `mrOpt_interp2D_convergence` on smooth objectives and minimizers.

## Source correspondence

`MRoptimization_final.tex`:
* ,  (lines 1202–1311): `interp1DDirichletMRF`,
  `interp1DDirichletMRF_hasPropertyS`, `poisson1DObj_eq_quadObj`, `poisson1DObj_mrOpt_convergence`.
*  (lines 1378–1435): `interp2DDirichletMRF`,
  `interp2DDirichletMRF_hasPropertyS`, `poisson2DFlatObj_eq_quadObj`,
  `poisson2DFlatObj_mrOpt_convergence`.
* ,  (lines 1504–1525): `interp2DMRF_predIter_zeroBdry`,
  `mins_mrOptIter_boundary`.
-/

public section

namespace Papers.arxiv_2207_12136

open Bornology Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff

section Dirichlet1D

/-- Boundary-zero predicate on 1D level-`k` grid vectors: `z₀ = 0` and `z_{J_k} = 0`. -/
def IsZeroBdry1D (J : ℕ) (z : Fin (J + 1) → ℝ) : Prop :=
  z ⟨0, Nat.zero_lt_succ J⟩ = 0 ∧ z ⟨J, Nat.lt_succ_self J⟩ = 0

/-- 1D prediction preserves vanishing boundary values: `(P_k^{k+1} z)₀ = z₀` and
`(P_k^{k+1} z)_{2J_k} = z_{J_k}`. -/
theorem interp1DPred_isZeroBdry1D (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    {z : Fin (gridCount J₀ k + 1) → ℝ} (hz : IsZeroBdry1D (gridCount J₀ k) z) :
    IsZeroBdry1D (gridCount J₀ (k + 1)) (interp1DPred ord J₀ hJ k z) := by
  have hgc := gridCount_succ J₀ k
  refine ⟨?_, ?_⟩
  · simpa using (interp1DPred_even ord J₀ hJ k z ⟨0, Nat.zero_lt_succ _⟩).trans hz.1
  · let iEnd : Fin (gridCount J₀ k + 1) := ⟨gridCount J₀ k, Nat.lt_succ_self _⟩
    have h_end : (⟨gridCount J₀ (k + 1), Nat.lt_succ_self _⟩ :
        Fin (gridCount J₀ (k + 1) + 1)) =
        ⟨2 * iEnd.1, by have := iEnd.isLt; have := hgc; omega⟩ := Fin.ext hgc
    rw [h_end, interp1DPred_even]
    exact hz.2

/-- 1D decimation preserves vanishing boundary values. -/
theorem interp1DDecim_isZeroBdry1D (J₀ k : ℕ)
    {z : Fin (gridCount J₀ (k + 1) + 1) → ℝ} (hz : IsZeroBdry1D (gridCount J₀ (k + 1)) z) :
    IsZeroBdry1D (gridCount J₀ k) (interp1DDecim J₀ k z) := by
  have hgc := gridCount_succ J₀ k
  refine ⟨?_, ?_⟩
  · simpa using hz.1
  · rw [interp1DDecim_apply]
    simpa only [Fin.ext_iff, ← hgc] using hz.2

/-- 1D detail lifting always vanishes at both boundary endpoints `{0, J_{k+1}}`. -/
theorem interp1DLiftDetail_isZeroBdry1D (J₀ k : ℕ) (d : Fin (gridCount J₀ k) → ℝ) :
    IsZeroBdry1D (gridCount J₀ (k + 1)) (interp1DLiftDetail J₀ k d) := by
  have hgc := gridCount_succ J₀ k
  refine ⟨?_, ?_⟩
  · simpa using interp1DLiftDetail_even J₀ k d ⟨0, Nat.zero_lt_succ _⟩
  · let iEnd : Fin (gridCount J₀ k + 1) := ⟨gridCount J₀ k, Nat.lt_succ_self _⟩
    have h_end : (⟨gridCount J₀ (k + 1), Nat.lt_succ_self _⟩ :
        Fin (gridCount J₀ (k + 1) + 1)) =
        ⟨2 * iEnd.1, by have := iEnd.isLt; have := hgc; omega⟩ := Fin.ext hgc
    rw [h_end, interp1DLiftDetail_even]

/-- Iterated 1D prediction preserves vanishing boundary values across all levels `ℓ ≤ k`. -/
theorem interp1DMRF_predIter_isZeroBdry1D (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) {z : Fin (gridCount J₀ ℓ + 1) → ℝ}
    (hz : IsZeroBdry1D (gridCount J₀ ℓ) z) :
    IsZeroBdry1D (gridCount J₀ k) ((interp1DMRF ord J₀ hJ).predIter ℓ k hℓk z) := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    erw [DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_self 0) z]
    exact hz
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · erw [DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_self (k + 1)) z]
      exact hz
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      erw [DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_succ_right hℓk') z]
      exact interp1DPred_isZeroBdry1D ord J₀ hJ k (ih hℓk')

/-- If initial data and every coarse step satisfy `IsZeroBdry1D`, every MR/OPT iterate
`mrOptIter (interp1DMRF ord J₀ hJ) L zBar step m` (`0 ≤ m ≤ L + 1`) vanishes at `{0, J_L}`. -/
theorem interp1D_mrOptIter_isZeroBdry1D (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (L : ℕ)
    {zBar : Fin (gridCount J₀ L + 1) → ℝ} (hzBar : IsZeroBdry1D (gridCount J₀ L) zBar)
    {step : (k : ℕ) → k ≤ L → Fin ((interp1DMRF ord J₀ hJ).dim k) → ℝ}
    (hstep : ∀ (k : ℕ) (hkL : k ≤ L), IsZeroBdry1D (gridCount J₀ k) (step k hkL))
    {m : ℕ} (hm : m ≤ L + 1) :
    IsZeroBdry1D (gridCount J₀ L) (mrOptIter (interp1DMRF ord J₀ hJ) L zBar step m) := by
  induction m with
  | zero =>
    erw [mrOptIter_zero]
    exact hzBar
  | succ m ih =>
    have hmL : m ≤ L := Nat.le_of_lt_succ hm
    have hp := interp1DMRF_predIter_isZeroBdry1D ord J₀ hJ hmL (hstep m hmL)
    have ih' := ih (hmL.trans L.le_succ)
    erw [mrOptIter_succ (interp1DMRF ord J₀ hJ) L zBar step hmL]
    exact ⟨by erw [Pi.add_apply, ih'.1, hp.1, add_zero],
      by erw [Pi.add_apply, ih'.2, hp.2, add_zero]⟩

/-- Zero-extension of interior vectors `Fin (J - 1) → ℝ` to `Fin (J + 1) → ℝ`. -/
noncomputable def dirichlet1DExtCLM (J : ℕ) : (Fin (J - 1) → ℝ) →L[ℝ] (Fin (J + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin (J + 1) ↦
    if h : 1 ≤ j.1 ∧ j.1 < J then
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin (J - 1)) (φ := fun _ ↦ ℝ) ⟨j.1 - 1, by omega⟩
    else 0

/-- Evaluation of `dirichlet1DExtCLM`. -/
@[simp] theorem dirichlet1DExtCLM_apply (J : ℕ) (v : Fin (J - 1) → ℝ) (j : Fin (J + 1)) :
    dirichlet1DExtCLM J v j =
      if h : 1 ≤ j.1 ∧ j.1 < J then v ⟨j.1 - 1, by omega⟩ else 0 := by
  rw [dirichlet1DExtCLM, ContinuousLinearMap.pi_apply]; split_ifs <;> rfl

/-- Restriction of full grid vectors `Fin (J + 1) → ℝ` to interior nodes `Fin (J - 1) → ℝ`. -/
noncomputable def dirichlet1DResCLM (J : ℕ) : (Fin (J + 1) → ℝ) →L[ℝ] (Fin (J - 1) → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin (J - 1) ↦
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (J + 1)) (φ := fun _ ↦ ℝ) ⟨i.1 + 1, by omega⟩

/-- Evaluation of `dirichlet1DResCLM`. -/
@[simp] theorem dirichlet1DResCLM_apply (J : ℕ) (z : Fin (J + 1) → ℝ) (i : Fin (J - 1)) :
    dirichlet1DResCLM J z i = z ⟨i.1 + 1, by omega⟩ := by rfl

/-- `dirichlet1DExtCLM J v` always vanishes at the boundary `{0, J}`. -/
theorem dirichlet1DExtCLM_isZeroBdry1D (J : ℕ) (v : Fin (J - 1) → ℝ) :
    IsZeroBdry1D J (dirichlet1DExtCLM J v) := by
  refine ⟨?_, ?_⟩ <;> simp

/-- `dirichlet1DResCLM` is a left inverse of `dirichlet1DExtCLM`. -/
@[simp] theorem dirichlet1DResCLM_ext (J : ℕ) (v : Fin (J - 1) → ℝ) :
    dirichlet1DResCLM J (dirichlet1DExtCLM J v) = v := by
  ext i; simp only [dirichlet1DResCLM_apply, dirichlet1DExtCLM_apply]
  have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 < J := by omega
  simp only [h1]; congr 1

/-- `dirichlet1DExtCLM` recovers any vector satisfying `IsZeroBdry1D` from its interior
restriction. -/
theorem dirichlet1DExtCLM_res_of_isZeroBdry1D {J : ℕ} {z : Fin (J + 1) → ℝ}
    (hz : IsZeroBdry1D J z) :
    dirichlet1DExtCLM J (dirichlet1DResCLM J z) = z := by
  ext j; simp only [dirichlet1DExtCLM_apply, dirichlet1DResCLM_apply]
  split_ifs with hj
  · congr 1; exact Fin.ext (by dsimp; omega)
  · have hj0 : j.1 = 0 ∨ j.1 = J := by have := j.isLt; omega
    rcases hj0 with hj0 | hjJ
    · rw [show j = ⟨0, Nat.zero_lt_succ J⟩ from Fin.ext hj0]; exact hz.1.symm
    · rw [show j = ⟨J, Nat.lt_succ_self J⟩ from Fin.ext hjJ]; exact hz.2.symm

/-- `dirichlet1DExtCLM` preserves the `ℓ_∞` norm. -/
@[simp] theorem norm_dirichlet1DExtCLM (J : ℕ) (v : Fin (J - 1) → ℝ) :
    ‖dirichlet1DExtCLM J v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j ↦ ?_
    rw [dirichlet1DExtCLM_apply]; split_ifs
    · exact norm_le_pi_norm v _
    · rw [norm_zero]; exact norm_nonneg v
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    have h := norm_le_pi_norm (dirichlet1DExtCLM J v) ⟨i.1 + 1, by omega⟩
    have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 < J := by omega
    have hval : dirichlet1DExtCLM J v ⟨i.1 + 1, by omega⟩ = v i := by
      rw [dirichlet1DExtCLM_apply, dite_eq_left_of_eq_true (eq_true h1)]; rfl
    rwa [hval] at h

/-- Interior dimension `gridCount J₀ k - 1` of the 1D Dirichlet MRF. -/
abbrev interp1DDirichletDim (J₀ k : ℕ) : ℕ := gridCount J₀ k - 1

/-- Detail dimension `gridCount J₀ k` of the 1D Dirichlet MRF. -/
abbrev interp1DDirichletDetailDim (J₀ k : ℕ) : ℕ := gridCount J₀ k

/-- Strict dimension increase `dim k < dim (k + 1)` in 1D Dirichlet MRF. -/
theorem interp1DDirichlet_dim_lt (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) : interp1DDirichletDim J₀ k < interp1DDirichletDim J₀ (k + 1) := by
  have hpos := gridCount_pos_of_pos (lt_of_lt_of_le ord.deg_pos hJ) k
  simp only [interp1DDirichletDim, gridCount_succ]; omega

/-- Exact dimension split `dim (k + 1) = dim k + detailDim k` in 1D Dirichlet MRF. -/
theorem interp1DDirichlet_dim_succ_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) :
    interp1DDirichletDim J₀ (k + 1) =
      interp1DDirichletDim J₀ k + interp1DDirichletDetailDim J₀ k := by
  have hpos := gridCount_pos_of_pos (lt_of_lt_of_le ord.deg_pos hJ) k
  simp only [interp1DDirichletDim, interp1DDirichletDetailDim, gridCount_succ]; omega

/-- 1D Dirichlet boundary-preserving interpolatory MRF (, lines 1236–1244):
acts on interior unknowns `Fin (gridCount J₀ k - 1) → ℝ` by zero-Dirichlet extension. -/
@[expose] noncomputable def interp1DDirichletMRF (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) : LinearMultiresolution where
  dim := interp1DDirichletDim J₀
  detailDim := interp1DDirichletDetailDim J₀
  dim_lt := interp1DDirichlet_dim_lt ord J₀ hJ
  dim_succ_eq := interp1DDirichlet_dim_succ_eq ord J₀ hJ
  decim k := (dirichlet1DResCLM (gridCount J₀ k)).comp
    ((interp1DDecim J₀ k).comp (dirichlet1DExtCLM (gridCount J₀ (k + 1))))
  pred k := (dirichlet1DResCLM (gridCount J₀ (k + 1))).comp
    ((interp1DPred ord J₀ hJ k).comp (dirichlet1DExtCLM (gridCount J₀ k)))
  extract k := (interp1DExtract ord J₀ hJ k).comp (dirichlet1DExtCLM (gridCount J₀ (k + 1)))
  liftDetail k := (dirichlet1DResCLM (gridCount J₀ (k + 1))).comp (interp1DLiftDetail J₀ k)
  decim_comp_pred k v := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [dirichlet1DExtCLM_res_of_isZeroBdry1D (interp1DPred_isZeroBdry1D ord J₀ hJ k
      (dirichlet1DExtCLM_isZeroBdry1D _ v)), interp1DDecim_comp_pred, dirichlet1DResCLM_ext]
  decim_comp_liftDetail k d := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [dirichlet1DExtCLM_res_of_isZeroBdry1D (interp1DLiftDetail_isZeroBdry1D J₀ k d),
      interp1DDecim_comp_liftDetail, map_zero]
  extract_comp_pred k v := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [dirichlet1DExtCLM_res_of_isZeroBdry1D (interp1DPred_isZeroBdry1D ord J₀ hJ k
      (dirichlet1DExtCLM_isZeroBdry1D _ v)), interp1DExtract_comp_pred]
  extract_comp_liftDetail k d := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [dirichlet1DExtCLM_res_of_isZeroBdry1D (interp1DLiftDetail_isZeroBdry1D J₀ k d),
      interp1DExtract_comp_liftDetail]
  reconstruct_eq k v := by
    simp only [ContinuousLinearMap.comp_apply]
    set Z := dirichlet1DExtCLM (gridCount J₀ (k + 1)) v
    rw [dirichlet1DExtCLM_res_of_isZeroBdry1D
        (interp1DDecim_isZeroBdry1D J₀ k (dirichlet1DExtCLM_isZeroBdry1D _ v)),
      ← map_add, interp1D_reconstruct_eq ord J₀ hJ k Z, dirichlet1DResCLM_ext]

/-- Zero-extension intertwines iterated prediction between `interp1DDirichletMRF` and
`interp1DMRF`. -/
theorem dirichlet1DExtCLM_predIter (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (v : Fin ((interp1DDirichletMRF ord J₀ hJ).dim ℓ) → ℝ) :
    dirichlet1DExtCLM (gridCount J₀ k) ((interp1DDirichletMRF ord J₀ hJ).predIter ℓ k hℓk v) =
      (interp1DMRF ord J₀ hJ).predIter ℓ k hℓk (dirichlet1DExtCLM (gridCount J₀ ℓ) v) := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    erw [DFunLike.congr_fun ((interp1DDirichletMRF ord J₀ hJ).predIter_self 0) v,
      DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_self 0) _]
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · erw [DFunLike.congr_fun ((interp1DDirichletMRF ord J₀ hJ).predIter_self (k + 1)) v,
        DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_self (k + 1)) _]
      rfl
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      erw [DFunLike.congr_fun ((interp1DDirichletMRF ord J₀ hJ).predIter_succ_right hℓk') v,
        DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_succ_right hℓk') _]
      change dirichlet1DExtCLM (gridCount J₀ (k + 1)) (dirichlet1DResCLM (gridCount J₀ (k + 1))
        (interp1DPred ord J₀ hJ k (dirichlet1DExtCLM (gridCount J₀ k)
          ((interp1DDirichletMRF ord J₀ hJ).predIter ℓ k hℓk' v)))) =
        interp1DPred ord J₀ hJ k ((interp1DMRF ord J₀ hJ).predIter ℓ k hℓk'
          (dirichlet1DExtCLM (gridCount J₀ ℓ) v))
      erw [ih hℓk', dirichlet1DExtCLM_res_of_isZeroBdry1D (interp1DPred_isZeroBdry1D ord J₀ hJ k
        (interp1DMRF_predIter_isZeroBdry1D ord J₀ hJ hℓk' (dirichlet1DExtCLM_isZeroBdry1D _ v)))]

private lemma dirichlet1DExtCLM_decim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (v : Fin ((interp1DDirichletMRF ord J₀ hJ).dim (k + 1)) → ℝ) :
    dirichlet1DExtCLM (gridCount J₀ k) ((interp1DDirichletMRF ord J₀ hJ).decim k v) =
      interp1DDecim J₀ k (dirichlet1DExtCLM (gridCount J₀ (k + 1)) v) := by
  change dirichlet1DExtCLM (gridCount J₀ k) (dirichlet1DResCLM (gridCount J₀ k)
    (interp1DDecim J₀ k (dirichlet1DExtCLM (gridCount J₀ (k + 1)) v))) = _
  exact dirichlet1DExtCLM_res_of_isZeroBdry1D (interp1DDecim_isZeroBdry1D J₀ k
    (dirichlet1DExtCLM_isZeroBdry1D _ v))

/-- Zero-extension intertwines iterated decimation between `interp1DDirichletMRF` and
`interp1DMRF`. -/
theorem dirichlet1DExtCLM_decimIter (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k ≤ L) (v : Fin ((interp1DDirichletMRF ord J₀ hJ).dim L) → ℝ) :
    dirichlet1DExtCLM (gridCount J₀ k) ((interp1DDirichletMRF ord J₀ hJ).decimIter k L hkL v) =
      (interp1DMRF ord J₀ hJ).decimIter k L hkL (dirichlet1DExtCLM (gridCount J₀ L) v) := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkL
    erw [DFunLike.congr_fun ((interp1DDirichletMRF ord J₀ hJ).decimIter_self 0) v,
      DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).decimIter_self 0) _]
    rfl
  | succ L ih =>
    rcases eq_or_lt_of_le hkL with rfl | hlt
    · erw [DFunLike.congr_fun ((interp1DDirichletMRF ord J₀ hJ).decimIter_self (L + 1)) v,
        DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).decimIter_self (L + 1)) _]
      rfl
    · have hkL' : k ≤ L := Nat.lt_succ_iff.mp hlt
      erw [DFunLike.congr_fun ((interp1DDirichletMRF ord J₀ hJ).decimIter_succ_right hkL') v,
        DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).decimIter_succ_right hkL') _,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih hkL']
      exact congrArg ((interp1DMRF ord J₀ hJ).decimIter k L hkL')
        (dirichlet1DExtCLM_decim ord J₀ hJ L v)

/-- Detail maps of `interp1DDirichletMRF` agree with those of `interp1DMRF` via zero-extension. -/
theorem interp1DDirichlet_detailMap_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {r L : ℕ} (hrL : r + 1 ≤ L) (v : Fin ((interp1DDirichletMRF ord J₀ hJ).dim L) → ℝ) :
    (interp1DDirichletMRF ord J₀ hJ).detailMap r L hrL v =
      (interp1DMRF ord J₀ hJ).detailMap r L hrL (dirichlet1DExtCLM (gridCount J₀ L) v) := by
  erw [LinearMultiresolution.detailMap_apply, LinearMultiresolution.detailMap_apply]
  change (interp1DExtract ord J₀ hJ r) (dirichlet1DExtCLM (gridCount J₀ (r + 1))
    ((interp1DDirichletMRF ord J₀ hJ).decimIter (r + 1) L hrL v)) =
    (interp1DExtract ord J₀ hJ r) ((interp1DMRF ord J₀ hJ).decimIter (r + 1) L hrL
      (dirichlet1DExtCLM (gridCount J₀ L) v))
  rw [dirichlet1DExtCLM_decimIter]

/-- Property S holds unconditionally for `interp1DDirichletMRF ord J₀ hJ`. -/
theorem interp1DDirichletMRF_hasPropertyS (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) :
    ∃ d₂ : ℝ, 0 < d₂ ∧ (interp1DDirichletMRF ord J₀ hJ).HasPropertyS 1 d₂ := by
  obtain ⟨d₂, hd₂, hS⟩ := interp1DMRF_hasPropertyS ord J₀ hJ
  have hS_b := ((LinearMultiresolution.hasPropertyS_iff _ _ _).mp hS).2.2
  refine ⟨d₂, hd₂, (LinearMultiresolution.hasPropertyS_iff _ _ _).mpr ⟨zero_lt_one, hd₂, ?_⟩⟩
  intro ℓ k hlt hℓk v
  have h := hS_b ℓ k hlt hℓk (dirichlet1DExtCLM (gridCount J₀ ℓ) v)
  erw [← dirichlet1DExtCLM_predIter, norm_dirichlet1DExtCLM, norm_dirichlet1DExtCLM] at h
  exact h

/-- Lifting bound `‖liftDetail r d‖ ≤ ‖d‖` for `interp1DDirichletMRF`. -/
theorem interp1DDirichlet_liftDetail_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (r : ℕ) (d : Fin ((interp1DDirichletMRF ord J₀ hJ).detailDim r) → ℝ) :
    ‖(interp1DDirichletMRF ord J₀ hJ).liftDetail r d‖ ≤ ‖d‖ := by
  change ‖dirichlet1DResCLM (gridCount J₀ (r + 1)) (interp1DLiftDetail J₀ r d)‖ ≤ ‖d‖
  rw [← norm_dirichlet1DExtCLM, dirichlet1DExtCLM_res_of_isZeroBdry1D
    (interp1DLiftDetail_isZeroBdry1D J₀ r d)]
  exact interp1DLiftDetail_norm_le J₀ r d

end Dirichlet1D

section Dirichlet2D

/-- Boundary-zero predicate on 2D grid functions `Fin (J + 1) × Fin (J + 1) → ℝ`. -/
def IsZeroBdry2D (J : ℕ) (G : Fin (J + 1) × Fin (J + 1) → ℝ) : Prop :=
  ∀ i j : Fin (J + 1), (i.1 = 0 ∨ i.1 = J ∨ j.1 = 0 ∨ j.1 = J) → G (i, j) = 0

/-- Grid-level 2D prediction preserves boundary vanishing. -/
theorem interp2DPredGrid_isZeroBdry2D (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    {G : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ}
    (hG : IsZeroBdry2D (gridCount J₀ k) G) :
    IsZeroBdry2D (gridCount J₀ (k + 1)) (interp2DPredGrid ord J₀ hJ k G) := by
  have hgc := gridCount_succ J₀ k
  let J := gridCount J₀ k
  let Gx := tensorAxis1 (interp1DPred ord J₀ hJ k) (J + 1) G
  have hGx_x : ∀ j : Fin (J + 1), Gx (⟨0, Nat.zero_lt_succ _⟩, j) = 0 ∧
      Gx (⟨gridCount J₀ (k + 1), Nat.lt_succ_self _⟩, j) = 0 := fun j ↦ by
    have h1 : IsZeroBdry1D J (fun i' ↦ G (i', j)) :=
      ⟨hG ⟨0, _⟩ j (Or.inl rfl), hG ⟨J, _⟩ j (Or.inr (Or.inl rfl))⟩
    have hp := interp1DPred_isZeroBdry1D ord J₀ hJ k h1
    exact ⟨by dsimp only [Gx]; rw [tensorAxis1_apply]; exact hp.1,
      by dsimp only [Gx]; rw [tensorAxis1_apply]; exact hp.2⟩
  have hGx_y : ∀ a : Fin (gridCount J₀ (k + 1) + 1),
      Gx (a, ⟨0, Nat.zero_lt_succ _⟩) = 0 ∧ Gx (a, ⟨J, Nat.lt_succ_self _⟩) = 0 := fun a ↦ by
    have hz0 : (fun i' ↦ G (i', ⟨0, Nat.zero_lt_succ _⟩)) = 0 :=
      funext fun i' ↦ hG i' ⟨0, _⟩ (Or.inr (Or.inr (Or.inl rfl)))
    have hzJ : (fun i' ↦ G (i', ⟨J, Nat.lt_succ_self _⟩)) = 0 :=
      funext fun i' ↦ hG i' ⟨J, _⟩ (Or.inr (Or.inr (Or.inr rfl)))
    exact ⟨by dsimp only [Gx]; rw [tensorAxis1_apply, hz0, map_zero, Pi.zero_apply],
      by dsimp only [Gx]; rw [tensorAxis1_apply, hzJ, map_zero, Pi.zero_apply]⟩
  intro a b hab
  rw [interp2DPredGrid_def, ContinuousLinearMap.comp_apply]
  change tensorAxis2 (gridCount J₀ (k + 1) + 1) (interp1DPred ord J₀ hJ k) Gx (a, b) = 0
  rw [tensorAxis2_apply]
  rcases hab with ha0 | haJ | hb0 | hbJ
  · have hzero : (fun j' ↦ Gx (a, j')) = 0 := funext fun j' ↦ by
      rw [show a = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext ha0]; exact (hGx_x j').1
    rw [hzero, map_zero, Pi.zero_apply]
  · have hzero : (fun j' ↦ Gx (a, j')) = 0 := funext fun j' ↦ by
      rw [show a = ⟨gridCount J₀ (k + 1), Nat.lt_succ_self _⟩ from Fin.ext haJ]; exact (hGx_x j').2
    rw [hzero, map_zero, Pi.zero_apply]
  · have hp := interp1DPred_isZeroBdry1D ord J₀ hJ k (z := fun j' ↦ Gx (a, j'))
      ⟨(hGx_y a).1, (hGx_y a).2⟩
    rw [show b = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext hb0]; exact hp.1
  · have hp := interp1DPred_isZeroBdry1D ord J₀ hJ k (z := fun j' ↦ Gx (a, j'))
      ⟨(hGx_y a).1, (hGx_y a).2⟩
    rw [show b = ⟨gridCount J₀ (k + 1), Nat.lt_succ_self _⟩ from Fin.ext hbJ]; exact hp.2

/-- Iterated 2D prediction preserves boundary vanishing across all levels `ℓ ≤ k`. -/
theorem interp2DMRF_predIter_isZeroBdry2D (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) {z : Fin ((interp2DMRF ord J₀ hJ).dim ℓ) → ℝ}
    (hz : IsZeroBdry2D (gridCount J₀ ℓ) (interp2DToGrid J₀ ℓ z)) :
    IsZeroBdry2D (gridCount J₀ k)
      (interp2DToGrid J₀ k ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk z)) := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    erw [DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_self 0) z]
    exact hz
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · erw [DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_self (k + 1)) z]
      exact hz
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep : (interp2DMRF ord J₀ hJ).predIter ℓ (k + 1) hℓk z =
          interp2DPred ord J₀ hJ k ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk' z) :=
        DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_succ_right hℓk') z
      erw [hstep, interp2DToGrid_interp2DPred]
      exact interp2DPredGrid_isZeroBdry2D ord J₀ hJ k (ih hℓk')

/-- **MINS Boundary Invariance (, lines 1504–1509)**: starting from
`minsInitGuess` at level `L`, any MR/OPT iterate sequence (`0 ≤ m ≤ L + 1`) with boundary-zero
steps satisfies the Dirichlet boundary condition `minsBC` at all nodes of `∂[0, 1]^2`. -/
theorem mins_mrOptIter_boundary (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (L : ℕ)
    {step : (k : ℕ) → k ≤ L → Fin ((interp2DMRF ord J₀ hJ).dim k) → ℝ}
    (hstep : ∀ (k : ℕ) (hkL : k ≤ L), IsZeroBdry2D (gridCount J₀ k)
      (interp2DToGrid J₀ k (step k hkL)))
    {m : ℕ} (hm : m ≤ L + 1) (p : Fin (gridCount J₀ L + 1) × Fin (gridCount J₀ L + 1))
    (hp : p.1.1 = 0 ∨ p.1.1 = gridCount J₀ L ∨ p.2.1 = 0 ∨ p.2.1 = gridCount J₀ L) :
    let zBar := (interp2DToGrid J₀ L).symm (minsInitGuess (gridCount J₀ L))
    interp2DToGrid J₀ L (mrOptIter (interp2DMRF ord J₀ hJ) L zBar step m) p =
      minsBC (((p.1 : ℝ) / gridCount J₀ L), ((p.2 : ℝ) / gridCount J₀ L)) := by
  intro zBar
  have h1JL : 1 ≤ gridCount J₀ L :=
    le_trans ord.deg_pos (hJ.trans (le_gridCount J₀ L))
  have hm_bdry : ∀ n ≤ L + 1,
      interp2DToGrid J₀ L (mrOptIter (interp2DMRF ord J₀ hJ) L zBar step n) p =
        interp2DToGrid J₀ L zBar p := by
    intro n hn
    induction n with
    | zero => erw [mrOptIter_zero]
    | succ n ih =>
      have hnL : n ≤ L := Nat.le_of_lt_succ hn
      erw [mrOptIter_succ (interp2DMRF ord J₀ hJ) L zBar step hnL, map_add, Pi.add_apply,
        interp2DMRF_predIter_isZeroBdry2D ord J₀ hJ hnL (hstep n hnL) p.1 p.2 hp,
        add_zero, ih (hnL.trans L.le_succ)]
  rw [hm_bdry m hm]
  simp only [zBar, ContinuousLinearEquiv.apply_symm_apply]
  exact minsInitGuess_boundary (gridCount J₀ L) h1JL p hp

/-- Interior index type for 2D Dirichlet multiresolution details at level `k`. -/
abbrev Interp2DDirichletDetailIdx (J : ℕ) : Type :=
  (Fin J × Fin (J - 1)) ⊕ (Fin (J - 1) × Fin J) ⊕ (Fin J × Fin J)

/-- Dimension `(J_k - 1) * (J_k - 1)` of the 2D Dirichlet interior space at level `k`. -/
abbrev interp2DDirichletDim (J₀ k : ℕ) : ℕ :=
  (gridCount J₀ k - 1) * (gridCount J₀ k - 1)

/-- Detail dimension of the 2D Dirichlet interior MRF at level `k`. -/
abbrev interp2DDirichletDetailDim (J₀ k : ℕ) : ℕ :=
  interp2DDirichletDim J₀ (k + 1) - interp2DDirichletDim J₀ k

/-- Strict dimension increase `dim k < dim (k + 1)` in 2D Dirichlet MRF. -/
theorem interp2DDirichlet_dim_lt (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) : interp2DDirichletDim J₀ k < interp2DDirichletDim J₀ (k + 1) := by
  have hpos := gridCount_pos_of_pos (lt_of_lt_of_le ord.deg_pos hJ) k
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simp only [interp2DDirichletDim, gridCount_succ, hm, Nat.succ_eq_add_one]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega]
  nlinarith

/-- Exact dimension split `dim (k + 1) = dim k + detailDim k` in 2D Dirichlet MRF. -/
theorem interp2DDirichlet_dim_succ_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) :
    interp2DDirichletDim J₀ (k + 1) =
      interp2DDirichletDim J₀ k + interp2DDirichletDetailDim J₀ k := by
  have hlt := interp2DDirichlet_dim_lt ord J₀ hJ k
  simp only [interp2DDirichletDetailDim]; omega

private theorem interp2DDirichletDetailDim_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) :
    let J := gridCount J₀ k
    interp2DDirichletDetailDim J₀ k = J * (J - 1) + ((J - 1) * J + J * J) := by
  have hpos := gridCount_pos_of_pos (lt_of_lt_of_le ord.deg_pos hJ) k
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  dsimp only
  simp only [interp2DDirichletDetailDim, interp2DDirichletDim, gridCount_succ, hm,
    Nat.succ_eq_add_one]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega,
    show (2 * m + 1) * (2 * m + 1) =
      m * m + ((m + 1) * m + (m * (m + 1) + (m + 1) * (m + 1))) by ring,
    Nat.add_sub_cancel_left]

/-- Equivalence between `Interp2DDirichletDetailIdx (gridCount J₀ k)` and
`Fin (interp2DDirichletDetailDim J₀ k)`. -/
def interp2DDirichletDetailIdxEquiv (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    Interp2DDirichletDetailIdx (gridCount J₀ k) ≃ Fin (interp2DDirichletDetailDim J₀ k) :=
  let J := gridCount J₀ k
  let e₁ : (Fin (J - 1) × Fin J) ⊕ (Fin J × Fin J) ≃ Fin ((J - 1) * J + J * J) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let e₂ : Interp2DDirichletDetailIdx J ≃ Fin (J * (J - 1) + ((J - 1) * J + J * J)) :=
    (Equiv.sumCongr finProdFinEquiv e₁).trans finSumFinEquiv
  e₂.trans (finCongr (interp2DDirichletDetailDim_eq ord J₀ hJ k).symm)

private def dirichletDetailToFull {J : ℕ} (hJ : 1 ≤ J) :
    Interp2DDirichletDetailIdx J → Interp2DDetailIdx J
  | Sum.inl (i, j) => Sum.inl (i, ⟨j.1 + 1, by omega⟩)
  | Sum.inr (Sum.inl (i, j)) => Sum.inr (Sum.inl (⟨i.1 + 1, by omega⟩, j))
  | Sum.inr (Sum.inr (i, j)) => Sum.inr (Sum.inr (i, j))

private def fullDetailToDirichlet {J : ℕ} :
    Interp2DDetailIdx J → Option (Interp2DDirichletDetailIdx J)
  | Sum.inl (i, j) => if h : 1 ≤ j.1 ∧ j.1 < J then some (Sum.inl (i, ⟨j.1 - 1, by omega⟩))
      else none
  | Sum.inr (Sum.inl (i, j)) =>
      if h : 1 ≤ i.1 ∧ i.1 < J then some (Sum.inr (Sum.inl (⟨i.1 - 1, by omega⟩, j))) else none
  | Sum.inr (Sum.inr (i, j)) => some (Sum.inr (Sum.inr (i, j)))

private theorem fullDetailToDirichlet_toFull {J : ℕ} (hJ : 1 ≤ J)
    (idx : Interp2DDirichletDetailIdx J) :
    fullDetailToDirichlet (dirichletDetailToFull hJ idx) = some idx := by
  rcases idx with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> simp [dirichletDetailToFull, fullDetailToDirichlet]
  · simp [show 1 ≤ j.1 + 1 ∧ j.1 + 1 < J by omega]
  · simp [show 1 ≤ i.1 + 1 ∧ i.1 + 1 < J by omega]

private theorem dirichletDetailToFull_of_eq_some {J : ℕ} (hJ : 1 ≤ J)
    {idxF : Interp2DDetailIdx J} {idxD : Interp2DDirichletDetailIdx J}
    (h : fullDetailToDirichlet idxF = some idxD) :
    dirichletDetailToFull hJ idxD = idxF := by
  rcases idxF with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> simp only [fullDetailToDirichlet] at h
  · split_ifs at h with hj; cases h
    dsimp [dirichletDetailToFull]; congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  · split_ifs at h with hi; cases h
    dsimp [dirichletDetailToFull]
    exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
  · cases h; rfl

private theorem isBoundary_detailToFine_iff (J₀ k : ℕ)
    (idxF : Interp2DDetailIdx (gridCount J₀ k)) :
    let p := interp2DDetailToFine J₀ k idxF
    (p.1.1 = 0 ∨ p.1.1 = gridCount J₀ (k + 1) ∨ p.2.1 = 0 ∨ p.2.1 = gridCount J₀ (k + 1)) ↔
      fullDetailToDirichlet idxF = none := by
  have hgc := gridCount_succ J₀ k
  rcases idxF with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  · dsimp only
    rw [interp2DDetailToFine_inl]
    dsimp only [fullDetailToDirichlet]
    rw [hgc]
    have := i.isLt; have := j.isLt
    split_ifs
    · exact iff_of_false (by rintro (h | h | h | h) <;> omega) (fun h0 ↦ by cases h0)
    · exact iff_of_true (by omega) rfl
  · dsimp only
    rw [interp2DDetailToFine_inr_inl]
    dsimp only [fullDetailToDirichlet]
    rw [hgc]
    have := i.isLt; have := j.isLt
    split_ifs
    · exact iff_of_false (by rintro (h | h | h | h) <;> omega) (fun h0 ↦ by cases h0)
    · exact iff_of_true (by omega) rfl
  · dsimp only
    rw [interp2DDetailToFine_inr_inr]
    dsimp only [fullDetailToDirichlet]
    rw [hgc]
    have := i.isLt; have := j.isLt
    exact iff_of_false (by omega) (fun h0 ↦ by cases h0)

/-- Grid-level 2D zero-Dirichlet extension `Fin (J - 1) × Fin (J - 1) → ℝ` into
`Fin (J + 1) × Fin (J + 1) → ℝ`. -/
noncomputable def dirichlet2DExtGrid (J : ℕ) :
    (Fin (J - 1) × Fin (J - 1) → ℝ) →L[ℝ] (Fin (J + 1) × Fin (J + 1) → ℝ) :=
  ContinuousLinearMap.pi fun p : Fin (J + 1) × Fin (J + 1) ↦
    if h : 1 ≤ p.1.1 ∧ p.1.1 < J ∧ 1 ≤ p.2.1 ∧ p.2.1 < J then
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin (J - 1) × Fin (J - 1)) (φ := fun _ ↦ ℝ)
        (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩)
    else 0

/-- Evaluation of `dirichlet2DExtGrid`. -/
@[simp] theorem dirichlet2DExtGrid_apply (J : ℕ) (v : Fin (J - 1) × Fin (J - 1) → ℝ)
    (p : Fin (J + 1) × Fin (J + 1)) :
    dirichlet2DExtGrid J v p = if h : 1 ≤ p.1.1 ∧ p.1.1 < J ∧ 1 ≤ p.2.1 ∧ p.2.1 < J then
      v (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩) else 0 := by
  rw [dirichlet2DExtGrid, ContinuousLinearMap.pi_apply]; split_ifs <;> rfl

/-- Grid-level 2D restriction from `Fin (J + 1) × Fin (J + 1) → ℝ` to interior nodes. -/
noncomputable def dirichlet2DResGrid (J : ℕ) :
    (Fin (J + 1) × Fin (J + 1) → ℝ) →L[ℝ] (Fin (J - 1) × Fin (J - 1) → ℝ) :=
  ContinuousLinearMap.pi fun p : Fin (J - 1) × Fin (J - 1) ↦
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (J + 1) × Fin (J + 1)) (φ := fun _ ↦ ℝ)
      (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)

/-- Evaluation of `dirichlet2DResGrid`. -/
@[simp] theorem dirichlet2DResGrid_apply (J : ℕ) (G : Fin (J + 1) × Fin (J + 1) → ℝ)
    (p : Fin (J - 1) × Fin (J - 1)) :
    dirichlet2DResGrid J G p = G (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) := by rfl

private theorem dirichlet2DExtGrid_isZeroBdry2D (J : ℕ) (v : Fin (J - 1) × Fin (J - 1) → ℝ) :
    IsZeroBdry2D J (dirichlet2DExtGrid J v) := by
  intro i j hij; rw [dirichlet2DExtGrid_apply]; split_ifs with h
  · dsimp only at h; omega
  · rfl

private theorem dirichlet2DResGrid_ext (J : ℕ) (v : Fin (J - 1) × Fin (J - 1) → ℝ) :
    dirichlet2DResGrid J (dirichlet2DExtGrid J v) = v := by
  ext ⟨i, j⟩; simp only [dirichlet2DResGrid_apply, dirichlet2DExtGrid_apply]
  have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 < J ∧ 1 ≤ j.1 + 1 ∧ j.1 + 1 < J := by omega
  simp only [h1]
  exact congrArg v (Prod.ext (Fin.ext (by dsimp)) (Fin.ext (by dsimp)))

private theorem dirichlet2DExtGrid_res_of_isZeroBdry2D {J : ℕ}
    {G : Fin (J + 1) × Fin (J + 1) → ℝ} (hG : IsZeroBdry2D J G) :
    dirichlet2DExtGrid J (dirichlet2DResGrid J G) = G := by
  ext ⟨a, b⟩; simp only [dirichlet2DExtGrid_apply, dirichlet2DResGrid_apply]
  split_ifs with hab
  · congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · have hbd : a.1 = 0 ∨ a.1 = J ∨ b.1 = 0 ∨ b.1 = J := by
      have := a.isLt; have := b.isLt; omega
    exact (hG a b hbd).symm

/-- Flat 2D zero-Dirichlet extension from `Fin (interp2DDirichletDim J₀ k) → ℝ` to
`Fin (interp2DDim J₀ k) → ℝ`. -/
noncomputable def dirichlet2DExt (J₀ k : ℕ) :
    (Fin (interp2DDirichletDim J₀ k) → ℝ) →L[ℝ] (Fin (interp2DDim J₀ k) → ℝ) :=
  ((interp2DToGrid J₀ k).symm.toContinuousLinearMap).comp
    ((dirichlet2DExtGrid (gridCount J₀ k)).comp
      ((reindexPiCLE finProdFinEquiv).toContinuousLinearMap))

/-- Flat 2D interior restriction from `Fin (interp2DDim J₀ k) → ℝ` to
`Fin (interp2DDirichletDim J₀ k) → ℝ`. -/
noncomputable def dirichlet2DRes (J₀ k : ℕ) :
    (Fin (interp2DDim J₀ k) → ℝ) →L[ℝ] (Fin (interp2DDirichletDim J₀ k) → ℝ) :=
  ((reindexPiCLE finProdFinEquiv).symm.toContinuousLinearMap).comp
    ((dirichlet2DResGrid (gridCount J₀ k)).comp (interp2DToGrid J₀ k).toContinuousLinearMap)

/-- `dirichlet2DExt` preserves the `ℓ_∞` norm. -/
@[simp] theorem norm_dirichlet2DExt (J₀ k : ℕ) (v : Fin (interp2DDirichletDim J₀ k) → ℝ) :
    ‖dirichlet2DExt J₀ k v‖ = ‖v‖ := by
  simp only [dirichlet2DExt, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, norm_interp2DToGrid_symm]
  have h1 : ‖dirichlet2DExtGrid (gridCount J₀ k) (reindexPiCLE finProdFinEquiv v)‖ =
      ‖reindexPiCLE finProdFinEquiv v‖ := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun p ↦ ?_
      rw [dirichlet2DExtGrid_apply]; split_ifs
      · exact norm_le_pi_norm _ _
      · rw [norm_zero]; exact norm_nonneg _
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨i, j⟩ ↦ ?_
      have h := norm_le_pi_norm (dirichlet2DExtGrid (gridCount J₀ k)
        (reindexPiCLE finProdFinEquiv v)) (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)
      have h1' : 1 ≤ i.1 + 1 ∧ i.1 + 1 < gridCount J₀ k ∧
          1 ≤ j.1 + 1 ∧ j.1 + 1 < gridCount J₀ k := by omega
      have hval : dirichlet2DExtGrid (gridCount J₀ k) (reindexPiCLE finProdFinEquiv v)
          (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩) =
          reindexPiCLE finProdFinEquiv v (i, j) := by
        rw [dirichlet2DExtGrid_apply, dite_eq_left_of_eq_true (eq_true h1')]; rfl
      rwa [hval] at h
  rw [h1, norm_reindexPiCLE]

/-- Zero-extension of 2D Dirichlet interior detail coefficients to full 2D detail coefficients. -/
noncomputable def dirichlet2DDetailExt (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) : (Fin (interp2DDirichletDetailDim J₀ k) → ℝ) →L[ℝ]
      (Fin (interp2DDetailDim J₀ k) → ℝ) :=
  ((interp2DDetailCLE J₀ k).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun idxF : Interp2DDetailIdx (gridCount J₀ k) ↦
      match fullDetailToDirichlet idxF with
      | none => 0
      | some idxD => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idxD).comp
      ((reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k)).toContinuousLinearMap))

/-- Definitional unfolding of `dirichlet2DDetailExt`. -/
theorem dirichlet2DDetailExt_def (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (d : Fin (interp2DDirichletDetailDim J₀ k) → ℝ) :
    interp2DDetailCLE J₀ k (dirichlet2DDetailExt ord J₀ hJ k d) = fun idxF ↦
      match idxF with
      | Sum.inl (i, j) => if h : 1 ≤ j.1 ∧ j.1 < gridCount J₀ k then
          reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k) d
            (Sum.inl (i, ⟨j.1 - 1, by omega⟩))
        else 0
      | Sum.inr (Sum.inl (i, j)) => if h : 1 ≤ i.1 ∧ i.1 < gridCount J₀ k then
          reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k) d
            (Sum.inr (Sum.inl (⟨i.1 - 1, by omega⟩, j)))
        else 0
      | Sum.inr (Sum.inr (i, j)) =>
          reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k) d
            (Sum.inr (Sum.inr (i, j))) := by
  ext idxF
  simp only [dirichlet2DDetailExt, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.pi_apply]
  rcases idxF with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> dsimp only [fullDetailToDirichlet]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · simp

private theorem dirichlet2DDetailExt_apply (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (d : Fin (interp2DDirichletDetailDim J₀ k) → ℝ)
    (idxF : Interp2DDetailIdx (gridCount J₀ k)) :
    interp2DDetailCLE J₀ k (dirichlet2DDetailExt ord J₀ hJ k d) idxF =
      match fullDetailToDirichlet idxF with
      | none => 0
      | some idxD => reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k) d idxD := by
  simp only [dirichlet2DDetailExt, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.pi_apply]
  cases fullDetailToDirichlet idxF <;> simp

/-- Restriction of full 2D detail coefficients to 2D Dirichlet interior detail coefficients. -/
noncomputable def dirichlet2DDetailRes (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) : (Fin (interp2DDetailDim J₀ k) → ℝ) →L[ℝ]
      (Fin (interp2DDirichletDetailDim J₀ k) → ℝ) :=
  let h1 : 1 ≤ gridCount J₀ k := le_trans ord.deg_pos (hJ.trans (le_gridCount J₀ k))
  ((reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k)).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun idxD : Interp2DDirichletDetailIdx (gridCount J₀ k) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (dirichletDetailToFull h1 idxD)).comp
      (interp2DDetailCLE J₀ k).toContinuousLinearMap)

/-- Evaluation of `dirichlet2DDetailRes` on the three detail components. -/
theorem dirichlet2DDetailRes_def (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (d : Fin (interp2DDetailDim J₀ k) → ℝ) :
    reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k)
        (dirichlet2DDetailRes ord J₀ hJ k d) =
      let h1 : 1 ≤ gridCount J₀ k := le_trans ord.deg_pos (hJ.trans (le_gridCount J₀ k))
      fun idxD ↦ match idxD with
      | Sum.inl (i, j) => interp2DDetailCLE J₀ k d (Sum.inl (i, ⟨j.1 + 1, by omega⟩))
      | Sum.inr (Sum.inl (i, j)) =>
          interp2DDetailCLE J₀ k d (Sum.inr (Sum.inl (⟨i.1 + 1, by omega⟩, j)))
      | Sum.inr (Sum.inr (i, j)) => interp2DDetailCLE J₀ k d (Sum.inr (Sum.inr (i, j))) := by
  ext idxD
  simp only [dirichlet2DDetailRes, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
  rcases idxD with ⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl

private theorem dirichlet2DDetailRes_apply (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (d : Fin (interp2DDetailDim J₀ k) → ℝ)
    (idxD : Interp2DDirichletDetailIdx (gridCount J₀ k)) :
    reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k)
        (dirichlet2DDetailRes ord J₀ hJ k d) idxD =
      let h1 : 1 ≤ gridCount J₀ k := le_trans ord.deg_pos (hJ.trans (le_gridCount J₀ k))
      interp2DDetailCLE J₀ k d (dirichletDetailToFull h1 idxD) := by
  simp only [dirichlet2DDetailRes, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

/-- `dirichlet2DExt` vanishes on the discrete boundary. -/
theorem dirichlet2DExt_isZeroBdry2D (J₀ k : ℕ) (v : Fin (interp2DDirichletDim J₀ k) → ℝ) :
    IsZeroBdry2D (gridCount J₀ k) (interp2DToGrid J₀ k (dirichlet2DExt J₀ k v)) := by
  simp only [dirichlet2DExt, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact dirichlet2DExtGrid_isZeroBdry2D _ _

/-- `dirichlet2DRes` is a left inverse to `dirichlet2DExt`. -/
theorem dirichlet2DRes_ext (J₀ k : ℕ) (v : Fin (interp2DDirichletDim J₀ k) → ℝ) :
    dirichlet2DRes J₀ k (dirichlet2DExt J₀ k v) = v := by
  simp only [dirichlet2DRes, dirichlet2DExt, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    dirichlet2DResGrid_ext, ContinuousLinearEquiv.symm_apply_apply]

/-- `dirichlet2DExt` recovers any vector satisfying `IsZeroBdry2D` from its interior
restriction. -/
theorem dirichlet2DExt_res_of_isZeroBdry2D {J₀ k : ℕ} {z : Fin (interp2DDim J₀ k) → ℝ}
    (hz : IsZeroBdry2D (gridCount J₀ k) (interp2DToGrid J₀ k z)) :
    dirichlet2DExt J₀ k (dirichlet2DRes J₀ k z) = z := by
  apply (interp2DToGrid J₀ k).injective
  simp only [dirichlet2DExt, dirichlet2DRes, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact dirichlet2DExtGrid_res_of_isZeroBdry2D hz

/-- 2D decimation preserves vanishing boundary values. -/
theorem interp2DDecim_isZeroBdry2D (J₀ k : ℕ) {z : Fin (interp2DDim J₀ (k + 1)) → ℝ}
    (hz : IsZeroBdry2D (gridCount J₀ (k + 1)) (interp2DToGrid J₀ (k + 1) z)) :
    IsZeroBdry2D (gridCount J₀ k) (interp2DToGrid J₀ k (interp2DDecim J₀ k z)) := by
  have hgc := gridCount_succ J₀ k
  intro i j hij
  rw [interp2DToGrid_interp2DDecim, interp2DDecimGrid_apply]
  apply hz
  rcases hij with hi0 | hiJ | hj0 | hjJ
  · exact Or.inl (by simp [hi0])
  · exact Or.inr (Or.inl (by simp [hiJ, hgc]))
  · exact Or.inr (Or.inr (Or.inl (by simp [hj0])))
  · exact Or.inr (Or.inr (Or.inr (by simp [hjJ, hgc])))

/-- 2D lifted interior details vanish on the discrete boundary. -/
theorem interp2DLiftDetail_dirichletExt_isZeroBdry2D (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) (k : ℕ) (d : Fin (interp2DDirichletDetailDim J₀ k) → ℝ) :
    IsZeroBdry2D (gridCount J₀ (k + 1)) (interp2DToGrid J₀ (k + 1)
      (interp2DLiftDetail J₀ k (dirichlet2DDetailExt ord J₀ hJ k d))) := by
  intro a b hab
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hgc := gridCount_succ J₀ k
  rw [interp2DToGrid_interp2DLiftDetail]
  by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0
  · let i : Fin (gridCount J₀ k + 1) := ⟨a.1 / 2, by omega⟩
    let j : Fin (gridCount J₀ k + 1) := ⟨b.1 / 2, by omega⟩
    rw [show a = ⟨2 * i.1, by have := i.isLt; omega⟩ from Fin.ext (by dsimp [i]; omega),
      show b = ⟨2 * j.1, by have := j.isLt; omega⟩ from Fin.ext (by dsimp [j]; omega),
      interp2DLiftDetailGrid_even]
  · let idxF : Interp2DDetailIdx (gridCount J₀ k) :=
      Sum.inr (Sum.inl (⟨a.1 / 2, by omega⟩, ⟨b.1 / 2, by omega⟩))
    have hp : (a, b) = interp2DDetailToFine J₀ k idxF :=
      Prod.ext (Fin.ext (by simp only [idxF, interp2DDetailToFine_inr_inl]; omega))
        (Fin.ext (by simp only [idxF, interp2DDetailToFine_inr_inl]; omega))
    have hnone : fullDetailToDirichlet idxF = none :=
      (isBoundary_detailToFine_iff J₀ k idxF).mp (by simpa only [← hp] using hab)
    rw [hp, interp2DLiftDetailGrid_toFine]
    simp only [dirichlet2DDetailExt, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.pi_apply, hnone, zero_apply]
  · let idxF : Interp2DDetailIdx (gridCount J₀ k) :=
      Sum.inl (⟨a.1 / 2, by omega⟩, ⟨b.1 / 2, by omega⟩)
    have hp : (a, b) = interp2DDetailToFine J₀ k idxF :=
      Prod.ext (Fin.ext (by simp only [idxF, interp2DDetailToFine_inl]; omega))
        (Fin.ext (by simp only [idxF, interp2DDetailToFine_inl]; omega))
    have hnone : fullDetailToDirichlet idxF = none :=
      (isBoundary_detailToFine_iff J₀ k idxF).mp (by simpa only [← hp] using hab)
    rw [hp, interp2DLiftDetailGrid_toFine]
    simp only [dirichlet2DDetailExt, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.pi_apply, hnone, zero_apply]
  · omega

/-- `dirichlet2DDetailRes` is a left inverse to `dirichlet2DDetailExt`. -/
theorem dirichlet2DDetailRes_ext (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (d : Fin (interp2DDirichletDetailDim J₀ k) → ℝ) :
    dirichlet2DDetailRes ord J₀ hJ k (dirichlet2DDetailExt ord J₀ hJ k d) = d := by
  have h1 : 1 ≤ gridCount J₀ k := le_trans ord.deg_pos (hJ.trans (le_gridCount J₀ k))
  apply (reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ k)).injective
  ext idxD
  simp only [dirichlet2DDetailRes, dirichlet2DDetailExt, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, fullDetailToDirichlet_toFull h1]

/-- `dirichlet2DDetailExt` recovers extracted details on boundary-zero 2D vectors. -/
theorem dirichlet2DDetailExt_res_extract (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) {z : Fin (interp2DDim J₀ (k + 1)) → ℝ}
    (hz : IsZeroBdry2D (gridCount J₀ (k + 1)) (interp2DToGrid J₀ (k + 1) z)) :
    dirichlet2DDetailExt ord J₀ hJ k
        (dirichlet2DDetailRes ord J₀ hJ k (interp2DExtract ord J₀ hJ k z)) =
      interp2DExtract ord J₀ hJ k z := by
  have h1 : 1 ≤ gridCount J₀ k := le_trans ord.deg_pos (hJ.trans (le_gridCount J₀ k))
  apply (interp2DDetailCLE J₀ k).injective
  ext idxF
  simp only [dirichlet2DDetailExt, dirichlet2DDetailRes, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.pi_apply]
  cases hf : fullDetailToDirichlet idxF with
  | none =>
    simp only [zero_apply, interp2DDetailCLE_interp2DExtract, interp2DExtractGrid_apply]
    have hbd := (isBoundary_detailToFine_iff J₀ k idxF).mpr hf
    set p := interp2DDetailToFine J₀ k idxF
    have hz1 : interp2DToGrid J₀ (k + 1) z p = 0 := hz p.1 p.2 hbd
    have hz2 : interp2DPredGrid ord J₀ hJ k
        (interp2DDecimGrid J₀ k (interp2DToGrid J₀ (k + 1) z)) p = 0 := by
      rw [← interp2DToGrid_interp2DDecim]
      exact interp2DPredGrid_isZeroBdry2D ord J₀ hJ k (interp2DDecim_isZeroBdry2D J₀ k hz) p.1 p.2
        hbd
    rw [hz1, hz2, sub_zero]
  | some idxD =>
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      dirichletDetailToFull_of_eq_some h1 hf]

/-- 2D Dirichlet boundary-preserving interpolatory MRF:
acts on interior unknowns `Fin ((gridCount J₀ k - 1)^2) → ℝ` by zero-Dirichlet extension. -/
@[expose] noncomputable def interp2DDirichletMRF (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) : LinearMultiresolution where
  dim := interp2DDirichletDim J₀
  detailDim := interp2DDirichletDetailDim J₀
  dim_lt := interp2DDirichlet_dim_lt ord J₀ hJ
  dim_succ_eq := interp2DDirichlet_dim_succ_eq ord J₀ hJ
  decim k := (dirichlet2DRes J₀ k).comp ((interp2DDecim J₀ k).comp (dirichlet2DExt J₀ (k + 1)))
  pred k := (dirichlet2DRes J₀ (k + 1)).comp
    ((interp2DPred ord J₀ hJ k).comp (dirichlet2DExt J₀ k))
  extract k := (dirichlet2DDetailRes ord J₀ hJ k).comp
    ((interp2DExtract ord J₀ hJ k).comp (dirichlet2DExt J₀ (k + 1)))
  liftDetail k := (dirichlet2DRes J₀ (k + 1)).comp
    ((interp2DLiftDetail J₀ k).comp (dirichlet2DDetailExt ord J₀ hJ k))
  decim_comp_pred k v := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [dirichlet2DExt_res_of_isZeroBdry2D (by
      rw [interp2DToGrid_interp2DPred]
      exact interp2DPredGrid_isZeroBdry2D ord J₀ hJ k (dirichlet2DExt_isZeroBdry2D J₀ k v)),
      interp2DDecim_comp_pred, dirichlet2DRes_ext]
  decim_comp_liftDetail k d := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [dirichlet2DExt_res_of_isZeroBdry2D
        (interp2DLiftDetail_dirichletExt_isZeroBdry2D ord J₀ hJ k d),
      interp2DDecim_comp_liftDetail, map_zero]
  extract_comp_pred k v := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [dirichlet2DExt_res_of_isZeroBdry2D (by
      rw [interp2DToGrid_interp2DPred]
      exact interp2DPredGrid_isZeroBdry2D ord J₀ hJ k (dirichlet2DExt_isZeroBdry2D J₀ k v)),
      interp2DExtract_comp_pred, map_zero]
  extract_comp_liftDetail k d := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [dirichlet2DExt_res_of_isZeroBdry2D
        (interp2DLiftDetail_dirichletExt_isZeroBdry2D ord J₀ hJ k d),
      interp2DExtract_comp_liftDetail, dirichlet2DDetailRes_ext]
  reconstruct_eq k v := by
    simp only [ContinuousLinearMap.comp_apply]
    set Z := dirichlet2DExt J₀ (k + 1) v
    have hZ : IsZeroBdry2D (gridCount J₀ (k + 1)) (interp2DToGrid J₀ (k + 1) Z) :=
      dirichlet2DExt_isZeroBdry2D J₀ (k + 1) v
    rw [dirichlet2DExt_res_of_isZeroBdry2D (interp2DDecim_isZeroBdry2D J₀ k hZ),
      dirichlet2DDetailExt_res_extract ord J₀ hJ k hZ, ← map_add,
      interp2D_reconstruct_eq ord J₀ hJ k Z, dirichlet2DRes_ext]

/-- Zero-extension intertwines iterated prediction between `interp2DDirichletMRF` and
`interp2DMRF`. -/
theorem dirichlet2DExt_predIter (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (v : Fin ((interp2DDirichletMRF ord J₀ hJ).dim ℓ) → ℝ) :
    dirichlet2DExt J₀ k ((interp2DDirichletMRF ord J₀ hJ).predIter ℓ k hℓk v) =
      (interp2DMRF ord J₀ hJ).predIter ℓ k hℓk (dirichlet2DExt J₀ ℓ v) := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    erw [DFunLike.congr_fun ((interp2DDirichletMRF ord J₀ hJ).predIter_self 0) v,
      DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_self 0) _]
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · erw [DFunLike.congr_fun ((interp2DDirichletMRF ord J₀ hJ).predIter_self (k + 1)) v,
        DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_self (k + 1)) _]
      rfl
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      erw [DFunLike.congr_fun ((interp2DDirichletMRF ord J₀ hJ).predIter_succ_right hℓk') v,
        DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).predIter_succ_right hℓk') _]
      change dirichlet2DExt J₀ (k + 1) (dirichlet2DRes J₀ (k + 1) (interp2DPred ord J₀ hJ k
        (dirichlet2DExt J₀ k ((interp2DDirichletMRF ord J₀ hJ).predIter ℓ k hℓk' v)))) =
        interp2DPred ord J₀ hJ k ((interp2DMRF ord J₀ hJ).predIter ℓ k hℓk' (dirichlet2DExt J₀ ℓ v))
      rw [ih hℓk', dirichlet2DExt_res_of_isZeroBdry2D (by
        erw [interp2DToGrid_interp2DPred]
        exact interp2DPredGrid_isZeroBdry2D ord J₀ hJ k
          (interp2DMRF_predIter_isZeroBdry2D ord J₀ hJ hℓk' (dirichlet2DExt_isZeroBdry2D J₀ ℓ v)))]

private lemma dirichlet2DExt_decim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (v : Fin ((interp2DDirichletMRF ord J₀ hJ).dim (k + 1)) → ℝ) :
    dirichlet2DExt J₀ k ((interp2DDirichletMRF ord J₀ hJ).decim k v) =
      interp2DDecim J₀ k (dirichlet2DExt J₀ (k + 1) v) := by
  change dirichlet2DExt J₀ k
    (dirichlet2DRes J₀ k (interp2DDecim J₀ k (dirichlet2DExt J₀ (k + 1) v))) = _
  exact dirichlet2DExt_res_of_isZeroBdry2D (interp2DDecim_isZeroBdry2D J₀ k
    (dirichlet2DExt_isZeroBdry2D J₀ (k + 1) v))

/-- Zero-extension intertwines iterated decimation between `interp2DDirichletMRF` and
`interp2DMRF`. -/
theorem dirichlet2DExt_decimIter (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k ≤ L) (v : Fin ((interp2DDirichletMRF ord J₀ hJ).dim L) → ℝ) :
    dirichlet2DExt J₀ k ((interp2DDirichletMRF ord J₀ hJ).decimIter k L hkL v) =
      (interp2DMRF ord J₀ hJ).decimIter k L hkL (dirichlet2DExt J₀ L v) := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkL
    erw [DFunLike.congr_fun ((interp2DDirichletMRF ord J₀ hJ).decimIter_self 0) v,
      DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).decimIter_self 0) _]
    rfl
  | succ L ih =>
    rcases eq_or_lt_of_le hkL with rfl | hlt
    · erw [DFunLike.congr_fun ((interp2DDirichletMRF ord J₀ hJ).decimIter_self (L + 1)) v,
        DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).decimIter_self (L + 1)) _]
      rfl
    · have hkL' : k ≤ L := Nat.lt_succ_iff.mp hlt
      erw [DFunLike.congr_fun ((interp2DDirichletMRF ord J₀ hJ).decimIter_succ_right hkL') v,
        DFunLike.congr_fun ((interp2DMRF ord J₀ hJ).decimIter_succ_right hkL') _,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih hkL']
      exact congrArg ((interp2DMRF ord J₀ hJ).decimIter k L hkL')
        (dirichlet2DExt_decim ord J₀ hJ L v)

private lemma norm_dirichlet2DDetailRes_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (r : ℕ) (d : Fin (interp2DDetailDim J₀ r) → ℝ) :
    ‖dirichlet2DDetailRes ord J₀ hJ r d‖ ≤ ‖d‖ := by
  rw [← norm_reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ r)]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun idxD ↦ ?_
  rw [dirichlet2DDetailRes_apply, ← norm_interp2DDetailCLE J₀ r d]
  exact norm_le_pi_norm (interp2DDetailCLE J₀ r d) _

/-- Detail norms under `interp2DDirichletMRF` are bounded by `interp2DMRF` detail norms of the
zero-extension. -/
theorem interp2DDirichlet_detailMap_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {r L : ℕ} (hrL : r + 1 ≤ L) (v : Fin ((interp2DDirichletMRF ord J₀ hJ).dim L) → ℝ) :
    ‖(interp2DDirichletMRF ord J₀ hJ).detailMap r L hrL v‖ ≤
      ‖(interp2DMRF ord J₀ hJ).detailMap r L hrL (dirichlet2DExt J₀ L v)‖ := by
  have hdec := dirichlet2DExt_decimIter ord J₀ hJ hrL v
  have hLHS : (interp2DDirichletMRF ord J₀ hJ).detailMap r L hrL v =
      dirichlet2DDetailRes ord J₀ hJ r (interp2DExtract ord J₀ hJ r
        ((interp2DMRF ord J₀ hJ).decimIter (r + 1) L hrL (dirichlet2DExt J₀ L v))) := by
    rw [LinearMultiresolution.detailMap_apply]
    change dirichlet2DDetailRes ord J₀ hJ r (interp2DExtract ord J₀ hJ r
      (dirichlet2DExt J₀ (r + 1) ((interp2DDirichletMRF ord J₀ hJ).decimIter (r + 1) L hrL v))) =
      _
    rw [hdec]
  have hRHS : (interp2DMRF ord J₀ hJ).detailMap r L hrL (dirichlet2DExt J₀ L v) =
      interp2DExtract ord J₀ hJ r
        ((interp2DMRF ord J₀ hJ).decimIter (r + 1) L hrL (dirichlet2DExt J₀ L v)) := by
    erw [LinearMultiresolution.detailMap_apply]; rfl
  erw [hLHS, hRHS]
  exact norm_dirichlet2DDetailRes_le ord J₀ hJ r _

private lemma norm_dirichlet2DDetailExt_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (r : ℕ) (d : Fin (interp2DDirichletDetailDim J₀ r) → ℝ) :
    ‖dirichlet2DDetailExt ord J₀ hJ r d‖ ≤ ‖d‖ := by
  rw [← norm_interp2DDetailCLE J₀ r]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun idxF ↦ ?_
  rw [dirichlet2DDetailExt_apply]
  cases fullDetailToDirichlet idxF with
  | none => simp
  | some idxD =>
    dsimp only
    rw [← norm_reindexPiCLE (interp2DDirichletDetailIdxEquiv ord J₀ hJ r) d]
    exact norm_le_pi_norm _ idxD

/-- Detail lifting bound `‖liftDetail r d‖ ≤ ‖d‖` for `interp2DDirichletMRF`. -/
theorem interp2DDirichlet_liftDetail_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (r : ℕ) (d : Fin ((interp2DDirichletMRF ord J₀ hJ).detailDim r) → ℝ) :
    ‖(interp2DDirichletMRF ord J₀ hJ).liftDetail r d‖ ≤ ‖d‖ := by
  change ‖dirichlet2DRes J₀ (r + 1)
    (interp2DLiftDetail J₀ r (dirichlet2DDetailExt ord J₀ hJ r d))‖ ≤ ‖d‖
  erw [← norm_dirichlet2DExt J₀ (r + 1), dirichlet2DExt_res_of_isZeroBdry2D
    (interp2DLiftDetail_dirichletExt_isZeroBdry2D ord J₀ hJ r d)]
  exact (interp2DLiftDetail_norm_le J₀ r _).trans (norm_dirichlet2DDetailExt_le ord J₀ hJ r d)

/-- Property S holds unconditionally for `interp2DDirichletMRF ord J₀ hJ`. -/
theorem interp2DDirichletMRF_hasPropertyS (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) :
    ∃ d₂ : ℝ, 0 < d₂ ∧ (interp2DDirichletMRF ord J₀ hJ).HasPropertyS 1 d₂ := by
  obtain ⟨d₁d, hd₁d, hS1⟩ := interp1DMRF_hasPropertyS ord J₀ hJ
  have hS2 := interp2DMRF_hasPropertyS_of_1D ord J₀ hJ hS1
  have hS_b := ((LinearMultiresolution.hasPropertyS_iff _ _ _).mp hS2).2.2
  refine ⟨d₁d ^ 2, sq_pos_of_pos hd₁d,
    (LinearMultiresolution.hasPropertyS_iff _ _ _).mpr ⟨zero_lt_one, sq_pos_of_pos hd₁d, ?_⟩⟩
  intro ℓ k hlt hℓk v
  have h := hS_b ℓ k hlt hℓk (dirichlet2DExt J₀ ℓ v)
  erw [← dirichlet2DExt_predIter, norm_dirichlet2DExt, norm_dirichlet2DExt] at h
  exact h

end Dirichlet2D

section PoissonBridges

/-- `poisson1DObj J` equals `quadObj (poisson1DMatrix J) (poisson1DRHS J) 0`. -/
theorem poisson1DObj_eq_quadObj (J : ℕ) :
    poisson1DObj J = quadObj (poisson1DMatrix J) (poisson1DRHS J) 0 := by
  ext z; simp [poisson1DObj_apply, quadObj_apply]

/-- Hessian positive definiteness of `poisson1DObj J`. -/
theorem poisson1DObj_hessianPosDef (J : ℕ) (ξ : Fin (J - 1) → ℝ) :
    (TauCeti.hessianQuadraticForm (poisson1DObj J) ξ).PosDef := by
  rw [poisson1DObj_eq_quadObj]
  exact quadObj_hessianQuadraticForm_posDef (poisson1DMatrix_posDef J) (poisson1DRHS J) 0 ξ

/-- Coercivity of `poisson1DObj J` along `cobounded`. -/
theorem poisson1DObj_tendsto_cobounded (J : ℕ) :
    Filter.Tendsto (poisson1DObj J) (Bornology.cobounded (Fin (J - 1) → ℝ)) Filter.atTop := by
  rw [poisson1DObj_eq_quadObj]; exact quadObj_tendsto_cobounded (poisson1DMatrix_posDef J) _ 0

/-- Unique global minimizer `(poisson1DMatrix J)⁻¹ *ᵥ poisson1DRHS J` of `poisson1DObj J`. -/
theorem poisson1DObj_existsUnique_isMinOn (J : ℕ) :
    ∃! z : Fin (J - 1) → ℝ, IsMinOn (poisson1DObj J) Set.univ z := by
  rw [poisson1DObj_eq_quadObj]; exact existsUnique_isMinOn_quadObj (poisson1DMatrix_posDef J) _ 0

/-- Positive definiteness of every MR/OPT auxiliary matrix `A_k` for `poisson1DObj`
(`\cref{prop:F-quad}`). -/
theorem poisson1DObj_mrOpt_auxMatrix_posDef (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (L : ℕ) {d₂ : ℝ} (hS : (interp1DDirichletMRF ord J₀ hJ).HasPropertyS 1 d₂)
    {k : ℕ} (hkL : k ≤ L) :
    (auxQuadMatrix (interp1DDirichletMRF ord J₀ hJ) L
      (poisson1DMatrix (gridCount J₀ L)) k hkL).PosDef :=
  auxQuadMatrix_posDef _ L (hS.upTo L) (poisson1DMatrix_posDef _) hkL

/-- **Section 4.1 1D Poisson `O(h^{n+1})` Convergence**:
for `interp1DDirichletMRF ord J₀ hJ`, MR/OPT on `poisson1DObj (gridCount J₀ L)` produces unique
iterates whose errors satisfy explicit, non-tautological `O(h^{n+1})` bounds derived from the
Hessian Rayleigh conditioning `(ρ_min, ρ_max)` of `poisson1DMatrix (gridCount J₀ L)` on the
`ℓ_∞` norm, the `C^{n+1}([0, 1])` derivative bound `B` on `uMin - uBar`, and the initial residual
`‖z_{min} - zBar‖`, uniformly over all `0 ≤ ℓ < L` with constants explicitly determined by
`(d₂, ρ_min, ρ_max, B, ‖z_{min} - zBar‖, J₀, ord)` (no `L`-dependent factor from `M_{m,j}^{-1}`).
-/
theorem poisson1DObj_mrOpt_convergence (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (L : ℕ)
    {d₂ : ℝ} (hS : (interp1DDirichletMRF ord J₀ hJ).HasPropertyS 1 d₂)
    (zBar : Fin (gridCount J₀ L - 1) → ℝ)
    {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min) (hmax_pos : 0 < ρ_max)
    (hray : ∀ v : Fin (gridCount J₀ L - 1) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ v ⬝ᵥ (poisson1DMatrix (gridCount J₀ L) *ᵥ v) ∧
        v ⬝ᵥ (poisson1DMatrix (gridCount J₀ L) *ᵥ v) ≤ ρ_max * ‖v‖ ^ 2)
    {uMin uBar : ℝ → ℝ}
    (huMin : ContDiffOn ℝ (ord.deg + 1 : ℕ) uMin (Set.Icc (0 : ℝ) 1))
    (huBar : ContDiffOn ℝ (ord.deg + 1 : ℕ) uBar (Set.Icc (0 : ℝ) 1))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (ord.deg + 1) (uMin - uBar) (Set.Icc (0 : ℝ) 1) t| ≤ B)
    (huMin0 : uMin 0 = 0) (huMin1 : uMin 1 = 0) (huBar0 : uBar 0 = 0) (huBar1 : uBar 1 = 0)
    (hzMin : (fun i : Fin (gridCount J₀ L - 1) ↦
        uMin (gridPoint J₀ L ⟨i.1 + 1, by omega⟩)) =
      (poisson1DMatrix (gridCount J₀ L))⁻¹ *ᵥ poisson1DRHS (gridCount J₀ L))
    (hzBar : (fun i : Fin (gridCount J₀ L - 1) ↦
        uBar (gridPoint J₀ L ⟨i.1 + 1, by omega⟩)) = zBar) :
    let M := interp1DDirichletMRF ord J₀ hJ
    let zBarM : Fin (M.dim L) → ℝ := zBar
    let hF := (poisson1DObj_contDiff (gridCount J₀ L)).of_le le_top
    let z := mrOptUniqueIter M L (hS.upTo L) hF (poisson1DObj_tendsto_cobounded _)
      (poisson1DObj_hessianPosDef _) zBarM
    let step := mrOptUniqueStep M L (hS.upTo L) hF (poisson1DObj_tendsto_cobounded _)
      (poisson1DObj_hessianPosDef _) zBarM
    let C_sum : ℝ := Real.sqrt (ρ_max / ρ_min) * (max d₂ 1) ^ 2 * max d₂ 1
    let A : ℝ := B / ((ord.deg + 1).factorial : ℝ) * (2 * ord.deg : ℝ) ^ (ord.deg + 1)
    let C₁ : ℝ := 2 * C_sum * A + 1
    let C₂ : ℝ := max (2 * C₁) ((C₁ * (gridStep J₀ 1) ^ (ord.deg + 1) + ‖z (L + 1) - zBarM‖) /
      (gridStep J₀ 0) ^ (ord.deg + 1))
    0 < C₁ ∧ 0 < C₂ ∧
      ∀ ℓ : ℕ, (hℓL : ℓ < L) →
        ‖z (L + 1) - z (ℓ + 1)‖ ≤ C₁ * (gridStep J₀ (ℓ + 1)) ^ (ord.deg + 1) ∧
        ‖z (ℓ + 1) - z ℓ‖ ≤ C₂ * (gridStep J₀ ℓ) ^ (ord.deg + 1) ∧
        ‖step ℓ hℓL.le‖ ≤ C₂ * (gridStep J₀ ℓ) ^ (ord.deg + 1) := by
  intro M zBarM hF z step C_sum A C₁ C₂
  let hFc := poisson1DObj_tendsto_cobounded (gridCount J₀ L)
  let hpos := poisson1DObj_hessianPosDef (gridCount J₀ L)
  have hC_sum_pos : 0 < C_sum := by
    have hd2 : 0 < max d₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)
    have hq : 0 < ρ_max / ρ_min := div_pos hmax_pos hmin_pos
    positivity
  have hA : 0 ≤ A := by positivity
  have hray_hess : ∀ ξ ∈ (Set.univ : Set (Fin (M.dim L) → ℝ)), ∀ v : Fin (M.dim L) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm (poisson1DObj (gridCount J₀ L)) ξ v ∧
        TauCeti.hessianQuadraticForm (poisson1DObj (gridCount J₀ L)) ξ v ≤ ρ_max * ‖v‖ ^ 2 := by
    intro ξ _ v
    have hq : TauCeti.hessianQuadraticForm (poisson1DObj (gridCount J₀ L)) ξ v =
        (v : Fin (gridCount J₀ L - 1) → ℝ) ⬝ᵥ
          (poisson1DMatrix (gridCount J₀ L) *ᵥ (v : Fin (gridCount J₀ L - 1) → ℝ)) := by
      rw [poisson1DObj_eq_quadObj]
      exact quadObj_hessianQuadraticForm_apply (poisson1DMatrix_isSymm _) _ 0 ξ v
    rw [hq]; exact hray v
  have hsum : ∀ ℓ : ℕ, (hℓL : ℓ ≤ L) →
      ‖mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) -
          mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (ℓ + 1)‖ ≤
        C_sum * ∑ r : ↥(Finset.Ico ℓ L),
          ‖M.liftDetail r.1 (M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
            (mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) - zBarM))‖ := fun ℓ hℓL ↦ by
    simpa only [min_self, one_pow, div_one, C_sum] using
      mrOpt_dist_iter_le_sum_liftDetail_explicit M L (hS.upTo L) hF hFc hpos zBarM
        convex_univ (fun _ _ ↦ Set.mem_univ _) hmin_pos hmax_pos hray_hess hℓL le_rfl
        (Set.mem_univ _)
  have hzlast : mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) =
      (poisson1DMatrix (gridCount J₀ L))⁻¹ *ᵥ poisson1DRHS (gridCount J₀ L) := by
    have hmin : IsMinOn (quadObj (poisson1DMatrix (gridCount J₀ L))
        (poisson1DRHS (gridCount J₀ L)) 0) Set.univ
        (mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1)) := by
      rw [← poisson1DObj_eq_quadObj]
      exact mrOptUniqueIter_last_isMin M L (hS.upTo L) hF hFc hpos zBarM
    exact (quadObj_isMinOn_iff (poisson1DMatrix_posDef _) _ 0 _).mp hmin
  have hext_diff : dirichlet1DExtCLM (gridCount J₀ L)
      (mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) - zBarM) =
      fun j : Fin (gridCount J₀ L + 1) ↦ (uMin - uBar) (gridPoint J₀ L j) := by
    let diff : Fin (gridCount J₀ L - 1) → ℝ :=
      mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) - zBarM
    change dirichlet1DExtCLM (gridCount J₀ L) diff = _
    have h1JL : 1 ≤ gridCount J₀ L := le_trans ord.deg_pos (hJ.trans (le_gridCount J₀ L))
    have hJL_ne : (gridCount J₀ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext j; rw [dirichlet1DExtCLM_apply]; split_ifs with hj
    · dsimp only [diff, zBarM]
      erw [Pi.sub_apply, hzlast, ← hzMin, ← hzBar, Pi.sub_apply]
      dsimp only
      have hgp : ∀ h2, gridPoint J₀ L ⟨j.1 - 1 + 1, h2⟩ = gridPoint J₀ L j := fun _ ↦ by
        simp only [gridPoint_apply]
        exact congrArg (· / (gridCount J₀ L : ℝ)) (congrArg (Nat.cast (R := ℝ)) (by omega))
      simp only [hgp]
    · have hj0 : j.1 = 0 ∨ j.1 = gridCount J₀ L := by have := j.isLt; omega
      rcases hj0 with hj0 | hjJ
      · simp [gridPoint_apply, hj0, huMin0, huBar0]
      · simp [gridPoint_apply, hjJ, div_self hJL_ne, huMin1, huBar1]
  have hdecay : ∀ (r : ℕ) (hrL : r + 1 ≤ L),
      ‖M.detailMap r L hrL (mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) - zBarM)‖ ≤
        A * (gridStep J₀ (r + 1)) ^ (ord.deg + 1) :=
    fun r hrL ↦ by
      erw [interp1DDirichlet_detailMap_eq, hext_diff]
      exact interp1D_detailMap_norm_le_of_contDiffOn ord J₀ hJ hrL (huMin.sub huBar) hB
  obtain ⟨h1, h2, _, hres⟩ := mrOpt_convergence_of_detail_decay M L (hS.upTo L) hF hFc hpos zBarM
    (interp1DDirichlet_liftDetail_norm_le ord J₀ hJ) hC_sum_pos hsum (p := ord.deg + 1)
    (lt_of_lt_of_le ord.deg_pos hJ) (Nat.succ_pos ord.deg) hA hdecay
  refine ⟨h1, h2, fun ℓ hℓL ↦ ?_⟩
  obtain ⟨r1, r2, r3⟩ := hres ℓ hℓL
  simp only [min_self, inv_one, one_mul] at r3
  exact ⟨r1, r2, r3⟩

/-- Flat matrix representation of `poisson2DMatrix J` on `Fin ((J - 1) * (J - 1))`. -/
noncomputable def poisson2DFlatMatrix (J : ℕ) :
    Matrix (Fin ((J - 1) * (J - 1))) (Fin ((J - 1) * (J - 1))) ℝ :=
  fun i j ↦ poisson2DMatrix J (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)

/-- Flat RHS vector for 2D Poisson on `Fin ((J - 1) * (J - 1))`. -/
noncomputable def poisson2DFlatRHS (J : ℕ) : Fin ((J - 1) * (J - 1)) → ℝ :=
  fun i ↦ poisson2DRHS J (finProdFinEquiv.symm i)

/-- Flat 2D Poisson objective `poisson2DObj J ∘ reindexPiCLE finProdFinEquiv`. -/
noncomputable def poisson2DFlatObj (J : ℕ) (z : Fin ((J - 1) * (J - 1)) → ℝ) : ℝ :=
  poisson2DObj J (reindexPiCLE finProdFinEquiv z)

/-- Symmetry of `poisson2DFlatMatrix J`. -/
theorem poisson2DFlatMatrix_isSymm (J : ℕ) : (poisson2DFlatMatrix J).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, poisson2DFlatMatrix]
  exact congrArg (· (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
    (poisson2DMatrix_isSymm J).eq

private theorem poisson2DFlatMatrix_dotProduct_mulVec (J : ℕ)
    (z : Fin ((J - 1) * (J - 1)) → ℝ) :
    z ⬝ᵥ (poisson2DFlatMatrix J *ᵥ z) =
      reindexPiCLE finProdFinEquiv z ⬝ᵥ
        (poisson2DMatrix J *ᵥ reindexPiCLE finProdFinEquiv z) := by
  simp only [dotProduct, Matrix.mulVec, poisson2DFlatMatrix, reindexPiCLE_apply]
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i ↦ ?_
  simp only [finProdFinEquiv.apply_symm_apply]
  congr 1
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun j ↦ by
    simp only [finProdFinEquiv.apply_symm_apply]

/-- Positive definiteness (`Matrix.PosDef`) of `poisson2DFlatMatrix J` for `J ≥ 2`. -/
theorem poisson2DFlatMatrix_posDef (J : ℕ) (hJ : 2 ≤ J) : (poisson2DFlatMatrix J).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (poisson2DFlatMatrix_isSymm J)) fun z hz ↦ ?_
  rw [star_trivial, poisson2DFlatMatrix_dotProduct_mulVec]
  have hne : reindexPiCLE finProdFinEquiv z ≠ 0 := fun h ↦ hz (by
    have h0 := congrArg (reindexPiCLE finProdFinEquiv).symm h
    simpa only [map_zero, ContinuousLinearEquiv.symm_apply_apply] using h0)
  simpa only [star_trivial] using (poisson2DMatrix_posDef J hJ).dotProduct_mulVec_pos hne

/-- `poisson2DFlatObj J` equals `quadObj (poisson2DFlatMatrix J) (poisson2DFlatRHS J) 0`. -/
theorem poisson2DFlatObj_eq_quadObj (J : ℕ) :
    poisson2DFlatObj J = quadObj (poisson2DFlatMatrix J) (poisson2DFlatRHS J) 0 := by
  ext z; simp only [poisson2DFlatObj, poisson2DObj_apply, quadObj_apply,
    poisson2DFlatMatrix_dotProduct_mulVec, add_zero]
  congr 1; simp only [dotProduct, poisson2DFlatRHS, reindexPiCLE_apply]
  exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i ↦ by
    simp only [finProdFinEquiv.apply_symm_apply]).symm

/-- Hessian positive definiteness of `poisson2DFlatObj J` for `J ≥ 2`. -/
theorem poisson2DFlatObj_hessianPosDef {J : ℕ} (hJ : 2 ≤ J) (ξ : Fin ((J - 1) * (J - 1)) → ℝ) :
    (TauCeti.hessianQuadraticForm (poisson2DFlatObj J) ξ).PosDef := by
  rw [poisson2DFlatObj_eq_quadObj]
  exact quadObj_hessianQuadraticForm_posDef (poisson2DFlatMatrix_posDef J hJ) _ 0 ξ

/-- Coercivity of `poisson2DFlatObj J` for `J ≥ 2`. -/
theorem poisson2DFlatObj_tendsto_cobounded {J : ℕ} (hJ : 2 ≤ J) :
    Filter.Tendsto (poisson2DFlatObj J) (Bornology.cobounded _) Filter.atTop := by
  rw [poisson2DFlatObj_eq_quadObj]
  exact quadObj_tendsto_cobounded (poisson2DFlatMatrix_posDef J hJ) _ 0

/-- **Section 4.1 2D Poisson `O(h^{n+1})` Convergence**:
for `interp2DDirichletMRF ord J₀ hJ` (with `2 ≤ gridCount J₀ L`), MR/OPT on `poisson2DFlatObj`
satisfies explicit, non-tautological `O(h^{n+1})` bounds derived from the Hessian Rayleigh
conditioning `(ρ_min, ρ_max)` of `poisson2DFlatMatrix (gridCount J₀ L)`, the `C^{n+1}([0, 1]^2)`
coordinate-slice derivative bound `B` on `uMin - uBar`, and `‖z_{min} - zBar‖`, whenever `uMin`
and `uBar` vanish on `∂([0, 1]^2)`. -/
theorem poisson2DFlatObj_mrOpt_convergence (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (L : ℕ) (hJL2 : 2 ≤ gridCount J₀ L)
    {d₂ : ℝ} (hS : (interp2DDirichletMRF ord J₀ hJ).HasPropertyS 1 d₂)
    (zBar : Fin (interp2DDirichletDim J₀ L) → ℝ)
    {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min) (hmax_pos : 0 < ρ_max)
    (hray : ∀ v : Fin (interp2DDirichletDim J₀ L) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ v ⬝ᵥ (poisson2DFlatMatrix (gridCount J₀ L) *ᵥ v) ∧
        v ⬝ᵥ (poisson2DFlatMatrix (gridCount J₀ L) *ᵥ v) ≤ ρ_max * ‖v‖ ^ 2)
    {uMin uBar : ℝ × ℝ → ℝ}
    (huMin : ContDiffOn ℝ (ord.deg + 1 : ℕ) uMin (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (huBar : ContDiffOn ℝ (ord.deg + 1 : ℕ) uBar (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hBx : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (ord.deg + 1) (fun t ↦ (uMin - uBar) (t, y))
        (Set.Icc (0 : ℝ) 1) x| ≤ B)
    (hBy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (ord.deg + 1) (fun t ↦ (uMin - uBar) (x, t))
        (Set.Icc (0 : ℝ) 1) y| ≤ B)
    (huMinB : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) → uMin p = 0)
    (huBarB : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) → uBar p = 0)
    (hzMin : (fun r : Fin (interp2DDirichletDim J₀ L) ↦
        uMin (gridPoint J₀ L ⟨(finProdFinEquiv.symm r).1.1 + 1, by omega⟩,
          gridPoint J₀ L ⟨(finProdFinEquiv.symm r).2.1 + 1, by omega⟩)) =
      (poisson2DFlatMatrix (gridCount J₀ L))⁻¹ *ᵥ poisson2DFlatRHS (gridCount J₀ L))
    (hzBar : (fun r : Fin (interp2DDirichletDim J₀ L) ↦
        uBar (gridPoint J₀ L ⟨(finProdFinEquiv.symm r).1.1 + 1, by omega⟩,
          gridPoint J₀ L ⟨(finProdFinEquiv.symm r).2.1 + 1, by omega⟩)) = zBar) :
    let M := interp2DDirichletMRF ord J₀ hJ
    let zBarM : Fin (M.dim L) → ℝ := zBar
    let F := poisson2DFlatObj (gridCount J₀ L)
    let hF : ContDiff ℝ 2 F := by
      dsimp only [F]; rw [poisson2DFlatObj_eq_quadObj]; exact quadObj_contDiff _ _ 0 2
    let z := mrOptUniqueIter M L (hS.upTo L) hF (poisson2DFlatObj_tendsto_cobounded hJL2)
      (poisson2DFlatObj_hessianPosDef hJL2) zBarM
    let step := mrOptUniqueStep M L (hS.upTo L) hF (poisson2DFlatObj_tendsto_cobounded hJL2)
      (poisson2DFlatObj_hessianPosDef hJL2) zBarM
    let C_sum : ℝ := Real.sqrt (ρ_max / ρ_min) * (max d₂ 1) ^ 2 * max d₂ 1
    let A : ℝ := 4 * B / ((ord.deg + 1).factorial : ℝ) * (2 * ord.deg : ℝ) ^ (ord.deg + 1)
    let C₁ : ℝ := 2 * C_sum * A + 1
    let C₂ : ℝ := max (2 * C₁) ((C₁ * (gridStep J₀ 1) ^ (ord.deg + 1) + ‖z (L + 1) - zBarM‖) /
      (gridStep J₀ 0) ^ (ord.deg + 1))
    0 < C₁ ∧ 0 < C₂ ∧
      ∀ ℓ : ℕ, (hℓL : ℓ < L) →
        ‖z (L + 1) - z (ℓ + 1)‖ ≤ C₁ * (gridStep J₀ (ℓ + 1)) ^ (ord.deg + 1) ∧
        ‖z (ℓ + 1) - z ℓ‖ ≤ C₂ * (gridStep J₀ ℓ) ^ (ord.deg + 1) ∧
        ‖step ℓ hℓL.le‖ ≤ C₂ * (gridStep J₀ ℓ) ^ (ord.deg + 1) := by
  intro M zBarM F hF z step C_sum A C₁ C₂
  let hFc := poisson2DFlatObj_tendsto_cobounded hJL2
  let hpos := poisson2DFlatObj_hessianPosDef hJL2
  have hC_sum_pos : 0 < C_sum := by
    have hd2 : 0 < max d₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)
    have hq : 0 < ρ_max / ρ_min := div_pos hmax_pos hmin_pos
    positivity
  have hA : 0 ≤ A := by positivity
  have hray_hess : ∀ ξ ∈ (Set.univ : Set (Fin (M.dim L) → ℝ)), ∀ v : Fin (M.dim L) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
        TauCeti.hessianQuadraticForm F ξ v ≤ ρ_max * ‖v‖ ^ 2 := by
    intro ξ _ v
    have hq : TauCeti.hessianQuadraticForm F ξ v =
        (v : Fin (interp2DDirichletDim J₀ L) → ℝ) ⬝ᵥ
          (poisson2DFlatMatrix (gridCount J₀ L) *ᵥ (v : Fin (interp2DDirichletDim J₀ L) → ℝ)) := by
      dsimp only [F]; rw [poisson2DFlatObj_eq_quadObj]
      exact quadObj_hessianQuadraticForm_apply (poisson2DFlatMatrix_isSymm _) _ 0 ξ v
    rw [hq]; exact hray v
  have hsum : ∀ ℓ : ℕ, (hℓL : ℓ ≤ L) →
      ‖mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) -
          mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (ℓ + 1)‖ ≤
        C_sum * ∑ r : ↥(Finset.Ico ℓ L),
          ‖M.liftDetail r.1 (M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
            (mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) - zBarM))‖ := fun ℓ hℓL ↦ by
    simpa only [min_self, one_pow, div_one, C_sum] using
      mrOpt_dist_iter_le_sum_liftDetail_explicit M L (hS.upTo L) hF hFc hpos zBarM
        convex_univ (fun _ _ ↦ Set.mem_univ _) hmin_pos hmax_pos hray_hess hℓL le_rfl
        (Set.mem_univ _)
  have hzlast : mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) =
      (poisson2DFlatMatrix (gridCount J₀ L))⁻¹ *ᵥ poisson2DFlatRHS (gridCount J₀ L) := by
    have hmin : IsMinOn (quadObj (poisson2DFlatMatrix (gridCount J₀ L))
        (poisson2DFlatRHS (gridCount J₀ L)) 0) Set.univ
        (mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1)) := by
      rw [← poisson2DFlatObj_eq_quadObj]
      exact mrOptUniqueIter_last_isMin M L (hS.upTo L) hF hFc hpos zBarM
    exact (quadObj_isMinOn_iff (poisson2DFlatMatrix_posDef _ hJL2) _ 0 _).mp hmin
  have hext_diff : dirichlet2DExt J₀ L
      (mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) - zBarM) =
      interp2DEval J₀ L (uMin - uBar) := by
    let diff : Fin (interp2DDirichletDim J₀ L) → ℝ :=
      mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) - zBarM
    change dirichlet2DExt J₀ L diff = _
    have hJL_ne : (gridCount J₀ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply (interp2DToGrid J₀ L).injective
    ext ⟨a, b⟩
    simp only [dirichlet2DExt, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, dirichlet2DExtGrid_apply,
      interp2DToGrid_interp2DEval, reindexPiCLE_apply]
    split_ifs with hab
    · dsimp only [diff, zBarM]
      erw [Pi.sub_apply, hzlast, ← hzMin, ← hzBar, Pi.sub_apply]
      dsimp only
      simp only [finProdFinEquiv.symm_apply_apply, Fin.val_mk]
      have hgpa : ∀ h2, gridPoint J₀ L ⟨a.1 - 1 + 1, h2⟩ = gridPoint J₀ L a := fun _ ↦ by
        simp only [gridPoint_apply]
        exact congrArg (· / (gridCount J₀ L : ℝ)) (congrArg (Nat.cast (R := ℝ)) (by omega))
      have hgpb : ∀ h2, gridPoint J₀ L ⟨b.1 - 1 + 1, h2⟩ = gridPoint J₀ L b := fun _ ↦ by
        simp only [gridPoint_apply]
        exact congrArg (· / (gridCount J₀ L : ℝ)) (congrArg (Nat.cast (R := ℝ)) (by omega))
      simp only [hgpa, hgpb]
    · have hbd : a.1 = 0 ∨ a.1 = gridCount J₀ L ∨ b.1 = 0 ∨ b.1 = gridCount J₀ L := by
        have := a.isLt; have := b.isLt; omega
      have hmem : (gridPoint J₀ L a, gridPoint J₀ L b) ∈
          Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
        ⟨gridPoint_mem_Icc J₀ L a, gridPoint_mem_Icc J₀ L b⟩
      have hpbd : gridPoint J₀ L a = 0 ∨ gridPoint J₀ L a = 1 ∨
          gridPoint J₀ L b = 0 ∨ gridPoint J₀ L b = 1 := by
        rcases hbd with h | h | h | h
        · left; simp [gridPoint_apply, h]
        · right; left; simp [gridPoint_apply, h, div_self hJL_ne]
        · right; right; left; simp [gridPoint_apply, h]
        · right; right; right; simp [gridPoint_apply, h, div_self hJL_ne]
      rw [Pi.sub_apply, huMinB _ hmem hpbd, huBarB _ hmem hpbd, sub_zero]
  have hdecay : ∀ (r : ℕ) (hrL : r + 1 ≤ L),
      ‖M.detailMap r L hrL (mrOptUniqueIter M L (hS.upTo L) hF hFc hpos zBarM (L + 1) - zBarM)‖ ≤
        A * (gridStep J₀ (r + 1)) ^ (ord.deg + 1) :=
    fun r hrL ↦ by
      refine (interp2DDirichlet_detailMap_norm_le ord J₀ hJ hrL _).trans ?_
      erw [hext_diff]
      exact interp2D_detailMap_norm_le_of_contDiffOn ord J₀ hJ hrL (huMin.sub huBar) hBx hBy
  obtain ⟨h1, h2, _, hres⟩ := mrOpt_convergence_of_detail_decay M L (hS.upTo L) hF hFc hpos zBarM
    (interp2DDirichlet_liftDetail_norm_le ord J₀ hJ) hC_sum_pos hsum (p := ord.deg + 1)
    (lt_of_lt_of_le ord.deg_pos hJ) (Nat.succ_pos ord.deg) hA hdecay
  refine ⟨h1, h2, fun ℓ hℓL ↦ ?_⟩
  obtain ⟨r1, r2, r3⟩ := hres ℓ hℓL
  simp only [min_self, inv_one, one_mul] at r3
  exact ⟨r1, r2, r3⟩

end PoissonBridges

section NonVacuity

/-- Non-vacuity witness showing all hypotheses of `mrOpt_dist_iter_le_infDist`,
`mrOpt_dist_iter_le_detail_norm`, and the uniform-in-`L` Corollary 1 theorem
`mrOpt_interp1D_convergence` hold simultaneously across **every** horizon `L : ℕ` on the
nontrivial 1D objective family `F_L(z) = (1/2) ‖z‖_2^2 - b_Lᵀ z` (`uMin t = t * (1 - t)`,
`uBar = 0`, `J₀ = 2`) with `L`-independent constants `K₁, K₂, K₃ > 0`, explicit conditioning
factor `κ_L = √(gridCount J₀ L + 1)`, and nonzero minimizer `z_{min}^{(L)} ≠ 0` for every `L`. -/
theorem nonvacuity_mrOpt_interp1D_convergence :
    let ord : InterpOrder := .deg1
    let J₀ : ℕ := 2
    let hJ : ord.deg ≤ J₀ := by decide
    let uMin : ℝ → ℝ := fun t ↦ t * (1 - t)
    ∃ (d₂ : ℝ) (hS : (interp1DMRF ord J₀ hJ).HasPropertyS 1 d₂)
      (K₁ K₂ K₃ : ℝ), 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ L : ℕ,
        let M := interp1DMRF ord J₀ hJ
        let b : Fin (gridCount J₀ L + 1) → ℝ := fun j ↦ uMin (gridPoint J₀ L j)
        let F : (Fin (M.dim L) → ℝ) → ℝ :=
          quadObj (1 : Matrix (Fin (gridCount J₀ L + 1)) (Fin (gridCount J₀ L + 1)) ℝ) b 0
        let hF : ContDiff ℝ 2 F := quadObj_contDiff _ b 0 2
        let hFc : Filter.Tendsto F (Bornology.cobounded _) Filter.atTop :=
          quadObj_tendsto_cobounded Matrix.PosDef.one b 0
        let hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef :=
          quadObj_hessianQuadraticForm_posDef Matrix.PosDef.one b 0
        let z := mrOptUniqueIter M L (hS.upTo L) hF hFc hpos 0
        let κ := Real.sqrt ((gridCount J₀ L + 1 : ℝ) / 1)
        z (L + 1) ≠ 0 ∧
          MROptRatesHold M J₀ L (ord.deg + 1) hS hF hFc hpos 0 (K₁ * κ) (K₂ * κ) (K₃ * κ) := by
  let ord : InterpOrder := .deg1; let J₀ : ℕ := 2
  have hJ : ord.deg ≤ J₀ := by decide
  let uMin : ℝ → ℝ := fun t ↦ t * (1 - t)
  obtain ⟨d₂, _, hS⟩ := interp1DMRF_hasPropertyS ord J₀ hJ
  have huMin : ContDiffOn ℝ (ord.deg + 1 : ℕ) uMin (Set.Icc (0 : ℝ) 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  obtain ⟨K₁, K₂, K₃, h1, h2, h3, hunif⟩ :=
    mrOpt_interp1D_convergence ord J₀ hJ hS huMin contDiffOn_const
  refine ⟨d₂, hS, K₁, K₂, K₃, h1, h2, h3, fun L ↦ ?_⟩
  let b : Fin (gridCount J₀ L + 1) → ℝ := fun j ↦ uMin (gridPoint J₀ L j)
  let A : Matrix (Fin (gridCount J₀ L + 1)) (Fin (gridCount J₀ L + 1)) ℝ := 1
  let F : (Fin ((interp1DMRF ord J₀ hJ).dim L) → ℝ) → ℝ := quadObj A b 0
  have hA : A.PosDef := Matrix.PosDef.one
  have hF : ContDiff ℝ 2 F := quadObj_contDiff A b 0 2
  have hFc := quadObj_tendsto_cobounded hA b 0
  have hpos := quadObj_hessianQuadraticForm_posDef hA b 0
  have hzMin : b = mrOptUniqueIter (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos 0 (L + 1) := by
    have hmin := mrOptUniqueIter_last_isMin (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos 0
    simpa [A, inv_one, one_mulVec] using ((quadObj_isMinOn_iff hA b 0 _).mp hmin).symm
  have hray : ∀ ξ ∈ (Set.univ : Set (Fin ((interp1DMRF ord J₀ hJ).dim L) → ℝ)),
      ∀ v : Fin ((interp1DMRF ord J₀ hJ).dim L) → ℝ,
        1 * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
          TauCeti.hessianQuadraticForm F ξ v ≤ ((gridCount J₀ L + 1 : ℝ)) * ‖v‖ ^ 2 := by
    intro ξ _ v
    let v' : Fin (gridCount J₀ L + 1) → ℝ := v
    have hq : TauCeti.hessianQuadraticForm F ξ v = ∑ i : Fin (gridCount J₀ L + 1), (v' i) ^ 2 :=
      (quadObj_hessianQuadraticForm_apply Matrix.isSymm_one b 0 ξ v').trans
        (by rw [Matrix.one_mulVec v']; simp [dotProduct, sq])
    rw [hq]; constructor
    · rw [one_mul]; change ‖v'‖ ^ 2 ≤ _
      have hsq : ‖v'‖ ≤ Real.sqrt (∑ i : Fin (gridCount J₀ L + 1), (v' i) ^ 2) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v' j)) (Finset.mem_univ i))
      have hnn : 0 ≤ ∑ i : Fin (gridCount J₀ L + 1), (v' i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (v' i)
      nlinarith [Real.sq_sqrt hnn, norm_nonneg v']
    · calc ∑ i : Fin (gridCount J₀ L + 1), (v' i) ^ 2
          ≤ ∑ _i : Fin (gridCount J₀ L + 1), ‖v'‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (v' i)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v' i) 2
        _ = (gridCount J₀ L + 1 : ℝ) * ‖v'‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hz_ne : mrOptUniqueIter (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos 0 (L + 1) ≠ 0 := by
    intro h0
    have hlt : 2 ^ L < gridCount J₀ L + 1 := by rw [gridCount_apply]; dsimp only [J₀]; omega
    have h2' := congrFun (hzMin.trans h0) ⟨2 ^ L, hlt⟩
    have hgp : gridPoint J₀ L ⟨2 ^ L, hlt⟩ = 1 / 2 := by
      rw [gridPoint_apply]; dsimp only; rw [gridCount_apply]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      push_cast [J₀]; field_simp
    dsimp only [b, uMin] at h2'; rw [hgp] at h2'; erw [Pi.zero_apply] at h2'; norm_num at h2'
  exact ⟨hz_ne, hunif L hF hFc hpos 0 zero_lt_one
    ⟨Set.univ, convex_univ, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _, hray⟩ hzMin rfl⟩

end NonVacuity
end Papers.arxiv_2207_12136
