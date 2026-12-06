module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721v1,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Calculus.Sard.EqualDimension

/-!
# Planar Wirtinger Jacobian, Disjoint Root Selection, and Banach Indicatrix / Coarea Formula

This module develops the deterministic planar Jacobian, regular-locus root selection, and
Banach indicatrix / area-coarea formula on open planar domains `U ⊆ ℂ` under standard Lean axioms:
1. **Complex Jacobian vs. real Fréchet determinant**: identifies the Wirtinger complex Jacobian
   `|∂f|² - |∂̄f|²` with `(fderiv ℝ f z).det` and computes the Jacobian of weighted difference maps
   `w ↦ ψ w * (x - H w)` at roots `H z = x`.
2. **Regular locus, Sard's lemma, and measurable root decomposition**: defines `regularLocus U H`,
   proves nullity of the critical values via equal-dimensional Sard's lemma, proves countable
   regular-value preimage structure and compact finiteness
   (`regular_preimage_of_notMem_image_critSet`), and exposes the measurable disjoint root
   decomposition (`PlanarRootDecomp`, `exists_disjoint_root_decomp`).
3. **Deterministic and parameterized planar Banach indicatrix / coarea formula**: proves
   almost-everywhere measurability and exact area-coarea formulas for fiber sums
   `x ↦ ∑' z : ↑(S ∩ H ⁻¹' {x}), g z`, together with a jointly Borel-null critical-value cover
   and parameterized Tonelli coarea identities.
-/

public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2210_06721

/-! ### 1. Complex Jacobian vs. Real Fréchet Determinant -/

private lemma det_linearMap_complex (L : ℂ →ₗ[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

private lemma continuous_det_clm : Continuous (fun L : ℂ →L[ℝ] ℂ ↦ L.det) := by
  have h : (fun L : ℂ →L[ℝ] ℂ ↦ L.det) =
      fun L ↦ (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im :=
    funext fun L ↦ det_linearMap_complex L.toLinearMap
  rw [h]; fun_prop

/-- The Wirtinger complex Jacobian `|∂f(z)|² - |∂̄f(z)|²` equals the real determinant of the
Fréchet derivative `fderiv ℝ f z : ℂ →L[ℝ] ℂ`. -/
theorem complexJacobian_eq_det_fderiv (f : ℂ → ℂ) (z : ℂ) :
    Complex.complexJacobian f z = (fderiv ℝ f z).det := by
  rw [Complex.complexJacobian_apply, Complex.planarWirtingerDeriv_eq_fderiv,
    Complex.planarWirtingerDerivBar_eq_fderiv]
  change ‖(2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)‖ ^ 2 -
      ‖(2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)‖ ^ 2 =
    (fderiv ℝ f z).toLinearMap.det
  rw [det_linearMap_complex]; dsimp only [ContinuousLinearMap.coe_coe]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.normSq_ofNat, Complex.I_re, Complex.I_im]
  ring

private lemma det_mulLeft_complex (c : ℂ) : (LinearMap.mulLeft ℝ c).det = ‖c‖ ^ 2 := by
  rw [det_linearMap_complex]
  simp only [LinearMap.mulLeft_apply, mul_one, Complex.mul_I_re, Complex.mul_I_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- At a zero `H z = 0`, multiplying `H` by a real-differentiable weight `ψ` scales the real
Fréchet determinant by `‖ψ z‖ ^ 2`. -/
theorem det_fderiv_const_mul_at_zero {ψ H : ℂ → ℂ} {z : ℂ}
    (hψ : DifferentiableAt ℝ ψ z) (hH : DifferentiableAt ℝ H z) (hz : H z = 0) :
    (fderiv ℝ (fun w ↦ ψ w * H w) z).det = ‖ψ z‖ ^ 2 * (fderiv ℝ H z).det := by
  have hmul := hψ.hasFDerivAt.fun_mul hH.hasFDerivAt; rw [hz] at hmul
  have hf : fderiv ℝ (fun w ↦ ψ w * H w) z =
      (ContinuousLinearMap.mul ℝ ℂ (ψ z)).comp (fderiv ℝ H z) := by
    rw [hmul.fderiv]; ext v; simp
  rw [hf]
  change ((LinearMap.mulLeft ℝ (ψ z)).comp (fderiv ℝ H z).toLinearMap).det =
    ‖ψ z‖ ^ 2 * (fderiv ℝ H z).toLinearMap.det
  rw [LinearMap.det_comp, det_mulLeft_complex]

/-- At a root `H z = x`, the Wirtinger complex Jacobian of `w ↦ ψ w * (x - H w)` at `z` equals
`‖ψ z‖ ^ 2 * (fderiv ℝ H z).det`. -/
theorem complexJacobian_mul_const_sub_of_eq {ψ H : ℂ → ℂ} {x z : ℂ}
    (hψ : DifferentiableAt ℝ ψ z) (hH : DifferentiableAt ℝ H z) (hz : H z = x) :
    Complex.complexJacobian (fun w ↦ ψ w * (x - H w)) z = ‖ψ z‖ ^ 2 * (fderiv ℝ H z).det := by
  rw [complexJacobian_eq_det_fderiv]
  have hsub : HasFDerivAt (fun w ↦ x - H w) (-fderiv ℝ H z) z := hH.hasFDerivAt.const_sub x
  rw [det_fderiv_const_mul_at_zero hψ hsub.differentiableAt (by simp [hz]), hsub.fderiv]
  congr 1; change (-(fderiv ℝ H z).toLinearMap).det = (fderiv ℝ H z).toLinearMap.det
  rw [det_linearMap_complex, det_linearMap_complex]
  simp only [LinearMap.neg_apply, Complex.neg_re, Complex.neg_im]; ring

/-- The Wirtinger complex Jacobian of `w ↦ ψ w * (H z - H w)` at `w = z` equals
`‖ψ z‖ ^ 2 * (fderiv ℝ H z).det`. -/
theorem complexJacobian_mul_sub_self {ψ H : ℂ → ℂ} {z : ℂ}
    (hψ : DifferentiableAt ℝ ψ z) (hH : DifferentiableAt ℝ H z) :
    Complex.complexJacobian (fun w ↦ ψ w * (H z - H w)) z = ‖ψ z‖ ^ 2 * (fderiv ℝ H z).det :=
  complexJacobian_mul_const_sub_of_eq hψ hH rfl

/-! ### 2. Regular Locus, Sard's Lemma, and Measurable Root Decomposition -/

/-- The open regular locus `{z ∈ U | (fderiv ℝ H z).det ≠ 0}` of a planar map `H` on `U`. -/
def regularLocus (U : Set ℂ) (H : ℂ → ℂ) : Set ℂ := {z ∈ U | (fderiv ℝ H z).det ≠ 0}

/-- Definitional unfolding of `regularLocus`. -/
theorem regularLocus_def (U : Set ℂ) (H : ℂ → ℂ) :
    regularLocus U H = {z ∈ U | (fderiv ℝ H z).det ≠ 0} := by rfl

/-- Membership characterization for `regularLocus`. -/
@[simp, grind =]
theorem mem_regularLocus_iff {U : Set ℂ} {H : ℂ → ℂ} {z : ℂ} :
    z ∈ regularLocus U H ↔ z ∈ U ∧ (fderiv ℝ H z).det ≠ 0 := by rfl

private lemma continuousOn_det_fderiv {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ}
    (hH : ContDiffOn ℝ 1 H U) : ContinuousOn (fun z ↦ (fderiv ℝ H z).det) U :=
  continuous_det_clm.comp_continuousOn (hH.continuousOn_fderiv_of_isOpen hU le_rfl)

/-- For `C¹` maps on an open set `U ⊆ ℂ`, the regular locus `regularLocus U H` is open. -/
theorem isOpen_regularLocus {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ}
    (hH : ContDiffOn ℝ 1 H U) : IsOpen (regularLocus U H) :=
  (continuousOn_det_fderiv hU hH).isOpen_inter_preimage hU isOpen_compl_singleton

private lemma not_surjective_of_det_eq_zero {L : ℂ →L[ℝ] ℂ} (hdet : L.det = 0) :
    ¬ Function.Surjective L := by
  change ¬ Function.Surjective L.toLinearMap
  rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot,
    ← LinearMap.isUnit_iff_ker_eq_bot, LinearMap.isUnit_iff_isUnit_det]
  exact fun h ↦ h.ne_zero hdet

/-- Sard's theorem for `C¹` planar maps: the image of the critical set `U \ regularLocus U H`
has planar Lebesgue measure zero. -/
theorem volume_image_critSet_eq_zero {U : Set ℂ} (hU : IsOpen U)
    {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H U) :
    (volume : Measure ℂ) (H '' (U \ regularLocus U H)) = 0 := by
  apply TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin
      (f' := fun z ↦ fderiv ℝ H z) volume rfl
  · exact fun z hz ↦ ((hH.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz.1)).hasFDerivAt.hasFDerivWithinAt
  · exact fun z hz ↦ not_surjective_of_det_eq_zero (by by_contra hne; exact hz.2 ⟨hz.1, hne⟩)

private def densePt : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
private def openBallQ (b : ℕ × ℕ) : Set ℂ := Metric.ball (densePt b.1) ((b.2 + 1 : ℝ)⁻¹)
private def closedBallQ (b : ℕ × ℕ) : Set ℂ := Metric.closedBall (densePt b.1) ((b.2 + 1 : ℝ)⁻¹)
private def denseIdxQ (b : ℕ × ℕ) : Set ℕ := {n : ℕ | densePt n ∈ openBallQ b}

private lemma exists_denseIdxQ_dist_lt {b : ℕ × ℕ} {z : ℂ} (hz : z ∈ closedBallQ b)
    {ε : ℝ} (hε : 0 < ε) : ∃ n ∈ denseIdxQ b, dist (densePt n) z < ε := by
  have hr : 0 < ((b.2 + 1 : ℝ)⁻¹) := by positivity
  have hz_cl : z ∈ closure (openBallQ b) := by
    rw [openBallQ, closure_ball (densePt b.1) hr.ne']; exact hz
  rcases Metric.mem_closure_iff.mp hz_cl (ε / 2) (half_pos hε) with ⟨y, hyB, hzy⟩
  let δ : ℝ := min (ε / 2) ((b.2 + 1 : ℝ)⁻¹ - dist y (densePt b.1))
  have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr (Metric.mem_ball.mp hyB))
  rcases Metric.mem_closure_iff.mp
    ((TopologicalSpace.denseRange_denseSeq ℂ) y) δ hδ with ⟨_, ⟨n, rfl⟩, hyn⟩
  change dist y (densePt n) < δ at hyn
  have hyd : dist y (densePt b.1) < (b.2 + 1 : ℝ)⁻¹ := Metric.mem_ball.mp hyB
  refine ⟨n, Metric.mem_ball.mpr ?_, ?_⟩
  · linarith [dist_triangle (densePt n) y (densePt b.1), dist_comm (densePt n) y,
      lt_of_lt_of_le hyn (min_le_right _ _)]
  · linarith [dist_triangle (densePt n) y z, dist_comm (densePt n) y, dist_comm z y,
      lt_of_lt_of_le hyn (min_le_left _ _)]

private lemma exists_ballQ_subset_of_mem_open {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ b : ℕ × ℕ, z ∈ openBallQ b ∧ closedBallQ b ⊆ U := by
  rcases Metric.isOpen_iff.mp hU z hz with ⟨δ, hδ, hsub⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (3 / δ)
  have hr_pos : 0 < ((j + 1 : ℝ)⁻¹) := by positivity
  have hr_lt : ((j + 1 : ℝ)⁻¹) < δ / 3 := by
    rw [inv_lt_comm₀ (by positivity) (by positivity), inv_div]; linarith
  rcases Metric.mem_closure_iff.mp
    ((TopologicalSpace.denseRange_denseSeq ℂ) z) ((j + 1 : ℝ)⁻¹) hr_pos with ⟨_, ⟨a, rfl⟩, hza⟩
  change dist z (densePt a) < (j + 1 : ℝ)⁻¹ at hza
  refine ⟨(a, j), Metric.mem_ball.mpr hza, fun w hw ↦ hsub (Metric.mem_ball.mpr ?_)⟩
  linarith [Metric.mem_closedBall.mp hw, dist_triangle w (densePt a) z, dist_comm z (densePt a)]

private def biLipSet {Υ : Type*} (U : Set ℂ) (H : Υ → ℂ → ℂ) (idx : (ℕ × ℕ) × ℕ) : Set Υ := by
  classical
  exact if closedBallQ idx.1 ⊆ U then
    ⋂ (n₁ : ℕ) (n₂ : ℕ), if n₁ ∈ denseIdxQ idx.1 ∧ n₂ ∈ denseIdxQ idx.1 then
      {υ : Υ | (idx.2 + 1 : ℝ)⁻¹ * ‖densePt n₁ - densePt n₂‖ ≤
        ‖H υ (densePt n₁) - H υ (densePt n₂)‖}
    else univ
  else ∅

private def approxPred {Υ : Type*} (H : Υ → ℂ → ℂ) (b : ℕ × ℕ) (k n : ℕ) : Set (ℂ × Υ) := by
  classical
  exact if n ∈ denseIdxQ b then {p : ℂ × Υ | ‖H p.2 (densePt n) - p.1‖ < (k + 1 : ℝ)⁻¹} else ∅

private def goodPair {Υ : Type*} (U : Set ℂ) (H : Υ → ℂ → ℂ)
    (idx : (ℕ × ℕ) × ℕ) : Set (ℂ × Υ) :=
  (univ ×ˢ biLipSet U H idx) ∩ ⋂ k : ℕ, ⋃ n : ℕ, approxPred H idx.1 k n

private def approxPt {Υ : Type*} (U : Set ℂ) (H : Υ → ℂ → ℂ)
    (idx : (ℕ × ℕ) × ℕ) (k : ℕ) (p : ℂ × Υ) : ℂ := by
  classical
  exact if hp : p ∈ goodPair U H idx then
    densePt (Nat.find (mem_iUnion.mp (mem_iInter.mp hp.2 k)))
  else densePt 0

private def rootSel {Υ : Type*} (U : Set ℂ) (H : Υ → ℂ → ℂ)
    (idx : (ℕ × ℕ) × ℕ) (p : ℂ × Υ) : ℂ :=
  limUnder atTop (fun k ↦ approxPt U H idx k p)

private lemma measurableSet_biLipSet {Υ : Type*} [MeasurableSpace Υ] (U : Set ℂ)
    {H : Υ → ℂ → ℂ} (hH_pt : ∀ n, Measurable (fun υ ↦ H υ (densePt n))) (idx : (ℕ × ℕ) × ℕ) :
    MeasurableSet (biLipSet U H idx) := by
  classical
  dsimp only [biLipSet]; split_ifs
  · refine MeasurableSet.iInter fun n₁ ↦ MeasurableSet.iInter fun n₂ ↦ ?_
    split_ifs
    · exact (continuous_norm.measurable.comp ((hH_pt n₁).sub (hH_pt n₂)))
        isClosed_Ici.measurableSet
    · exact MeasurableSet.univ
  · exact MeasurableSet.empty

private lemma measurableSet_approxPred {Υ : Type*} [MeasurableSpace Υ]
    {H : Υ → ℂ → ℂ} (hH_pt : ∀ n, Measurable (fun υ ↦ H υ (densePt n))) (b : ℕ × ℕ) (k n : ℕ) :
    MeasurableSet (approxPred H b k n) := by
  classical
  dsimp only [approxPred]; split_ifs
  · exact (continuous_norm.measurable.comp (((hH_pt n).comp measurable_snd).sub measurable_fst))
      isOpen_Iio.measurableSet
  · exact MeasurableSet.empty

private lemma measurableSet_goodPair {Υ : Type*} [MeasurableSpace Υ] (U : Set ℂ)
    {H : Υ → ℂ → ℂ} (hH_pt : ∀ n, Measurable (fun υ ↦ H υ (densePt n))) (idx : (ℕ × ℕ) × ℕ) :
    MeasurableSet (goodPair U H idx) :=
  (MeasurableSet.univ.prod (measurableSet_biLipSet U hH_pt idx)).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_approxPred hH_pt idx.1 k n)

private lemma approxPt_spec_of_mem {Υ : Type*} {U : Set ℂ} {H : Υ → ℂ → ℂ}
    {idx : (ℕ × ℕ) × ℕ} {p : ℂ × Υ} (hp : p ∈ goodPair U H idx) (r : ℕ) :
    approxPt U H idx r p ∈ openBallQ idx.1 ∧
      ‖H p.2 (approxPt U H idx r p) - p.1‖ < (r + 1 : ℝ)⁻¹ := by
  classical
  let nr : ℕ := Nat.find (mem_iUnion.mp (mem_iInter.mp hp.2 r))
  have hap : approxPt U H idx r p = densePt nr := by simp [approxPt, hp, nr]
  have hspec : p ∈ approxPred H idx.1 r nr := Nat.find_spec (mem_iUnion.mp (mem_iInter.mp hp.2 r))
  dsimp only [approxPred] at hspec; split_ifs at hspec with hmem
  · exact ⟨hap ▸ hmem, hap ▸ hspec⟩
  · exact hspec.elim

private lemma tendsto_approxPt {Υ : Type*} (U : Set ℂ) (H : Υ → ℂ → ℂ)
    (idx : (ℕ × ℕ) × ℕ) (p : ℂ × Υ) :
    Tendsto (fun k ↦ approxPt U H idx k p) atTop (𝓝 (rootSel U H idx p)) := by
  classical
  have hcauchy : CauchySeq (fun k ↦ approxPt U H idx k p) := by
    by_cases hp : p ∈ goodPair U H idx
    · rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (2 * (idx.2 + 1 : ℝ) / ε)
      refine ⟨K, fun k hk l hl ↦ ?_⟩
      have hprop := approxPt_spec_of_mem hp
      have hbi : (idx.2 + 1 : ℝ)⁻¹ * ‖approxPt U H idx k p - approxPt U H idx l p‖ ≤
          ‖H p.2 (approxPt U H idx k p) - H p.2 (approxPt U H idx l p)‖ := by
        have hmem_bi := hp.1.2; dsimp only [biLipSet] at hmem_bi; split_ifs at hmem_bi
        · let nk := Nat.find (mem_iUnion.mp (mem_iInter.mp hp.2 k))
          let nl := Nat.find (mem_iUnion.mp (mem_iInter.mp hp.2 l))
          have h12 := mem_iInter.mp (mem_iInter.mp hmem_bi nk) nl
          split_ifs at h12 with hcond
          · simpa [approxPt, hp, nk, nl] using h12
          · exact absurd ⟨by simpa [approxPt, hp, denseIdxQ, nk] using (hprop k).1,
              by simpa [approxPt, hp, denseIdxQ, nl] using (hprop l).1⟩ hcond
        · exact hmem_bi.elim
      have htri : ‖H p.2 (approxPt U H idx k p) - H p.2 (approxPt U H idx l p)‖ <
          (k + 1 : ℝ)⁻¹ + (l + 1 : ℝ)⁻¹ := by
        rw [← sub_sub_sub_cancel_right (H p.2 (approxPt U H idx k p))
          (H p.2 (approxPt U H idx l p)) p.1]
        exact (norm_sub_le _ _).trans_lt (add_lt_add (hprop k).2 (hprop l).2)
      have hk_le : ((k + 1 : ℝ)⁻¹) ≤ ((K + 1 : ℝ)⁻¹) :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
      have hl_le : ((l + 1 : ℝ)⁻¹) ≤ ((K + 1 : ℝ)⁻¹) :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hl)
      have hK_lt : 2 * (idx.2 + 1 : ℝ) * ((K + 1 : ℝ)⁻¹) < ε := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hK]
      rw [dist_eq_norm]
      have hm_pos : 0 < ((idx.2 : ℝ) + 1) := by positivity
      have hle_sum := (inv_mul_lt_iff₀' hm_pos).mp (lt_of_le_of_lt hbi htri)
      linarith [mul_le_mul_of_nonneg_right (add_le_add hk_le hl_le) hm_pos.le]
    · have hconst : (fun k ↦ approxPt U H idx k p) = fun _ ↦ densePt 0 :=
        funext fun k ↦ by simp [approxPt, hp]
      rw [hconst]; exact cauchySeq_const _
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  simpa [rootSel, hz.limUnder_eq] using hz

private lemma measurable_rootSel {Υ : Type*} [MeasurableSpace Υ] (U : Set ℂ)
    {H : Υ → ℂ → ℂ} (hH_pt : ∀ n, Measurable (fun υ ↦ H υ (densePt n))) (idx : (ℕ × ℕ) × ℕ) :
    Measurable (rootSel U H idx) := by
  classical
  have hgp := measurableSet_goodPair U hH_pt idx
  have hmeas_approx : ∀ k, Measurable (approxPt U H idx k) := fun k ↦ by
    let idxFn : ℂ × Υ → ℕ := fun p ↦
      if hp : p ∈ goodPair U H idx then Nat.find (mem_iUnion.mp (mem_iInter.mp hp.2 k)) else 0
    have hle_meas : ∀ N, MeasurableSet {p | idxFn p ≤ N} := fun N ↦ by
      have heq : {p | idxFn p ≤ N} = (goodPair U H idx)ᶜ ∪
          (goodPair U H idx ∩ ⋃ m ∈ Iic N, approxPred H idx.1 k m) := by
        ext p; by_cases hp : p ∈ goodPair U H idx <;> simp [idxFn, hp, Nat.find_le_iff]
      rw [heq]; exact hgp.compl.union
        (hgp.inter (MeasurableSet.biUnion (Set.finite_Iic N).countable fun m _ ↦
          measurableSet_approxPred hH_pt idx.1 k m))
    have hidx : Measurable idxFn := measurable_to_countable' fun N ↦ by
      rcases eq_or_ne N 0 with rfl | hN
      · convert hle_meas 0 using 1; ext p; simp [idxFn]
      · convert (hle_meas N).diff (hle_meas (N - 1)) using 1
        ext p; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff]
        change idxFn p = N ↔ idxFn p ≤ N ∧ ¬idxFn p ≤ N - 1; omega
    have hap_eq : approxPt U H idx k = densePt ∘ idxFn :=
      funext fun p ↦ by dsimp only [approxPt, idxFn, Function.comp_apply]; split_ifs <;> rfl
    rw [hap_eq]; exact (measurable_of_countable densePt).comp hidx
  exact measurable_of_tendsto_metrizable hmeas_approx
    (tendsto_pi_nhds.mpr (tendsto_approxPt U H idx))

private lemma biLipOn_closedBall_of_mem_biLipSet {Υ : Type*} {U : Set ℂ} (hU : IsOpen U)
    {H : Υ → ℂ → ℂ} {idx : (ℕ × ℕ) × ℕ} {υ : Υ} (hH : ContDiffOn ℝ 1 (H υ) U)
    (hbi : υ ∈ biLipSet U H idx) :
    closedBallQ idx.1 ⊆ U ∧
    ∀ z₁ ∈ closedBallQ idx.1, ∀ z₂ ∈ closedBallQ idx.1,
      (idx.2 + 1 : ℝ)⁻¹ * ‖z₁ - z₂‖ ≤ ‖H υ z₁ - H υ z₂‖ := by
  classical
  dsimp only [biLipSet] at hbi; split_ifs at hbi with hbU; swap; · exact hbi.elim
  refine ⟨hbU, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  choose n₁ hn₁ hd₁ using
    fun k : ℕ ↦ exists_denseIdxQ_dist_lt hz₁ (show 0 < (k + 1 : ℝ)⁻¹ by positivity)
  choose n₂ hn₂ hd₂ using
    fun k : ℕ ↦ exists_denseIdxQ_dist_lt hz₂ (show 0 < (k + 1 : ℝ)⁻¹ by positivity)
  have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht₁ : Tendsto (fun k ↦ densePt (n₁ k)) atTop (𝓝 z₁) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hd₁ k).le) hinv0)
  have ht₂ : Tendsto (fun k ↦ densePt (n₂ k)) atTop (𝓝 z₂) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hd₂ k).le) hinv0)
  have hHt₁ := (hH.continuousOn.continuousAt (hU.mem_nhds (hbU hz₁))).tendsto.comp ht₁
  have hHt₂ := (hH.continuousOn.continuousAt (hU.mem_nhds (hbU hz₂))).tendsto.comp ht₂
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (ht₁.sub ht₂).norm)
    (hHt₁.sub hHt₂).norm (Filter.Eventually.of_forall fun k ↦ ?_)
  have h12 := mem_iInter.mp (mem_iInter.mp hbi (n₁ k)) (n₂ k)
  split_ifs at h12 with hcond
  · exact h12
  · exact absurd ⟨hn₁ k, hn₂ k⟩ hcond

private lemma rootSel_spec {Υ : Type*} {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ}
    {idx : (ℕ × ℕ) × ℕ} {υ : Υ} (hH : ContDiffOn ℝ 1 (H υ) U) (x : ℂ) :
    ((x, υ) ∈ goodPair U H idx →
      rootSel U H idx (x, υ) ∈ closedBallQ idx.1 ∧ H υ (rootSel U H idx (x, υ)) = x) ∧
    (∀ z ∈ closedBallQ idx.1, υ ∈ biLipSet U H idx → H υ z = x →
      (x, υ) ∈ goodPair U H idx ∧ rootSel U H idx (x, υ) = z) := by
  classical
  have hpart1 : (x, υ) ∈ goodPair U H idx →
      rootSel U H idx (x, υ) ∈ closedBallQ idx.1 ∧ H υ (rootSel U H idx (x, υ)) = x := fun hp ↦ by
    have ⟨hbU, _⟩ := biLipOn_closedBall_of_mem_biLipSet hU hH hp.1.2
    have hprop := approxPt_spec_of_mem hp
    have htend := tendsto_approxPt U H idx (x, υ)
    have hzK : rootSel U H idx (x, υ) ∈ closedBallQ idx.1 :=
      Metric.isClosed_closedBall.mem_of_tendsto htend
        (Filter.Eventually.of_forall fun k ↦ Metric.ball_subset_closedBall (hprop k).1)
    have hH_lim1 := (hH.continuousOn.continuousAt (hU.mem_nhds (hbU hzK))).tendsto.comp htend
    have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hH_limx : Tendsto (fun k ↦ H υ (approxPt U H idx k (x, υ))) atTop (𝓝 x) :=
      tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun k ↦ (hprop k).2.le) hinv_lim)
    exact ⟨hzK, tendsto_nhds_unique hH_lim1 hH_limx⟩
  refine ⟨hpart1, fun z hzK hbi hzx ↦ ?_⟩
  have ⟨hbU, hbiOn⟩ := biLipOn_closedBall_of_mem_biLipSet hU hH hbi
  have hp : (x, υ) ∈ goodPair U H idx := by
    refine ⟨⟨trivial, hbi⟩, mem_iInter.mpr fun k ↦ ?_⟩
    rcases Metric.continuousAt_iff.mp (hH.continuousOn.continuousAt (hU.mem_nhds (hbU hzK)))
      ((k + 1 : ℝ)⁻¹) (by positivity) with ⟨δ, hδ, hcont⟩
    obtain ⟨n, hnQ, hdist⟩ := exists_denseIdxQ_dist_lt hzK hδ
    refine mem_iUnion.mpr ⟨n, ?_⟩
    dsimp only [approxPred]; split_ifs
    simpa [dist_eq_norm, hzx] using hcont hdist
  have ⟨hrK, hrx⟩ := hpart1 hp
  have hle := hbiOn (rootSel U H idx (x, υ)) hrK z hzK
  rw [hrx, hzx, sub_self, norm_zero] at hle
  have hnorm0 : ‖rootSel U H idx (x, υ) - z‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) (norm_nonneg _)
  exact ⟨hp, sub_eq_zero.mp (norm_eq_zero.mp hnorm0)⟩

private lemma exists_biLipSet_of_mem_regularLocus {Υ : Type*} {U : Set ℂ} (hU : IsOpen U)
    {H : Υ → ℂ → ℂ} {υ : Υ} (hH : ContDiffOn ℝ 1 (H υ) U)
    {z : ℂ} (hz : z ∈ regularLocus U (H υ)) :
    ∃ idx : (ℕ × ℕ) × ℕ, z ∈ openBallQ idx.1 ∧ υ ∈ biLipSet U H idx := by
  classical
  have hzU : U ∈ 𝓝 z := hU.mem_nhds hz.1
  have hcd : ContDiffAt ℝ 1 (H υ) z := hH.contDiffAt hzU
  have hunit : IsUnit (fderiv ℝ (H υ) z).toLinearMap.det := isUnit_iff_ne_zero.mpr hz.2
  let e : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv
  have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ (H υ) z := by
    ext v; exact LinearMap.equivOfIsUnitDet_apply hunit v
  let c : ℝ := (2 * (‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 1))⁻¹
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have he_low : ∀ v : ℂ, 2 * c * ‖v‖ ≤ ‖fderiv ℝ (H υ) z v‖ := fun v ↦ by
    have hv : ‖v‖ ≤ (‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 1) * ‖fderiv ℝ (H υ) z v‖ := by
      have h1 : e.symm (fderiv ℝ (H υ) z v) = v := by rw [← he]; exact e.symm_apply_apply v
      calc ‖v‖ = ‖e.symm (fderiv ℝ (H υ) z v)‖ := by rw [h1]
        _ ≤ ‖(e.symm : ℂ →L[ℝ] ℂ)‖ * ‖fderiv ℝ (H υ) z v‖ := (e.symm : ℂ →L[ℝ] ℂ).le_opNorm _
        _ ≤ (‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 1) * ‖fderiv ℝ (H υ) z v‖ := by gcongr; linarith
    dsimp only [c]; rw [← div_le_iff₀' (by positivity)] at hv; convert hv using 1; field_simp
  have hstrict := (hcd.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound hc_pos
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_same_iff] at hstrict
  rcases hstrict with ⟨W, hW_nhds, hW_sub⟩
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hzU hW_nhds) with ⟨δ, hδ, hball_sub⟩
  obtain ⟨b, hzB, hb_ball⟩ :=
    exists_ballQ_subset_of_mem_open Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hbU : closedBallQ b ⊆ U := hb_ball.trans (hball_sub.trans inter_subset_left)
  obtain ⟨m, hm⟩ := exists_nat_gt c⁻¹
  have hm_le : ((m + 1 : ℝ)⁻¹) ≤ c := by rw [inv_le_comm₀ (by positivity) hc_pos]; linarith
  refine ⟨(b, m), hzB, ?_⟩
  dsimp only [biLipSet]; split_ifs
  refine mem_iInter.mpr fun n₁ ↦ mem_iInter.mpr fun n₂ ↦ ?_
  split_ifs with hcond
  · have hw₁ : densePt n₁ ∈ W := (hball_sub (hb_ball (Metric.ball_subset_closedBall hcond.1))).2
    have hw₂ : densePt n₂ ∈ W := (hball_sub (hb_ball (Metric.ball_subset_closedBall hcond.2))).2
    have hrem := hW_sub (mk_mem_prod hw₁ hw₂)
    change ‖H υ (densePt n₁) - H υ (densePt n₂) -
        fderiv ℝ (H υ) z (densePt n₁ - densePt n₂)‖ ≤ c * ‖densePt n₁ - densePt n₂‖ at hrem
    have htri := norm_sub_le (H υ (densePt n₁) - H υ (densePt n₂))
      (H υ (densePt n₁) - H υ (densePt n₂) - fderiv ℝ (H υ) z (densePt n₁ - densePt n₂))
    rw [sub_sub_cancel] at htri
    have hc_bi : c * ‖densePt n₁ - densePt n₂‖ ≤ ‖H υ (densePt n₁) - H υ (densePt n₂)‖ := by
      linarith [he_low (densePt n₁ - densePt n₂), htri, hrem]
    exact le_trans (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)) hc_bi
  · exact mem_univ _

/-- Specification of a measurable countable disjoint root decomposition `(Dn, sel, M)` of
`S ∩ regularLocus U (H υ)` for a parameterized planar family `H : Υ → ℂ → ℂ`. -/
def PlanarRootDecomp {Υ : Type*} [MeasurableSpace Υ] (U S : Set ℂ) (H : Υ → ℂ → ℂ)
    (Dn : ℕ → Υ → Set ℂ) (sel : ℕ → ℂ × Υ → ℂ) (M : ℕ → Set (ℂ × Υ)) : Prop :=
  (∀ n, MeasurableSet {q : Υ × ℂ | q.2 ∈ Dn n q.1}) ∧
  (∀ n, Measurable (sel n)) ∧
  (∀ n, MeasurableSet (M n)) ∧
  (∀ υ, Pairwise (Function.onFun Disjoint (fun n ↦ Dn n υ))) ∧
  (∀ n υ, Dn n υ ⊆ S) ∧
  (∀ υ, ContDiffOn ℝ 1 (H υ) U →
    (⋃ n, Dn n υ) = S ∩ regularLocus U (H υ) ∧
    (∀ n, InjOn (H υ) (Dn n υ)) ∧
    (∀ n x, ((x, υ) ∈ M n ↔ x ∈ H υ '' Dn n υ)) ∧
    (∀ n, ∀ z ∈ Dn n υ, sel n (H υ z, υ) = z) ∧
    (∀ n x, (x, υ) ∈ M n → Dn n υ ∩ H υ ⁻¹' {x} = {sel n (x, υ)}) ∧
    (∀ n x, (x, υ) ∉ M n → Dn n υ ∩ H υ ⁻¹' {x} = ∅))

/-- Definitional unfolding of `PlanarRootDecomp`. -/
theorem PlanarRootDecomp_def {Υ : Type*} [MeasurableSpace Υ] (U S : Set ℂ) (H : Υ → ℂ → ℂ)
    (Dn : ℕ → Υ → Set ℂ) (sel : ℕ → ℂ × Υ → ℂ) (M : ℕ → Set (ℂ × Υ)) :
    PlanarRootDecomp U S H Dn sel M ↔
      (∀ n, MeasurableSet {q : Υ × ℂ | q.2 ∈ Dn n q.1}) ∧
      (∀ n, Measurable (sel n)) ∧
      (∀ n, MeasurableSet (M n)) ∧
      (∀ υ, Pairwise (Function.onFun Disjoint (fun n ↦ Dn n υ))) ∧
      (∀ n υ, Dn n υ ⊆ S) ∧
      (∀ υ, ContDiffOn ℝ 1 (H υ) U →
        (⋃ n, Dn n υ) = S ∩ regularLocus U (H υ) ∧
        (∀ n, InjOn (H υ) (Dn n υ)) ∧
        (∀ n x, ((x, υ) ∈ M n ↔ x ∈ H υ '' Dn n υ)) ∧
        (∀ n, ∀ z ∈ Dn n υ, sel n (H υ z, υ) = z) ∧
        (∀ n x, (x, υ) ∈ M n → Dn n υ ∩ H υ ⁻¹' {x} = {sel n (x, υ)}) ∧
        (∀ n x, (x, υ) ∉ M n → Dn n υ ∩ H υ ⁻¹' {x} = ∅)) := Iff.rfl

section PlanarRootDecompAPI

variable {Υ : Type*} [MeasurableSpace Υ] {U S : Set ℂ} {H : Υ → ℂ → ℂ}
  {Dn : ℕ → Υ → Set ℂ} {sel : ℕ → ℂ × Υ → ℂ} {M : ℕ → Set (ℂ × Υ)}

theorem PlanarRootDecomp.measurableSet_Dn (h : PlanarRootDecomp U S H Dn sel M) (n : ℕ) :
    MeasurableSet {q : Υ × ℂ | q.2 ∈ Dn n q.1} := h.1 n
theorem PlanarRootDecomp.measurableSet_Dn_at (h : PlanarRootDecomp U S H Dn sel M)
    (υ : Υ) (n : ℕ) : MeasurableSet (Dn n υ) :=
  (h.1 n).preimage (measurable_const.prodMk measurable_id)
theorem PlanarRootDecomp.measurable_sel (h : PlanarRootDecomp U S H Dn sel M) (n : ℕ) :
    Measurable (sel n) := h.2.1 n
theorem PlanarRootDecomp.measurableSet_image (h : PlanarRootDecomp U S H Dn sel M) (n : ℕ) :
    MeasurableSet (M n) := h.2.2.1 n
theorem PlanarRootDecomp.measurableSet_image_at (h : PlanarRootDecomp U S H Dn sel M)
    (υ : Υ) (n : ℕ) : MeasurableSet {x : ℂ | (x, υ) ∈ M n} :=
  (h.2.2.1 n).preimage (measurable_id.prodMk measurable_const)
theorem PlanarRootDecomp.pairwise_disjoint (h : PlanarRootDecomp U S H Dn sel M) (υ : Υ) :
    Pairwise (Function.onFun Disjoint (fun n ↦ Dn n υ)) := h.2.2.2.1 υ
theorem PlanarRootDecomp.subset (h : PlanarRootDecomp U S H Dn sel M) (n : ℕ) (υ : Υ) :
    Dn n υ ⊆ S := h.2.2.2.2.1 n υ
theorem PlanarRootDecomp.iUnion_eq (h : PlanarRootDecomp U S H Dn sel M) {υ : Υ}
    (hsm : ContDiffOn ℝ 1 (H υ) U) : (⋃ n, Dn n υ) = S ∩ regularLocus U (H υ) :=
  (h.2.2.2.2.2 υ hsm).1
theorem PlanarRootDecomp.injOn (h : PlanarRootDecomp U S H Dn sel M) {υ : Υ}
    (hsm : ContDiffOn ℝ 1 (H υ) U) (n : ℕ) : InjOn (H υ) (Dn n υ) :=
  (h.2.2.2.2.2 υ hsm).2.1 n
theorem PlanarRootDecomp.mem_image_iff (h : PlanarRootDecomp U S H Dn sel M) {υ : Υ}
    (hsm : ContDiffOn ℝ 1 (H υ) U) (n : ℕ) (x : ℂ) : (x, υ) ∈ M n ↔ x ∈ H υ '' Dn n υ :=
  (h.2.2.2.2.2 υ hsm).2.2.1 n x
theorem PlanarRootDecomp.sel_apply (h : PlanarRootDecomp U S H Dn sel M) {υ : Υ}
    (hsm : ContDiffOn ℝ 1 (H υ) U) (n : ℕ) {z : ℂ} (hz : z ∈ Dn n υ) :
    sel n (H υ z, υ) = z := (h.2.2.2.2.2 υ hsm).2.2.2.1 n z hz
theorem PlanarRootDecomp.inter_preimage_of_mem (h : PlanarRootDecomp U S H Dn sel M) {υ : Υ}
    (hsm : ContDiffOn ℝ 1 (H υ) U) (n : ℕ) {x : ℂ} (hx : (x, υ) ∈ M n) :
    Dn n υ ∩ H υ ⁻¹' {x} = {sel n (x, υ)} := (h.2.2.2.2.2 υ hsm).2.2.2.2.1 n x hx
theorem PlanarRootDecomp.inter_preimage_of_notMem (h : PlanarRootDecomp U S H Dn sel M) {υ : Υ}
    (hsm : ContDiffOn ℝ 1 (H υ) U) (n : ℕ) {x : ℂ} (hx : (x, υ) ∉ M n) :
    Dn n υ ∩ H υ ⁻¹' {x} = ∅ := (h.2.2.2.2.2 υ hsm).2.2.2.2.2 n x hx

end PlanarRootDecompAPI

/-- Existence of a measurable countable disjoint root decomposition for any open `U ⊆ ℂ`,
measurable `S ⊆ U`, and pointwise-measurable family `H : Υ → ℂ → ℂ`. -/
theorem exists_disjoint_root_decomp {Υ : Type*} [MeasurableSpace Υ]
    {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S) (_hSU : S ⊆ U)
    {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z)) :
    ∃ Dn sel M, PlanarRootDecomp U S H Dn sel M := by
  classical
  have hH_pt : ∀ n, Measurable (fun υ ↦ H υ (densePt n)) := fun n ↦ hH_meas (densePt n)
  let eIdx : ℕ ≃ (ℕ × ℕ) × ℕ :=
    Nat.pairEquiv.symm.trans (Nat.pairEquiv.symm.prodCongr (Equiv.refl ℕ))
  let En : ℕ → Υ → Set ℂ := fun n υ ↦
    if υ ∈ biLipSet U H (eIdx n) then S ∩ openBallQ (eIdx n).1 else ∅
  let Dn : ℕ → Υ → Set ℂ := fun n υ ↦ En n υ \ ⋃ j : Fin n, En j.1 υ
  let sel : ℕ → ℂ × Υ → ℂ := fun n ↦ rootSel U H (eIdx n)
  let M : ℕ → Set (ℂ × Υ) := fun n ↦
    goodPair U H (eIdx n) ∩ (fun p : ℂ × Υ ↦ (p.2, sel n p)) ⁻¹' {q : Υ × ℂ | q.2 ∈ Dn n q.1}
  have hEn_meas : ∀ k, MeasurableSet {q : Υ × ℂ | q.2 ∈ En k q.1} := fun k ↦ by
    have heq : {q : Υ × ℂ | q.2 ∈ En k q.1} =
        biLipSet U H (eIdx k) ×ˢ (S ∩ openBallQ (eIdx k).1) := by
      ext ⟨υ, z⟩; by_cases h : υ ∈ biLipSet U H (eIdx k) <;> simp [En, h]
    rw [heq]; exact (measurableSet_biLipSet U hH_pt (eIdx k)).prod
      (hS.inter Metric.isOpen_ball.measurableSet)
  have hDn_meas : ∀ n, MeasurableSet {q : Υ × ℂ | q.2 ∈ Dn n q.1} := fun n ↦ by
    have heq : {q : Υ × ℂ | q.2 ∈ Dn n q.1} =
        {q : Υ × ℂ | q.2 ∈ En n q.1} ∩ ⋂ j : Fin n, {q : Υ × ℂ | q.2 ∈ En j.1 q.1}ᶜ := by
      ext ⟨υ, z⟩; simp [Dn, mem_iUnion]
    rw [heq]; exact (hEn_meas n).inter (MeasurableSet.iInter fun j ↦ (hEn_meas j.1).compl)
  have hsel_meas : ∀ n, Measurable (sel n) := fun n ↦ measurable_rootSel U hH_pt (eIdx n)
  have hM_meas : ∀ n, MeasurableSet (M n) := fun n ↦
    (measurableSet_goodPair U hH_pt (eIdx n)).inter
      ((measurable_snd.prodMk (hsel_meas n)) (hDn_meas n))
  have hD_disj : ∀ υ, Pairwise (Function.onFun Disjoint (fun n ↦ Dn n υ)) := fun υ m n hmn ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro z hzm hzn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hzn.2 (mem_iUnion.mpr ⟨⟨m, hlt⟩, hzm.1⟩)
    · exact hzm.2 (mem_iUnion.mpr ⟨⟨n, hgt⟩, hzn.1⟩)
  have hD_subS : ∀ n υ, Dn n υ ⊆ S := fun n υ z hz ↦ by
    have hzE := hz.1; dsimp only [En] at hzE; split_ifs at hzE
    · exact hzE.1
    · exact hzE.elim
  refine ⟨Dn, sel, M, hDn_meas, hsel_meas, hM_meas, hD_disj, hD_subS, fun υ hsm ↦ ?_⟩
  have hD_union : (⋃ n, Dn n υ) = S ∩ regularLocus U (H υ) := by
    apply Subset.antisymm
    · refine iUnion_subset fun n z hzD ↦ ⟨hD_subS n υ hzD, ?_⟩
      have hzE := hzD.1; dsimp only [En] at hzE; split_ifs at hzE with hbi
      · have ⟨hbU, hbiOn⟩ := biLipOn_closedBall_of_mem_biLipSet hU hsm hbi
        have hzK := Metric.ball_subset_closedBall hzE.2
        refine ⟨hbU hzK, fun hdet0 ↦ ?_⟩
        obtain ⟨v, hv_ne, hv0⟩ : ∃ v : ℂ, v ≠ 0 ∧ fderiv ℝ (H υ) z v = 0 := by
          by_contra h; push Not at h
          have hinj : Function.Injective (fderiv ℝ (H υ) z).toLinearMap := fun u w huw ↦
            by_contra fun hne ↦ h (u - w) (sub_ne_zero.mpr hne) (by
              change (fderiv ℝ (H υ) z).toLinearMap (u - w) = 0
              rw [map_sub, sub_eq_zero]; exact huw)
          exact not_surjective_of_det_eq_zero hdet0 (LinearMap.injective_iff_surjective.mp hinj)
        have hdiff := ((hsm.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (hbU hzK))).hasFDerivAt
        rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hzE.2)
          (hdiff.isLittleO.bound (show 0 < ((eIdx n).2 + 1 : ℝ)⁻¹ / 2 by positivity))) with
          ⟨δ, hδ, hδ_sub⟩
        let t : ℝ := (δ / 2) / ‖v‖
        have ht_pos : 0 < t := div_pos (half_pos hδ) (norm_pos_iff.mpr hv_ne)
        have hmem_zv : z + t • v ∈ Metric.ball z δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)]
          linarith
        have hrem := (hδ_sub hmem_zv).2
        change ‖H υ (z + t • v) - H υ z - fderiv ℝ (H υ) z (z + t • v - z)‖ ≤
          ((eIdx n).2 + 1 : ℝ)⁻¹ / 2 * ‖z + t • v - z‖ at hrem
        rw [add_sub_cancel_left, ContinuousLinearMap.map_smul, hv0, smul_zero, sub_zero] at hrem
        have hlow := hbiOn (z + t • v) (Metric.ball_subset_closedBall (hδ_sub hmem_zv).1) z hzK
        rw [add_sub_cancel_left] at hlow
        have htv_pos : 0 < ‖t • v‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          exact mul_pos ht_pos (norm_pos_iff.mpr hv_ne)
        linarith [mul_lt_mul_of_pos_right
          (half_lt_self (show (0 : ℝ) < ((eIdx n).2 + 1 : ℝ)⁻¹ by positivity)) htv_pos]
      · exact hzE.elim
    · intro z ⟨hzS, hz_reg⟩
      obtain ⟨idx, hzB, hbi⟩ := exists_biLipSet_of_mem_regularLocus hU hsm hz_reg
      have hex : ∃ n, z ∈ En n υ := ⟨eIdx.symm idx, by simp [En, hbi, hzS, hzB]⟩
      refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      simp only [mem_iUnion, not_exists]; exact fun j ↦ Nat.find_min hex j.2
  have hinj : ∀ n, InjOn (H υ) (Dn n υ) := fun n z₁ hz₁ z₂ hz₂ hEq ↦ by
    have hzE₁ := hz₁.1; have hzE₂ := hz₂.1
    dsimp only [En] at hzE₁ hzE₂; split_ifs at hzE₁ with hbi; swap; · exact hzE₁.elim
    simp only [hbi, ↓reduceIte] at hzE₂
    have ⟨_, hbiOn⟩ := biLipOn_closedBall_of_mem_biLipSet hU hsm hbi
    have hle := hbiOn z₁ (Metric.ball_subset_closedBall hzE₁.2) z₂
      (Metric.ball_subset_closedBall hzE₂.2)
    rw [hEq, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) (norm_nonneg _)))
  have hsel_eq : ∀ n, ∀ z ∈ Dn n υ, sel n (H υ z, υ) = z := fun n z hzD ↦ by
    have hzE := hzD.1; dsimp only [En] at hzE; split_ifs at hzE with hbi
    · exact ((rootSel_spec hU hsm (idx := eIdx n) (H υ z)).2 z
        (Metric.ball_subset_closedBall hzE.2) hbi rfl).2
    · exact hzE.elim
  have hM_iff : ∀ n x, (x, υ) ∈ M n ↔ x ∈ H υ '' Dn n υ := fun n x ↦ by
    constructor
    · rintro ⟨hgp, hrsD⟩
      exact ⟨sel n (x, υ), hrsD, ((rootSel_spec hU hsm (idx := eIdx n) x).1 hgp).2⟩
    · rintro ⟨z, hzD, rfl⟩
      have hzE := hzD.1; dsimp only [En] at hzE; split_ifs at hzE with hbi; swap; · exact hzE.elim
      have ⟨hgp, hrs⟩ := (rootSel_spec hU hsm (idx := eIdx n) (H υ z)).2 z
        (Metric.ball_subset_closedBall hzE.2) hbi rfl
      exact ⟨hgp, by simpa [sel, hrs] using hzD⟩
  refine ⟨hD_union, hinj, hM_iff, hsel_eq, fun n x hMx ↦ ?_, fun n x hnMx ↦ ?_⟩
  · rcases (hM_iff n x).mp hMx with ⟨z₀, hz₀D, rfl⟩
    rw [hsel_eq n z₀ hz₀D]
    exact Subset.antisymm
      (fun z ⟨hzD, hzx⟩ ↦ mem_singleton_iff.mpr (hinj n hzD hz₀D hzx)) (by simp [hz₀D])
  · exact eq_empty_iff_forall_notMem.mpr fun z ⟨hzD, hzx⟩ ↦
      hnMx ((hM_iff n x).mpr ⟨z, hzD, hzx⟩)

/-- Outside the null critical value set `H '' (U \ regularLocus U H)`, every root of `H · = x`
in `U` is regular, `U ∩ H ⁻¹' {x}` is countable, and `K ∩ H ⁻¹' {x}` is finite for every compact
`K ⊆ U`. -/
theorem regular_preimage_of_notMem_image_critSet {U : Set ℂ} (hU : IsOpen U)
    {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H U) {x : ℂ}
    (hx : x ∉ H '' (U \ regularLocus U H)) :
    (∀ z ∈ U, H z = x → z ∈ regularLocus U H) ∧
    (U ∩ H ⁻¹' {x}).Countable ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ U → (K ∩ H ⁻¹' {x}).Finite) := by
  have hreg : ∀ z ∈ U, H z = x → z ∈ regularLocus U H := fun z hzU hzx ↦ by
    by_contra hnot; exact hx ⟨z, ⟨hzU, hnot⟩, hzx⟩
  obtain ⟨Dn, _, _, hdecomp⟩ := exists_disjoint_root_decomp (Υ := Unit)
    hU hU.measurableSet Subset.rfl (H := fun _ ↦ H) (fun _ ↦ measurable_const)
  have hsub : ∀ n, (Dn n () ∩ H ⁻¹' {x}).Subsingleton := fun n z₁ hz₁ z₂ hz₂ ↦
    (hdecomp.injOn hH n) hz₁.1 hz₂.1 (hz₁.2.trans hz₂.2.symm)
  have hU_eq : U ∩ H ⁻¹' {x} = ⋃ n, Dn n () ∩ H ⁻¹' {x} := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, ← iUnion_inter,
      hdecomp.iUnion_eq hH]
    exact ⟨fun ⟨hzU, hzx⟩ ↦ ⟨⟨hzU, hreg z hzU hzx⟩, hzx⟩, fun ⟨⟨hzU, _⟩, hzx⟩ ↦ ⟨hzU, hzx⟩⟩
  refine ⟨hreg, hU_eq ▸ countable_iUnion fun n ↦ (hsub n).countable, fun K hK hKU ↦ ?_⟩
  classical
  have hcov : ∀ z : ℂ, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      (z ∈ K → (V ∩ (K ∩ H ⁻¹' {x})).Subsingleton) := fun z ↦ by
    by_cases hzK : z ∈ K
    · by_cases hzx : H z = x
      · obtain ⟨idx, hzB, hbi⟩ := exists_biLipSet_of_mem_regularLocus (Υ := Unit) (υ := ())
          (H := fun _ ↦ H) hU hH (hreg z (hKU hzK) hzx)
        have ⟨_, hbiOn⟩ := biLipOn_closedBall_of_mem_biLipSet (Υ := Unit) (υ := ())
          (H := fun _ ↦ H) hU hH hbi
        refine ⟨openBallQ idx.1, Metric.isOpen_ball, hzB, fun _ w₁ hw₁ w₂ hw₂ ↦ ?_⟩
        have hle := hbiOn w₁ (Metric.ball_subset_closedBall hw₁.1)
          w₂ (Metric.ball_subset_closedBall hw₂.1)
        rw [hw₁.2.2, hw₂.2.2, sub_self, norm_zero] at hle
        exact sub_eq_zero.mp (norm_eq_zero.mp
          (le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) (norm_nonneg _)))
      · have hnhd : (H ⁻¹' {x}ᶜ) ∈ 𝓝 z :=
          (hH.continuousOn.continuousAt (hU.mem_nhds (hKU hzK))).preimage_mem_nhds
            (isOpen_compl_singleton.mem_nhds hzx)
        rcases mem_nhds_iff.mp hnhd with ⟨V, hV_sub, hV_open, hzV⟩
        exact ⟨V, hV_open, hzV, fun _ w₁ hw₁ _ _ ↦ absurd hw₁.2.2 (hV_sub hw₁.1)⟩
    · exact ⟨univ, isOpen_univ, mem_univ z, fun hz ↦ absurd hz hzK⟩
  choose V hV_open hzV hV_sub using hcov
  obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image (fun z _ ↦ hV_open z)
    fun z hz ↦ mem_biUnion hz (hzV z)
  refine (htfin.biUnion fun z hzt ↦ (hV_sub z (htK hzt)).finite).subset fun w hw ↦ ?_
  rcases mem_iUnion₂.mp (htcov hw.1) with ⟨z, hzt, hwVz⟩
  exact mem_iUnion₂.mpr ⟨z, hzt, hwVz, hw⟩

/-! ### 3. Deterministic and Parameterized Planar Banach Indicatrix / Coarea Formula -/

private lemma tsum_preimage_eq_tsum_indicator {Υ : Type*} [MeasurableSpace Υ]
    {U S : Set ℂ} (hSU : S ⊆ U) {H : Υ → ℂ → ℂ} {Dn : ℕ → Υ → Set ℂ}
    {sel : ℕ → ℂ × Υ → ℂ} {M : ℕ → Set (ℂ × Υ)} (hdecomp : PlanarRootDecomp U S H Dn sel M)
    {υ : Υ} (hsm : ContDiffOn ℝ 1 (H υ) U) {g : Υ → ℂ → ℝ≥0∞}
    {x : ℂ} (hx : x ∉ H υ '' (U \ regularLocus U (H υ))) :
    (∑' z : ↑(S ∩ H υ ⁻¹' {x}), g υ z) =
      ∑' n : ℕ, (M n).indicator (fun p : ℂ × Υ ↦ g p.2 (sel n p)) (x, υ) := by
  have hS_eq : S ∩ H υ ⁻¹' {x} = ⋃ n : ℕ, Dn n υ ∩ H υ ⁻¹' {x} := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, ← iUnion_inter,
      hdecomp.iUnion_eq hsm]
    refine ⟨fun ⟨hzS, hzx⟩ ↦ ⟨⟨hzS, ?_⟩, hzx⟩, fun ⟨⟨hzS, _⟩, hzx⟩ ↦ ⟨hzS, hzx⟩⟩
    by_contra hnot; exact hx ⟨z, ⟨hSU hzS, hnot⟩, hzx⟩
  have hdisj : Set.univ.PairwiseDisjoint (fun n : ℕ ↦ Dn n υ ∩ H υ ⁻¹' {x}) := fun m _ n _ hmn ↦
    (hdecomp.pairwise_disjoint υ hmn).mono inter_subset_left inter_subset_left
  rw [hS_eq, tsum_iUnion hdisj]
  refine tsum_congr fun n ↦ ?_
  by_cases hxM : (x, υ) ∈ M n
  · rw [indicator_of_mem hxM, hdecomp.inter_preimage_of_mem hsm n hxM, tsum_singleton]
  · rw [indicator_of_notMem hxM, hdecomp.inter_preimage_of_notMem hsm n hxM]; simp

private lemma measurable_indicator_rootSel {U S : Set ℂ} {H : ℂ → ℂ} {Dn : ℕ → Unit → Set ℂ}
    {sel : ℕ → ℂ × Unit → ℂ} {M : ℕ → Set (ℂ × Unit)}
    (hdecomp : PlanarRootDecomp U S (fun _ ↦ H) Dn sel M) {g : ℂ → ℝ≥0∞} (hg : Measurable g)
    (n : ℕ) :
    Measurable (fun x : ℂ ↦ (M n).indicator (fun p : ℂ × Unit ↦ g (sel n p)) (x, ())) := by
  have h_eq : (fun x : ℂ ↦ (M n).indicator (fun p : ℂ × Unit ↦ g (sel n p)) (x, ())) =
      {x : ℂ | (x, ()) ∈ M n}.indicator (fun x ↦ g (sel n (x, ()))) := by
    ext x; by_cases hx : (x, ()) ∈ M n <;> simp [hx]
  rw [h_eq]
  exact (hg.comp ((hdecomp.measurable_sel n).comp
    (measurable_id.prodMk measurable_const))).indicator (hdecomp.measurableSet_image_at () n)

/-- Outside the critical values, the fiber sum `x ↦ ∑' z : ↑(S ∩ H ⁻¹' {x}), g z` agrees with
a countable Borel sum of measurable selectors, hence is `AEMeasurable` with respect to planar
Lebesgue measure `volume`. -/
theorem aemeasurable_tsum_preimage {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S)
    (hSU : S ⊆ U) {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H U) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    AEMeasurable (fun x : ℂ ↦ ∑' z : ↑(S ∩ H ⁻¹' {x}), g z) (volume : Measure ℂ) := by
  obtain ⟨Dn, sel, M, hdecomp⟩ := exists_disjoint_root_decomp (Υ := Unit)
    hU hS hSU (H := fun _ ↦ H) (fun _ ↦ measurable_const)
  have hsum : Measurable (fun x : ℂ ↦
      ∑' n : ℕ, (M n).indicator (fun p : ℂ × Unit ↦ g (sel n p)) (x, ())) :=
    Measurable.tsum fun n ↦ measurable_indicator_rootSel hdecomp hg n
  refine hsum.aemeasurable.congr ?_
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (volume_image_critSet_eq_zero hU hH)
  by_contra hnot
  exact hx (tsum_preimage_eq_tsum_indicator hSU hdecomp hH (g := fun _ ↦ g) hnot).symm

/-- Weighted planar Banach indicatrix / area-coarea formula on an open set `U ⊆ ℂ`: for `C¹`
`H` on `U`, measurable `S ⊆ U`, and measurable `w, g : ℂ → ℝ≥0∞`, integrating `w x` times the
fiber sum over `S ∩ H ⁻¹' {x}` equals integrating `|(fderiv ℝ H z).det| * (w (H z) * g z)` over
`S`. -/
theorem lintegral_mul_tsum_preimage_eq {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S)
    (hSU : S ⊆ U) {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H U) {w g : ℂ → ℝ≥0∞}
    (hw : Measurable w) (hg : Measurable g) :
    ∫⁻ x : ℂ, w x * (∑' z : ↑(S ∩ H ⁻¹' {x}), g z) ∂(volume : Measure ℂ) =
      ∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ H z).det| * (w (H z) * g z)
        ∂(volume : Measure ℂ) := by
  obtain ⟨Dn, sel, M, hdecomp⟩ := exists_disjoint_root_decomp (Υ := Unit)
    hU hS hSU (H := fun _ ↦ H) (fun _ ↦ measurable_const)
  let φ : ℕ → ℂ → ℝ≥0∞ := fun n x ↦
    (M n).indicator (fun p : ℂ × Unit ↦ w p.1 * g (sel n p)) (x, ())
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦ by
    have h_eq : φ n = {x : ℂ | (x, ()) ∈ M n}.indicator (fun x ↦ w x * g (sel n (x, ()))) := by
      ext x; by_cases hx : (x, ()) ∈ M n <;> simp [φ, hx]
    rw [h_eq]
    exact (hw.mul (hg.comp ((hdecomp.measurable_sel n).comp
      (measurable_id.prodMk measurable_const)))).indicator (hdecomp.measurableSet_image_at () n)
  have hae : (fun x : ℂ ↦ w x * (∑' z : ↑(S ∩ H ⁻¹' {x}), g z)) =ᵐ[volume]
      fun x : ℂ ↦ ∑' n : ℕ, φ n x := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (volume_image_critSet_eq_zero hU hH)
    by_contra hnot; apply hx
    rw [tsum_preimage_eq_tsum_indicator hSU hdecomp hH (υ := ()) (g := fun _ ↦ g) hnot,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; by_cases hxM : (x, ()) ∈ M n <;> simp [φ, hxM]
  rw [lintegral_congr_ae hae, lintegral_tsum fun n ↦ (hφ_meas n).aemeasurable]
  have hterm : ∀ n : ℕ, ∫⁻ x : ℂ, φ n x ∂volume =
      ∫⁻ z in Dn n (), ENNReal.ofReal |(fderiv ℝ H z).det| * (w (H z) * g z) ∂volume := by
    intro n
    have hM_eq : {x : ℂ | (x, ()) ∈ M n} = H '' Dn n () := Set.ext (hdecomp.mem_image_iff hH n)
    have h_eq : φ n = (H '' Dn n ()).indicator (fun x ↦ w x * g (sel n (x, ()))) := by
      ext x; rw [← hM_eq]; by_cases hx : (x, ()) ∈ M n <;> simp [φ, hx]
    rw [h_eq, lintegral_indicator (hM_eq ▸ hdecomp.measurableSet_image_at () n),
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (hdecomp.measurableSet_Dn_at () n)
        (fun z hz ↦ ((hH.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (hSU (hdecomp.subset n () hz)))).hasFDerivAt.hasFDerivWithinAt)
        (hdecomp.injOn hH n)]
    refine setLIntegral_congr_fun (hdecomp.measurableSet_Dn_at () n) fun z hz ↦ ?_
    rw [hdecomp.sel_apply hH n hz]
  simp_rw [hterm]
  rw [← lintegral_iUnion (fun n ↦ hdecomp.measurableSet_Dn_at () n)
    (hdecomp.pairwise_disjoint ()), hdecomp.iUnion_eq hH]
  have hreg := (isOpen_regularLocus hU hH).measurableSet
  conv_rhs =>
    rw [← inter_union_sdiff S (regularLocus U H),
      lintegral_union (hS.diff hreg) (disjoint_sdiff_self_right.mono_left inter_subset_right),
      setLIntegral_congr_fun (hS.diff hreg) (g := fun _ ↦ 0) fun z hz ↦ by
        have h0 : (fderiv ℝ H z).det = 0 := not_not.mp fun hne ↦ hz.2 ⟨hSU hz.1, hne⟩
        simp [h0]]
  simp

/-- Deterministic planar Banach indicatrix / area-coarea formula on an open set `U ⊆ ℂ`. -/
theorem lintegral_tsum_preimage_eq_lintegral_abs_det_fderiv_mul {U S : Set ℂ} (hU : IsOpen U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) {H : ℂ → ℂ} (hH : ContDiffOn ℝ 1 H U)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : ℂ, (∑' z : ↑(S ∩ H ⁻¹' {x}), g z) ∂(volume : Measure ℂ) =
      ∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ H z).det| * g z ∂(volume : Measure ℂ) := by
  simpa only [one_mul] using
    lintegral_mul_tsum_preimage_eq hU hS hSU hH measurable_const hg (w := fun _ ↦ 1)

/-- Shifted weighted planar Banach indicatrix formula for `w ↦ ψ w * (x - H w)` when `ψ` is
nonvanishing on `S`. -/
theorem lintegral_tsum_preimage_const_sub_eq {U S : Set ℂ} (hU : IsOpen U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) {ψ H : ℂ → ℂ}
    (hψ_ne : ∀ z ∈ S, ψ z ≠ 0) (hH : ContDiffOn ℝ 1 H U) {w g : ℂ → ℝ≥0∞}
    (hw : Measurable w) (hg : Measurable g) :
    ∫⁻ x : ℂ, w x * (∑' z : ↑(S ∩ (fun z ↦ ψ z * (x - H z)) ⁻¹' {0}), g z)
        ∂(volume : Measure ℂ) =
      ∫⁻ z in S, ENNReal.ofReal |(fderiv ℝ H z).det| * (w (H z) * g z)
        ∂(volume : Measure ℂ) := by
  have h_eq : ∀ x : ℂ, S ∩ (fun z ↦ ψ z * (x - H z)) ⁻¹' {0} = S ∩ H ⁻¹' {x} := fun x ↦ by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mul_eq_zero, sub_eq_zero]
    exact ⟨fun ⟨hzS, h⟩ ↦ ⟨hzS, (h.resolve_left (hψ_ne z hzS)).symm⟩,
      fun ⟨hzS, h⟩ ↦ ⟨hzS, Or.inr h.symm⟩⟩
  have htsum : ∀ x : ℂ, (∑' z : ↑(S ∩ (fun z ↦ ψ z * (x - H z)) ⁻¹' {0}), g z) =
      ∑' z : ↑(S ∩ H ⁻¹' {x}), g z := fun x ↦
    (Equiv.subtypeEquiv (Equiv.refl ℂ) fun z ↦ by rw [h_eq x]; exact Iff.rfl).tsum_eq
      (fun z : ↑(S ∩ H ⁻¹' {x}) ↦ g z.1)
  simp_rw [htsum]; exact lintegral_mul_tsum_preimage_eq hU hS hSU hH hw hg

private def sqBox (c : ℂ) (r : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - c.re| ≤ r ∧ |z.im - c.im| ≤ r}

private lemma sqBox_eq_preimage (c : ℂ) (r : ℝ) :
    sqBox c r = Complex.equivRealProd ⁻¹'
      (Icc (c.re - r) (c.re + r) ×ˢ Icc (c.im - r) (c.im + r)) := by
  ext z
  simp only [sqBox, mem_ofPred_eq, mem_preimage, Complex.equivRealProd_apply, mem_prod,
    mem_Icc, abs_le]
  constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma isCompact_sqBox (c : ℂ) (r : ℝ) : IsCompact (sqBox c r) :=
  (sqBox_eq_preimage c r).symm ▸
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

private lemma convex_sqBox (c : ℂ) (r : ℝ) : Convex ℝ (sqBox c r) :=
  (sqBox_eq_preimage c r).symm ▸ ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage
    Complex.equivRealProdLm.toLinearMap

private lemma center_mem_sqBox (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : c ∈ sqBox c r :=
  ⟨by simpa using hr, by simpa using hr⟩

private lemma norm_sub_le_of_mem_sqBox {c z : ℂ} {r : ℝ} (hz : z ∈ sqBox c r) :
    ‖z - c‖ ≤ 2 * r := by
  calc ‖z - c‖ = ‖((z - c).re : ℂ) + ((z - c).im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖((z - c).re : ℂ)‖ + ‖((z - c).im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re - c.re| + |z.im - c.im| := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Complex.sub_re, Complex.sub_im]
    _ ≤ r + r := add_le_add hz.1 hz.2
    _ = 2 * r := by ring

private lemma exists_sqBox_subset {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ b : ℕ × ℕ, z ∈ sqBox (densePt b.1) ((b.2 + 1 : ℝ)⁻¹) ∧
      sqBox (densePt b.1) ((b.2 + 1 : ℝ)⁻¹) ⊆ U := by
  rcases Metric.isOpen_iff.mp hU z hz with ⟨δ, hδ, hsub⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
  let r : ℝ := (m + 1 : ℝ)⁻¹
  have hr_lt : 3 * r < δ := by
    have h1 : 3 / δ < m + 1 := lt_trans hm (by linarith)
    rw [div_lt_iff₀ hδ] at h1
    dsimp [r]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  rcases Metric.mem_closure_iff.mp
    ((TopologicalSpace.denseRange_denseSeq ℂ) z) r (by dsimp [r]; positivity) with
    ⟨_, ⟨a, rfl⟩, hza⟩
  change dist z (densePt a) < r at hza
  refine ⟨(a, m),
    ⟨(Complex.abs_re_le_norm (z - densePt a)).trans (by rw [← dist_eq_norm]; exact hza.le),
     (Complex.abs_im_le_norm (z - densePt a)).trans (by rw [← dist_eq_norm]; exact hza.le)⟩,
    fun w hw ↦ hsub (Metric.mem_ball.mpr ?_)⟩
  calc dist w z ≤ dist w (densePt a) + dist (densePt a) z := dist_triangle _ _ _
    _ ≤ 2 * r + r := add_le_add (by rw [dist_eq_norm]; exact norm_sub_le_of_mem_sqBox hw)
        (by rw [dist_comm]; exact hza.le)
    _ < δ := by linarith

private def subCenter (c₀ : ℂ) (r₀ : ℝ) (j : ℕ) (a b : Fin (j + 1)) : ℂ :=
  ⟨c₀.re + (2 * (a.1 : ℝ) - j) * (r₀ / (j + 1)),
   c₀.im + (2 * (b.1 : ℝ) - j) * (r₀ / (j + 1))⟩

private def subBox (c₀ : ℂ) (r₀ : ℝ) (j : ℕ) (a b : Fin (j + 1)) : Set ℂ :=
  sqBox (subCenter c₀ r₀ j a b) (r₀ / (j + 1))

private lemma subBox_subset {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (j : ℕ) (a b : Fin (j + 1)) :
    subBox c₀ r₀ j a b ⊆ sqBox c₀ r₀ := fun z hz ↦ by
  have hs : 0 ≤ r₀ / (j + 1 : ℝ) := div_nonneg hr₀ (by positivity)
  have hsum : r₀ / (j + 1 : ℝ) + j * (r₀ / (j + 1 : ℝ)) = r₀ := by
    have hj : (j + 1 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have h1d : ∀ (i : Fin (j + 1)) (t A : ℝ),
      |t - (A + (2 * (i.1 : ℝ) - j) * (r₀ / (j + 1)))| ≤ r₀ / (j + 1) → |t - A| ≤ r₀ := by
    intro i t A hi
    have hi_le : |2 * (i.1 : ℝ) - j| ≤ j := by
      have h0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      have h1 : (i.1 : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp i.2
      rw [abs_le]; constructor <;> linarith
    calc |t - A| = |(t - (A + (2 * (i.1 : ℝ) - j) * (r₀ / (j + 1)))) +
          ((2 * (i.1 : ℝ) - j) * (r₀ / (j + 1)))| := by ring_nf
      _ ≤ |t - (A + (2 * (i.1 : ℝ) - j) * (r₀ / (j + 1)))| +
          |(2 * (i.1 : ℝ) - j) * (r₀ / (j + 1))| := abs_add_le _ _
      _ ≤ r₀ / (j + 1 : ℝ) + j * (r₀ / (j + 1 : ℝ)) := by
          refine add_le_add hi ?_
          rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_right hi_le hs
      _ = r₀ := hsum
  exact ⟨h1d a z.re c₀.re hz.1, h1d b z.im c₀.im hz.2⟩

private lemma exists_subinterval_symm {t A r : ℝ} (j : ℕ) (hr : 0 < r) (ht : |t - A| ≤ r) :
    ∃ a : Fin (j + 1), |t - (A + (2 * (a.1 : ℝ) - j) * (r / (j + 1)))| ≤ r / (j + 1) := by
  let s : ℝ := r / (j + 1 : ℝ)
  have hs : 0 < s := div_pos hr (by positivity)
  have hrs : r = (j + 1 : ℝ) * s := by dsimp [s]; field_simp
  rw [abs_le] at ht
  let u : ℝ := (t - (A - r)) / (2 * s)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have hu_le : u ≤ j + 1 := by dsimp [u]; rw [div_le_iff₀ (by positivity)]; linarith
  let a : ℕ := min ⌊u⌋₊ j
  refine ⟨⟨a, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
  have hctr : A + (2 * (a : ℝ) - j) * s = A - r + (2 * (a : ℝ) + 1) * s := by rw [hrs]; ring
  rw [show r / (j + 1 : ℝ) = s from rfl, hctr, abs_le]
  rcases le_total ⌊u⌋₊ j with hfl | hfl
  · have ha_eq : (a : ℝ) = ⌊u⌋₊ := by simp [a, hfl]
    have h1 : (a : ℝ) ≤ u := ha_eq ▸ Nat.floor_le hu0
    have h2 : u < (a : ℝ) + 1 := ha_eq ▸ Nat.lt_floor_add_one u
    dsimp [u] at h1 h2
    rw [le_div_iff₀ (by positivity)] at h1; rw [div_lt_iff₀ (by positivity)] at h2
    constructor <;> linarith
  · have ha_eq : (a : ℝ) = j := by simp [a, hfl]
    have h1 : (j : ℝ) ≤ u := (Nat.cast_le.mpr hfl).trans (Nat.floor_le hu0)
    dsimp [u] at h1 hu_le
    rw [le_div_iff₀ (by positivity)] at h1; rw [div_le_iff₀ (by positivity)] at hu_le
    rw [ha_eq]; constructor <;> linarith

private lemma sqBox_subdiv {c₀ : ℂ} {r₀ : ℝ} {j : ℕ} (hr₀ : 0 < r₀) {z : ℂ}
    (hz : z ∈ sqBox c₀ r₀) : ∃ a b : Fin (j + 1), z ∈ subBox c₀ r₀ j a b := by
  obtain ⟨a, ha⟩ := exists_subinterval_symm j hr₀ hz.1
  obtain ⟨b, hb⟩ := exists_subinterval_symm j hr₀ hz.2
  exact ⟨a, b, ha, hb⟩

private lemma exists_densePt_sqBox {c : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ sqBox c r)
    {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, densePt n ∈ sqBox c r ∧ dist (densePt n) z < η := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let openSq : Set ℂ := e ⁻¹' (Ioo (c.re - r) (c.re + r) ×ˢ Ioo (c.im - r) (c.im + r))
  have hopen : IsOpen openSq :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous
  have hcl : closure openSq = sqBox c r := by
    rw [← e.preimage_closure, closure_prod_eq,
      closure_Ioo (by linarith : c.re - r ≠ c.re + r),
      closure_Ioo (by linarith : c.im - r ≠ c.im + r)]
    exact (sqBox_eq_preimage c r).symm
  rcases Metric.mem_closure_iff.mp (hcl ▸ hz) (η / 2) (half_pos hη) with ⟨y, hy_open, hzy⟩
  rcases Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hopen.mem_nhds hy_open) (Metric.ball_mem_nhds y (half_pos hη)))
    with ⟨ρ, hρ, hρ_sub⟩
  rcases Metric.mem_closure_iff.mp
    ((TopologicalSpace.denseRange_denseSeq ℂ) y) ρ hρ with ⟨_, ⟨n, rfl⟩, hyn⟩
  change dist y (densePt n) < ρ at hyn
  have hn_mem := hρ_sub (Metric.mem_ball'.mpr hyn)
  have hopen_sub : openSq ⊆ sqBox c r := by rw [← hcl]; exact subset_closure
  refine ⟨n, hopen_sub hn_mem.1, ?_⟩
  have hny : dist (densePt n) y < η / 2 := Metric.mem_ball.mp hn_mem.2
  linarith [dist_triangle (densePt n) y z, dist_comm y z]

private lemma continuousOn_le_of_densePt_le {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sqBox c r)) {C : ℝ}
    (hd : ∀ n : ℕ, densePt n ∈ sqBox c r → f (densePt n) ≤ C) :
    ∀ w ∈ sqBox c r, f w ≤ C := fun w hw ↦ by
  by_contra hgt; push Not at hgt
  rcases Metric.continuousWithinAt_iff.mp (hf w hw) ((f w - C) / 2) (by linarith) with
    ⟨η, hη, hη_sub⟩
  obtain ⟨n, hnQ, hnw⟩ := exists_densePt_sqBox hr hw hη
  have hbad := hη_sub hnQ hnw
  rw [Real.dist_eq, abs_lt] at hbad; linarith [hd n hnQ]

private lemma measurable_fderiv_apply {Υ : Type*} [MeasurableSpace Υ]
    {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {z : ℂ} (hz : z ∈ U) (v : ℂ) :
    Measurable (fun υ ↦ fderiv ℝ (H υ) z v) := by
  let approx : ℕ → Υ → ℂ := fun n υ ↦
    (n + 1 : ℝ) • (H υ (z + ((n + 1 : ℝ)⁻¹ : ℝ) • v) - H υ z)
  have hmeas : ∀ n, Measurable (approx n) := fun n ↦
    ((hH_meas _).sub (hH_meas z)).const_smul (n + 1 : ℝ)
  have htend : ∀ υ, Tendsto (fun n ↦ approx n υ) atTop (𝓝 (fderiv ℝ (H υ) z v)) := fun υ ↦ by
    have hdiff := (((hH_sm υ).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz)).hasFDerivAt
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases Metric.mem_nhds_iff.mp
      (hdiff.isLittleO.bound (show 0 < ε / (‖v‖ + 1) by positivity)) with ⟨δ, hδ, hδ_sub⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hdist : ‖((n + 1 : ℝ)⁻¹ : ℝ) • v‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_lt_iff₀ hn_pos]
      have hN' : ‖v‖ / δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n))
      calc ‖v‖ = δ * (‖v‖ / δ) := by field_simp
        _ < (n + 1) * δ := by linarith [(mul_lt_mul_of_pos_left hN' hδ), mul_comm δ (n + 1 : ℝ)]
    have hrem := hδ_sub (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hdist)
    change ‖H υ (z + ((n + 1 : ℝ)⁻¹ : ℝ) • v) - H υ z -
        fderiv ℝ (H υ) z ((z + ((n + 1 : ℝ)⁻¹ : ℝ) • v) - z)‖ ≤
      (ε / (‖v‖ + 1)) * ‖(z + ((n + 1 : ℝ)⁻¹ : ℝ) • v) - z‖ at hrem
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hrem
    have heq : approx n υ - fderiv ℝ (H υ) z v = (n + 1 : ℝ) •
        (H υ (z + ((n + 1 : ℝ)⁻¹ : ℝ) • v) - H υ z -
          fderiv ℝ (H υ) z (((n + 1 : ℝ)⁻¹ : ℝ) • v)) := by
      rw [ContinuousLinearMap.map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg hn_pos.le]
    calc (n + 1 : ℝ) * ‖H υ (z + ((n + 1 : ℝ)⁻¹ : ℝ) • v) - H υ z -
          fderiv ℝ (H υ) z (((n + 1 : ℝ)⁻¹ : ℝ) • v)‖
        ≤ (n + 1 : ℝ) * ((ε / (‖v‖ + 1)) * ((n + 1 : ℝ)⁻¹ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hrem hn_pos.le
      _ = ε * (‖v‖ / (‖v‖ + 1)) := by field_simp
      _ < ε := by nlinarith [show ‖v‖ / (‖v‖ + 1) < 1 by rw [div_lt_one (by positivity)]; linarith]
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr htend)

private lemma opNorm_le_one_I (L : ℂ →L[ℝ] ℂ) : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  have hv : L v = v.re • L 1 + v.im • L Complex.I := by
    calc L v = L ((v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I) := by
          congr 1; simp [Complex.real_smul, Complex.re_add_im]
      _ = v.re • L 1 + v.im • L Complex.I := by rw [map_add, map_smul, map_smul]
  rw [hv]
  calc ‖v.re • L 1 + v.im • L Complex.I‖
      ≤ ‖v.re • L 1‖ + ‖v.im • L Complex.I‖ := norm_add_le _ _
    _ = |v.re| * ‖L 1‖ + |v.im| * ‖L Complex.I‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖L 1‖ + ‖v‖ * ‖L Complex.I‖ := by
        gcongr <;> [exact Complex.abs_re_le_norm v; exact Complex.abs_im_le_norm v]
    _ = (‖L 1‖ + ‖L Complex.I‖) * ‖v‖ := by ring

private lemma linearDep_of_det_eq_zero {L : ℂ →L[ℝ] ℂ} (hdet : L.det = 0) :
    (∃ lam : ℝ, |lam| ≤ 1 ∧ L Complex.I = lam • L 1) ∨
    (∃ lam : ℝ, |lam| ≤ 1 ∧ L 1 = lam • L Complex.I) := by
  have hdet' : (L 1).re * (L Complex.I).im = (L Complex.I).re * (L 1).im := by
    have h0 := det_linearMap_complex L.toLinearMap; change L.det = _ at h0
    dsimp only [ContinuousLinearMap.coe_coe] at h0; linarith [hdet, h0]
  have hstep : ∀ {a b : ℂ}, ‖b‖ ≤ ‖a‖ → a.re * b.im = b.re * a.im →
      ∃ lam : ℝ, |lam| ≤ 1 ∧ b = lam • a := fun {a b} hle hcr ↦ by
    by_cases ha : a = 0
    · rw [ha, norm_zero] at hle; exact ⟨0, by norm_num, by simp [norm_le_zero_iff.mp hle]⟩
    · let lam : ℝ := (b.re * a.re + b.im * a.im) / ‖a‖ ^ 2
      have hsq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hsq_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
      have hlam : b = lam • a := by
        apply Complex.ext <;> dsimp [lam] <;>
          simp only [Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
          field_simp [hsq_ne]
        · linear_combination -b.re * hsq - a.im * hcr
        · linear_combination -b.im * hsq + a.re * hcr
      refine ⟨lam, ?_, hlam⟩
      have hnorm : ‖b‖ = |lam| * ‖a‖ := by rw [hlam, norm_smul, Real.norm_eq_abs]
      rwa [hnorm, mul_le_iff_le_one_left (norm_pos_iff.mpr ha)] at hle
  rcases le_total ‖L Complex.I‖ ‖L 1‖ with hle | hle
  · exact Or.inl (hstep hle hdet')
  · exact Or.inr (hstep hle hdet'.symm)

private lemma exists_grid_cover_dir {L Lz : ℂ →L[ℝ] ℂ} {v₁ v₂ : ℂ} {lam α β : ℝ}
    {z c Hz Hc : ℂ} {s : ℝ} {M k : ℕ} (hs_pos : 0 < s)
    (hzc : z - c = α • v₁ + β • v₂) (hα : |α| ≤ s) (hβ : |β| ≤ s)
    (hlam : |lam| ≤ 1) (hdep : Lz v₂ = lam • Lz v₁)
    (hmvt : ‖Hz - Hc - L (z - c)‖ ≤ (k + 1 : ℝ)⁻¹ * (2 * s))
    (hdiff : ‖L (z - c) - Lz (z - c)‖ ≤ (k + 1 : ℝ)⁻¹ * (2 * s))
    (hosc1 : ‖Lz v₁ - L v₁‖ ≤ (k + 1 : ℝ)⁻¹) (hMv1 : ‖L v₁‖ ≤ M) :
    ∃ m : Fin (k + 1),
      Hz ∈ Metric.closedBall (Hc + ((2 * (m.1 : ℝ) - k) * (2 * s / (k + 1 : ℝ))) • L v₁)
        ((2 * (M : ℝ) + 6) * (k + 1 : ℝ)⁻¹ * s) := by
  let t₀ : ℝ := α + lam * β
  have ht₀ : |t₀| ≤ 2 * s := by
    calc |t₀| ≤ |α| + |lam * β| := abs_add_le _ _
      _ = |α| + |lam| * |β| := by rw [abs_mul]
      _ ≤ s + 1 * s := add_le_add hα (mul_le_mul hlam hβ (abs_nonneg _) zero_le_one)
      _ = 2 * s := by ring
  obtain ⟨m, hm_grid⟩ := exists_subinterval_symm k (by positivity : 0 < 2 * s) (by rwa [sub_zero])
  let tm : ℝ := (2 * (m.1 : ℝ) - k) * (2 * s / (k + 1 : ℝ))
  have hm_grid' : |t₀ - tm| ≤ 2 * s * (k + 1 : ℝ)⁻¹ := by
    rw [zero_add, div_eq_mul_inv] at hm_grid; exact hm_grid
  have hLz_val : Lz (z - c) = t₀ • Lz v₁ := by
    rw [hzc, map_add, map_smul, map_smul, hdep]; dsimp [t₀]; push_cast; ring
  have htri : Hz - (Hc + tm • L v₁) = (Hz - Hc - L (z - c)) +
      (L (z - c) - Lz (z - c)) + t₀ • (Lz v₁ - L v₁) + (t₀ - tm) • L v₁ := by
    rw [hLz_val]; simp only [Complex.real_smul]; push_cast; ring
  have hnorm : ‖Hz - (Hc + tm • L v₁)‖ ≤ (2 * (M : ℝ) + 6) * (k + 1 : ℝ)⁻¹ * s := by
    rw [htri]
    calc ‖(Hz - Hc - L (z - c)) + (L (z - c) - Lz (z - c)) +
          t₀ • (Lz v₁ - L v₁) + (t₀ - tm) • L v₁‖
        ≤ ‖Hz - Hc - L (z - c)‖ + ‖L (z - c) - Lz (z - c)‖ +
          ‖t₀ • (Lz v₁ - L v₁)‖ + ‖(t₀ - tm) • L v₁‖ := norm_add₄_le
      _ ≤ (k + 1 : ℝ)⁻¹ * (2 * s) + (k + 1 : ℝ)⁻¹ * (2 * s) + (2 * s * (k + 1 : ℝ)⁻¹) +
          (2 * s * (k + 1 : ℝ)⁻¹ * M) := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ht₀ hosc1 (norm_nonneg _) (by positivity)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hm_grid' hMv1 (norm_nonneg _) (by positivity)
      _ = (2 * (M : ℝ) + 6) * (k + 1 : ℝ)⁻¹ * s := by ring
  exact ⟨m, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hnorm)⟩

private def goodBoundSq {Υ : Type*} (H : Υ → ℂ → ℂ) (c₀ : ℂ) (r₀ : ℝ) (M : ℕ) : Set Υ :=
  {υ : Υ | ∀ n : ℕ, densePt n ∈ sqBox c₀ r₀ →
    ‖fderiv ℝ (H υ) (densePt n) 1‖ + ‖fderiv ℝ (H υ) (densePt n) Complex.I‖ ≤ M}

private def oscOkSq {Υ : Type*} (H : Υ → ℂ → ℂ) (c₀ : ℂ) (r₀ : ℝ) (k j : ℕ) : Set Υ :=
  {υ : Υ | ∀ (a b : Fin (j + 1)) (n : ℕ), densePt n ∈ subBox c₀ r₀ j a b →
    ‖fderiv ℝ (H υ) (densePt n) 1 - fderiv ℝ (H υ) (subCenter c₀ r₀ j a b) 1‖ +
      ‖fderiv ℝ (H υ) (densePt n) Complex.I -
        fderiv ℝ (H υ) (subCenter c₀ r₀ j a b) Complex.I‖ ≤ (k + 1 : ℝ)⁻¹}

private def firstOscSq {Υ : Type*} (H : Υ → ℂ → ℂ) (c₀ : ℂ) (r₀ : ℝ) (k j : ℕ) : Set Υ :=
  oscOkSq H c₀ r₀ k j \ ⋃ j' : Fin j, oscOkSq H c₀ r₀ k j'.1

private def subCovSq {Υ : Type*} (H : Υ → ℂ → ℂ) (c₀ : ℂ) (r₀ : ℝ)
    (M k j : ℕ) (a b : Fin (j + 1)) : Set (ℂ × Υ) :=
  let c := subCenter c₀ r₀ j a b
  let s := r₀ / (j + 1 : ℝ)
  let δ := (2 * (M : ℝ) + 6) * (k + 1 : ℝ)⁻¹ * s
  ⋃ m : Fin (k + 1),
    let t := (2 * (m.1 : ℝ) - k) * (2 * s / (k + 1 : ℝ))
    {p : ℂ × Υ | p.1 ∈ Metric.closedBall (H p.2 c + t • fderiv ℝ (H p.2) c 1) δ} ∪
      {p : ℂ × Υ | p.1 ∈ Metric.closedBall (H p.2 c + t • fderiv ℝ (H p.2) c Complex.I) δ}

private def sqCovSq {Υ : Type*} (H : Υ → ℂ → ℂ) (c₀ : ℂ) (r₀ : ℝ) (M k : ℕ) : Set (ℂ × Υ) :=
  ⋃ j : ℕ, (univ ×ˢ firstOscSq H c₀ r₀ k j) ∩
    ⋃ (a : Fin (j + 1)) (b : Fin (j + 1)), subCovSq H c₀ r₀ M k j a b

private lemma measurableSet_goodBoundSq {Υ : Type*} [MeasurableSpace Υ]
    {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {c₀ : ℂ} {r₀ : ℝ} (hQ : sqBox c₀ r₀ ⊆ U)
    (M : ℕ) : MeasurableSet (goodBoundSq H c₀ r₀ M) := by
  classical
  have heq : goodBoundSq H c₀ r₀ M = ⋂ n : ℕ,
      if densePt n ∈ sqBox c₀ r₀ then
        {υ : Υ | ‖fderiv ℝ (H υ) (densePt n) 1‖ + ‖fderiv ℝ (H υ) (densePt n) Complex.I‖ ≤ M}
      else univ := by
    ext υ; simp [goodBoundSq]
  rw [heq]; refine MeasurableSet.iInter fun n ↦ ?_
  split_ifs with hn
  · have hm1 := continuous_norm.measurable.comp (measurable_fderiv_apply hU hH_meas hH_sm (hQ hn) 1)
    have hmI := continuous_norm.measurable.comp
      (measurable_fderiv_apply hU hH_meas hH_sm (hQ hn) Complex.I)
    exact (hm1.add hmI) isClosed_Iic.measurableSet
  · exact MeasurableSet.univ

private lemma measurableSet_oscOkSq {Υ : Type*} [MeasurableSpace Υ]
    {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hQ : sqBox c₀ r₀ ⊆ U) (k j : ℕ) : MeasurableSet (oscOkSq H c₀ r₀ k j) := by
  classical
  have heq : oscOkSq H c₀ r₀ k j = ⋂ (a : Fin (j + 1)) (b : Fin (j + 1)) (n : ℕ),
      if densePt n ∈ subBox c₀ r₀ j a b then
        {υ : Υ | ‖fderiv ℝ (H υ) (densePt n) 1 - fderiv ℝ (H υ) (subCenter c₀ r₀ j a b) 1‖ +
          ‖fderiv ℝ (H υ) (densePt n) Complex.I -
            fderiv ℝ (H υ) (subCenter c₀ r₀ j a b) Complex.I‖ ≤ (k + 1 : ℝ)⁻¹}
      else univ := by
    ext υ; simp [oscOkSq]
  rw [heq]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
    MeasurableSet.iInter fun n ↦ ?_
  split_ifs with hn
  · have hz := hQ (subBox_subset hr₀ j a b hn)
    have hc := hQ (subBox_subset hr₀ j a b (center_mem_sqBox _ (div_nonneg hr₀ (by positivity))))
    have hm1 := (measurable_fderiv_apply hU hH_meas hH_sm hz 1).sub
      (measurable_fderiv_apply hU hH_meas hH_sm hc 1)
    have hmI := (measurable_fderiv_apply hU hH_meas hH_sm hz Complex.I).sub
      (measurable_fderiv_apply hU hH_meas hH_sm hc Complex.I)
    exact ((continuous_norm.measurable.comp hm1).add (continuous_norm.measurable.comp hmI))
      isClosed_Iic.measurableSet
  · exact MeasurableSet.univ

private lemma measurableSet_subCovSq {Υ : Type*} [MeasurableSpace Υ]
    {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hQ : sqBox c₀ r₀ ⊆ U) (M k j : ℕ) (a b : Fin (j + 1)) :
    MeasurableSet (subCovSq H c₀ r₀ M k j a b) := by
  have hc : subCenter c₀ r₀ j a b ∈ U :=
    hQ (subBox_subset hr₀ j a b (center_mem_sqBox _ (div_nonneg hr₀ (by positivity))))
  refine MeasurableSet.iUnion fun m : Fin (k + 1) ↦ ?_
  let t : ℝ := (2 * (m.1 : ℝ) - k) * (2 * (r₀ / (j + 1 : ℝ)) / (k + 1 : ℝ))
  have hmH := hH_meas (subCenter c₀ r₀ j a b)
  have hmL1 := (measurable_fderiv_apply hU hH_meas hH_sm hc 1).const_smul t
  have hmLI := (measurable_fderiv_apply hU hH_meas hH_sm hc Complex.I).const_smul t
  exact ((measurable_fst.dist ((hmH.add hmL1).comp measurable_snd))
      isClosed_Iic.measurableSet).union
    ((measurable_fst.dist ((hmH.add hmLI).comp measurable_snd)) isClosed_Iic.measurableSet)

/-- Jointly Borel measurable critical-value cover: for any pointwise-measurable family
`H : Υ → ℂ → ℂ` of `C¹` maps on open `U ⊆ ℂ`, there is a `MeasurableSet B ⊆ ℂ × Υ` containing
all `(x, υ)` with `x ∈ H υ '' (U \ regularLocus U (H υ))` whose `υ`-slices all have planar
Lebesgue measure zero. -/
theorem exists_measurable_critCover {Υ : Type*} [MeasurableSpace Υ]
    {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ}
    (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) :
    ∃ B : Set (ℂ × Υ), MeasurableSet B ∧
      (∀ υ x, x ∈ H υ '' (U \ regularLocus U (H υ)) → (x, υ) ∈ B) ∧
      (∀ υ, (volume : Measure ℂ) {x | (x, υ) ∈ B} = 0) := by
  classical
  let box : ℕ × ℕ → ℂ × ℝ := fun b ↦ (densePt b.1, (b.2 + 1 : ℝ)⁻¹)
  let B : Set (ℂ × Υ) :=
    ⋃ b : {b : ℕ × ℕ // sqBox (box b).1 (box b).2 ⊆ U}, ⋃ M : ℕ,
      (univ ×ˢ goodBoundSq H (box b.1).1 (box b.1).2 M) ∩
        ⋂ k : ℕ, sqCovSq H (box b.1).1 (box b.1).2 M k
  have hB_meas : MeasurableSet B := by
    refine MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun M ↦ ?_
    have hr₀ : 0 ≤ (box b.1).2 := by dsimp [box]; positivity
    refine (MeasurableSet.univ.prod (measurableSet_goodBoundSq hU hH_meas hH_sm b.2 M)).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun j ↦ ?_)
    have hfo := (measurableSet_oscOkSq hU hH_meas hH_sm hr₀ b.2 k j).diff
      (MeasurableSet.iUnion fun j' : Fin j ↦
        measurableSet_oscOkSq hU hH_meas hH_sm hr₀ b.2 k j'.1)
    exact (MeasurableSet.univ.prod hfo).inter (MeasurableSet.iUnion fun a ↦
      MeasurableSet.iUnion fun b' ↦ measurableSet_subCovSq hU hH_meas hH_sm hr₀ b.2 M k j a b')
  refine ⟨B, hB_meas, fun υ x hx ↦ ?_, fun υ ↦ ?_⟩
  · rcases hx with ⟨z, ⟨hzU, hz_nreg⟩, rfl⟩
    have hdet0 : (fderiv ℝ (H υ) z).det = 0 := by by_contra hne; exact hz_nreg ⟨hzU, hne⟩
    obtain ⟨b, hzQ, hQ_sub⟩ := exists_sqBox_subset hU hzU
    let c₀ := (box b).1; let r₀ := (box b).2
    have hr₀ : 0 < r₀ := by dsimp [r₀, box]; positivity
    have hcont_fd : ContinuousOn (fun w ↦ fderiv ℝ (H υ) w) (sqBox c₀ r₀) :=
      ((hH_sm υ).continuousOn_fderiv_of_isOpen hU le_rfl).mono hQ_sub
    have hcont_norm : ContinuousOn
        (fun w ↦ ‖fderiv ℝ (H υ) w 1‖ + ‖fderiv ℝ (H υ) w Complex.I‖) (sqBox c₀ r₀) :=
      ((hcont_fd.clm_apply continuousOn_const).norm).add
        ((hcont_fd.clm_apply continuousOn_const).norm)
    have hbound_ex : ∃ M : ℕ, υ ∈ goodBoundSq H c₀ r₀ M := by
      obtain ⟨w₀, _, hw₀_max⟩ := (isCompact_sqBox c₀ r₀).exists_isMaxOn
        ⟨c₀, center_mem_sqBox c₀ hr₀.le⟩ hcont_norm
      obtain ⟨M, hM⟩ := exists_nat_ge (‖fderiv ℝ (H υ) w₀ 1‖ + ‖fderiv ℝ (H υ) w₀ Complex.I‖)
      exact ⟨M, fun n hn ↦ (hw₀_max hn).trans hM⟩
    let M := Nat.find hbound_ex
    have hM_all : ∀ w ∈ sqBox c₀ r₀,
        ‖fderiv ℝ (H υ) w 1‖ + ‖fderiv ℝ (H υ) w Complex.I‖ ≤ M :=
      continuousOn_le_of_densePt_le hr₀ hcont_norm (Nat.find_spec hbound_ex)
    refine mem_iUnion.mpr ⟨⟨b, hQ_sub⟩, mem_iUnion.mpr ⟨M, ⟨trivial, Nat.find_spec hbound_ex⟩,
      mem_iInter.mpr fun k ↦ ?_⟩⟩
    have hosc_ex : ∃ j : ℕ, υ ∈ oscOkSq H c₀ r₀ k j := by
      rcases Metric.uniformContinuousOn_iff.mp
        ((isCompact_sqBox c₀ r₀).uniformContinuousOn_of_continuous hcont_fd)
        ((k + 1 : ℝ)⁻¹ / 2) (by positivity) with ⟨δ, hδ, hδ_unif⟩
      obtain ⟨j, hj⟩ := exists_nat_gt (2 * r₀ / δ)
      have hrad : 2 * (r₀ / (j + 1 : ℝ)) < δ := by
        have h1 : 2 * r₀ / δ < j + 1 := lt_trans hj (by linarith)
        rw [div_lt_iff₀ hδ] at h1; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
      refine ⟨j, fun a b' n hn ↦ ?_⟩
      have hnorm := hδ_unif (densePt n) (subBox_subset hr₀.le j a b' hn) (subCenter c₀ r₀ j a b')
        (subBox_subset hr₀.le j a b' (center_mem_sqBox _ (div_nonneg hr₀.le (by positivity))))
        (by rw [dist_eq_norm]; exact lt_of_le_of_lt (norm_sub_le_of_mem_sqBox hn) hrad)
      rw [dist_eq_norm] at hnorm
      have hL1 := (fderiv ℝ (H υ) (densePt n) - fderiv ℝ (H υ) (subCenter c₀ r₀ j a b')).le_opNorm 1
      have hLI :=
        (fderiv ℝ (H υ) (densePt n) - fderiv ℝ (H υ) (subCenter c₀ r₀ j a b')).le_opNorm Complex.I
      simp only [sub_apply, norm_one, mul_one, Complex.norm_I] at hL1 hLI; linarith
    let j := Nat.find hosc_ex
    have hυ_j : υ ∈ firstOscSq H c₀ r₀ k j := ⟨Nat.find_spec hosc_ex, by
      simp only [mem_iUnion, not_exists]; exact fun j' ↦ Nat.find_min hosc_ex j'.2⟩
    obtain ⟨a, b', hz_sub⟩ := sqBox_subdiv (j := j) hr₀ hzQ
    let c := subCenter c₀ r₀ j a b'; let s : ℝ := r₀ / (j + 1 : ℝ)
    have hs_pos : 0 < s := div_pos hr₀ (by positivity)
    have hsub_in : subBox c₀ r₀ j a b' ⊆ U := (subBox_subset hr₀.le j a b').trans hQ_sub
    have hcont_sub : ContinuousOn (fun w ↦ ‖fderiv ℝ (H υ) w 1 - fderiv ℝ (H υ) c 1‖ +
        ‖fderiv ℝ (H υ) w Complex.I - fderiv ℝ (H υ) c Complex.I‖) (subBox c₀ r₀ j a b') :=
      (((hcont_fd.mono (subBox_subset hr₀.le j a b')).clm_apply continuousOn_const).sub
        continuousOn_const).norm.add
        ((((hcont_fd.mono (subBox_subset hr₀.le j a b')).clm_apply continuousOn_const).sub
          continuousOn_const).norm)
    have hosc_all : ∀ w ∈ subBox c₀ r₀ j a b',
        ‖fderiv ℝ (H υ) w 1 - fderiv ℝ (H υ) c 1‖ +
          ‖fderiv ℝ (H υ) w Complex.I - fderiv ℝ (H υ) c Complex.I‖ ≤ (k + 1 : ℝ)⁻¹ :=
      continuousOn_le_of_densePt_le hs_pos hcont_sub (Nat.find_spec hosc_ex a b')
    let L := fderiv ℝ (H υ) c; let Lz := fderiv ℝ (H υ) z
    have hmvt : ‖H υ z - H υ c - L (z - c)‖ ≤ (k + 1 : ℝ)⁻¹ * (2 * s) :=
      ((convex_sqBox c s).norm_image_sub_le_of_norm_fderiv_le' (f := H υ) (φ := L)
        (fun w hw ↦ ((hH_sm υ).differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (hsub_in hw)))
        (fun w hw ↦ (opNorm_le_one_I (fderiv ℝ (H υ) w - L)).trans (hosc_all w hw))
        (center_mem_sqBox c hs_pos.le) hz_sub).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_sqBox hz_sub) (by positivity))
    have hLz_diff : ‖L (z - c) - Lz (z - c)‖ ≤ (k + 1 : ℝ)⁻¹ * (2 * s) :=
      ((L - Lz).le_opNorm (z - c)).trans (le_trans
        (mul_le_mul (opNorm_le_one_I _) (norm_sub_le_of_mem_sqBox hz_sub) (norm_nonneg _)
          (by positivity))
        (mul_le_mul_of_nonneg_right (by simpa [norm_sub_rev] using hosc_all z hz_sub)
          (by positivity)))
    have hzc_eq : z - c = (z - c).re • (1 : ℂ) + (z - c).im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have hzc_comm : z - c = (z - c).im • Complex.I + (z - c).re • (1 : ℂ) := by
      nth_rw 1 [hzc_eq]; exact add_comm _ _
    have hMc : ‖L 1‖ + ‖L Complex.I‖ ≤ M :=
      hM_all c (subBox_subset hr₀.le j a b' (center_mem_sqBox c hs_pos.le))
    refine mem_iUnion.mpr ⟨j, ⟨trivial, hυ_j⟩, mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b', ?_⟩⟩⟩
    rcases linearDep_of_det_eq_zero hdet0 with ⟨lam, hlam, hdep⟩ | ⟨lam, hlam, hdep⟩
    · obtain ⟨m, hm⟩ := exists_grid_cover_dir (v₁ := 1) (v₂ := Complex.I) hs_pos hzc_eq
        hz_sub.1 hz_sub.2 hlam hdep hmvt hLz_diff
        (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hosc_all z hz_sub))
        (by linarith [norm_nonneg (L Complex.I)])
      exact mem_iUnion.mpr ⟨m, Or.inl hm⟩
    · obtain ⟨m, hm⟩ := exists_grid_cover_dir (v₁ := Complex.I) (v₂ := 1) hs_pos hzc_comm
        hz_sub.2 hz_sub.1 hlam hdep hmvt hLz_diff
        (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hosc_all z hz_sub))
        (by linarith [norm_nonneg (L 1)])
      exact mem_iUnion.mpr ⟨m, Or.inr hm⟩
  · have hpre : {x : ℂ | (x, υ) ∈ B} =
        ⋃ b : {b : ℕ × ℕ // sqBox (box b).1 (box b).2 ⊆ U}, ⋃ M : ℕ,
          {x : ℂ | (x, υ) ∈ (univ ×ˢ goodBoundSq H (box b.1).1 (box b.1).2 M) ∩
            ⋂ k : ℕ, sqCovSq H (box b.1).1 (box b.1).2 M k} := by ext x; simp [B]
    rw [hpre]; refine measure_iUnion_null fun b ↦ measure_iUnion_null fun M ↦ ?_
    by_cases hυM : υ ∈ goodBoundSq H (box b.1).1 (box b.1).2 M
    swap
    · have hemp : {x : ℂ | (x, υ) ∈ (univ ×ˢ goodBoundSq H (box b.1).1 (box b.1).2 M) ∩
          ⋂ k : ℕ, sqCovSq H (box b.1).1 (box b.1).2 M k} = ∅ := by ext x; simp [hυM]
      rw [hemp, measure_empty]
    let c₀ := (box b.1).1; let r₀ := (box b.1).2
    have hr₀ : 0 < r₀ := by dsimp [r₀, box]; positivity
    have hle_k : ∀ k : ℕ, (volume : Measure ℂ)
        {x : ℂ | (x, υ) ∈ (univ ×ˢ goodBoundSq H c₀ r₀ M) ∩
          ⋂ k' : ℕ, sqCovSq H c₀ r₀ M k'} ≤
        ENNReal.ofReal (2 * (2 * (M : ℝ) + 6) ^ 2 * r₀ ^ 2 * Real.pi * (k + 1 : ℝ)⁻¹) := by
      intro k
      by_cases hυ_osc : ∃ j : ℕ, υ ∈ firstOscSq H c₀ r₀ k j
      · rcases hυ_osc with ⟨j, hυj⟩
        have huniq : ∀ j', υ ∈ firstOscSq H c₀ r₀ k j' → j' = j := fun j' hj' ↦ by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hυj.2 (mem_iUnion.mpr ⟨⟨j', hlt⟩, hj'.1⟩)
          · exact hj'.2 (mem_iUnion.mpr ⟨⟨j, hgt⟩, hυj.1⟩)
        let s : ℝ := r₀ / (j + 1 : ℝ); let δ : ℝ := (2 * (M : ℝ) + 6) * (k + 1 : ℝ)⁻¹ * s
        have hsub_k : {x : ℂ | (x, υ) ∈ (univ ×ˢ goodBoundSq H c₀ r₀ M) ∩
              ⋂ k' : ℕ, sqCovSq H c₀ r₀ M k'} ⊆
            ⋃ (a : Fin (j + 1)) (b' : Fin (j + 1)) (m : Fin (k + 1)),
              let c := subCenter c₀ r₀ j a b'
              let tm := (2 * (m.1 : ℝ) - k) * (2 * s / (k + 1 : ℝ))
              Metric.closedBall (H υ c + tm • fderiv ℝ (H υ) c 1) δ ∪
                Metric.closedBall (H υ c + tm • fderiv ℝ (H υ) c Complex.I) δ := by
          intro x hx
          rcases mem_iUnion.mp (mem_iInter.mp hx.2 k) with ⟨j', ⟨_, hj'⟩, hsub_j'⟩
          obtain rfl : j' = j := huniq j' hj'
          rcases mem_iUnion.mp hsub_j' with ⟨a, ha⟩; rcases mem_iUnion.mp ha with ⟨b', hm⟩
          rcases mem_iUnion.mp hm with ⟨m, hm'⟩
          exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b', mem_iUnion.mpr ⟨m, hm'⟩⟩⟩
        calc (volume : Measure ℂ) _
            ≤ (volume : Measure ℂ) (⋃ (a : Fin (j + 1)) (b' : Fin (j + 1))
                (m : Fin (k + 1)), _) := measure_mono hsub_k
          _ ≤ ∑' a : Fin (j + 1), ∑' b' : Fin (j + 1), ∑' m : Fin (k + 1),
                ((volume : Measure ℂ) (Metric.closedBall _ δ) +
                  (volume : Measure ℂ) (Metric.closedBall _ δ)) :=
              (measure_iUnion_le _).trans (tsum_le_tsum fun a ↦
                (measure_iUnion_le _).trans (tsum_le_tsum fun b' ↦
                  (measure_iUnion_le _).trans (tsum_le_tsum fun m ↦ measure_union_le _ _)))
          _ = ENNReal.ofReal (2 * (2 * (M : ℝ) + 6) ^ 2 * r₀ ^ 2 * Real.pi * (k + 1 : ℝ)⁻¹) := by
              simp only [Complex.volume_closedBall, tsum_fintype, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← two_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
                ← ENNReal.ofReal_natCast (j + 1), ← ENNReal.ofReal_natCast (k + 1),
                show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_pow (by positivity : 0 ≤ δ)]
              repeat rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp [δ, s]
              have hj : (j + 1 : ℝ) ≠ 0 := by positivity
              have hk : (k + 1 : ℝ) ≠ 0 := by positivity
              push_cast; field_simp
      · have hemp : {x : ℂ | (x, υ) ∈ (univ ×ˢ goodBoundSq H c₀ r₀ M) ∩
            ⋂ k' : ℕ, sqCovSq H c₀ r₀ M k'} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_iInter,
            mem_empty_iff_false, iff_false, not_and]
          intro _ hall; rcases mem_iUnion.mp (hall k) with ⟨j, ⟨_, hj⟩, _⟩; exact hυ_osc ⟨j, hj⟩
        rw [hemp, measure_empty]; exact zero_le
    have htend0 : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (2 * (2 * (M : ℝ) + 6) ^ 2 * r₀ ^ 2 * Real.pi * (k + 1 : ℝ)⁻¹))
        atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend0
      (Filter.Eventually.of_forall hle_k)) zero_le

/-- Outside a product-null set, for `(ν.prod μ)`-almost every `(x, υ)` (whenever `ν ≪ volume`),
`x` is not a critical value of `H υ`. -/
theorem ae_notMem_image_critSet_prod {Υ : Type*} [MeasurableSpace Υ]
    {μ : Measure Υ} [SFinite μ] {ν : Measure ℂ} [SFinite ν] (hν : ν ≪ volume)
    {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ}
    (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) :
    ∀ᵐ p ∂(ν.prod μ), p.1 ∉ H p.2 '' (U \ regularLocus U (H p.2)) := by
  obtain ⟨B, hB_meas, hB_cov, hB_null⟩ := exists_measurable_critCover hU hH_meas hH_sm
  have hprod0 : (ν.prod μ) B = 0 := by
    rw [Measure.prod_apply_symm hB_meas]
    exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun υ ↦ hν (hB_null υ))
  exact ae_iff.mpr (measure_mono_null (fun p hp ↦ hB_cov p.2 p.1 (not_not.mp hp)) hprod0)

/-- Joint `AEMeasurable` regularity of the parameterized fiber sum
`(x, υ) ↦ ∑' z : ↑(S ∩ H υ ⁻¹' {x}), g υ z` with respect to `(volume : Measure ℂ).prod μ`. -/
theorem aemeasurable_tsum_preimage_param {Υ : Type*} [MeasurableSpace Υ]
    {μ : Measure Υ} [SFinite μ] {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S)
    (hSU : S ⊆ U) {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {g : Υ → ℂ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    AEMeasurable (fun p : ℂ × Υ ↦ ∑' z : ↑(S ∩ H p.2 ⁻¹' {p.1}), g p.2 z)
      ((volume : Measure ℂ).prod μ) := by
  obtain ⟨Dn, sel, M, hdecomp⟩ := exists_disjoint_root_decomp hU hS hSU hH_meas
  have hmeas_sum : Measurable (fun p : ℂ × Υ ↦
      ∑' n : ℕ, (M n).indicator (fun q : ℂ × Υ ↦ g q.2 (sel n q)) p) :=
    Measurable.tsum fun n ↦
      (hg.comp (measurable_snd.prodMk (hdecomp.measurable_sel n))).indicator
        (hdecomp.measurableSet_image n)
  refine hmeas_sum.aemeasurable.congr ?_
  filter_upwards [ae_notMem_image_critSet_prod Measure.AbsolutelyContinuous.rfl hU hH_meas hH_sm]
    with p hp
  exact (tsum_preimage_eq_tsum_indicator hSU hdecomp (hH_sm p.2) hp).symm

/-- Weighted parameterized planar Banach indicatrix / Tonelli coarea formula on
`(volume : Measure ℂ).prod μ`. -/
theorem lintegral_mul_tsum_preimage_param_eq {Υ : Type*} [MeasurableSpace Υ]
    {μ : Measure Υ} [SFinite μ] {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S)
    (hSU : S ⊆ U) {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {w : ℂ × Υ → ℝ≥0∞} (hw : Measurable w)
    {g : Υ → ℂ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ p : ℂ × Υ, w p * (∑' z : ↑(S ∩ H p.2 ⁻¹' {p.1}), g p.2 z)
        ∂((volume : Measure ℂ).prod μ) =
      ∫⁻ υ : Υ, ∫⁻ z in S,
        ENNReal.ofReal |(fderiv ℝ (H υ) z).det| * (w (H υ z, υ) * g υ z)
          ∂(volume : Measure ℂ) ∂μ := by
  have hae : AEMeasurable (fun p : ℂ × Υ ↦ w p * (∑' z : ↑(S ∩ H p.2 ⁻¹' {p.1}), g p.2 z))
      ((volume : Measure ℂ).prod μ) :=
    hw.aemeasurable.mul (aemeasurable_tsum_preimage_param hU hS hSU hH_meas hH_sm hg)
  rw [lintegral_prod_symm _ hae]
  exact lintegral_congr fun υ ↦ lintegral_mul_tsum_preimage_eq hU hS hSU (hH_sm υ)
    (hw.comp (measurable_id.prodMk measurable_const))
    (hg.comp (measurable_const.prodMk measurable_id))

/-- Parameterized planar Banach indicatrix / Tonelli coarea formula on
`(volume : Measure ℂ).prod μ`. -/
theorem lintegral_tsum_preimage_param_eq {Υ : Type*} [MeasurableSpace Υ]
    {μ : Measure Υ} [SFinite μ] {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S)
    (hSU : S ⊆ U) {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {g : Υ → ℂ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ p : ℂ × Υ, (∑' z : ↑(S ∩ H p.2 ⁻¹' {p.1}), g p.2 z)
        ∂((volume : Measure ℂ).prod μ) =
      ∫⁻ υ : Υ, ∫⁻ z in S,
        ENNReal.ofReal |(fderiv ℝ (H υ) z).det| * g υ z
          ∂(volume : Measure ℂ) ∂μ := by
  simpa only [one_mul] using
    lintegral_mul_tsum_preimage_param_eq (μ := μ) hU hS hSU hH_meas hH_sm
      (w := fun _ : ℂ × Υ ↦ (1 : ℝ≥0∞)) measurable_const hg

end Papers.arxiv_2210_06721
