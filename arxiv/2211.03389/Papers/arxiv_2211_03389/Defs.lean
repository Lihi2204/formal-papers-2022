module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "A role of potential on
   L^{2}-estimates for some evolution equations", arXiv:2211.03389,
   https://arxiv.org/abs/2211.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PotentialParabolic
public import PaperLib.Analysis.PDE.SecondOrderEvolution
public import PaperLib.Analysis.PDE.SobolevGreen
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shared Carriers, Support API, and Evolution Solution Interfaces for `arXiv:2211.03389v1`

Shared Euclidean and Sobolev function spaces (`Space`, `BoundedPotential`, `L2Space`, `H1Space`,
`H2Space`), essential and distributional `L²` support (`l2Distribution`, `essSupportL2`,
`dsupport_l2Distribution_eq`), inverse-potential weighted integrals and Cauchy–Schwarz/Young
absorption (`invPotentialIntegral`, `invPotentialNorm`, `abs_inner_le_invPotentialNorm_mul_sqrt`,
`abs_inner_le_invPotentialIntegral_add_quarter`), and variational/classical Cauchy-problem solution
predicates and well-posedness bridges for the wave, damped wave, heat, and plate equations with
bounded continuous potentials (`arXiv:2211.03389v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_03389.Space`, `Papers.arxiv_2211_03389.BoundedPotential`,
  `Papers.arxiv_2211_03389.L2Space`, `Papers.arxiv_2211_03389.H1Space`,
  `Papers.arxiv_2211_03389.H2Space`: ambient Euclidean and Sobolev carriers.
- `Papers.arxiv_2211_03389.l2Distribution`, `Papers.arxiv_2211_03389.essSupportL2`,
  `Papers.arxiv_2211_03389.dsupport_l2Distribution_eq`,
  `Papers.arxiv_2211_03389.ae_eq_zero_of_essSupportL2_subset_closure_of_frontier_null`:
  essential and distributional support API on `L²(ℝⁿ)`.
- `Papers.arxiv_2211_03389.invPotentialIntegral`, `Papers.arxiv_2211_03389.invPotentialNorm`,
  `Papers.arxiv_2211_03389.abs_inner_le_invPotentialNorm_mul_sqrt`,
  `Papers.arxiv_2211_03389.abs_inner_le_invPotentialIntegral_add_quarter`:
  inverse-potential integrals and weighted Cauchy–Schwarz / Young absorption inequalities.
- `Papers.arxiv_2211_03389.waveTotalEnergy`, `Papers.arxiv_2211_03389.IsWaveWeakSolution`,
  `Papers.arxiv_2211_03389.waveSolution`,
  `Papers.arxiv_2211_03389.IsDampedWaveWeakSolution`,
  `Papers.arxiv_2211_03389.dampedWaveSolution`,
  `Papers.arxiv_2211_03389.IsHeatClassicalSolution`, `Papers.arxiv_2211_03389.heatSolution`,
  `Papers.arxiv_2211_03389.IsPlateWeakSolution`, `Papers.arxiv_2211_03389.plateSolution`:
  Cauchy-problem solution predicates, existence, uniqueness, and total energies.

## Source correspondence

- `main.tex` lines 76–105, 132–140, 181–189, 213–220, 263–264
  (labels `\label{01}`): shared spatial carriers,
  weighted Cauchy–Schwarz setup, energy functional, and Cauchy problems.

## Formalization notes

None in this foundational definitions module; compiled-source statement discrepancies are
documented in `Papers/arxiv_2211_03389/README.md` (`## Formalization Notes`) and refuted in
`BoundaryErrata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03389

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal NNReal Real
  RealInnerProductSpace Topology

/-! ### 1. Ambient Euclidean and Sobolev Function Spaces -/

/-- Ambient Euclidean space `ℝⁿ` modeled as `EuclideanSpace ℝ (Fin n)`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
/-- Space `BC(ℝⁿ)` of real-valued bounded continuous potentials on `ℝⁿ`. -/
abbrev BoundedPotential (n : ℕ) : Type := Space n →ᵇ ℝ
/-- Whole-space real Lebesgue space `L²(ℝⁿ)` with respect to `volume`. -/
abbrev L2Space (n : ℕ) : Type := Lp ℝ 2 (volume : Measure (Space n))
/-- Whole-space first-order Sobolev space `H¹(ℝⁿ) = W^{1,2}(ℝⁿ)`. -/
abbrev H1Space (n : ℕ) : Type := TauCeti.W1p (volume : Measure (Space n)) ⊤ 2
/-- Whole-space second-order Sobolev space `H²(ℝⁿ) = W^{2,2}(ℝⁿ)`. -/
abbrev H2Space (n : ℕ) : Type := TauCeti.Wkp (volume : Measure (Space n)) ⊤ 2 2
/-- For `n ≥ 1`, the ambient Euclidean space `Space n` is nontrivial. -/
theorem nontrivial_space {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Space n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance

/-! ### 2. Essential and Distributional Support on `L²(ℝⁿ)` -/

/-- Distribution pairing `φ ↦ ⟪w1pValueL2 (ofTestFunction φ), f⟫_ℝ` associated to `f ∈ L²(ℝⁿ)`. -/
def l2Distribution {n : ℕ} (f : L2Space n) (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) : ℝ :=
  ⟪SobolevGreen.w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ), f⟫_ℝ
/-- Unapplied definition of `l2Distribution`. -/
theorem l2Distribution_def {n : ℕ} (f : L2Space n) :
    l2Distribution f = fun φ ↦
      ⟪SobolevGreen.w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ), f⟫_ℝ := by rfl
/-- Pointwise evaluation formula for `l2Distribution`. -/
@[simp] theorem l2Distribution_apply {n : ℕ} (f : L2Space n) (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    l2Distribution f φ =
      ⟪SobolevGreen.w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ), f⟫_ℝ := by rfl

/-- Measure-theoretic essential support of `f ∈ L²(ℝⁿ)`. -/
def essSupportL2 {n : ℕ} (f : L2Space n) : Set (Space n) :=
  (volume.withDensity (fun x ↦ (‖f x‖₊ : ℝ≥0∞))).support
/-- Unapplied definition of `essSupportL2`. -/
theorem essSupportL2_def {n : ℕ} (f : L2Space n) :
    essSupportL2 f = (volume.withDensity (fun x ↦ (‖f x‖₊ : ℝ≥0∞))).support := by rfl

private lemma volume_restrict_top_eq (n : ℕ) :
    (volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)) =
      (volume : Measure (Space n)) := by rw [Opens.coe_top, Measure.restrict_univ]
private lemma ae_of_ae_restrict_top {n : ℕ} {p : Space n → Prop}
    (h : ∀ᵐ x ∂((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))),
      p x) : ∀ᵐ x ∂(volume : Measure (Space n)), p x := by rwa [volume_restrict_top_eq] at h
private lemma integral_restrict_top {n : ℕ} (F : Space n → ℝ) :
    ∫ x, F x ∂((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))) =
      ∫ x, F x := by rw [volume_restrict_top_eq]
private lemma integrable_of_restrict_top {n : ℕ} {F : Space n → ℝ}
    (h : Integrable F
      ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)))) :
    Integrable F (volume : Measure (Space n)) := by rwa [volume_restrict_top_eq] at h
private lemma memLp_of_restrict_top {n : ℕ} {F : Space n → ℝ}
    (h : MemLp F 2
      ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)))) :
    MemLp F 2 (volume : Measure (Space n)) := by rwa [volume_restrict_top_eq] at h

/-- Pointwise a.e. equality of absolute values across `SobolevGreen.toWholeL2`. -/
theorem abs_toWholeL2_ae {n : ℕ}
    (g : Lp ℝ 2 ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)))) :
    ∀ᵐ x ∂(volume : Measure (Space n)),
      |(SobolevGreen.toWholeL2 g : Space n → ℝ) x| = |(g : Space n → ℝ) x| := by
  let f : L2Space n := SobolevGreen.toWholeL2 g
  have hint_f : Integrable (fun x ↦ |f x| ^ 2) (volume : Measure (Space n)) := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hint_g : Integrable (fun x ↦ |g x| ^ 2) (volume : Measure (Space n)) := by
    simpa only [Real.norm_eq_abs] using
      integrable_of_restrict_top ((Lp.memLp g).integrable_norm_pow two_ne_zero)
  have hsq : (fun x ↦ |f x| ^ 2) =ᵐ[volume] (fun x ↦ |g x| ^ 2) := by
    refine ae_eq_of_integral_contDiff_smul_eq hint_f.locallyIntegrable
      hint_g.locallyIntegrable fun ψ hψ hsupp ↦ ?_
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hsupp
    let V : BoundedPotential n :=
      BoundedContinuousFunction.ofNormedAddCommGroup ψ hψ.continuous C hC
    have hV_coe (x : Space n) : V x = ψ x := rfl
    have hlhs : ∫ x, ψ x • |f x| ^ 2 = ⟪SobolevGreen.mulBoundedContL2 V f, f⟫_ℝ := by
      rw [SobolevGreen.inner_mulBoundedContL2_self]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [hV_coe, smul_eq_mul])
    have hm : SobolevGreen.mulBoundedContL2 V f =
        SobolevGreen.toWholeL2 (TauCeti.mulBoundedContLpCLM V g) := by
      rw [SobolevGreen.mulBoundedContL2_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      change SobolevGreen.toWholeL2
        (TauCeti.mulBoundedContLpCLM V (SobolevGreen.toWholeL2.symm (SobolevGreen.toWholeL2 g))) = _
      rw [SobolevGreen.toWholeL2.symm_apply_apply]
    rw [hlhs, hm, show f = SobolevGreen.toWholeL2 g from rfl, SobolevGreen.toWholeL2.inner_map_map,
      L2.inner_def, integral_restrict_top]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.mulBoundedContLpCLM_ae V g] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, hV_coe, sq_abs, smul_eq_mul]; ring
  filter_upwards [hsq] with x hx
  have h1 : Real.sqrt (|f x| ^ 2) = Real.sqrt (|g x| ^ 2) := congrArg Real.sqrt hx
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (abs_nonneg _)] at h1

/-- Pointwise a.e. absolute-value formula for a test function embedded via `w1pValueL2`. -/
theorem abs_w1pValueL2_ofTestFunction_ae {n : ℕ} (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    ∀ᵐ x ∂(volume : Measure (Space n)),
      |(SobolevGreen.w1pValueL2 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : Space n → ℝ) x| =
        |φ x| := by
  filter_upwards [abs_toWholeL2_ae (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
    ae_of_ae_restrict_top
      (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure (Space n))) (Omega := ⊤) 2 φ)]
    with x hx1 hx2
  rw [SobolevGreen.w1pValueL2_apply, hx1, TauCeti.W1p.value_ofTestFunctionₗ, hx2]
/-- Inner product of `toWholeL2 g` with a smooth compactly supported test function in `H²(ℝⁿ)`. -/
theorem inner_toWholeL2_w22ValueL2_ofTestFunction {n : ℕ}
    (g : Lp ℝ 2 ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))))
    (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    ⟪SobolevGreen.toWholeL2 g,
        SobolevGreen.w22ValueL2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)⟫_ℝ =
      ∫ x, g x * φ x := by
  rw [SobolevGreen.w22ValueL2_apply, SobolevGreen.toWholeL2.inner_map_map, L2.inner_def,
    integral_restrict_top]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_restrict_top
    (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure (Space n))) (Omega := ⊤) 2 φ)]
    with x hx
  rw [TauCeti.Wkp.value_ofTestFunctionₗ, RCLike.inner_apply, conj_trivial, hx, mul_comm]
/-- Squared `L²` norm of the value of a smooth compactly supported test function in `H²(ℝⁿ)`. -/
theorem norm_w22ValueL2_ofTestFunction_sq {n : ℕ} (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    ‖SobolevGreen.w22ValueL2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ ^ 2 =
      ∫ x, (φ x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SobolevGreen.w22ValueL2_apply,
    SobolevGreen.toWholeL2.inner_map_map, L2.inner_def, integral_restrict_top]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_restrict_top
    (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure (Space n))) (Omega := ⊤) 2 φ)]
    with x hx
  rw [TauCeti.Wkp.value_ofTestFunctionₗ, RCLike.inner_apply, conj_trivial, hx, sq]
/-- Squared `L²` norm of the weak Laplacian of a smooth compactly supported test function in
`H²(ℝⁿ)`. -/
theorem norm_w22LaplacianL2_ofTestFunction_sq {n : ℕ} (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    ‖SobolevGreen.w22LaplacianL2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ ^ 2 =
      ∫ x, (Δ (φ : Space n → ℝ) x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SobolevGreen.w22LaplacianL2_apply,
    SobolevGreen.toWholeL2.inner_map_map, L2.inner_def, integral_restrict_top]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Wkp.laplacianL2_ae
    (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ),
    ae_of_ae_restrict_top (TauCeti.Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq
      (mu := (volume : Measure (Space n))) (Omega := ⊤) (p := 2) φ)] with x hx1 hx2
  rw [RCLike.inner_apply, conj_trivial, hx1, hx2, sq]

private lemma withDensity_nnnorm_eq_zero_iff_ae {n : ℕ} (f : L2Space n) {U : Set (Space n)}
    (hU : MeasurableSet U) :
    (volume.withDensity (fun x ↦ (‖f x‖₊ : ℝ≥0∞))) U = 0 ↔
      ∀ᵐ x ∂(volume : Measure (Space n)), x ∈ U → f x = 0 := by
  have hm : AEMeasurable (fun x ↦ (‖f x‖₊ : ℝ≥0∞)) (volume : Measure (Space n)) :=
    (Lp.aestronglyMeasurable f).aemeasurable.nnNorm.coe_nnreal_ennreal
  rw [withDensity_apply _ hU, setLIntegral_eq_zero_iff' hU hm.restrict]
  exact eventually_congr (Eventually.of_forall fun x ↦ by simp)

/-- The distributional support of `l2Distribution f` coincides with `essSupportL2 f`. -/
theorem dsupport_l2Distribution_eq {n : ℕ} (f : L2Space n) :
    Distribution.dsupport (l2Distribution f) = essSupportL2 f := by
  let g := SobolevGreen.toWholeL2.symm f
  have habs : ∀ᵐ x ∂(volume : Measure (Space n)), |f x| = |g x| := by
    simpa [g, SobolevGreen.toWholeL2.apply_symm_apply] using abs_toWholeL2_ae g
  have hl2_eq (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) : l2Distribution f φ = ∫ x, φ x • g x := by
    rw [l2Distribution_apply, SobolevGreen.w1pValueL2_apply, TauCeti.W1p.value_ofTestFunctionₗ,
      show f = SobolevGreen.toWholeL2 g from (SobolevGreen.toWholeL2.apply_symm_apply f).symm,
      SobolevGreen.toWholeL2.inner_map_map, L2.inner_def, integral_restrict_top]
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_restrict_top
      (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure (Space n))) (Omega := ⊤) 2 φ)]
      with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, smul_eq_mul, mul_comm]
  have hvan_iff {U : Set (Space n)} (hU : IsOpen U) :
      Distribution.IsVanishingOn (l2Distribution f) U ↔
        (volume.withDensity (fun x ↦ (‖f x‖₊ : ℝ≥0∞))) U = 0 := by
    rw [withDensity_nnnorm_eq_zero_iff_ae f hU.measurableSet]
    have hae_fg : (∀ᵐ x ∂(volume : Measure (Space n)), x ∈ U → f x = 0) ↔
        (∀ᵐ x ∂(volume : Measure (Space n)), x ∈ U → g x = 0) :=
      ⟨fun hf ↦ by
        filter_upwards [hf, habs] with x hfx hx hxU
        exact abs_eq_zero.mp (hx.symm.trans (abs_eq_zero.mpr (hfx hxU))),
       fun hg ↦ by
        filter_upwards [hg, habs] with x hgx hx hxU
        exact abs_eq_zero.mp (hx.trans (abs_eq_zero.mpr (hgx hxU)))⟩
    rw [hae_fg]
    refine ⟨fun hvan ↦ ?_, fun hg φ hφ ↦ ?_⟩
    · have hloc : LocallyIntegrableOn g U (volume : Measure (Space n)) :=
        ((memLp_of_restrict_top (Lp.memLp g)).locallyIntegrable Fact.out).locallyIntegrableOn U
      refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hsupp htsupp ↦ ?_
      let φ : 𝓓((⊤ : Opens (Space n)), ℝ) := ⟨ψ, hψ, hsupp, subset_univ _⟩
      exact (hl2_eq φ).symm.trans (hvan φ htsupp)
    · rw [hl2_eq φ]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hg] with x hx
      by_cases hxU : x ∈ U
      · simp [hx hxU]
      · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxU (hφ hmem)]
  ext x
  rw [← not_iff_not, Distribution.notMem_dsupport_iff, essSupportL2_def, ← mem_compl_iff,
    Measure.compl_support_eq_sUnion, mem_sUnion]
  exact ⟨fun ⟨U, hvan, hU, hxU⟩ ↦ ⟨U, ⟨hU, (hvan_iff hU).mp hvan⟩, hxU⟩,
    fun ⟨U, ⟨hU, hzero⟩, hxU⟩ ↦ ⟨U, (hvan_iff hU).mpr hzero, hU, hxU⟩⟩

/-- The essential support `essSupportL2 f` is a closed subset of `Space n`. -/
theorem isClosed_essSupportL2 {n : ℕ} (f : L2Space n) : IsClosed (essSupportL2 f) := by
  rw [essSupportL2_def]; exact Measure.isClosed_support
/-- Every `f ∈ L²(ℝⁿ)` vanishes almost everywhere outside `essSupportL2 f`. -/
theorem ae_eq_zero_of_notMem_essSupportL2 {n : ℕ} (f : L2Space n) :
    ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ essSupportL2 f → f x = 0 := by
  have hzero : (volume.withDensity (fun x ↦ (‖f x‖₊ : ℝ≥0∞))) (essSupportL2 f)ᶜ = 0 := by
    rw [essSupportL2_def]; exact Measure.measure_compl_support
  exact (withDensity_nnnorm_eq_zero_iff_ae f
    (isClosed_essSupportL2 f).isOpen_compl.measurableSet).mp hzero
/-- If `essSupportL2 f ⊆ S`, then `f` vanishes almost everywhere outside `S`. -/
theorem ae_eq_zero_of_essSupportL2_subset {n : ℕ} {f : L2Space n} {S : Set (Space n)}
    (h : essSupportL2 f ⊆ S) : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ S → f x = 0 := by
  filter_upwards [ae_eq_zero_of_notMem_essSupportL2 f] with x hx hxS
  exact hx fun hmem ↦ hxS (h hmem)
/-- If `S` is closed and `f` vanishes a.e. outside `S`, then `essSupportL2 f ⊆ S`. -/
theorem essSupportL2_subset_of_isClosed {n : ℕ} {f : L2Space n} {S : Set (Space n)}
    (hS : IsClosed S) (hae : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ S → f x = 0) :
    essSupportL2 f ⊆ S := by
  rw [essSupportL2_def]
  exact Measure.support_subset_of_isClosed hS
    (mem_ae_iff.mpr ((withDensity_nnnorm_eq_zero_iff_ae f hS.isOpen_compl.measurableSet).mpr hae))
/-- If `Ω` is open with `volume (frontier Ω) = 0` and `essSupportL2 f ⊆ closure Ω`, then `f`
vanishes almost everywhere outside `Ω`. -/
theorem ae_eq_zero_of_essSupportL2_subset_closure_of_frontier_null {n : ℕ} {f : L2Space n}
    {Ω : Set (Space n)} (hΩ : IsOpen Ω) (hsupp : essSupportL2 f ⊆ closure Ω)
    (hfront : volume (frontier Ω) = 0) :
    ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ Ω → f x = 0 := by
  filter_upwards [ae_eq_zero_of_essSupportL2_subset hsupp,
    (ae_iff.mpr (by simpa using hfront) :
      ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ frontier Ω)] with x hx_cl hx_fr hxΩ
  refine hx_cl fun hx_mem ↦ hx_fr ?_
  rw [frontier, hΩ.interior_eq]; exact ⟨hx_mem, hxΩ⟩
/-- The essential support of the zero element in `L²(ℝⁿ)` is empty. -/
@[simp] theorem essSupportL2_zero (n : ℕ) : essSupportL2 (0 : L2Space n) = ∅ := by
  rw [essSupportL2_def]
  have hae : (fun x : Space n ↦ (‖(0 : L2Space n) x‖₊ : ℝ≥0∞)) =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Space n))] with x hx; rw [hx]; simp
  rw [withDensity_congr_ae hae, withDensity_zero, Measure.support_zero]

/-! ### 3. Inverse-Potential Weighted Integrals and Weighted Cauchy–Schwarz Absorption -/

/-- Inverse-potential weighted integral `∫ x in S, |f x| ^ 2 / V x` for `f ∈ L²(ℝⁿ)`. -/
def invPotentialIntegral {n : ℕ} (V : BoundedPotential n) (S : Set (Space n)) (f : L2Space n) :
    ℝ := ∫ x in S, |f x| ^ 2 / V x
/-- Unapplied definition of `invPotentialIntegral`. -/
theorem invPotentialIntegral_def {n : ℕ} (V : BoundedPotential n) (S : Set (Space n))
    (f : L2Space n) : invPotentialIntegral V S f = ∫ x in S, |f x| ^ 2 / V x := by rfl
/-- Square-root weighted norm `√(∫ x in S, |f x| ^ 2 / V x)` associated to `V` on `S`. -/
def invPotentialNorm {n : ℕ} (V : BoundedPotential n) (S : Set (Space n)) (f : L2Space n) : ℝ :=
  Real.sqrt (invPotentialIntegral V S f)
/-- Unapplied definition of `invPotentialNorm`. -/
theorem invPotentialNorm_def {n : ℕ} (V : BoundedPotential n) (S : Set (Space n))
    (f : L2Space n) : invPotentialNorm V S f = Real.sqrt (invPotentialIntegral V S f) := by rfl
/-- Over `Set.univ`, `invPotentialIntegral` reduces to the whole-space Bochner integral. -/
@[simp] theorem invPotentialIntegral_univ {n : ℕ} (V : BoundedPotential n) (f : L2Space n) :
    invPotentialIntegral V Set.univ f = ∫ x, |f x| ^ 2 / V x := by
  rw [invPotentialIntegral_def, Measure.restrict_univ]
/-- Evaluating `invPotentialIntegral` at `0` gives `0`. -/
@[simp] theorem invPotentialIntegral_zero {n : ℕ} (V : BoundedPotential n) (S : Set (Space n)) :
    invPotentialIntegral V S 0 = 0 := by
  rw [invPotentialIntegral_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure (Space n)))] with x hx
  rw [hx]; simp
/-- Evaluating `invPotentialNorm` at `0` gives `0`. -/
@[simp] theorem invPotentialNorm_zero {n : ℕ} (V : BoundedPotential n) (S : Set (Space n)) :
    invPotentialNorm V S 0 = 0 := by
  rw [invPotentialNorm_def, invPotentialIntegral_zero, Real.sqrt_zero]
/-- Nonnegativity of `invPotentialIntegral V S f` whenever `0 ≤ V x` on `S`. -/
theorem invPotentialIntegral_nonneg {n : ℕ} {V : BoundedPotential n} {S : Set (Space n)}
    (hV : ∀ x ∈ S, 0 ≤ V x) (f : L2Space n) : 0 ≤ invPotentialIntegral V S f := by
  rw [invPotentialIntegral_def]
  let F : Set (Space n) := {x | 0 ≤ V x}
  have hF_closed : IsClosed F := isClosed_le continuous_const V.continuous
  have hnull : ((volume : Measure (Space n)).restrict S) Fᶜ = 0 := by
    rw [Measure.restrict_apply hF_closed.isOpen_compl.measurableSet, inter_comm,
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left (fun x hx ↦ hV x hx)),
      measure_empty]
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [mem_ae_iff.mpr hnull] with x hx using div_nonneg (sq_nonneg _) hx
/-- Nonnegativity of `invPotentialNorm V S f`. -/
theorem invPotentialNorm_nonneg {n : ℕ} (V : BoundedPotential n) (S : Set (Space n))
    (f : L2Space n) : 0 ≤ invPotentialNorm V S f := by
  rw [invPotentialNorm_def]; exact Real.sqrt_nonneg _
/-- Squaring `invPotentialNorm V S f` recovers `invPotentialIntegral V S f` when `0 ≤ V` on `S`. -/
theorem invPotentialNorm_sq {n : ℕ} {V : BoundedPotential n} {S : Set (Space n)}
    (hV : ∀ x ∈ S, 0 ≤ V x) (f : L2Space n) :
    invPotentialNorm V S f ^ 2 = invPotentialIntegral V S f := by
  rw [invPotentialNorm_def, Real.sq_sqrt (invPotentialIntegral_nonneg hV f)]
/-- Equivalence between `IntegrableOn` of `|f x| ^ 2 / V x` on a measurable set `S` with `0 ≤ V` on
`S` and finiteness of `∫⁻ x in S, ENNReal.ofReal (|f x| ^ 2 / V x)`. -/
theorem integrableOn_sq_div_iff_lintegral_lt_top {n : ℕ} {V : BoundedPotential n}
    {S : Set (Space n)} (hS : MeasurableSet S) (hV : ∀ x ∈ S, 0 ≤ V x) (f : L2Space n) :
    IntegrableOn (fun x ↦ |f x| ^ 2 / V x) S volume ↔
      (∫⁻ x in S, ENNReal.ofReal (|f x| ^ 2 / V x)) < ⊤ := by
  have haesm : AEStronglyMeasurable (fun x ↦ |f x| ^ 2 / V x)
      ((volume : Measure (Space n)).restrict S) :=
    ((((Lp.aestronglyMeasurable f).aemeasurable.norm.pow_const 2).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])).div
      V.continuous.measurable.aemeasurable).aestronglyMeasurable.restrict
  rw [IntegrableOn, Integrable, and_iff_right haesm, HasFiniteIntegral,
    setLIntegral_congr_fun hS fun x hx ↦
      Real.eNorm_eq_ofReal (div_nonneg (sq_nonneg _) (hV x hx))]

/-- **Weighted Cauchy–Schwarz Inequality**: if `0 ≤ V` everywhere, `0 < V` on a measurable set `S`,
`f` vanishes a.e. outside `S`, and `|f|² / V` is integrable on `S`, then for every `v ∈ L²(ℝⁿ)`,
`|⟪f, v⟫_ℝ| ≤ invPotentialNorm V S f * √⟪mulBoundedContL2 V v, v⟫_ℝ`. -/
theorem abs_inner_le_invPotentialNorm_mul_sqrt {n : ℕ} {V : BoundedPotential n}
    (hV_nonneg : ∀ x, 0 ≤ V x) {S : Set (Space n)} (hS : MeasurableSet S)
    (hV_pos : ∀ x ∈ S, 0 < V x) {f : L2Space n}
    (hf_out : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ S → f x = 0)
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ 2 / V x) S volume) (v : L2Space n) :
    |⟪f, v⟫_ℝ| ≤
      invPotentialNorm V S f * Real.sqrt ⟪SobolevGreen.mulBoundedContL2 V v, v⟫_ℝ := by
  let μS := (volume : Measure (Space n)).restrict S
  let g₁ : Space n → ℝ := fun x ↦ |f x| / Real.sqrt (V x)
  let g₂ : Space n → ℝ := fun x ↦ Real.sqrt (V x) * |v x|
  have hg₁_aesm : AEStronglyMeasurable g₁ μS :=
    (((Lp.aestronglyMeasurable f).aemeasurable.norm.congr
      (Eventually.of_forall fun x ↦ Real.norm_eq_abs (f x))).div
      V.continuous.measurable.sqrt.aemeasurable).aestronglyMeasurable.restrict
  have hg₁_sq : (fun x ↦ ‖g₁ x‖ ^ 2) = fun x ↦ |f x| ^ 2 / V x := by
    ext x; simp only [g₁, Real.norm_eq_abs, div_pow, sq_abs, Real.sq_sqrt (hV_nonneg x)]
  have hg₁ : MemLp g₁ 2 μS :=
    (memLp_two_iff_integrable_sq_norm hg₁_aesm).mpr (hg₁_sq.symm ▸ hf_int)
  have hg₂_aesm : AEStronglyMeasurable g₂ (volume : Measure (Space n)) :=
    (V.continuous.measurable.sqrt.aemeasurable.mul
      ((Lp.aestronglyMeasurable v).aemeasurable.norm.congr
        (Eventually.of_forall fun x ↦ Real.norm_eq_abs (v x)))).aestronglyMeasurable
  have hg₂_sq : (fun x ↦ ‖g₂ x‖ ^ 2) = fun x ↦ V x * |v x| ^ 2 := by
    ext x; simp only [g₂, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hV_nonneg x)]
  have hint_Vv : Integrable (fun x ↦ V x * |v x| ^ 2) (volume : Measure (Space n)) := by
    refine ((Lp.memLp v).integrable_norm_pow two_ne_zero |>.const_mul ‖V‖).mono'
      (V.continuous.aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable v).norm.pow 2).congr
          (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV_nonneg x), abs_of_nonneg (sq_nonneg _),
      ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((le_abs_self (V x)).trans (V.norm_coe_le_norm x))
      (sq_nonneg _)
  have hg₂ : MemLp g₂ 2 μS :=
    ((memLp_two_iff_integrable_sq_norm hg₂_aesm).mpr (hg₂_sq.symm ▸ hint_Vv)).restrict S
  have hnorm₁ : ‖hg₁.toLp g₁‖ = invPotentialNorm V S f := by
    have hsq : ‖hg₁.toLp g₁‖ ^ 2 = invPotentialIntegral V S f := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, invPotentialIntegral_def]
      refine integral_congr_ae ?_
      filter_upwards [hg₁.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, ← sq, ← sq_abs, ← Real.norm_eq_abs,
        congrFun hg₁_sq x]
    rw [invPotentialNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm₂ : ‖hg₂.toLp g₂‖ ≤ Real.sqrt ⟪SobolevGreen.mulBoundedContL2 V v, v⟫_ℝ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, SobolevGreen.inner_mulBoundedContL2_self]
    have hlhs : ∫ x, ⟪(hg₂.toLp g₂ : Space n → ℝ) x, (hg₂.toLp g₂ : Space n → ℝ) x⟫_ℝ ∂μS =
        ∫ x in S, V x * |v x| ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hg₂.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, ← sq, ← sq_abs, ← Real.norm_eq_abs,
        congrFun hg₂_sq x]
    rw [hlhs]
    exact setIntegral_le_integral hint_Vv
      (Eventually.of_forall fun x ↦ mul_nonneg (hV_nonneg x) (sq_nonneg _))
  have hinner_eq : ⟪f, v⟫_ℝ = ∫ x in S, v x * f x := by
    rw [L2.inner_def, ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [hf_out] with x hx
    by_cases hxS : x ∈ S <;> simp [hxS, RCLike.inner_apply, hx]
  have hprod_eq : ∀ x ∈ S, |v x * f x| = g₁ x * g₂ x := fun x hx ↦ by
    have hpos : 0 < Real.sqrt (V x) := Real.sqrt_pos.mpr (hV_pos x hx)
    simp only [g₁, g₂, abs_mul]; field_simp [hpos.ne']
  calc |⟪f, v⟫_ℝ|
      = |∫ x in S, v x * f x| := by rw [hinner_eq]
    _ ≤ ∫ x in S, ‖v x * f x‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ = ⟪hg₁.toLp g₁, hg₂.toLp g₂⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hS, hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x hxS hx1 hx2
        rw [Real.norm_eq_abs, hprod_eq x hxS, RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
    _ ≤ |⟪hg₁.toLp g₁, hg₂.toLp g₂⟫_ℝ| := le_abs_self _
    _ ≤ ‖hg₁.toLp g₁‖ * ‖hg₂.toLp g₂‖ := abs_real_inner_le_norm _ _
    _ ≤ invPotentialNorm V S f * Real.sqrt ⟪SobolevGreen.mulBoundedContL2 V v, v⟫_ℝ := by
        rw [hnorm₁]
        exact mul_le_mul_of_nonneg_left hnorm₂ (invPotentialNorm_nonneg V S f)

/-- **Weighted Young Absorption Inequality**: under the hypotheses of
`abs_inner_le_invPotentialNorm_mul_sqrt`,
`|⟪f, v⟫_ℝ| ≤ invPotentialIntegral V S f + (1 / 4) * ⟪mulBoundedContL2 V v, v⟫_ℝ`. -/
theorem abs_inner_le_invPotentialIntegral_add_quarter {n : ℕ} {V : BoundedPotential n}
    (hV_nonneg : ∀ x, 0 ≤ V x) {S : Set (Space n)} (hS : MeasurableSet S)
    (hV_pos : ∀ x ∈ S, 0 < V x) {f : L2Space n}
    (hf_out : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ S → f x = 0)
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ 2 / V x) S volume) (v : L2Space n) :
    |⟪f, v⟫_ℝ| ≤
      invPotentialIntegral V S f + (1 / 4 : ℝ) * ⟪SobolevGreen.mulBoundedContL2 V v, v⟫_ℝ := by
  have hcs := abs_inner_le_invPotentialNorm_mul_sqrt hV_nonneg hS hV_pos hf_out hf_int v
  let a := invPotentialNorm V S f
  let b := Real.sqrt ⟪SobolevGreen.mulBoundedContL2 V v, v⟫_ℝ
  have ha2 : a ^ 2 = invPotentialIntegral V S f := invPotentialNorm_sq (fun x _ ↦ hV_nonneg x) f
  have hb2 : b ^ 2 = ⟪SobolevGreen.mulBoundedContL2 V v, v⟫_ℝ :=
    Real.sq_sqrt (SobolevGreen.inner_mulBoundedContL2_self_nonneg hV_nonneg v)
  nlinarith [sq_nonneg (a - (1 / 2 : ℝ) * b)]

/-! ### 4. Canonical PDE Solution Predicates, Total Energy, and Well-Posedness Bridges -/

/-- Bounded `L²` stiffness perturbation `M_V - I` canceling the identity shift in `1 - Δ_w` and
`1 + Δ²_w`. -/
def wavePerturbation {n : ℕ} (V : BoundedPotential n) : L2Space n →L[ℝ] L2Space n :=
  SobolevGreen.mulBoundedContL2 V - ContinuousLinearMap.id ℝ (L2Space n)
/-- Unapplied definition of `wavePerturbation`. -/
theorem wavePerturbation_def {n : ℕ} (V : BoundedPotential n) :
    wavePerturbation V =
      SobolevGreen.mulBoundedContL2 V - ContinuousLinearMap.id ℝ (L2Space n) := by rfl
/-- Applying `wavePerturbation V` subtracts the identity from `mulBoundedContL2 V`. -/
@[simp] theorem wavePerturbation_apply {n : ℕ} (V : BoundedPotential n) (f : L2Space n) :
    wavePerturbation V f = SobolevGreen.mulBoundedContL2 V f - f := by rfl
/-- Symmetry of `wavePerturbation V` on `L²(ℝⁿ)`. -/
theorem wavePerturbation_symm {n : ℕ} (V : BoundedPotential n) (f g : L2Space n) :
    ⟪wavePerturbation V f, g⟫_ℝ = ⟪f, wavePerturbation V g⟫_ℝ := by
  simp only [wavePerturbation_apply, inner_sub_left, inner_sub_right,
    SobolevGreen.inner_mulBoundedContL2]

/-- Stiffness bilinear form identity on `H¹(ℝⁿ)`. -/
theorem stiffnessForm_wavePerturbation {n : ℕ} (V : BoundedPotential n) (u w : H1Space n) :
    SecondOrderEvolution.stiffnessForm SobolevGreen.w1pValueL2 (wavePerturbation V) u w =
      ⟪SobolevGreen.w1pGradL2 u, SobolevGreen.w1pGradL2 w⟫_ℝ +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 u),
          SobolevGreen.w1pValueL2 w⟫_ℝ := by
  rw [SecondOrderEvolution.stiffnessForm_def, SobolevGreen.inner_w1p_eq, wavePerturbation_apply,
    inner_sub_left]; ring
/-- Stiffness bilinear form identity on `LaplacianH2Space (Space n)`. -/
theorem stiffnessForm_h2_wavePerturbation {n : ℕ} (V : BoundedPotential n)
    (u w : TauCeti.LaplacianH2Space (Space n)) :
    SecondOrderEvolution.stiffnessForm SobolevGreen.h2ValueL2 (wavePerturbation V) u w =
      ⟪SobolevGreen.h2LaplacianL2 u, SobolevGreen.h2LaplacianL2 w⟫_ℝ +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.h2ValueL2 u),
          SobolevGreen.h2ValueL2 w⟫_ℝ := by
  rw [SecondOrderEvolution.stiffnessForm_def, SobolevGreen.inner_laplacianH2Space_eq,
    wavePerturbation_apply, inner_sub_left]; ring

/-- Total wave mechanical energy `(1 / 2) * (‖v‖² + ‖∇u‖² + ∫ V(x) |u(x)|² dx)`. -/
def waveTotalEnergy {n : ℕ} (V : BoundedPotential n) (u : H1Space n) (v : L2Space n) : ℝ :=
  (1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u‖ ^ 2 +
    ∫ x, V x * |SobolevGreen.w1pValueL2 u x| ^ 2)
/-- Unapplied definition of `waveTotalEnergy`. -/
theorem waveTotalEnergy_def {n : ℕ} (V : BoundedPotential n) (u : H1Space n) (v : L2Space n) :
    waveTotalEnergy V u v = (1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u‖ ^ 2 +
      ∫ x, V x * |SobolevGreen.w1pValueL2 u x| ^ 2) := by rfl
/-- `waveTotalEnergy` agrees with `SecondOrderEvolution.totalEnergy` for `wavePerturbation V`. -/
theorem waveTotalEnergy_eq_secondOrder {n : ℕ} (V : BoundedPotential n) (u : H1Space n)
    (v : L2Space n) : waveTotalEnergy V u v =
      SecondOrderEvolution.totalEnergy SobolevGreen.w1pValueL2 (wavePerturbation V) u v := by
  rw [waveTotalEnergy_def, SecondOrderEvolution.totalEnergy_def, stiffnessForm_wavePerturbation,
    real_inner_self_eq_norm_sq, SobolevGreen.inner_mulBoundedContL2_self]; ring
/-- Nonnegativity of `waveTotalEnergy V u v` when `0 ≤ V` everywhere. -/
theorem waveTotalEnergy_nonneg {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 ≤ V x)
    (u : H1Space n) (v : L2Space n) : 0 ≤ waveTotalEnergy V u v := by
  rw [waveTotalEnergy_eq_secondOrder]; refine SecondOrderEvolution.totalEnergy_nonneg ?_
  rw [stiffnessForm_wavePerturbation, real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (SobolevGreen.inner_mulBoundedContL2_self_nonneg hV _)
/-- Upper bound on initial total energy in terms of `‖u₀‖² + ‖u₁‖² + ‖∇u₀‖²` and `‖V‖`. -/
theorem waveTotalEnergy_le_initial {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : waveTotalEnergy V u₀ u₁ ≤ ((1 + ‖V‖) / 2) *
      (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2) := by
  have hpot : ∫ x, V x * |SobolevGreen.w1pValueL2 u₀ x| ^ 2 ≤
      ‖V‖ * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 := by
    rw [← SobolevGreen.inner_mulBoundedContL2_self]
    calc ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 u₀),
            SobolevGreen.w1pValueL2 u₀⟫_ℝ
        ≤ |⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 u₀),
            SobolevGreen.w1pValueL2 u₀⟫_ℝ| := le_abs_self _
      _ ≤ ‖SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 u₀)‖ *
            ‖SobolevGreen.w1pValueL2 u₀‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖V‖ * ‖SobolevGreen.w1pValueL2 u₀‖) * ‖SobolevGreen.w1pValueL2 u₀‖ := by
          gcongr
          exact ((SobolevGreen.mulBoundedContL2 V).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (SobolevGreen.opNorm_mulBoundedContL2_le V)
              (norm_nonneg _))
      _ = ‖V‖ * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 := by ring
  rw [waveTotalEnergy_def]
  nlinarith [norm_nonneg V, sq_nonneg ‖SobolevGreen.w1pValueL2 u₀‖, sq_nonneg ‖u₁‖,
    sq_nonneg ‖SobolevGreen.w1pGradL2 u₀‖]

/-- Embedded `L²(ℝⁿ)` velocity trajectory `derivWithin (fun s ↦ w1pValueL2 (u s)) (Ici 0) t`. -/
def waveVelocity {n : ℕ} (u : ℝ → H1Space n) (t : ℝ) : L2Space n :=
  derivWithin (fun s ↦ SobolevGreen.w1pValueL2 (u s)) (Set.Ici 0) t
/-- Unapplied definition of `waveVelocity`. -/
theorem waveVelocity_def {n : ℕ} (u : ℝ → H1Space n) (t : ℝ) :
    waveVelocity u t = derivWithin (fun s ↦ SobolevGreen.w1pValueL2 (u s)) (Set.Ici 0) t := by rfl
/-- `waveVelocity` coincides with `SecondOrderEvolution.velocity SobolevGreen.w1pValueL2`. -/
@[simp] theorem waveVelocity_eq_secondOrder {n : ℕ} (u : ℝ → H1Space n) (t : ℝ) :
    waveVelocity u t = SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u t := by
  rw [waveVelocity_def, SecondOrderEvolution.velocity_def]

/-- Variational weak solution predicate for `u_tt - Δu + V(x) u = 0` on `[0, ∞) × ℝⁿ`. -/
def IsWaveWeakSolution {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n) (u₁ : L2Space n)
    (u : ℝ → H1Space n) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
    ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
      (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w1pValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
      ∀ (φ : H1Space n) (t : ℝ), 0 ≤ t →
        ⟪u_t t, SobolevGreen.w1pValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w1pValueL2 φ⟫_ℝ +
          ∫ s in (0 : ℝ)..t, (⟪SobolevGreen.w1pGradL2 (u s), SobolevGreen.w1pGradL2 φ⟫_ℝ +
            ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
              SobolevGreen.w1pValueL2 φ⟫_ℝ) = 0
/-- Explicit variational characterization of `IsWaveWeakSolution`. -/
theorem isWaveWeakSolution_iff {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} :
    IsWaveWeakSolution V u₀ u₁ u ↔ ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
      ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w1pValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
        ∀ (φ : H1Space n) (t : ℝ), 0 ≤ t →
          ⟪u_t t, SobolevGreen.w1pValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w1pValueL2 φ⟫_ℝ +
            ∫ s in (0 : ℝ)..t, (⟪SobolevGreen.w1pGradL2 (u s), SobolevGreen.w1pGradL2 φ⟫_ℝ +
              ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
                SobolevGreen.w1pValueL2 φ⟫_ℝ) = 0 := by rfl
/-- Unapplied definition of `IsWaveWeakSolution`. -/
theorem isWaveWeakSolution_def {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n) (u₁ : L2Space n)
    (u : ℝ → H1Space n) :
    IsWaveWeakSolution V u₀ u₁ u = (ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
      ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w1pValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
        ∀ (φ : H1Space n) (t : ℝ), 0 ≤ t →
          ⟪u_t t, SobolevGreen.w1pValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w1pValueL2 φ⟫_ℝ +
            ∫ s in (0 : ℝ)..t, (⟪SobolevGreen.w1pGradL2 (u s), SobolevGreen.w1pGradL2 φ⟫_ℝ +
              ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
                SobolevGreen.w1pValueL2 φ⟫_ℝ) = 0) := propext isWaveWeakSolution_iff
/-- Equivalence between `IsWaveWeakSolution` and `SecondOrderEvolution.IsWeakSolution`. -/
theorem isWaveWeakSolution_iff_secondOrder {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} :
    IsWaveWeakSolution V u₀ u₁ u ↔
      SecondOrderEvolution.IsWeakSolution SobolevGreen.w1pValueL2
        (wavePerturbation V) 0 u₀ u₁ u := by
  rw [isWaveWeakSolution_iff, SecondOrderEvolution.isWeakSolution_iff]
  simp only [stiffnessForm_wavePerturbation, zero_apply, inner_zero_left, add_zero]

/-- Canonical global weak solution trajectory of `u_tt - Δu + V(x) u = 0` on `[0, ∞)`. -/
def waveSolution {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n) (u₁ : L2Space n) :
    ℝ → H1Space n :=
  SecondOrderEvolution.weakSolution SobolevGreen.w1pValueL2 SobolevGreen.shiftedNegLaplacianPMap
    (wavePerturbation V) 0 SobolevGreen.injective_w1pValueL2
    SobolevGreen.inner_shiftedNegLaplacianPMap SobolevGreen.surjective_shiftedNegLaplacianPMap u₀ u₁
/-- Unapplied definition of `waveSolution`. -/
theorem waveSolution_def {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n) (u₁ : L2Space n) :
    waveSolution V u₀ u₁ = SecondOrderEvolution.weakSolution SobolevGreen.w1pValueL2
      SobolevGreen.shiftedNegLaplacianPMap (wavePerturbation V) 0
      SobolevGreen.injective_w1pValueL2 SobolevGreen.inner_shiftedNegLaplacianPMap
      SobolevGreen.surjective_shiftedNegLaplacianPMap u₀ u₁ := by rfl
/-- Initial value `waveSolution V u₀ u₁ 0 = u₀`. -/
@[simp] theorem waveSolution_zero {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : waveSolution V u₀ u₁ 0 = u₀ := by
  rw [waveSolution_def, SecondOrderEvolution.weakSolution_zero]
/-- Existence: `waveSolution V u₀ u₁` satisfies `IsWaveWeakSolution V u₀ u₁`. -/
theorem isWaveWeakSolution_waveSolution {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : IsWaveWeakSolution V u₀ u₁ (waveSolution V u₀ u₁) := by
  rw [isWaveWeakSolution_iff_secondOrder, waveSolution_def]
  exact SecondOrderEvolution.isWeakSolution_weakSolution _ _ _ _ _ _ _ u₀ u₁
/-- Uniqueness on `[0, ∞)` for weak solutions of the undamped potential wave equation. -/
theorem IsWaveWeakSolution.eq_on_Ici {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u v : ℝ → H1Space n} (hu : IsWaveWeakSolution V u₀ u₁ u)
    (hv : IsWaveWeakSolution V u₀ u₁ v) : Set.EqOn u v (Set.Ici 0) :=
  SecondOrderEvolution.IsWeakSolution.unique (L₁ := SobolevGreen.shiftedNegLaplacianPMap)
    SobolevGreen.injective_w1pValueL2 SobolevGreen.inner_shiftedNegLaplacianPMap
    SobolevGreen.surjective_shiftedNegLaplacianPMap
    (isWaveWeakSolution_iff_secondOrder.mp hu) (isWaveWeakSolution_iff_secondOrder.mp hv)

/-- Variational weak solution predicate for `u_tt - Δu + V(x) u + u_t = 0` on `[0, ∞) × ℝⁿ`. -/
def IsDampedWaveWeakSolution {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n) (u₁ : L2Space n)
    (u : ℝ → H1Space n) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
    ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
      (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w1pValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
      ∀ (φ : H1Space n) (t : ℝ), 0 ≤ t →
        ⟪u_t t, SobolevGreen.w1pValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w1pValueL2 φ⟫_ℝ +
          ∫ s in (0 : ℝ)..t, (⟪SobolevGreen.w1pGradL2 (u s), SobolevGreen.w1pGradL2 φ⟫_ℝ +
            ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
              SobolevGreen.w1pValueL2 φ⟫_ℝ + ⟪u_t s, SobolevGreen.w1pValueL2 φ⟫_ℝ) = 0
/-- Explicit variational characterization of `IsDampedWaveWeakSolution`. -/
theorem isDampedWaveWeakSolution_iff {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} :
    IsDampedWaveWeakSolution V u₀ u₁ u ↔ ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
      ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w1pValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
        ∀ (φ : H1Space n) (t : ℝ), 0 ≤ t →
          ⟪u_t t, SobolevGreen.w1pValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w1pValueL2 φ⟫_ℝ +
            ∫ s in (0 : ℝ)..t, (⟪SobolevGreen.w1pGradL2 (u s), SobolevGreen.w1pGradL2 φ⟫_ℝ +
              ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
                SobolevGreen.w1pValueL2 φ⟫_ℝ + ⟪u_t s, SobolevGreen.w1pValueL2 φ⟫_ℝ) = 0 := by rfl
/-- Unapplied definition of `IsDampedWaveWeakSolution`. -/
theorem isDampedWaveWeakSolution_def {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) (u : ℝ → H1Space n) :
    IsDampedWaveWeakSolution V u₀ u₁ u = (ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
      ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w1pValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
        ∀ (φ : H1Space n) (t : ℝ), 0 ≤ t →
          ⟪u_t t, SobolevGreen.w1pValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w1pValueL2 φ⟫_ℝ +
            ∫ s in (0 : ℝ)..t, (⟪SobolevGreen.w1pGradL2 (u s), SobolevGreen.w1pGradL2 φ⟫_ℝ +
              ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
                SobolevGreen.w1pValueL2 φ⟫_ℝ + ⟪u_t s, SobolevGreen.w1pValueL2 φ⟫_ℝ) = 0) :=
  propext isDampedWaveWeakSolution_iff
/-- Equivalence between `IsDampedWaveWeakSolution` and `SecondOrderEvolution.IsWeakSolution`. -/
theorem isDampedWaveWeakSolution_iff_secondOrder {n : ℕ} {V : BoundedPotential n}
    {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n} :
    IsDampedWaveWeakSolution V u₀ u₁ u ↔
      SecondOrderEvolution.IsWeakSolution SobolevGreen.w1pValueL2 (wavePerturbation V)
        ((1 : ℝ) • ContinuousLinearMap.id ℝ (L2Space n)) u₀ u₁ u := by
  rw [isDampedWaveWeakSolution_iff, SecondOrderEvolution.isWeakSolution_iff]
  simp only [stiffnessForm_wavePerturbation, one_smul, ContinuousLinearMap.id_apply]

/-- Canonical global weak solution trajectory of `u_tt - Δu + V(x) u + u_t = 0` on `[0, ∞)`. -/
def dampedWaveSolution {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n) (u₁ : L2Space n) :
    ℝ → H1Space n :=
  SecondOrderEvolution.weakSolution SobolevGreen.w1pValueL2 SobolevGreen.shiftedNegLaplacianPMap
    (wavePerturbation V) ((1 : ℝ) • ContinuousLinearMap.id ℝ (L2Space n))
    SobolevGreen.injective_w1pValueL2 SobolevGreen.inner_shiftedNegLaplacianPMap
    SobolevGreen.surjective_shiftedNegLaplacianPMap u₀ u₁
/-- Unapplied definition of `dampedWaveSolution`. -/
theorem dampedWaveSolution_def {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : dampedWaveSolution V u₀ u₁ = SecondOrderEvolution.weakSolution
      SobolevGreen.w1pValueL2 SobolevGreen.shiftedNegLaplacianPMap (wavePerturbation V)
      ((1 : ℝ) • ContinuousLinearMap.id ℝ (L2Space n)) SobolevGreen.injective_w1pValueL2
      SobolevGreen.inner_shiftedNegLaplacianPMap
      SobolevGreen.surjective_shiftedNegLaplacianPMap u₀ u₁ := by rfl
/-- Initial value `dampedWaveSolution V u₀ u₁ 0 = u₀`. -/
@[simp] theorem dampedWaveSolution_zero {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : dampedWaveSolution V u₀ u₁ 0 = u₀ := by
  rw [dampedWaveSolution_def, SecondOrderEvolution.weakSolution_zero]
/-- Existence: `dampedWaveSolution V u₀ u₁` satisfies `IsDampedWaveWeakSolution V u₀ u₁`. -/
theorem isDampedWaveWeakSolution_dampedWaveSolution {n : ℕ} (V : BoundedPotential n)
    (u₀ : H1Space n) (u₁ : L2Space n) :
    IsDampedWaveWeakSolution V u₀ u₁ (dampedWaveSolution V u₀ u₁) := by
  rw [isDampedWaveWeakSolution_iff_secondOrder, dampedWaveSolution_def]
  exact SecondOrderEvolution.isWeakSolution_weakSolution _ _ _ _ _ _ _ u₀ u₁
/-- Uniqueness on `[0, ∞)` for weak solutions of the damped potential wave equation. -/
theorem IsDampedWaveWeakSolution.eq_on_Ici {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u v : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u)
    (hv : IsDampedWaveWeakSolution V u₀ u₁ v) : Set.EqOn u v (Set.Ici 0) :=
  SecondOrderEvolution.IsWeakSolution.unique (L₁ := SobolevGreen.shiftedNegLaplacianPMap)
    SobolevGreen.injective_w1pValueL2 SobolevGreen.inner_shiftedNegLaplacianPMap
    SobolevGreen.surjective_shiftedNegLaplacianPMap
    (isDampedWaveWeakSolution_iff_secondOrder.mp hu)
    (isDampedWaveWeakSolution_iff_secondOrder.mp hv)

/-- Classical `L²(ℝⁿ)` solution predicate for `u_t - Δu + V(x) u = 0`, `u(0) = u₀`. -/
def IsHeatClassicalSolution {n : ℕ} (V : BoundedPotential n) (u₀ : L2Space n)
    (u : ℝ → L2Space n) : Prop := PotentialParabolic.IsClassicalSolution V u₀ u
/-- Unapplied definition of `IsHeatClassicalSolution`. -/
theorem isHeatClassicalSolution_def {n : ℕ} (V : BoundedPotential n) (u₀ : L2Space n)
    (u : ℝ → L2Space n) :
    IsHeatClassicalSolution V u₀ u = PotentialParabolic.IsClassicalSolution V u₀ u := by rfl
/-- Explicit classical characterization of `IsHeatClassicalSolution`. -/
@[simp] theorem isHeatClassicalSolution_iff {n : ℕ} (V : BoundedPotential n) (u₀ : L2Space n)
    (u : ℝ → L2Space n) : IsHeatClassicalSolution V u₀ u ↔
      ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧ ContDiffOn ℝ 1 u (Set.Ioi 0) ∧
        ∃ uH2 : ℝ → H2Space n, ContinuousOn uH2 (Set.Ioi 0) ∧
          (∀ t > 0, SobolevGreen.w22ValueL2 (uH2 t) = u t) ∧
          ∀ t > 0, deriv u t - SobolevGreen.w22LaplacianL2 (uH2 t) +
            SobolevGreen.mulBoundedContL2 V (u t) = 0 := by
  exact PotentialParabolic.isClassicalSolution_iff V u₀ u
/-- Equivalence of `IsHeatClassicalSolution` with `PotentialParabolic.IsClassicalSolution`. -/
theorem isHeatClassicalSolution_iff_potentialParabolic {n : ℕ} {V : BoundedPotential n}
    {u₀ : L2Space n} {u : ℝ → L2Space n} :
    IsHeatClassicalSolution V u₀ u ↔ PotentialParabolic.IsClassicalSolution V u₀ u := by rfl
/-- Canonical classical `L²(ℝⁿ)` solution trajectory of `u_t - Δu + V(x) u = 0` for `V ≥ 0`. -/
def heatSolution {n : ℕ} (V : BoundedPotential n) (hV : ∀ x, 0 ≤ V x) (u₀ : L2Space n) :
    ℝ → L2Space n := PotentialParabolic.classicalSolution V hV u₀
/-- Unapplied definition of `heatSolution`. -/
theorem heatSolution_def {n : ℕ} (V : BoundedPotential n) (hV : ∀ x, 0 ≤ V x) (u₀ : L2Space n) :
    heatSolution V hV u₀ = PotentialParabolic.classicalSolution V hV u₀ := by rfl
/-- Existence: `heatSolution V hV u₀` satisfies `IsHeatClassicalSolution V u₀`. -/
theorem isHeatClassicalSolution_heatSolution {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 ≤ V x)
    (u₀ : L2Space n) : IsHeatClassicalSolution V u₀ (heatSolution V hV u₀) := by
  exact PotentialParabolic.isClassicalSolution_classicalSolution hV u₀
/-- Initial value `heatSolution V hV u₀ 0 = u₀`. -/
@[simp] theorem heatSolution_zero {n : ℕ} (V : BoundedPotential n) (hV : ∀ x, 0 ≤ V x)
    (u₀ : L2Space n) : heatSolution V hV u₀ 0 = u₀ :=
  ((isHeatClassicalSolution_iff V u₀ _).mp (isHeatClassicalSolution_heatSolution hV u₀)).2.1
/-- Uniqueness on `[0, ∞)` for classical solutions of `u_t - Δu + V(x) u = 0` when `0 ≤ V`. -/
theorem IsHeatClassicalSolution.eq_on_Ici {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 ≤ V x)
    {u₀ : L2Space n} {u v : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u)
    (hv : IsHeatClassicalSolution V u₀ v) : Set.EqOn u v (Set.Ici 0) := by
  exact PotentialParabolic.eqOn_of_isClassicalSolution hV hu hv

/-- Embedded `L²(ℝⁿ)` velocity trajectory for plate trajectories `u : ℝ → H²(ℝⁿ)`. -/
def plateVelocity {n : ℕ} (u : ℝ → H2Space n) (t : ℝ) : L2Space n :=
  derivWithin (fun s ↦ SobolevGreen.w22ValueL2 (u s)) (Set.Ici 0) t
/-- Unapplied definition of `plateVelocity`. -/
theorem plateVelocity_def {n : ℕ} (u : ℝ → H2Space n) (t : ℝ) :
    plateVelocity u t = derivWithin (fun s ↦ SobolevGreen.w22ValueL2 (u s)) (Set.Ici 0) t := by rfl
/-- `plateVelocity` coincides with `SecondOrderEvolution.velocity` along `toWkpCLE.symm`. -/
@[simp] theorem plateVelocity_eq_secondOrder {n : ℕ} (u : ℝ → H2Space n) (t : ℝ) :
    plateVelocity u t = SecondOrderEvolution.velocity SobolevGreen.h2ValueL2
      (fun s ↦ (TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm (u s)) t := by
  rw [plateVelocity_def, SecondOrderEvolution.velocity_def]; congr 1; ext s
  rw [TauCeti.LaplacianH2Space.toWkpCLE_symm_apply, SobolevGreen.h2ValueL2_apply]

/-- Variational weak solution predicate for `u_tt + Δ²u + V(x) u = 0` on `[0, ∞) × ℝⁿ`. -/
def IsPlateWeakSolution {n : ℕ} (V : BoundedPotential n) (u₀ : H2Space n) (u₁ : L2Space n)
    (u : ℝ → H2Space n) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
    ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
      (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w22ValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
      ∀ (φ : H2Space n) (t : ℝ), 0 ≤ t →
        ⟪u_t t, SobolevGreen.w22ValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w22ValueL2 φ⟫_ℝ +
          ∫ s in (0 : ℝ)..t, (⟪SobolevGreen.w22LaplacianL2 (u s), SobolevGreen.w22LaplacianL2 φ⟫_ℝ +
            ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 (u s)),
              SobolevGreen.w22ValueL2 φ⟫_ℝ) = 0
/-- Explicit variational characterization of `IsPlateWeakSolution`. -/
theorem isPlateWeakSolution_iff {n : ℕ} {V : BoundedPotential n} {u₀ : H2Space n}
    {u₁ : L2Space n} {u : ℝ → H2Space n} :
    IsPlateWeakSolution V u₀ u₁ u ↔ ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
      ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w22ValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
        ∀ (φ : H2Space n) (t : ℝ), 0 ≤ t →
          ⟪u_t t, SobolevGreen.w22ValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w22ValueL2 φ⟫_ℝ +
            ∫ s in (0 : ℝ)..t,
              (⟪SobolevGreen.w22LaplacianL2 (u s), SobolevGreen.w22LaplacianL2 φ⟫_ℝ +
                ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 (u s)),
                  SobolevGreen.w22ValueL2 φ⟫_ℝ) = 0 := by rfl
/-- Unapplied definition of `IsPlateWeakSolution`. -/
theorem isPlateWeakSolution_def {n : ℕ} (V : BoundedPotential n) (u₀ : H2Space n)
    (u₁ : L2Space n) (u : ℝ → H2Space n) :
    IsPlateWeakSolution V u₀ u₁ u = (ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
      ∃ u_t : ℝ → L2Space n, ContinuousOn u_t (Set.Ici 0) ∧ u_t 0 = u₁ ∧
        (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w22ValueL2 (u s)) (u_t t) (Set.Ici 0) t) ∧
        ∀ (φ : H2Space n) (t : ℝ), 0 ≤ t →
          ⟪u_t t, SobolevGreen.w22ValueL2 φ⟫_ℝ - ⟪u₁, SobolevGreen.w22ValueL2 φ⟫_ℝ +
            ∫ s in (0 : ℝ)..t,
              (⟪SobolevGreen.w22LaplacianL2 (u s), SobolevGreen.w22LaplacianL2 φ⟫_ℝ +
                ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 (u s)),
                  SobolevGreen.w22ValueL2 φ⟫_ℝ) = 0) := propext isPlateWeakSolution_iff
/-- Equivalence between `IsPlateWeakSolution` on `H²(ℝⁿ)` and `SecondOrderEvolution.IsWeakSolution`
on `LaplacianH2Space (Space n)` along `toWkpCLE.symm`. -/
theorem isPlateWeakSolution_iff_secondOrder {n : ℕ} {V : BoundedPotential n} {u₀ : H2Space n}
    {u₁ : L2Space n} {u : ℝ → H2Space n} :
    IsPlateWeakSolution V u₀ u₁ u ↔
      SecondOrderEvolution.IsWeakSolution SobolevGreen.h2ValueL2 (wavePerturbation V) 0
        ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm u₀) u₁
        (fun t ↦ (TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm (u t)) := by
  set e := TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)
  have hval (w : H2Space n) : SobolevGreen.h2ValueL2 (e.symm w) = SobolevGreen.w22ValueL2 w := by
    rw [TauCeti.LaplacianH2Space.toWkpCLE_symm_apply, SobolevGreen.h2ValueL2_apply]
  have hlap (w : H2Space n) :
      SobolevGreen.h2LaplacianL2 (e.symm w) = SobolevGreen.w22LaplacianL2 w := by
    rw [TauCeti.LaplacianH2Space.toWkpCLE_symm_apply, SobolevGreen.h2LaplacianL2_apply]
  have hcont : ContinuousOn u (Set.Ici 0) ↔ ContinuousOn (fun t ↦ e.symm (u t)) (Set.Ici 0) :=
    ⟨fun h ↦ e.symm.continuous.comp_continuousOn h, fun h ↦ by
      simpa only [Function.comp_def, e.apply_symm_apply] using e.continuous.comp_continuousOn h⟩
  rw [isPlateWeakSolution_iff, SecondOrderEvolution.isWeakSolution_iff, hcont,
    e.symm.injective.eq_iff]
  simp only [hval, hlap, stiffnessForm_h2_wavePerturbation, zero_apply, inner_zero_left, add_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun u_t ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h ψ t ht
    have hvψ : SobolevGreen.w22ValueL2 (e ψ) = SobolevGreen.h2ValueL2 ψ := by
      rw [← hval, e.symm_apply_apply]
    have hlψ : SobolevGreen.w22LaplacianL2 (e ψ) = SobolevGreen.h2LaplacianL2 ψ := by
      rw [← hlap, e.symm_apply_apply]
    have hψ := h (e ψ) t ht; rwa [hvψ, hlψ] at hψ
  · intro h φ t ht
    have hφ := h (e.symm φ) t ht; rwa [hval, hlap] at hφ

/-- Surjectivity of `SobolevGreen.shiftedBiharmonicPMap` on `Space n` for `n ≥ 1`. -/
theorem surjective_shiftedBiharmonic_space {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (SobolevGreen.shiftedBiharmonicPMap (E := Space n)) := by
  have : Nontrivial (Space n) := nontrivial_space hn
  exact SobolevGreen.surjective_shiftedBiharmonicPMap
/-- Canonical global weak solution trajectory of `u_tt + Δ²u + V(x) u = 0` on `[0, ∞)` for `n ≥ 1`.
-/
def plateSolution {n : ℕ} (hn : 1 ≤ n) (V : BoundedPotential n) (u₀ : H2Space n)
    (u₁ : L2Space n) (t : ℝ) : H2Space n :=
  TauCeti.LaplacianH2Space.toWkpCLE
    (SecondOrderEvolution.weakSolution SobolevGreen.h2ValueL2 SobolevGreen.shiftedBiharmonicPMap
      (wavePerturbation V) 0 SobolevGreen.injective_h2ValueL2
      SobolevGreen.inner_shiftedBiharmonicPMap (surjective_shiftedBiharmonic_space hn)
      ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm u₀) u₁ t)
/-- Unapplied definition of `plateSolution`. -/
theorem plateSolution_def {n : ℕ} (hn : 1 ≤ n) (V : BoundedPotential n) (u₀ : H2Space n)
    (u₁ : L2Space n) (t : ℝ) :
    plateSolution hn V u₀ u₁ t = TauCeti.LaplacianH2Space.toWkpCLE
      (SecondOrderEvolution.weakSolution SobolevGreen.h2ValueL2 SobolevGreen.shiftedBiharmonicPMap
        (wavePerturbation V) 0 SobolevGreen.injective_h2ValueL2
        SobolevGreen.inner_shiftedBiharmonicPMap (surjective_shiftedBiharmonic_space hn)
        ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm u₀) u₁ t) := by rfl
/-- Initial value `plateSolution hn V u₀ u₁ 0 = u₀`. -/
@[simp] theorem plateSolution_zero {n : ℕ} (hn : 1 ≤ n) (V : BoundedPotential n) (u₀ : H2Space n)
    (u₁ : L2Space n) : plateSolution hn V u₀ u₁ 0 = u₀ := by
  rw [plateSolution_def, SecondOrderEvolution.weakSolution_zero,
    ContinuousLinearEquiv.apply_symm_apply]
/-- Existence: `plateSolution hn V u₀ u₁` satisfies `IsPlateWeakSolution V u₀ u₁`. -/
theorem isPlateWeakSolution_plateSolution {n : ℕ} (hn : 1 ≤ n) (V : BoundedPotential n)
    (u₀ : H2Space n) (u₁ : L2Space n) :
    IsPlateWeakSolution V u₀ u₁ (plateSolution hn V u₀ u₁) := by
  rw [isPlateWeakSolution_iff_secondOrder]
  simpa only [plateSolution_def, ContinuousLinearEquiv.symm_apply_apply] using
    SecondOrderEvolution.isWeakSolution_weakSolution SobolevGreen.h2ValueL2
      SobolevGreen.shiftedBiharmonicPMap (wavePerturbation V) 0 SobolevGreen.injective_h2ValueL2
      SobolevGreen.inner_shiftedBiharmonicPMap (surjective_shiftedBiharmonic_space hn)
      ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm u₀) u₁
/-- Uniqueness on `[0, ∞)` for weak solutions of the potential plate equation when `n ≥ 1`. -/
theorem IsPlateWeakSolution.eq_on_Ici {n : ℕ} (hn : 1 ≤ n) {V : BoundedPotential n}
    {u₀ : H2Space n} {u₁ : L2Space n} {u v : ℝ → H2Space n}
    (hu : IsPlateWeakSolution V u₀ u₁ u) (hv : IsPlateWeakSolution V u₀ u₁ v) :
    Set.EqOn u v (Set.Ici 0) := fun _ ht ↦
  (TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm.injective <|
    SecondOrderEvolution.IsWeakSolution.unique (L₁ := SobolevGreen.shiftedBiharmonicPMap)
      SobolevGreen.injective_h2ValueL2 SobolevGreen.inner_shiftedBiharmonicPMap
      (surjective_shiftedBiharmonic_space hn)
      (isPlateWeakSolution_iff_secondOrder.mp hu) (isPlateWeakSolution_iff_secondOrder.mp hv) ht

/-! ### 5. Continuous Linearity of Initial-Velocity Damped-Wave Solution Map -/

/-- Continuous real-linear map `u₁ ↦ dampedWaveSolution V 0 u₁ t` from `L²(ℝⁿ)` into `H¹(ℝⁿ)`. -/
def dampedWaveFromVelocityCLM {n : ℕ} (V : BoundedPotential n) (t : ℝ) :
    L2Space n →L[ℝ] H1Space n :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (H1Space n) (L2Space n)
  let S := SecondOrderEvolution.evolutionSemigroup SobolevGreen.w1pValueL2
    SobolevGreen.shiftedNegLaplacianPMap (wavePerturbation V)
    ((1 : ℝ) • ContinuousLinearMap.id ℝ (L2Space n))
    SobolevGreen.injective_w1pValueL2 SobolevGreen.inner_shiftedNegLaplacianPMap
    SobolevGreen.surjective_shiftedNegLaplacianPMap
  ((ContinuousLinearMap.fst ℝ (H1Space n) (L2Space n)).comp e.toContinuousLinearMap).comp
    ((S.realOperator t).comp
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (H1Space n) (L2Space n))))
/-- Unapplied definition of `dampedWaveFromVelocityCLM`. -/
theorem dampedWaveFromVelocityCLM_def {n : ℕ} (V : BoundedPotential n) (t : ℝ) :
    dampedWaveFromVelocityCLM V t =
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (H1Space n) (L2Space n)
      let S := SecondOrderEvolution.evolutionSemigroup SobolevGreen.w1pValueL2
        SobolevGreen.shiftedNegLaplacianPMap (wavePerturbation V)
        ((1 : ℝ) • ContinuousLinearMap.id ℝ (L2Space n))
        SobolevGreen.injective_w1pValueL2 SobolevGreen.inner_shiftedNegLaplacianPMap
        SobolevGreen.surjective_shiftedNegLaplacianPMap
      ((ContinuousLinearMap.fst ℝ (H1Space n) (L2Space n)).comp e.toContinuousLinearMap).comp
        ((S.realOperator t).comp
          (e.symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inr ℝ (H1Space n) (L2Space n)))) := by rfl
/-- Applying `dampedWaveFromVelocityCLM V t` to `u₁` yields `dampedWaveSolution V 0 u₁ t`. -/
@[simp] theorem dampedWaveFromVelocityCLM_apply {n : ℕ} (V : BoundedPotential n) (t : ℝ)
    (u₁ : L2Space n) :
    dampedWaveFromVelocityCLM V t u₁ = dampedWaveSolution V 0 u₁ t := by
  rw [dampedWaveFromVelocityCLM_def, dampedWaveSolution_def, SecondOrderEvolution.weakSolution_def]
  rfl

end Papers.arxiv_2211_03389

end
