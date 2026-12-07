module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.Basic
public import PaperLib.Analysis.FunctionalSpaces.BesselLift
public import PaperLib.Analysis.FunctionalSpaces.DifferenceBesov.Basic
public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Papers.arxiv_2204_04436.PolynomialProjectionRates
public import Papers.arxiv_2204_04436.SobolevH2Basis
public import Papers.arxiv_2204_04436.WeightedLeastSquaresDefs
public import TauCeti.Analysis.BoundedVariation.TotalVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Besov Embeddings, the Quadratic B-Spline Cutout `B₂^cut`, and Parseval Identities

This module formalizes Remark 4.4, the quadratic B-spline cutout
test function `B₂^cut` (`\eqref{eq:B2cut}`), its `H²(0, 1)` eigenbasis coefficient decay, and the
Parseval `L₂` error and error-splitting identities from Felix Bartel, *Error Guarantees for Least
Squares Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v3`, Subsections
4.2 and 4.3), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.MemFracSobolevH1`, `Papers.arxiv_2204_04436.MemFracSobolevH2`:
  fractional Sobolev regularity defined by eigenbasis coefficient decay `O((k + 1)^{-s})`.
* `Papers.arxiv_2204_04436.triebelBesovToSobolevCLM`,
  `Papers.arxiv_2204_04436.memSobolev_half_sub_of_memBesov`: Triebel Besov–Sobolev chain
  `B^{s+1}_{1,∞}(ℝ) ↪ B^{s+1-ε}_{1,1}(ℝ) ↪ B^{s+1/2-ε}_{2,1}(ℝ) ↪ H^{s+1/2-ε}(ℝ)`.
* `Papers.arxiv_2204_04436.bvUnitExt`,
  `Papers.arxiv_2204_04436.memAmbientPairBesov_bvUnitExt_of_memXSDeriv`,
  `Papers.arxiv_2204_04436.eLpNorm_fwdDiff_sq_bvUnitExt_le`: concrete first- and second-order
  `L₁` difference-quotient Besov bounds for `f^{(s)} ∈ BV([0, 1])`.
* `Papers.arxiv_2204_04436.sobolevH2OfMemXSDeriv`,
  `Papers.arxiv_2204_04436.memXS_two_mem_sobolevH2`,
  `Papers.arxiv_2204_04436.sobolevH2_memFracSobolevH2_two`: embeddings `X^2([0, 1]) ⊆ H²(0, 1)`
  and `H²(0, 1) ⊆ H²_{\mathrm{frac}}`.
* `Papers.arxiv_2204_04436.b2Cut`, `Papers.arxiv_2204_04436.b2Cut_eq_zBasis`,
  `Papers.arxiv_2204_04436.b2Cut_memXS_two`, `Papers.arxiv_2204_04436.b2Cut_not_memXS_three`,
  `Papers.arxiv_2204_04436.b2CutSobolev`, `Papers.arxiv_2204_04436.b2Cut_max_sub_min`,
  `Papers.arxiv_2204_04436.b2Cut_etaH2_coeff_decay`: exact B-spline identification, oscillation
  `5 / 8`, `X² \ X³` regularity, and `O(k^{-3})` (`≤ C k^{-5/2+ε}`) `H²` coefficient decay.
* `Papers.arxiv_2204_04436.parseval_L2_approx_error`,
  `Papers.arxiv_2204_04436.parseval_weightedLSApproxLp_error`,
  `Papers.arxiv_2204_04436.l2_split_error_two`: finite-dimensional Parseval `L₂` identities.

## Source correspondence

* `paper_expand.tex`: Remark `\ref{crazyfunctionspaces}`
  (lines 790–810) and Subsection 4.3 (`\eqref{eq:B2cut}`, Parseval identities, lines 864–908).

## Formalization Notes

* Line 793 & line 798 (`arXiv:2204.04436v3`, Remark `\ref{crazyfunctionspaces}`): the paper writes
  `B^s_{1,\infty}` with `Δ_h^2 f^{(s-1)}` (which has modulus `O(|h|)` at `s = 1` for `f ∈ X^0`),
  whereas `B^{s+1}_{1,\infty}` uses `Δ_h^2 f^{(s)}`; and line 798 prints "the finite difference
  `Δ_h^2 f` is of bounded variation" where `f^{(s)} ∈ BV` yields `‖Δ_h^2 f^{(s)}‖_{L₁} = O(|h|)`.
* Line 877 (`arXiv:2204.04436v3`, Subsection 4.3): the paper states `B₂^cut ∈ X³`, whereas
  `(B₂^cut)''` has a jump discontinuity from `-2` to `1` at `x = 1 / 2`, so `B₂^cut ∈ X² \ X³`
  (`b2Cut_memXS_two`, `b2Cut_not_memXS_three`).
* Line 878 (`arXiv:2204.04436v3`, Subsection 4.3): the coefficient bound omits `|·|` around
  `⟪f, η_k⟫_{L₂}` and holds for `k ≥ 1` (and indeed at rate `O(k^{-3})`).
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped BesselPotentialSpace ENNReal InnerProductSpace Real SchwartzMap TemperedDistribution

local instance instFactOneLeOneENNRealSpline : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
local instance instFactOneLeTwoENNRealSpline : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance instFactOneLeTopENNRealSpline : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩

private instance instIsFiniteMeasureUnitSpline : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]; exact isFiniteMeasure_restrict.mpr (by simp)

private lemma ae_mem_Icc_unitSpline : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact Set.Ioo_subset_Icc_self hx

private lemma l2_inner_eq_intervalIntegralSpline (u v : Lp ℝ 2 unitIntervalMeasure) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  let uf : ℝ → ℝ := fun x ↦ (u : ℝ → ℝ) x
  let vf : ℝ → ℝ := fun x ↦ (v : ℝ → ℝ) x
  change (∫ x, ⟪uf x, vf x⟫_ℝ ∂unitIntervalMeasure) = ∫ x in (0 : ℝ)..1, uf x * vf x
  rw [unitIntervalMeasure_def, setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_congr_ae
    (Filter.Eventually.of_forall fun x _ ↦ by simp [mul_comm])

private lemma intervalIntegral_congr_ae_unitSpline {f g : ℝ → ℝ}
    (h : f =ᵐ[unitIntervalMeasure] g) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by rwa [← unitIntervalMeasure_def]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h1, volume.ae_ne 1]
    with x hx hne hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact hx ⟨ha.trans_lt hmem.1, lt_of_le_of_ne (hmem.2.trans hb) hne⟩

/-! ### Remark 4.4: Fractional Sobolev Decay, Besov Embeddings, and `X^2 ⊆ H²` -/

/-- Fractional Sobolev regularity of order `s` with respect to the `H¹(0, 1)` eigenbasis:
`∃ C ≥ 0, ∀ k, |⟪etaH1Lp k, f⟫| ≤ C * (k + 1) ^ (-s)`. -/
def MemFracSobolevH1 (s : ℝ) (f : Lp ℝ 2 unitIntervalMeasure) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH1Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s)

theorem memFracSobolevH1_def (s : ℝ) :
    MemFracSobolevH1 s =
      fun f ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH1Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s) := by
  change (fun f ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH1Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s)) = _
  rfl

@[simp]
theorem memFracSobolevH1_iff (s : ℝ) (f : Lp ℝ 2 unitIntervalMeasure) :
    MemFracSobolevH1 s f ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH1Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s) := by
  change (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH1Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s)) ↔ _; rfl

/-- Fractional Sobolev regularity of order `s` with respect to the `H²(0, 1)` eigenbasis:
`∃ C ≥ 0, ∀ k, |⟪etaH2Lp k, f⟫| ≤ C * (k + 1) ^ (-s)`. -/
def MemFracSobolevH2 (s : ℝ) (f : Lp ℝ 2 unitIntervalMeasure) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH2Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s)

theorem memFracSobolevH2_def (s : ℝ) :
    MemFracSobolevH2 s =
      fun f ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH2Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s) := by
  change (fun f ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH2Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s)) = _
  rfl

@[simp]
theorem memFracSobolevH2_iff (s : ℝ) (f : Lp ℝ 2 unitIntervalMeasure) :
    MemFracSobolevH2 s f ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH2Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s) := by
  change (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |⟪etaH2Lp k, f⟫_ℝ| ≤ C * ((k : ℝ) + 1) ^ (-s)) ↔ _; rfl

theorem MemFracSobolevH2.mono {s₁ s₂ : ℝ} {f : Lp ℝ 2 unitIntervalMeasure}
    (hs : s₁ ≤ s₂) (hf : MemFracSobolevH2 s₂ f) : MemFracSobolevH2 s₁ f := by
  rcases hf with ⟨C, hC, hbd⟩
  exact ⟨C, hC, fun k ↦ (hbd k).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)) hC)⟩

theorem MemFracSobolevH2.abs_inner_le_rpow {s : ℝ} {f : Lp ℝ 2 unitIntervalMeasure}
    (hs : 0 ≤ s) (hf : MemFracSobolevH2 s f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → |⟪etaH2Lp k, f⟫_ℝ| ≤ C * (k : ℝ) ^ (-s) := by
  rcases hf with ⟨C, hC, hbd⟩
  exact ⟨C, hC, fun k hk ↦ (hbd k).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk) (by linarith) (by linarith)) hC)⟩

/-- Triebel's Besov–Sobolev embedding chain on `ℝ`:
`B^{s+1}_{1,∞} →L[ℂ] B^{s+1-ε}_{1,1} →L[ℂ] B^{s+1/2-ε}_{2,1} →L[ℂ] H^{s+1/2-ε}` for `ε > 0`. -/
noncomputable def triebelBesovToSobolevCLM (φ : ContDiffBump (0 : ℝ)) (s : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    TauCeti.BesovSpace ℂ φ (s + 1) 1 ∞ →L[ℂ] H^{s + 1 / 2 - ε}(ℝ, ℂ) :=
  let hcopy : (s + 1 - ε) - Module.finrank ℝ ℝ * ((1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) =
      s + 1 / 2 - ε := by
    simp [Module.finrank_self]; ring
  let s1 := TauCeti.BesovSpace.inclusionOfLT ℂ φ 1 ∞ 1 (by linarith : s + 1 - ε < s + 1)
  let s2 := TauCeti.BesovSpace.inclusionOfExponentLE ℂ φ 1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let s3 :=
    (TauCeti.BesovSpace.copyEquiv ℂ φ 2 1 hcopy).toContinuousLinearEquiv.toContinuousLinearMap
  let s4 := TauCeti.BesovSpace.inclusion ℂ φ 2 le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let s5 := (TauCeti.BesovSpace.equivBesselPotentialSpace ℂ φ
    (s + 1 / 2 - ε)).toContinuousLinearMap
  s5.comp (s4.comp (s3.comp (s2.comp s1)))

@[simp]
theorem toDistr_triebelBesovToSobolevCLM (φ : ContDiffBump (0 : ℝ)) (s : ℝ) {ε : ℝ}
    (hε : 0 < ε) (u : TauCeti.BesovSpace ℂ φ (s + 1) 1 ∞) :
    (triebelBesovToSobolevCLM φ s hε u).toDistr = u.toDistr := by
  dsimp only [triebelBesovToSobolevCLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    TauCeti.BesovSpace.toDistr_equivBesselPotentialSpace, TauCeti.BesovSpace.toDistr_inclusion,
    TauCeti.BesovSpace.toDistr_copyEquiv, TauCeti.BesovSpace.toDistr_inclusionOfExponentLE,
    TauCeti.BesovSpace.toDistr_inclusionOfLT]

theorem triebelBesovToSobolevCLM_injective (φ : ContDiffBump (0 : ℝ)) (s : ℝ) {ε : ℝ}
    (hε : 0 < ε) : Function.Injective (triebelBesovToSobolevCLM φ s hε) := by
  intro u v huv
  apply TauCeti.BesovSpace.toDistrCLM_injective (F := ℂ) (φ := φ) (s := s + 1) (p := 1) (q := ∞)
  rw [TauCeti.BesovSpace.toDistrCLM_apply, TauCeti.BesovSpace.toDistrCLM_apply]
  have hd := congrArg BesselPotentialSpace.toDistr huv
  rwa [toDistr_triebelBesovToSobolevCLM, toDistr_triebelBesovToSobolevCLM] at hd

/-- Distribution-level form of `triebelBesovToSobolevCLM`:
`u.MemBesov φ (s + 1) 1 ∞ → u.MemSobolev (s + 1 / 2 - ε) 2` for `ε > 0`. -/
theorem memSobolev_half_sub_of_memBesov (φ : ContDiffBump (0 : ℝ)) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : 𝓢'(ℝ, ℂ)} (hu : u.MemBesov φ (s + 1) 1 ∞) :
    u.MemSobolev (s + 1 / 2 - ε) 2 := by
  have hsobolev := (triebelBesovToSobolevCLM φ s hε hu.toBesovSpace).memSobolev_toDistr
  rwa [toDistr_triebelBesovToSobolevCLM, hu.toDistr_toBesovSpace] at hsobolev

/-- Constant extension outside `[0, 1]` of a function `g : ℝ → ℝ`. -/
noncomputable def bvUnitExt (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (Set.projIcc (0 : ℝ) 1 zero_le_one x)

theorem bvUnitExt_def (g : ℝ → ℝ) :
    bvUnitExt g = fun x ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
  change (fun x ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one x)) = _; rfl

@[simp]
theorem bvUnitExt_apply (g : ℝ → ℝ) (x : ℝ) :
    bvUnitExt g x = g (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
  change g (Set.projIcc (0 : ℝ) 1 zero_le_one x) = _; rfl

theorem bvUnitExt_eqOn (g : ℝ → ℝ) : Set.EqOn (bvUnitExt g) g (Set.Icc (0 : ℝ) 1) :=
  fun _ hx ↦ by rw [bvUnitExt_apply, Set.projIcc_of_mem zero_le_one hx]

theorem boundedVariationOn_bvUnitExt {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc (0 : ℝ) 1)) :
    BoundedVariationOn (bvUnitExt g) Set.univ := by
  let φ : ℝ → ℝ := fun x ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  change BoundedVariationOn (g ∘ φ) Set.univ
  exact ne_top_of_le_ne_top hg <| eVariationOn.comp_le_of_monotoneOn g φ
    (Monotone.monotoneOn (fun _ _ hab ↦ Subtype.coe_le_coe.mpr
      (monotone_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one) hab)) _)
    fun x _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x).prop

/-- Concrete first-order difference-quotient Besov embedding for `f^{(s)} ∈ BV([0, 1])`:
`bvUnitExt g ∈ B^{1,∞}_1((0, 1); ℝ)` with `‖Δ_h (bvUnitExt g)‖_{L₁} ≤ |h| TV(bvUnitExt g)`. -/
theorem memAmbientPairBesov_bvUnitExt_of_memXSDeriv {s : ℕ} {f g : ℝ → ℝ}
    (h : MemXSDeriv s f g) :
    MeasureTheory.MemAmbientPairBesov 1 1 (Set.Ioo (0 : ℝ) 1) Set.univ volume (bvUnitExt g) ∧
      ∀ ξ : ℝ, eLpNorm (MeasureTheory.fwdDiff ξ (bvUnitExt g)) 1 volume ≤
        ENNReal.ofReal |ξ| * TauCeti.totalVariationOn volume ⊤ (bvUnitExt g) := by
  have hbv := boundedVariationOn_bvUnitExt h.boundedVariationOn_deriv
  have hloc := hbv.memLp_top.locallyIntegrable (μ := volume) le_top
  have hsm := hbv.stronglyMeasurable
  have hbound : ∀ ξ : ℝ, eLpNorm (MeasureTheory.fwdDiff ξ (bvUnitExt g)) 1 volume ≤
      ENNReal.ofReal |ξ| * TauCeti.totalVariationOn volume ⊤ (bvUnitExt g) := fun ξ ↦ by
    have hfm : AEStronglyMeasurable (MeasureTheory.fwdDiff ξ (bvUnitExt g)) volume := by
      rw [MeasureTheory.fwdDiff_def]
      exact ((hsm.comp_measurable (measurable_id.add_const ξ)).sub hsm).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hfm]
    simp_rw [MeasureTheory.fwdDiff_apply, ← Real.eNorm_eq_ofReal_abs]
    exact TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn hloc ξ
  refine ⟨⟨hbv.memLp, ?_⟩, hbound⟩
  rw [MeasureTheory.ambientPairBesovESeminorm_def]
  refine (sSup_le ?_).trans_lt (hbv.totalVariationOn_lt_top ⊤)
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [MeasureTheory.ambientBesovDiffQuotient_apply, Real.norm_eq_abs]
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ.1
  have hm := (eLpNorm_mono_measure (MeasureTheory.fwdDiff ξ (bvUnitExt g))
    (Measure.restrict_le_self (μ := volume) (s := Set.Ioo (0 : ℝ) 1))).trans (hbound ξ)
  calc ENNReal.ofReal (|ξ| ^ (-1 : ℝ)) *
        eLpNorm (MeasureTheory.fwdDiff ξ (bvUnitExt g)) 1 (volume.restrict (Set.Ioo (0 : ℝ) 1))
      ≤ ENNReal.ofReal (|ξ| ^ (-1 : ℝ)) *
          (ENNReal.ofReal |ξ| * TauCeti.totalVariationOn volume ⊤ (bvUnitExt g)) :=
        mul_le_mul_of_nonneg_left hm zero_le
    _ = (ENNReal.ofReal (|ξ| ^ (-1 : ℝ)) * ENNReal.ofReal |ξ|) *
          TauCeti.totalVariationOn volume ⊤ (bvUnitExt g) := by ring
    _ = TauCeti.totalVariationOn volume ⊤ (bvUnitExt g) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hξ_pos.le _), Real.rpow_neg_one,
          inv_mul_cancel₀ hξ_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Concrete second-difference `L₁` Besov bound on `f^{(s)} ∈ BV([0, 1])` (Remark 4.4):
`‖Δ_h^2 (bvUnitExt g)‖_{L₁} ≤ 2 |h| TV(bvUnitExt g)`. -/
theorem eLpNorm_fwdDiff_sq_bvUnitExt_le {s : ℕ} {f g : ℝ → ℝ} (h : MemXSDeriv s f g) (ξ : ℝ) :
    eLpNorm (MeasureTheory.fwdDiff ξ (MeasureTheory.fwdDiff ξ (bvUnitExt g))) 1 volume ≤
        2 * ENNReal.ofReal |ξ| * TauCeti.totalVariationOn volume ⊤ (bvUnitExt g) ∧
      (ξ ≠ 0 →
        (eLpNorm (MeasureTheory.fwdDiff ξ (MeasureTheory.fwdDiff ξ (bvUnitExt g))) 1
          (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal / |ξ| ≤
          2 * (TauCeti.totalVariationOn volume ⊤ (bvUnitExt g)).toReal) := by
  have hbv := boundedVariationOn_bvUnitExt h.boundedVariationOn_deriv
  have hfd1_sm : StronglyMeasurable (MeasureTheory.fwdDiff ξ (bvUnitExt g)) := by
    rw [MeasureTheory.fwdDiff_def]
    exact (hbv.stronglyMeasurable.comp_measurable (measurable_id.add_const ξ)).sub
      hbv.stronglyMeasurable
  have hshift :
      eLpNorm (fun x ↦ MeasureTheory.fwdDiff ξ (bvUnitExt g) (x + ξ)) 1 volume =
        eLpNorm (MeasureTheory.fwdDiff ξ (bvUnitExt g)) 1 volume :=
    eLpNorm_comp_measurePreserving (p := 1) hfd1_sm.aestronglyMeasurable
      (measurePreserving_add_right volume ξ)
  have heq : MeasureTheory.fwdDiff ξ (MeasureTheory.fwdDiff ξ (bvUnitExt g)) =
      (fun x ↦ MeasureTheory.fwdDiff ξ (bvUnitExt g) (x + ξ)) -
        MeasureTheory.fwdDiff ξ (bvUnitExt g) := by ext x; simp [MeasureTheory.fwdDiff_apply]
  have htri : eLpNorm (MeasureTheory.fwdDiff ξ (MeasureTheory.fwdDiff ξ (bvUnitExt g))) 1 volume ≤
      2 * ENNReal.ofReal |ξ| * TauCeti.totalVariationOn volume ⊤ (bvUnitExt g) := by
    rw [heq]
    calc eLpNorm ((fun x ↦ MeasureTheory.fwdDiff ξ (bvUnitExt g) (x + ξ)) -
          MeasureTheory.fwdDiff ξ (bvUnitExt g)) 1 volume
        ≤ eLpNorm (fun x ↦ MeasureTheory.fwdDiff ξ (bvUnitExt g) (x + ξ)) 1 volume +
            eLpNorm (MeasureTheory.fwdDiff ξ (bvUnitExt g)) 1 volume := eLpNorm_sub_le le_rfl
      _ = 2 * eLpNorm (MeasureTheory.fwdDiff ξ (bvUnitExt g)) 1 volume := by rw [hshift, two_mul]
      _ ≤ 2 * (ENNReal.ofReal |ξ| * TauCeti.totalVariationOn volume ⊤ (bvUnitExt g)) :=
          mul_le_mul_of_nonneg_left ((memAmbientPairBesov_bvUnitExt_of_memXSDeriv h).2 ξ) zero_le
      _ = 2 * ENNReal.ofReal |ξ| * TauCeti.totalVariationOn volume ⊤ (bvUnitExt g) := by ring
  refine ⟨htri, fun hξ ↦ ?_⟩
  have hm := (eLpNorm_mono_measure (MeasureTheory.fwdDiff ξ (MeasureTheory.fwdDiff ξ (bvUnitExt g)))
    (Measure.restrict_le_self (μ := volume) (s := Set.Ioo (0 : ℝ) 1))).trans htri
  have hfin : 2 * ENNReal.ofReal |ξ| * TauCeti.totalVariationOn volume ⊤ (bvUnitExt g) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (hbv.totalVariationOn_lt_top ⊤).ne
  have htr := ENNReal.toReal_mono hfin hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg ξ),
    show (2 : ℝ≥0∞).toReal = 2 by simp] at htr
  exact (div_le_iff₀ (abs_pos.mpr hξ)).mpr (by linarith)

private lemma hasWeakLineDerivOn_memLp_of_intervalIntegral {f u w : ℝ → ℝ}
    (hw_int : IntervalIntegrable w volume 0 1)
    (hf_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 + ∫ x in (0 : ℝ)..t, w x)
    (hw_ae : Set.EqOn w u (Set.Icc (0 : ℝ) 1))
    (hf_mem : MemLp f 2 unitIntervalMeasure) (hu_mem : MemLp u 2 unitIntervalMeasure) :
    TauCeti.HasWeakLineDerivOn volume unitOpenInterval
      (hf_mem.toLp f : ℝ → ℝ) (hu_mem.toLp u : ℝ → ℝ) 1 := by
  have hw_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hw_int
  have hprim := (TauCeti.hasWeakLineDerivOn_const (f 0) (v := (1 : ℝ))).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hw_ioo)
  rw [show unitOpenInterval = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ from
    TopologicalSpace.Opens.ext unitOpenInterval_coe]
  have hf_ioo : (hf_mem.toLp f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f := by
    rw [← unitIntervalMeasure_def]; exact hf_mem.coeFn_toLp
  have hu_ioo : (hu_mem.toLp u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] u := by
    rw [← unitIntervalMeasure_def]; exact hu_mem.coeFn_toLp
  refine (hprim.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_ioo] with t ht hft
    rw [Pi.add_apply, hft, hf_eq t (Set.Ioo_subset_Icc_self ht)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_ioo] with t ht hut
    rw [Pi.add_apply, zero_add, hut, hw_ae (Set.Ioo_subset_Icc_self ht)]

/-- Canonical embedding of `X^2([0, 1])` into `SobolevH2Unit` (`H²(0, 1)`). -/
noncomputable def sobolevH2OfMemXSDeriv {f g : ℝ → ℝ} (h : MemXSDeriv 2 f g) : SobolevH2Unit :=
  let hu := (memXSDeriv_succ_iff 1 f g).mp h
  let u := Classical.choose hu
  have hu_spec := Classical.choose_spec hu
  let hw := (memXSDeriv_succ_iff 0 u g).mp hu_spec.2.2
  let w := Classical.choose hw
  have hw_spec := Classical.choose_spec hw
  let hw0 := (memXSDeriv_zero_iff w g).mp hw_spec.2.2
  have hf_mem := memLp_of_boundedVariationOn_Icc h.boundedVariationOn unitIntervalMeasure
    ae_mem_Icc_unitSpline
  have hu_mem := memLp_of_boundedVariationOn_Icc hu_spec.2.2.boundedVariationOn unitIntervalMeasure
    ae_mem_Icc_unitSpline
  have hg_mem := memLp_of_boundedVariationOn_Icc h.boundedVariationOn_deriv unitIntervalMeasure
    ae_mem_Icc_unitSpline
  sobolevH2Mk (hf_mem.toLp f) (hu_mem.toLp u) (hg_mem.toLp g)
    (hasWeakLineDerivOn_memLp_of_intervalIntegral hu_spec.1 hu_spec.2.1 (fun _ _ ↦ rfl)
      hf_mem hu_mem)
    (hasWeakLineDerivOn_memLp_of_intervalIntegral hw_spec.1 hw_spec.2.1 hw0.1 hu_mem hg_mem)

theorem sobolevH2ToL2_ofMemXSDeriv_ae {f g : ℝ → ℝ} (h : MemXSDeriv 2 f g) :
    (sobolevH2ToL2 (sobolevH2OfMemXSDeriv h) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  dsimp only [sobolevH2OfMemXSDeriv]; rw [sobolevH2ToL2_mk]; exact MemLp.coeFn_toLp _

theorem sobolevH2Deriv2L2_ofMemXSDeriv_ae {f g : ℝ → ℝ} (h : MemXSDeriv 2 f g) :
    (sobolevH2Deriv2L2 (sobolevH2OfMemXSDeriv h) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] g := by
  dsimp only [sobolevH2OfMemXSDeriv]; rw [sobolevH2Deriv2L2_mk]; exact MemLp.coeFn_toLp _

/-- Every real-valued function in `X^2([0, 1])` belongs to `H²(0, 1)`. -/
theorem memXS_two_mem_sobolevH2 {f : ℝ → ℝ} (hf : MemXS 2 f) :
    ∃ u : SobolevH2Unit, (sobolevH2ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  rw [memXS_iff] at hf; rcases hf with ⟨_, hg⟩
  exact ⟨sobolevH2OfMemXSDeriv hg, sobolevH2ToL2_ofMemXSDeriv_ae hg⟩

/-- Every `u ∈ H²(0, 1)` satisfies quadratic eigenbasis decay
`|⟪etaH2Lp k, u⟫| ≤ 4 ‖u‖ (k + 1)^{-2}`, hence lies in `MemFracSobolevH2 2`. -/
theorem sobolevH2_memFracSobolevH2_two (u : SobolevH2Unit) :
    MemFracSobolevH2 2 (sobolevH2ToL2 u) := by
  refine ⟨4 * ‖u‖, by positivity, fun k ↦ ?_⟩
  have hinner : ⟪etaH2Lp k, sobolevH2ToL2 u⟫_ℝ =
      Real.sqrt (σH2Sq k) * ⟪etaH2HilbertBasisSobolev k, u⟫_ℝ := by
    rw [etaH2HilbertBasisSobolev_apply, inner_smul_left, starRingEnd_apply, star_trivial,
      ← sobolevH2ToL2_etaH2Sobolev, ← sobolevH2GramOp_inner, sobolevH2GramOp_etaH2Sobolev,
      inner_smul_left, starRingEnd_apply, star_trivial,
      ← mul_assoc, Real.mul_self_sqrt (σH2Sq_pos k).le]
  have hcs : |⟪etaH2HilbertBasisSobolev k, u⟫_ℝ| ≤ ‖u‖ := by
    have h1 := abs_real_inner_le_norm (etaH2HilbertBasisSobolev k) u
    rwa [etaH2HilbertBasisSobolev.orthonormal.norm_eq_one k, one_mul] at h1
  have hsig : Real.sqrt (σH2Sq k) ≤ 4 * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
    rcases lt_or_ge k 2 with hk | hk2
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp [σH2Sq_apply]
      · simp [σH2Sq_apply]; norm_num
    · have htk_ge : (k : ℝ) + 1 ≤ tH2 k := by
        have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith [(tH2_mem_Ioo hk2).1, Real.pi_gt_three]
      have hsig_le : σH2Sq k ≤ ((k : ℝ) + 1) ^ (-4 : ℝ) := by
        rw [σH2Sq_of_two_le hk2, one_div, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_natCast]
        exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by positivity) htk_ge 4).trans
          (by linarith))
      have hrt : Real.sqrt (((k : ℝ) + 1) ^ (-4 : ℝ)) = ((k : ℝ) + 1) ^ (-2 : ℝ) := by
        rw [← Real.sqrt_sq (Real.rpow_nonneg (by positivity : 0 ≤ (k : ℝ) + 1) (-2)),
          ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith [Real.sqrt_le_sqrt hsig_le, Real.rpow_nonneg (by positivity : 0 ≤ (k : ℝ) + 1) (-2)]
  rw [hinner, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (σH2Sq k) * |⟪etaH2HilbertBasisSobolev k, u⟫_ℝ|
      ≤ Real.sqrt (σH2Sq k) * ‖u‖ := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ ≤ (4 * ((k : ℝ) + 1) ^ (-2 : ℝ)) * ‖u‖ := mul_le_mul_of_nonneg_right hsig (norm_nonneg u)
    _ = (4 * ‖u‖) * ((k : ℝ) + 1) ^ (-2 : ℝ) := by ring

theorem memXS_two_memFracSobolevH2_two {f : ℝ → ℝ} (hf : MemXS 2 f) :
    ∃ fLp : Lp ℝ 2 unitIntervalMeasure,
      (fLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f ∧ MemFracSobolevH2 2 fLp :=
  let ⟨u, hu⟩ := memXS_two_mem_sobolevH2 hf
  ⟨sobolevH2ToL2 u, hu, sobolevH2_memFracSobolevH2_two u⟩

/-! ### Subsection 4.3: Quadratic B-Spline Cutout `B₂^cut`, Decay, and Parseval Identities -/

/-- Test function `B₂^cut` (`\eqref{eq:B2cut}`): `-x² + 3/4` on `x ≤ 1/2` and
`x² / 2 - 3/2 * x + 9/8` on `1/2 < x`. -/
noncomputable def b2Cut (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then -x ^ 2 + 3 / 4 else x ^ 2 / 2 - 3 / 2 * x + 9 / 8

theorem b2Cut_def :
    b2Cut = fun x ↦ if x ≤ 1 / 2 then -x ^ 2 + 3 / 4 else x ^ 2 / 2 - 3 / 2 * x + 9 / 8 := by
  change (fun x ↦ if x ≤ 1 / 2 then -x ^ 2 + 3 / 4 else x ^ 2 / 2 - 3 / 2 * x + 9 / 8) = _
  rfl

@[simp]
theorem b2Cut_apply (x : ℝ) :
    b2Cut x = if x ≤ 1 / 2 then -x ^ 2 + 3 / 4 else x ^ 2 / 2 - 3 / 2 * x + 9 / 8 := by
  change (if x ≤ 1 / 2 then -x ^ 2 + 3 / 4 else x ^ 2 / 2 - 3 / 2 * x + 9 / 8) = _; rfl

theorem b2Cut_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : b2Cut x = -x ^ 2 + 3 / 4 := by
  rw [b2Cut_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem b2Cut_of_half_lt {x : ℝ} (hx : 1 / 2 < x) :
    b2Cut x = x ^ 2 / 2 - 3 / 2 * x + 9 / 8 := by
  rw [b2Cut_apply, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]

theorem b2Cut_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    b2Cut x = x ^ 2 / 2 - 3 / 2 * x + 9 / 8 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [b2Cut_of_le_half le_rfl]; norm_num
  · exact b2Cut_of_half_lt hlt

theorem b2Cut_zero : b2Cut 0 = 3 / 4 := by rw [b2Cut_of_le_half (by norm_num)]; norm_num
theorem b2Cut_half : b2Cut (1 / 2) = 1 / 2 := by rw [b2Cut_of_le_half le_rfl]; norm_num
theorem b2Cut_one : b2Cut 1 = 1 / 8 := by rw [b2Cut_of_half_lt (by norm_num)]; norm_num

/-- First derivative of `b2Cut`: `-2 * x` on `x ≤ 1/2` and `x - 3/2` on `1/2 < x`. -/
noncomputable def b2CutDeriv (x : ℝ) : ℝ := if x ≤ 1 / 2 then -2 * x else x - 3 / 2

theorem b2CutDeriv_def : b2CutDeriv = fun x ↦ if x ≤ 1 / 2 then -2 * x else x - 3 / 2 := by
  change (fun x ↦ if x ≤ 1 / 2 then -2 * x else x - 3 / 2) = _; rfl

@[simp]
theorem b2CutDeriv_apply (x : ℝ) : b2CutDeriv x = if x ≤ 1 / 2 then -2 * x else x - 3 / 2 := by
  change (if x ≤ 1 / 2 then -2 * x else x - 3 / 2) = _; rfl

theorem b2CutDeriv_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : b2CutDeriv x = -2 * x := by
  rw [b2CutDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem b2CutDeriv_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : b2CutDeriv x = x - 3 / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [b2CutDeriv_of_le_half le_rfl]; norm_num
  · rw [b2CutDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)]

/-- Second derivative of `b2Cut`: `-2` on `x < 1/2` and `1` on `1/2 ≤ x`. -/
noncomputable def b2CutSecondDeriv (x : ℝ) : ℝ := if x < 1 / 2 then -2 else 1

theorem b2CutSecondDeriv_def : b2CutSecondDeriv = fun x ↦ if x < 1 / 2 then -2 else 1 := by
  change (fun x ↦ if x < 1 / 2 then -2 else 1) = _; rfl

@[simp]
theorem b2CutSecondDeriv_apply (x : ℝ) :
    b2CutSecondDeriv x = if x < 1 / 2 then -2 else 1 := by
  change (if x < 1 / 2 then -2 else 1) = _; rfl

/-- Exact B-spline identification: on `[0, 1]` (and `[0, 3/2)`), `b2Cut` coincides with the
shifted quadratic uniform B-spline `BSpline.zBasis Int.cast 2 1 (x + 3 / 2)`. -/
theorem b2Cut_eq_zBasis {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    b2Cut x = BSpline.zBasis (fun k : ℤ ↦ (k : ℝ)) 2 1 (x + 3 / 2) := by
  rw [BSpline.zBasis_succ, BSpline.zBasis_succ, BSpline.zBasis_succ]
  have hz1 : BSpline.zBasis (fun k : ℤ ↦ (k : ℝ)) 0 1 (x + 3 / 2) = 0 :=
    BSpline.zBasis_zero_of_not_mem_Ico (fun ⟨_, h⟩ ↦ by simp at h; linarith [hx.1])
  by_cases hlt : x < 1 / 2
  · have hz2 : BSpline.zBasis (fun k : ℤ ↦ (k : ℝ)) 0 (1 + 1) (x + 3 / 2) = 1 :=
      BSpline.zBasis_zero_of_mem_Ico ⟨by simp; linarith [hx.1], by simp; linarith⟩
    have hz3 : BSpline.zBasis (fun k : ℤ ↦ (k : ℝ)) 0 (1 + 1 + 1) (x + 3 / 2) = 0 :=
      BSpline.zBasis_zero_of_not_mem_Ico (fun ⟨h, _⟩ ↦ by simp at h; linarith)
    rw [b2Cut_of_le_half hlt.le, hz1, hz2, hz3]
    norm_num; ring
  · push Not at hlt
    have hz2 : BSpline.zBasis (fun k : ℤ ↦ (k : ℝ)) 0 (1 + 1) (x + 3 / 2) = 0 :=
      BSpline.zBasis_zero_of_not_mem_Ico (fun ⟨_, h⟩ ↦ by simp at h; linarith)
    have hz3 : BSpline.zBasis (fun k : ℤ ↦ (k : ℝ)) 0 (1 + 1 + 1) (x + 3 / 2) = 1 :=
      BSpline.zBasis_zero_of_mem_Ico ⟨by simp; linarith, by simp; linarith [hx.2]⟩
    rw [b2Cut_of_half_le hlt, hz1, hz2, hz3]
    norm_num; ring

theorem b2CutDeriv_continuous : Continuous b2CutDeriv := by
  rw [b2CutDeriv_def]
  exact (continuous_const.mul continuous_id).if_le (continuous_id.sub continuous_const)
    continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num

theorem b2Cut_hasDerivAt (x : ℝ) : HasDerivAt b2Cut (b2CutDeriv x) x := by
  have hdL : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ -z ^ 2 + 3 / 4) (-2 * y) y := fun y ↦ by
    convert ((hasDerivAt_pow 2 y).neg).add_const (3 / 4) using 1; ring
  have hdR : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 - 3 / 2 * z + 9 / 8) (y - 3 / 2) y :=
    fun y ↦ by
      have h := (((hasDerivAt_pow 2 y).div_const 2).sub
        ((hasDerivAt_id y).const_mul (3 / 2))).add_const (9 / 8)
      convert h using 1
      · simp
      · ring
  rcases lt_trichotomy x (1 / 2) with hx | rfl | hx
  · rw [b2CutDeriv_of_le_half hx.le]
    exact (hdL x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ b2Cut_of_le_half hy.le)
  · have hl : HasDerivWithinAt b2Cut (-1 : ℝ) (Set.Iic (1 / 2)) (1 / 2) :=
      ((hdL (1 / 2)).hasDerivWithinAt.congr_deriv (by norm_num)).congr
        (fun _ hy ↦ b2Cut_of_le_half hy) (b2Cut_of_le_half le_rfl)
    have hr : HasDerivWithinAt b2Cut (-1 : ℝ) (Set.Ici (1 / 2)) (1 / 2) :=
      ((hdR (1 / 2)).hasDerivWithinAt.congr_deriv (by norm_num)).congr
        (fun _ hy ↦ b2Cut_of_half_le hy) (b2Cut_of_half_le le_rfl)
    have hun := hl.union hr
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hun
    simpa [b2CutDeriv_of_le_half le_rfl] using hun
  · rw [b2CutDeriv_of_half_le hx.le]
    exact (hdR x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ b2Cut_of_half_lt hy)

theorem b2Cut_continuous : Continuous b2Cut :=
  continuous_iff_continuousAt.mpr fun x ↦ (b2Cut_hasDerivAt x).continuousAt

theorem tendsto_zBasis_b2Cut_one :
    Tendsto (fun x : ℝ ↦ BSpline.zBasis (fun k : ℤ ↦ (k : ℝ)) 2 1 (x + 3 / 2))
      (𝓝[<] 1) (𝓝 (b2Cut 1)) := by
  have ht := (b2Cut_continuous.continuousAt.continuousWithinAt (s := Set.Iio 1)).mono_left
    (nhdsWithin_mono 1 fun _ h ↦ h)
  refine ht.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with x hx0 hx1
  exact b2Cut_eq_zBasis ⟨hx0.le, hx1.le⟩

private lemma integral_b2CutSecondDeriv_const {a b c : ℝ} (hab : a ≤ b)
    (hc : ∀ x ∈ Set.Ioo a b, b2CutSecondDeriv x = c) :
    ∫ x in a..b, b2CutSecondDeriv x = c * (b - a) := by
  have heq : ∫ x in a..b, b2CutSecondDeriv x = ∫ _ in a..b, c := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hc
  rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- `b2Cut` lies in `X^2([0, 1])` with second derivative `b2CutSecondDeriv`. -/
theorem b2Cut_memXSDeriv_two : MemXSDeriv 2 b2Cut b2CutSecondDeriv := by
  have h2_mono : MonotoneOn b2CutSecondDeriv (Set.Icc (0 : ℝ) 1) := fun _ _ _ _ _ ↦ by
    dsimp only [b2CutSecondDeriv]; split_ifs <;> linarith
  have h2_bv : BoundedVariationOn b2CutSecondDeriv (Set.Icc (0 : ℝ) 1) :=
    h2_mono.boundedVariationOn (C := 2) fun _ _ ↦ by
      dsimp only [b2CutSecondDeriv]; split_ifs <;> norm_num
  have h2_int : IntervalIntegrable b2CutSecondDeriv volume 0 1 :=
    h2_bv.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one])
  rw [memXSDeriv_succ_iff]
  refine ⟨b2CutDeriv, b2CutDeriv_continuous.intervalIntegrable 0 1, fun t _ ↦ ?_,
    (memXSDeriv_succ_iff 0 b2CutDeriv b2CutSecondDeriv).mpr
      ⟨b2CutSecondDeriv, h2_int, fun t ht ↦ ?_,
        (memXSDeriv_zero_iff b2CutSecondDeriv b2CutSecondDeriv).mpr ⟨fun _ _ ↦ rfl, h2_bv⟩⟩⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ b2Cut_hasDerivAt x)
      (b2CutDeriv_continuous.intervalIntegrable 0 t)
    linarith
  · rw [show b2CutDeriv 0 = 0 by rw [b2CutDeriv_of_le_half (by norm_num)]; norm_num, zero_add]
    have hL : ∀ b ≤ (1 / 2 : ℝ), 0 ≤ b → ∫ x in (0 : ℝ)..b, b2CutSecondDeriv x = -2 * b :=
      fun b hb h0 ↦ by
        rw [integral_b2CutSecondDeriv_const h0 fun x hx ↦ by
          rw [b2CutSecondDeriv_apply]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (hx.2.trans_le hb) h]
        ring
    by_cases hlt : t ≤ 1 / 2
    · rw [hL t hlt ht.1, b2CutDeriv_of_le_half hlt]
    · have h12 : (1 / 2 : ℝ) ≤ t := by linarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ))
        (b := 1 / 2) (c := t)
        (h2_int.mono_set (by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le zero_le_one]
          exact Set.Icc_subset_Icc le_rfl (by norm_num)))
        (h2_int.mono_set (by
          rw [Set.uIcc_of_le h12, Set.uIcc_of_le zero_le_one]
          exact Set.Icc_subset_Icc (by norm_num) ht.2))
      have hR : ∫ x in (1 / 2 : ℝ)..t, b2CutSecondDeriv x = t - 1 / 2 := by
        rw [integral_b2CutSecondDeriv_const h12 fun x hx ↦ by
          rw [b2CutSecondDeriv_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le)]
        ring
      rw [← hsplit, hL (1 / 2) le_rfl (by norm_num), hR, b2CutDeriv_of_half_le h12]; ring

theorem b2Cut_memXS_two : MemXS 2 b2Cut := b2Cut_memXSDeriv_two.memXS

/-- Erratum to line 877 (`arXiv:2204.04436v3`): `b2Cut` does NOT belong to `X^3([0, 1])`, because
its second derivative has a jump discontinuity from `-2` to `1` at `x = 1 / 2`. -/
theorem b2Cut_not_memXS_three : ¬ MemXS 3 b2Cut := by
  intro hg0; rw [memXS_iff] at hg0; rcases hg0 with ⟨g, hg⟩
  obtain ⟨u, hu_int, hu_eq, hu_mem⟩ := (memXSDeriv_succ_iff 2 b2Cut g).mp hg
  obtain ⟨v, hv_int, hv_eq, hv_mem⟩ := (memXSDeriv_succ_iff 1 u g).mp hu_mem
  have hu_cont := hu_mem.continuousOn
  have hv_cont := hv_mem.continuousOn
  have hu_eq_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, u x = b2CutDeriv x := fun x hx ↦ by
    have hd_int := (intervalIntegral.integral_hasDerivAt_right
      (hu_int.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hx.1.le]
        exact Set.Icc_subset_Icc le_rfl hx.2.le))
      ((hu_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hu_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_add (b2Cut 0)
    exact (hd_int.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2)
      fun t ht ↦ hu_eq t ht)).unique (b2Cut_hasDerivAt x)
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hderiv_u : HasDerivAt u (v (1 / 2)) (1 / 2) :=
    ((intervalIntegral.integral_hasDerivAt_right
      (hv_int.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num)))
      ((hv_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (1 / 2) h12)
      (hv_cont.continuousAt (Icc_mem_nhds h12.1 h12.2))).const_add _).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds h12.1 h12.2) fun t ht ↦ hv_eq t ht)
  have hslope := hderiv_u.tendsto_slope_zero
  have hu12 : u (1 / 2) = -1 := by
    rw [hu_eq_deriv (1 / 2) h12, b2CutDeriv_of_le_half le_rfl]; norm_num
  have hr : Tendsto (fun t : ℝ ↦ t⁻¹ • (u (1 / 2 + t) - u (1 / 2))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t (ht0 : 0 < t)
      (ht1 : t < 1 / 2)
    rw [hu_eq_deriv _ ⟨by linarith, by linarith⟩, b2CutDeriv_of_half_le (by linarith), hu12,
      smul_eq_mul, show (1 / 2 + t) - 3 / 2 - -1 = t by ring, mul_comm t⁻¹ t,
      mul_inv_cancel₀ ht0.ne']
  have hl : Tendsto (fun t : ℝ ↦ t⁻¹ • (u (1 / 2 + t) - u (1 / 2)))
      (𝓝[<] (0 : ℝ)) (𝓝 (-2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))] with t (ht0 : t < 0)
      (ht1 : -1 / 2 < t)
    rw [hu_eq_deriv _ ⟨by linarith, by linarith⟩, b2CutDeriv_of_le_half (by linarith), hu12,
      smul_eq_mul, show -2 * (1 / 2 + t) - -1 = -2 * t by ring, mul_comm t⁻¹ (-2 * t),
      mul_assoc, mul_inv_cancel₀ ht0.ne, mul_one]
  have h1 := tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)) hr
  have h2 := tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_lt ht)) hl
  linarith

/-- Canonical lift of `b2Cut` to `SobolevH2Unit` (`H²(0, 1)`). -/
noncomputable def b2CutSobolev : SobolevH2Unit :=
  sobolevH2OfMemXSDeriv b2Cut_memXSDeriv_two

theorem b2CutSobolev_coeFn_ae :
    (sobolevH2ToL2 b2CutSobolev : ℝ → ℝ) =ᵐ[unitIntervalMeasure] b2Cut :=
  sobolevH2ToL2_ofMemXSDeriv_ae b2Cut_memXSDeriv_two

theorem b2CutSobolev_deriv2_ae :
    (sobolevH2Deriv2L2 b2CutSobolev : ℝ → ℝ) =ᵐ[unitIntervalMeasure] b2CutSecondDeriv :=
  sobolevH2Deriv2L2_ofMemXSDeriv_ae b2Cut_memXSDeriv_two

theorem b2Cut_mem_sobolevH2 :
    ∃ u : SobolevH2Unit, (sobolevH2ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] b2Cut :=
  ⟨b2CutSobolev, b2CutSobolev_coeFn_ae⟩

/-- Bounds and oscillation `max b2Cut - min b2Cut = 5 / 8` on `[0, 1]`. -/
theorem b2Cut_bounds_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 / 8 ≤ b2Cut x ∧ b2Cut x ≤ 3 / 4 := by
  rcases le_or_gt x (1 / 2) with hle | hgt
  · rw [b2Cut_of_le_half hle]; constructor <;> nlinarith [hx.1]
  · rw [b2Cut_of_half_lt hgt, show x ^ 2 / 2 - 3 / 2 * x + 9 / 8 = (3 / 2 - x) ^ 2 / 2 by ring]
    constructor <;> nlinarith [hx.2]

theorem b2Cut_max_sub_min :
    sSup (b2Cut '' Set.Icc (0 : ℝ) 1) - sInf (b2Cut '' Set.Icc (0 : ℝ) 1) = 5 / 8 := by
  have hne : (b2Cut '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨b2Cut 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hsup : sSup (b2Cut '' Set.Icc (0 : ℝ) 1) = 3 / 4 := le_antisymm
    (csSup_le hne fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ (b2Cut_bounds_on_Icc hx).2)
    (le_csSup ⟨3 / 4, fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ (b2Cut_bounds_on_Icc hx).2⟩
      ⟨0, ⟨le_rfl, zero_le_one⟩, b2Cut_zero⟩)
  have hinf : sInf (b2Cut '' Set.Icc (0 : ℝ) 1) = 1 / 8 := le_antisymm
    (csInf_le ⟨1 / 8, fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ (b2Cut_bounds_on_Icc hx).1⟩
      ⟨1, ⟨zero_le_one, le_rfl⟩, b2Cut_one⟩)
    (le_csInf hne fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ (b2Cut_bounds_on_Icc hx).1)
  rw [hsup, hinf]; norm_num

/-- Exact Fourier–`H²` eigenbasis inner product identity for `b2Cut`:
`t_k⁴ ⟪etaH2Lp k, b2Cut⟫ = 2 η_k'(0) + η_k'(1) - 3 η_k'(1/2)`. -/
theorem b2Cut_etaH2_coeff_exact (k : ℕ) :
    tH2 k ^ 4 * ⟪etaH2Lp k, sobolevH2ToL2 b2CutSobolev⟫_ℝ =
      2 * etaH2D1 k 0 + etaH2D1 k 1 - 3 * etaH2D1 k (1 / 2) := by
  have hinner : ⟪etaH2Lp k, sobolevH2ToL2 b2CutSobolev⟫_ℝ =
      ∫ x in (0 : ℝ)..1, etaH2 k x * b2Cut x :=
    (l2_inner_eq_intervalIntegralSpline _ _).trans <| intervalIntegral_congr_ae_unitSpline
      ((etaH2Lp_coeFn k).mul b2CutSobolev_coeFn_ae) 0 1 le_rfl zero_le_one le_rfl
  rw [hinner, ← intervalIntegral.integral_const_mul,
    show (∫ x in (0 : ℝ)..1, tH2 k ^ 4 * (etaH2 k x * b2Cut x)) =
        ∫ x in (0 : ℝ)..1, etaH2D4 k x * b2Cut x from
      intervalIntegral.integral_congr fun x _ ↦ by rw [etaH2D4_apply]; ring]
  have hint4 : IntervalIntegrable (etaH2D4 k) volume 0 1 := by
    rw [show etaH2D4 k = fun x ↦ tH2 k ^ 4 * etaH2 k x from funext (etaH2D4_apply k)]
    exact ((continuous_etaH2 k).const_mul _).intervalIntegrable 0 1
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_etaH2D3 k x) (fun x _ ↦ b2Cut_hasDerivAt x)
    hint4 (b2CutDeriv_continuous.intervalIntegrable 0 1)
  simp only [etaH2D3_zero_eq_zero, etaH2D3_one_eq_zero, zero_mul, sub_zero] at hibp1
  have hint_prod : IntervalIntegrable (fun x ↦ etaH2D3 k x * b2CutDeriv x) volume 0 (1 / 2) :=
    ((continuous_etaH2D3 k).mul b2CutDeriv_continuous).intervalIntegrable 0 (1 / 2)
  have hint_prod2 : IntervalIntegrable (fun x ↦ etaH2D3 k x * b2CutDeriv x) volume (1 / 2) 1 :=
    ((continuous_etaH2D3 k).mul b2CutDeriv_continuous).intervalIntegrable (1 / 2) 1
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_prod hint_prod2).symm
  have hl_eq : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), etaH2D3 k x * b2CutDeriv x) =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), etaH2D3 k x * (-2 * x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx; rw [b2CutDeriv_of_le_half hx.2]
  have hr_eq : (∫ x in (1 / 2 : ℝ)..1, etaH2D3 k x * b2CutDeriv x) =
      ∫ x in (1 / 2 : ℝ)..1, etaH2D3 k x * (x - 3 / 2) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx; rw [b2CutDeriv_of_half_le hx.1]
  have hibp_l := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1 / 2)
    (fun x _ ↦ hasDerivAt_etaH2D2 k x)
    (fun x _ ↦ by convert (hasDerivAt_id x).const_mul (-2 : ℝ) using 1)
    ((continuous_etaH2D3 k).intervalIntegrable 0 (1 / 2)) intervalIntegrable_const
  have hibp_r := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1 / 2) (b := 1)
    (fun x _ ↦ hasDerivAt_etaH2D2 k x)
    (fun x _ ↦ by convert (hasDerivAt_id x).sub_const (3 / 2 : ℝ) using 1)
    ((continuous_etaH2D3 k).intervalIntegrable (1 / 2) 1) intervalIntegrable_const
  have hftc_l := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1 / 2)
    (fun x _ ↦ hasDerivAt_etaH2D1 k x) ((continuous_etaH2D2 k).intervalIntegrable 0 (1 / 2))
  have hftc_r := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1 / 2) (b := 1)
    (fun x _ ↦ hasDerivAt_etaH2D1 k x) ((continuous_etaH2D2 k).intervalIntegrable (1 / 2) 1)
  have h_l2 : (∫ x in (0 : ℝ)..(1 / 2 : ℝ), etaH2D2 k x * (-2 : ℝ)) =
      -2 * (etaH2D1 k (1 / 2) - etaH2D1 k 0) := by
    rw [intervalIntegral.integral_mul_const, hftc_l]; ring
  have h_r1 : (∫ x in (1 / 2 : ℝ)..1, etaH2D2 k x * (1 : ℝ)) =
      etaH2D1 k 1 - etaH2D1 k (1 / 2) := by simpa only [mul_one] using hftc_r
  simp only [etaH2D2_zero_eq_zero, etaH2D2_one_eq_zero, zero_mul, sub_zero, id_eq,
    mul_one] at hibp_l hibp_r
  linarith

private lemma abs_etaH2D1_bound {k : ℕ} (hk : 2 ≤ k) :
    |etaH2D1 k 0| ≤ 4 * tH2 k ∧ |etaH2D1 k 1| ≤ 4 * tH2 k ∧ |etaH2D1 k (1 / 2)| ≤ 7 * tH2 k := by
  set t := tH2 k; set B := etaH2CoeffB t
  have ht_gt4 : (4 : ℝ) < t := by linarith [three_mul_pi_div_two_lt_tH2 hk, Real.pi_gt_three]
  have hexp_h_gt : (4 : ℝ) < Real.exp (t / 2) := by
    have h2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_two]
    exact h2.trans (Real.exp_lt_exp.mpr (by linarith))
  have hexp_t : (16 : ℝ) < Real.exp t := by
    rw [show t = t / 2 + t / 2 by ring, Real.exp_add]; nlinarith
  have hexp_neg : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsh_gt : (7 : ℝ) < Real.sinh t := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-t)]
  have hden_pos : Real.sinh t / 2 < Real.sinh t - Real.sin t := by linarith [Real.sin_le_one t]
  have h1B_eq : 1 - B =
      (-Real.exp (-t) + Real.cos t - Real.sin t) / (Real.sinh t - Real.sin t) := by
    rw [show B = etaH2CoeffB t from rfl, etaH2CoeffB_apply]
    field_simp [show Real.sinh t - Real.sin t ≠ 0 by linarith]
    have hcs := Real.cosh_sub_sinh t
    linarith
  have h1B_num : |-Real.exp (-t) + Real.cos t - Real.sin t| ≤ 3 := by
    have h1 := (abs_sub (-Real.exp (-t) + Real.cos t) (Real.sin t)).trans
      (add_le_add (abs_add_le _ _) (Real.abs_sin_le_one t))
    rw [abs_neg, abs_of_pos (Real.exp_pos (-t))] at h1
    linarith [Real.abs_cos_le_one t]
  have h1B_le : |1 - B| ≤ 6 / Real.sinh t := by
    rw [h1B_eq, abs_div, abs_of_pos (by linarith : 0 < Real.sinh t - Real.sin t)]
    exact (div_le_div₀ (by norm_num) h1B_num (by linarith) hden_pos.le).trans_eq (by ring)
  have hB_le : |B| ≤ 2 := by
    have h6 : 6 / Real.sinh t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [show B = 1 - (1 - B) by ring]
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have h0 : |etaH2D1 k 0| ≤ 4 * t := by
    rw [etaH2D1_of_two_le hk, mul_zero, Real.sinh_zero, Real.cosh_zero, Real.sin_zero,
      Real.cos_zero, show t * (0 - B * 1 - 0 - B * 1) = -2 * t * B by ring,
      abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (by linarith)]
    nlinarith
  have h1 : |etaH2D1 k 1| ≤ 4 * t := by
    have hd_l : HasDerivAt (fun x : ℝ ↦ etaH2 k (1 - x)) (-etaH2D1 k 1) 0 := by
      simpa only [Function.comp_def, sub_zero, mul_neg_one] using
        (hasDerivAt_etaH2 k (1 - 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    have heq : -etaH2D1 k 1 = (-1 : ℝ) ^ k * etaH2D1 k 0 := hd_l.unique
      ((funext (etaH2_one_sub k) : (fun x ↦ etaH2 k (1 - x)) = _) ▸
        (hasDerivAt_etaH2 k 0).const_mul _)
    rw [← abs_neg (etaH2D1 k 1), heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h0
  have hhalf : |etaH2D1 k (1 / 2)| ≤ 7 * t := by
    have hcosh_gt : (2 : ℝ) < Real.cosh (t / 2) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(t / 2))]
    have hsh_half_pos : 0 < Real.sinh (t / 2) := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -(t / 2) < t / 2)]
    have hsh_double : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      have h := Real.sinh_add (t / 2) (t / 2); rw [add_halves] at h; linarith
    have hprod : |1 - B| * Real.sinh (t / 2) ≤ 3 / 2 := by
      have hge4 : 4 * Real.sinh (t / 2) ≤ Real.sinh t := by rw [hsh_double]; nlinarith
      calc |1 - B| * Real.sinh (t / 2) ≤ (6 / (4 * Real.sinh (t / 2))) * Real.sinh (t / 2) :=
            mul_le_mul_of_nonneg_right
              (h1B_le.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hge4))
              hsh_half_pos.le
        _ = 3 / 2 := by field_simp [hsh_half_pos.ne']; ring
    have hdec : Real.sinh (t * (1 / 2)) - B * Real.cosh (t * (1 / 2)) =
        (1 - B) * Real.sinh (t / 2) - B * Real.exp (-(t / 2)) := by
      rw [show t * (1 / 2) = t / 2 by ring, ← Real.cosh_sub_sinh (t / 2)]; ring
    have ha : |(1 - B) * Real.sinh (t / 2) - B * Real.exp (-(t / 2))| ≤ 4 := by
      have hexp_h : Real.exp (-(t / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hB_exp : |B| * Real.exp (-(t / 2)) ≤ 2 * 1 :=
        mul_le_mul hB_le hexp_h (Real.exp_pos _).le (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hsh_half_pos, abs_mul, abs_of_pos (Real.exp_pos _)]
      linarith
    have hc : |B * Real.cos (t * (1 / 2))| ≤ 2 := by
      rw [abs_mul]; nlinarith [Real.abs_cos_le_one (t * (1 / 2)), abs_nonneg B]
    have hinner : |Real.sinh (t * (1 / 2)) - B * Real.cosh (t * (1 / 2)) -
        Real.sin (t * (1 / 2)) - B * Real.cos (t * (1 / 2))| ≤ 7 := by
      rw [hdec]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha
        (Real.abs_sin_le_one _))) hc) |>.trans (by norm_num)
    rw [etaH2D1_of_two_le hk, abs_mul, abs_of_pos (by linarith : 0 < t)]
    linarith [mul_le_mul_of_nonneg_left hinner (by linarith : 0 ≤ t)]
  exact ⟨h0, h1, hhalf⟩

/-- Sharp `O(k^{-3})` and `O(k^{-5/2 + ε})` decay of `b2Cut` coefficients in the `H²(0, 1)`
eigenbasis (`arXiv:2204.04436v3`, line 878). -/
theorem b2Cut_etaH2_coeff_decay :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ k : ℕ, 1 ≤ k → |⟪etaH2Lp k, sobolevH2ToL2 b2CutSobolev⟫_ℝ| ≤ C * (k : ℝ) ^ (-3 : ℝ)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ k : ℕ, 1 ≤ k →
        |⟪etaH2Lp k, sobolevH2ToL2 b2CutSobolev⟫_ℝ| ≤ C * (k : ℝ) ^ (-(5 / 2 : ℝ) + ε)) ∧
      MemFracSobolevH2 3 (sobolevH2ToL2 b2CutSobolev) := by
  have hnorm_le : ‖sobolevH2ToL2 b2CutSobolev‖ ≤ 1 := by
    have hsq : ‖sobolevH2ToL2 b2CutSobolev‖ ^ 2 ≤ 1 := by
      have hae_sq : (fun x ↦ (sobolevH2ToL2 b2CutSobolev : ℝ → ℝ) x *
          (sobolevH2ToL2 b2CutSobolev : ℝ → ℝ) x) =ᵐ[unitIntervalMeasure]
          fun x ↦ b2Cut x * b2Cut x :=
        b2CutSobolev_coeFn_ae.mul b2CutSobolev_coeFn_ae
      rw [← real_inner_self_eq_norm_sq, l2_inner_eq_intervalIntegralSpline,
        intervalIntegral_congr_ae_unitSpline hae_sq 0 1 le_rfl zero_le_one le_rfl]
      exact (intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ (1 : ℝ)) zero_le_one
        ((b2Cut_continuous.mul b2Cut_continuous).intervalIntegrable 0 1) intervalIntegrable_const
        fun x hx ↦ by
          have hb := b2Cut_bounds_on_Icc hx; rw [Pi.mul_apply]; nlinarith [hb.1, hb.2]).trans_eq
        (by simp)
    nlinarith [norm_nonneg (sobolevH2ToL2 b2CutSobolev)]
  have hbd_ge1 : ∀ k : ℕ, 1 ≤ k →
      |⟪etaH2Lp k, sobolevH2ToL2 b2CutSobolev⟫_ℝ| ≤ 33 * (k : ℝ) ^ (-3 : ℝ) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hcs := abs_real_inner_le_norm (etaH2Lp 1) (sobolevH2ToL2 b2CutSobolev)
      rw [orthonormal_etaH2Lp.norm_eq_one 1, one_mul] at hcs
      simpa using hcs.trans (hnorm_le.trans (by norm_num))
    · have hk2' : 2 ≤ k := hk2
      have ht_pos : 0 < tH2 k := by linarith [three_mul_pi_div_two_lt_tH2 hk2', Real.pi_pos]
      obtain ⟨h0, h1, hh⟩ := abs_etaH2D1_bound hk2'
      have hnum : tH2 k ^ 4 * |⟪etaH2Lp k, sobolevH2ToL2 b2CutSobolev⟫_ℝ| ≤ 33 * tH2 k := by
        rw [← abs_of_pos (pow_pos ht_pos 4), ← abs_mul, b2Cut_etaH2_coeff_exact k]
        have htri :
            |2 * etaH2D1 k 0 + etaH2D1 k 1 - 3 * etaH2D1 k (1 / 2)| ≤
              |2 * etaH2D1 k 0| + |etaH2D1 k 1| + |3 * etaH2D1 k (1 / 2)| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_mul, abs_two, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
        linarith
      have hk_le_t : (k : ℝ) ≤ tH2 k := by
        have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2'
        nlinarith [(tH2_mem_Ioo hk2').1, Real.two_le_pi]
      have hdiv : |⟪etaH2Lp k, sobolevH2ToL2 b2CutSobolev⟫_ℝ| ≤ 33 / tH2 k ^ 3 := by
        rw [le_div_iff₀ (pow_pos ht_pos 3)]
        nlinarith [pow_pos ht_pos 3, show tH2 k ^ 4 = tH2 k * tH2 k ^ 3 by ring]
      refine hdiv.trans ?_
      rw [div_eq_mul_inv, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (Nat.cast_pos.mpr hk) 3)
        (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_t 3)) (by norm_num)
  refine ⟨264, by norm_num, fun k hk ↦ (hbd_ge1 k hk).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg k) _)),
    fun ε hε k hk ↦ (hbd_ge1 k hk).trans <|
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
          (by linarith)) (by norm_num)),
    ⟨264, by norm_num, fun k ↦ ?_⟩⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hcs := abs_real_inner_le_norm (etaH2Lp 0) (sobolevH2ToL2 b2CutSobolev)
    rw [orthonormal_etaH2Lp.norm_eq_one 0, one_mul] at hcs
    simpa using hcs.trans (hnorm_le.trans (by norm_num))
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    refine (hbd_ge1 k hk1).trans ?_
    have hk_r : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg k),
      Real.rpow_neg (by positivity : 0 ≤ (k : ℝ) + 1), Real.rpow_natCast, Real.rpow_natCast]
    have hpow : ((k : ℝ) + 1) ^ 3 ≤ 8 * (k : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) hk_r 3).trans_eq (by ring)
    calc 33 * ((k : ℝ) ^ 3)⁻¹ = 264 * (8 * (k : ℝ) ^ 3)⁻¹ := by ring
      _ ≤ 264 * (((k : ℝ) + 1) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by norm_num)

/-- Finite-dimensional Parseval `L₂` approximation identity (Subsection 4.3, item (iii), line 895):
`‖f - ∑ k, ĝ_k η_k‖² = ‖f‖² - ∑ k, ‖⟪η_k, f⟫‖² + ∑ k, ‖⟪η_k, f⟫ - ĝ_k‖²`. -/
theorem parseval_L2_approx_error {m : ℕ} {D 𝕜 : Type*} [MeasurableSpace D] {μ : Measure D}
    [RCLike 𝕜] {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (fLp : Lp 𝕜 2 μ) (gHat : Fin m → 𝕜) :
    ‖fLp - ∑ k : Fin m, gHat k • ηLp k‖ ^ 2 =
      ‖fLp‖ ^ 2 - ∑ k : Fin m, ‖⟪ηLp k, fLp⟫_𝕜‖ ^ 2 +
        ∑ k : Fin m, ‖⟪ηLp k, fLp⟫_𝕜 - gHat k‖ ^ 2 := by
  have hpyth1 := bestL2Approx_pythagorean hη fLp (g := ∑ k : Fin m, gHat k • ηLp k)
    (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hpyth0 := bestL2Approx_pythagorean hη fLp (Submodule.zero_mem _)
  rw [sub_zero, sub_zero, bestL2Approx_def, norm_sq_sum_smul_orthonormal hη] at hpyth0
  have hdiff : bestL2Approx ηLp fLp - ∑ k : Fin m, gHat k • ηLp k =
      ∑ k : Fin m, (⟪ηLp k, fLp⟫_𝕜 - gHat k) • ηLp k := by
    rw [bestL2Approx_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm
  rw [hpyth1, hdiff, norm_sq_sum_smul_orthonormal hη, bestL2Approx_def]; linarith

/-- Parseval `L₂` error identity specialized to `weightedLSApproxLp`. -/
theorem parseval_weightedLSApproxLp_error {m n : ℕ} {D 𝕜 : Type*} [MeasurableSpace D]
    {μ : Measure D} [RCLike 𝕜] (η : Fin m → D → 𝕜) {ηLp : Fin m → Lp 𝕜 2 μ}
    (hη : Orthonormal 𝕜 ηLp) (xs : Fin n → D) (w : Fin n → ℝ) (fLp : Lp 𝕜 2 μ)
    (y : Fin n → 𝕜) :
    ‖fLp - weightedLSApproxLp η ηLp xs w y‖ ^ 2 =
      ‖fLp‖ ^ 2 - ∑ k : Fin m, ‖⟪ηLp k, fLp⟫_𝕜‖ ^ 2 +
        ∑ k : Fin m, ‖⟪ηLp k, fLp⟫_𝕜 - weightedLSHat η xs w y k‖ ^ 2 := by
  rw [weightedLSApproxLp_def]; exact parseval_L2_approx_error hη fLp (weightedLSHat η xs w y)

/-- Split approximation error inequality (Subsection 4.3, item (iv), line 902):
`‖f - S_m(f + ε)‖² ≤ 2 ‖f - S_m f‖² + 2 ‖S_m ε‖²`. -/
theorem l2_split_error_two {m n : ℕ} {D 𝕜 : Type*} [MeasurableSpace D] {μ : Measure D}
    [RCLike 𝕜] (η : Fin m → D → 𝕜) (ηLp : Fin m → Lp 𝕜 2 μ) (xs : Fin n → D)
    (w : Fin n → ℝ) (fLp : Lp 𝕜 2 μ) (fVec epsVec : Fin n → 𝕜) :
    ‖fLp - weightedLSApproxLp η ηLp xs w (fVec + epsVec)‖ ^ 2 ≤
      2 * ‖fLp - weightedLSApproxLp η ηLp xs w fVec‖ ^ 2 +
        2 * ‖weightedLSApproxLp η ηLp xs w epsVec‖ ^ 2 := by
  have hadd : weightedLSApproxLp η ηLp xs w (fVec + epsVec) =
      weightedLSApproxLp η ηLp xs w fVec + weightedLSApproxLp η ηLp xs w epsVec := by
    simp only [weightedLSApproxLp_def, weightedLSHat_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  have htri : ‖fLp - weightedLSApproxLp η ηLp xs w (fVec + epsVec)‖ ≤
      ‖fLp - weightedLSApproxLp η ηLp xs w fVec‖ + ‖weightedLSApproxLp η ηLp xs w epsVec‖ := by
    rw [show fLp - weightedLSApproxLp η ηLp xs w (fVec + epsVec) =
      (fLp - weightedLSApproxLp η ηLp xs w fVec) -
        weightedLSApproxLp η ηLp xs w epsVec by rw [hadd]; abel]
    exact norm_sub_le _ _
  have hsq := sq_le_sq' (by linarith [norm_nonneg (fLp -
    weightedLSApproxLp η ηLp xs w (fVec + epsVec))]) htri
  nlinarith [sq_nonneg (‖fLp - weightedLSApproxLp η ηLp xs w fVec‖ -
    ‖weightedLSApproxLp η ηLp xs w epsVec‖)]

end Papers.arxiv_2204_04436
