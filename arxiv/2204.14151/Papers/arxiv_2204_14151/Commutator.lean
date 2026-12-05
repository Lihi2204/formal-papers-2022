/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Min Li, Weipeng Zhu,
   "Ill-posedness for the two component Degasperis-Procesi equation in critical Besov space",
   arXiv:2204.14151, https://arxiv.org/abs/2204.14151, DOI:
   https://doi.org/10.1007/s00605-023-01882-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14151.Bernstein

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 1D Besov Commutator Estimates (Lemma 2.2)

This module formalizes Lemma 2.2 in `arXiv:2204.14151`:

1. **Sobolev-to-`L^∞` bridge**: `realHkToLinfty`, embedding `H^k(ℝ)` (`k ≥ 1`) into
   `L^∞(ℝ, ℂ)` with norm at most `lInftyNormHk` and preserving the underlying tempered
   distribution.
2. **1D Besov commutator estimate**: `exists_besov_commutator_nat_le` and
   `exists_besov_commutator_le`, proving the full Bahouri–Chemin–Danchin commutator bound
   `‖(2^j ‖[Δ_j, v ∂_x] f‖_{L^p})_j‖_{ℓ^r} ≤ C (‖∂_x v‖_{L^∞} ‖f‖_{B^1_{p,r}} +
   ‖∂_x f‖_{L^{p₂}} ‖∂_x v‖_{B^0_{p₁,r}})` for all `1 ≤ r ≤ ∞`, `1 ≤ p ≤ p₁ ≤ ∞`,
   `1 / p₂ = 1 / p - 1 / p₁`.

## Main declarations

* `Papers.arxiv_2204_14151.realHkToLinfty`
* `Papers.arxiv_2204_14151.exists_besov_deriv_norm_le_uniform`
* `Papers.arxiv_2204_14151.exists_besov_commutator_nat_le`,
  `Papers.arxiv_2204_14151.exists_besov_commutator_le`

## Source correspondence

* `arXiv:2204.14151` (`main.tex`, Section 2 `\label{lem2.2}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff ENNReal LineDeriv NNReal Pointwise Real RealInnerProductSpace SchwartzMap

private lemma lp_ae_eq_of_toDistr_eq {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (f : Lp ℂ p₁ (volume : Measure ℝ)) (g : Lp ℂ p₂ (volume : Measure ℝ))
    (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) :
    (f : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ) :=
  Lp.ae_eq_of_toTemperedDistribution_apply_eq f ((Lp.memLp g).locallyIntegrable Fact.out)
    fun ψ ↦ by rw [h, Lp.toTemperedDistribution_apply]

private lemma lp_eq_of_toDistr_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp ℂ p (volume : Measure ℝ)} (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

private lemma holderL_toDistr_congr {p₁ p₂ p q₁ q₂ q : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
    [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
    (B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)
    {a₁ : Lp ℂ p₁ (volume : Measure ℝ)} {a₂ : Lp ℂ p₂ (volume : Measure ℝ)}
    {b₁ : Lp ℂ q₁ (volume : Measure ℝ)} {b₂ : Lp ℂ q₂ (volume : Measure ℝ)}
    (h1 : (a₁ : 𝓢'(ℝ, ℂ)) = (b₁ : 𝓢'(ℝ, ℂ))) (h2 : (a₂ : 𝓢'(ℝ, ℂ)) = (b₂ : 𝓢'(ℝ, ℂ))) :
    ((B.holderL volume p₁ p₂ p a₁ a₂ : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) =
      ((B.holderL volume q₁ q₂ q b₁ b₂ : Lp ℂ q volume) : 𝓢'(ℝ, ℂ)) := by
  ext ψ
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
    ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
  refine integral_congr_ae ?_
  filter_upwards [B.coeFn_holder (p := p₁) (q := p₂) (r := p) (μ := volume) a₁ a₂,
    B.coeFn_holder (p := q₁) (q := q₂) (r := q) (μ := volume) b₁ b₂,
    lp_ae_eq_of_toDistr_eq a₁ b₁ h1, lp_ae_eq_of_toDistr_eq a₂ b₂ h2] with x hx1 hx2 ha hb
  rw [hx1, hx2, ha, hb]

/-! ### 1. Sobolev-to-`L^∞` Bridge -/

private lemma memLp_top_wkpEval1D_complex {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) :
    MemLp (fun x : ℝ ↦ (TauCeti.wkpEval1D k hk u x : ℂ)) (∞ : ℝ≥0∞) volume :=
  memLp_top_of_bound
    (Complex.continuous_ofReal.comp (TauCeti.wkpEval1D k hk u).continuous).aestronglyMeasurable
    (lInftyNormHk hk u) (.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_wkpEval1D_le_lInftyNormHk hk u x)

/-- Canonical lift of `u ∈ H^k(ℝ)` (`1 ≤ k`) to `L^∞(ℝ, ℂ)` via its continuous representative. -/
def realHkToLinfty {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) :=
  (memLp_top_wkpEval1D_complex hk u).toLp (fun x : ℝ ↦ (TauCeti.wkpEval1D k hk u x : ℂ))

/-- Almost-everywhere equality between `realHkToLinfty hk u` and `TauCeti.wkpEval1D k hk u`. -/
theorem coeFn_realHkToLinfty_ae {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) :
    (realHkToLinfty hk u : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (TauCeti.wkpEval1D k hk u x : ℂ) :=
  (memLp_top_wkpEval1D_complex hk u).coeFn_toLp

/-- Norm domination `‖realHkToLinfty hk u‖_{L^∞} ≤ lInftyNormHk hk u`. -/
theorem norm_realHkToLinfty_le {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) :
    ‖realHkToLinfty hk u‖ ≤ lInftyNormHk hk u := by
  rw [Lp.norm_def]
  have h1 : eLpNorm (realHkToLinfty hk u : ℝ → ℂ) (∞ : ℝ≥0∞) volume ≤
      ENNReal.ofReal (lInftyNormHk hk u) := by
    refine (eLpNorm_congr_ae (coeFn_realHkToLinfty_ae hk u)).trans_le ?_
    rw [eLpNorm_exponent_top (memLp_top_wkpEval1D_complex hk u).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_wkpEval1D_le_lInftyNormHk hk u x
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (lInftyNormHk_nonneg hk u))

/-- Compatibility of `realHkToLinfty` with the tempered-distribution embedding
`realHkToTempDist`. -/
theorem toTempDist_realHkToLinfty {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) :
    (realHkToLinfty hk u : 𝓢'(ℝ, ℂ)) = realHkToTempDist k u := by
  ext ψ
  rw [realHkToTempDist_def, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_realHkToLinfty_ae hk u,
    Complex.ofRealCLM.coeFn_compLp (TauCeti.wkpValue1D k u),
    TauCeti.wkpValue1D_ae_eq_wkpEval1D k hk u] with x h1 h2 h3
  rw [h1, h2, Complex.ofRealCLM_apply, h3]

/-- Compatibility of `realHkToLinfty` with `TauCeti.Wkp.lowerOrder`. -/
theorem realHkToLinfty_lowerOrder {k : ℕ} (hk : 1 ≤ k) (u : RealHk (k + 1)) :
    realHkToLinfty hk (TauCeti.Wkp.lowerOrder k u) = realHkToLinfty (by omega) u :=
  lp_eq_of_toDistr_eq <| by
    rw [toTempDist_realHkToLinfty, toTempDist_realHkToLinfty, realHkToTempDist_lowerOrder]

/-- Multiplicativity of `realHkToLinfty` on `wkpMulH1` via Hölder multiplication. -/
theorem realHkToLinfty_wkpMulH1 (u v : RealHk 1) :
    realHkToLinfty le_rfl (wkpMulH1 u v) =
      (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)
        (realHkToLinfty le_rfl u) (realHkToLinfty le_rfl v) := by
  refine Lp.ext ?_
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [coeFn_realHkToLinfty_ae le_rfl (wkpMulH1 u v),
    coeFn_realHkToLinfty_ae le_rfl u, coeFn_realHkToLinfty_ae le_rfl v,
    (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := (∞ : ℝ≥0∞)) (q := (∞ : ℝ≥0∞))
      (r := (∞ : ℝ≥0∞)) (μ := volume) (realHkToLinfty le_rfl u) (realHkToLinfty le_rfl v)]
    with x h1 h2 h3 h4
  rw [h1, h4, ContinuousLinearMap.lsmul_apply, smul_eq_mul, h2, h3, wkpEval1D_wkpMulH1]
  push_cast; rfl

/-! ### 2. 1D Besov Commutator Estimate (Lemma 2.2) -/

private lemma block_eq_sum_Ico_of_compL_le {L_lp L : ℕ} (hLL : L_lp ≤ L)
    (hL : ∀ j k : ℕ, j + L_lp ≤ k →
      littlewoodPaleyBlock ℂ paperChi j ∘SL littlewoodPaleyBlock ℂ paperChi k = 0 ∧
      littlewoodPaleyBlock ℂ paperChi k ∘SL littlewoodPaleyBlock ℂ paperChi j = 0)
    {s : ℝ} {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.BesovSpace ℂ paperChi s p r) (j : ℕ) :
    u.block j = ∑ k ∈ Finset.Ico (j - L) (j + L), (lpToBesov0CLM p (u.block k)).block j := by
  refine lp_eq_of_toDistr_eq ?_
  rw [TauCeti.BesovSpace.coe_block, Lp.toTemperedDistribution_sum]
  refine tendsto_nhds_unique
    ((((littlewoodPaleyBlock ℂ paperChi j).continuous.tendsto u.toDistr).comp
      (tendsto_sum_littlewoodPaleyBlock paperChi u.toDistr)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (j + L)] with N hN
  dsimp only [Function.comp_apply]; rw [map_sum]
  refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (by
    have := (Finset.mem_Ico.1 hk).2; omega)) fun k _ hkIco ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [coe_block_lpToBesov0CLM, TauCeti.BesovSpace.coe_block])
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkIco
  rcases hkIco with hk | hk
  · rw [← ContinuousLinearMap.comp_apply, (hL k j (by omega)).2, zero_apply]
  · rw [← ContinuousLinearMap.comp_apply, (hL j k (by omega)).1, zero_apply]

/-- Uniform bound on `∂_x : B^1_{p, r}(ℝ) → B^0_{p, r}(ℝ)` across all `1 ≤ p, r ≤ ∞`. -/
theorem exists_besov_deriv_norm_le_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
      (f : TauCeti.BesovSpace ℂ paperChi 1 p r),
      ‖besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f‖ ≤ C * ‖f‖ := by
  obtain ⟨C_B, hCB_pos, hball⟩ := bernstein_ball
  refine ⟨C_B ^ 2, by positivity, fun {p r} hp hr f ↦ ?_⟩
  set dfB := besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f
  have hblk (m : ℕ) : ‖dfB.block m‖ ≤ C_B ^ 2 * ((2 : ℝ) ^ m * ‖f.block m‖) := by
    have hvan : IsVanishingOn (𝓕 (f.block m : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
        (((2 : ℝ) ^ m) • paperBall)ᶜ := by
      have hset : (((2 : ℝ) ^ m) • paperBall)ᶜ =
          (closedBall (0 : ℝ) ((2 : ℝ) ^ m * paperChi.rOut))ᶜ := by
        ext ξ
        simp only [Set.mem_compl_iff, Set.mem_smul_set, mem_paperBall, mem_closedBall_zero_iff,
          Real.norm_eq_abs, paperChi_rOut]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
        constructor <;> intro h h' <;> apply h
        · refine ⟨((2 : ℝ) ^ m)⁻¹ * ξ, ?_, by simp [smul_eq_mul]⟩
          rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]; linarith
        · rcases h' with ⟨η, hη, rfl⟩
          rw [smul_eq_mul, abs_mul, abs_of_pos hpos]; nlinarith
      rw [hset, TauCeti.BesovSpace.coe_block]
      exact isVanishingOn_fourier_littlewoodPaleyBlock paperChi m f.toDistr
    obtain ⟨g, hg_d, hg_n⟩ := hball (p := p) (q := p) le_rfl 1 (pow_pos two_pos m) (f.block m) hvan
    have hEq : dfB.block m = g := lp_eq_of_toDistr_eq <| by
      dsimp only [dfB]; rw [coe_block_besovDeriv1DCLM]; simpa using hg_d
    rw [hEq]
    have hpow : ((2 : ℝ) ^ m) ^ (((1 : ℕ) : ℝ) + (p.toReal⁻¹ - p.toReal⁻¹)) = (2 : ℝ) ^ m := by
      simp [Real.rpow_one]
    simpa only [hpow, Nat.reduceAdd, mul_assoc] using hg_n
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr.out).ne'
  rw [← TauCeti.BesovSpace.norm_weightedBlocks, ← TauCeti.BesovSpace.norm_weightedBlocks]
  calc ‖dfB.weightedBlocks‖
      ≤ ‖C_B ^ 2 • f.weightedBlocks‖ := lp.norm_mono hr0 fun m ↦ by
        rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (by positivity), TauCeti.BesovSpace.norm_weightedBlocks_apply]
        simpa only [zero_mul, Real.rpow_zero, one_mul, Real.rpow_natCast] using hblk m
    _ = C_B ^ 2 * ‖f.weightedBlocks‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]

private lemma exists_besov_commutator_lowPass_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r p p₂ : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] [Fact (1 ≤ p₂)]
        (v₀ dv₀ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
        (f : TauCeti.BesovSpace ℂ paperChi 1 p r) (df : Lp ℂ p₂ (volume : Measure ℝ)),
        IsVanishingOn (𝓕 (v₀ : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall (0 : ℝ) paperChi.rOut)ᶜ →
        ∂_{(1 : ℝ)} (v₀ : 𝓢'(ℝ, ℂ)) = (dv₀ : 𝓢'(ℝ, ℂ)) →
        ∂_{(1 : ℝ)} f.toDistr = (df : 𝓢'(ℝ, ℂ)) →
        let dfB := besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f
        ∃ w : ℕ → Lp ℂ p (volume : Measure ℝ),
          (∀ j : ℕ, (w j : 𝓢'(ℝ, ℂ)) =
            littlewoodPaleyBlock ℂ paperChi j
                (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p₂ p₂ v₀ df :
                  Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
              (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v₀ (dfB.block j) :
                Lp ℂ p volume) : 𝓢'(ℝ, ℂ))) ∧
          ∃ seq : lp (fun _ : ℕ ↦ ℝ) r,
            (∀ j : ℕ, seq j = (2 : ℝ) ^ (j : ℝ) * ‖w j‖) ∧
            ‖seq‖ ≤ C * ‖dv₀‖ * ‖f‖ := by
  obtain ⟨C_lip, hC_lip, hlip⟩ := exists_lipschitz_rep_of_isVanishingOn_fourier_1d
  obtain ⟨C_comm, hC_comm, hcomm⟩ := exists_lp_commutator_block_le
  obtain ⟨L_lp, hL_lp⟩ :=
    TemperedDistribution.exists_littlewoodPaleyBlock_compL_eq_zero (E := ℝ) (F := ℂ)
      paperChi paperChi
  obtain ⟨C_der, hC_der, hder⟩ := exists_besov_deriv_norm_le_uniform
  set L : ℕ := max (max (Nat.clog 2 ⌈2 * paperChi.rOut / paperChi.rIn⌉₊ + 3) 3) L_lp
  have hL3 : 3 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h2rOut_le : 2 * paperChi.rOut ≤ (2 : ℝ) ^ (L - 3) * paperChi.rIn := by
    have h2 : (⌈2 * paperChi.rOut / paperChi.rIn⌉₊ : ℝ) ≤ (2 : ℝ) ^ (L - 3) := by
      exact_mod_cast (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (by omega))
    exact (div_le_iff₀ paperChi.rIn_pos).1 ((Nat.le_ceil _).trans h2)
  set C : ℝ := (2 * L : ℝ) * (C_comm * C_lip * C_der)
  refine ⟨C, by positivity, fun {r p p₂} hr hp hp₂ v₀ dv₀ f df hvan_v₀ hdv₀ hdf ↦ ?_⟩
  dsimp only
  have : (∞ : ℝ≥0∞).HolderTriple p p := ⟨by simp⟩
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  set dfB := besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f
  have hdfB_d : dfB.toDistr = (df : 𝓢'(ℝ, ℂ)) := by
    dsimp only [dfB]; rw [toDistr_besovDeriv1DCLM, hdf]
  obtain ⟨hRep, hhRep_eq, hhRep_lip⟩ := hlip paperChi.rOut_pos v₀ dv₀ hvan_v₀ hdv₀
  have hcomm_k (j k : ℕ) : ∃ w₀ : Lp ℂ p (volume : Measure ℝ),
      littlewoodPaleyBlock ℂ paperChi j
          ((B.holderL volume (∞ : ℝ≥0∞) p p v₀ (dfB.block k) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) -
        ((B.holderL volume (∞ : ℝ≥0∞) p p v₀
          ((lpToBesov0CLM p (dfB.block k)).block j) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) =
        (w₀ : 𝓢'(ℝ, ℂ)) ∧
      ‖w₀‖ ≤ C_comm * (2 : ℝ) ^ (-(j : ℝ)) * (C_lip * ‖dv₀‖) * ‖dfB.block k‖ := by
    obtain ⟨w₀, hw₀_d, hw₀_n⟩ := hcomm j v₀ hhRep_eq hhRep_lip (dfB.block k)
    exact ⟨w₀, hw₀_d.symm, hw₀_n⟩
  choose w₀ hw₀_d hw₀_n using hcomm_k
  have hblk_zero (j k : ℕ) (hsep : k + L ≤ j ∨ j + L ≤ k) :
      littlewoodPaleyBlock ℂ paperChi j
        ((B.holderL volume (∞ : ℝ≥0∞) p p v₀ (dfB.block k) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) = 0 := by
    rw [littlewoodPaleyBlock_apply, holderL_lsmul_eq_smul]
    rcases hsep with hkj | hjk
    · have hk_out : IsVanishingOn (𝓕 (dfB.block k : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
          (closedBall (0 : ℝ) ((2 : ℝ) ^ k * paperChi.rOut))ᶜ := by
        rw [TauCeti.BesovSpace.coe_block]
        exact isVanishingOn_fourier_littlewoodPaleyBlock paperChi k dfB.toDistr
      have hprod := MeasureTheory.Lp.isVanishingOn_fourier_smul_closedBall (r := p)
        paperChi.rOut_pos.le (mul_pos (pow_pos two_pos k) paperChi.rOut_pos).le hvan_v₀ hk_out
      rw [zero_add] at hprod
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
      refine TemperedDistribution.fourierMultiplierCLM_eq_zero_of_isVanishingOn hprod
        ((tsupport_comp_subset Complex.ofReal_zero _).trans
          ((paperChi.tsupport_inhomogeneousLittlewoodPaley_succ_subset j').trans
            fun ξ hξ hmem ↦ ?_))
      have hsum_le : paperChi.rOut + (2 : ℝ) ^ k * paperChi.rOut ≤
          (2 : ℝ) ^ k * (2 * paperChi.rOut) := by
        nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := k), paperChi.rOut_pos]
      have h2_le : 2 * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (L - 3) * paperChi.rIn)) ≤
          (2 : ℝ) ^ j' * paperChi.rIn := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega))
          paperChi.rIn_pos.le
      nlinarith [hξ.1, h2rOut_le, pow_pos (two_pos (α := ℝ)) k, mem_closedBall_zero_iff.1 hmem,
        paperChi.rIn_pos, paperChi.rOut_pos]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
      set K₁ : Set ℝ := closedBall (0 : ℝ) paperChi.rOut
      set K₂ : Set ℝ := closedBall (0 : ℝ) ((2 : ℝ) ^ (k' + 1) * paperChi.rOut) \
        ball (0 : ℝ) ((2 : ℝ) ^ k' * paperChi.rIn)
      have hK₁ : IsCompact K₁ := isCompact_closedBall 0 _
      have hK₂ : IsCompact K₂ := (isCompact_closedBall 0 _).diff isOpen_ball
      have hk_ann : IsVanishingOn (𝓕 (dfB.block (k' + 1) : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) K₂ᶜ := by
        rw [TauCeti.BesovSpace.coe_block]
        exact isVanishingOn_fourier_littlewoodPaleyBlock_succ paperChi k' dfB.toDistr
      have hprod := MeasureTheory.Lp.isVanishingOn_fourier_smul (r := p) hK₁ hK₂ hvan_v₀ hk_ann
      refine TemperedDistribution.fourierMultiplierCLM_eq_zero_of_isVanishingOn hprod
        ((tsupport_comp_subset Complex.ofReal_zero _).trans
          ((paperChi.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans ?_))
      rintro ξ hξ ⟨x, hx, y, hy, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hξ hx
      have hy_ge : (2 : ℝ) ^ k' * paperChi.rIn ≤ |y| := by
        have hnb := hy.2
        rw [mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at hnb
        exact hnb
      have htri : |y| ≤ |x + y| + |x| := by
        have hsub : y = (x + y) - x := by ring
        calc |y| = |(x + y) - x| := by rw [← hsub]
          _ ≤ |x + y| + |x| := abs_sub (x + y) x
      have h1 : (2 : ℝ) ^ j * paperChi.rOut + paperChi.rOut ≤
          (2 : ℝ) ^ j * (2 * paperChi.rOut) := by
        nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := j), paperChi.rOut_pos]
      have hpow2 : 2 * ((2 : ℝ) ^ j * (2 : ℝ) ^ (L - 3)) ≤ (2 : ℝ) ^ k' := by
        rw [← mul_assoc, ← pow_succ', ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
      nlinarith [h2rOut_le, pow_pos (two_pos (α := ℝ)) j, paperChi.rIn_pos, paperChi.rOut_pos]
  have hlim_v₀ : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ((B.holderL volume (∞ : ℝ≥0∞) p p v₀ (dfB.block k) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)))
      atTop (𝓝 ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v₀ df : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))) := by
    refine (tendsto_holderL_sum_littlewoodPaleyBlock v₀ df).congr fun N ↦ ?_
    rw [map_sum, Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact holderL_toDistr_congr B rfl (by
      rw [coe_block_lpToBesov0CLM, TauCeti.BesovSpace.coe_block, hdfB_d])
  let w : ℕ → Lp ℂ p (volume : Measure ℝ) := fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), w₀ j k
  have hw_eq (j : ℕ) : (w j : 𝓢'(ℝ, ℂ)) =
      littlewoodPaleyBlock ℂ paperChi j
          ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v₀ df : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
        ((B.holderL volume (∞ : ℝ≥0∞) p p v₀ (dfB.block j) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
    have hΔ_eq : littlewoodPaleyBlock ℂ paperChi j
        ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v₀ df : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) =
        ∑ k ∈ Finset.Ico (j - L) (j + L), littlewoodPaleyBlock ℂ paperChi j
          ((B.holderL volume (∞ : ℝ≥0∞) p p v₀ (dfB.block k) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
      refine tendsto_nhds_unique
        ((((littlewoodPaleyBlock ℂ paperChi j).continuous.tendsto _).comp hlim_v₀).congr' ?_)
        tendsto_const_nhds
      filter_upwards [eventually_ge_atTop (j + L)] with N hN
      dsimp only [Function.comp_apply]; rw [map_sum]
      exact (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (by
        have := (Finset.mem_Ico.1 hk).2; omega)) fun k hk hkIco ↦
        hblk_zero j k (by rw [Finset.mem_Ico] at hkIco; omega)).symm
    have hdfj := block_eq_sum_Ico_of_compL_le (le_max_right _ L_lp : L_lp ≤ L) hL_lp dfB j
    dsimp only [w]
    rw [hΔ_eq, hdfj, map_sum, Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (hw₀_d j k).symm
  let bseq : lp (fun _ : ℕ ↦ ℝ) r :=
    (C_comm * C_lip * ‖dv₀‖) • ⟨fun k ↦ ‖dfB.weightedBlocks k‖, (lp.memℓp _).norm⟩
  let win : lp (fun _ : ℕ ↦ ℝ) r :=
    ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), bseq k, (lp.memℓp bseq).sum_Ico_sub_add L⟩
  have hpt (j : ℕ) : (2 : ℝ) ^ (j : ℝ) * ‖w j‖ ≤ win j := by
    change (2 : ℝ) ^ (j : ℝ) * ‖∑ k ∈ Finset.Ico (j - L) (j + L), w₀ j k‖ ≤
      ∑ k ∈ Finset.Ico (j - L) (j + L), (C_comm * C_lip * ‖dv₀‖) * ‖dfB.weightedBlocks k‖
    refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq
      (Finset.mul_sum ..)).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have h2 : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, zero_mul, Real.rpow_zero, one_mul]
    calc (2 : ℝ) ^ (j : ℝ) * ‖w₀ j k‖
        ≤ (2 : ℝ) ^ (j : ℝ) * (C_comm * (2 : ℝ) ^ (-(j : ℝ)) * (C_lip * ‖dv₀‖) * ‖dfB.block k‖) :=
          mul_le_mul_of_nonneg_left (hw₀_n j k) (by positivity)
      _ = ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) *
            ((C_comm * C_lip * ‖dv₀‖) * ‖dfB.block k‖) := by ring
      _ = (C_comm * C_lip * ‖dv₀‖) * ‖dfB.block k‖ := by rw [h2, one_mul]
  have hmem : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (j : ℝ) * ‖w j‖) r :=
    (lp.memℓp win).mono fun j ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt j
  let seq : lp (fun _ : ℕ ↦ ℝ) r := ⟨fun j ↦ (2 : ℝ) ^ (j : ℝ) * ‖w j‖, hmem⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr.out).ne'
  have hseq_norm : ‖seq‖ ≤ C * ‖dv₀‖ * ‖f‖ := by
    have hwin_nn (j : ℕ) : 0 ≤ win j := by
      change 0 ≤ ∑ k ∈ Finset.Ico (j - L) (j + L), (C_comm * C_lip * ‖dv₀‖) * ‖dfB.weightedBlocks k‖
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hbseq_norm : ‖bseq‖ ≤ C_comm * C_lip * ‖dv₀‖ * ‖dfB‖ := by
      dsimp only [bseq]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_abs_weightedBlocks_le dfB) (by positivity)
    calc ‖seq‖ ≤ ‖win‖ := lp.norm_mono hr0 fun j ↦ by
          change ‖(2 : ℝ) ^ (j : ℝ) * ‖w j‖‖ ≤ ‖win j‖
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hwin_nn j)]
          exact hpt j
      _ ≤ 2 * L * ‖bseq‖ := lp.norm_le_of_forall_eq_sum_Ico_sub_add L fun _ ↦ rfl
      _ ≤ 2 * L * (C_comm * C_lip * ‖dv₀‖ * ‖dfB‖) := by gcongr
      _ ≤ 2 * L * (C_comm * C_lip * ‖dv₀‖ * (C_der * ‖f‖)) := by
          gcongr; exact hder f
      _ = C * ‖dv₀‖ * ‖f‖ := by dsimp only [C]; ring
  exact ⟨w, hw_eq, seq, fun _ ↦ rfl, hseq_norm⟩

private lemma commutatorBlock_decomp_of_paraproduct_1d {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    (a_inf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
    (v : TauCeti.BesovSpace ℂ paperChi 0 p r) (U_j : Lp ℂ p (volume : Measure ℝ))
    (S : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)) (L j : ℕ)
    (w : ℕ → Lp ℂ p (volume : Measure ℝ))
    (hv : v.block j = ∑ k ∈ Finset.Ico (j - L) (j + L),
      (lpToBesov0CLM p (v.block k)).block j)
    (hw_d : ∀ k : ℕ,
      littlewoodPaleyBlock ℂ paperChi j
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p
            (S j) (v.block k) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) -
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p
          (S j) ((lpToBesov0CLM p (v.block k)).block j) : Lp ℂ p volume) :
          𝓢'(ℝ, ℂ)) = (w k : 𝓢'(ℝ, ℂ))) :
    let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
    (∑ k ∈ Finset.Ico (j - L) (j + L),
        (lpToBesov0CLM p (B.holderL volume (∞ : ℝ≥0∞) p p (S k) (v.block k))).block
          j) + U_j - B.holderL volume (∞ : ℝ≥0∞) p p a_inf (v.block j) =
      U_j - B.holderL volume (∞ : ℝ≥0∞) p p (a_inf - S j) (v.block j) +
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        ((lpToBesov0CLM p
          (B.holderL volume (∞ : ℝ≥0∞) p p (S k - S j) (v.block k))).block j + w k) := by
  dsimp only
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  let mulL := B.holderL (volume : Measure ℝ) (∞ : ℝ≥0∞) p p
  let toB := lpToBesov0CLM p
  refine lp_eq_of_toDistr_eq ?_
  have hterm_eq (k : ℕ) : (((toB (mulL (S k - S j) (v.block k))).block j + w k : Lp ℂ p volume) :
      𝓢'(ℝ, ℂ)) = ((toB (mulL (S k) (v.block k))).block j : 𝓢'(ℝ, ℂ)) -
      ((mulL (S j) ((toB (v.block k)).block j) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
    rw [Lp.toTemperedDistribution_add, ← hw_d k, TauCeti.BesovSpace.coe_block,
      TauCeti.BesovSpace.coe_block, toDistr_lpToBesov0CLM, toDistr_lpToBesov0CLM,
      map_sub, _root_.sub_apply, Lp.toTemperedDistribution_sub, map_sub]; abel
  have hsum_eq :
      ((∑ k ∈ Finset.Ico (j - L) (j + L), ((toB (mulL (S k - S j) (v.block k))).block j + w k) :
        Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) =
      ((∑ k ∈ Finset.Ico (j - L) (j + L), (toB (mulL (S k) (v.block k))).block j :
        Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) - ((mulL (S j) (v.block j) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
    rw [Lp.toTemperedDistribution_sum, Finset.sum_congr rfl fun k _ ↦ hterm_eq k,
      Finset.sum_sub_distrib, ← Lp.toTemperedDistribution_sum,
      ← Lp.toTemperedDistribution_sum, ← map_sum, ← hv]
  rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_add,
    Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub, hsum_eq, map_sub,
    _root_.sub_apply, Lp.toTemperedDistribution_sub]; abel

private lemma exists_highPass_bony_decomp :
    ∃ C_T C_U : ℝ, 0 ≤ C_T ∧ 0 ≤ C_U ∧
      ∀ {r p p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
        [p₁.HolderTriple p₂ p]
        (v' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
        (v'B : TauCeti.BesovSpace ℂ paperChi 1 p₁ r)
        (dfB : TauCeti.BesovSpace ℂ paperChi 0 p r)
        (df : Lp ℂ p₂ (volume : Measure ℝ)) {K_tail : ℝ},
        0 ≤ K_tail →
        v'B.toDistr = (v' : 𝓢'(ℝ, ℂ)) →
        dfB.toDistr = (df : 𝓢'(ℝ, ℂ)) →
        (∀ N : ℕ, ‖v' - ∑ m ∈ Finset.range N,
          (lpToBesov0CLM (∞ : ℝ≥0∞) v').block m‖ ≤
            K_tail * (2 : ℝ) ^ (-(N : ℝ))) →
        ∃ (T₁ : TauCeti.BesovSpace ℂ paperChi 0 p r)
          (U : TauCeti.BesovSpace ℂ paperChi 1 p r),
          HasSum (fun j : ℕ ↦
            (((lpToBesov0CLM (∞ : ℝ≥0∞) v').lowPass (j - 1) • dfB.block j :
              Lp ℂ p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))) T₁.toDistr ∧
          ‖T₁‖ ≤ C_T * ‖v'‖ * ‖dfB‖ ∧
          ‖U‖ ≤ C_U * ‖df‖ * ‖v'B‖ ∧
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p₂ p₂ v' df :
            Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) = T₁.toDistr + U.toDistr := by
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  obtain ⟨C_T, hCT, hT₁⟩ :=
    TauCeti.BesovSpace.exists_hasSum_lowPass_smul_block_and_norm_le_of_toDistr_eq (F := ℂ)
      paperChi (0 : ℝ) (N := 1) paperChi_rOut_lt_two_mul_rIn
  obtain ⟨C_para, hCpara, hpara⟩ := exists_paraproduct_lp_besov_one
  obtain ⟨C_res, hCres, hres⟩ :=
    TauCeti.BesovSpace.exists_hasSum_block_smul_sum_block_and_norm_le (F := ℂ)
      paperChi (show (0 : ℝ) < (0 : ℝ) + 1 by norm_num) 1
  obtain ⟨K_lp, hK_lp, hlp⟩ := exists_norm_block_lpToBesov0CLM_le
  obtain ⟨K_sum, hK_sum, hlp_sum⟩ := exists_norm_sum_block_lpToBesov0CLM_le
  obtain ⟨C_toB, hCtoB, htoB⟩ := exists_norm_lpToBesov0CLM_le
  set C_U : ℝ := C_para + C_res * C_toB
  refine ⟨C_T, C_U, hCT, by positivity,
    fun {r p p₁ p₂} hr hp hp₁ hp₂ htr v' v'B dfB df K_tail hK_tail hv'B_d hdfB_d hv'tail ↦ ?_⟩
  have : p₂.HolderTriple p₁ p := htr.symm
  have : (∞ : ℝ≥0∞).HolderTriple p₂ p₂ := ⟨by simp⟩
  have : (∞ : ℝ≥0∞).HolderTriple p p := ⟨by simp⟩
  let v'₀ : TauCeti.BesovSpace ℂ paperChi 0 (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
    lpToBesov0CLM (∞ : ℝ≥0∞) v'
  let a_blk : ℕ → Lp ℂ (∞ : ℝ≥0∞) volume := v'₀.block
  let df_B0 : TauCeti.BesovSpace ℂ paperChi 0 p₂ (∞ : ℝ≥0∞) := lpToBesov0CLM p₂ df
  let b_blk : ℕ → Lp ℂ p₂ volume := df_B0.block
  obtain ⟨T₁, hT₁_sum, hT₁_n⟩ :=
    hT₁ (p₁ := (∞ : ℝ≥0∞)) (p₂ := p) (r := p) (q := r) v'₀ (toDistr_lpToBesov0CLM v') dfB
  obtain ⟨U₂, hU₂_lim, hU₂_n⟩ := hpara (p := p) df v'B
  obtain ⟨R₀, hR₀_sum, hR₀_n⟩ :=
    hres (p₁ := p₂) (p₂ := p₁) (r := p) (q := r) (q₁ := (∞ : ℝ≥0∞)) df_B0 v'B
  let R : TauCeti.BesovSpace ℂ paperChi 1 p r :=
    TauCeti.BesovSpace.inclusion ℂ paperChi p (zero_add (1 : ℝ)).ge le_rfl R₀
  have hR_d : R.toDistr = R₀.toDistr := TauCeti.BesovSpace.toDistr_inclusion _ _ _
  let U : TauCeti.BesovSpace ℂ paperChi 1 p r := U₂ + R
  have hU_n : ‖U‖ ≤ C_U * ‖df‖ * ‖v'B‖ := by
    have hR_n : ‖R‖ ≤ C_res * C_toB * ‖df‖ * ‖v'B‖ := by
      calc ‖R‖ ≤ ‖R₀‖ := TauCeti.BesovSpace.norm_inclusion_le _ _ _
        _ ≤ C_res * ‖df_B0‖ * ‖v'B‖ := hR₀_n
        _ ≤ C_res * (C_toB * ‖df‖) * ‖v'B‖ := by
            gcongr; exact htoB df
        _ = C_res * C_toB * ‖df‖ * ‖v'B‖ := by ring
    calc ‖U‖ ≤ ‖U₂‖ + ‖R‖ := norm_add_le _ _
      _ ≤ C_para * ‖df‖ * ‖v'B‖ + C_res * C_toB * ‖df‖ * ‖v'B‖ := add_le_add hU₂_n hR_n
      _ = C_U * ‖df‖ * ‖v'B‖ := by dsimp only [C_U]; ring
  have hbony_eq : ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v' df : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) =
      T₁.toDistr + U.toDistr := by
    have hlhs_lim : Tendsto (fun N : ℕ ↦
        ((v'₀.lowPass N • df_B0.lowPass N : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)))
        atTop (𝓝 ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v' df : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))) := by
      have hmain := tendsto_holderL_sum_littlewoodPaleyBlock v' df
      have herr_norm : Tendsto (fun N : ℕ ↦
          ‖B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ (v' - ∑ k ∈ Finset.range N, a_blk k)
            (∑ m ∈ Finset.range N, b_blk m)‖) atTop (𝓝 0) := by
        refine squeeze_zero
          (g := fun N : ℕ ↦ ‖B‖ * K_tail * (K_sum * ‖df‖) * (2 : ℝ) ^ (-(N : ℝ)))
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
        · have hS_le : ‖∑ m ∈ Finset.range N, b_blk m‖ ≤ K_sum * ‖df‖ := hlp_sum N df
          have h1 := (B.holderL volume (∞ : ℝ≥0∞) p₂ p₂).le_of_opNorm₂_le_of_le B.norm_holderL_le
            (hv'tail N) hS_le
          exact h1.trans_eq (by ring)
        · have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℝ))) atTop (𝓝 0) := by
            refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
              (by positivity) (by norm_num)).congr fun N ↦ ?_
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
          simpa using hpow.const_mul (‖B‖ * K_tail * (K_sum * ‖df‖))
      have herr_td : Tendsto (fun N : ℕ ↦
          ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ (v' - ∑ k ∈ Finset.range N, a_blk k)
            (∑ m ∈ Finset.range N, b_blk m) : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))) atTop (𝓝 0) := by
        have h0 := ((Lp.toTemperedDistributionCLM ℂ volume p₂).continuous.tendsto 0).comp
          (tendsto_zero_iff_norm_tendsto_zero.2 herr_norm)
        simpa only [map_zero, Function.comp_def, Lp.toTemperedDistributionCLM_apply] using h0
      have hsub_lim := hmain.sub herr_td
      rw [sub_zero] at hsub_lim
      refine hsub_lim.congr fun N ↦ ?_
      have hsub : B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ (∑ k ∈ Finset.range N, a_blk k)
            (∑ m ∈ Finset.range N, b_blk m) =
          B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v' (∑ m ∈ Finset.range N, b_blk m) -
          B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ (v' - ∑ k ∈ Finset.range N, a_blk k)
            (∑ m ∈ Finset.range N, b_blk m) := by
        rw [map_sub, _root_.sub_apply, sub_sub_cancel]
      rw [← holderL_lsmul_eq_smul, TauCeti.BesovSpace.lowPass_eq_sum,
        TauCeti.BesovSpace.lowPass_eq_sum, hsub, Lp.toTemperedDistribution_sub]
    have hT₁_lim : Tendsto (fun N : ℕ ↦
        ∑ j ∈ Finset.range N,
          ((v'₀.lowPass (j - 1) • df_B0.block j : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)))
        atTop (𝓝 T₁.toDistr) := by
      refine hT₁_sum.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← holderL_lsmul_eq_smul, ← holderL_lsmul_eq_smul]
      exact holderL_toDistr_congr B rfl (by
        rw [TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block, hdfB_d,
          toDistr_lpToBesov0CLM])
    have hU₂_lim' : Tendsto (fun N : ℕ ↦
        ∑ j ∈ Finset.range N,
          ((v'₀.block j • df_B0.lowPass (j - 1) : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)))
        atTop (𝓝 U₂.toDistr) := by
      refine hU₂_lim.congr fun N ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← holderL_lsmul_eq_smul, ← holderL_lsmul_eq_smul]
      exact holderL_toDistr_congr B (by
        rw [TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block, hv'B_d,
          toDistr_lpToBesov0CLM]) rfl
    have hR_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        ((df_B0.block k • ∑ j ∈ Finset.Icc (k - 1) (k + 1), v'B.block j : Lp ℂ p volume) :
          𝓢'(ℝ, ℂ))) atTop (𝓝 R.toDistr) := by
      rw [hR_d]; exact hR₀_sum.tendsto_sum_nat
    have hcomm_blk (j k : ℕ) :
        ((v'₀.block j • df_B0.block k : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) =
        ((df_B0.block k • v'B.block j : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
      rw [← holderL_lsmul_eq_smul, ← holderL_lsmul_eq_smul]
      ext ψ
      rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
        ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
      refine integral_congr_ae ?_
      filter_upwards [B.coeFn_holder (p := (∞ : ℝ≥0∞)) (q := p₂) (r := p₂) (μ := volume)
          (v'₀.block j) (df_B0.block k),
        B.coeFn_holder (p := p₂) (q := p₁) (r := p) (μ := volume) (df_B0.block k) (v'B.block j),
        lp_ae_eq_of_toDistr_eq (v'₀.block j) (v'B.block j) (by
          rw [TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block,
            toDistr_lpToBesov0CLM, hv'B_d])] with x hx1 hx2 hvx
      rw [hx1, hx2, hvx, ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply]
      simp only [smul_eq_mul]; ring
    let tailLp : ℕ → Lp ℂ p (volume : Measure ℝ) := fun N ↦
      ∑ k ∈ Finset.range N, ∑ j ∈ (Finset.Icc (k - 1) (k + 1)).filter (N ≤ ·),
        df_B0.block k • v'B.block j
    have hres_diff_lim : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range N,
          ((df_B0.block k • ∑ j ∈ Finset.Icc (k - 1) (k + 1), v'B.block j : Lp ℂ p volume) :
            𝓢'(ℝ, ℂ))) -
        (∑ j ∈ Finset.range N,
          ((v'₀.block j • ∑ k ∈ (Finset.range N).filter (fun k ↦ k ≤ j + 1 ∧ j ≤ k + 1),
            df_B0.block k : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)))) atTop (𝓝 0) := by
      have hdiff_eq (N : ℕ) :
          (∑ k ∈ Finset.range N,
            ((df_B0.block k • ∑ j ∈ Finset.Icc (k - 1) (k + 1), v'B.block j : Lp ℂ p volume) :
              𝓢'(ℝ, ℂ))) -
          (∑ j ∈ Finset.range N,
            ((v'₀.block j • ∑ k ∈ (Finset.range N).filter (fun k ↦ k ≤ j + 1 ∧ j ≤ k + 1),
              df_B0.block k : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))) = (tailLp N : 𝓢'(ℝ, ℂ)) := by
        have hswap :
            (∑ j ∈ Finset.range N,
              ((v'₀.block j • ∑ k ∈ (Finset.range N).filter (fun k ↦ k ≤ j + 1 ∧ j ≤ k + 1),
                df_B0.block k : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))) =
            ∑ k ∈ Finset.range N, ∑ j ∈ (Finset.Icc (k - 1) (k + 1)).filter (· < N),
              ((df_B0.block k • v'B.block j : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
          calc (∑ j ∈ Finset.range N,
                ((v'₀.block j • ∑ k ∈ (Finset.range N).filter (fun k ↦ k ≤ j + 1 ∧ j ≤ k + 1),
                  df_B0.block k : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)))
              = ∑ j ∈ Finset.range N,
                  ∑ k ∈ (Finset.range N).filter (fun k ↦ k ≤ j + 1 ∧ j ≤ k + 1),
                    ((df_B0.block k • v'B.block j : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Lp.smul_sum, Lp.toTemperedDistribution_sum]
                  exact Finset.sum_congr rfl fun k _ ↦ hcomm_blk j k
            _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
                  if k ≤ j + 1 ∧ j ≤ k + 1 then
                    ((df_B0.block k • v'B.block j : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) else 0 := by
                  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_filter _ _
            _ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
                  if k ≤ j + 1 ∧ j ≤ k + 1 then
                    ((df_B0.block k • v'B.block j : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) else 0 :=
                  Finset.sum_comm
            _ = ∑ k ∈ Finset.range N, ∑ j ∈ (Finset.Icc (k - 1) (k + 1)).filter (· < N),
                  ((df_B0.block k • v'B.block j : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [← Finset.sum_filter]
                  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                  ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        rw [hswap]
        dsimp only [tailLp]
        rw [Lp.toTemperedDistribution_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Lp.smul_sum, Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sum]
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc (k - 1) (k + 1)) (· < N)
          (fun j ↦ ((df_B0.block k • v'B.block j : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)))
        have hnot : (Finset.Icc (k - 1) (k + 1)).filter (fun j ↦ ¬ j < N) =
            (Finset.Icc (k - 1) (k + 1)).filter (N ≤ ·) := by
          ext j; simp only [Finset.mem_filter, not_lt]
        rw [hnot] at hpart
        exact (eq_sub_of_add_eq' hpart).symm
      have htail_norm : Tendsto (fun N : ℕ ↦ ‖tailLp N‖) atTop (𝓝 0) := by
        have htail_eq (N : ℕ) :
            tailLp N = if N = 0 then 0 else df_B0.block (N - 1) • v'B.block N := by
          rcases N with _ | N'
          · simp [tailLp]
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            dsimp only [tailLp]
            rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ ?_), zero_add]
            · have hfilt : (Finset.Icc (N' - 1) (N' + 1)).filter (N' + 1 ≤ ·) = {N' + 1} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
              rw [hfilt, Finset.sum_singleton]
            · rw [Finset.mem_range] at hk
              exact Finset.sum_eq_zero fun j hj ↦ by
                rw [Finset.mem_filter, Finset.mem_Icc] at hj; omega
        have hbd (N : ℕ) : ‖tailLp N‖ ≤ (K_lp * ‖df‖ * ‖v'B‖) * (2 : ℝ) ^ (-(N : ℝ)) := by
          rw [htail_eq N]
          rcases N with _ | N'
          · simp only [↓reduceIte, norm_zero, CharP.cast_eq_zero, neg_zero, Real.rpow_zero, mul_one]
            positivity
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have h1 : ‖df_B0.block N'‖ ≤ K_lp * ‖df‖ := hlp N' df
            have h2 : ‖v'B.block (N' + 1)‖ ≤ (2 : ℝ) ^ (-((N' + 1 : ℕ) : ℝ)) * ‖v'B‖ := by
              have hb := v'B.rpow_mul_norm_block_le (N' + 1)
              rw [one_mul] at hb
              calc ‖v'B.block (N' + 1)‖
                  = (2 : ℝ) ^ (-((N' + 1 : ℕ) : ℝ)) *
                      ((2 : ℝ) ^ ((N' + 1 : ℕ) : ℝ) * ‖v'B.block (N' + 1)‖) := by
                    rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
                _ ≤ (2 : ℝ) ^ (-((N' + 1 : ℕ) : ℝ)) * ‖v'B‖ :=
                    mul_le_mul_of_nonneg_left hb (by positivity)
            calc ‖df_B0.block N' • v'B.block (N' + 1)‖
                ≤ ‖df_B0.block N'‖ * ‖v'B.block (N' + 1)‖ := Lp.norm_smul_le _ _
              _ ≤ (K_lp * ‖df‖) * ((2 : ℝ) ^ (-((N' + 1 : ℕ) : ℝ)) * ‖v'B‖) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = (K_lp * ‖df‖ * ‖v'B‖) * (2 : ℝ) ^ (-((N' + 1 : ℕ) : ℝ)) := by ring
        have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℝ))) atTop (𝓝 0) := by
          refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
            (by positivity) (by norm_num)).congr fun N ↦ ?_
          rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa using hpow.const_mul _)
      have h0 := ((Lp.toTemperedDistributionCLM ℂ volume p).continuous.tendsto 0).comp
        (tendsto_zero_iff_norm_tendsto_zero.2 htail_norm)
      simpa only [map_zero] using h0.congr fun N ↦ (hdiff_eq N).symm
    have hR_fin_lim : Tendsto (fun N : ℕ ↦
        ∑ j ∈ Finset.range N,
          ((v'₀.block j • ∑ k ∈ (Finset.range N).filter (fun k ↦ k ≤ j + 1 ∧ j ≤ k + 1),
            df_B0.block k : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))) atTop (𝓝 R.toDistr) := by
      have hsub := hR_lim.sub hres_diff_lim
      rw [sub_zero] at hsub
      exact hsub.congr fun N ↦ by abel
    have hrhs_lim : Tendsto (fun N : ℕ ↦
        (∑ j ∈ Finset.range N,
          ((v'₀.lowPass (j - 1) • df_B0.block j : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))) +
        (∑ j ∈ Finset.range N,
          ((v'₀.block j • df_B0.lowPass (j - 1) : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))) +
        (∑ j ∈ Finset.range N,
          ((v'₀.block j • ∑ k ∈ (Finset.range N).filter (fun k ↦ k ≤ j + 1 ∧ j ≤ k + 1),
            df_B0.block k : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ))))
        atTop (𝓝 (T₁.toDistr + U.toDistr)) := by
      simpa only [U, TauCeti.BesovSpace.toDistr_add, add_assoc] using (hT₁_lim.add hU₂_lim').add
        hR_fin_lim
    refine tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun N ↦ ?_)
    have hfin := TauCeti.BesovSpace.lowPass_smul_lowPass (F := ℂ) (r := p₂) 1 N v'₀ df_B0
    have hfin_td := congrArg (fun x : Lp ℂ p₂ volume ↦ (x : 𝓢'(ℝ, ℂ))) hfin
    simpa only [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum] using hfin_td.symm
  exact ⟨T₁, U, hT₁_sum, hT₁_n, hU_n, hbony_eq⟩

private lemma exists_highPass_lowPass_commutator_block_le
    {C_lip C_comm K_lp K_sum : ℝ} (hC_lip : 0 ≤ C_lip) (hC_comm : 0 ≤ C_comm)
    (hK_lp : 0 ≤ K_lp) (hK_sum : 0 ≤ K_sum)
    (hlip : ∀ {R : ℝ}, 0 < R → ∀ (v₀ dv₀ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)),
      IsVanishingOn (𝓕 (v₀ : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ)) (closedBall (0 : ℝ) R)ᶜ →
      ∂_{(1 : ℝ)} (v₀ : 𝓢'(ℝ, ℂ)) = (dv₀ : 𝓢'(ℝ, ℂ)) →
      ∃ h : ℝ → ℂ, (v₀ : ℝ → ℂ) =ᵐ[volume] h ∧
        LipschitzWith ⟨C_lip * ‖dv₀‖, mul_nonneg hC_lip (norm_nonneg _)⟩ h)
    (hcomm : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
      (v₀ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)) {h : ℝ → ℂ} {K : ℝ≥0},
      (v₀ : ℝ → ℂ) =ᵐ[volume] h → LipschitzWith K h → ∀ (g : Lp ℂ p (volume : Measure ℝ)),
      ∃ w : Lp ℂ p (volume : Measure ℝ),
        (w : 𝓢'(ℝ, ℂ)) =
          littlewoodPaleyBlock ℂ paperChi j
            (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v₀ g :
              Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) -
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v₀
            ((lpToBesov0CLM p g).block j) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) ∧
        ‖w‖ ≤ C_comm * (2 : ℝ) ^ (-(j : ℝ)) * (K : ℝ) * ‖g‖)
    (hlp : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp ℂ p (volume : Measure ℝ)),
      ‖(lpToBesov0CLM p f).block j‖ ≤ K_lp * ‖f‖)
    (hlp_sum : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (N : ℕ) (f : Lp ℂ p (volume : Measure ℝ)),
      ‖∑ k ∈ Finset.range N, (lpToBesov0CLM p f).block k‖ ≤ K_sum * ‖f‖)
    {r p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v dvInf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
    (hdv : ∂_{(1 : ℝ)} (v : 𝓢'(ℝ, ℂ)) = (dvInf : 𝓢'(ℝ, ℂ)))
    (dfB : TauCeti.BesovSpace ℂ paperChi 0 p r) (j k : ℕ) :
    let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
    let v' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := v - (lpToBesov0CLM (∞ : ℝ≥0∞) v).block 0
    let S_j : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) :=
      (lpToBesov0CLM (∞ : ℝ≥0∞) v').lowPass (j - 1)
    ∃ w_c : Lp ℂ p (volume : Measure ℝ),
      littlewoodPaleyBlock ℂ paperChi j
          ((B.holderL volume (∞ : ℝ≥0∞) p p S_j (dfB.block k) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) -
        ((B.holderL volume (∞ : ℝ≥0∞) p p S_j
          ((lpToBesov0CLM p (dfB.block k)).block j) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) =
        (w_c : 𝓢'(ℝ, ℂ)) ∧
      ‖w_c‖ ≤ C_comm * (2 : ℝ) ^ (-(j : ℝ)) * (C_lip * K_sum * (1 + K_lp) * ‖dvInf‖) *
        ‖dfB.block k‖ := by
  dsimp only
  have : (∞ : ℝ≥0∞).HolderTriple p p := ⟨by simp⟩
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  set v' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := v - (lpToBesov0CLM (∞ : ℝ≥0∞) v).block 0
  set S_j : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) :=
    (lpToBesov0CLM (∞ : ℝ≥0∞) v').lowPass (j - 1)
  by_cases hj : j < 2
  · have hS0 : S_j = 0 := by
      have hj0 : j - 1 = 0 := by omega
      simp [S_j, hj0, TauCeti.BesovSpace.lowPass_zero_right]
    refine ⟨0, by simp [hS0], by rw [norm_zero]; positivity⟩
  obtain ⟨j'', hj''⟩ : ∃ j'', j = j'' + 2 := ⟨j - 2, by omega⟩
  have hj1 : j - 1 = j'' + 1 := by omega
  have hvan_S : IsVanishingOn (𝓕 (S_j : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
      (closedBall (0 : ℝ) ((2 : ℝ) ^ j'' * paperChi.rOut))ᶜ := by
    dsimp only [S_j]; rw [hj1]
    exact TauCeti.BesovSpace.isVanishingOn_fourier_lowPass_succ (lpToBesov0CLM (∞ : ℝ≥0∞) v') j''
  let g₀ : Lp ℂ (∞ : ℝ≥0∞) volume := (lpToBesov0CLM (∞ : ℝ≥0∞) dvInf).block 0
  have hg₀_d : littlewoodPaleyBlock ℂ paperChi 0 (dvInf : 𝓢'(ℝ, ℂ)) = (g₀ : 𝓢'(ℝ, ℂ)) :=
    (coe_block_lpToBesov0CLM dvInf 0).symm
  have hg₀_n : ‖g₀‖ ≤ K_lp * ‖dvInf‖ := hlp 0 dvInf
  set dv'Inf : Lp ℂ (∞ : ℝ≥0∞) volume := dvInf - g₀
  have hdv'Inf_d : ∂_{(1 : ℝ)} (v' : 𝓢'(ℝ, ℂ)) = (dv'Inf : 𝓢'(ℝ, ℂ)) := by
    dsimp only [v', dv'Inf]
    rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_sub, sub_eq_add_neg,
      LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg, ← sub_eq_add_neg,
      coe_block_lpToBesov0CLM, ← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp,
      hdv, hg₀_d]
  have hdv'Inf_n : ‖dv'Inf‖ ≤ (1 + K_lp) * ‖dvInf‖ := by
    calc ‖dvInf - g₀‖ ≤ ‖dvInf‖ + ‖g₀‖ := norm_sub_le _ _
      _ ≤ ‖dvInf‖ + K_lp * ‖dvInf‖ := add_le_add le_rfl hg₀_n
      _ = (1 + K_lp) * ‖dvInf‖ := by ring
  set gS : Lp ℂ (∞ : ℝ≥0∞) volume :=
    ∑ m ∈ Finset.range (j'' + 1), (lpToBesov0CLM (∞ : ℝ≥0∞) dv'Inf).block m
  have hgS_d : ∂_{(1 : ℝ)} (S_j : 𝓢'(ℝ, ℂ)) = (gS : 𝓢'(ℝ, ℂ)) := by
    dsimp only [S_j, gS]
    rw [hj1, TauCeti.BesovSpace.lowPass_eq_sum, Lp.toTemperedDistribution_sum,
      Lp.toTemperedDistribution_sum, LineDeriv.lineDerivOp_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coe_block_lpToBesov0CLM, coe_block_lpToBesov0CLM,
      ← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp, hdv'Inf_d]
  have hgS_n : ‖gS‖ ≤ K_sum * (1 + K_lp) * ‖dvInf‖ := by
    calc ‖gS‖ ≤ K_sum * ‖dv'Inf‖ := hlp_sum (j'' + 1) dv'Inf
      _ ≤ K_sum * ((1 + K_lp) * ‖dvInf‖) := mul_le_mul_of_nonneg_left hdv'Inf_n hK_sum
      _ = K_sum * (1 + K_lp) * ‖dvInf‖ := by ring
  obtain ⟨hRep, hhRep_eq, hhRep_lip⟩ :=
    hlip (mul_pos (pow_pos two_pos j'') paperChi.rOut_pos) S_j gS hvan_S hgS_d
  obtain ⟨w_c, hwc_d, hwc_n⟩ := hcomm j S_j hhRep_eq hhRep_lip (dfB.block k)
  change ‖w_c‖ ≤ C_comm * (2 : ℝ) ^ (-(j : ℝ)) * (C_lip * ‖gS‖) * ‖dfB.block k‖ at hwc_n
  refine ⟨w_c, hwc_d.symm, hwc_n.trans ?_⟩
  have hM_le : C_lip * ‖gS‖ ≤ C_lip * K_sum * (1 + K_lp) * ‖dvInf‖ := by
    calc C_lip * ‖gS‖ ≤ C_lip * (K_sum * (1 + K_lp) * ‖dvInf‖) :=
          mul_le_mul_of_nonneg_left hgS_n hC_lip
      _ = C_lip * K_sum * (1 + K_lp) * ‖dvInf‖ := by ring
  gcongr

private lemma highPass_bony_block_eq {L : ℕ} (hL6 : 6 ≤ L)
    {r p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
    (dfB : TauCeti.BesovSpace ℂ paperChi 0 p r)
    (T₁ : TauCeti.BesovSpace ℂ paperChi 0 p r)
    (hT₁_sum : HasSum (fun j : ℕ ↦
      (((lpToBesov0CLM (∞ : ℝ≥0∞) v').lowPass (j - 1) • dfB.block j :
        Lp ℂ p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))) T₁.toDistr)
    (j : ℕ) :
    T₁.block j =
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        (lpToBesov0CLM p ((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p
          ((lpToBesov0CLM (∞ : ℝ≥0∞) v').lowPass (k - 1)) (dfB.block k))).block j := by
  have : (∞ : ℝ≥0∞).HolderTriple p p := ⟨by simp⟩
  have horth (k : ℕ) (hsep : j + L ≤ k ∨ k + L ≤ j) :
      littlewoodPaleyBlock ℂ paperChi j
        (((lpToBesov0CLM (∞ : ℝ≥0∞) v').lowPass (k - 1) • dfB.block k : Lp ℂ p volume) :
          𝓢'(ℝ, ℂ)) = 0 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [TauCeti.BesovSpace.lowPass_zero_right, Lp.zero_smul]
    have hvan_k := TauCeti.BesovSpace.isVanishingOn_fourier_lowPass_smul_block (r := p) 1 k
      (lpToBesov0CLM (∞ : ℝ≥0∞) v') dfB
    rw [littlewoodPaleyBlock_apply]
    refine TemperedDistribution.fourierMultiplierCLM_eq_zero_of_isVanishingOn hvan_k
      ((tsupport_comp_subset Complex.ofReal_zero _).trans ?_)
    rcases hsep with hjk | hkj
    · refine (paperChi.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans
        fun ξ hξ hmem ↦ ?_
      have hnb := hmem.2
      rw [mem_ball_zero_iff, not_lt] at hnb
      have hle := mem_closedBall_zero_iff.1 hξ
      have hpow : (2 : ℝ) ^ (j + 6) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_add] at hpow
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
      rw [paperChi_rOut] at hle
      rw [paperChi_rIn, paperChi_rOut] at hnb
      nlinarith
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
      refine (paperChi.tsupport_inhomogeneousLittlewoodPaley_succ_subset j').trans
        fun ξ hξ hmem ↦ ?_
      have hcb := mem_closedBall_zero_iff.1 hmem.1
      have hpow : (2 : ℝ) ^ (k + 5) ≤ (2 : ℝ) ^ j' :=
        pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_add] at hpow
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
      have hge := hξ.1
      rw [paperChi_rOut] at hcb
      rw [paperChi_rIn] at hge
      nlinarith
  refine lp_eq_of_toDistr_eq ?_
  rw [TauCeti.BesovSpace.coe_block, Lp.toTemperedDistribution_sum]
  have hlim_T₁ := hT₁_sum.tendsto_sum_nat
  refine tendsto_nhds_unique
    ((((littlewoodPaleyBlock ℂ paperChi j).continuous.tendsto T₁.toDistr).comp hlim_T₁).congr' ?_)
    tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (j + L)] with N hN
  dsimp only [Function.comp_apply]; rw [map_sum]
  refine (Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hN))
    fun k _ hkIco ↦ ?_).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkIco
    exact horth k (hkIco.elim (fun h ↦ Or.inr (Nat.lt_sub_iff_add_lt.1 h).le) Or.inl)
  · rw [coe_block_lpToBesov0CLM, holderL_lsmul_eq_smul]

private lemma highPass_commutator_ptwise_le {r p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : ℕ) (C_hi2 C_comm C_lip K_sum K_lp K₁ n_dvInf : ℝ)
    (hChi2 : 0 ≤ C_hi2) (hKlp : 0 ≤ K_lp) (hn_dvInf : 0 ≤ n_dvInf)
    (hK1 : K₁ = K_lp * ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ *
        (4 * C_hi2 * (2 : ℝ) ^ ((1 + L : ℕ) : ℝ)) +
      C_comm * C_lip * K_sum * (1 + K_lp))
    (U : TauCeti.BesovSpace ℂ paperChi 1 p r)
    (dfB : TauCeti.BesovSpace ℂ paperChi 0 p r)
    (v' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
    (S : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
    (w_j : Lp ℂ p (volume : Measure ℝ))
    (w_c_j : ℕ → Lp ℂ p (volume : Measure ℝ))
    (j : ℕ)
    (hw_decomp : w_j =
      U.block j -
        (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p (v' - S j) (dfB.block j) +
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        ((lpToBesov0CLM p ((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p
          (S k - S j) (dfB.block k))).block j + w_c_j k))
    (htail_S : ∀ m : ℕ,
      ‖v' - S m‖ ≤ 2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * n_dvInf)
    (hwc_n : ∀ k : ℕ,
      ‖w_c_j k‖ ≤ C_comm * (2 : ℝ) ^ (-(j : ℝ)) * (C_lip * K_sum * (1 + K_lp) * n_dvInf) *
        ‖dfB.block k‖)
    (hlp : ∀ g : Lp ℂ p (volume : Measure ℝ), ‖(lpToBesov0CLM p g).block j‖ ≤ K_lp * ‖g‖) :
    (2 : ℝ) ^ (j : ℝ) * ‖w_j‖ ≤
      ‖U.weightedBlocks j‖ +
      (‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ *
        (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf) * ‖dfB.weightedBlocks j‖ +
      ∑ k ∈ Finset.Ico (j - L) (j + L), (K₁ * n_dvInf) * ‖dfB.weightedBlocks k‖ := by
  have : (∞ : ℝ≥0∞).HolderTriple p p := ⟨by simp⟩
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  let mulL := B.holderL (volume : Measure ℝ) (∞ : ℝ≥0∞) p p
  let toB := lpToBesov0CLM p
  have hB_le (g₁ : Lp ℂ (∞ : ℝ≥0∞) volume) (g₂ : Lp ℂ p volume) :
      ‖mulL g₁ g₂‖ ≤ ‖B‖ * ‖g₁‖ * ‖g₂‖ :=
    mulL.le_of_opNorm₂_le_of_le B.norm_holderL_le le_rfl le_rfl
  rw [hw_decomp]
  have htri : ‖U.block j - mulL (v' - S j) (dfB.block j) +
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        ((toB (mulL (S k - S j) (dfB.block k))).block j + w_c_j k)‖ ≤
      ‖U.block j‖ + ‖mulL (v' - S j) (dfB.block j)‖ +
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        (‖(toB (mulL (S k - S j) (dfB.block k))).block j‖ + ‖w_c_j k‖) := by
    refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_add_le _ _)
  have h2j_cancel : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have ht1 : (2 : ℝ) ^ (j : ℝ) * ‖U.block j‖ = ‖U.weightedBlocks j‖ := by
    rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, one_mul]
  have ht2 : (2 : ℝ) ^ (j : ℝ) * ‖mulL (v' - S j) (dfB.block j)‖ ≤
      (‖B‖ * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf) * ‖dfB.weightedBlocks j‖ := by
    rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, zero_mul, Real.rpow_zero, one_mul]
    calc (2 : ℝ) ^ (j : ℝ) * ‖mulL (v' - S j) (dfB.block j)‖
        ≤ (2 : ℝ) ^ (j : ℝ) * (‖B‖ * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) *
            (2 : ℝ) ^ (-(j : ℝ)) * n_dvInf) * ‖dfB.block j‖) := by
          refine mul_le_mul_of_nonneg_left ((hB_le _ _).trans ?_) (by positivity)
          gcongr; exact htail_S j
      _ = ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) *
            ((‖B‖ * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf) * ‖dfB.block j‖) := by ring
      _ = (‖B‖ * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf) * ‖dfB.block j‖ := by
          rw [h2j_cancel, one_mul]
  have ht3 : (2 : ℝ) ^ (j : ℝ) * ∑ k ∈ Finset.Ico (j - L) (j + L),
        (‖(toB (mulL (S k - S j) (dfB.block k))).block j‖ + ‖w_c_j k‖) ≤
      ∑ k ∈ Finset.Ico (j - L) (j + L), (K₁ * n_dvInf) * ‖dfB.weightedBlocks k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [TauCeti.BesovSpace.norm_weightedBlocks_apply, zero_mul, Real.rpow_zero, one_mul]
    have hk' := Finset.mem_Ico.1 hk
    have hSkSj : ‖S k - S j‖ ≤ 4 * C_hi2 * (2 : ℝ) ^ ((1 + L : ℕ) : ℝ) *
        (2 : ℝ) ^ (-(j : ℝ)) * n_dvInf := by
      have hsub : S k - S j = (v' - S j) - (v' - S k) := by abel
      have hpow_k : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h1 : (j : ℝ) ≤ (k : ℝ) + (L : ℝ) := by exact_mod_cast (by omega : j ≤ k + L)
        linarith
      have h1_le_2L : (1 : ℝ) ≤ (2 : ℝ) ^ (L : ℝ) := Real.one_le_rpow one_le_two (by positivity)
      have h2ML : (2 : ℝ) ^ ((1 + L : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (L : ℝ) := by
        rw [Nat.cast_add, Real.rpow_add two_pos, Nat.cast_one]
      rw [hsub]
      calc ‖(v' - S j) - (v' - S k)‖ ≤ ‖v' - S j‖ + ‖v' - S k‖ := norm_sub_le _ _
        _ ≤ 2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * n_dvInf +
              2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) * n_dvInf :=
            add_le_add (htail_S j) (htail_S k)
        _ ≤ 2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) *
              n_dvInf +
              2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) *
              n_dvInf := by
            refine add_le_add ?_ ?_
            · calc 2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * n_dvInf
                  = (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * n_dvInf) *
                      1 := by ring
                _ ≤ (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * n_dvInf) *
                      (2 : ℝ) ^ (L : ℝ) := mul_le_mul_of_nonneg_left h1_le_2L (by positivity)
                _ = _ := by ring
            · gcongr
        _ = 4 * C_hi2 * (2 : ℝ) ^ ((1 + L : ℕ) : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * n_dvInf := by
            rw [h2ML]; ring
    let g_jk : Lp ℂ p volume := (toB (mulL (S k - S j) (dfB.block k))).block j
    have hg_jk_n : ‖g_jk‖ ≤ K_lp * ‖mulL (S k - S j) (dfB.block k)‖ := hlp _
    have ha_le : (2 : ℝ) ^ (j : ℝ) * ‖g_jk‖ ≤
        K_lp * ‖B‖ * (4 * C_hi2 * (2 : ℝ) ^ ((1 + L : ℕ) : ℝ)) * n_dvInf * ‖dfB.block k‖ := by
      calc (2 : ℝ) ^ (j : ℝ) * ‖g_jk‖
          ≤ (2 : ℝ) ^ (j : ℝ) * (K_lp * (‖B‖ * (4 * C_hi2 * (2 : ℝ) ^ ((1 + L : ℕ) : ℝ) *
              (2 : ℝ) ^ (-(j : ℝ)) * n_dvInf) * ‖dfB.block k‖)) := by
            refine mul_le_mul_of_nonneg_left (hg_jk_n.trans ?_) (by positivity)
            refine mul_le_mul_of_nonneg_left ((hB_le _ _).trans ?_) hKlp
            gcongr
        _ = ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) *
              (K_lp * ‖B‖ * (4 * C_hi2 * (2 : ℝ) ^ ((1 + L : ℕ) : ℝ)) * n_dvInf *
                ‖dfB.block k‖) := by ring
        _ = _ := by rw [h2j_cancel, one_mul]
    have hb_le : (2 : ℝ) ^ (j : ℝ) * ‖w_c_j k‖ ≤
        C_comm * C_lip * K_sum * (1 + K_lp) * n_dvInf * ‖dfB.block k‖ := by
      calc (2 : ℝ) ^ (j : ℝ) * ‖w_c_j k‖
          ≤ (2 : ℝ) ^ (j : ℝ) * (C_comm * (2 : ℝ) ^ (-(j : ℝ)) *
              (C_lip * K_sum * (1 + K_lp) * n_dvInf) * ‖dfB.block k‖) :=
            mul_le_mul_of_nonneg_left (hwc_n k) (by positivity)
        _ = ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ))) *
              (C_comm * C_lip * K_sum * (1 + K_lp) * n_dvInf * ‖dfB.block k‖) := by ring
        _ = _ := by rw [h2j_cancel, one_mul]
    calc (2 : ℝ) ^ (j : ℝ) * (‖g_jk‖ + ‖w_c_j k‖)
        = (2 : ℝ) ^ (j : ℝ) * ‖g_jk‖ + (2 : ℝ) ^ (j : ℝ) * ‖w_c_j k‖ := mul_add _ _ _
      _ ≤ _ := add_le_add ha_le hb_le
      _ = (K₁ * n_dvInf) * ‖dfB.block k‖ := by rw [hK1]; ring
  calc (2 : ℝ) ^ (j : ℝ) * ‖U.block j - mulL (v' - S j) (dfB.block j) +
          ∑ k ∈ Finset.Ico (j - L) (j + L),
            ((toB (mulL (S k - S j) (dfB.block k))).block j + w_c_j k)‖
      ≤ (2 : ℝ) ^ (j : ℝ) * (‖U.block j‖ + ‖mulL (v' - S j) (dfB.block j)‖ +
          ∑ k ∈ Finset.Ico (j - L) (j + L),
            (‖(toB (mulL (S k - S j) (dfB.block k))).block j‖ + ‖w_c_j k‖)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (2 : ℝ) ^ (j : ℝ) * ‖U.block j‖ + (2 : ℝ) ^ (j : ℝ) * ‖mulL (v' - S j) (dfB.block j)‖ +
          (2 : ℝ) ^ (j : ℝ) * ∑ k ∈ Finset.Ico (j - L) (j + L),
            (‖(toB (mulL (S k - S j) (dfB.block k))).block j‖ + ‖w_c_j k‖) := by ring
    _ ≤ _ := add_le_add (add_le_add ht1.le ht2) ht3

private lemma highPass_commutator_lp_norm_le {r p : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)]
    (L : ℕ) (C_U C_hi2 K₁ C_der n_dvInf n_df n_dvB n_f : ℝ)
    (hChi2 : 0 ≤ C_hi2) (hK1 : 0 ≤ K₁)
    (hn_dvInf : 0 ≤ n_dvInf) (hn_df : 0 ≤ n_df) (hn_dvB : 0 ≤ n_dvB) (hn_f : 0 ≤ n_f)
    (U : TauCeti.BesovSpace ℂ paperChi 1 p r)
    (dfB : TauCeti.BesovSpace ℂ paperChi 0 p r)
    (w : ℕ → Lp ℂ p (volume : Measure ℝ))
    (hU_n : ‖U‖ ≤ C_U * n_df * n_dvB)
    (hdfB_n : ‖dfB‖ ≤ C_der * n_f)
    (hpt : ∀ j : ℕ, (2 : ℝ) ^ (j : ℝ) * ‖w j‖ ≤
      ‖U.weightedBlocks j‖ +
      (‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ *
        (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf) * ‖dfB.weightedBlocks j‖ +
      ∑ k ∈ Finset.Ico (j - L) (j + L), (K₁ * n_dvInf) * ‖dfB.weightedBlocks k‖) :
    let C_tail : ℝ :=
      ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ *
        (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * C_der
    let C_win : ℝ := (2 * L : ℝ) * K₁ * C_der
    let C : ℝ := max (C_tail + C_win) C_U
    ∃ seq : lp (fun _ : ℕ ↦ ℝ) r,
      (∀ j : ℕ, seq j = (2 : ℝ) ^ (j : ℝ) * ‖w j‖) ∧
      ‖seq‖ ≤ C * (n_dvInf * n_f + n_df * n_dvB) := by
  dsimp only
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let nB : ℝ := ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖
  set C_tail : ℝ := nB * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * C_der
  set C_win : ℝ := (2 * L : ℝ) * K₁ * C_der
  set C : ℝ := max (C_tail + C_win) C_U
  let dfW : lp (fun _ : ℕ ↦ ℝ) r := ⟨fun j ↦ ‖dfB.weightedBlocks j‖, (lp.memℓp _).norm⟩
  let seqU : lp (fun _ : ℕ ↦ ℝ) r := ⟨fun j ↦ ‖U.weightedBlocks j‖, (lp.memℓp _).norm⟩
  let seqTail : lp (fun _ : ℕ ↦ ℝ) r := (nB * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf) • dfW
  let bseq : lp (fun _ : ℕ ↦ ℝ) r := (K₁ * n_dvInf) • dfW
  let win : lp (fun _ : ℕ ↦ ℝ) r :=
    ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L) (j + L), bseq k, (lp.memℓp bseq).sum_Ico_sub_add L⟩
  let dom : lp (fun _ : ℕ ↦ ℝ) r := seqU + seqTail + win
  have hpt' (j : ℕ) : (2 : ℝ) ^ (j : ℝ) * ‖w j‖ ≤ dom j := hpt j
  have hmem : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (j : ℝ) * ‖w j‖) r :=
    (lp.memℓp dom).mono fun j ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt' j
  refine ⟨⟨fun j ↦ (2 : ℝ) ^ (j : ℝ) * ‖w j‖, hmem⟩, fun _ ↦ rfl, ?_⟩
  have hdom_nn (j : ℕ) : 0 ≤ dom j := by
    have h1 : 0 ≤ seqU j := by change 0 ≤ ‖U.weightedBlocks j‖; positivity
    have h2 : 0 ≤ seqTail j := by
      change 0 ≤ (nB * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf) * ‖dfB.weightedBlocks j‖
      positivity
    have h3 : 0 ≤ win j := by
      change 0 ≤ ∑ k ∈ Finset.Ico (j - L) (j + L), (K₁ * n_dvInf) * ‖dfB.weightedBlocks k‖
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    change 0 ≤ seqU j + seqTail j + win j; linarith
  have hdfW_n : ‖dfW‖ ≤ C_der * n_f := (norm_abs_weightedBlocks_le dfB).trans hdfB_n
  have hseqU_n : ‖seqU‖ ≤ C_U * n_df * n_dvB := (norm_abs_weightedBlocks_le U).trans hU_n
  have hseqTail_n : ‖seqTail‖ ≤ C_tail * n_dvInf * n_f := by
    dsimp only [seqTail]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc nB * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf * ‖dfW‖
        ≤ nB * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * n_dvInf * (C_der * n_f) :=
          mul_le_mul_of_nonneg_left hdfW_n (by positivity)
      _ = C_tail * n_dvInf * n_f := by dsimp only [C_tail]; ring
  have hwin_n : ‖win‖ ≤ C_win * n_dvInf * n_f := by
    have hb_n : ‖bseq‖ ≤ K₁ * n_dvInf * (C_der * n_f) := by
      dsimp only [bseq]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hdfW_n (by positivity)
    calc ‖win‖ ≤ (2 * L : ℝ) * ‖bseq‖ := lp.norm_le_of_forall_eq_sum_Ico_sub_add L fun _ ↦ rfl
      _ ≤ (2 * L : ℝ) * (K₁ * n_dvInf * (C_der * n_f)) :=
          mul_le_mul_of_nonneg_left hb_n (by positivity)
      _ = C_win * n_dvInf * n_f := by dsimp only [C_win]; ring
  calc ‖(⟨fun j ↦ (2 : ℝ) ^ (j : ℝ) * ‖w j‖, hmem⟩ : lp (fun _ : ℕ ↦ ℝ) r)‖
      ≤ ‖dom‖ := lp.norm_mono hr0 fun j ↦ by
        change ‖(2 : ℝ) ^ (j : ℝ) * ‖w j‖‖ ≤ ‖dom j‖
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hdom_nn j)]
        exact hpt' j
    _ ≤ ‖seqU‖ + ‖seqTail‖ + ‖win‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C_U * n_df * n_dvB + C_tail * n_dvInf * n_f + C_win * n_dvInf * n_f :=
        add_le_add (add_le_add hseqU_n hseqTail_n) hwin_n
    _ = (C_tail + C_win) * (n_dvInf * n_f) + C_U * (n_df * n_dvB) := by ring
    _ ≤ C * (n_dvInf * n_f) + C * (n_df * n_dvB) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = C * (n_dvInf * n_f + n_df * n_dvB) := by ring

private lemma exists_besov_commutator_highPass_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r p p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
        [p₁.HolderTriple p₂ p]
        (v dvInf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
        (dvB : TauCeti.BesovSpace ℂ paperChi 0 p₁ r)
        (f : TauCeti.BesovSpace ℂ paperChi 1 p r) (df : Lp ℂ p₂ (volume : Measure ℝ)),
        ∂_{(1 : ℝ)} (v : 𝓢'(ℝ, ℂ)) = (dvInf : 𝓢'(ℝ, ℂ)) →
        dvB.toDistr = (dvInf : 𝓢'(ℝ, ℂ)) →
        ∂_{(1 : ℝ)} f.toDistr = (df : 𝓢'(ℝ, ℂ)) →
        let v' := v - (lpToBesov0CLM (∞ : ℝ≥0∞) v).block 0
        let dfB := besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f
        ∃ w : ℕ → Lp ℂ p (volume : Measure ℝ),
          (∀ j : ℕ, (w j : 𝓢'(ℝ, ℂ)) =
            littlewoodPaleyBlock ℂ paperChi j
                (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p₂ p₂ v' df :
                  Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
              (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v' (dfB.block j) :
                Lp ℂ p volume) : 𝓢'(ℝ, ℂ))) ∧
          ∃ seq : lp (fun _ : ℕ ↦ ℝ) r,
            (∀ j : ℕ, seq j = (2 : ℝ) ^ (j : ℝ) * ‖w j‖) ∧
            ‖seq‖ ≤ C * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) := by
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  obtain ⟨C_hi1, C_hi2, hChi1, hChi2, hhi⟩ := exists_highPass_besov_and_tail_of_deriv
  obtain ⟨C_T, C_U0, hCT, hCU0, hbony⟩ := exists_highPass_bony_decomp
  obtain ⟨C_lip, hC_lip, hlip⟩ := exists_lipschitz_rep_of_isVanishingOn_fourier_1d
  obtain ⟨C_comm, hC_comm, hcomm⟩ := exists_lp_commutator_block_le
  obtain ⟨K_lp, hK_lp, hlp⟩ := exists_norm_block_lpToBesov0CLM_le
  obtain ⟨K_sum, hK_sum, hlp_sum⟩ := exists_norm_sum_block_lpToBesov0CLM_le
  obtain ⟨L_lp, hL_lp⟩ :=
    TemperedDistribution.exists_littlewoodPaleyBlock_compL_eq_zero (E := ℝ) (F := ℂ)
      paperChi paperChi
  obtain ⟨C_der, hC_der, hder⟩ := exists_besov_deriv_norm_le_uniform
  set L : ℕ := max 6 L_lp
  set C_U : ℝ := C_U0 * C_hi1
  set C_tail : ℝ := ‖B‖ * (2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ)) * C_der
  set K₁ : ℝ := K_lp * ‖B‖ * (4 * C_hi2 * (2 : ℝ) ^ ((1 + L : ℕ) : ℝ)) +
    C_comm * C_lip * K_sum * (1 + K_lp)
  set C_win : ℝ := (2 * L : ℝ) * K₁ * C_der
  set C : ℝ := max (C_tail + C_win) C_U
  refine ⟨C, le_max_of_le_right (by positivity),
    fun {r p p₁ p₂} hr hp hp₁ hp₂ htr v dvInf dvB f df hdv hdvB hdf ↦ ?_⟩
  dsimp only
  have : (∞ : ℝ≥0∞).HolderTriple p p := ⟨by simp⟩
  let mulL := B.holderL (volume : Measure ℝ) (∞ : ℝ≥0∞) p p
  let toB := lpToBesov0CLM p
  set v' : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) := v - (lpToBesov0CLM (∞ : ℝ≥0∞) v).block 0
  set dfB := besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f
  have hdfB_d : dfB.toDistr = (df : 𝓢'(ℝ, ℂ)) := by
    dsimp only [dfB]; rw [toDistr_besovDeriv1DCLM, hdf]
  obtain ⟨v'B, hv'B_d, hv'B_n, _, hv'tail⟩ := hhi v dvInf dvB hdv hdvB
  let a_blk : ℕ → Lp ℂ (∞ : ℝ≥0∞) volume := (lpToBesov0CLM (∞ : ℝ≥0∞) v').block
  obtain ⟨T₁, U, hT₁_sum, -, hU_n0, hbony_eq⟩ :=
    hbony v' v'B dfB df (K_tail := 2 * C_hi2 * ‖dvInf‖)
      (by positivity) hv'B_d hdfB_d fun N ↦ (hv'tail N).trans_eq (by ring)
  have hU_n : ‖U‖ ≤ C_U * ‖df‖ * ‖dvB‖ := by
    calc ‖U‖ ≤ C_U0 * ‖df‖ * ‖v'B‖ := hU_n0
      _ ≤ C_U0 * ‖df‖ * (C_hi1 * ‖dvB‖) := by gcongr
      _ = C_U * ‖df‖ * ‖dvB‖ := by dsimp only [C_U]; ring
  let S : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ) :=
    fun k ↦ (lpToBesov0CLM (∞ : ℝ≥0∞) v').lowPass (k - 1)
  have htail_S (j : ℕ) :
      ‖v' - S j‖ ≤ 2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * ‖dvInf‖ := by
    rcases j with _ | j'
    · simp only [S, Nat.zero_sub, TauCeti.BesovSpace.lowPass_zero_right, sub_zero,
        Nat.cast_zero, neg_zero, Real.rpow_zero, Real.rpow_one, mul_one]
      have h0 := hv'tail 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, neg_zero,
        Real.rpow_zero, mul_one] at h0
      calc ‖v'‖ ≤ 2 * C_hi2 * ‖dvInf‖ := h0
        _ ≤ 2 * C_hi2 * 2 * ‖dvInf‖ := by nlinarith [hChi2, norm_nonneg dvInf]
    · simp only [S, Nat.add_sub_cancel, TauCeti.BesovSpace.lowPass_eq_sum]
      have h1 := hv'tail j'
      have hpow : (2 : ℝ) ^ (-(j' : ℝ)) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((j' + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      calc ‖v' - ∑ m ∈ Finset.range j', a_blk m‖
          ≤ 2 * C_hi2 * (2 : ℝ) ^ (-(j' : ℝ)) * ‖dvInf‖ := h1
        _ = 2 * C_hi2 * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((j' + 1 : ℕ) : ℝ)) * ‖dvInf‖ := by
            rw [hpow]; ring
  have hS_lip_comm (j k : ℕ) :=
    exists_highPass_lowPass_commutator_block_le hC_lip hC_comm hK_lp hK_sum
      hlip hcomm hlp hlp_sum v dvInf hdv dfB j k
  choose w_c hwc_d hwc_n using hS_lip_comm
  have hT₁_blk (j : ℕ) := highPass_bony_block_eq (le_max_left 6 L_lp : 6 ≤ L) v' dfB T₁ hT₁_sum j
  let w : ℕ → Lp ℂ p (volume : Measure ℝ) := fun j ↦ T₁.block j + U.block j - mulL v' (dfB.block j)
  have hw_eq (j : ℕ) : (w j : 𝓢'(ℝ, ℂ)) =
      littlewoodPaleyBlock ℂ paperChi j
          ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v' df : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
        ((B.holderL volume (∞ : ℝ≥0∞) p p v' (dfB.block j) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
    dsimp only [w]
    rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_add,
      TauCeti.BesovSpace.coe_block, TauCeti.BesovSpace.coe_block, ← map_add, ← hbony_eq]
  have hw_decomp (j : ℕ) : w j =
      U.block j - mulL (v' - S j) (dfB.block j) +
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        ((toB (mulL (S k - S j) (dfB.block k))).block j + w_c j k) := by
    dsimp only [w]; rw [hT₁_blk j]
    exact commutatorBlock_decomp_of_paraproduct_1d v' dfB (U.block j) S L j (w_c j)
      (block_eq_sum_Ico_of_compL_le (le_max_right 6 L_lp : L_lp ≤ L) hL_lp dfB j) (hwc_d j)
  have hpt (j : ℕ) :=
    highPass_commutator_ptwise_le L C_hi2 C_comm C_lip K_sum K_lp K₁ ‖dvInf‖
      hChi2 hK_lp (norm_nonneg _) rfl U dfB v' S (w j) (w_c j) j
      (hw_decomp j) htail_S (hwc_n j) (fun g ↦ hlp j g)
  obtain ⟨seq, hseq_eq, hseq_norm⟩ :=
    highPass_commutator_lp_norm_le L C_U C_hi2 K₁ C_der ‖dvInf‖ ‖df‖ ‖dvB‖ ‖f‖
      hChi2 (by positivity) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      U dfB w hU_n (hder f) hpt
  exact ⟨w, hw_eq, seq, hseq_eq, hseq_norm⟩

/-- **`ℕ`-indexed 1D Besov commutator estimate**:
there exists a universal constant `C > 0` such that for all `1 ≤ r ≤ ∞`, `1 ≤ p ≤ p₁ ≤ ∞`,
`1 / p₂ = 1 / p - 1 / p₁`, `v ∈ L^∞` with `∂_x v ∈ L^∞ ∩ B^0_{p₁, r}`, and `f ∈ B^1_{p, r}`
with `∂_x f ∈ L^{p₂}`, the dyadic commutators `[Δ_k, v ∂_x] f` (`k : ℕ`) lie in `L^p(ℝ, ℂ)` with
`‖(2^k ‖[Δ_k, v ∂_x] f‖_{L^p})_{k : ℕ}‖_{ℓ^r} ≤ C (‖∂_x v‖_{L^∞} ‖f‖_{B^1_{p,r}} +
‖∂_x f‖_{L^{p₂}} ‖∂_x v‖_{B^0_{p₁,r}})`. -/
theorem exists_besov_commutator_nat_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r p p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
        [p₁.HolderTriple p₂ p]
        (v dvInf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
        (dvB : TauCeti.BesovSpace ℂ paperChi 0 p₁ r)
        (f : TauCeti.BesovSpace ℂ paperChi 1 p r) (df : Lp ℂ p₂ (volume : Measure ℝ)),
        ∂_{(1 : ℝ)} (v : 𝓢'(ℝ, ℂ)) = (dvInf : 𝓢'(ℝ, ℂ)) →
        dvB.toDistr = (dvInf : 𝓢'(ℝ, ℂ)) →
        ∂_{(1 : ℝ)} f.toDistr = (df : 𝓢'(ℝ, ℂ)) →
        let dfB := besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f
        ∃ w : ℕ → Lp ℂ p (volume : Measure ℝ),
          (∀ k : ℕ, (w k : 𝓢'(ℝ, ℂ)) =
            littlewoodPaleyBlock ℂ paperChi k
                (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p₂ p₂ v df :
                  Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
              (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v (dfB.block k) :
                Lp ℂ p volume) : 𝓢'(ℝ, ℂ))) ∧
          ∃ seq : lp (fun _ : ℕ ↦ ℝ) r,
            (∀ k : ℕ, seq k = (2 : ℝ) ^ (k : ℝ) * ‖w k‖) ∧
            ‖seq‖ ≤ C * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) := by
  obtain ⟨C₀, hC₀, hlo⟩ := exists_besov_commutator_lowPass_le
  obtain ⟨C₁, hC₁, hhi⟩ := exists_besov_commutator_highPass_le
  obtain ⟨K_lp, hK_lp, hlp⟩ := exists_norm_block_lpToBesov0CLM_le
  set C : ℝ := C₀ * K_lp + C₁ + 1
  refine ⟨C, by positivity, fun {r p p₁ p₂} hr hp hp₁ hp₂ htr v dvInf dvB f df hdv hdvB hdf ↦ ?_⟩
  dsimp only
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  set v₀ : Lp ℂ (∞ : ℝ≥0∞) volume := (lpToBesov0CLM (∞ : ℝ≥0∞) v).block 0
  set v' : Lp ℂ (∞ : ℝ≥0∞) volume := v - v₀
  set dfB := besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f
  let dv₀ : Lp ℂ (∞ : ℝ≥0∞) volume := (lpToBesov0CLM (∞ : ℝ≥0∞) dvInf).block 0
  have hdv₀_d : littlewoodPaleyBlock ℂ paperChi 0 (dvInf : 𝓢'(ℝ, ℂ)) = (dv₀ : 𝓢'(ℝ, ℂ)) :=
    (coe_block_lpToBesov0CLM dvInf 0).symm
  have hdv₀_n : ‖dv₀‖ ≤ K_lp * ‖dvInf‖ := hlp 0 dvInf
  have hvan_v₀ : IsVanishingOn (𝓕 (v₀ : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
      (closedBall (0 : ℝ) paperChi.rOut)ᶜ := by
    dsimp only [v₀]; rw [coe_block_lpToBesov0CLM]
    simpa using isVanishingOn_fourier_littlewoodPaleyBlock paperChi 0 (v : 𝓢'(ℝ, ℂ))
  have hdv₀_eq : ∂_{(1 : ℝ)} (v₀ : 𝓢'(ℝ, ℂ)) = (dv₀ : 𝓢'(ℝ, ℂ)) := by
    dsimp only [v₀]
    rw [coe_block_lpToBesov0CLM, ← TemperedDistribution.littlewoodPaleyBlock_lineDerivOp,
      hdv, hdv₀_d]
  obtain ⟨w_lo, hw_lo_d, seq_lo, hseq_lo, hseq_lo_n⟩ := hlo v₀ dv₀ f df hvan_v₀ hdv₀_eq hdf
  obtain ⟨w_hi, hw_hi_d, seq_hi, hseq_hi, hseq_hi_n⟩ := hhi v dvInf dvB f df hdv hdvB hdf
  let w : ℕ → Lp ℂ p (volume : Measure ℝ) := fun k ↦ w_lo k + w_hi k
  have hw_eq (k : ℕ) : (w k : 𝓢'(ℝ, ℂ)) =
      littlewoodPaleyBlock ℂ paperChi k
          ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v df : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
        ((B.holderL volume (∞ : ℝ≥0∞) p p v (dfB.block k) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
    have hv_sum : v = v₀ + v' := by dsimp only [v']; abel
    have hhi_k := hw_hi_d k
    change (w_hi k : 𝓢'(ℝ, ℂ)) =
      littlewoodPaleyBlock ℂ paperChi k
          ((B.holderL volume (∞ : ℝ≥0∞) p₂ p₂ v' df : Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
        ((B.holderL volume (∞ : ℝ≥0∞) p p v' (dfB.block k) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) at hhi_k
    dsimp only [w]
    conv_rhs => rw [hv_sum]
    rw [Lp.toTemperedDistribution_add, hw_lo_d k, hhi_k, map_add, _root_.add_apply,
      map_add, _root_.add_apply, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_add,
      map_add]
    abel
  have hpt (k : ℕ) : (2 : ℝ) ^ (k : ℝ) * ‖w k‖ ≤ (seq_lo + seq_hi) k := by
    change (2 : ℝ) ^ (k : ℝ) * ‖w_lo k + w_hi k‖ ≤ seq_lo k + seq_hi k
    rw [hseq_lo k, hseq_hi k, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  have hmem : Memℓp (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℝ) * ‖w k‖) r :=
    (lp.memℓp (seq_lo + seq_hi)).mono fun k ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt k
  let seq : lp (fun _ : ℕ ↦ ℝ) r := ⟨fun k ↦ (2 : ℝ) ^ (k : ℝ) * ‖w k‖, hmem⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr.out).ne'
  have hseq_n : ‖seq‖ ≤ C * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) := by
    have hnn (k : ℕ) : 0 ≤ (seq_lo + seq_hi) k := by
      change 0 ≤ seq_lo k + seq_hi k; rw [hseq_lo k, hseq_hi k]; positivity
    calc ‖seq‖ ≤ ‖seq_lo + seq_hi‖ := lp.norm_mono hr0 fun k ↦ by
          change ‖(2 : ℝ) ^ (k : ℝ) * ‖w k‖‖ ≤ ‖(seq_lo + seq_hi) k‖
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hnn k)]
          exact hpt k
      _ ≤ ‖seq_lo‖ + ‖seq_hi‖ := norm_add_le _ _
      _ ≤ C₀ * ‖dv₀‖ * ‖f‖ + C₁ * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) :=
          add_le_add hseq_lo_n hseq_hi_n
      _ ≤ C₀ * (K_lp * ‖dvInf‖) * ‖f‖ + C₁ * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) := by gcongr
      _ = (C₀ * K_lp + C₁) * (‖dvInf‖ * ‖f‖) + C₁ * (‖df‖ * ‖dvB‖) := by ring
      _ ≤ C * (‖dvInf‖ * ‖f‖) + C * (‖df‖ * ‖dvB‖) := by
          have hC₀K : 0 ≤ C₀ * K_lp := mul_nonneg hC₀ hK_lp
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (mul_le_mul_of_nonneg_right ?_ (by positivity)) <;> (dsimp only [C]; linarith)
      _ = C * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) := by ring
  exact ⟨w, hw_eq, seq, fun _ ↦ rfl, hseq_n⟩

/-- **Integer-indexed 1D Besov commutator estimate**:
there exists a universal constant `C > 0` such that for all `1 ≤ r ≤ ∞`, `1 ≤ p ≤ p₁ ≤ ∞`,
`1 / p₂ = 1 / p - 1 / p₁`, `v ∈ L^∞` with `∂_x v ∈ L^∞ ∩ B^0_{p₁, r}`, and `f ∈ B^1_{p, r}`
with `∂_x f ∈ L^{p₂}`, the integer-indexed dyadic commutators `[Δ_j, v ∂_x] f` (`j : ℤ`, using
`paperBlock j`) lie in `L^p(ℝ, ℂ)` with
`‖(2^j ‖[Δ_j, v ∂_x] f‖_{L^p})_{j : ℤ}‖_{ℓ^r} ≤ C (‖∂_x v‖_{L^∞} ‖f‖_{B^1_{p,r}} +
‖∂_x f‖_{L^{p₂}} ‖∂_x v‖_{B^0_{p₁,r}})`. -/
theorem exists_besov_commutator_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r p p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ p)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
        [p₁.HolderTriple p₂ p]
        (v dvInf : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ))
        (dvB : TauCeti.BesovSpace ℂ paperChi 0 p₁ r)
        (f : TauCeti.BesovSpace ℂ paperChi 1 p r) (df : Lp ℂ p₂ (volume : Measure ℝ)),
        ∂_{(1 : ℝ)} (v : 𝓢'(ℝ, ℂ)) = (dvInf : 𝓢'(ℝ, ℂ)) →
        dvB.toDistr = (dvInf : 𝓢'(ℝ, ℂ)) →
        ∂_{(1 : ℝ)} f.toDistr = (df : 𝓢'(ℝ, ℂ)) →
        let dfB := besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f
        ∃ w : ℤ → Lp ℂ p (volume : Measure ℝ),
          (∀ j : ℤ, (w j : 𝓢'(ℝ, ℂ)) =
            paperBlock j
                (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p₂ p₂ v df :
                  Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
              (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v
                (if j ≤ -2 then 0 else dfB.block (j + 1).toNat) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ))) ∧
          ∃ seq : lp (fun _ : ℤ ↦ ℝ) r,
            (∀ j : ℤ, seq j = (2 : ℝ) ^ (j : ℝ) * ‖w j‖) ∧
            ‖seq‖ ≤ C * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) := by
  obtain ⟨C, hC_pos, hnat⟩ := exists_besov_commutator_nat_le
  refine ⟨C, hC_pos, fun {r p p₁ p₂} hr hp hp₁ hp₂ htr v dvInf dvB f df hdv hdvB hdf ↦ ?_⟩
  dsimp only
  obtain ⟨w_nat, hw_nat_d, seq_nat, hseq_nat, hseq_nat_n⟩ := hnat v dvInf dvB f df hdv hdvB hdf
  let w : ℤ → Lp ℂ p (volume : Measure ℝ) := fun j ↦
    if j ≤ -2 then 0 else w_nat (j + 1).toNat
  have hw_eq (j : ℤ) : (w j : 𝓢'(ℝ, ℂ)) =
      paperBlock j
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p₂ p₂ v df :
            Lp ℂ p₂ volume) : 𝓢'(ℝ, ℂ)) -
        (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v
          (if j ≤ -2 then 0 else
            (besovDeriv1DCLM (sub_self (1 : ℝ)).symm p r f).block (j + 1).toNat) :
          Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
    by_cases hj : j ≤ -2
    · simp only [w, hj, ↓reduceIte, paperBlock_of_le_neg_two hj, zero_apply,
        map_zero, Lp.toTemperedDistribution_zero, sub_self]
    · simp only [w, hj, ↓reduceIte]
      rw [hw_nat_d (j + 1).toNat]
      by_cases hj1 : j = -1
      · subst hj1; simp
      · have hj0 : 0 ≤ j := by omega
        have htoNat : (j + 1).toNat = j.toNat + 1 := by omega
        rw [paperBlock_of_nonneg hj0, htoNat]
  let s : Set ℤ := {j : ℤ | -1 ≤ j}
  have hinj : s.InjOn (fun j : ℤ ↦ (j + 1).toNat) := fun i hi j hj h ↦ by
    simp only [s, Set.mem_ofPred_eq] at hi hj; dsimp only at h; omega
  let halfSeq : lp (fun _ : ℕ ↦ ℝ) r := (1 / 2 : ℝ) • seq_nat
  have hreind_mem : Memℓp (s.indicator (halfSeq ∘ fun j : ℤ ↦ (j + 1).toNat)) r :=
    (lp.memℓp halfSeq).indicator_comp hinj
  have hval_eq (j : ℤ) : (2 : ℝ) ^ (j : ℝ) * ‖w j‖ =
      s.indicator (halfSeq ∘ fun j : ℤ ↦ (j + 1).toNat) j := by
    by_cases hj : -1 ≤ j
    · have hnot : ¬ j ≤ -2 := by omega
      have hmem_s : j ∈ s := hj
      simp only [w, hnot, ↓reduceIte, Set.indicator_of_mem hmem_s, Function.comp_apply, halfSeq,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hseq_nat]
      have hcast : (((j + 1).toNat : ℕ) : ℝ) = (j : ℝ) + 1 := by
        have : (((j + 1).toNat : ℕ) : ℤ) = j + 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast, Real.rpow_add two_pos, Real.rpow_one]; ring
    · have hle : j ≤ -2 := by omega
      have hnot_s : j ∉ s := hj
      simp [w, hle, Set.indicator_of_notMem hnot_s]
  have hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (j : ℝ) * ‖w j‖) r := by
    simpa only [funext hval_eq] using hreind_mem
  let seq : lp (fun _ : ℤ ↦ ℝ) r := ⟨fun j ↦ (2 : ℝ) ^ (j : ℝ) * ‖w j‖, hmem⟩
  have hseq_n : ‖seq‖ ≤ C * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) := by
    calc ‖seq‖ ≤ ‖halfSeq‖ := lp.norm_le_of_forall_eq_indicator_comp hinj hval_eq
      _ = (1 / 2 : ℝ) * ‖seq_nat‖ := by
          dsimp only [halfSeq]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖seq_nat‖ := by linarith [norm_nonneg seq_nat]
      _ ≤ C * (‖dvInf‖ * ‖f‖ + ‖df‖ * ‖dvB‖) := hseq_nat_n
  exact ⟨w, hw_eq, seq, fun _ ↦ rfl, hseq_n⟩

end Papers.arxiv_2204_14151
