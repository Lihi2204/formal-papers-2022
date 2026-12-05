module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticProcess.FbmCameronMartin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2206_12161.SobolevFunctional
public import Papers.arxiv_2206_12161.Weierstrass

import PaperLib.Probability.StochasticProcess.FbmCameronShift
import PaperLib.Probability.StochasticProcess.FbmHolderInclusion
import PaperLib.Probability.StochasticProcess.FbmSmallBall
import Papers.arxiv_2206_12161.HolderEmbedding
import Papers.arxiv_2206_12161.JGrowth
import Papers.arxiv_2206_12161.JGrowthLocal
import Papers.arxiv_2206_12161.RoughLineIntegral
import Papers.arxiv_2206_12161.SobolevEstimates

/-!
# Lower Tail Estimates for the Conditional Variance Functional `I(X)`

Formalizes the membership of the Weierstrass-type path `h_α` in the intrinsic Cameron–Martin
space of fractional Brownian motion (`H ∈ (0, 1/2)`, `α ∈ (H + 1/2, 1)`), the Cameron–Martin
and Kuelbs–Li–Shao small-ball lower tail estimate for the triangular functional `J(X)`, the
almost-sure comparison between `I(X)` and `H (1 - 2H) J(X)` along fractional Brownian paths, and
Proposition `\label{prop:IXLower}` (`\label{eq:IXLower}`) of Boedihardjo–Geng
(`arXiv:2206.12161`) for every `α > H + 1 / 2`, unconditionally under standard Lean axioms.

## Main declarations

* `weierstrassPath_exists_fbmSobolev`: existence of `l : FbmSobolevSpace H hH0 hH1` whose
  Cameron–Martin path agrees with `weierstrassPath α` on `[0, 1]` for `α ∈ (H + 1 / 2, 1)`.
* `weierstrassPath_mem_fbmIntrinsicCM`: membership of `weierstrassPath α` on `[0, 1]` in
  `FbmIntrinsicCM H hH0 hH1` for `α ∈ (H + 1 / 2, 1)`.
* `sobolevTriFunctional_tail_lower`: Weibull-type lower tail bound for `J(X)` for
  `α ∈ (H + 1 / 2, 1)` combining tubular localization, Cameron–Martin shift, and small-ball
  estimates.
* `ae_sobolevVarFunctional_sub_tri_bound`: almost-sure uniform comparison
  `|I(X) - H (1 - 2H) J(X)| ≤ M₀ ^ 2` along fractional Brownian sample paths.
* `sobolevVarFunctional_tail_lower`: Proposition `\label{prop:IXLower}` (`\label{eq:IXLower}`),
  giving `P(I(X) > λ) ≥ C₁ exp(-C₂ λ^(2α / (1 - 2H)))` for all large `λ` and every
  `α > H + 1 / 2`.

## Source correspondence (`main.tex`)

* Section 3.2.2 (`h_α ∈ \bar{\mathcal{H}}`): `weierstrassPath_exists_fbmSobolev`,
  `weierstrassPath_mem_fbmIntrinsicCM`.
* Proof of Proposition `\label{prop:IXLower}` (lines 1229–1274):
  `sobolevTriFunctional_tail_lower`.
* Remark `\label{rem:IJEquiv}` (lines 627–631): `ae_sobolevVarFunctional_sub_tri_bound`.
* Proposition `\label{prop:IXLower}`, `\label{eq:IXLower}` (lines 569–577):
  `sobolevVarFunctional_tail_lower`.

-/

public section

namespace Papers.arxiv_2206_12161

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology NNReal ENNReal RealInnerProductSpace

/-! ### Weierstrass path in the fractional Brownian Cameron–Martin space -/

section WeierstrassCM

/-- For `0 < H < 1 / 2` and `H + 1 / 2 < α < 1`, the Weierstrass-type path `weierstrassPath α`
on `[0, 1]` is realized as the Cameron–Martin path `fbmCMPath l` of an element
`l : FbmSobolevSpace H hH0 hH1`. -/
theorem weierstrassPath_exists_fbmSobolev {H α : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α) (hα1 : α < 1) :
    ∃ l : FbmSobolevSpace H hH0 hH1,
      ∀ (t : ℝ≥0) (ht : t ≤ 1),
        fbmCMPath l ⟨t, zero_le, ht⟩ = weierstrassPath α (t : ℝ) := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨L, hL, hhold⟩ := hasFiniteHolder01_weierstrassPath hα_pos hα1
  obtain ⟨l, hl⟩ := FbmSobolevSpace.exists_inner_indicator_eq_of_holder
    hH0 hH1 hα0 hα1.le hL (weierstrassPath_zero α) hhold
  refine ⟨l, fun t ht ↦ ?_⟩
  rw [fbmCMPath_apply]
  exact hl t ht

/-- For `0 < H < 1 / 2` and `H + 1 / 2 < α < 1`, the restriction of `weierstrassPath α` to
`[0, 1]` belongs to the intrinsic Cameron–Martin Hilbert space `FbmIntrinsicCM H hH0 hH1`. -/
theorem weierstrassPath_mem_fbmIntrinsicCM {H α : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α) (hα1 : α < 1) :
    ∃ h : FbmIntrinsicCM H hH0 hH1,
      ∀ (t : ℝ≥0) (ht : t ≤ 1),
        h ⟨t, zero_le, ht⟩ = weierstrassPath α (t : ℝ) := by
  obtain ⟨l, hl⟩ := weierstrassPath_exists_fbmSobolev hH0 hH1 hα0 hα1
  refine ⟨fbmCMIso hH0 hH1 l, fun t ht ↦ ?_⟩
  rw [FbmIntrinsicCM.coe_apply, fbmCMIso_toFun]
  exact hl t ht

end WeierstrassCM

/-! ### Lower tail estimate for the triangular functional `J(X)` -/

section TriTailLower

/-- Helper: intersecting a set with an almost-sure event preserves `P.real`. -/
private lemma measureReal_inter_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S E : Set Ω} (hE : ∀ᵐ ω ∂P, ω ∈ E) :
    P.real (S ∩ E) = P.real S := by
  have h_ae : (S ∩ E : Set Ω) =ᵐ[P] S := by
    filter_upwards [hE] with ω hω
    simp [hω]
  simp only [Measure.real, measure_congr h_ae]

/-- Lower tail estimate for the triangular fractional Sobolev functional `J(X)`: for a fractional
Brownian motion `X` with Hurst parameter `H ∈ (1 / 4, 1 / 2)`, `α ∈ (H + 1 / 2, 1)`, and a
`C²` function `φ` with uniformly bounded value and first two derivatives satisfying uniform
non-degeneracy of `φ'`, there exist `C₁ > 0`, `C₂ > 0`, and `lam₀ > 0` such that
`C₁ * exp (-C₂ * lam ^ (2 * α / (1 - 2 * H))) ≤ P.real {ω | lam < J(X ω)}` for all
`lam ≥ lam₀`. -/
theorem sobolevTriFunctional_tail_lower
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {H α M₀ M₁ M₂ r η : ℝ}
    (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α) (hα1 : α < 1)
    (hX : IsFractionalBrownianMotion H X P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∀ y : ℝ, |φ y| ≤ M₀) (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂)
    (hr : 0 < r) (hη : 0 < η)
    (hnondeg : ∀ x : ℝ, ∃ y ∈ Icc x (x + r), η ≤ |deriv φ y|) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ lam₀ > 0, ∀ lam : ℝ, lam₀ ≤ lam →
      C₁ * Real.exp (-C₂ * lam ^ (2 * α / (1 - 2 * H))) ≤
        P.real {ω | lam < sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hH_pos : 0 < H := by linarith
  have hα_pos : 0 < α := by linarith
  have h12H : 0 < 1 - 2 * H := by linarith
  obtain ⟨δ, ε, σ, β, hδ0, hδ1, hδH, hε0, hε1, hεδ, hσ_low, hσ_high, hβ_low, hβ_high⟩ :=
    exists_localisation_params hH0 hH1 hα0
  have hγ : 0 < H - δ := sub_pos.mpr hδH
  obtain ⟨C_loc, hC_loc, lam_loc, hlam_loc_ge1, hloc⟩ :=
    sobolevTriFunctional_localisation hH0 hH1 hα0 hα1 hδ0 hδ1 hε0 hε1
      hσ_low hσ_high hβ_low hβ_high hφ hM₀ hM₁ hM₂ hr hη hnondeg
  obtain ⟨l_α, hl_α⟩ := weierstrassPath_exists_fbmSobolev hH_pos hH1 hα0 hα1
  obtain ⟨C_δ, hC_δ, hsb⟩ := hX.smallBall_holder_pointwise hδ0 hδH
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 := hX.eval_zero_ae_eq_zero hH_pos
  set A : ℝ := ‖l_α‖ ^ 2 / 2 + C_δ
  have hA_pos : 0 < A := add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) zero_le_two) hC_δ
  -- First establish the Gaussian-in-`s` lower bound for `J(X) > C_loc * s ^ ((1 - 2H) / α)`.
  have hscale : ∀ s : ℝ, lam_loc ≤ s →
      (1 / 2 : ℝ) * Real.exp (-A * s ^ 2) ≤
        P.real {ω | C_loc * s ^ ((1 - 2 * H) / α) <
          sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)} := by
    intro s hs
    have hs1 : 1 ≤ s := hlam_loc_ge1.trans hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    set x : ℝ := s ^ (-ε / δ)
    have hx0 : 0 < x := Real.rpow_pos_of_pos hs0 _
    have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)
    have hxδ : x ^ δ = s ^ (-ε) := by
      rw [← Real.rpow_mul hs0.le, div_mul_cancel₀ _ hδ0.ne']
    have hdivx : -C_δ / x = -C_δ * s ^ (ε / δ) := by
      dsimp only [x]
      rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le, neg_div, neg_neg]
    have hsb_s : Real.exp (-C_δ * s ^ (ε / δ)) ≤
        P.real {ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Icc (0 : ℝ) 1) ∧
          ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
            |X t₂.toNNReal ω - X t₁.toNNReal ω| ≤ s ^ (-ε) * |t₂ - t₁| ^ (H - δ)} := by
      simpa only [hdivx, hxδ] using hsb x hx0 hx1
    have hcm := fbm_cameronMartin_shift_holderBall_lower hH_pos hH1 hX (s • l_α) hγ (s ^ (-ε))
    have hnorm_smul : -(‖s • l_α‖ ^ 2) / 2 = -(‖l_α‖ ^ 2 / 2) * s ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]; ring
    have hexp_le : Real.exp (-A * s ^ 2) ≤
        Real.exp (-(‖s • l_α‖ ^ 2) / 2) * Real.exp (-C_δ * s ^ (ε / δ)) := by
      rw [hnorm_smul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hpow_le : s ^ (ε / δ) ≤ s ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1 hεδ.le
      rw [Real.rpow_two] at hpow_le
      dsimp only [A]
      nlinarith
    set S : Set Ω :=
      {ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Icc (0 : ℝ) 1) ∧
        ∀ t₁ (ht₁ : t₁ ∈ Icc (0 : ℝ) 1), ∀ t₂ (ht₂ : t₂ ∈ Icc (0 : ℝ) 1),
          |(X t₂.toNNReal ω -
              fbmCMPath (s • l_α) ⟨t₂.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr ht₂.2⟩) -
           (X t₁.toNNReal ω -
              fbmCMPath (s • l_α) ⟨t₁.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr ht₁.2⟩)| ≤
            s ^ (-ε) * |t₂ - t₁| ^ (H - δ)}
    have hS_lower : (1 / 2 : ℝ) * Real.exp (-A * s ^ 2) ≤ P.real S := by
      calc (1 / 2 : ℝ) * Real.exp (-A * s ^ 2)
          ≤ (1 / 2 : ℝ) *
              (Real.exp (-(‖s • l_α‖ ^ 2) / 2) * Real.exp (-C_δ * s ^ (ε / δ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = (1 / 2 : ℝ) * Real.exp (-(‖s • l_α‖ ^ 2) / 2) * Real.exp (-C_δ * s ^ (ε / δ)) := by
            ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (-(‖s • l_α‖ ^ 2) / 2) *
              P.real {ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Icc (0 : ℝ) 1) ∧
                ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
                  |X t₂.toNNReal ω - X t₁.toNNReal ω| ≤ s ^ (-ε) * |t₂ - t₁| ^ (H - δ)} :=
            mul_le_mul_of_nonneg_left hsb_s (by positivity)
        _ ≤ P.real S := hcm
    have hsub : S ∩ {ω | X 0 ω = 0} ⊆
        {ω | C_loc * s ^ ((1 - 2 * H) / α) <
          sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)} := by
      rintro ω ⟨hωS, hω0⟩
      have hcm_eq : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
          fbmCMPath (s • l_α) ⟨t.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩ =
            s * weierstrassPath α t := by
        intro t ht
        rw [fbmCMPath_smul]
        change s * fbmCMPath l_α ⟨t.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩ = _
        rw [hl_α t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2), Real.coe_toNNReal t ht.1]
      have hinc : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          |(X t₂.toNNReal ω - s * weierstrassPath α t₂) -
            (X t₁.toNNReal ω - s * weierstrassPath α t₁)| ≤ s ^ (-ε) * |t₂ - t₁| ^ (H - δ) := by
        intro t₁ ht₁ t₂ ht₂
        have h := hωS.2 t₁ ht₁ t₂ ht₂
        rwa [hcm_eq t₂ ht₂, hcm_eq t₁ ht₁] at h
      have hhol : HasFiniteHolder01 (H - δ)
          (fun t ↦ X t.toNNReal ω - s * weierstrassPath α t) :=
        ⟨s ^ (-ε), Real.rpow_nonneg hs0.le _, hinc⟩
      have hsem : holderSeminorm01 (H - δ)
          (fun t ↦ X t.toNNReal ω - s * weierstrassPath α t) ≤ s ^ (-ε) :=
        holderSeminorm01_le hinc
      have hzero : X (0 : ℝ).toNNReal ω = 0 := by
        simpa only [Real.toNNReal_zero] using (mem_ofPred_eq.mp hω0)
      exact hloc s hs (fun t ↦ X t.toNNReal ω) hωS.1 hzero hhol hsem
    calc (1 / 2 : ℝ) * Real.exp (-A * s ^ 2)
        ≤ P.real S := hS_lower
      _ = P.real (S ∩ {ω | X 0 ω = 0}) := (measureReal_inter_ae_eq hX0).symm
      _ ≤ P.real {ω | C_loc * s ^ ((1 - 2 * H) / α) <
            sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)} :=
          measureReal_mono hsub
  -- Change variables `lam = C_loc * s ^ ((1 - 2H) / α)`.
  set C₂ : ℝ := A * C_loc ^ (-(2 * α / (1 - 2 * H)))
  set lam₀ : ℝ := C_loc * lam_loc ^ ((1 - 2 * H) / α)
  have hlam_loc_pos : 0 < lam_loc := lt_of_lt_of_le zero_lt_one hlam_loc_ge1
  have hC₂_pos : 0 < C₂ := mul_pos hA_pos (Real.rpow_pos_of_pos hC_loc _)
  have hlam₀_pos : 0 < lam₀ := mul_pos hC_loc (Real.rpow_pos_of_pos hlam_loc_pos _)
  refine ⟨1 / 2, by norm_num, C₂, hC₂_pos, lam₀, hlam₀_pos, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀_pos hlam
  set s : ℝ := (lam / C_loc) ^ (α / (1 - 2 * H))
  have hs_ge : lam_loc ≤ s := by
    have hdiv : lam_loc ^ ((1 - 2 * H) / α) ≤ lam / C_loc := by
      rw [le_div_iff₀ hC_loc, mul_comm]
      exact hlam
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hlam_loc_pos.le _) hdiv
      (div_pos hα_pos h12H).le
    rwa [← Real.rpow_mul hlam_loc_pos.le,
      show (1 - 2 * H) / α * (α / (1 - 2 * H)) = 1 by field_simp, Real.rpow_one] at hpow
  have hlam_eq : C_loc * s ^ ((1 - 2 * H) / α) = lam := by
    dsimp only [s]
    rw [← Real.rpow_mul (div_pos hlam_pos hC_loc).le,
      show α / (1 - 2 * H) * ((1 - 2 * H) / α) = 1 by field_simp,
      Real.rpow_one, mul_div_cancel₀ _ hC_loc.ne']
  have hexp_eq : -A * s ^ 2 = -C₂ * lam ^ (2 * α / (1 - 2 * H)) := by
    have hs2 : s ^ 2 = C_loc ^ (-(2 * α / (1 - 2 * H))) * lam ^ (2 * α / (1 - 2 * H)) := by
      dsimp only [s]
      rw [← Real.rpow_two, ← Real.rpow_mul (div_pos hlam_pos hC_loc).le,
        show α / (1 - 2 * H) * 2 = 2 * α / (1 - 2 * H) by ring,
        Real.div_rpow hlam_pos.le hC_loc.le, div_eq_mul_inv, ← Real.rpow_neg hC_loc.le, mul_comm]
    rw [hs2]
    dsimp only [C₂]
    ring
  simpa only [hlam_eq, hexp_eq] using hscale s hs_ge

end TriTailLower

/-! ### Proposition `prop:IXLower`: lower tail estimate for `I(X)` -/

section VarTailLower

/-- Along almost every sample path of a fractional Brownian motion `X` with Hurst parameter
`H ∈ (1 / 4, 1 / 2)`, the variance functional `I(X)` and triangular functional `J(X)` satisfy
`|I(X) - H (1 - 2H) J(X)| ≤ M₀ ^ 2` for every `φ ∈ C²` with `|φ| ≤ M₀` and `|φ'| ≤ M₁`. -/
theorem ae_sobolevVarFunctional_sub_tri_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∀ y : ℝ, |φ y| ≤ M₀) (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁) :
    ∀ᵐ ω ∂P,
      |sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) -
        H * (1 - 2 * H) * sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)| ≤ M₀ ^ 2 := by
  have hH_pos : 0 < H := by linarith
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (φ 0)).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (deriv φ 0)).trans (hM₁ 0)
  let γ : ℝ≥0 := ⟨(1 / 4 + H) / 2, by linarith⟩
  have hγ0 : 0 < (γ : ℝ) := by change (0 : ℝ) < (1 / 4 + H) / 2; linarith
  have hγH : (γ : ℝ) < H := by change (1 / 4 + H) / 2 < H; linarith
  have hγ_low : 1 / 2 - H < (γ : ℝ) := by change 1 / 2 - H < (1 / 4 + H) / 2; linarith
  filter_upwards [hX.ae_continuous, hX.ae_fbmHolderNorm01_lt_top hγ0 hγH] with ω hcont hhol_lt
  have hcont_r : Continuous (fun t : ℝ ↦ X t.toNNReal ω) := hcont.comp continuous_real_toNNReal
  have hcont_φx : Continuous (fun t : ℝ ↦ φ (X t.toNNReal ω)) := hφ.continuous.comp hcont_r
  have hmeas_Icc :
      AEStronglyMeasurable (φ ∘ fun t : ℝ ↦ X t.toNNReal ω) (volume.restrict (Icc (0 : ℝ) 1)) :=
    hcont_φx.aestronglyMeasurable
  have hmeas_Ioo :
      AEStronglyMeasurable (fun t : ℝ ↦ φ (X t.toNNReal ω)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hcont_φx.aestronglyMeasurable
  rw [fbmHolderNorm01_def] at hhol_lt
  obtain ⟨L, hL, hx_hol⟩ :=
    (hasFiniteHolder01_iff_eHolderNorm_lt_top γ (fun t : ℝ ↦ X t.toNNReal ω)).mpr hhol_lt
  have hφx_hol : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |(φ ∘ fun u : ℝ ↦ X u.toNNReal ω) t - (φ ∘ fun u : ℝ ↦ X u.toNNReal ω) s| ≤
        (M₁ * L) * |t - s| ^ (γ : ℝ) := by
    intro s hs t ht
    calc |φ (X t.toNNReal ω) - φ (X s.toNNReal ω)|
        ≤ M₁ * |X t.toNNReal ω - X s.toNNReal ω| := contDiff_two_lip hφ hM₁ _ _
      _ ≤ M₁ * (L * |t - s| ^ (γ : ℝ)) := mul_le_mul_of_nonneg_left (hx_hol s hs t ht) hM₁_nn
      _ = (M₁ * L) * |t - s| ^ (γ : ℝ) := by ring
  have hint_full := integrable_sobolevVarFunctional_kernel_ofHolder hH_pos hH1 hγ_low
    hM₀_nn (mul_nonneg hM₁_nn hL) hmeas_Icc (fun t _ ↦ hM₀ _) hφx_hol
  have hint_Ioo : IntegrableOn
      (fun p : ℝ × ℝ ↦
        (φ (X p.1.toNNReal ω) - φ (X p.2.toNNReal ω)) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    refine hint_full.integrableOn.congr_fun ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    simp only [Set.indicator_of_mem (Ioo_subset_Icc_self ht),
      Set.indicator_of_mem (Ioo_subset_Icc_self hs)]
  exact sobolevVarFunctional_sub_tri_bound hH_pos hH1 hM₀ hmeas_Ioo hint_Ioo

/-- Lower tail estimate for the conditional variance functional `I(X)` for every `α > H + 1 / 2`:
for a fractional Brownian motion `X` with Hurst parameter `H ∈ (1 / 4, 1 / 2)` and a `C²`
function `φ` with bounded value and first two derivatives satisfying uniform non-degeneracy of
`φ'`, there exist `C₁ > 0`, `C₂ > 0`, and `lam₀ > 0` such that
`C₁ * exp (-C₂ * lam ^ (2 * α / (1 - 2 * H))) ≤ P.real {ω | lam < I(X ω)}` for all
`lam ≥ lam₀`. -/
theorem sobolevVarFunctional_tail_lower
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {H α M₀ M₁ M₂ r η : ℝ}
    (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α)
    (hX : IsFractionalBrownianMotion H X P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∀ y : ℝ, |φ y| ≤ M₀) (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂)
    (hr : 0 < r) (hη : 0 < η)
    (hnondeg : ∀ x : ℝ, ∃ y ∈ Icc x (x + r), η ≤ |deriv φ y|) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ lam₀ > 0, ∀ lam : ℝ, lam₀ ≤ lam →
      C₁ * Real.exp (-C₂ * lam ^ (2 * α / (1 - 2 * H))) ≤
        P.real {ω | lam < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hH_pos : 0 < H := by linarith
  have h12H : 0 < 1 - 2 * H := by linarith
  have hc_pos : 0 < H * (1 - 2 * H) := mul_pos hH_pos h12H
  -- Choose `α' ∈ (H + 1 / 2, 1)` with `α' ≤ α` so both `α < 1` and `α ≥ 1` are covered uniformly.
  set α' : ℝ := min α ((H + 1 / 2 + 1) / 2)
  have hα'0 : H + 1 / 2 < α' := lt_min hα0 (by linarith)
  have hα'1 : α' < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hα'_le : α' ≤ α := min_le_left _ _
  have hα'_pos : 0 < α' := by linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, lamJ₀, hlamJ₀, hJ⟩ :=
    sobolevTriFunctional_tail_lower hH0 hH1 hα'0 hα'1 hX hφ hM₀ hM₁ hM₂ hr hη hnondeg
  have hIJ_ae := ae_sobolevVarFunctional_sub_tri_bound hH0 hH1 hX hφ hM₀ hM₁
  set c : ℝ := H * (1 - 2 * H)
  set p' : ℝ := 2 * α' / (1 - 2 * H)
  set p : ℝ := 2 * α / (1 - 2 * H)
  have hp'_pos : 0 < p' := div_pos (by linarith) h12H
  have hp'_le_p : p' ≤ p := div_le_div_of_nonneg_right (by linarith) h12H.le
  set C₂' : ℝ := C₂ * (2 / c) ^ p'
  have hC₂'_pos : 0 < C₂' := mul_pos hC₂ (Real.rpow_pos_of_pos (div_pos two_pos hc_pos) _)
  set lam₀ : ℝ := max (max 1 (M₀ ^ 2)) (c * lamJ₀)
  have hlam₀_ge1 : 1 ≤ lam₀ := (le_max_left 1 (M₀ ^ 2)).trans (le_max_left _ _)
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le zero_lt_one hlam₀_ge1
  refine ⟨C₁, hC₁, C₂', hC₂'_pos, lam₀, hlam₀_pos, fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := hlam₀_ge1.trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hM0_le : M₀ ^ 2 ≤ lam := ((le_max_right 1 (M₀ ^ 2)).trans (le_max_left _ _)).trans hlam
  have hcJ_le : c * lamJ₀ ≤ lam := (le_max_right _ _).trans hlam
  set μ : ℝ := (lam + M₀ ^ 2) / c
  have hμ_ge : lamJ₀ ≤ μ := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    linarith [sq_nonneg M₀]
  have hμ_nn : 0 ≤ μ := (hlamJ₀.le).trans hμ_ge
  have hμ_le : μ ≤ (2 / c) * lam := by
    dsimp only [μ]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc_pos]
    linarith
  have hpow_le : μ ^ p' ≤ (2 / c) ^ p' * lam ^ p := by
    calc μ ^ p'
        ≤ ((2 / c) * lam) ^ p' := Real.rpow_le_rpow hμ_nn hμ_le hp'_pos.le
      _ = (2 / c) ^ p' * lam ^ p' := Real.mul_rpow (div_pos two_pos hc_pos).le hlam_pos.le
      _ ≤ (2 / c) ^ p' * lam ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlam1 hp'_le_p)
            (Real.rpow_nonneg (div_pos two_pos hc_pos).le _)
  set E : Set Ω :=
    {ω | |sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω) -
        c * sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)| ≤ M₀ ^ 2}
  have hsub : {ω | μ < sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)} ∩ E ⊆
      {ω | lam < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)} := by
    rintro ω ⟨hωJ, hωE⟩
    have hmul : lam + M₀ ^ 2 < c * sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω) := by
      have := mul_lt_mul_of_pos_left hωJ hc_pos
      rwa [show c * μ = lam + M₀ ^ 2 by dsimp only [μ]; exact mul_div_cancel₀ _ hc_pos.ne'] at this
    have habs := (abs_sub_le_iff.mp (mem_ofPred_eq.mp hωE)).2
    change lam < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)
    linarith
  calc C₁ * Real.exp (-C₂' * lam ^ p)
      ≤ C₁ * Real.exp (-C₂ * μ ^ p') := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le
        dsimp only [C₂']
        nlinarith
    _ ≤ P.real {ω | μ < sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)} := hJ μ hμ_ge
    _ = P.real ({ω | μ < sobolevTriFunctional H φ (fun t ↦ X t.toNNReal ω)} ∩ E) :=
        (measureReal_inter_ae_eq hIJ_ae).symm
    _ ≤ P.real {ω | lam < sobolevVarFunctional H φ (fun t ↦ X t.toNNReal ω)} :=
        measureReal_mono hsub

end VarTailLower

end Papers.arxiv_2206_12161
