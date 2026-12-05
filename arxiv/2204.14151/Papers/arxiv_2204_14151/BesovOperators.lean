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

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Papers.arxiv_2204_14151.EquationsAndFlow
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.ProductSpectrum
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Besov Operators, High-Pass Truncation, and Paraproduct Bridges (`TauCeti` v4.36.0)

Paper-local `TauCeti` adapters for `arXiv:2204.14151`, providing continuous Besov embeddings,
1D spatial differentiation, single-block truncation, the 1D Bernstein Lipschitz representative,
and spectral, commutator, and paraproduct helpers.

## Main declarations

* `Papers.arxiv_2204_14151.lpToBesov0CLM`: continuous embedding `L^p(ℝ, ℂ) →L[ℂ] B^0_{p,∞}(ℝ)`
  via `littlewoodPaleyBlock`, with uniform norm bounds.
* `Papers.arxiv_2204_14151.besovDeriv1DCLM`: 1D spatial derivative
  `∂_x : B^s_{p,r}(ℝ) →L[ℂ] B^{s'}_{p,r}(ℝ)` (`s' = s - 1`).
* `Papers.arxiv_2204_14151.besovTruncZeroCLM`,
  `Papers.arxiv_2204_14151.exists_besov_block0_lift`: single-block low-frequency truncation
  `Δ_0` on `B^0_{p,r}(ℝ)`.
* `Papers.arxiv_2204_14151.exists_lipschitz_rep_of_isVanishingOn_fourier_1d`: 1D Bernstein
  Lipschitz representative for band-limited `L^∞` functions.
* `Papers.arxiv_2204_14151.exists_lp_commutator_block_le`,
  `Papers.arxiv_2204_14151.exists_block_eq_sum_Ico_block`,
  `Papers.arxiv_2204_14151.holderL_lsmul_eq_smul`: commutator, almost-orthogonality, and
  Hölder scalar-multiplication helpers used in `Bernstein.lean`, `Commutator.lean`, and
  `Nonlinearities.lean`.

## Source correspondence

* `arXiv:2204.14151` (`main.tex`, Section 2 `\label{sec2}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Distribution Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution
  Topology
open scoped ContDiff Convolution ENNReal LineDeriv NNReal Pointwise Real RealInnerProductSpace
  SchwartzMap

private lemma lp_eq_of_toDistr_eq_bo {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp ℂ p (volume : Measure ℝ)} (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

/-! ### 1. Continuous Embedding `L^p(ℝ, ℂ) →L[ℂ] B^0_{p, ∞}(ℝ)` -/

private lemma exists_besov0_of_lp_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure ℝ)),
      ∃ v : TauCeti.BesovSpace ℂ paperChi 0 p (∞ : ℝ≥0∞),
        v.toDistr = (f : 𝓢'(ℝ, ℂ)) ∧ ‖v‖ ≤ C * ‖f‖ := by
  obtain ⟨C₀, hC₀⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le
    (E := ℝ) (F := ℂ) paperChi
  refine ⟨max C₀ 0, le_max_right _ _, fun {p} _ f ↦ ?_⟩
  choose g hg hgn using fun j ↦ hC₀ (p := p) j f
  refine TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le
    g (c := max C₀ 0 * ‖f‖) hg fun j ↦ ?_
  rw [zero_mul, Real.rpow_zero, one_mul]
  exact (hgn j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))

/-- Continuous complex-linear embedding `L^p(ℝ, ℂ) →L[ℂ] B^0_{p, ∞}(ℝ)` via the
Littlewood–Paley decomposition of `paperChi`. -/
def lpToBesov0CLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure ℝ) →L[ℂ] TauCeti.BesovSpace ℂ paperChi 0 p (∞ : ℝ≥0∞) :=
  LinearMap.mkContinuous
    { toFun f := (exists_besov0_of_lp_uniform.choose_spec.2 f).choose
      map_add' f g := TauCeti.BesovSpace.ext <| by
        rw [TauCeti.BesovSpace.toDistr_add,
          (exists_besov0_of_lp_uniform.choose_spec.2 (f + g)).choose_spec.1,
          (exists_besov0_of_lp_uniform.choose_spec.2 f).choose_spec.1,
          (exists_besov0_of_lp_uniform.choose_spec.2 g).choose_spec.1,
          Lp.toTemperedDistribution_add]
      map_smul' c f := TauCeti.BesovSpace.ext <| by
        rw [RingHom.id_apply, TauCeti.BesovSpace.toDistr_smul,
          (exists_besov0_of_lp_uniform.choose_spec.2 (c • f)).choose_spec.1,
          (exists_besov0_of_lp_uniform.choose_spec.2 f).choose_spec.1,
          Lp.toTemperedDistribution_smul] }
    exists_besov0_of_lp_uniform.choose
    fun f ↦ (exists_besov0_of_lp_uniform.choose_spec.2 f).choose_spec.2

@[simp]
theorem toDistr_lpToBesov0CLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure ℝ)) :
    (lpToBesov0CLM p f).toDistr = (f : 𝓢'(ℝ, ℂ)) :=
  (exists_besov0_of_lp_uniform.choose_spec.2 f).choose_spec.1

/-- Blockwise identification of `lpToBesov0CLM p f` with `littlewoodPaleyBlock` in `𝓢'(ℝ, ℂ)`. -/
theorem coe_block_lpToBesov0CLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure ℝ))
    (j : ℕ) :
    ((lpToBesov0CLM p f).block j : 𝓢'(ℝ, ℂ)) =
      TemperedDistribution.littlewoodPaleyBlock ℂ paperChi j (f : 𝓢'(ℝ, ℂ)) := by
  rw [TauCeti.BesovSpace.coe_block, toDistr_lpToBesov0CLM]

/-- Uniform operator-norm bound for `lpToBesov0CLM p : L^p →L[ℂ] B^0_{p, ∞}` independent of `p`. -/
theorem exists_norm_lpToBesov0CLM_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure ℝ)),
      ‖lpToBesov0CLM p f‖ ≤ C * ‖f‖ :=
  ⟨exists_besov0_of_lp_uniform.choose, exists_besov0_of_lp_uniform.choose_spec.1,
    fun f ↦ (exists_besov0_of_lp_uniform.choose_spec.2 f).choose_spec.2⟩

/-- Uniform `L^p` block bound `‖(lpToBesov0CLM p f).block j‖ ≤ C ‖f‖`. -/
theorem exists_norm_block_lpToBesov0CLM_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp ℂ p (volume : Measure ℝ)),
      ‖(lpToBesov0CLM p f).block j‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_lpToBesov0CLM_le
  refine ⟨C, hC, fun {p} _ j f ↦ ?_⟩
  have hblk := (lpToBesov0CLM p f).rpow_mul_norm_block_le j
  rw [zero_mul, Real.rpow_zero, one_mul] at hblk
  exact hblk.trans (h f)

/-- Uniform `L^p` low-pass partial-sum bound `‖∑_{k < N} Δ_k f‖ ≤ C ‖f‖`. -/
theorem exists_norm_sum_block_lpToBesov0CLM_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (N : ℕ) (f : Lp ℂ p (volume : Measure ℝ)),
      ‖∑ k ∈ Finset.range N, (lpToBesov0CLM p f).block k‖ ≤ C * ‖f‖ := by
  refine ⟨∫ x : ℝ, ‖𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x‖,
    integral_nonneg fun _ ↦ norm_nonneg _, fun {p} _ N f ↦ ?_⟩
  rw [← TauCeti.BesovSpace.lowPass_eq_sum]
  exact TauCeti.BesovSpace.norm_lowPass_le_of_toDistr_eq (lpToBesov0CLM p f)
    (toDistr_lpToBesov0CLM f) N

/-! ### 2. 1D Besov Derivative Operator `∂_x : B^s_{p, r}(ℝ) →L[ℂ] B^{s'}_{p, r}(ℝ)` -/

private lemma derivSymbol1D_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) :=
  (Complex.ofRealCLM.contDiff).const_smul (2 * Real.pi * Complex.I)

private lemma derivSymbol1D_bound (i : ℕ) :
    ∃ C : ℝ, ∀ ξ : ℝ,
      ‖iteratedFDeriv ℝ i (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (((1 : ℝ) - i) / 2) := by
  let L : ℝ →L[ℝ] ℂ := (2 * Real.pi * Complex.I) • Complex.ofRealCLM
  have hL : (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) = ⇑L := by
    ext ξ; simp [L, smul_eq_mul]
  rw [hL]
  exact ⟨‖L‖, fun ξ ↦ L.norm_iteratedFDeriv_le_one_add_norm_sq_rpow i ξ⟩

/-- 1D spatial derivative `∂_x` as a continuous linear map
`B^s_{p, r}(ℝ) →L[ℂ] B^{s'}_{p, r}(ℝ)` for `s' = s - 1`. -/
def besovDeriv1DCLM {s s' : ℝ} (hs : s' = s - 1) (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] :
    TauCeti.BesovSpace ℂ paperChi s p r →L[ℂ] TauCeti.BesovSpace ℂ paperChi s' p r :=
  TauCeti.BesovSpace.fourierMultiplierCLM ℂ paperChi p r
    (g := fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ)) (m := 1)
    derivSymbol1D_contDiff derivSymbol1D_bound hs

@[simp]
theorem toDistr_besovDeriv1DCLM {s s' : ℝ} {hs : s' = s - 1} {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (u : TauCeti.BesovSpace ℂ paperChi s p r) :
    (besovDeriv1DCLM hs p r u).toDistr = ∂_{(1 : ℝ)} u.toDistr := by
  dsimp only [besovDeriv1DCLM]
  rw [TauCeti.BesovSpace.toDistr_fourierMultiplierCLM,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM]
  have hinner : (fun x : ℝ ↦ ((inner ℝ x (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [← smul_apply, ← TemperedDistribution.fourierMultiplierCLM_smul hinner]
  congr 2; ext ξ; simp [smul_eq_mul, mul_assoc]

/-- Blockwise commutation of `besovDeriv1DCLM` with `∂_x` on `𝓢'(ℝ, ℂ)`. -/
theorem coe_block_besovDeriv1DCLM {s s' : ℝ} {hs : s' = s - 1} {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (u : TauCeti.BesovSpace ℂ paperChi s p r) (j : ℕ) :
    ((besovDeriv1DCLM hs p r u).block j : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (u.block j : 𝓢'(ℝ, ℂ)) := by
  rw [TauCeti.BesovSpace.coe_block, toDistr_besovDeriv1DCLM,
    TemperedDistribution.littlewoodPaleyBlock_lineDerivOp, ← TauCeti.BesovSpace.coe_block]

/-! ### 3. Zeroth-Block Truncation on `B^0_{p, r}(ℝ)` -/

/-- Lifting the zeroth Littlewood–Paley block `u.block 0` into `B^0_{p, r}(ℝ)` with a constant
independent of `p` and `r`. -/
theorem exists_besov_block0_lift :
    ∃ Ctr : ℝ, 0 ≤ Ctr ∧
      ∀ {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
        (u : TauCeti.BesovSpace ℂ paperChi 0 p r),
        ∃ u₀ : TauCeti.BesovSpace ℂ paperChi 0 p r,
          u₀.toDistr = (u.block 0 : 𝓢'(ℝ, ℂ)) ∧ ‖u₀‖ ≤ Ctr * ‖u‖ := by
  obtain ⟨L, hL⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_compL_eq_zero
    (E := ℝ) (F := ℂ) paperChi paperChi
  obtain ⟨CΔ, hCΔ⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le
    (E := ℝ) (F := ℂ) paperChi
  refine ⟨L * max CΔ 0, by positivity, fun {p r} _ _ u ↦ ?_⟩
  choose g₀ hg₀ hg₀_n using fun j ↦ hCΔ (p := p) j (u.block 0)
  let g : ℕ → Lp ℂ p (volume : Measure ℝ) := fun j ↦ if j < L then g₀ j else 0
  have hg (j : ℕ) :
      TemperedDistribution.littlewoodPaleyBlock ℂ paperChi j (u.block 0 : 𝓢'(ℝ, ℂ)) =
        (g j : 𝓢'(ℝ, ℂ)) := by
    by_cases hj : j < L
    · simp only [g, hj, ↓reduceIte]; exact hg₀ j
    · have hLj : 0 + L ≤ j := by omega
      have h0 : TemperedDistribution.littlewoodPaleyBlock ℂ paperChi j (u.block 0 : 𝓢'(ℝ, ℂ)) =
          0 := by
        rw [TauCeti.BesovSpace.coe_block, ← ContinuousLinearMap.comp_apply, (hL 0 j hLj).2,
          zero_apply]
      simpa [g, hj] using h0
  set c : ℝ := max CΔ 0 * ‖u.block 0‖
  have hc : 0 ≤ c := mul_nonneg (le_max_right _ _) (norm_nonneg _)
  let bFn : ℕ → ℝ := fun j ↦ if j < L then c else 0
  have hb1 : Memℓp bFn 1 := by
    refine memℓp_gen ?_
    rw [ENNReal.toReal_one]
    refine summable_of_ne_finset_zero (s := Finset.range L) fun j hj ↦ ?_
    have hjL : ¬ j < L := by simpa [Finset.mem_range] using hj
    simp [bFn, hjL]
  let b : lp (fun _ : ℕ ↦ ℝ) r := ⟨bFn, hb1.of_exponent_ge Fact.out⟩
  have hb (j : ℕ) : (2 : ℝ) ^ ((0 : ℝ) * j) * ‖g j‖ ≤ b j := by
    rw [zero_mul, Real.rpow_zero, one_mul]
    by_cases hj : j < L
    · simp only [g, b, bFn, hj, ↓reduceIte]
      exact (hg₀_n j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · simp [g, b, bFn, hj]
  obtain ⟨u₀, hu₀_d, hu₀_n⟩ :=
    TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq g b hg hb
  refine ⟨u₀, hu₀_d, hu₀_n.trans ?_⟩
  have hb_norm : ‖b‖ ≤ L * c := by
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · have hb0 : b = 0 := lp.ext <| funext fun j ↦ by simp [b, bFn]
      simp [hb0]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLpos
    have hc_le : c ≤ L * c := le_mul_of_one_le_left hc hL1
    by_cases hr_top : r = (∞ : ℝ≥0∞)
    · subst hr_top
      refine lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_
      by_cases hj : j < L
      · simp [b, bFn, hj, Real.norm_of_nonneg hc, hc_le]
      · simp only [b, bFn, hj, ↓reduceIte, norm_zero]; positivity
    · have hr1 : 1 ≤ r.toReal := by
        simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hr_top (Fact.out : 1 ≤ r)
      have hrpos : 0 < r.toReal := lt_of_lt_of_le zero_lt_one hr1
      refine lp.norm_le_of_forall_sum_le hrpos (by positivity) fun s ↦ ?_
      calc ∑ j ∈ s, ‖b j‖ ^ r.toReal
          ≤ ∑ j ∈ s ∪ Finset.range L, ‖b j‖ ^ r.toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun _ _ _ ↦ by positivity
        _ = ∑ j ∈ Finset.range L, ‖b j‖ ^ r.toReal := by
            refine (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ ?_).symm
            have hjL : ¬ j < L := by simpa [Finset.mem_range] using hj
            simp [b, bFn, hjL, Real.zero_rpow hrpos.ne']
        _ = ∑ _j ∈ Finset.range L, c ^ r.toReal := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjL : j < L := Finset.mem_range.1 hj
            simp [b, bFn, hjL, Real.norm_of_nonneg hc]
        _ = (L : ℝ) * c ^ r.toReal := by simp
        _ ≤ (L : ℝ) ^ r.toReal * c ^ r.toReal := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (L : ℝ) ^ r.toReal := Real.rpow_le_rpow_of_exponent_le hL1 hr1
        _ = (L * c) ^ r.toReal := (Real.mul_rpow (by positivity) hc).symm
  have hu0_le : ‖u.block 0‖ ≤ ‖u‖ := by
    have h := u.rpow_mul_norm_block_le 0
    simpa using h
  calc ‖b‖ ≤ (L : ℝ) * c := hb_norm
    _ = ((L : ℝ) * max CΔ 0) * ‖u.block 0‖ := by dsimp only [c]; ring
    _ ≤ L * max CΔ 0 * ‖u‖ := mul_le_mul_of_nonneg_left hu0_le (by positivity)

/-- Zeroth-block projection `u ↦ Δ_0 u` as a continuous linear map on `B^0_{p, r}(ℝ)`. -/
def besovTruncZeroCLM (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] :
    TauCeti.BesovSpace ℂ paperChi 0 p r →L[ℂ] TauCeti.BesovSpace ℂ paperChi 0 p r :=
  LinearMap.mkContinuous
    { toFun u := (exists_besov_block0_lift.choose_spec.2 u).choose
      map_add' u v := TauCeti.BesovSpace.ext <| by
        rw [TauCeti.BesovSpace.toDistr_add,
          (exists_besov_block0_lift.choose_spec.2 (u + v)).choose_spec.1,
          (exists_besov_block0_lift.choose_spec.2 u).choose_spec.1,
          (exists_besov_block0_lift.choose_spec.2 v).choose_spec.1,
          TauCeti.BesovSpace.block_add, Lp.toTemperedDistribution_add]
      map_smul' c u := TauCeti.BesovSpace.ext <| by
        rw [RingHom.id_apply, TauCeti.BesovSpace.toDistr_smul,
          (exists_besov_block0_lift.choose_spec.2 (c • u)).choose_spec.1,
          (exists_besov_block0_lift.choose_spec.2 u).choose_spec.1,
          TauCeti.BesovSpace.block_smul, Lp.toTemperedDistribution_smul] }
    exists_besov_block0_lift.choose
    fun u ↦ (exists_besov_block0_lift.choose_spec.2 u).choose_spec.2

@[simp]
theorem toDistr_besovTruncZeroCLM {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (u : TauCeti.BesovSpace ℂ paperChi 0 p r) :
    (besovTruncZeroCLM p r u).toDistr = (u.block 0 : 𝓢'(ℝ, ℂ)) :=
  (exists_besov_block0_lift.choose_spec.2 u).choose_spec.1

/-- Uniform operator-norm bound for `besovTruncZeroCLM p r` independent of `p` and `r`. -/
theorem exists_norm_besovTruncZeroCLM_le :
    ∃ Ctr : ℝ, 0 ≤ Ctr ∧ ∀ {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
      (u : TauCeti.BesovSpace ℂ paperChi 0 p r),
      ‖besovTruncZeroCLM p r u‖ ≤ Ctr * ‖u‖ :=
  ⟨exists_besov_block0_lift.choose, exists_besov_block0_lift.choose_spec.1,
    fun u ↦ (exists_besov_block0_lift.choose_spec.2 u).choose_spec.2⟩

/-! ### 4. 1D Bernstein Lipschitz Representative -/

private def cutoffBump1D : ContDiffBump (0 : ℝ) := ⟨2, 3, two_pos, by norm_num⟩

private def cutoffSchwartz1D {R : ℝ} (hR : 0 < R) : 𝓢(ℝ, ℂ) :=
  ((cutoffBump1D.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (cutoffBump1D.contDiff.comp (contDiff_const_smul R⁻¹)))

private lemma coe_cutoffSchwartz1D {R : ℝ} (hR : 0 < R) (ξ : ℝ) :
    cutoffSchwartz1D hR ξ = (cutoffBump1D (R⁻¹ * ξ) : ℂ) := rfl

private lemma tsupport_cutoffSchwartz1D_sub_one {R : ℝ} (hR : 0 < R) :
    tsupport (⇑(cutoffSchwartz1D hR) - 1) ⊆ (closedBall (0 : ℝ) R)ᶜ := by
  have hsupp : Function.support (⇑(cutoffSchwartz1D hR) - 1) ⊆ (ball (0 : ℝ) (2 * R))ᶜ := by
    intro ξ hξ hball; apply hξ
    have hmem : R⁻¹ * ξ ∈ closedBall (0 : ℝ) 2 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hball
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hR,
        inv_mul_le_iff₀ hR]
      linarith
    simp [coe_cutoffSchwartz1D, cutoffBump1D.one_of_mem_closedBall hmem]
  exact (closure_minimal hsupp isOpen_ball.isClosed_compl).trans
    (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith)))

/-- **1D Bernstein Lipschitz representative**: if `v₀ ∈ L^∞(ℝ, ℂ)` is band-limited to
`[-R, R]` (`R > 0`) and `∂_x v₀ = dv₀ ∈ L^∞(ℝ, ℂ)`, then `v₀` agrees almost everywhere with a
Lipschitz function `h : ℝ → ℂ` with Lipschitz constant `C ‖dv₀‖_{L^∞}`, for a universal constant
`C ≥ 0` independent of `R`. -/
theorem exists_lipschitz_rep_of_isVanishingOn_fourier_1d :
    ∃ (C : ℝ) (hC : 0 ≤ C), ∀ {R : ℝ}, 0 < R →
      ∀ (v₀ dv₀ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)),
        Distribution.IsVanishingOn (𝓕 (v₀ : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ))
          (Metric.closedBall (0 : ℝ) R)ᶜ →
        ∂_{(1 : ℝ)} (v₀ : 𝓢'(ℝ, ℂ)) = (dv₀ : 𝓢'(ℝ, ℂ)) →
        ∃ h : ℝ → ℂ, (v₀ : ℝ → ℂ) =ᵐ[volume] h ∧
          LipschitzWith ⟨C * ‖dv₀‖, mul_nonneg hC (norm_nonneg _)⟩ h := by
  set K₁ : 𝓢(ℝ, ℂ) := 𝓕⁻ (cutoffSchwartz1D one_pos)
  set C : ℝ := ∫ x : ℝ, ‖K₁ x‖
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨C, hC, fun {R} hR v₀ dv₀ hvan hdv ↦ ?_⟩
  let σ : 𝓢(ℝ, ℂ) := cutoffSchwartz1D hR
  let K : 𝓢(ℝ, ℂ) := 𝓕⁻ σ
  let K' : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} K
  let h : ℝ → ℂ := fun x ↦ ∫ y : ℝ, K (x - y) * (v₀ : ℝ → ℂ) y
  have hae : (v₀ : ℝ → ℂ) =ᵐ[volume] h := by
    have hconv := ae_eq_fourierInv_convolution_of_isVanishingOn hvan
      (tsupport_cutoffSchwartz1D_sub_one hR)
    refine hconv.trans (.of_forall fun x ↦ ?_)
    rw [convolution_eq_swap]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [K, σ, SchwartzMap.fourierInv_coe]
  have hK_deriv (z : ℝ) : HasDerivAt (K : ℝ → ℂ) (K' z) z := by
    have h1 := ((K.smooth ⊤).differentiable (by simp) z).hasFDerivAt.hasDerivAt
    have h2 : fderiv ℝ (K : ℝ → ℂ) z 1 = K' z := by
      rw [show K' = ∂_{(1 : ℝ)} K from rfl, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rwa [h2] at h1
  have hh_deriv (x₀ : ℝ) :
      HasDerivAt h (∫ y : ℝ, K' (x₀ - y) * (v₀ : ℝ → ℂ) y) x₀ := by
    obtain ⟨ψ, hψ_int, hψ_bd⟩ := K'.exists_integrable_norm_iteratedFDeriv_add_le (μ := volume) 0
    have hF_meas (x : ℝ) :
        AEStronglyMeasurable (fun y : ℝ ↦ K (x - y) * (v₀ : ℝ → ℂ) y) volume :=
      (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v₀)
    have hF_int : Integrable (fun y : ℝ ↦ K (x₀ - y) * (v₀ : ℝ → ℂ) y) volume :=
      (memLp_one_iff_integrable.2 ((K.integrable (μ := volume)).comp_sub_left x₀)).integrable_mul
        (Lp.memLp v₀)
    have hF'_meas : AEStronglyMeasurable (fun y : ℝ ↦ K' (x₀ - y) * (v₀ : ℝ → ℂ) y) volume :=
      (K'.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v₀)
    have h_bound : ∀ᵐ y ∂volume, ∀ x ∈ ball x₀ 1,
        ‖K' (x - y) * (v₀ : ℝ → ℂ) y‖ ≤ ψ (x₀ - y) * ‖v₀‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top v₀] with y hy x hx
      have hsub : ‖x - x₀‖ ≤ 1 := (mem_ball_iff_norm.1 hx).le
      have hK'_bd : ‖K' (x - y)‖ ≤ ψ (x₀ - y) := by
        have h1 := hψ_bd (x₀ - y) (x - x₀) hsub
        rw [norm_iteratedFDeriv_zero, show x₀ - y + (x - x₀) = x - y by ring] at h1
        exact h1
      rw [norm_mul]
      exact mul_le_mul hK'_bd hy (norm_nonneg _) ((norm_nonneg _).trans hK'_bd)
    have h_diff : ∀ᵐ y ∂volume, ∀ x ∈ ball x₀ 1,
        HasDerivAt (fun x ↦ K (x - y) * (v₀ : ℝ → ℂ) y) (K' (x - y) * (v₀ : ℝ → ℂ) y) x := by
      refine .of_forall fun y x _ ↦ ?_
      have hlin : HasDerivAt (fun x : ℝ ↦ x - y) 1 x := (hasDerivAt_id x).sub_const y
      have hK_comp : HasDerivAt (fun x : ℝ ↦ K (x - y)) (K' (x - y)) x :=
        ((hK_deriv (x - y)).scomp x hlin).congr_deriv (one_smul ℝ _)
      exact hK_comp.mul_const ((v₀ : ℝ → ℂ) y)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds x₀ one_pos)
      (.of_forall hF_meas) hF_int hF'_meas h_bound ((hψ_int.comp_sub_left x₀).mul_const ‖v₀‖)
      h_diff).2
  have hh_eq (x₀ : ℝ) :
      ∫ y : ℝ, K' (x₀ - y) * (v₀ : ℝ → ℂ) y = ∫ y : ℝ, K (x₀ - y) * (dv₀ : ℝ → ℂ) y := by
    let φ : 𝓢(ℝ, ℂ) :=
      (K.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)).compSubConstCLM ℂ x₀
    have hφ_apply (y : ℝ) : φ y = K (x₀ - y) := by
      simp [φ, SchwartzMap.compSubConstCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    have hφ_deriv (y : ℝ) : (-∂_{(1 : ℝ)} φ) y = K' (x₀ - y) := by
      have hd : HasDerivAt (fun t : ℝ ↦ K (x₀ - t)) (-(K' (x₀ - y))) y :=
        ((hK_deriv (x₀ - y)).scomp y ((hasDerivAt_id y).const_sub x₀)).congr_deriv
          (neg_one_smul ℝ _)
      have h1 : (∂_{(1 : ℝ)} φ) y = -(K' (x₀ - y)) := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hfun : (φ : ℝ → ℂ) = fun t : ℝ ↦ K (x₀ - t) := funext hφ_apply
        rw [hfun]
        have hfd := ((hd.hasFDerivAt).fderiv)
        simpa using congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L (1 : ℝ)) hfd
      simp [h1]
    calc ∫ y : ℝ, K' (x₀ - y) * (v₀ : ℝ → ℂ) y
        = ∫ y : ℝ, (-∂_{(1 : ℝ)} φ) y • (v₀ : ℝ → ℂ) y := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only; rw [hφ_deriv, smul_eq_mul]
      _ = (v₀ : 𝓢'(ℝ, ℂ)) (-∂_{(1 : ℝ)} φ) := (Lp.toTemperedDistribution_apply v₀ _).symm
      _ = (∂_{(1 : ℝ)} (v₀ : 𝓢'(ℝ, ℂ))) φ :=
        (TemperedDistribution.lineDerivOp_apply_apply _ _ _).symm
      _ = (dv₀ : 𝓢'(ℝ, ℂ)) φ := by rw [hdv]
      _ = ∫ y : ℝ, φ y • (dv₀ : ℝ → ℂ) y := Lp.toTemperedDistribution_apply dv₀ φ
      _ = ∫ y : ℝ, K (x₀ - y) * (dv₀ : ℝ → ℂ) y := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only; rw [hφ_apply, smul_eq_mul]
  have hK_l1 : ∫ u : ℝ, ‖K u‖ = C := by
    have hscale : (σ : ℝ → ℂ) = fun ξ ↦ (cutoffSchwartz1D one_pos : ℝ → ℂ) (R⁻¹ • ξ) := by
      ext ξ; simp [σ, coe_cutoffSchwartz1D]
    dsimp only [K, C, K₁]
    simp_rw [SchwartzMap.fourierInv_coe]
    rw [hscale, TauCeti.integral_norm_fourierInv_comp_smul _ (inv_ne_zero hR.ne')]
  have hh_diff_all : Differentiable ℝ h := fun x₀ ↦ (hh_deriv x₀).differentiableAt
  have hh_deriv_bd (x₀ : ℝ) : ‖deriv h x₀‖₊ ≤ ⟨C * ‖dv₀‖, mul_nonneg hC (norm_nonneg _)⟩ := by
    change ‖deriv h x₀‖ ≤ C * ‖dv₀‖
    rw [(hh_deriv x₀).deriv, hh_eq x₀]
    have hint1 : Integrable (fun y : ℝ ↦ K (x₀ - y) * (dv₀ : ℝ → ℂ) y) volume :=
      (memLp_one_iff_integrable.2 ((K.integrable (μ := volume)).comp_sub_left x₀)).integrable_mul
        (Lp.memLp dv₀)
    have hint2 : Integrable (fun y : ℝ ↦ ‖K (x₀ - y)‖ * ‖dv₀‖) volume :=
      ((K.integrable (μ := volume)).norm.comp_sub_left x₀).mul_const ‖dv₀‖
    calc ‖∫ y : ℝ, K (x₀ - y) * (dv₀ : ℝ → ℂ) y‖
        ≤ ∫ y : ℝ, ‖K (x₀ - y) * (dv₀ : ℝ → ℂ) y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, ‖K (x₀ - y)‖ * ‖dv₀‖ := by
          refine integral_mono_ae hint1.norm hint2 ?_
          filter_upwards [Lp.ae_norm_le_norm_top dv₀] with y hy
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = (∫ u : ℝ, ‖K u‖) * ‖dv₀‖ := by
          rw [integral_mul_const, integral_sub_left_eq_self (fun u : ℝ ↦ ‖K u‖) volume x₀]
      _ = C * ‖dv₀‖ := by rw [hK_l1]
  exact ⟨h, hae, lipschitzWith_of_nnNorm_deriv_le hh_diff_all hh_deriv_bd⟩

/-! ### 5. Spectral, Commutator, and Paraproduct Helpers -/

/-- Geometric strict separation `paperChi.rOut < 2 * paperChi.rIn` (`4 / 3 < 3 / 2`). -/
theorem paperChi_rOut_lt_two_mul_rIn : paperChi.rOut < 2 ^ 1 * paperChi.rIn := by
  rw [paperChi_rOut, paperChi_rIn]; norm_num

/-- Upper bound on the `ℓ^r` norm of absolute weighted block norms by `‖u‖`. -/
theorem norm_abs_weightedBlocks_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (u : TauCeti.BesovSpace F φ s p r) :
    ‖(⟨fun m ↦ ‖u.weightedBlocks m‖, (lp.memℓp _).norm⟩ : lp (fun _ : ℕ ↦ ℝ) r)‖ ≤ ‖u‖ := by
  have heq : (⟨fun m ↦ ‖u.weightedBlocks m‖, (lp.memℓp _).norm⟩ : lp (fun _ : ℕ ↦ ℝ) r) =
      u.weightedBlockNorms :=
    lp.ext <| funext fun m ↦
      (TauCeti.BesovSpace.norm_weightedBlocks_apply u m).trans
        (TauCeti.BesovSpace.weightedBlockNorms_apply u m).symm
  rw [heq, TauCeti.BesovSpace.norm_weightedBlockNorms]

/-- Annular Fourier-support vanishing for `littlewoodPaleyBlock F φ (j + 1) u`. -/
theorem isVanishingOn_fourier_lpBlock_succ_union {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : ContDiffBump (0 : E)) (j : ℕ) (u : 𝓢'(E, F)) :
    Distribution.IsVanishingOn
      (𝓕 (TemperedDistribution.littlewoodPaleyBlock F φ (j + 1) u) : 𝓢'(E, F))
      (Metric.ball (0 : E) (2 ^ j * φ.rIn) ∪ (Metric.closedBall (0 : E) (2 ^ (j +
        1) * φ.rOut))ᶜ) := by
  simpa only [Set.compl_sdiff, Set.union_comm] using
    TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock_succ φ j u

/-- Identification of `(ContinuousLinearMap.lsmul ℂ ℂ).holderL` with pointwise `Lp` scalar
multiplication `a • b`. -/
theorem holderL_lsmul_eq_smul {p₁ p₂ p : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    [Fact (1 ≤ p)] [p₁.HolderTriple p₂ p]
    (a : Lp ℂ p₁ (volume : Measure ℝ)) (b : Lp ℂ p₂ (volume : Measure ℝ)) :
    (ContinuousLinearMap.lsmul ℂ ℂ).holderL volume p₁ p₂ p a b = a • b := by
  refine Lp.ext ?_
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (p := p₁) (q := p₂) (r := p)
      (μ := volume) a b, Lp.coeFn_lpSMul (r := p) a b] with x hx1 hx2
  rw [hx1, hx2, ContinuousLinearMap.lsmul_apply]
  rfl

/-- `L^p` commutator bound for `littlewoodPaleyBlock` against a Lipschitz representative. -/
theorem exists_lp_commutator_block_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
      (v₀ : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure ℝ)) {h : ℝ → ℂ} {K : ℝ≥0},
      (v₀ : ℝ → ℂ) =ᵐ[volume] h → LipschitzWith K h →
      ∀ (g : Lp ℂ p (volume : Measure ℝ)),
      ∃ w : Lp ℂ p (volume : Measure ℝ),
        (w : 𝓢'(ℝ, ℂ)) =
          TemperedDistribution.littlewoodPaleyBlock ℂ paperChi j
            (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v₀ g :
              Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) -
          (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume (∞ : ℝ≥0∞) p p v₀
            ((lpToBesov0CLM p g).block j) : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) ∧
        ‖w‖ ≤ C * (2 : ℝ) ^ (-(j : ℝ)) * (K : ℝ) * ‖g‖ := by
  obtain ⟨C, hC⟩ := TemperedDistribution.exists_eLpNorm_littlewoodPaleyBlock_smul_sub_smul_le
    (E := ℝ) (F := ℂ) paperChi
  obtain ⟨CΔ, hCΔ⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le
    (E := ℝ) (F := ℂ) paperChi
  refine ⟨(C : ℝ), C.coe_nonneg, fun {p} _ j v₀ {h K} hv₀ hh_lip g ↦ ?_⟩
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ
  let fg : Lp ℂ p volume := B.holderL volume (∞ : ℝ≥0∞) p p v₀ g
  let u : Lp ℂ p volume := (lpToBesov0CLM p g).block j
  obtain ⟨w_fg, hw_fg_d, _⟩ := hCΔ (p := p) j fg
  refine ⟨w_fg - B.holderL volume (∞ : ℝ≥0∞) p p v₀ u, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_sub, ← hw_fg_d]
  have hfg_ae : (fg : ℝ → ℂ) =ᵐ[volume] fun x ↦ h x • (g : ℝ → ℂ) x := by
    rw [show fg = B.holderL volume (∞ : ℝ≥0∞) p p v₀ g from rfl,
      ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [B.coeFn_holder (p := (∞ : ℝ≥0∞)) (q := p) (r := p) (μ := volume) v₀ g,
      hv₀] with x hx1 hx2
    rw [hx1, hx2, ContinuousLinearMap.lsmul_apply]
  have hcomm := hC (p := p) (q := p) (r := p) (s := p) j hh_lip g fg u w_fg hfg_ae
    (coe_block_lpToBesov0CLM g j).symm hw_fg_d
  have hdiff_ae :
      ((w_fg - B.holderL volume (∞ : ℝ≥0∞) p p v₀ u : Lp ℂ p volume) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ (w_fg : ℝ → ℂ) x - h x • (u : ℝ → ℂ) x := by
    have hsub := Lp.coeFn_sub w_fg (B.holderL volume (∞ : ℝ≥0∞) p p v₀ u)
    rw [ContinuousLinearMap.holderL_apply_apply] at hsub ⊢
    filter_upwards [hsub,
      B.coeFn_holder (p := (∞ : ℝ≥0∞)) (q := p) (r := p) (μ := volume) v₀ u,
      hv₀] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3, ContinuousLinearMap.lsmul_apply]
  have heLp_eq :
      eLpNorm (fun x ↦ (w_fg : ℝ → ℂ) x - h x • (u : ℝ → ℂ) x) p volume =
        eLpNorm ((w_fg - B.holderL volume (∞ : ℝ≥0∞) p p v₀ u : Lp ℂ p volume) : ℝ → ℂ)
          p volume :=
    eLpNorm_congr_ae hdiff_ae.symm
  rw [heLp_eq] at hcomm
  have hnorm_eq : ‖w_fg - B.holderL volume (∞ : ℝ≥0∞) p p v₀ u‖ =
      (eLpNorm ((w_fg - B.holderL volume (∞ : ℝ≥0∞) p p v₀ u : Lp ℂ p volume) : ℝ → ℂ)
        p volume).toReal := Lp.norm_def _
  have hfin : (C : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ j)⁻¹ * K * eLpNorm (g : ℝ → ℂ) p volume ≠
      (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.inv_ne_top.2 (pow_ne_zero j two_ne_zero))) ENNReal.coe_ne_top)
      (Lp.eLpNorm_lt_top g).ne
  rw [hnorm_eq]
  refine (ENNReal.toReal_mono hfin hcomm).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.coe_toReal, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ← Lp.norm_def g, Real.rpow_neg zero_le_two, Real.rpow_natCast]

/-- Almost-orthogonality window identity for Besov blocks: every block `u.block j` equals the
finite window sum `∑_{k ∈ [j - L, j + L)} (lpToBesov0CLM p (u.block k)).block j`. -/
theorem exists_block_eq_sum_Ico_block :
    ∃ L : ℕ, ∀ {s : ℝ} {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
      (u : TauCeti.BesovSpace ℂ paperChi s p r) (j : ℕ),
      u.block j = ∑ k ∈ Finset.Ico (j - L) (j + L), (lpToBesov0CLM p (u.block k)).block j := by
  obtain ⟨L, hL⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_eq_sum_Ico
    (E := ℝ) (F := ℂ) paperChi paperChi
  refine ⟨L, fun {s p r} _ _ u j ↦ lp_eq_of_toDistr_eq_bo ?_⟩
  rw [TauCeti.BesovSpace.coe_block, hL j u.toDistr, Lp.toTemperedDistribution_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_block_lpToBesov0CLM, TauCeti.BesovSpace.coe_block]

end Papers.arxiv_2204_14151
