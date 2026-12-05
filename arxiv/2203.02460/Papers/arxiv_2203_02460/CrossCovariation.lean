module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.CovarianceLimits
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Cross-Covariation Convergence `(C4)` with the Driving Brownian Motion

Formalizes under standard Lean axioms condition `(C4)` of Section 4.3
(`main.tex`, `L608–610`, `L628–635`, `L1371–1608`): for every
$t_1 \le T$, the quadratic covariation of
`fun s ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * σ' (X s ω') * thetaPred n α (X_n n) (A_mod n) s ω'`
with `1` (the driving Brownian motion) at time `τ` converges to `0` in $L^2(P)$ uniformly in
$\tau \in [0, T]$, and in particular in $L^2(P)$ and in probability (`TendstoInMeasure P`) for
every $\tau \le T$.

## Main declarations

* `Papers.«arxiv-2203.02460».tendsto_sup_integral_sq_itoCovariation_thetaPred_one`: uniform-in-`τ`
  $L^2(P)$ convergence to `0` of the cross-covariation with `1`.
* `Papers.«arxiv-2203.02460».tendsto_integral_sq_itoCovariation_thetaPred_one`: pointwise
  $L^2(P)$ convergence to `0` for fixed `t₁ ≤ T` and `τ ≤ T`.
* `Papers.«arxiv-2203.02460».tendstoInMeasure_itoCovariation_thetaPred_one`: convergence in
  probability (`TendstoInMeasure P ... atTop 0`) for fixed `t₁ ≤ T` and `τ ≤ T`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Elementary $L^p$, interval-integral, and grid-alignment helpers -/

section Helpers

private lemma holder884_c4 : ENNReal.HolderTriple 8 8 4 :=
  .of_toReal (by norm_num [Real.holderTriple_iff])

private lemma holder442_c4 : ENNReal.HolderTriple 4 4 2 :=
  .of_toReal (by norm_num [Real.holderTriple_iff])

private lemma abs_pow_four_c4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

private lemma add_pow_four_le_c4 (a b : ℝ) : (a + b) ^ 4 ≤ 16 * (a ^ 4 + b ^ 4) := by
  have hle : |a + b| ≤ 2 * max |a| |b| :=
    (abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  calc (a + b) ^ 4 = |a + b| ^ 4 := (abs_pow_four_c4 _).symm
    _ ≤ (2 * max |a| |b|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hle 4
    _ = 16 * (max |a| |b|) ^ 4 := by ring
    _ ≤ 16 * (a ^ 4 + b ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h, abs_pow_four_c4]; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left h, abs_pow_four_c4]; exact le_add_of_nonneg_right (by positivity)

private lemma integrable_pow_four_c4 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {h : Ω → ℝ} (hh : MemLp h 4 P) : Integrable (fun ω ↦ h ω ^ 4) P := by
  have h2 : MemLp (fun ω ↦ h ω ^ 2) 2 P := by
    simpa only [sq] using hh.fun_mul (hpqr := holder442_c4) hh
  simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro; ring] using h2.integrable_sq

private lemma eLpNorm_rpow_scale_le_c4 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ≥0∞} {n : ℕ} (hn : 0 < n) {α M : ℝ} {f : Ω → ℝ}
    (hle : (eLpNorm f p P).toReal ≤ M * (n : ℝ) ^ (-(α + 1 / 2))) :
    (eLpNorm (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * f ω) p P).toReal ≤ M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * f ω) = (n : ℝ) ^ (α + 1 / 2) • f from rfl,
    eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
  rw [mul_comm M, ← mul_assoc, ← Real.rpow_add hn_pos,
    show α + 1 / 2 + -(α + 1 / 2) = 0 by ring, Real.rpow_zero, one_mul]

private lemma integral_sq_add3_le_c4 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b c : Ω → ℝ} (ha : Integrable (fun ω ↦ a ω ^ 2) P)
    (hb : Integrable (fun ω ↦ b ω ^ 2) P) (hc : Integrable (fun ω ↦ c ω ^ 2) P)
    (habc : Integrable (fun ω ↦ (a ω + b ω + c ω) ^ 2) P) :
    ∫ ω, (a ω + b ω + c ω) ^ 2 ∂P ≤
      3 * ∫ ω, a ω ^ 2 ∂P + 3 * ∫ ω, b ω ^ 2 ∂P + 3 * ∫ ω, c ω ^ 2 ∂P := by
  have hdom : Integrable (fun ω ↦ 3 * a ω ^ 2 + 3 * b ω ^ 2 + 3 * c ω ^ 2) P :=
    ((ha.const_mul 3).fun_add (hb.const_mul 3)).fun_add (hc.const_mul 3)
  refine (integral_mono habc hdom fun ω ↦ by
    nlinarith [sq_nonneg (a ω - b ω), sq_nonneg (a ω - c ω), sq_nonneg (b ω - c ω)]).trans_eq ?_
  rw [integral_add ((ha.const_mul 3).fun_add (hb.const_mul 3)) (hc.const_mul 3),
    integral_add (ha.const_mul 3) (hb.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_c4 {t : ℝ≥0} (f : ℝ≥0 → ℝ) :
    ∫ s in Ioc (0 : ℝ≥0) t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f (Real.toNNReal s) := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  have hrestr : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (t : ℝ)) =
      (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc (0 : ℝ≥0) t := by
    ext x; simp [mem_Ioc]
  rw [hrestr, he.setIntegral_map (fun s ↦ f (Real.toNNReal s)) (Ioc (0 : ℝ) (t : ℝ)), hpre]
  congr 1 with s
  simp

private lemma split_interval_zero_to_tau_c4 {f : ℝ → ℝ} {u₀ τ_r : ℝ}
    (huτ : u₀ ≤ τ_r) (hf1 : IntervalIntegrable f volume 0 u₀)
    (hf0 : ∀ s ∈ Ioo u₀ τ_r, f s = 0) :
    ∫ s in (0 : ℝ)..τ_r, f s = ∫ s in (0 : ℝ)..u₀, f s := by
  have hf2 : IntervalIntegrable f volume u₀ τ_r :=
    intervalIntegrable_congr_Ioo_of_le huτ intervalIntegrable_const hf0
  rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
    intervalIntegral_congr_Ioo_of_le huτ hf0, intervalIntegral.integral_zero, add_zero]

private lemma tendstoInMeasure_zero_of_tendsto_integral_sq_c4 {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ F n ω ^ 2) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, F n ω ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P F atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_ne0 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  have hε2_top : ENNReal.ofReal (ε ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have htop : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, F n ω ^ 2 ∂P) /
      ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, ENNReal.zero_div] using
      ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hlim) (Or.inr hε2_ne0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hint] with n hn
  have hsub : {ω | ε ≤ dist (F n ω) ((0 : Ω → ℝ) ω)} ⊆ {ω | ε ^ 2 ≤ F n ω ^ 2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω
    simpa only [Set.mem_ofPred_eq, sq_abs] using pow_le_pow_left₀ hε.le hω 2
  have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hn (ε ^ 2)
  have h1 : P {ω | ε ≤ dist (F n ω) ((0 : Ω → ℝ) ω)} ≤
      ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ F n ω ^ 2}) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]; exact measure_mono hsub
  refine h1.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hε2_ne0) (Or.inl hε2_top), mul_comm,
    ← ENNReal.ofReal_mul hε2_pos.le]
  exact ENNReal.ofReal_le_ofReal hmk

private def gridScaledThetaC4 {Ω : Type*} (n : ℕ) (α : ℝ) (X_n A_mod : ℝ≥0 → Ω → ℝ)
    (s : ℝ) (ω : Ω) : ℝ :=
  A_mod (Real.toNNReal s) ω + (n : ℝ) ^ (α + 1 / 2) *
    (X_n (Real.toNNReal (etaGrid n (Real.toNNReal s : ℝ))) ω - X_n (Real.toNNReal s) ω)

private lemma measurable_uncurry_gridScaledThetaC4 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {α : ℝ} {X_n A_mod : ℝ≥0 → Ω → ℝ}
    (hX_n : IsStronglyPredictable ℱ X_n) (hA_mod : IsStronglyPredictable ℱ A_mod) :
    Measurable (Function.uncurry (gridScaledThetaC4 n α X_n A_mod)) := by
  have hXm := measurable_uncurry_of_isStronglyPredictable hX_n
  have hAm := measurable_uncurry_of_isStronglyPredictable hA_mod
  have heta_m : Measurable (fun q : ℝ × Ω ↦ (etaGrid n (Real.toNNReal q.1 : ℝ), q.2)) :=
    ((measurable_etaGrid n).comp (NNReal.continuous_coe.measurable.comp
      (measurable_real_toNNReal.comp measurable_fst))).prodMk measurable_snd
  exact hAm.add (measurable_const.mul ((hXm.comp heta_m).sub hXm))

private lemma gridScaledThetaC4_eq_thetaPred_of_ne {Ω : Type*} {n : ℕ} (hn : 0 < n) (α : ℝ)
    (X_n A_mod : ℝ≥0 → Ω → ℝ) {s : ℝ} (hs : 0 ≤ s) (hgrid : ∀ k : ℕ, s ≠ (k : ℝ) / n) (ω : Ω) :
    gridScaledThetaC4 n α X_n A_mod s ω = thetaPred n α X_n A_mod (Real.toNNReal s) ω := by
  let s₀ : ℝ≥0 := Real.toNNReal s
  have hs₀ : (s₀ : ℝ) = s := Real.coe_toNNReal s hs
  have hne₀ : ∀ k : ℕ, (s₀ : ℝ) ≠ (k : ℝ) / n := fun k ↦ hs₀ ▸ hgrid k
  have hleft : etaLeft n s₀ = Real.toNNReal (etaGrid n (s₀ : ℝ)) := by
    apply NNReal.eq
    rw [etaLeft_coe_eq_etaGrid hn hne₀, Real.coe_toNNReal _ (etaGrid_nonneg n _)]
  simp only [gridScaledThetaC4, thetaPred_def, s₀, hleft]

private lemma gridScaledThetaC4_ae_eq_thetaProcessGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {n : ℕ} (α : ℝ) (σ : ℝ → ℝ)
    (X_n X A_mod : ℝ≥0 → Ω → ℝ) {T : ℝ≥0}
    (hA_ae : ∀ u ≤ T, A_mod u =ᵐ[P] tildeA hW n α σ X u) {s : ℝ} (hsT : s ≤ (T : ℝ)) :
    gridScaledThetaC4 n α X_n A_mod s =ᵐ[P] fun ω ↦
      (n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ X_n X (Real.toNNReal s) ω := by
  let s₀ : ℝ≥0 := Real.toNNReal s
  have hs₀T : s₀ ≤ T := Real.toNNReal_le_iff_le_coe.mpr hsT
  have hnn : Real.toNNReal (etaGrid n (s₀ : ℝ)) =
      ⟨etaGrid n (s₀ : ℝ), etaGrid_nonneg n (s₀ : ℝ)⟩ :=
    NNReal.eq (Real.coe_toNNReal _ (etaGrid_nonneg n _))
  filter_upwards [hA_ae s₀ hs₀T] with ω hA
  have hker : (fun (u : ℝ≥0) (_ : Ω) ↦ psi1Kernel n α (s₀ : ℝ) (u : ℝ)) =
      fun (u : ℝ≥0) (_ : Ω) ↦ thetaPsi1Trunc n α (s₀ : ℝ) (u : ℝ) := by
    ext u _; simp [psi1Kernel_def]
  dsimp only [gridScaledThetaC4, s₀] at hA hnn hker ⊢
  rw [hA, tildeA_def, hker, hnn, thetaProcessGrid_def]; ring

private lemma prod_deriv_sigma_lp4_and_uc_c4 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    let g : ℝ → Ω → ℝ := fun s ω ↦ σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)
    ∃ M_g4 : ℝ, 0 ≤ M_g4 ∧ Measurable (Function.uncurry g) ∧
      (∀ s ∈ Icc 0 (T : ℝ), MemLp (g s) 4 P ∧ ∫ ω, g s ω ^ 4 ∂P ≤ M_g4) ∧
      (∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc 0 (T : ℝ), ∀ t ∈ Icc 0 (T : ℝ),
        |s - t| ≤ δ → ∫ ω, (g s ω - g t ω) ^ 4 ∂P ≤ η) := by
  intro g
  obtain ⟨hX_lp8, M_X8, _, hX_le8⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 4
  obtain ⟨C₄, _, hinc4⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 4) (by norm_num)
  obtain ⟨C₈, hC₈_pos, hinc8⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 8) (by norm_num)
  let M_σ8 : ℝ := |σ 0| + (L : ℝ) * M_X8
  have hM_σ8_nn : 0 ≤ M_σ8 := by positivity
  have h8 : ((2 * 4 : ℕ) : ℝ≥0∞) = 8 := by norm_num
  have hσ_bd : ∀ u ≤ T, MemLp (fun ω ↦ σ (X u ω)) 8 P ∧
      (eLpNorm (fun ω ↦ σ (X u ω)) 8 P).toReal ≤ M_σ8 := fun u hu ↦ by
    have h := memLp_sigma_comp_and_le hσ (k := 4) (by norm_num) hX.stronglyPredictable
      (hX_lp8 u hu)
    rw [h8] at h
    exact ⟨h.1, h.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by rw [← h8]; exact hX_le8 u hu) L.coe_nonneg))⟩
  have hσ_pow8 : ∀ u ≤ T, ∫ ω, |σ (X u ω)| ^ 8 ∂P ≤ M_σ8 ^ 8 := fun u hu ↦ by
    simpa only [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integral_rpow_abs_le_of_eLpNorm_le (hσ_bd u hu).1 (k := 4) (p := 8) (by norm_num)
        (by norm_num) hM_σ8_nn (hσ_bd u hu).2
  have hσ_pow4 : ∀ u ≤ T, ∫ ω, |σ (X u ω)| ^ 4 ∂P ≤ M_σ8 ^ 4 := fun u hu ↦ by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integral_rpow_abs_le_of_eLpNorm_le (hσ_bd u hu).1 (k := 4) (p := 4) (by norm_num)
        (by norm_num) hM_σ8_nn (hσ_bd u hu).2
  have hXm := measurable_uncurry_of_isStronglyPredictable hX.stronglyPredictable
  have hg_m : Measurable (Function.uncurry g) :=
    ((measurable_deriv_of_hasDerivAt_cl hσ.continuous hσ').comp hXm).mul
      (hσ.continuous.measurable.comp hXm)
  let M_g4 : ℝ := (L : ℝ) ^ 4 * M_σ8 ^ 4
  have hg_lp4 : ∀ s ∈ Icc 0 (T : ℝ), MemLp (g s) 4 P ∧ ∫ ω, g s ω ^ 4 ∂P ≤ M_g4 := fun s hs ↦ by
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hsm : AEStronglyMeasurable (g s) P :=
      (hg_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hmono : ∀ ω, |g s ω| ≤ (L : ℝ) * |σ (X (Real.toNNReal s) ω)| := fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' _))
        (abs_nonneg _)
    have hmem4 : MemLp (g s) 4 P := (((hσ_bd _ hsT).1.mono_exponent (by norm_num)).const_smul
      (L : ℝ)).mono hsm (.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg L.coe_nonneg] using hmono ω)
    have hint_rhs : Integrable (fun ω ↦ (L : ℝ) ^ 4 * |σ (X (Real.toNNReal s) ω)| ^ 4) P :=
      (integrable_pow_four_c4 ((hσ_bd _ hsT).1.abs.mono_exponent (by norm_num))).const_mul _
    refine ⟨hmem4, (integral_mono (integrable_pow_four_c4 hmem4) hint_rhs fun ω ↦ by
      rw [← abs_pow_four_c4 (g s ω), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmono ω) 4).trans ?_⟩
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hσ_pow4 _ hsT) (by positivity)
  refine ⟨M_g4, by positivity, hg_m, hg_lp4, fun η hη ↦ ?_⟩
  let H₀ : ℝ := |H|
  let C_A : ℝ := 16 * H₀ ^ 4 * Real.sqrt (C₈ ^ β) * M_σ8 ^ 4
  let C_B : ℝ := 16 * (L : ℝ) ^ 8 * C₄
  let e₁ : ℝ := 4 * β * (α + 1 / 2)
  let e₂ : ℝ := 4 * (α + 1 / 2)
  have he₁ : 0 < e₁ := mul_pos (mul_pos (by norm_num) hβ0) (by linarith)
  have he₂ : 0 < e₂ := mul_pos (by norm_num) (by linarith)
  let δ : ℝ := min ((η / (2 * C_A + 1)) ^ (1 / e₁)) ((η / (2 * C_B + 1)) ^ (1 / e₂))
  refine ⟨δ, lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _), fun s hs t ht hst ↦ ?_⟩
  let s₀ : ℝ≥0 := Real.toNNReal s; let t₀ : ℝ≥0 := Real.toNNReal t
  have hsT : s₀ ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have htT : t₀ ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hcoe_st : |(s₀ : ℝ) - (t₀ : ℝ)| = |s - t| := by
    rw [Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1]
  let Δ : Ω → ℝ := fun ω ↦ |X s₀ ω - X t₀ ω|
  have hΔ8 : MemLp Δ 8 P := ((h8 ▸ hX_lp8 s₀ hsT).sub (h8 ▸ hX_lp8 t₀ htT)).abs
  have hΔ4_lp2 : MemLp (fun ω ↦ Δ ω ^ 4) 2 P := by
    have hΔ2 : MemLp (fun ω ↦ Δ ω ^ 2) 4 P := by
      simpa only [sq] using hΔ8.fun_mul (hpqr := holder884_c4) hΔ8
    simpa only [show ∀ x : ℝ, x ^ 4 = x ^ 2 * x ^ 2 by intro; ring] using
      hΔ2.fun_mul (hpqr := holder442_c4) hΔ2
  have hΔ8_int : Integrable (fun ω ↦ Δ ω ^ 8) P := by
    simpa only [show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro; ring] using hΔ4_lp2.integrable_sq
  have hrpow_dom : ∀ {x r : ℝ} {k : ℕ}, 0 ≤ x → 0 ≤ r → r ≤ (k : ℝ) → x ^ r ≤ 1 + x ^ k :=
    fun {x r k} hx hr hrk ↦ by
      rcases le_total x 1 with hx1 | hx1
      · exact (Real.rpow_le_one hx hx1 hr).trans (le_add_of_nonneg_right (pow_nonneg hx k))
      · refine (Real.rpow_le_rpow_of_exponent_le hx1 hrk).trans ?_
        rw [Real.rpow_natCast]; exact le_add_of_nonneg_left zero_le_one
  have hΔ4β_lp2 : MemLp (fun ω ↦ Δ ω ^ (4 * β)) 2 P :=
    ((memLp_const (1 : ℝ)).add hΔ4_lp2).mono
      ((hΔ8.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          Real.norm_of_nonneg (add_nonneg zero_le_one (pow_nonneg (abs_nonneg _) 4))]
        exact hrpow_dom (abs_nonneg _) (by positivity)
          (by show 4 * β ≤ ((4 : ℕ) : ℝ); norm_num; linarith))
  have hΔ8β_int : Integrable (fun ω ↦ Δ ω ^ (8 * β)) P :=
    ((integrable_const (1 : ℝ)).add hΔ8_int).mono'
      ((hΔ8.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hrpow_dom (abs_nonneg _) (by positivity)
          (by show 8 * β ≤ ((8 : ℕ) : ℝ); norm_num; linarith))
  have hσ_lp2 : MemLp (fun ω ↦ |σ (X s₀ ω)| ^ 4) 2 P := by
    have ha : MemLp (fun ω ↦ |σ (X s₀ ω)|) 8 P := (hσ_bd s₀ hsT).1.abs
    have ha2 : MemLp (fun ω ↦ |σ (X s₀ ω)| ^ 2) 4 P := by
      simpa only [sq] using ha.fun_mul (hpqr := holder884_c4) ha
    simpa only [show ∀ x : ℝ, x ^ 4 = x ^ 2 * x ^ 2 by intro; ring] using
      ha2.fun_mul (hpqr := holder442_c4) ha2
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hΔ4β_lp2 hσ_lp2
  simp_rw [show ∀ ω, (Δ ω ^ (4 * β)) ^ 2 = Δ ω ^ (8 * β) by
    intro ω; rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring,
    show ∀ ω, (|σ (X s₀ ω)| ^ 4) ^ 2 = |σ (X s₀ ω)| ^ 8 by intro; ring] at hcs
  have hjen : ∫ ω, Δ ω ^ (8 * β) ∂P ≤ (∫ ω, Δ ω ^ 8 ∂P) ^ β := by
    have hpow : (fun ω ↦ Δ ω ^ (8 * β)) = fun ω ↦ (Δ ω ^ 8) ^ β := funext fun ω ↦ by
      dsimp only [Δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    rw [hpow]
    exact integral_rpow_le_rpow_integral_of_pos_le_one (fun _ ↦ by positivity) hβ0 hβ1 hΔ8_int
      (hpow ▸ hΔ8β_int)
  have hinc8' : ∫ ω, Δ ω ^ 8 ∂P ≤ C₈ * |s - t| ^ (8 * (α + 1 / 2)) := by
    rw [show (fun ω ↦ Δ ω ^ 8) = fun ω ↦ |X t₀ ω - X s₀ ω| ^ (8 : ℝ) from
      funext fun ω ↦ by simp only [Δ, abs_sub_comm]; norm_cast,
      ← hcoe_st, abs_sub_comm (s₀ : ℝ) (t₀ : ℝ)]
    exact hinc8 s₀ hsT t₀ htT
  have hinc4' : ∫ ω, Δ ω ^ 4 ∂P ≤ C₄ * |s - t| ^ (4 * (α + 1 / 2)) := by
    rw [show (fun ω ↦ Δ ω ^ 4) = fun ω ↦ |X t₀ ω - X s₀ ω| ^ (4 : ℝ) from
      funext fun ω ↦ by simp only [Δ, abs_sub_comm]; norm_cast,
      ← hcoe_st, abs_sub_comm (s₀ : ℝ) (t₀ : ℝ)]
    exact hinc4 s₀ hsT t₀ htT
  have hΔ8β_bd : Real.sqrt (∫ ω, Δ ω ^ (8 * β) ∂P) ≤ Real.sqrt (C₈ ^ β) * |s - t| ^ e₁ := by
    refine (Real.sqrt_le_sqrt (hjen.trans (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ by positivity) hinc8' hβ0.le))).trans_eq ?_
    rw [Real.mul_rpow hC₈_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), Real.sqrt_mul (Real.rpow_nonneg hC₈_pos.le _)]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; congr 1
    dsimp only [e₁]; ring
  have hσ8_rt : Real.sqrt (∫ ω, |σ (X s₀ ω)| ^ 8 ∂P) ≤ M_σ8 ^ 4 :=
    (Real.sqrt_le_sqrt (hσ_pow8 s₀ hsT)).trans_eq (by
      rw [show M_σ8 ^ 8 = (M_σ8 ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)])
  have htermA_bd : ∫ ω, Δ ω ^ (4 * β) * |σ (X s₀ ω)| ^ 4 ∂P ≤
      Real.sqrt (C₈ ^ β) * M_σ8 ^ 4 * |s - t| ^ e₁ := by
    have hrt : ∫ ω, Δ ω ^ (4 * β) * |σ (X s₀ ω)| ^ 4 ∂P ≤
        Real.sqrt (∫ ω, Δ ω ^ (8 * β) ∂P) * Real.sqrt (∫ ω, |σ (X s₀ ω)| ^ 8 ∂P) := by
      rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (pow_nonneg (abs_nonneg _) 4)), ← Real.sqrt_mul (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.sqrt_le_sqrt hcs
    exact hrt.trans ((mul_le_mul hΔ8β_bd hσ8_rt (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by ring))
  have hI_A : Integrable (fun ω ↦ 16 * H₀ ^ 4 * (Δ ω ^ (4 * β) * |σ (X s₀ ω)| ^ 4)) P :=
    (hΔ4β_lp2.integrable_mul hσ_lp2).const_mul _
  have hI_B : Integrable (fun ω ↦ 16 * (L : ℝ) ^ 8 * Δ ω ^ 4) P :=
    (memLp_one_iff_integrable.mp (hΔ4_lp2.mono_exponent one_le_two)).const_mul _
  have hpt : ∀ ω, (g s ω - g t ω) ^ 4 ≤ 16 * H₀ ^ 4 * (Δ ω ^ (4 * β) * |σ (X s₀ ω)| ^ 4) +
      16 * (L : ℝ) ^ 8 * Δ ω ^ 4 := fun ω ↦ by
    have h3 : |g s ω - g t ω| ≤ H₀ * Δ ω ^ β * |σ (X s₀ ω)| + (L : ℝ) ^ 2 * Δ ω := by
      rw [show g s ω - g t ω = (σ' (X s₀ ω) - σ' (X t₀ ω)) * σ (X s₀ ω) +
          σ' (X t₀ ω) * (σ (X s₀ ω) - σ (X t₀ ω)) by dsimp only [g]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hσ'_hol _ _).trans (mul_le_mul_of_nonneg_right
          (le_abs_self H) (Real.rpow_nonneg (abs_nonneg _) _))) (abs_nonneg _)
      · rw [abs_mul, show (L : ℝ) ^ 2 * Δ ω = (L : ℝ) * ((L : ℝ) * Δ ω) by ring]
        exact mul_le_mul (abs_deriv_le_of_lipschitz hσ (hσ' _))
          (by simpa only [Real.dist_eq] using hσ.dist_le_mul (X s₀ ω) (X t₀ ω))
          (abs_nonneg _) L.coe_nonneg
    have h4 : (g s ω - g t ω) ^ 4 ≤ (H₀ * Δ ω ^ β * |σ (X s₀ ω)| + (L : ℝ) ^ 2 * Δ ω) ^ 4 := by
      rw [← abs_pow_four_c4]; exact pow_le_pow_left₀ (abs_nonneg _) h3 4
    refine h4.trans ((add_pow_four_le_c4 _ _).trans_eq ?_)
    have hβp : (Δ ω ^ β) ^ 4 = Δ ω ^ (4 * β) := by
      rw [← Real.rpow_natCast (Δ ω ^ β) 4, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    rw [mul_pow, mul_pow, hβp, mul_pow, ← pow_mul]; ring
  have hint_le : ∫ ω, (g s ω - g t ω) ^ 4 ∂P ≤ C_A * |s - t| ^ e₁ + C_B * |s - t| ^ e₂ := by
    refine (integral_mono (integrable_pow_four_c4 ((hg_lp4 s hs).1.sub (hg_lp4 t ht).1))
      (hI_A.fun_add hI_B) hpt).trans ?_
    rw [integral_add hI_A hI_B, integral_const_mul, integral_const_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left htermA_bd (by positivity)).trans_eq (by dsimp only [C_A]; ring))
      ((mul_le_mul_of_nonneg_left hinc4' (by positivity)).trans_eq (by dsimp only [C_B]; ring))
  have hterm_le : ∀ {C e : ℝ}, 0 ≤ C → 0 < e → |s - t| ≤ (η / (2 * C + 1)) ^ (1 / e) →
      C * |s - t| ^ e ≤ η / 2 := fun {C e} hC he hle ↦ by
    have h1 : |s - t| ^ e ≤ η / (2 * C + 1) :=
      (Real.rpow_le_rpow (abs_nonneg _) hle he.le).trans_eq (by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one])
    refine (mul_le_mul_of_nonneg_left h1 hC).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith [hterm_le (by positivity) he₁ (hst.trans (min_le_left _ _)),
    hterm_le (by positivity) he₂ (hst.trans (min_le_right _ _))]

end Helpers

/-! ### 2. Condition `(C4)`: uniform-in-`τ` $L^2(P)$ and `TendstoInMeasure` convergence -/

private lemma unif_cross_covariation_tendsto_c4 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {t₁ : ℝ≥0} (ht₁ : t₁ ≤ T) :
    let V : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω' ↦
      volterraKernel α (t₁ : ℝ) (s : ℝ) * σ' (X s ω') * thetaPred n α (X_n n) (A_mod n) s ω'
    (∀ {n : ℕ}, 0 < n → ∀ τ ≤ T, Integrable (fun ω ↦ itoCovariation (V n) 1 τ ω ^ 2) P) ∧
    (∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ τ ≤ T,
      ∫ ω, itoCovariation (V n) 1 τ ω ^ 2 ∂P < ε) := by
  intro V
  have ht₁T : (t₁ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht₁
  let φ : ℝ → ℝ := fun s ↦ ((t₁ : ℝ) - s) ^ α
  have hφ_meas : Measurable φ := (measurable_const.sub measurable_id).pow_const α
  have hφ_nn : ∀ s ∈ Icc 0 (t₁ : ℝ), 0 ≤ φ s := fun s hs ↦
    Real.rpow_nonneg (sub_nonneg.mpr hs.2) α
  have hφ_int : IntegrableOn φ (Icc 0 (t₁ : ℝ)) volume :=
    integrableOn_rpow_sub_cl hα_lo t₁.coe_nonneg
  have hφ_cont : ContinuousOn φ (Ico 0 (t₁ : ℝ)) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (sub_ne_zero.mpr hs.2.ne')
  obtain ⟨M_g4, hM_g4, hg_meas, hg_lp4, hg_uc⟩ :=
    prod_deriv_sigma_lp4_and_uc_c4 hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol hX
  obtain ⟨M_θ2, hM_θ2, hθ_lp2⟩ := memLp_thetaPred_two_mul_and_le hW hc hα_lo hα_hi hσ hX_n hX
    hA_pred hA_ae (k := 1) le_rfl
  obtain ⟨M_pg, hM_pg, hpg_bd⟩ := unif_L2_thetaProcessGrid hW hc hα_lo hα_hi hσ hX_n hX
  obtain ⟨M_co, _, hco_bd⟩ := unif_L4_thetaCollapse hW hc hα_lo hα_hi hσ hX
  obtain ⟨M_I4_raw, hM_I4_raw, hIc_bd4⟩ := memLp_collapseIto_two_mul_le_unif hW hc hα_lo hα_hi
    (k := 2) (by norm_num)
  let I_coll : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦
    if hn : 0 < n then (exists_measurable_mod_psiCollapseIto hW hc hn hα_lo hα_hi T).choose
    else 0
  have hIc_meas : ∀ {n : ℕ}, 0 < n →
      Measurable (fun q : ℝ × Ω ↦ I_coll n (Real.toNNReal q.1) q.2) := fun {n} hn ↦ by
    simp only [I_coll, hn, ↓reduceDIte]
    exact (exists_measurable_mod_psiCollapseIto hW hc hn hα_lo hα_hi T).choose_spec.1
  have hIc_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, I_coll n s =ᵐ[P] fun ω ↦
      hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω := fun {n} hn ↦ by
    simp only [I_coll, hn, ↓reduceDIte]
    exact (exists_measurable_mod_psiCollapseIto hW hc hn hα_lo hα_hi T).choose_spec.2.1
  have hσ'_meas : Measurable σ' := measurable_deriv_of_hasDerivAt_cl hσ.continuous hσ'
  have hσ'_bd : ∀ x, |σ' x| ≤ (L : ℝ) := fun x ↦ abs_deriv_le_of_lipschitz hσ (hσ' x)
  have hσ'X_meas : Measurable (Function.uncurry fun s ω ↦ σ' (X (Real.toNNReal s) ω)) :=
    hσ'_meas.comp (measurable_uncurry_of_isStronglyPredictable hX.stronglyPredictable)
  let g : ℝ → Ω → ℝ := fun s ω ↦ σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)
  let Pn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦
    σ' (X (Real.toNNReal s) ω) * thetaPred n α (X_n n) (A_mod n) (Real.toNNReal s) ω
  let Gn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦
    σ' (X (Real.toNNReal s) ω) * gridScaledThetaC4 n α (X_n n) (A_mod n) s ω
  let Zn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦
    (n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω
  let Kn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦ g s ω * Zn n s ω
  have hPn_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (Pn n)) := fun {n} hn ↦
    hσ'X_meas.mul (measurable_uncurry_of_isStronglyPredictable
      (isStronglyPredictable_thetaPred (hX_n hn).stronglyPredictable (hA_pred hn)))
  have hGn_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (Gn n)) := fun {n} hn ↦
    hσ'X_meas.mul (measurable_uncurry_gridScaledThetaC4 (hX_n hn).stronglyPredictable (hA_pred hn))
  have hZn_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (Zn n)) := fun {n} hn ↦
    measurable_const.mul (hIc_meas hn)
  have hKn_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (Kn n)) := fun {n} hn ↦
    hg_meas.mul (hZn_meas hn)
  have h4 : ((2 * 2 : ℕ) : ℝ≥0∞) = 4 := by norm_num
  have h2 : ((2 * 1 : ℕ) : ℝ≥0∞) = 2 := by norm_num
  let M_Z4 : ℝ := M_I4_raw ^ 4
  have hZn_lp4 : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 (t₁ : ℝ),
      MemLp (Zn n s) 4 P ∧ ∫ ω, Zn n s ω ^ 4 ∂P ≤ M_Z4 := fun {n} hn s hs ↦ by
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht₁T)
    obtain ⟨hmem4, hle4⟩ := hIc_bd4 hn (hIc_ae hn) _ hsT
    rw [h4] at hmem4 hle4
    have hm4 : MemLp (Zn n s) 4 P := hmem4.const_mul _
    have hi4 := integral_rpow_abs_le_of_eLpNorm_le hm4 (k := 2) (p := 4) (by norm_num)
      (by norm_num) hM_I4_raw.le (eLpNorm_rpow_scale_le_c4 hn hle4)
    simp_rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow_four_c4] at hi4
    exact ⟨hm4, hi4⟩
  have hZn_dec : ∀ ε_Z > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ c d : ℝ,
      0 ≤ c → c ≤ d → d ≤ (t₁ : ℝ) → ∫ ω, (∫ s in c..d, Zn n s ω) ^ 4 ∂P < ε_Z := fun ε_Z hεZ ↦ by
    obtain ⟨N, hN⟩ := tendsto_sup_integral_pow_four_collapseLinear hW hc hα_lo hα_hi I_coll
      (fun hn ↦ hIc_meas hn) (fun hn ↦ hIc_ae hn) ε_Z hεZ
    exact ⟨max N 1, le_max_right _ _, fun n hn c d hc' hcd hdt ↦
      hN n ((le_max_left _ _).trans hn) c d hc' hcd (hdt.trans ht₁T)⟩
  have htK := tendsto_sup_phi_mul_collapse t₁.coe_nonneg hM_g4 (by positivity : 0 ≤ M_Z4)
    hφ_meas hφ_nn hφ_int hφ_cont hg_meas
    (fun s hs ↦ hg_lp4 s ⟨hs.1, hs.2.trans ht₁T⟩)
    (fun η hη ↦ let ⟨δ, hδ, h⟩ := hg_uc η hη; ⟨δ, hδ, fun s hs t ht hst ↦
      h s ⟨hs.1, hs.2.trans ht₁T⟩ t ⟨ht.1, ht.2.trans ht₁T⟩ hst⟩)
    hZn_meas hZn_lp4 hZn_dec
  let M_L2 : ℝ := max ((L : ℝ) ^ 2 * max (M_θ2 ^ 2) (M_pg ^ 2))
    (Real.sqrt M_g4 * Real.sqrt M_Z4) + 1
  have hM_L2_nn : 0 ≤ M_L2 := by positivity
  have hL2_mul : ∀ {s : ℝ} {U : Ω → ℝ} {B : ℝ},
      AEStronglyMeasurable (fun ω ↦ σ' (X (Real.toNNReal s) ω) * U ω) P →
      MemLp U 2 P → (eLpNorm U 2 P).toReal ≤ B → 0 ≤ B → (L : ℝ) ^ 2 * B ^ 2 ≤ M_L2 →
      MemLp (fun ω ↦ σ' (X (Real.toNNReal s) ω) * U ω) 2 P ∧
        ∫ ω, (σ' (X (Real.toNNReal s) ω) * U ω) ^ 2 ∂P ≤ M_L2 := fun {s U B} hsm hU hUB hB hBM ↦ by
    have hm : MemLp (fun ω ↦ σ' (X (Real.toNNReal s) ω) * U ω) 2 P :=
      (hU.const_smul (L : ℝ)).mono hsm (.of_forall fun ω ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg L.coe_nonneg]
        exact mul_le_mul_of_nonneg_right (hσ'_bd _) (abs_nonneg _))
    have hsq : ∫ ω, U ω ^ 2 ∂P ≤ B ^ 2 := by
      rw [← eLpNorm_two_toReal_sq_eq_integral_sq_cl hU]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hUB 2
    refine ⟨hm, (integral_mono hm.integrable_sq (hU.integrable_sq.const_mul ((L : ℝ) ^ 2))
      fun ω ↦ by
        rw [mul_pow, ← sq_abs (σ' _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hσ'_bd _) 2)
          (sq_nonneg _)).trans ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans hBM
  have hP_bd : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Ioc 0 (t₁ : ℝ),
      MemLp (Pn n s) 2 P ∧ ∫ ω, Pn n s ω ^ 2 ∂P ≤ M_L2 := fun {n} hn s hs ↦ by
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht₁T)
    obtain ⟨hmem, hle⟩ := hθ_lp2 hn hsT
    rw [h2] at hmem hle
    exact hL2_mul ((hPn_meas hn).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hmem hle hM_θ2.le (by
        dsimp only [M_L2]
        linarith [le_max_left ((L : ℝ) ^ 2 * max (M_θ2 ^ 2) (M_pg ^ 2))
          (Real.sqrt M_g4 * Real.sqrt M_Z4),
          mul_le_mul_of_nonneg_left (le_max_left (M_θ2 ^ 2) (M_pg ^ 2)) (sq_nonneg (L : ℝ))])
  have hG_bd : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Ioc 0 (t₁ : ℝ),
      MemLp (Gn n s) 2 P ∧ ∫ ω, Gn n s ω ^ 2 ∂P ≤ M_L2 := fun {n} hn s hs ↦ by
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht₁T)
    obtain ⟨hmem, hle⟩ := hpg_bd hn _ hsT
    have hae := gridScaledThetaC4_ae_eq_thetaProcessGrid hW α σ (X_n n) X (A_mod n) (hA_ae hn)
      (hs.2.trans ht₁T)
    exact hL2_mul ((hGn_meas hn).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hmem.ae_eq hae.symm) (by rwa [eLpNorm_congr_ae hae]) hM_pg.le (by
        dsimp only [M_L2]
        linarith [le_max_left ((L : ℝ) ^ 2 * max (M_θ2 ^ 2) (M_pg ^ 2))
          (Real.sqrt M_g4 * Real.sqrt M_Z4),
          mul_le_mul_of_nonneg_left (le_max_right (M_θ2 ^ 2) (M_pg ^ 2)) (sq_nonneg (L : ℝ))])
  have hK_bd : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Ioc 0 (t₁ : ℝ),
      MemLp (Kn n s) 2 P ∧ ∫ ω, Kn n s ω ^ 2 ∂P ≤ M_L2 := fun {n} hn s hs ↦ by
    have hp := prod_memLp_two_of_memLp_four hM_g4 (hg_lp4 s ⟨hs.1.le, hs.2.trans ht₁T⟩).1
      (hg_lp4 s ⟨hs.1.le, hs.2.trans ht₁T⟩).2 (hZn_lp4 hn s ⟨hs.1.le, hs.2⟩).1
      (hZn_lp4 hn s ⟨hs.1.le, hs.2⟩).2
    exact ⟨hp.1, hp.2.trans (by
      dsimp only [M_L2]
      linarith [le_max_right ((L : ℝ) ^ 2 * max (M_θ2 ^ 2) (M_pg ^ 2))
        (Real.sqrt M_g4 * Real.sqrt M_Z4)])⟩
  let η₂ : ℕ → ℝ := fun n ↦ (L : ℝ) ^ 2 * ⨆ s : Set.Iic T,
    (n : ℝ) ^ (2 * α + 1) * ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X s.1 ω -
      thetaCollapse hW n α σ X s.1 ω) ^ 2 ∂P
  have hη₂_lim : Tendsto η₂ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_sup_thetaProcessGrid_sub_thetaCollapse hW hc hα_lo hα_hi hσ hX_n hX).const_mul _
  have hGK_bd : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 (T : ℝ),
      ∫ ω, (Gn n s ω - Kn n s ω) ^ 2 ∂P ≤ η₂ n := fun {n} hn s hs ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hpow : (n : ℝ) ^ (2 * α + 1) = ((n : ℝ) ^ (α + 1 / 2)) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hbda : BddAbove (Set.range fun t : Set.Iic T ↦ (n : ℝ) ^ (2 * α + 1) *
        ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X t.1 ω -
          thetaCollapse hW n α σ X t.1 ω) ^ 2 ∂P) := by
      refine ⟨2 * M_pg ^ 2 + 2 * M_co ^ 2, ?_⟩
      rintro _ ⟨t, rfl⟩; dsimp only
      have hp1 := hpg_bd hn t.1 t.2; have hp2 := hco_bd hn t.1 t.2
      have h2' := hp2.1.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
      have hsq1 : ∫ ω, ((n : ℝ) ^ (α + 1 / 2) *
          thetaProcessGrid hW n α σ (X_n n) X t.1 ω) ^ 2 ∂P ≤ M_pg ^ 2 := by
        rw [← eLpNorm_two_toReal_sq_eq_integral_sq_cl hp1.1]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg hp1.2 2
      have hsq2 : ∫ ω, ((n : ℝ) ^ (α + 1 / 2) * thetaCollapse hW n α σ X t.1 ω) ^ 2 ∂P ≤
          M_co ^ 2 := by
        rw [← eLpNorm_two_toReal_sq_eq_integral_sq_cl h2']
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg ((ENNReal.toReal_mono hp2.1.eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4))).trans hp2.2) 2
      have hadd := integral_mono (hp1.1.sub h2').integrable_sq
        ((hp1.1.integrable_sq.const_mul 2).fun_add (h2'.integrable_sq.const_mul 2)) fun ω ↦ by
        dsimp only [Pi.sub_apply]
        nlinarith [sq_nonneg ((n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X t.1 ω +
          (n : ℝ) ^ (α + 1 / 2) * thetaCollapse hW n α σ X t.1 ω)]
      rw [integral_add (hp1.1.integrable_sq.const_mul 2) (h2'.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at hadd
      have heq_int : (n : ℝ) ^ (2 * α + 1) *
          ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X t.1 ω -
            thetaCollapse hW n α σ X t.1 ω) ^ 2 ∂P =
          ∫ ω, ((n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X t.1 ω -
            (n : ℝ) ^ (α + 1 / 2) * thetaCollapse hW n α σ X t.1 ω) ^ 2 ∂P := by
        rw [← integral_const_mul]; congr 1 with ω; rw [hpow]; ring
      dsimp only [Pi.sub_apply] at hadd
      rw [heq_int]; linarith
    have hae_g := gridScaledThetaC4_ae_eq_thetaProcessGrid hW α σ (X_n n) X (A_mod n)
      (hA_ae hn) hs.2
    have hae_k := hIc_ae hn (Real.toNNReal s) hsT
    have hae_diff : (fun ω ↦ (Gn n s ω - Kn n s ω) ^ 2) =ᵐ[P]
        fun ω ↦ (σ' (X (Real.toNNReal s) ω) * ((n : ℝ) ^ (α + 1 / 2) *
          (thetaProcessGrid hW n α σ (X_n n) X (Real.toNNReal s) ω -
            thetaCollapse hW n α σ X (Real.toNNReal s) ω))) ^ 2 := by
      filter_upwards [hae_g, hae_k] with ω hg hk
      dsimp only [Gn, Kn, g, Zn]; rw [hg, hk, thetaCollapse_def]; ring
    rw [integral_congr_ae hae_diff]
    have hdiff_lp2 : MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) *
        (thetaProcessGrid hW n α σ (X_n n) X (Real.toNNReal s) ω -
          thetaCollapse hW n α σ X (Real.toNNReal s) ω)) 2 P :=
      ((hpg_bd hn _ hsT).1.sub ((hco_bd hn _ hsT).1.mono_exponent (by norm_num))).ae_eq
        (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
    have hdom : Integrable (fun ω ↦ (L : ℝ) ^ 2 * ((n : ℝ) ^ (2 * α + 1) *
        (thetaProcessGrid hW n α σ (X_n n) X (Real.toNNReal s) ω -
          thetaCollapse hW n α σ X (Real.toNNReal s) ω) ^ 2)) P :=
      (hdiff_lp2.integrable_sq.const_mul ((L : ℝ) ^ 2)).congr (.of_forall fun _ ↦ by
        dsimp only; rw [mul_pow, ← hpow])
    have hint_diff : Integrable (fun ω ↦ (σ' (X (Real.toNNReal s) ω) *
        ((n : ℝ) ^ (α + 1 / 2) * (thetaProcessGrid hW n α σ (X_n n) X (Real.toNNReal s) ω -
          thetaCollapse hW n α σ X (Real.toNNReal s) ω))) ^ 2) P :=
      hdom.mono' (((hσ'_meas.comp ((hX.stronglyPredictable.stronglyAdapted _).mono
        (ℱ.le _)).measurable).aestronglyMeasurable.mul hdiff_lp2.aestronglyMeasurable).pow 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, ← hpow, ← sq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hσ'_bd _) 2)
            (by positivity))
    refine (integral_mono hint_diff hdom fun ω ↦ ?_).trans ?_
    · rw [mul_pow, mul_pow, ← hpow, ← sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hσ'_bd _) 2)
        (by positivity)
    · rw [integral_const_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_ciSup hbda ⟨Real.toNNReal s, hsT⟩) (sq_nonneg _)
  let hi (G : ℝ → Ω → ℝ) (hGm : Measurable (Function.uncurry G)) {M η : ℝ} (hM : 0 ≤ M)
      (hGb : ∀ s ∈ Ioc 0 (t₁ : ℝ), MemLp (G s) 2 P ∧ ∫ ω, G s ω ^ 2 ∂P ≤ M) (hη : 0 ≤ η)
      (hGae : ∀ᵐ s ∂(volume.restrict (Ioo 0 (t₁ : ℝ))), ∫ ω, G s ω ^ 2 ∂P ≤ η) {u₀ : ℝ}
      (hu₀ : 0 ≤ u₀) (hut₁ : u₀ ≤ (t₁ : ℝ)) :=
    integral_sq_intervalIntegral_mul_le t₁.coe_nonneg hφ_meas
      (fun s hs ↦ hφ_nn s (Ioc_subset_Icc_self hs)) hφ_int hGm hM hGb hη hGae le_rfl hu₀ hut₁
  have hcov_ae : ∀ {n : ℕ}, 0 < n → ∀ τ : ℝ≥0,
      itoCovariation (V n) 1 τ =ᵐ[P]
        fun ω ↦ ∫ s in (0 : ℝ)..(min (t₁ : ℝ) (τ : ℝ)), φ s * Pn n s ω := fun {n} hn τ ↦ by
    let u₀ : ℝ := min (t₁ : ℝ) (τ : ℝ)
    have hu₀ : 0 ≤ u₀ := le_min t₁.coe_nonneg τ.coe_nonneg
    have hP_res := hi (Pn n) (hPn_meas hn) hM_L2_nn (hP_bd hn) hM_L2_nn
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hP_bd hn s ⟨hs.1, hs.2.le⟩).2)
      hu₀ (min_le_left _ _)
    filter_upwards [hP_res.1] with ω hPω
    rw [itoCovariation_apply, setIntegral_Ioc_nnvolume_eq_intervalIntegral_c4]
    have h_on : ∀ s ∈ Ioo 0 u₀, V n (Real.toNNReal s) ω * (1 : ℝ≥0 → Ω → ℝ) (Real.toNNReal s) ω =
        φ s * Pn n s ω := fun s hs ↦ by
      have hs1 : s < (t₁ : ℝ) := lt_of_lt_of_le hs.2 (min_le_left _ _)
      simp only [V, Pi.one_apply, mul_one, Real.coe_toNNReal s hs.1.le, volterraKernel_def,
        hs1, ↓reduceIte, φ, Pn]; ring
    have h_off : ∀ s ∈ Ioo u₀ (τ : ℝ),
        V n (Real.toNNReal s) ω * (1 : ℝ≥0 → Ω → ℝ) (Real.toNNReal s) ω = 0 := fun s hs ↦ by
      have ht1_le : (t₁ : ℝ) ≤ s := by
        rcases min_lt_iff.mp hs.1 with h | h
        · exact h.le
        · exact absurd hs.2 h.not_gt
      simp only [V, Pi.one_apply, mul_one, Real.coe_toNNReal s (hu₀.trans hs.1.le),
        volterraKernel_def, not_lt.mpr ht1_le, ↓reduceIte, zero_mul]
    rw [split_interval_zero_to_tau_c4 (min_le_right _ _)
      (intervalIntegrable_congr_Ioo_of_le hu₀ hPω h_on) h_off]
    exact intervalIntegral_congr_Ioo_of_le hu₀ h_on
  have hint_sq : ∀ {n : ℕ}, 0 < n → ∀ τ ≤ T,
      Integrable (fun ω ↦ itoCovariation (V n) 1 τ ω ^ 2) P := fun {n} hn τ _ ↦ by
    let u₀ : ℝ := min (t₁ : ℝ) (τ : ℝ)
    have hP_res := hi (Pn n) (hPn_meas hn) hM_L2_nn (hP_bd hn) hM_L2_nn
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hP_bd hn s ⟨hs.1, hs.2.le⟩).2)
      (le_min t₁.coe_nonneg τ.coe_nonneg) (min_le_left _ _)
    exact hP_res.2.1.congr ((hcov_ae hn τ).symm.mono fun ω hω ↦ congrArg (· ^ 2) hω)
  refine ⟨hint_sq, fun ε hε ↦ ?_⟩
  let C_φ : ℝ := ∫ s in (0 : ℝ)..(t₁ : ℝ), φ s
  obtain ⟨N3, _, hN3⟩ := htK (ε / 9) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hη₂_lim (ε / (9 * (C_φ ^ 2 + 1))) (by positivity)
  refine ⟨max N3 (max N2 1), le_trans (le_max_right _ _) (le_max_right _ _), fun n hn τ hτ ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn3, hn2, hn1⟩ := hn
  let u₀ : ℝ := min (t₁ : ℝ) (τ : ℝ)
  have hu₀ : 0 ≤ u₀ := le_min t₁.coe_nonneg τ.coe_nonneg
  have hut₁ : u₀ ≤ (t₁ : ℝ) := min_le_left _ _
  have hP_res := hi (Pn n) (hPn_meas hn1) hM_L2_nn (hP_bd hn1) hM_L2_nn
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hP_bd hn1 s ⟨hs.1, hs.2.le⟩).2) hu₀ hut₁
  have hG_res := hi (Gn n) (hGn_meas hn1) hM_L2_nn (hG_bd hn1) hM_L2_nn
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hG_bd hn1 s ⟨hs.1, hs.2.le⟩).2) hu₀ hut₁
  have hK_res := hi (Kn n) (hKn_meas hn1) hM_L2_nn (hK_bd hn1) hM_L2_nn
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hK_bd hn1 s ⟨hs.1, hs.2.le⟩).2) hu₀ hut₁
  have hsub_bd : ∀ {A B : ℝ → Ω → ℝ},
      (∀ s ∈ Ioc 0 (t₁ : ℝ), MemLp (A s) 2 P ∧ ∫ ω, A s ω ^ 2 ∂P ≤ M_L2) →
      (∀ s ∈ Ioc 0 (t₁ : ℝ), MemLp (B s) 2 P ∧ ∫ ω, B s ω ^ 2 ∂P ≤ M_L2) →
      ∀ s ∈ Ioc 0 (t₁ : ℝ), MemLp (fun ω ↦ A s ω - B s ω) 2 P ∧
        ∫ ω, (A s ω - B s ω) ^ 2 ∂P ≤ 4 * M_L2 := fun {A B} hA hB s hs ↦
    ⟨(hA s hs).1.sub (hB s hs).1, by
      have h1 := integral_mono ((hA s hs).1.sub (hB s hs).1).integrable_sq
        (((hA s hs).1.integrable_sq.const_mul 2).fun_add
          ((hB s hs).1.integrable_sq.const_mul 2)) fun ω ↦ by
        dsimp only [Pi.sub_apply]; nlinarith [sq_nonneg (A s ω + B s ω)]
      rw [integral_add ((hA s hs).1.integrable_sq.const_mul 2)
        ((hB s hs).1.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul] at h1
      dsimp only [Pi.sub_apply] at h1; linarith [(hA s hs).2, (hB s hs).2]⟩
  have h1_res := hi (fun s ω ↦ Pn n s ω - Gn n s ω) ((hPn_meas hn1).sub (hGn_meas hn1))
    (by positivity) (hsub_bd (hP_bd hn1) (hG_bd hn1)) le_rfl
    ((Filter.eventually_and.mpr ⟨ae_restrict_mem measurableSet_Ioo,
      ae_not_mem_grid_Ioo (t₁ : ℝ) n⟩).mono fun s hs ↦ by
        have hpeq : Pn n s = Gn n s := funext fun ω ↦ by
          dsimp only [Pn, Gn]
          rw [gridScaledThetaC4_eq_thetaPred_of_ne hn1 α (X_n n) (A_mod n) hs.1.1.le hs.2 ω]
        simp [hpeq]) hu₀ hut₁
  have hη₂_nn : 0 ≤ η₂ n :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hGK_bd hn1 0 ⟨le_rfl, T.coe_nonneg⟩)
  have h2_res := hi (fun s ω ↦ Gn n s ω - Kn n s ω) ((hGn_meas hn1).sub (hKn_meas hn1))
    (by positivity) (hsub_bd (hG_bd hn1) (hK_bd hn1)) hη₂_nn
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      hGK_bd hn1 s ⟨hs.1.le, hs.2.le.trans ht₁T⟩) hu₀ hut₁
  have h2_lt : ∫ ω, (∫ s in (0 : ℝ)..u₀, φ s * (Gn n s ω - Kn n s ω)) ^ 2 ∂P < ε / 9 := by
    have hη_lt : η₂ n < ε / (9 * (C_φ ^ 2 + 1)) := by
      have hd := hN2 n hn2; rw [Real.dist_eq, sub_zero, abs_of_nonneg hη₂_nn] at hd; exact hd
    refine h2_res.2.2.trans_lt ?_
    have h1 : C_φ ^ 2 * η₂ n ≤ C_φ ^ 2 * (ε / (9 * (C_φ ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left hη_lt.le (sq_nonneg C_φ)
    have h2 : C_φ ^ 2 * (ε / (9 * (C_φ ^ 2 + 1))) < ε / 9 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 9)]
      nlinarith [sq_nonneg C_φ]
    exact h1.trans_lt h2
  have h3_res := hN3 n hn3 0 u₀ le_rfl hu₀ hut₁
  have hsplit : itoCovariation (V n) 1 τ =ᵐ[P] fun ω ↦
      (∫ s in (0 : ℝ)..u₀, φ s * (Pn n s ω - Gn n s ω)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (Gn n s ω - Kn n s ω)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (g s ω * Zn n s ω)) := by
    filter_upwards [hcov_ae hn1 τ, hP_res.1, hG_res.1, hK_res.1] with ω hcov hPω hGω hKω
    rw [hcov]
    simp_rw [mul_sub, intervalIntegral.integral_sub hPω hGω,
      intervalIntegral.integral_sub hGω hKω]
    dsimp only [Kn]; ring
  rw [integral_congr_ae (hsplit.mono fun ω hω ↦ congrArg (· ^ 2) hω)]
  have hsum_int : Integrable (fun ω ↦
      ((∫ s in (0 : ℝ)..u₀, φ s * (Pn n s ω - Gn n s ω)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (Gn n s ω - Kn n s ω)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (g s ω * Zn n s ω))) ^ 2) P :=
    (hint_sq hn1 τ hτ).congr (hsplit.mono fun ω hω ↦ congrArg (· ^ 2) hω)
  have h3 := integral_sq_add3_le_c4 h1_res.2.1 h2_res.2.1 h3_res.1 hsum_int
  have h1_le : ∫ ω, (∫ s in (0 : ℝ)..u₀, φ s * (Pn n s ω - Gn n s ω)) ^ 2 ∂P ≤ 0 := by
    simpa only [mul_zero] using h1_res.2.2
  linarith [h3, h1_le, h2_lt, h3_res.2]

/-- Condition `(C4)` uniformly in $\tau \in [0, T]$ in $L^2(P)$ (`main.tex:628–635`): for every
$t_1 \le T$, the supremum over $\tau \in [0, T]$ of the $L^2(P)$ norm squared of
`itoCovariation (H n t₁) 1 τ` converges to `0`. -/
theorem tendsto_sup_integral_sq_itoCovariation_thetaPred_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {t₁ : ℝ≥0} (ht₁ : t₁ ≤ T) :
    Tendsto (fun n : ℕ ↦ ⨆ τ : Set.Iic T, ∫ ω, itoCovariation
      (fun s ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * σ' (X s ω') *
        thetaPred n α (X_n n) (A_mod n) s ω') 1 τ.1 ω ^ 2 ∂P) atTop (𝓝 0) := by
  have hunif := (unif_cross_covariation_tendsto_c4 hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol
    hX_n hX hA_pred hA_ae ht₁).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, _, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  have hle : (⨆ τ : Set.Iic T, ∫ ω, itoCovariation
      (fun s ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * σ' (X s ω') *
        thetaPred n α (X_n n) (A_mod n) s ω') 1 τ.1 ω ^ 2 ∂P) ≤ ε / 2 :=
    ciSup_le fun τ ↦ (hN n hn τ.1 τ.2).le
  linarith

/-- Condition `(C4)` in $L^2(P)$ (`main.tex:608–610`, `1371–1608`): for every `t₁ ≤ T` and
`τ ≤ T`, the cross-covariation `itoCovariation (H n t₁) 1 τ` with the driving Brownian motion
converges to `0` in $L^2(P)$. -/
theorem tendsto_integral_sq_itoCovariation_thetaPred_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {t₁ τ : ℝ≥0} (ht₁ : t₁ ≤ T) (hτ : τ ≤ T) :
    Tendsto (fun n : ℕ ↦ ∫ ω, itoCovariation
      (fun s ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * σ' (X s ω') *
        thetaPred n α (X_n n) (A_mod n) s ω') 1 τ ω ^ 2 ∂P) atTop (𝓝 0) := by
  have hunif := (unif_cross_covariation_tendsto_c4 hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol
    hX_n hX hA_pred hA_ae ht₁).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, _, hN⟩ := hunif ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hN n hn τ hτ

/-- Condition `(C4)` in probability (`TendstoInMeasure P`): for every `t₁ ≤ T` and `τ ≤ T`, the
cross-covariation `itoCovariation (H n t₁) 1 τ` with the driving Brownian motion converges in
probability to `0`. -/
theorem tendstoInMeasure_itoCovariation_thetaPred_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {t₁ τ : ℝ≥0} (ht₁ : t₁ ≤ T) (hτ : τ ≤ T) :
    TendstoInMeasure P
      (fun n ω ↦ itoCovariation
        (fun s ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * σ' (X s ω') *
          thetaPred n α (X_n n) (A_mod n) s ω') 1 τ ω)
      atTop 0 := by
  obtain ⟨hint, _⟩ := unif_cross_covariation_tendsto_c4 hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol
    hX_n hX hA_pred hA_ae ht₁
  exact tendstoInMeasure_zero_of_tendsto_integral_sq_c4
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hint hn τ hτ⟩)
    (tendsto_integral_sq_itoCovariation_thetaPred_one hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol
      hX_n hX hA_pred hA_ae ht₁ hτ)

end

end

end Papers.arxiv_2203_02460
