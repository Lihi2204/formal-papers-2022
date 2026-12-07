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
public import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Quadratic Covariation Convergence `(C1)`–`(C3)` for the Volterra Martingale CLT

Defines the strongly predictable Volterra integrand `volterraPredIntegrand`
$(t_1 - s)^\alpha \mathbf{1}_{\{s < t_1\}} \sigma'(X_s) \theta^{\mathrm{pred}}_{n,s}$ and
proves martingale convergence conditions `(C1)`–`(C3)` of Section 4.3
(`main.tex:593–1370`) in $L^2(P)$ and in probability
(`TendstoInMeasure P`), matching the bracket hypotheses of
`ProbabilityTheory.tendstoStablyKernel_vec_itoIntegral_of_covariation_tendsto`.

## Main declarations

* `Papers.«arxiv-2203.02460».volterraPredIntegrand`,
  `Papers.«arxiv-2203.02460».brownianIntegrable_volterraPredIntegrand`,
  `Papers.«arxiv-2203.02460».tildeA1_add_tildeC_ae_eq_itoIntegral_volterraPredIntegrand`:
  predictable Volterra integrand, Brownian integrability, and `P`-a.e. forcing identification at
  terminal horizon `T`.
* `Papers.«arxiv-2203.02460».ae_continuous_itoIntegral_volterraPredIntegrand`,
  `Papers.«arxiv-2203.02460».ae_continuous_itoCovariation_one`: conditions `(C1)` and `(C2)`
  (almost sure path continuity of the Volterra Itô integrals and Brownian covariations).
* `Papers.«arxiv-2203.02460».tendsto_integral_sq_itoCovariation_volterraPredIntegrand`,
  `Papers.«arxiv-2203.02460».tendstoInMeasure_itoCovariation_volterraPredIntegrand`: condition
  `(C3)` ($L^2(P)$ and `TendstoInMeasure` convergence of cross-time brackets to the repaired
  limiting covariance kernel with $\kappa_{2,\mathrm{true}}^2(\alpha)$).

## Source correspondence & errata

* `main.tex` (`arXiv:2203.02460v2`), Section 4.3 (`L565–1370`).
* Erratum (`main.tex:175, 593, 598, 606, 650–651`): the limiting bracket constant in `(C3)` is
  `kappa2TrueSq α` ($\kappa_{2,\mathrm{true}}^2(\alpha)$) rather than `kappa2PaperSq α`, and the
  time-truncation indicator is $\mathbf{1}_{[0, t_i]}(s)$ (`min (t₁ : ℝ) (t₂ : ℝ)`).
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Predictable Volterra integrand, forcing identification, and `(C1)`–`(C2)` -/

/-- Strongly predictable Volterra integrand
$(t - s)^\alpha \mathbf{1}_{\{s < t\}} \sigma'(X_s) \theta^{\mathrm{pred}}_{n,s}$ representing
$\widetilde{A}^{n,1}_t + \widetilde{C}^n_t$ as an Itô integral up to terminal time `T`. -/
def volterraPredIntegrand {Ω : Type*} (n : ℕ) (α : ℝ) (t : ℝ≥0) (σ' : ℝ → ℝ)
    (X X_n A_mod : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω) * thetaPred n α X_n A_mod s ω

theorem volterraPredIntegrand_def {Ω : Type*} (n : ℕ) (α : ℝ) (t : ℝ≥0) (σ' : ℝ → ℝ)
    (X X_n A_mod : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    volterraPredIntegrand n α t σ' X X_n A_mod s ω =
      volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω) * thetaPred n α X_n A_mod s ω := by rfl

@[simp]
theorem volterraPredIntegrand_apply {Ω : Type*} (n : ℕ) (α : ℝ) (t : ℝ≥0) (σ' : ℝ → ℝ)
    (X X_n A_mod : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    volterraPredIntegrand n α t σ' X X_n A_mod s ω =
      volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω) * thetaPred n α X_n A_mod s ω := by rfl

private lemma volterraPredIntegrand_eq_mul_assoc {Ω : Type*} (n : ℕ) (α : ℝ) (t : ℝ≥0)
    (σ' : ℝ → ℝ) (X X_n A_mod : ℝ≥0 → Ω → ℝ) :
    volterraPredIntegrand n α t σ' X X_n A_mod = fun (s : ℝ≥0) ω ↦
      volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω) * thetaPred n α X_n A_mod s ω) := by
  ext s ω; rw [volterraPredIntegrand_def, mul_assoc]

/-- `volterraPredIntegrand` is `BrownianIntegrable` on `(ℱ, P)` for every `n > 0` and `t ≤ T`. -/
theorem brownianIntegrable_volterraPredIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {n : ℕ} (hn : 0 < n) {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable ℱ P (volterraPredIntegrand n α t σ' X (X_n n) (A_mod n)) := by
  rw [volterraPredIntegrand_eq_mul_assoc]
  exact brownianIntegrable_volterraKernel_deriv_thetaPred hW hc hα_lo hα_hi hσ hσ' hX_n hX
    hA_pred hA_ae hn ht

/-- `P`-almost-everywhere identification of $\widetilde{A}^{n,1}_t + \widetilde{C}^n_t$ with the
terminal-time Itô integral `hW.itoIntegral (volterraPredIntegrand n α t σ' X (X_n n) (A_mod n)) T`
for every `n > 0` and `t ≤ T`. -/
theorem tildeA1_add_tildeC_ae_eq_itoIntegral_volterraPredIntegrand
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {n : ℕ} (hn : 0 < n) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω) =ᵐ[P]
      hW.itoIntegral (volterraPredIntegrand n α t σ' X (X_n n) (A_mod n)) T := by
  rw [volterraPredIntegrand_eq_mul_assoc]
  exact (tildeA1_add_tildeC_ae_eq_itoIntegral_thetaPred hW hc hα_lo hα_hi hσ hσ' hX_n hX
    hA_pred hA_ae hn ht).2

/-- Condition `(C1)` (`main.tex:593–595`): for every `n > 0` and `t₁ ≤ T`, the sample paths of
`t ↦ hW.itoIntegral (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n)) t` are `P`-a.s.
continuous on `ℝ≥0` (so maximum jump sizes vanish identically `P`-a.s.). -/
theorem ae_continuous_itoIntegral_volterraPredIntegrand
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {n : ℕ} (hn : 0 < n) {t₁ : ℝ≥0} (ht₁ : t₁ ≤ T) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦
      hW.itoIntegral (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n)) t ω) :=
  hW.ae_continuous_itoIntegral hc
    (brownianIntegrable_volterraPredIntegrand hW hc hα_lo hα_hi hσ hσ' hX_n hX hA_pred hA_ae hn ht₁)

/-- Condition `(C2)` (`main.tex:596–598`): for every `n > 0` and `t₁ ≤ T`, the covariation path
`t ↦ itoCovariation (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n)) 1 t` is `P`-a.s.
continuous on `ℝ≥0` (so maximum jump sizes vanish identically `P`-a.s.). -/
theorem ae_continuous_itoCovariation_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {n : ℕ} (hn : 0 < n) {t₁ : ℝ≥0} (ht₁ : t₁ ≤ T) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦
      itoCovariation (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n)) 1 t ω) := by
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (1 : ℝ))).mpr
      stronglyMeasurable_const
  exact ae_continuous_itoCovariation
    (brownianIntegrable_volterraPredIntegrand hW hc hα_lo hα_hi hσ hσ' hX_n hX hA_pred hA_ae hn
      ht₁).locallyBrownianIntegrable h1_loc

/-! ### 2. $L^2(P)$, Chebyshev, bracket-reduction, and moment helpers -/

section Helpers

lemma tendstoInMeasure_of_tendsto_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ (F n ω - G ω) ^ 2) P)
    (hlim : Tendsto (fun n ↦ ∫ ω, (F n ω - G ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P F atTop G := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_ne0 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  have hε2_top : ENNReal.ofReal (ε ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have htop : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, (F n ω - G ω) ^ 2 ∂P) /
      ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, ENNReal.zero_div] using
      ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hlim) (Or.inr hε2_ne0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hint] with n hn
  have hsub : {ω | ε ≤ dist (F n ω) (G ω)} ⊆ {ω | ε ^ 2 ≤ (F n ω - G ω) ^ 2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    simpa only [Set.mem_ofPred_eq, sq_abs] using pow_le_pow_left₀ hε.le hω 2
  have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hn (ε ^ 2)
  have h1 : P {ω | ε ≤ dist (F n ω) (G ω)} ≤
      ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ (F n ω - G ω) ^ 2}) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]; exact measure_mono hsub
  refine h1.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hε2_ne0) (Or.inl hε2_top), mul_comm,
    ← ENNReal.ofReal_mul hε2_pos.le]
  exact ENNReal.ofReal_le_ofReal hmk

lemma holder884_cc : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])

lemma holder442_cc : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])

private lemma holder16_16_8_cc : ENNReal.HolderTriple 16 16 8 :=
  .of_toReal (by norm_num [Real.holderTriple_iff])

private lemma abs_pow_four_cc (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

private lemma abs_pow_eight_cc (x : ℝ) : |x| ^ 8 = x ^ 8 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]

private lemma eLpNorm_mul_toReal_le_cc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p q r : ℝ≥0∞} [hpqr : ENNReal.HolderTriple p q r] {f g : Ω → ℝ}
    (hf : MemLp f p P) (hg : MemLp g q P) :
    (eLpNorm (fun ω ↦ f ω * g ω) r P).toReal ≤ (eLpNorm f p P).toReal * (eLpNorm g q P).toReal := by
  have hmul := eLpNorm_le_eLpNorm_mul_eLpNorm (· * ·) 1 continuous_mul
    hf.aestronglyMeasurable hg.aestronglyMeasurable
    (.of_forall fun _ ↦ by rw [nnNorm_mul, one_mul]) (hpqr := hpqr)
  rw [ENNReal.coe_one, one_mul] at hmul
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hmul).trans_eq
    ENNReal.toReal_mul

private lemma eLpNorm_rpow_scale_le_cc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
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

lemma memLp_pow_four_two_of_eight_cc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {h : Ω → ℝ} (hh : MemLp h 8 P) : MemLp (fun ω ↦ h ω ^ 4) 2 P := by
  have h2 : MemLp (fun ω ↦ h ω ^ 2) 4 P := by
    simpa only [sq] using hh.fun_mul (hpqr := holder884_cc) hh
  simpa only [show ∀ x : ℝ, x ^ 4 = x ^ 2 * x ^ 2 by intro; ring] using
    h2.fun_mul (hpqr := holder442_cc) h2

lemma integrable_pow_eight_cc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {h : Ω → ℝ} (hh : MemLp h 8 P) : Integrable (fun ω ↦ h ω ^ 8) P := by
  simpa only [show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro; ring] using
    (memLp_pow_four_two_of_eight_cc hh).integrable_sq

lemma integral_sq_add3_le_cc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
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

private lemma integral_sq_add4_le_cc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable (fun ω ↦ a ω ^ 2) P)
    (hb : Integrable (fun ω ↦ b ω ^ 2) P) (hc : Integrable (fun ω ↦ c ω ^ 2) P)
    (hd : Integrable (fun ω ↦ d ω ^ 2) P)
    (habcd : Integrable (fun ω ↦ (a ω + b ω + c ω + d ω) ^ 2) P) :
    ∫ ω, (a ω + b ω + c ω + d ω) ^ 2 ∂P ≤
      4 * ∫ ω, a ω ^ 2 ∂P + 4 * ∫ ω, b ω ^ 2 ∂P +
        4 * ∫ ω, c ω ^ 2 ∂P + 4 * ∫ ω, d ω ^ 2 ∂P := by
  have hdom : Integrable (fun ω ↦ 4 * a ω ^ 2 + 4 * b ω ^ 2 + 4 * c ω ^ 2 + 4 * d ω ^ 2) P :=
    (((ha.const_mul 4).fun_add (hb.const_mul 4)).fun_add (hc.const_mul 4)).fun_add (hd.const_mul 4)
  refine (integral_mono habcd hdom fun ω ↦ by
    nlinarith [sq_nonneg (a ω - b ω), sq_nonneg (a ω - c ω), sq_nonneg (a ω - d ω),
      sq_nonneg (b ω - c ω), sq_nonneg (b ω - d ω), sq_nonneg (c ω - d ω)]).trans_eq ?_
  rw [integral_add (((ha.const_mul 4).fun_add (hb.const_mul 4)).fun_add (hc.const_mul 4))
    (hd.const_mul 4), integral_add ((ha.const_mul 4).fun_add (hb.const_mul 4)) (hc.const_mul 4),
    integral_add (ha.const_mul 4) (hb.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma unif_L8_thetaProcessGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ s ≤ T,
      MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X s ω) 8 P ∧
        ∫ ω, ((n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X s ω) ^ 8 ∂P ≤ M := by
  obtain ⟨hX_lp16, M_X16, _, hX_le16⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 8
  obtain ⟨_, _, hXn_lp8⟩ := eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi
    X₀ hσ (T := T) (k := 4) (by norm_num)
  obtain ⟨C_ψ1, hC_ψ1_pos, h_psi1⟩ := lema2_psi1 hα_lo hα_hi
  obtain ⟨C_g, _, h_grid⟩ := eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution hW hc
    hα_lo hα_hi X₀ hσ (T := T) (k := 4) (by norm_num)
  let M_σ16 : ℝ := |σ 0| + (L : ℝ) * M_X16
  let M_I16 : ℝ := Real.sqrt (8 * (2 * 8 - 1)) * Real.sqrt C_ψ1
  let B8 : ℝ := M_σ16 * M_I16 + C_g + 1
  have h16 : ((2 * 8 : ℕ) : ℝ≥0∞) = 16 := by norm_num
  have h8 : ((2 * 4 : ℕ) : ℝ≥0∞) = 8 := by norm_num
  refine ⟨B8 ^ 8, by positivity, fun {n} hn s hs ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_const : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    stronglyMeasurable_const
  have h1_le16 : ∀ u ∈ Ioc (0 : ℝ≥0) s,
      (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * 8 : ℕ) P).toReal ≤ 1 := fun _ _ ↦ by
    rw [eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ]; simp
  have hσ_16 := memLp_sigma_comp_and_le hσ (k := 8) (by norm_num) hX.stronglyPredictable
    (hX_lp16 s hs)
  rw [h16] at hσ_16
  have hσ_16' : MemLp (fun ω ↦ σ (X s ω)) 16 P ∧
      (eLpNorm (fun ω ↦ σ (X s ω)) 16 P).toReal ≤ M_σ16 :=
    ⟨hσ_16.1, hσ_16.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by rw [← h16]; exact hX_le16 s hs) L.coe_nonneg))⟩
  have hf_zero : ∀ u : ℝ, (s : ℝ) ≤ u → thetaPsi1Trunc n α (s : ℝ) u = 0 :=
    fun u hu ↦ by simp [not_lt.mpr hu]
  have hf_int := intervalIntegrable_thetaPsi1Trunc_sq hn hα_lo s.coe_nonneg
  have hI_raw := eLpNorm_kernel_itoIntegral_two_mul_le_const hW hc (k := 8) (by norm_num)
    (measurable_thetaPsi1Trunc n α (s : ℝ)) hf_zero h1_const (fun _ _ ↦ memLp_const 1)
    zero_le_one h1_le16 hf_int
  have hI_mem : MemLp (hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s) 16 P := by
    rw [← h16]
    simpa only [mul_one] using memLp_kernel_itoIntegral_two_mul_of_le hW hc (k := 8)
      (by norm_num) (measurable_thetaPsi1Trunc n α (s : ℝ)) hf_zero h1_const
      (fun _ _ ↦ memLp_const 1) measurable_const h1_le16 (by simpa only [mul_one] using hf_int)
  have hint_le : ∫ u in (0 : ℝ)..(s : ℝ), thetaPsi1Trunc n α (s : ℝ) u ^ 2 ≤
      C_ψ1 * (n : ℝ) ^ (-(2 * α + 1)) := by
    rw [intervalIntegral_congr_Ioo_of_le s.coe_nonneg
      (g := fun u ↦ psi1 n α u (s : ℝ) ^ 2) fun _ hu ↦ by simp [hu.2]]
    exact le_mul_rpow_neg_of_rpow_mul_le hn (h_psi1 n hn (s : ℝ) s.coe_nonneg)
  have hI_le : (eLpNorm (hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s)
      16 P).toReal ≤ M_I16 * (n : ℝ) ^ (-(α + 1 / 2)) := by
    have hsqrt : Real.sqrt (∫ u in (0 : ℝ)..(s : ℝ), thetaPsi1Trunc n α (s : ℝ) u ^ 2) ≤
        Real.sqrt C_ψ1 * (n : ℝ) ^ (-(α + 1 / 2)) := by
      refine (Real.sqrt_le_sqrt hint_le).trans_eq ?_
      rw [Real.sqrt_mul hC_ψ1_pos.le, Real.sqrt_eq_rpow ((n : ℝ) ^ (-(2 * α + 1))),
        ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    rw [h16] at hI_raw; simp only [mul_one] at hI_raw
    exact hI_raw.trans (by
      dsimp only [M_I16]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hprod_mem : MemLp (fun ω ↦ σ (X s ω) *
      hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω) 8 P :=
    hσ_16'.1.fun_mul (hpqr := holder16_16_8_cc) hI_mem
  have hprod_le : (eLpNorm (fun ω ↦ σ (X s ω) *
      hW.itoIntegral (fun u _ ↦ thetaPsi1Trunc n α (s : ℝ) (u : ℝ)) s ω) 8 P).toReal ≤
      M_σ16 * (M_I16 * (n : ℝ) ^ (-(α + 1 / 2))) :=
    (eLpNorm_mul_toReal_le_cc (hpqr := holder16_16_8_cc) hσ_16'.1 hI_mem).trans
      (mul_le_mul hσ_16'.2 hI_le ENNReal.toReal_nonneg (by positivity))
  let s_η : ℝ≥0 := ⟨etaGrid n (s : ℝ), etaGrid_nonneg n (s : ℝ)⟩
  have hsη : s_η ≤ T := (etaGrid_le hn s.coe_nonneg).trans (NNReal.coe_le_coe.mpr hs)
  have hdiff_8 := h_grid hn (hX_n hn) s hs
  have hdiff_mem : MemLp (fun ω ↦ X_n n s_η ω - X_n n s ω) 8 P := by
    rw [← h8]
    exact ((hXn_lp8 hn (hX_n hn)).1 s_η hsη).sub ((hXn_lp8 hn (hX_n hn)).1 s hs)
  have hdiff_le : (eLpNorm (fun ω ↦ X_n n s_η ω - X_n n s ω) 8 P).toReal ≤
      C_g * (n : ℝ) ^ (-(α + 1 / 2)) := by
    rw [show (fun ω ↦ X_n n s_η ω - X_n n s ω) = -(fun ω ↦ X_n n s ω - X_n n s_η ω) by
      ext ω; simp, eLpNorm_neg, ← h8]
    exact hdiff_8.1
  have hth_mem : MemLp (thetaProcessGrid hW n α σ (X_n n) X s) 8 P := by
    rw [funext (thetaProcessGrid_def hW n α σ (X_n n) X s)]; exact hprod_mem.add hdiff_mem
  have hth_le : (eLpNorm (thetaProcessGrid hW n α σ (X_n n) X s) 8 P).toReal ≤
      B8 * (n : ℝ) ^ (-(α + 1 / 2)) := by
    rw [funext (thetaProcessGrid_def hW n α σ (X_n n) X s)]
    refine (eLpNorm_add_toReal_le (by norm_num : (1 : ℝ≥0∞) ≤ 8) hprod_mem hdiff_mem).trans ?_
    refine (add_le_add hprod_le hdiff_le).trans ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp only [B8]; linarith)
      (Real.rpow_nonneg hn_pos.le _)
  let U : Ω → ℝ := fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X s ω
  have hU_mem : MemLp U 8 P := hth_mem.const_mul _
  have hU_le : (eLpNorm U 8 P).toReal ≤ B8 := eLpNorm_rpow_scale_le_cc hn hth_le
  have hint := integral_rpow_abs_le_of_eLpNorm_le hU_mem (k := 4) (p := 8) (by norm_num)
    (by norm_num) (by positivity) hU_le
  simp_rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow_eight_cc] at hint
  exact ⟨hU_mem, hint⟩

/-- Grid-aligned version of the scaled predictable increment process `thetaPred`, agreeing with
`thetaPred` away from the rational grid `{k / n}` and agreeing `P`-a.e. with
`n^(α + 1/2) * thetaProcessGrid`. -/
def gridScaledTheta {Ω : Type*} (n : ℕ) (α : ℝ) (X_n A_mod : ℝ≥0 → Ω → ℝ)
    (s : ℝ) (ω : Ω) : ℝ :=
  A_mod (Real.toNNReal s) ω + (n : ℝ) ^ (α + 1 / 2) *
    (X_n (Real.toNNReal (etaGrid n (Real.toNNReal s : ℝ))) ω - X_n (Real.toNNReal s) ω)

private lemma measurable_uncurry_gridScaledTheta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {α : ℝ} {X_n A_mod : ℝ≥0 → Ω → ℝ}
    (hX_n : IsStronglyPredictable ℱ X_n) (hA_mod : IsStronglyPredictable ℱ A_mod) :
    Measurable (Function.uncurry (gridScaledTheta n α X_n A_mod)) := by
  have hXm := measurable_uncurry_of_isStronglyPredictable hX_n
  have hAm := measurable_uncurry_of_isStronglyPredictable hA_mod
  have heta_m : Measurable (fun q : ℝ × Ω ↦ (etaGrid n (Real.toNNReal q.1 : ℝ), q.2)) :=
    ((measurable_etaGrid n).comp (NNReal.continuous_coe.measurable.comp
      (measurable_real_toNNReal.comp measurable_fst))).prodMk measurable_snd
  exact hAm.add (measurable_const.mul ((hXm.comp heta_m).sub hXm))

private lemma gridScaledTheta_eq_thetaPred_of_ne {Ω : Type*} {n : ℕ} (hn : 0 < n) (α : ℝ)
    (X_n A_mod : ℝ≥0 → Ω → ℝ) {s : ℝ} (hs : 0 ≤ s) (hgrid : ∀ k : ℕ, s ≠ (k : ℝ) / n) (ω : Ω) :
    gridScaledTheta n α X_n A_mod s ω = thetaPred n α X_n A_mod (Real.toNNReal s) ω := by
  let s₀ : ℝ≥0 := Real.toNNReal s
  have hs₀ : (s₀ : ℝ) = s := Real.coe_toNNReal s hs
  have hne₀ : ∀ k : ℕ, (s₀ : ℝ) ≠ (k : ℝ) / n := fun k ↦ hs₀ ▸ hgrid k
  have hleft : etaLeft n s₀ = Real.toNNReal (etaGrid n (s₀ : ℝ)) := by
    apply NNReal.eq
    rw [etaLeft_coe_eq_etaGrid hn hne₀, Real.coe_toNNReal _ (etaGrid_nonneg n _)]
  simp only [gridScaledTheta, thetaPred_def, s₀, hleft]

private lemma gridScaledTheta_ae_eq_thetaProcessGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {n : ℕ} (_hn : 0 < n) (α : ℝ) (σ : ℝ → ℝ)
    (X_n X A_mod : ℝ≥0 → Ω → ℝ) {T : ℝ≥0}
    (hA_ae : ∀ u ≤ T, A_mod u =ᵐ[P] tildeA hW n α σ X u) {s : ℝ} (_hs : 0 ≤ s)
    (hsT : s ≤ (T : ℝ)) :
    gridScaledTheta n α X_n A_mod s =ᵐ[P] fun ω ↦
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
  dsimp only [gridScaledTheta, s₀] at hA hnn hker ⊢
  rw [hA, tildeA_def, hker, hnn, thetaProcessGrid_def]; ring

private lemma add_pow_eight_le_cc (a b : ℝ) : (a + b) ^ 8 ≤ 256 * (a ^ 8 + b ^ 8) := by
  have hle : |a + b| ≤ 2 * max |a| |b| :=
    (abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  calc (a + b) ^ 8 = |a + b| ^ 8 := (abs_pow_eight_cc _).symm
    _ ≤ (2 * max |a| |b|) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hle 8
    _ = 256 * (max |a| |b|) ^ 8 := by ring
    _ ≤ 256 * (a ^ 8 + b ^ 8) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h, abs_pow_eight_cc]; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left h, abs_pow_eight_cc]; exact le_add_of_nonneg_right (by positivity)

private lemma prod_deriv_sigma_lp8_and_uc_cc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    let g : ℝ → Ω → ℝ := fun s ω ↦ σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)
    ∃ M_g8 : ℝ, 0 ≤ M_g8 ∧ Measurable (Function.uncurry g) ∧
      (∀ s ∈ Icc 0 (T : ℝ), MemLp (g s) 8 P ∧ ∫ ω, g s ω ^ 8 ∂P ≤ M_g8) ∧
      (∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc 0 (T : ℝ), ∀ t ∈ Icc 0 (T : ℝ),
        |s - t| ≤ δ → ∫ ω, (g s ω - g t ω) ^ 8 ∂P ≤ η) := by
  intro g
  obtain ⟨hX_lp16, M_X16, _, hX_le16⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 8
  obtain ⟨C₈, _, hinc8⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 8) (by norm_num)
  obtain ⟨C₁₆, hC₁₆_pos, hinc16⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 16) (by norm_num)
  let M_σ16 : ℝ := |σ 0| + (L : ℝ) * M_X16
  have hM_σ16_nn : 0 ≤ M_σ16 := by positivity
  have h16 : ((2 * 8 : ℕ) : ℝ≥0∞) = 16 := by norm_num
  have hσ_bd : ∀ u ≤ T, MemLp (fun ω ↦ σ (X u ω)) 16 P ∧
      (eLpNorm (fun ω ↦ σ (X u ω)) 16 P).toReal ≤ M_σ16 := fun u hu ↦ by
    have h := memLp_sigma_comp_and_le hσ (k := 8) (by norm_num) hX.stronglyPredictable
      (hX_lp16 u hu)
    rw [h16] at h
    exact ⟨h.1, h.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by rw [← h16]; exact hX_le16 u hu) L.coe_nonneg))⟩
  have hσ_pow16 : ∀ u ≤ T, ∫ ω, |σ (X u ω)| ^ 16 ∂P ≤ M_σ16 ^ 16 := fun u hu ↦ by
    simpa only [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integral_rpow_abs_le_of_eLpNorm_le (hσ_bd u hu).1 (k := 8) (p := 16) (by norm_num)
        (by norm_num) hM_σ16_nn (hσ_bd u hu).2
  have hσ_pow8 : ∀ u ≤ T, ∫ ω, |σ (X u ω)| ^ 8 ∂P ≤ M_σ16 ^ 8 := fun u hu ↦ by
    simpa only [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      integral_rpow_abs_le_of_eLpNorm_le (hσ_bd u hu).1 (k := 8) (p := 8) (by norm_num)
        (by norm_num) hM_σ16_nn (hσ_bd u hu).2
  have hXm := measurable_uncurry_of_isStronglyPredictable hX.stronglyPredictable
  have hg_m : Measurable (Function.uncurry g) :=
    ((measurable_deriv_of_hasDerivAt_cl hσ.continuous hσ').comp hXm).mul
      (hσ.continuous.measurable.comp hXm)
  let M_g8 : ℝ := (L : ℝ) ^ 8 * M_σ16 ^ 8
  have hg_lp8 : ∀ s ∈ Icc 0 (T : ℝ), MemLp (g s) 8 P ∧ ∫ ω, g s ω ^ 8 ∂P ≤ M_g8 := fun s hs ↦ by
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hsm : AEStronglyMeasurable (g s) P :=
      (hg_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hmono : ∀ ω, |g s ω| ≤ (L : ℝ) * |σ (X (Real.toNNReal s) ω)| := fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' _))
        (abs_nonneg _)
    have hmem8 : MemLp (g s) 8 P := (((hσ_bd _ hsT).1.mono_exponent (by norm_num)).const_smul
      (L : ℝ)).mono hsm (.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg L.coe_nonneg] using hmono ω)
    have hint_rhs : Integrable (fun ω ↦ (L : ℝ) ^ 8 * |σ (X (Real.toNNReal s) ω)| ^ 8) P :=
      (integrable_pow_eight_cc ((hσ_bd _ hsT).1.abs.mono_exponent (by norm_num))).const_mul _
    refine ⟨hmem8, (integral_mono (integrable_pow_eight_cc hmem8) hint_rhs fun ω ↦ by
      rw [← abs_pow_eight_cc (g s ω), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmono ω) 8).trans ?_⟩
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hσ_pow8 _ hsT) (by positivity)
  refine ⟨M_g8, by positivity, hg_m, hg_lp8, fun η hη ↦ ?_⟩
  let H₀ : ℝ := |H|
  let C_A : ℝ := 256 * H₀ ^ 8 * Real.sqrt (C₁₆ ^ β) * M_σ16 ^ 8
  let C_B : ℝ := 256 * (L : ℝ) ^ 16 * C₈
  let e₁ : ℝ := 8 * β * (α + 1 / 2)
  let e₂ : ℝ := 8 * (α + 1 / 2)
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
  have hΔ16 : MemLp Δ 16 P := ((hX_lp16 s₀ hsT).sub (hX_lp16 t₀ htT)).abs
  have hΔ2_8 : MemLp (fun ω ↦ Δ ω ^ 2) 8 P := by
    simpa only [sq] using hΔ16.fun_mul (hpqr := holder16_16_8_cc) hΔ16
  have hΔ8_lp2 : MemLp (fun ω ↦ Δ ω ^ 8) 2 P :=
    (memLp_pow_four_two_of_eight_cc hΔ2_8).ae_eq (.of_forall fun _ ↦ by ring)
  have hΔ16_int : Integrable (fun ω ↦ Δ ω ^ 16) P := by
    simpa only [show ∀ x : ℝ, (x ^ 8) ^ 2 = x ^ 16 by intro; ring] using hΔ8_lp2.integrable_sq
  have hrpow_dom : ∀ {x r : ℝ} {k : ℕ}, 0 ≤ x → 0 ≤ r → r ≤ (k : ℝ) → x ^ r ≤ 1 + x ^ k :=
    fun {x r k} hx hr hrk ↦ by
      rcases le_total x 1 with hx1 | hx1
      · exact (Real.rpow_le_one hx hx1 hr).trans (le_add_of_nonneg_right (pow_nonneg hx k))
      · refine (Real.rpow_le_rpow_of_exponent_le hx1 hrk).trans ?_
        rw [Real.rpow_natCast]; exact le_add_of_nonneg_left zero_le_one
  have hΔ8β_lp2 : MemLp (fun ω ↦ Δ ω ^ (8 * β)) 2 P :=
    ((memLp_const (1 : ℝ)).add hΔ8_lp2).mono
      ((hΔ16.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          Real.norm_of_nonneg (add_nonneg zero_le_one (pow_nonneg (abs_nonneg _) 8))]
        exact hrpow_dom (abs_nonneg _) (by positivity)
          (by show 8 * β ≤ ((8 : ℕ) : ℝ); norm_num; linarith))
  have hΔ16β_int : Integrable (fun ω ↦ Δ ω ^ (16 * β)) P :=
    ((integrable_const (1 : ℝ)).add hΔ16_int).mono'
      ((hΔ16.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hrpow_dom (abs_nonneg _) (by positivity)
          (by show 16 * β ≤ ((16 : ℕ) : ℝ); norm_num; linarith))
  have hσ_lp2 : MemLp (fun ω ↦ |σ (X s₀ ω)| ^ 8) 2 P := by
    have ha : MemLp (fun ω ↦ |σ (X s₀ ω)|) 16 P := (hσ_bd s₀ hsT).1.abs
    have ha2 : MemLp (fun ω ↦ |σ (X s₀ ω)| ^ 2) 8 P := by
      simpa only [sq] using ha.fun_mul (hpqr := holder16_16_8_cc) ha
    exact (memLp_pow_four_two_of_eight_cc ha2).ae_eq (.of_forall fun _ ↦ by ring)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hΔ8β_lp2 hσ_lp2
  simp_rw [show ∀ ω, (Δ ω ^ (8 * β)) ^ 2 = Δ ω ^ (16 * β) by
    intro ω; rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring,
    show ∀ ω, (|σ (X s₀ ω)| ^ 8) ^ 2 = |σ (X s₀ ω)| ^ 16 by intro; ring] at hcs
  have hjen : ∫ ω, Δ ω ^ (16 * β) ∂P ≤ (∫ ω, Δ ω ^ 16 ∂P) ^ β := by
    have hpow : (fun ω ↦ Δ ω ^ (16 * β)) = fun ω ↦ (Δ ω ^ 16) ^ β := funext fun ω ↦ by
      dsimp only [Δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    rw [hpow]
    exact integral_rpow_le_rpow_integral_of_pos_le_one (fun _ ↦ by positivity) hβ0 hβ1 hΔ16_int
      (hpow ▸ hΔ16β_int)
  have hinc16' : ∫ ω, Δ ω ^ 16 ∂P ≤ C₁₆ * |s - t| ^ (16 * (α + 1 / 2)) := by
    rw [show (fun ω ↦ Δ ω ^ 16) = fun ω ↦ |X t₀ ω - X s₀ ω| ^ (16 : ℝ) from
      funext fun ω ↦ by simp only [Δ, abs_sub_comm]; norm_cast,
      ← hcoe_st, abs_sub_comm (s₀ : ℝ) (t₀ : ℝ)]
    exact hinc16 s₀ hsT t₀ htT
  have hinc8' : ∫ ω, Δ ω ^ 8 ∂P ≤ C₈ * |s - t| ^ (8 * (α + 1 / 2)) := by
    rw [show (fun ω ↦ Δ ω ^ 8) = fun ω ↦ |X t₀ ω - X s₀ ω| ^ (8 : ℝ) from
      funext fun ω ↦ by simp only [Δ, abs_sub_comm]; norm_cast,
      ← hcoe_st, abs_sub_comm (s₀ : ℝ) (t₀ : ℝ)]
    exact hinc8 s₀ hsT t₀ htT
  have hΔ16β_bd : Real.sqrt (∫ ω, Δ ω ^ (16 * β) ∂P) ≤ Real.sqrt (C₁₆ ^ β) * |s - t| ^ e₁ := by
    refine (Real.sqrt_le_sqrt (hjen.trans (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ by positivity) hinc16' hβ0.le))).trans_eq ?_
    rw [Real.mul_rpow hC₁₆_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), Real.sqrt_mul (Real.rpow_nonneg hC₁₆_pos.le _)]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; congr 1
    dsimp only [e₁]; ring
  have hσ16_rt : Real.sqrt (∫ ω, |σ (X s₀ ω)| ^ 16 ∂P) ≤ M_σ16 ^ 8 :=
    (Real.sqrt_le_sqrt (hσ_pow16 s₀ hsT)).trans_eq (by
      rw [show M_σ16 ^ 16 = (M_σ16 ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)])
  have htermA_bd : ∫ ω, Δ ω ^ (8 * β) * |σ (X s₀ ω)| ^ 8 ∂P ≤
      Real.sqrt (C₁₆ ^ β) * M_σ16 ^ 8 * |s - t| ^ e₁ := by
    have hrt : ∫ ω, Δ ω ^ (8 * β) * |σ (X s₀ ω)| ^ 8 ∂P ≤
        Real.sqrt (∫ ω, Δ ω ^ (16 * β) ∂P) * Real.sqrt (∫ ω, |σ (X s₀ ω)| ^ 16 ∂P) := by
      rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (pow_nonneg (abs_nonneg _) 8)), ← Real.sqrt_mul (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.sqrt_le_sqrt hcs
    exact hrt.trans ((mul_le_mul hΔ16β_bd hσ16_rt (Real.sqrt_nonneg _) (by positivity)).trans_eq
      (by ring))
  have hI_A : Integrable (fun ω ↦ 256 * H₀ ^ 8 * (Δ ω ^ (8 * β) * |σ (X s₀ ω)| ^ 8)) P :=
    (hΔ8β_lp2.integrable_mul hσ_lp2).const_mul _
  have hI_B : Integrable (fun ω ↦ 256 * (L : ℝ) ^ 16 * Δ ω ^ 8) P :=
    (memLp_one_iff_integrable.mp (hΔ8_lp2.mono_exponent one_le_two)).const_mul _
  have hpt : ∀ ω, (g s ω - g t ω) ^ 8 ≤ 256 * H₀ ^ 8 * (Δ ω ^ (8 * β) * |σ (X s₀ ω)| ^ 8) +
      256 * (L : ℝ) ^ 16 * Δ ω ^ 8 := fun ω ↦ by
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
    have h4 : (g s ω - g t ω) ^ 8 ≤ (H₀ * Δ ω ^ β * |σ (X s₀ ω)| + (L : ℝ) ^ 2 * Δ ω) ^ 8 := by
      rw [← abs_pow_eight_cc (g s ω - g t ω)]; exact pow_le_pow_left₀ (abs_nonneg _) h3 8
    refine h4.trans ((add_pow_eight_le_cc _ _).trans_eq ?_)
    have hβp : (Δ ω ^ β) ^ 8 = Δ ω ^ (8 * β) := by
      rw [← Real.rpow_natCast (Δ ω ^ β) 8, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    rw [mul_pow, mul_pow, hβp, mul_pow, ← pow_mul]; ring
  have hint_le : ∫ ω, (g s ω - g t ω) ^ 8 ∂P ≤ C_A * |s - t| ^ e₁ + C_B * |s - t| ^ e₂ := by
    refine (integral_mono (integrable_pow_eight_cc ((hg_lp8 s hs).1.sub (hg_lp8 t ht).1))
      (hI_A.fun_add hI_B) hpt).trans ?_
    rw [integral_add hI_A hI_B, integral_const_mul, integral_const_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left htermA_bd (by positivity)).trans_eq (by dsimp only [C_A]; ring))
      ((mul_le_mul_of_nonneg_left hinc8' (by positivity)).trans_eq (by dsimp only [C_B]; ring))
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

lemma lp4_and_sq_lp4_of_lp8_uc_cc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ M_g8 : ℝ} (hM : 0 ≤ M_g8)
    {g : ℝ → Ω → ℝ} (hg_lp8 : ∀ s ∈ Icc 0 u₀, MemLp (g s) 8 P ∧ ∫ ω, g s ω ^ 8 ∂P ≤ M_g8)
    (hg_uc : ∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc 0 u₀, ∀ t ∈ Icc 0 u₀,
      |s - t| ≤ δ → ∫ ω, (g s ω - g t ω) ^ 8 ∂P ≤ η) :
    (∀ s ∈ Icc 0 u₀, MemLp (g s) 4 P ∧ ∫ ω, g s ω ^ 4 ∂P ≤ Real.sqrt M_g8) ∧
    (∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc 0 u₀, ∀ t ∈ Icc 0 u₀,
      |s - t| ≤ δ → ∫ ω, (g s ω - g t ω) ^ 4 ∂P ≤ η) ∧
    (∀ s ∈ Icc 0 u₀, MemLp (fun ω ↦ g s ω ^ 2) 4 P ∧ ∫ ω, (g s ω ^ 2) ^ 4 ∂P ≤ M_g8) ∧
    (∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc 0 u₀, ∀ t ∈ Icc 0 u₀,
      |s - t| ≤ δ → ∫ ω, (g s ω ^ 2 - g t ω ^ 2) ^ 4 ∂P ≤ η) := by
  have h_cs : ∀ {f : Ω → ℝ} {B : ℝ}, MemLp f 8 P → ∫ ω, f ω ^ 8 ∂P ≤ B →
      ∫ ω, f ω ^ 4 ∂P ≤ Real.sqrt B := fun {f B} hf hB ↦ by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ))
      (memLp_pow_four_two_of_eight_cc hf)
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, probReal_univ] at hcs
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _)]
    exact Real.sqrt_le_sqrt (hcs.trans (by
      simpa only [show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro; ring] using hB))
  refine ⟨fun s hs ↦ ⟨(hg_lp8 s hs).1.mono_exponent (by norm_num),
      h_cs (hg_lp8 s hs).1 (hg_lp8 s hs).2⟩,
    fun η hη ↦ let ⟨δ, hδ, h⟩ := hg_uc (η ^ 2) (sq_pos_of_pos hη); ⟨δ, hδ, fun s hs t ht hst ↦
      (h_cs ((hg_lp8 s hs).1.sub (hg_lp8 t ht).1) (h s hs t ht hst)).trans_eq (Real.sqrt_sq hη.le)⟩,
    fun s hs ↦ ⟨(by simpa only [sq] using
        (hg_lp8 s hs).1.fun_mul (hpqr := holder884_cc) (hg_lp8 s hs).1 :
        MemLp (fun ω ↦ g s ω ^ 2) 4 P),
      by simpa only [show ∀ x : ℝ, (x ^ 2) ^ 4 = x ^ 8 by intro; ring] using (hg_lp8 s hs).2⟩,
    fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, huc⟩ :=
    hg_uc (η ^ 2 / (512 * M_g8 + 1)) (div_pos (sq_pos_of_pos hη) (by positivity))
  refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
  have hsub4 := memLp_pow_four_two_of_eight_cc ((hg_lp8 s hs).1.sub (hg_lp8 t ht).1)
  have hadd4 := memLp_pow_four_two_of_eight_cc ((hg_lp8 s hs).1.add (hg_lp8 t ht).1)
  have hadd8 : ∫ ω, (g s ω + g t ω) ^ 8 ∂P ≤ 512 * M_g8 := by
    have h1 := integral_mono (integrable_pow_eight_cc ((hg_lp8 s hs).1.add (hg_lp8 t ht).1))
      (((integrable_pow_eight_cc (hg_lp8 s hs).1).fun_add
        (integrable_pow_eight_cc (hg_lp8 t ht).1)).const_mul 256)
      fun ω ↦ by
        change (g s ω + g t ω) ^ 8 ≤ 256 * (g s ω ^ 8 + g t ω ^ 8)
        exact add_pow_eight_le_cc (g s ω) (g t ω)
    dsimp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (integrable_pow_eight_cc (hg_lp8 s hs).1)
      (integrable_pow_eight_cc (hg_lp8 t ht).1)] at h1
    linarith [h1, (hg_lp8 s hs).2, (hg_lp8 t ht).2]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hsub4 hadd4
  dsimp only [Pi.sub_apply, Pi.add_apply] at hcs
  simp_rw [show ∀ ω, (g s ω - g t ω) ^ 4 * (g s ω + g t ω) ^ 4 = (g s ω ^ 2 - g t ω ^ 2) ^ 4
      by intro; ring,
    show ∀ ω, ((g s ω - g t ω) ^ 4) ^ 2 = (g s ω - g t ω) ^ 8 by intro; ring,
    show ∀ ω, ((g s ω + g t ω) ^ 4) ^ 2 = (g s ω + g t ω) ^ 8 by intro; ring] at hcs
  have hle : ∫ ω, (g s ω ^ 2 - g t ω ^ 2) ^ 4 ∂P ≤
      Real.sqrt ((η ^ 2 / (512 * M_g8 + 1)) * (512 * M_g8)) := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _)]
    exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul (huc s hs t ht hst) hadd8
      (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 8) _) (by positivity)))
  refine hle.trans (Real.sqrt_le_iff.mpr ⟨hη.le, ?_⟩)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg η]

private lemma integral_sq_mul_le_of_l2_l8 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} {δ M8 : ℝ} (hδ : 0 ≤ δ) (hM8 : 0 ≤ M8)
    (hA : MemLp A 8 P) (hB : MemLp B 8 P)
    (hA2 : ∫ ω, A ω ^ 2 ∂P ≤ δ) (hA8 : ∫ ω, A ω ^ 8 ∂P ≤ M8) (hB8 : ∫ ω, B ω ^ 8 ∂P ≤ M8) :
    MemLp (fun ω ↦ A ω * B ω) 2 P ∧ ∫ ω, (A ω * B ω) ^ 2 ∂P ≤ Real.sqrt δ * Real.sqrt (M8 + 1) := by
  have hA2_lp : MemLp A 2 P := hA.mono_exponent (by norm_num)
  have hA_sq_lp2 : MemLp (fun ω ↦ A ω ^ 2) 2 P :=
    (by simpa only [sq] using hA.fun_mul (hpqr := holder884_cc) hA : MemLp _ 4 P).mono_exponent
      (by norm_num)
  have hB2_lp : MemLp (fun ω ↦ B ω ^ 2) 4 P := by
    simpa only [sq] using hB.fun_mul (hpqr := holder884_cc) hB
  have hAB2 : MemLp (fun ω ↦ A ω * B ω ^ 2) 2 P :=
    (hA.mono_exponent (by norm_num)).fun_mul (hpqr := holder442_cc) hB2_lp
  have hB4_lp : MemLp (fun ω ↦ B ω ^ 4) 2 P := memLp_pow_four_two_of_eight_cc hB
  have hA4_2 : MemLp (fun ω ↦ A ω ^ 4) 2 P := memLp_pow_four_two_of_eight_cc hA
  have hA4_le : ∫ ω, A ω ^ 4 ∂P ≤ Real.sqrt M8 := by
    have hcs0 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hA4_2
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, probReal_univ] at hcs0
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _)]
    exact Real.sqrt_le_sqrt (hcs0.trans (by
      simpa only [show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro; ring] using hA8))
  have hcs1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA2_lp hAB2
  have hcs2 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA_sq_lp2 hB4_lp
  simp_rw [show ∀ ω, A ω * (A ω * B ω ^ 2) = (A ω * B ω) ^ 2 by intro; ring,
    show ∀ ω, (A ω * B ω ^ 2) ^ 2 = A ω ^ 2 * B ω ^ 4 by intro; ring,
    show ∀ ω, (A ω ^ 2) ^ 2 = A ω ^ 4 by intro; ring,
    show ∀ ω, (B ω ^ 4) ^ 2 = B ω ^ 8 by intro; ring] at hcs1 hcs2
  have hinner : ∫ ω, A ω ^ 2 * B ω ^ 4 ∂P ≤ M8 + 1 := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ by positivity)]
    refine (Real.sqrt_le_sqrt (hcs2.trans (mul_le_mul hA4_le hB8
      (integral_nonneg fun _ ↦ by positivity) (Real.sqrt_nonneg _)))).trans ?_
    have hrt : Real.sqrt M8 ≤ M8 + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [Real.sqrt_nonneg M8]⟩
  refine ⟨hA.mono_exponent (by norm_num) |>.fun_mul (hpqr := holder442_cc)
      (hB.mono_exponent (by norm_num)), ?_⟩
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _), ← Real.sqrt_mul hδ]
  exact Real.sqrt_le_sqrt (hcs1.trans (mul_le_mul hA2 hinner
    (integral_nonneg fun _ ↦ by positivity) hδ))

lemma split_interval_zero_to_T {f : ℝ → ℝ} {u₀ T_r : ℝ}
    (huT : u₀ ≤ T_r) (hf1 : IntervalIntegrable f volume 0 u₀)
    (hf0 : ∀ s ∈ Ioo u₀ T_r, f s = 0) :
    ∫ s in (0 : ℝ)..T_r, f s = ∫ s in (0 : ℝ)..u₀, f s := by
  have hf2 : IntervalIntegrable f volume u₀ T_r :=
    intervalIntegrable_congr_Ioo_of_le huT intervalIntegrable_const hf0
  rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
    intervalIntegral_congr_Ioo_of_le huT hf0, intervalIntegral.integral_zero, add_zero]

lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_cc {t : ℝ≥0} (f : ℝ≥0 → ℝ) :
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

lemma covariation_approx_setup {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s) :
    let g : ℝ → Ω → ℝ := fun s ω ↦ σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)
    let Pn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦
      σ' (X (Real.toNNReal s) ω) * thetaPred n α (X_n n) (A_mod n) (Real.toNNReal s) ω
    let Gn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦
      σ' (X (Real.toNNReal s) ω) * gridScaledTheta n α (X_n n) (A_mod n) s ω
    ∃ (I_coll : ℕ → ℝ≥0 → Ω → ℝ) (M_g8 M_I4 M_I8 M_L8 : ℝ) (η₂ : ℕ → ℝ),
      0 ≤ M_g8 ∧ 0 ≤ M_I4 ∧ 0 ≤ M_I8 ∧ 0 < M_L8 ∧
      Measurable (Function.uncurry g) ∧
      (∀ s ∈ Icc 0 (T : ℝ), MemLp (g s) 8 P ∧ ∫ ω, g s ω ^ 8 ∂P ≤ M_g8) ∧
      (∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc 0 (T : ℝ), ∀ t ∈ Icc 0 (T : ℝ),
        |s - t| ≤ δ → ∫ ω, (g s ω - g t ω) ^ 8 ∂P ≤ η) ∧
      (∀ {n : ℕ}, 0 < n → Measurable (fun q : ℝ × Ω ↦ I_coll n (Real.toNNReal q.1) q.2)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ s ≤ T, I_coll n s =ᵐ[P] fun ω ↦
        hW.itoIntegral (fun u _ ↦ psiCollapseTrunc n α (s : ℝ) (u : ℝ)) s ω) ∧
      (∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 (T : ℝ),
        let Zn := fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω
        MemLp Zn 4 P ∧ ∫ ω, Zn ω ^ 4 ∂P ≤ M_I4 ∧
        MemLp Zn 8 P ∧ ∫ ω, Zn ω ^ 8 ∂P ≤ M_I8) ∧
      (∀ {n : ℕ}, 0 < n →
        Measurable (Function.uncurry (Pn n)) ∧ Measurable (Function.uncurry (Gn n)) ∧
        Measurable (Function.uncurry fun s ω ↦
          g s ω * ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω))) ∧
      (∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 (T : ℝ),
        let Kn := fun ω ↦ g s ω * ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω)
        (MemLp (Pn n s) 8 P ∧ ∫ ω, Pn n s ω ^ 8 ∂P ≤ M_L8) ∧
        (MemLp (Gn n s) 8 P ∧ ∫ ω, Gn n s ω ^ 8 ∂P ≤ M_L8) ∧
        (MemLp Kn 8 P ∧ ∫ ω, Kn ω ^ 8 ∂P ≤ M_L8)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ s ∈ Ioo 0 (T : ℝ),
        (∀ k : ℕ, s ≠ (k : ℝ) / n) → Pn n s = Gn n s) ∧
      Tendsto η₂ atTop (𝓝 0) ∧
      (∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 (T : ℝ),
        ∫ ω, (Gn n s ω - g s ω * ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω)) ^ 2 ∂P ≤
          η₂ n) := by
  intro g Pn Gn
  obtain ⟨M_g8, hM_g8, hg_meas, hg_lp8, hg_uc⟩ :=
    prod_deriv_sigma_lp8_and_uc_cc hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol hX
  obtain ⟨hX_lp16, M_X16, _, hX_le16⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 8
  obtain ⟨M_θ8, hM_θ8, hθ_lp8⟩ := memLp_thetaPred_two_mul_and_le hW hc hα_lo hα_hi hσ hX_n hX
    hA_pred hA_ae (k := 4) (by norm_num)
  obtain ⟨M_G8, hM_G8, hG_lp8⟩ := unif_L8_thetaProcessGrid hW hc hα_lo hα_hi hσ hX_n hX
  obtain ⟨M_I4_raw, hM_I4_raw, hIc_bd4⟩ := memLp_collapseIto_two_mul_le_unif hW hc hα_lo hα_hi
    (k := 2) (by norm_num)
  obtain ⟨M_I8_raw, hM_I8_raw, hIc_bd8⟩ := memLp_collapseIto_two_mul_le_unif hW hc hα_lo hα_hi
    (k := 4) (by norm_num)
  obtain ⟨M_I16_raw, hM_I16_raw, hIc_bd16⟩ := memLp_collapseIto_two_mul_le_unif hW hc hα_lo hα_hi
    (k := 8) (by norm_num)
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
  have h4 : ((2 * 2 : ℕ) : ℝ≥0∞) = 4 := by norm_num
  have h8 : ((2 * 4 : ℕ) : ℝ≥0∞) = 8 := by norm_num
  have h16 : ((2 * 8 : ℕ) : ℝ≥0∞) = 16 := by norm_num
  let M_σ16 : ℝ := |σ 0| + (L : ℝ) * M_X16
  let M_K8_raw : ℝ := (L : ℝ) * (M_σ16 * M_I16_raw) + 1
  let M_L8 : ℝ := max ((L : ℝ) ^ 8 * max (M_θ8 ^ 8) M_G8) (M_K8_raw ^ 8) + 1
  let η₂ : ℕ → ℝ := fun n ↦ (L : ℝ) ^ 2 * ⨆ s : Set.Iic T,
    (n : ℝ) ^ (2 * α + 1) * ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X s.1 ω -
      thetaCollapse hW n α σ X s.1 ω) ^ 2 ∂P
  refine ⟨I_coll, M_g8, M_I4_raw ^ 4, M_I8_raw ^ 8, M_L8, η₂,
    hM_g8, by positivity, by positivity, by positivity, hg_meas, hg_lp8, hg_uc,
    fun hn ↦ hIc_meas hn, fun hn ↦ hIc_ae hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn s hs
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    obtain ⟨hmem4, hle4⟩ := hIc_bd4 hn (hIc_ae hn) _ hsT
    obtain ⟨hmem8, hle8⟩ := hIc_bd8 hn (hIc_ae hn) _ hsT
    rw [h4] at hmem4 hle4; rw [h8] at hmem8 hle8
    have hm4 : MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω) 4 P :=
      hmem4.const_mul _
    have hm8 : MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω) 8 P :=
      hmem8.const_mul _
    have hi4 := integral_rpow_abs_le_of_eLpNorm_le hm4 (k := 2) (p := 4) (by norm_num)
      (by norm_num) hM_I4_raw.le (eLpNorm_rpow_scale_le_cc hn hle4)
    have hi8 := integral_rpow_abs_le_of_eLpNorm_le hm8 (k := 4) (p := 8) (by norm_num)
      (by norm_num) hM_I8_raw.le (eLpNorm_rpow_scale_le_cc hn hle8)
    simp_rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow_four_cc] at hi4
    simp_rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow_eight_cc] at hi8
    exact ⟨hm4, hi4, hm8, hi8⟩
  · intro n hn
    refine ⟨hσ'X_meas.mul (measurable_uncurry_of_isStronglyPredictable
        (isStronglyPredictable_thetaPred (hX_n hn).stronglyPredictable (hA_pred hn))),
      hσ'X_meas.mul (measurable_uncurry_gridScaledTheta (hX_n hn).stronglyPredictable (hA_pred hn)),
      hg_meas.mul (measurable_const.mul (hIc_meas hn))⟩
  · intro n hn s hs
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    obtain ⟨hmem_θ, hle_θ⟩ := hθ_lp8 hn hsT
    have hsm_P : AEStronglyMeasurable (Pn n s) P :=
      ((hσ'X_meas.mul (measurable_uncurry_of_isStronglyPredictable
        (isStronglyPredictable_thetaPred (hX_n hn).stronglyPredictable (hA_pred hn)))).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hmem_θ8 : MemLp (thetaPred n α (X_n n) (A_mod n) (Real.toNNReal s)) 8 P := h8 ▸ hmem_θ
    have hL8_mul : ∀ {U : Ω → ℝ} {B : ℝ}, AEStronglyMeasurable (fun ω ↦ σ' (X (Real.toNNReal s) ω) *
        U ω) P → MemLp U 8 P → ∫ ω, U ω ^ 8 ∂P ≤ B → (L : ℝ) ^ 8 * B ≤ M_L8 →
        MemLp (fun ω ↦ σ' (X (Real.toNNReal s) ω) * U ω) 8 P ∧
          ∫ ω, (σ' (X (Real.toNNReal s) ω) * U ω) ^ 8 ∂P ≤ M_L8 := fun {U B} hsm hU hUB hBM ↦ by
      have hm : MemLp (fun ω ↦ σ' (X (Real.toNNReal s) ω) * U ω) 8 P :=
        (hU.const_smul (L : ℝ)).mono hsm (.of_forall fun ω ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg L.coe_nonneg]
          exact mul_le_mul_of_nonneg_right (hσ'_bd _) (abs_nonneg _))
      refine ⟨hm, (integral_mono (integrable_pow_eight_cc hm)
        ((integrable_pow_eight_cc hU).const_mul ((L : ℝ) ^ 8)) fun ω ↦ by
          dsimp only
          rw [← abs_pow_eight_cc (_ * U ω), ← abs_pow_eight_cc (U ω), ← mul_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 8
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hσ'_bd _) (abs_nonneg _)).trans ?_⟩
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hUB (pow_nonneg L.coe_nonneg 8)).trans hBM
    have hi_θ := integral_rpow_abs_le_of_eLpNorm_le hmem_θ (k := 4) (p := 8) (by norm_num)
      (by norm_num) hM_θ8.le hle_θ
    simp_rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow_eight_cc] at hi_θ
    have hP_res := hL8_mul hsm_P hmem_θ8 hi_θ (by
      dsimp only [M_L8]; linarith [le_max_left ((L : ℝ) ^ 8 * max (M_θ8 ^ 8) M_G8) (M_K8_raw ^ 8),
        mul_le_mul_of_nonneg_left (le_max_left (M_θ8 ^ 8) M_G8) (pow_nonneg L.coe_nonneg 8)])
    obtain ⟨hmem_g, hint_g⟩ := hG_lp8 hn _ hsT
    have hae_g := gridScaledTheta_ae_eq_thetaProcessGrid hW hn α σ (X_n n) X (A_mod n)
      (hA_ae hn) hs.1 hs.2
    have hmem_mod : MemLp (gridScaledTheta n α (X_n n) (A_mod n) s) 8 P :=
      hmem_g.ae_eq hae_g.symm
    have hsm_G : AEStronglyMeasurable (Gn n s) P :=
      ((hσ'X_meas.mul (measurable_uncurry_gridScaledTheta (hX_n hn).stronglyPredictable
        (hA_pred hn))).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hint_mod : ∫ ω, gridScaledTheta n α (X_n n) (A_mod n) s ω ^ 8 ∂P ≤ M_G8 := by
      rw [integral_congr_ae (hae_g.mono fun ω hω ↦ congrArg (· ^ 8) hω)]; exact hint_g
    have hG_res := hL8_mul hsm_G hmem_mod hint_mod (by
      dsimp only [M_L8]; linarith [le_max_left ((L : ℝ) ^ 8 * max (M_θ8 ^ 8) M_G8) (M_K8_raw ^ 8),
        mul_le_mul_of_nonneg_left (le_max_right (M_θ8 ^ 8) M_G8) (pow_nonneg L.coe_nonneg 8)])
    have hσ_16 := memLp_sigma_comp_and_le hσ (k := 8) (by norm_num) hX.stronglyPredictable
      (hX_lp16 _ hsT)
    rw [h16] at hσ_16
    have hσ_16_le : (eLpNorm (fun ω ↦ σ (X (Real.toNNReal s) ω)) 16 P).toReal ≤ M_σ16 :=
      hσ_16.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by rw [← h16]; exact hX_le16 _ hsT) L.coe_nonneg))
    obtain ⟨hIc16_m, hIc16_le⟩ := hIc_bd16 hn (hIc_ae hn) _ hsT
    rw [h16] at hIc16_m hIc16_le
    have hZ16_m : MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω) 16 P :=
      hIc16_m.const_mul _
    have hZ16_le := eLpNorm_rpow_scale_le_cc hn hIc16_le
    have hσZ_m : MemLp (fun ω ↦ σ (X (Real.toNNReal s) ω) *
        ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω)) 8 P :=
      hσ_16.1.fun_mul (hpqr := holder16_16_8_cc) hZ16_m
    have hσZ_le : (eLpNorm (fun ω ↦ σ (X (Real.toNNReal s) ω) *
        ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω)) 8 P).toReal ≤
        M_σ16 * M_I16_raw :=
      (eLpNorm_mul_toReal_le_cc (hpqr := holder16_16_8_cc) hσ_16.1 hZ16_m).trans
        (mul_le_mul hσ_16_le hZ16_le ENNReal.toReal_nonneg (by positivity))
    have hi_σZ := integral_rpow_abs_le_of_eLpNorm_le hσZ_m (k := 4) (p := 8) (by norm_num)
      (by norm_num) (by positivity) hσZ_le
    simp_rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow_eight_cc] at hi_σZ
    have hsm_K : AEStronglyMeasurable (fun ω ↦ σ' (X (Real.toNNReal s) ω) *
        (σ (X (Real.toNNReal s) ω) * ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω))) P :=
      (hσ'_meas.comp ((hX.stronglyPredictable.stronglyAdapted _).mono
        (ℱ.le _)).measurable).aestronglyMeasurable.mul hσZ_m.aestronglyMeasurable
    have hK_res := hL8_mul hsm_K hσZ_m hi_σZ (by
      have h1 : (L : ℝ) ^ 8 * (M_σ16 * M_I16_raw) ^ 8 ≤ M_K8_raw ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
          (by dsimp only [M_K8_raw]; linarith) 8
      dsimp only [M_L8]
      linarith [le_max_right ((L : ℝ) ^ 8 * max (M_θ8 ^ 8) M_G8) (M_K8_raw ^ 8)])
    have hK_eq : (fun ω ↦ σ' (X (Real.toNNReal s) ω) *
        (σ (X (Real.toNNReal s) ω) * ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω))) =
        fun ω ↦ g s ω * ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω) := by
      ext ω; dsimp only [g]; ring
    exact ⟨hP_res, hG_res, hK_eq ▸ hK_res⟩
  · intro n hn s hs hgrid
    ext ω; dsimp only [Pn, Gn]
    rw [gridScaledTheta_eq_thetaPred_of_ne hn α (X_n n) (A_mod n) hs.1.le hgrid ω]
  · simpa only [mul_zero] using
      (tendsto_sup_thetaProcessGrid_sub_thetaCollapse hW hc hα_lo hα_hi hσ hX_n hX).const_mul _
  · intro n hn s hs
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsT : Real.toNNReal s ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    obtain ⟨M_pg, _, hpg_bd⟩ := unif_L2_thetaProcessGrid hW hc hα_lo hα_hi hσ hX_n hX
    obtain ⟨M_co, _, hco_bd⟩ := unif_L4_thetaCollapse hW hc hα_lo hα_hi hσ hX
    have hpow : (n : ℝ) ^ (2 * α + 1) = ((n : ℝ) ^ (α + 1 / 2)) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hbda : BddAbove (Set.range fun t : Set.Iic T ↦ (n : ℝ) ^ (2 * α + 1) *
        ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X t.1 ω -
          thetaCollapse hW n α σ X t.1 ω) ^ 2 ∂P) := by
      refine ⟨2 * M_pg ^ 2 + 2 * M_co ^ 2, ?_⟩
      rintro _ ⟨t, rfl⟩; dsimp only
      have hp1 := hpg_bd hn t.1 t.2; have hp2 := hco_bd hn t.1 t.2
      have h2 := hp2.1.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
      have hsq1 : ∫ ω, ((n : ℝ) ^ (α + 1 / 2) *
          thetaProcessGrid hW n α σ (X_n n) X t.1 ω) ^ 2 ∂P ≤ M_pg ^ 2 := by
        rw [← eLpNorm_two_toReal_sq_eq_integral_sq_cl hp1.1]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg hp1.2 2
      have hsq2 : ∫ ω, ((n : ℝ) ^ (α + 1 / 2) * thetaCollapse hW n α σ X t.1 ω) ^ 2 ∂P ≤
          M_co ^ 2 := by
        rw [← eLpNorm_two_toReal_sq_eq_integral_sq_cl h2]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg ((ENNReal.toReal_mono hp2.1.eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4))).trans hp2.2) 2
      have hadd := integral_mono (hp1.1.sub h2).integrable_sq
        ((hp1.1.integrable_sq.const_mul 2).fun_add (h2.integrable_sq.const_mul 2)) fun ω ↦ by
        dsimp only [Pi.sub_apply]
        nlinarith [sq_nonneg ((n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X t.1 ω +
          (n : ℝ) ^ (α + 1 / 2) * thetaCollapse hW n α σ X t.1 ω)]
      rw [integral_add (hp1.1.integrable_sq.const_mul 2) (h2.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at hadd
      have heq_int : (n : ℝ) ^ (2 * α + 1) *
          ∫ ω, (thetaProcessGrid hW n α σ (X_n n) X t.1 ω -
            thetaCollapse hW n α σ X t.1 ω) ^ 2 ∂P =
          ∫ ω, ((n : ℝ) ^ (α + 1 / 2) * thetaProcessGrid hW n α σ (X_n n) X t.1 ω -
            (n : ℝ) ^ (α + 1 / 2) * thetaCollapse hW n α σ X t.1 ω) ^ 2 ∂P := by
        rw [← integral_const_mul]; congr 1 with ω; rw [hpow]; ring
      rw [heq_int]; dsimp only [Pi.sub_apply] at hadd; linarith
    have hae_g := gridScaledTheta_ae_eq_thetaProcessGrid hW hn α σ (X_n n) X (A_mod n)
      (hA_ae hn) hs.1 hs.2
    have hae_k := hIc_ae hn (Real.toNNReal s) hsT
    have hae_diff : (fun ω ↦ (Gn n s ω -
        g s ω * ((n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω)) ^ 2) =ᵐ[P]
        fun ω ↦ (σ' (X (Real.toNNReal s) ω) * ((n : ℝ) ^ (α + 1 / 2) *
          (thetaProcessGrid hW n α σ (X_n n) X (Real.toNNReal s) ω -
            thetaCollapse hW n α σ X (Real.toNNReal s) ω))) ^ 2 := by
      filter_upwards [hae_g, hae_k] with ω hg hk
      dsimp only [Gn, g]; rw [hg, hk, thetaCollapse_def]; ring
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

end Helpers

/-! ### 3. Condition `(C3)`: $L^2(P)$ and `TendstoInMeasure` convergence of brackets -/

private lemma integrable_and_tendsto_itoCovariation_volterraPredIntegrand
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
    {t₁ t₂ : ℝ≥0} (ht₁ : t₁ ≤ T) (_ht₂ : t₂ ≤ T) :
    (∀ᶠ n in atTop, Integrable (fun ω ↦ (itoCovariation
      (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n))
      (volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n)) T ω -
      kappa2TrueSq α * ∫ s in (0 : ℝ)..(min (t₁ : ℝ) (t₂ : ℝ)),
        ((t₁ : ℝ) - s) ^ α * ((t₂ : ℝ) - s) ^ α *
          (σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)) ^ 2) ^ 2) P) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, (itoCovariation
      (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n))
      (volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n)) T ω -
      kappa2TrueSq α * ∫ s in (0 : ℝ)..(min (t₁ : ℝ) (t₂ : ℝ)),
        ((t₁ : ℝ) - s) ^ α * ((t₂ : ℝ) - s) ^ α *
          (σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)) ^ 2) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let u₀ : ℝ := min (t₁ : ℝ) (t₂ : ℝ)
  have hu₀ : 0 ≤ u₀ := le_min t₁.coe_nonneg t₂.coe_nonneg
  have huT : u₀ ≤ (T : ℝ) := (min_le_left _ _).trans (NNReal.coe_le_coe.mpr ht₁)
  let φ : ℝ → ℝ := fun s ↦ ((t₁ : ℝ) - s) ^ α * ((t₂ : ℝ) - s) ^ α
  have hφ_meas : Measurable φ :=
    ((measurable_const.sub measurable_id).pow_const α).mul
      ((measurable_const.sub measurable_id).pow_const α)
  have hφ_nn : ∀ s ∈ Icc 0 u₀, 0 ≤ φ s := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [hs.2, min_le_left (t₁ : ℝ) (t₂ : ℝ)]) _)
      (Real.rpow_nonneg (by linarith [hs.2, min_le_right (t₁ : ℝ) (t₂ : ℝ)]) _)
  have hφ_int : IntegrableOn φ (Icc 0 u₀) volume :=
    integrableOn_rpow_sub_mul_rpow_sub hα_lo t₁.coe_nonneg t₂.coe_nonneg
  have hφ_cont : ContinuousOn φ (Ico 0 u₀) :=
    continuousOn_rpow_sub_mul_rpow_sub α (t₁ : ℝ) (t₂ : ℝ)
  obtain ⟨I_coll, M_g8, M_I4, M_I8, M_L8, η₂, hM_g8, _, hM_I8, hM_L8,
    hg_meas, hg_lp8, hg_uc, hIc_meas, hIc_ae, hZn_bd, hmeas_all, hlp8_all,
    hPG_eq, hη₂_lim, hGK_bd⟩ :=
    covariation_approx_setup hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX hA_pred hA_ae
  obtain ⟨_, _, hg2_lp4, hg2_uc⟩ := lp4_and_sq_lp4_of_lp8_uc_cc hM_g8
    (fun s hs ↦ hg_lp8 s ⟨hs.1, hs.2.trans huT⟩)
    (fun η hη ↦ let ⟨δ, hδ, h⟩ := hg_uc η hη; ⟨δ, hδ, fun s hs t ht hst ↦
      h s ⟨hs.1, hs.2.trans huT⟩ t ⟨ht.1, ht.2.trans huT⟩ hst⟩)
  obtain ⟨C_var, _, hvar_le⟩ := collapseVar_le hα_lo hα_hi
  let g : ℝ → Ω → ℝ := fun s ω ↦ σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)
  let g2 : ℝ → Ω → ℝ := fun s ω ↦ g s ω ^ 2
  have hg2_meas : Measurable (Function.uncurry g2) := hg_meas.pow_const 2
  let Pn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦
    σ' (X (Real.toNNReal s) ω) * thetaPred n α (X_n n) (A_mod n) (Real.toNNReal s) ω
  let Gn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦
    σ' (X (Real.toNNReal s) ω) * gridScaledTheta n α (X_n n) (A_mod n) s ω
  let Zn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦
    (n : ℝ) ^ (α + 1 / 2) * I_coll n (Real.toNNReal s) ω
  let Kn : ℕ → ℝ → Ω → ℝ := fun n s ω ↦ g s ω * Zn n s ω
  let D3 : ℕ → ℝ → Ω → ℝ := fun n s ω ↦ Zn n s ω ^ 2 - collapseVar n α s
  let D4 : ℕ → ℝ → Ω → ℝ := fun n s ω ↦ collapseVar n α s - kappa2TrueSq α
  have hD3_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (D3 n)) := fun {n} hn ↦
    ((measurable_const.mul (hIc_meas hn)).pow_const 2).sub
      ((measurable_collapseVar hn hα_lo).comp measurable_fst)
  have hD4_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (D4 n)) := fun {n} hn ↦
    ((measurable_collapseVar hn hα_lo).comp measurable_fst).sub measurable_const
  let M_D3 : ℝ := 16 * (M_I8 + C_var ^ 4)
  let M_D4 : ℝ := (C_var + kappa2TrueSq α) ^ 4
  have hD3_lp4 : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 u₀,
      MemLp (D3 n s) 4 P ∧ ∫ ω, D3 n s ω ^ 4 ∂P ≤ M_D3 := fun {n} hn s hs ↦ by
    obtain ⟨_, _, hm8, hi8⟩ := hZn_bd hn s ⟨hs.1, hs.2.trans huT⟩
    have hm4 : MemLp (fun ω ↦ Zn n s ω ^ 2) 4 P := by
      simpa only [sq] using hm8.fun_mul (hpqr := holder884_cc) hm8
    refine ⟨hm4.sub (memLp_const _), ?_⟩
    have hpt : ∀ ω, D3 n s ω ^ 4 ≤ 16 * (Zn n s ω ^ 8 + C_var ^ 4) := fun ω ↦ by
      have hle : |D3 n s ω| ≤ 2 * max (Zn n s ω ^ 2) C_var := by
        dsimp only [D3]
        have hv : |collapseVar n α s| ≤ C_var :=
          abs_of_nonneg (collapseVar_nonneg n α hs.1) |>.trans_le (hvar_le n hn s hs.1)
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _)]
          linarith [le_max_left (Zn n s ω ^ 2) C_var, le_max_right (Zn n s ω ^ 2) C_var])
      calc D3 n s ω ^ 4 = |D3 n s ω| ^ 4 := (abs_pow_four_cc _).symm
        _ ≤ (2 * max (Zn n s ω ^ 2) C_var) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hle 4
        _ = 16 * (max (Zn n s ω ^ 2) C_var) ^ 4 := by ring
        _ ≤ 16 * (Zn n s ω ^ 8 + C_var ^ 4) := by
            rcases le_total (Zn n s ω ^ 2) C_var with h | h
            · rw [max_eq_right h]; linarith [Even.pow_nonneg (by decide : Even 8) (Zn n s ω)]
            · rw [max_eq_left h, show (Zn n s ω ^ 2) ^ 4 = Zn n s ω ^ 8 by ring]
              linarith [pow_nonneg (sq_nonneg C_var) 2]
    have hD3_int : Integrable (fun ω ↦ D3 n s ω ^ 4) P :=
      ((hm4.sub (memLp_const (collapseVar n α s))).fun_mul (hpqr := holder442_cc)
        (hm4.sub (memLp_const (collapseVar n α s)))).integrable_sq.congr (.of_forall fun ω ↦ by
          dsimp only [D3, Pi.mul_apply, Pi.sub_apply]; ring)
    refine (integral_mono hD3_int
      (((integrable_pow_eight_cc hm8).fun_add (integrable_const _)).const_mul 16) hpt).trans ?_
    rw [integral_const_mul, integral_add (integrable_pow_eight_cc hm8) (integrable_const _),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    dsimp only [M_D3]; linarith
  have hD4_lp4 : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 u₀,
      MemLp (D4 n s) 4 P ∧ ∫ ω, D4 n s ω ^ 4 ∂P ≤ M_D4 := fun {n} hn s hs ↦ by
    refine ⟨memLp_const _, ?_⟩
    dsimp only [D4]; rw [integral_const, smul_eq_mul, probReal_univ, one_mul, ← abs_pow_four_cc]
    have habs : |collapseVar n α s - kappa2TrueSq α| ≤ C_var + kappa2TrueSq α :=
      abs_le.mpr ⟨by linarith [collapseVar_nonneg n α hs.1],
        by linarith [hvar_le n hn s hs.1, (kappa2TrueSq_pos hα_lo).le]⟩
    exact pow_le_pow_left₀ (abs_nonneg _) habs 4
  have hD3_dec : ∀ ε_Z > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ c d : ℝ,
      0 ≤ c → c ≤ d → d ≤ u₀ → ∫ ω, (∫ s in c..d, D3 n s ω) ^ 4 ∂P < ε_Z := fun ε_Z hεZ ↦ by
    obtain ⟨N, hN⟩ := tendsto_sup_integral_pow_four_collapseSq_sub_var hW hc hα_lo hα_hi I_coll
      (fun hn ↦ hIc_meas hn) (fun hn ↦ hIc_ae hn) ε_Z hεZ
    refine ⟨max N 1, le_max_right _ _, fun n hn c d hc' hcd hdu ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
    have hpow : ((n : ℝ) ^ (α + 1 / 2)) ^ 2 = (n : ℝ) ^ (2 * α + 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [show (fun ω ↦ (∫ s in c..d, D3 n s ω) ^ 4) = fun ω ↦ (∫ s in c..d,
        (n : ℝ) ^ (2 * α + 1) * I_coll n (Real.toNNReal s) ω ^ 2 -
          (n : ℝ) ^ (2 * α + 1) * ∫ u in (0 : ℝ)..s, psiCollapse n α u s ^ 2) ^ 4 by
      ext ω; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [D3, Zn]; rw [collapseVar_def, mul_pow, hpow]]
    exact hN n ((le_max_left _ _).trans hn) c d hc' hcd (hdu.trans huT)
  have hD4_dec : ∀ ε_Z > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ c d : ℝ,
      0 ≤ c → c ≤ d → d ≤ u₀ → ∫ ω, (∫ s in c..d, D4 n s ω) ^ 4 ∂P < ε_Z := fun ε_Z hεZ ↦ by
    let η₀ : ℝ := (ε_Z / 2) ^ ((1 : ℝ) / 4)
    obtain ⟨N, hN⟩ := tendsto_sup_abs_integral_collapseVar_sub hα_lo hα_hi T.coe_nonneg η₀
      (Real.rpow_pos_of_pos (half_pos hεZ) _)
    refine ⟨max N 1, le_max_right _ _, fun n hn c d hc' hcd hdu ↦ ?_⟩
    dsimp only [D4]; rw [integral_const, smul_eq_mul, probReal_univ, one_mul, ← abs_pow_four_cc]
    have habs := hN n ((le_max_left _ _).trans hn) c d hc' hcd (hdu.trans huT)
    refine (pow_le_pow_left₀ (abs_nonneg _) habs.le 4).trans_lt ?_
    have hη : η₀ ^ 4 = ε_Z / 2 := by
      dsimp only [η₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact hη ▸ half_lt_self hεZ
  have ht3 := tendsto_sup_phi_mul_collapse hu₀ (by positivity) (by positivity) hφ_meas hφ_nn
    hφ_int hφ_cont hg2_meas hg2_lp4 hg2_uc hD3_meas hD3_lp4 hD3_dec
  have ht4 := tendsto_sup_phi_mul_collapse hu₀ (by positivity) (by positivity) hφ_meas hφ_nn
    hφ_int hφ_cont hg2_meas hg2_lp4 hg2_uc hD4_meas hD4_lp4 hD4_dec
  let C_φ : ℝ := ∫ s in (0 : ℝ)..u₀, φ s
  let M_sq : ℝ := 2 * M_L8 + 1
  have hsq_bd : ∀ {U : ℝ → Ω → ℝ}, (∀ s ∈ Icc 0 u₀, MemLp (U s) 8 P ∧ ∫ ω, U s ω ^ 8 ∂P ≤ M_L8) →
      ∀ s ∈ Ioc 0 u₀, MemLp (fun ω ↦ U s ω ^ 2) 2 P ∧ ∫ ω, (U s ω ^ 2) ^ 2 ∂P ≤ M_sq :=
    fun {U} hU s hs ↦ by
    have hm4 : MemLp (fun ω ↦ U s ω ^ 2) 4 P := by
      simpa only [sq] using (hU s ⟨hs.1.le, hs.2⟩).1.fun_mul (hpqr :=
        holder884_cc) (hU s ⟨hs.1.le, hs.2⟩).1
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ))
      (memLp_pow_four_two_of_eight_cc (hU s ⟨hs.1.le, hs.2⟩).1)
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, probReal_univ] at hcs
    simp_rw [show ∀ ω, U s ω ^ 4 = (U s ω ^ 2) ^ 2 by intro; ring,
      show ∀ ω, ((U s ω ^ 2) ^ 2) ^ 2 = U s ω ^ 8 by intro; ring] at hcs
    refine ⟨hm4.mono_exponent (by norm_num), ?_⟩
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (Real.sqrt_le_sqrt (hcs.trans (hU s ⟨hs.1.le, hs.2⟩).2)).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity, by dsimp only [M_sq]; nlinarith⟩)
  have hG2_bd : ∀ s ∈ Ioc 0 u₀, MemLp (g2 s) 2 P ∧ ∫ ω, g2 s ω ^ 2 ∂P ≤ M_g8 + 1 := fun s hs ↦ by
    obtain ⟨hm4, hi4⟩ := hg2_lp4 s ⟨hs.1.le, hs.2⟩
    have hm4' : MemLp (g2 s) 4 P := hm4
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ))
      (hm4'.fun_mul (hpqr := holder442_cc) hm4')
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, probReal_univ] at hcs
    dsimp only [g2] at hcs
    simp_rw [show ∀ ω, (g s ω ^ 2 * g s ω ^ 2) ^ 2 = (g s ω ^ 2) ^ 4 by intro; ring,
      show ∀ ω, g s ω ^ 2 * g s ω ^ 2 = (g s ω ^ 2) ^ 2 by intro; ring] at hcs
    refine ⟨hm4'.mono_exponent (by norm_num), ?_⟩
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (Real.sqrt_le_sqrt (hcs.trans hi4)).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hS_lim_res := integral_sq_intervalIntegral_mul_le hu₀ hφ_meas
    (fun s hs ↦ hφ_nn s (Ioc_subset_Icc_self hs)) hφ_int hg2_meas (by positivity) hG2_bd
    (by positivity) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      (hG2_bd s ⟨hs.1, hs.2.le⟩).2) le_rfl hu₀ le_rfl
  have hS_lp2 : MemLp (fun ω ↦ ∫ s in (0 : ℝ)..u₀, φ s * g2 s ω) 2 P :=
    (memLp_two_iff_integrable_sq (by
      simp_rw [intervalIntegral.integral_of_le hu₀]
      exact ((hφ_meas.comp measurable_fst).mul hg2_meas).stronglyMeasurable
        |>.integral_prod_left.aestronglyMeasurable)).mpr hS_lim_res.2.1
  have hsq_ii : ∀ {U : ℝ → Ω → ℝ}, Measurable (Function.uncurry U) →
      (∀ s ∈ Icc 0 u₀, MemLp (U s) 8 P ∧ ∫ ω, U s ω ^ 8 ∂P ≤ M_L8) →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ φ s * U s ω ^ 2) volume 0 u₀) ∧
      Integrable (fun ω ↦ (∫ s in (0 : ℝ)..u₀, φ s * U s ω ^ 2) ^ 2) P ∧
      ∫ ω, (∫ s in (0 : ℝ)..u₀, φ s * U s ω ^ 2) ^ 2 ∂P ≤ C_φ ^ 2 * M_sq := fun hUm hU ↦
    integral_sq_intervalIntegral_mul_le hu₀ hφ_meas
      (fun s hs ↦ hφ_nn s (Ioc_subset_Icc_self hs)) hφ_int (hUm.pow_const 2) (by positivity)
      (hsq_bd hU) (by positivity)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hsq_bd hU s ⟨hs.1, hs.2.le⟩).2)
      le_rfl hu₀ le_rfl
  have hP_res : ∀ {n : ℕ}, 0 < n →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ φ s * Pn n s ω ^ 2) volume 0 u₀) ∧
      Integrable (fun ω ↦ (∫ s in (0 : ℝ)..u₀, φ s * Pn n s ω ^ 2) ^ 2) P ∧
      ∫ ω, (∫ s in (0 : ℝ)..u₀, φ s * Pn n s ω ^ 2) ^ 2 ∂P ≤ C_φ ^ 2 * M_sq := fun {n} hn ↦
    hsq_ii (hmeas_all hn).1 (fun t ht ↦ (hlp8_all hn t ⟨ht.1, ht.2.trans huT⟩).1)
  have hcov_ae : ∀ {n : ℕ}, 0 < n →
      itoCovariation (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n))
        (volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n)) T =ᵐ[P]
        fun ω ↦ ∫ s in (0 : ℝ)..u₀, φ s * Pn n s ω ^ 2 := fun {n} hn ↦ by
    filter_upwards [(hP_res hn).1] with ω hPω
    rw [itoCovariation_apply, setIntegral_Ioc_nnvolume_eq_intervalIntegral_cc]
    have h_on : ∀ s ∈ Ioo 0 u₀,
        volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n) (Real.toNNReal s) ω *
          volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n) (Real.toNNReal s) ω =
          φ s * Pn n s ω ^ 2 := fun s hs ↦ by
      have hs1 : s < (t₁ : ℝ) := lt_of_lt_of_le hs.2 (min_le_left _ _)
      have hs2 : s < (t₂ : ℝ) := lt_of_lt_of_le hs.2 (min_le_right _ _)
      simp only [volterraPredIntegrand_apply, Real.coe_toNNReal s hs.1.le, volterraKernel_def,
        hs1, hs2, ↓reduceIte, φ, Pn]; ring
    have h_off : ∀ s ∈ Ioo u₀ (T : ℝ),
        volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n) (Real.toNNReal s) ω *
          volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n) (Real.toNNReal s) ω = 0 :=
            fun s hs ↦ by
      simp only [volterraPredIntegrand_apply, Real.coe_toNNReal s (hu₀.trans hs.1.le),
        volterraKernel_def]
      rcases min_lt_iff.mp hs.1 with h | h <;> simp [not_lt.mpr h.le]
    rw [split_interval_zero_to_T huT (intervalIntegrable_congr_Ioo_of_le hu₀ hPω h_on) h_off]
    exact intervalIntegral_congr_Ioo_of_le hu₀ h_on
  have hint_sq : ∀ {n : ℕ}, 0 < n → Integrable (fun ω ↦ (itoCovariation
      (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n))
      (volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n)) T ω -
      kappa2TrueSq α * ∫ s in (0 : ℝ)..u₀, φ s * g2 s ω) ^ 2) P := fun {n} hn ↦ by
    have hP_lp2 : MemLp (fun ω ↦ ∫ s in (0 : ℝ)..u₀, φ s * Pn n s ω ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq (by
        simp_rw [intervalIntegral.integral_of_le hu₀]
        exact ((hφ_meas.comp measurable_fst).mul ((hmeas_all hn).1.pow_const 2)).stronglyMeasurable
          |>.integral_prod_left.aestronglyMeasurable)).mpr (hP_res hn).2.1
    exact ((hP_lp2.ae_eq (hcov_ae hn).symm).sub (hS_lp2.const_mul (kappa2TrueSq α))).integrable_sq
  refine ⟨Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hint_sq hn⟩, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N3, _, hN3⟩ := ht3 (ε / 16) (by positivity)
  obtain ⟨N4, _, hN4⟩ := ht4 (ε / 16) (by positivity)
  let δ₂ : ℝ := (ε / (16 * (C_φ ^ 2 + 1) * (2 * Real.sqrt (256 * M_L8) + 1))) ^ 2
  obtain ⟨N2, hN2⟩ :=
    Metric.tendsto_atTop.mp hη₂_lim δ₂ (sq_pos_of_pos (div_pos hε (by positivity)))
  refine ⟨max (max N3 N4) (max N2 1), fun n hn ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hn3, hn4⟩, hn2, hn1⟩ := hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hP2_bd := hsq_bd (fun t ht ↦ (hlp8_all hn1 t ⟨ht.1, ht.2.trans huT⟩).1)
  have hG2_bd' := hsq_bd (fun t ht ↦ (hlp8_all hn1 t ⟨ht.1, ht.2.trans huT⟩).2.1)
  have hG_ii := hsq_ii (hmeas_all hn1).2.1 (fun t ht ↦ (hlp8_all hn1 t ⟨ht.1, ht.2.trans huT⟩).2.1)
  have hK_ii := hsq_ii (hmeas_all hn1).2.2 (fun t ht ↦ (hlp8_all hn1 t ⟨ht.1, ht.2.trans huT⟩).2.2)
  have h1_bd : ∀ s ∈ Ioc 0 u₀, MemLp (fun ω ↦ Pn n s ω ^ 2 - Gn n s ω ^ 2) 2 P ∧
      ∫ ω, (Pn n s ω ^ 2 - Gn n s ω ^ 2) ^ 2 ∂P ≤ 4 * M_sq := fun s hs ↦
    ⟨(hP2_bd s hs).1.sub (hG2_bd' s hs).1, by
      have h1 := integral_mono ((hP2_bd s hs).1.sub (hG2_bd' s hs).1).integrable_sq
        (((hP2_bd s hs).1.integrable_sq.const_mul 2).fun_add
          ((hG2_bd' s hs).1.integrable_sq.const_mul 2)) fun ω ↦ by
        dsimp only [Pi.sub_apply]; nlinarith [sq_nonneg (Pn n s ω ^ 2 + Gn n s ω ^ 2)]
      rw [integral_add ((hP2_bd s hs).1.integrable_sq.const_mul 2)
        ((hG2_bd' s hs).1.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul] at h1
      dsimp only [Pi.sub_apply] at h1; dsimp only [Pn, Gn]
      linarith [(hP2_bd s hs).2, (hG2_bd' s hs).2]⟩
  have h1_res := integral_sq_intervalIntegral_mul_le hu₀ hφ_meas
    (fun s hs ↦ hφ_nn s (Ioc_subset_Icc_self hs)) hφ_int
    (((hmeas_all hn1).1.pow_const 2).sub ((hmeas_all hn1).2.1.pow_const 2)) (by positivity)
    h1_bd le_rfl ((Filter.eventually_and.mpr ⟨ae_restrict_mem measurableSet_Ioo,
      ae_not_mem_grid_Ioo u₀ n⟩).mono fun s hs ↦ by
        have hpeq : Pn n s = Gn n s := hPG_eq hn1 s ⟨hs.1.1, hs.1.2.trans_le huT⟩ hs.2
        simp [hpeq]) le_rfl hu₀ le_rfl
  have hη₂_nn : 0 ≤ η₂ n :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hGK_bd hn1 0 ⟨le_rfl, T.coe_nonneg⟩)
  have h2_bd : ∀ s ∈ Ioc 0 u₀, MemLp (fun ω ↦ Gn n s ω ^ 2 - Kn n s ω ^ 2) 2 P ∧
      ∫ ω, (Gn n s ω ^ 2 - Kn n s ω ^ 2) ^ 2 ∂P ≤
        Real.sqrt (η₂ n) * Real.sqrt (512 * M_L8 + 1) := fun s hs ↦ by
    have hsT : s ∈ Icc 0 (T : ℝ) := ⟨hs.1.le, hs.2.trans huT⟩
    obtain ⟨_, hG8, hK8⟩ := hlp8_all hn1 s hsT
    have hG8' : MemLp (Gn n s) 8 P ∧ ∫ ω, Gn n s ω ^ 8 ∂P ≤ M_L8 := hG8
    have hK8' : MemLp (Kn n s) 8 P ∧ ∫ ω, Kn n s ω ^ 8 ∂P ≤ M_L8 := hK8
    have hpow8 : ∀ c : ℝ, c = 1 ∨ c = -1 →
        ∫ ω, (Gn n s ω + c * Kn n s ω) ^ 8 ∂P ≤ 512 * M_L8 := fun c hc ↦ by
      have hc8 : c ^ 8 = 1 := by rcases hc with rfl | rfl <;> norm_num
      have h1 := integral_mono (integrable_pow_eight_cc (hG8'.1.add (hK8'.1.const_mul c)))
        (((integrable_pow_eight_cc hG8'.1).fun_add
          (integrable_pow_eight_cc hK8'.1)).const_mul 256)
        fun ω ↦ by
          change (Gn n s ω + c * Kn n s ω) ^ 8 ≤ 256 * (Gn n s ω ^ 8 + Kn n s ω ^ 8)
          simpa only [mul_pow, hc8, one_mul] using add_pow_eight_le_cc (Gn n s ω) (c * Kn n s ω)
      rw [integral_const_mul, integral_add (integrable_pow_eight_cc hG8'.1)
        (integrable_pow_eight_cc hK8'.1)] at h1
      dsimp only [Pi.add_apply] at h1
      linarith [h1, hG8'.2, hK8'.2]
    have hmul := integral_sq_mul_le_of_l2_l8 hη₂_nn (M8 := 512 * M_L8) (by positivity)
      (show MemLp (fun ω ↦ Gn n s ω - Kn n s ω) 8 P from hG8'.1.sub hK8'.1)
      (show MemLp (fun ω ↦ Gn n s ω + Kn n s ω) 8 P from hG8'.1.add hK8'.1)
      (by dsimp only [Gn, Kn]; exact hGK_bd hn1 s hsT)
      (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hpow8 (-1) (Or.inr rfl))
      (by simpa only [one_mul] using hpow8 1 (Or.inl rfl))
    simpa only [show ∀ ω, (Gn n s ω - Kn n s ω) * (Gn n s ω + Kn n s ω) =
      Gn n s ω ^ 2 - Kn n s ω ^ 2 by intro; ring] using hmul
  have h2_res := integral_sq_intervalIntegral_mul_le hu₀ hφ_meas
    (fun s hs ↦ hφ_nn s (Ioc_subset_Icc_self hs)) hφ_int
    (((hmeas_all hn1).2.1.pow_const 2).sub ((hmeas_all hn1).2.2.pow_const 2)) (by positivity)
    h2_bd (by positivity) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      (h2_bd s ⟨hs.1, hs.2.le⟩).2) le_rfl hu₀ le_rfl
  have h2_lt : ∫ ω, (∫ s in (0 : ℝ)..u₀, φ s * (Gn n s ω ^ 2 - Kn n s ω ^ 2)) ^ 2 ∂P ≤ ε / 16 := by
    have hη_lt : η₂ n < δ₂ := by
      have hd := hN2 n hn2; rw [Real.dist_eq, sub_zero, abs_of_nonneg hη₂_nn] at hd; exact hd
    have hrt_η : Real.sqrt (η₂ n) ≤
        ε / (16 * (C_φ ^ 2 + 1) * (2 * Real.sqrt (256 * M_L8) + 1)) :=
      (Real.sqrt_le_sqrt hη_lt.le).trans_eq (Real.sqrt_sq (div_nonneg hε.le (by positivity)))
    have hrt_512 : Real.sqrt (512 * M_L8 + 1) ≤ 2 * Real.sqrt (256 * M_L8) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 256 * M_L8 by positivity),
          Real.sqrt_nonneg (256 * M_L8)]⟩
    refine (h2_res.2.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hrt_η hrt_512 (Real.sqrt_nonneg _) (by positivity)) (sq_nonneg C_φ))).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
    nlinarith [sq_nonneg C_φ, Real.sqrt_nonneg (256 * M_L8)]
  have h3_res := hN3 n hn3 0 u₀ le_rfl hu₀ le_rfl
  have h4_res := hN4 n hn4 0 u₀ le_rfl hu₀ le_rfl
  have hsplit : (fun ω ↦ itoCovariation
      (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n))
      (volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n)) T ω -
      kappa2TrueSq α * ∫ s in (0 : ℝ)..u₀, φ s * g2 s ω) =ᵐ[P]
      fun ω ↦ (∫ s in (0 : ℝ)..u₀, φ s * (Pn n s ω ^ 2 - Gn n s ω ^ 2)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (Gn n s ω ^ 2 - Kn n s ω ^ 2)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (g2 s ω * D3 n s ω)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (g2 s ω * D4 n s ω)) := by
    filter_upwards [hcov_ae hn1, (hP_res hn1).1, hG_ii.1, hK_ii.1, hS_lim_res.1]
      with ω hcov hPω hGω hKω hSω
    have hVω : IntervalIntegrable (fun s ↦ φ s * (g2 s ω * collapseVar n α s)) volume 0 u₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀] at hSω ⊢
      refine (hSω.const_mul C_var).mono'
        ((hφ_meas.mul ((hg2_meas.comp (measurable_id.prodMk measurable_const)).mul
          (measurable_collapseVar hn1 hα_lo))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hφs := hφ_nn s (Ioc_subset_Icc_self hs)
      dsimp only [g2]
      rw [Real.norm_of_nonneg (mul_nonneg hφs (mul_nonneg (sq_nonneg _)
        (collapseVar_nonneg n α hs.1.le))), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hvar_le n hn1 s hs.1.le)
        (mul_nonneg hφs (sq_nonneg _))).trans_eq (by ring)
    have hGω' : IntervalIntegrable (fun s ↦ φ s * Gn n s ω ^ 2) volume 0 u₀ := hGω
    have hKω' : IntervalIntegrable (fun s ↦ φ s * Kn n s ω ^ 2) volume 0 u₀ := hKω
    rw [hcov]
    simp_rw [mul_sub, intervalIntegral.integral_sub hPω hGω',
      intervalIntegral.integral_sub hGω' hKω']
    rw [show (fun s ↦ φ s * (g2 s ω * D3 n s ω)) =
        fun s ↦ φ s * Kn n s ω ^ 2 - φ s * (g2 s ω * collapseVar n α s) by
          ext s; dsimp only [D3, Kn, g2]; ring,
      show (fun s ↦ φ s * (g2 s ω * D4 n s ω)) =
        fun s ↦ φ s * (g2 s ω * collapseVar n α s) - kappa2TrueSq α * (φ s * g2 s ω) by
          ext s; dsimp only [D4]; ring,
      intervalIntegral.integral_sub hKω' hVω, intervalIntegral.integral_sub hVω (hSω.const_mul _),
      intervalIntegral.integral_const_mul]; ring
  change ∫ ω, (itoCovariation (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n))
    (volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n)) T ω -
    kappa2TrueSq α * ∫ s in (0 : ℝ)..u₀, φ s * g2 s ω) ^ 2 ∂P < ε
  rw [integral_congr_ae (hsplit.mono fun ω hω ↦ congrArg (· ^ 2) hω)]
  have hsum_int : Integrable (fun ω ↦
      ((∫ s in (0 : ℝ)..u₀, φ s * (Pn n s ω ^ 2 - Gn n s ω ^ 2)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (Gn n s ω ^ 2 - Kn n s ω ^ 2)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (g2 s ω * D3 n s ω)) +
        (∫ s in (0 : ℝ)..u₀, φ s * (g2 s ω * D4 n s ω))) ^ 2) P :=
    (hint_sq hn1).congr (hsplit.mono fun ω hω ↦ congrArg (· ^ 2) hω)
  have h4 := integral_sq_add4_le_cc h1_res.2.1 h2_res.2.1 h3_res.1 h4_res.1 hsum_int
  have h1_le : ∫ ω, (∫ s in (0 : ℝ)..u₀, φ s * (Pn n s ω ^ 2 - Gn n s ω ^ 2)) ^ 2 ∂P ≤ 0 := by
    simpa only [mul_zero] using h1_res.2.2
  linarith [h4, h1_le, h2_lt, h3_res.2, h4_res.2]

/-- Condition `(C3)` in $L^2(P)$ (`main.tex:600–607`, `620–1370`): for any $t_1, t_2 \le T$, the
quadratic covariation `itoCovariation (H n t₁) (H n t₂) T` converges in $L^2(P)$ to
$\kappa_{2,\mathrm{true}}^2(\alpha) \int_0^{\min(t_1, t_2)} (t_1 - s)^\alpha (t_2 - s)^\alpha
(\sigma'(X_s)\sigma(X_s))^2 \, ds$. -/
theorem tendsto_integral_sq_itoCovariation_volterraPredIntegrand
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
    {t₁ t₂ : ℝ≥0} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (itoCovariation
      (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n))
      (volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n)) T ω -
      kappa2TrueSq α * ∫ s in (0 : ℝ)..(min (t₁ : ℝ) (t₂ : ℝ)),
        ((t₁ : ℝ) - s) ^ α * ((t₂ : ℝ) - s) ^ α *
          (σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)) ^ 2) ^ 2 ∂P)
      atTop (𝓝 0) :=
  (integrable_and_tendsto_itoCovariation_volterraPredIntegrand hW hc hα_lo hα_hi hσ hσ'
    hβ0 hβ1 hσ'_hol hX_n hX hA_pred hA_ae ht₁ ht₂).2

/-- Condition `(C3)` in probability (`TendstoInMeasure P`): for any $t_1, t_2 \le T$, the
quadratic covariation `itoCovariation (H n t₁) (H n t₂) T` converges in probability to
$\kappa_{2,\mathrm{true}}^2(\alpha) \int_0^{\min(t_1, t_2)} (t_1 - s)^\alpha (t_2 - s)^\alpha
(\sigma'(X_s)\sigma(X_s))^2 \, ds$. -/
theorem tendstoInMeasure_itoCovariation_volterraPredIntegrand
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
    {t₁ t₂ : ℝ≥0} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    TendstoInMeasure P
      (fun n ω ↦ itoCovariation
        (volterraPredIntegrand n α t₁ σ' X (X_n n) (A_mod n))
        (volterraPredIntegrand n α t₂ σ' X (X_n n) (A_mod n)) T ω)
      atTop
      (fun ω ↦ kappa2TrueSq α * ∫ s in (0 : ℝ)..(min (t₁ : ℝ) (t₂ : ℝ)),
        ((t₁ : ℝ) - s) ^ α * ((t₂ : ℝ) - s) ^ α *
          (σ' (X (Real.toNNReal s) ω) * σ (X (Real.toNNReal s) ω)) ^ 2) :=
  let h := integrable_and_tendsto_itoCovariation_volterraPredIntegrand hW hc hα_lo hα_hi hσ hσ'
    hβ0 hβ1 hσ'_hol hX_n hX hA_pred hA_ae ht₁ ht₂
  tendstoInMeasure_of_tendsto_integral_sq h.1 h.2

end
end
end Papers.arxiv_2203_02460
