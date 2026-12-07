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

public import Papers.arxiv_2203_02460.CovarianceReduction
public import Papers.arxiv_2203_02460.CovarianceFluctuation
public import Papers.arxiv_2203_02460.CovarianceCellAvg
public import Papers.arxiv_2203_02460.ErrorEquation
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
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
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Covariance Limits `(C1)`–`(C4)` and `itoCovariation` Convergence

Formalizes under standard Lean axioms the strongly predictable normalized covariance process
`thetaPred`, its identification with the forcing `tildeA1 + tildeC` of the decomposed error
equation `\eqref{dnr2}`, the uniform $L^2(P)$ covariance limits `(C3)`, `(C4)`, `(C1)`, and
`(C2)` (`main.tex:591–634`), and convergence in probability (`TendstoInMeasure`) of the
corresponding quadratic covariation brackets `itoCovariation`.

## Main declarations

* `Papers.«arxiv-2203.02460».thetaPred`: strongly predictable normalized covariance process
  $A_{\mathrm{mod},s} + n^{\alpha + 1/2}(X^n_{\eta_n(s)-} - X^n_s)$.
* `Papers.«arxiv-2203.02460».isStronglyPredictable_thetaPred`,
  `Papers.«arxiv-2203.02460».memLp_thetaPred_two_mul_and_le`,
  `Papers.«arxiv-2203.02460».brownianIntegrable_volterraKernel_deriv_thetaPred`,
  `Papers.«arxiv-2203.02460».tildeA1_add_tildeC_ae_eq_itoIntegral_thetaPred`: predictability,
  uniform $L^{2k}(P)$ bounds, Brownian integrability, and `P`-a.e. forcing identification at
  times `t` and `T`.
* `Papers.«arxiv-2203.02460».tendsto_sup_L2_C3`, `Papers.«arxiv-2203.02460».tendsto_sup_L2_C4`:
  uniform-in-$\tau$ $L^2(P)$ limits `(C3)` and `(C4)`.
* `Papers.«arxiv-2203.02460».tendsto_sup_L2_C1`, `Papers.«arxiv-2203.02460».tendsto_sup_L2_C2`:
  linear-combination uniform-in-$\tau$ $L^2(P)$ limits `(C1)` and `(C2)`.
* `Papers.«arxiv-2203.02460».tendstoInMeasure_itoCovariation_thetaPred`,
  `Papers.«arxiv-2203.02460».tendstoInMeasure_itoCovariation_one_thetaPred`: convergence in
  measure of `itoCovariation` brackets.

## Source correspondence & errata

* `main.tex` (`arXiv:2203.02460v2`), Section 4.3 (`L565–635`).
* Erratum (`main.tex:593, 598, 606`): the indicator inside the `ds`-integrals of `(C1)` and
  `(C2)` is written as $\mathbf{1}_{[0, t_i]}(\tau)$ in the source; the variable of
  integration is $s$, so it should be $\mathbf{1}_{[0, t_i]}(s)$ (matching `(C3)` and `(C4)`
  and truncating at $\tau \wedge t_i$).
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Strongly predictable `thetaPred`, `L^{2k}(P)` bounds, and forcing bridge -/

/-- Strongly predictable normalized covariance process
$A_{\mathrm{mod},s} + n^{\alpha + 1/2}(X^n_{\eta_n(s)-} - X^n_s)$ using `etaLeft`. -/
def thetaPred {Ω : Type*} (n : ℕ) (α : ℝ) (X_n A_mod : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  A_mod s ω + (n : ℝ) ^ (α + 1 / 2) * (X_n (etaLeft n s) ω - X_n s ω)

theorem thetaPred_def {Ω : Type*} (n : ℕ) (α : ℝ) (X_n A_mod : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    thetaPred n α X_n A_mod s ω =
      A_mod s ω + (n : ℝ) ^ (α + 1 / 2) * (X_n (etaLeft n s) ω - X_n s ω) := by rfl

@[simp]
theorem thetaPred_apply {Ω : Type*} (n : ℕ) (α : ℝ) (X_n A_mod : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    thetaPred n α X_n A_mod s ω =
      A_mod s ω + (n : ℝ) ^ (α + 1 / 2) * (X_n (etaLeft n s) ω - X_n s ω) := by rfl

theorem isStronglyPredictable_thetaPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {α : ℝ} {X_n A_mod : ℝ≥0 → Ω → ℝ}
    (hX_n : IsStronglyPredictable ℱ X_n) (hA_mod : IsStronglyPredictable ℱ A_mod) :
    IsStronglyPredictable ℱ (thetaPred n α X_n A_mod) := by
  have hL : IsStronglyPredictable ℱ (fun s ω ↦ X_n (etaLeft n s) ω) :=
    isStronglyPredictable_etaLeft_comp hX_n.stronglyAdapted n
  have hD : IsStronglyPredictable ℱ (fun s ω ↦ X_n (etaLeft n s) ω - X_n s ω) := hL.sub hX_n
  have h_eq : thetaPred n α X_n A_mod =
      fun s ω ↦ A_mod s ω + (n : ℝ) ^ (α + 1 / 2) * (X_n (etaLeft n s) ω - X_n s ω) := by
    ext s ω; rw [thetaPred_def]
  rw [h_eq]
  exact hA_mod.add (hD.const_mul ((n : ℝ) ^ (α + 1 / 2)))

theorem measurable_deriv_of_hasDerivAt_cl {σ σ' : ℝ → ℝ} (hσ : Continuous σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) : Measurable σ' := by
  let f : ℕ → ℝ → ℝ := fun m x ↦ (σ (x + ((m + 1 : ℕ) : ℝ)⁻¹) - σ x) * ((m + 1 : ℕ) : ℝ)
  refine measurable_of_tendsto_metrizable (f := f) (fun m ↦
    (((hσ.comp (continuous_id.add continuous_const)).sub hσ).mul continuous_const).measurable)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have h0 : Tendsto (fun m : ℕ ↦ x + ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))),
      Eventually.of_forall fun m ↦ by simp [Nat.cast_add_one_ne_zero]⟩
  exact ((hasDerivAt_iff_tendsto_slope.mp (hσ' x)).comp h0).congr fun m ↦ by
    simp [f, slope_def_field, div_eq_mul_inv, mul_comm]

private lemma deriv_mul_memLp_and_le_cl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {k : ℕ} {X U : ℝ≥0 → Ω → ℝ}
    (hσ'U_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * U s ω))
    {s : ℝ≥0} (hU_lp : MemLp (U s) (2 * k : ℕ) P) {M : ℝ}
    (hU_le : (eLpNorm (U s) (2 * k : ℕ) P).toReal ≤ M) :
    MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P).toReal ≤ (L : ℝ) * M := by
  have hsm : AEStronglyMeasurable (fun ω ↦ σ' (X s ω) * U s ω) P :=
    ((hσ'U_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
  have hnorm : ∀ ω, ‖σ' (X s ω) * U s ω‖ ≤ ‖((L : ℝ) • U s) ω‖ := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' (X s ω))) (abs_nonneg _)
  have hle := eLpNorm_mono (p := (2 * k : ℕ)) hsm hnorm
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg] at hle
  have htr :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU_lp.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal L.coe_nonneg] at htr
  exact ⟨(hU_lp.const_smul (L : ℝ)).mono hsm (.of_forall hnorm),
    htr.trans (mul_le_mul_of_nonneg_left hU_le L.coe_nonneg)⟩

private lemma brownianIntegrable_volterraKernel_deriv_mul_cl {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X U : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hU_pred : IsStronglyPredictable ℱ U) (hU_lp : ∀ s ≤ T, MemLp (U s) 2 P)
    {M : ℝ} (hU_le : ∀ s ≤ T, (eLpNorm (U s) 2 P).toReal ≤ M) {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * U s ω')) := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hG_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * U s ω) :=
    ((measurable_deriv_of_hasDerivAt_cl hσ.continuous hσ').comp
      hX_pred.measurable).stronglyMeasurable.mul hU_pred
  have hbd : ∀ s ≤ T, MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * M := fun s hs ↦
    deriv_mul_memLp_and_le_cl hσ hσ' hG_pred (h2_eq ▸ hU_lp s hs) (h2_eq ▸ hU_le s hs)
  exact brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
    (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred (k := 1) le_rfl
    (fun s hs ↦ (hbd s (hs.2.trans ht)).1) (fun s hs ↦ (hbd s (hs.2.trans ht)).2)
    (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)

/-- Uniform-in-`n` and uniform-in-`s` $L^{2k}(P)$ bound on `[0, T]` for `thetaPred` for every
$k \ge 1$. -/
theorem memLp_thetaPred_two_mul_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (_hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ {s : ℝ≥0}, s ≤ T →
      MemLp (thetaPred n α (X_n n) (A_mod n) s) (2 * k : ℕ) P ∧
        (eLpNorm (thetaPred n α (X_n n) (A_mod n) s) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨M_A, hM_A_pos, hA_bd⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX hk
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) hk
  obtain ⟨C_g, hC_g_pos, hgrid⟩ :=
    eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) hk
  have h1_le : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  refine ⟨M_A + C_g, by positivity, fun {n} hn {s} hs ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hX_n_lp, _⟩ := hM_E hn (hX_n hn)
  obtain ⟨hA_mem, hA_le⟩ := hA_bd hn hs
  have hdiff_mem : MemLp (fun ω ↦ X_n n (etaLeft n s) ω - X_n n s ω) (2 * k : ℕ) P :=
    (hX_n_lp _ ((etaLeft_le n s).trans hs)).sub (hX_n_lp s hs)
  have hdiff_le : (eLpNorm (fun ω ↦ X_n n (etaLeft n s) ω - X_n n s ω) (2 * k : ℕ) P).toReal ≤
      C_g * (n : ℝ) ^ (-(α + 1 / 2)) := by
    rw [show (fun ω ↦ X_n n (etaLeft n s) ω - X_n n s ω) =
        -(fun ω ↦ X_n n s ω - X_n n (etaLeft n s) ω) from by ext ω; simp, eLpNorm_neg]
    exact (hgrid hn (hX_n hn) s hs).2
  have hsc_le : (eLpNorm (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) *
      (X_n n (etaLeft n s) ω - X_n n s ω)) (2 * k : ℕ) P).toReal ≤ C_g := by
    rw [show (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * (X_n n (etaLeft n s) ω - X_n n s ω)) =
        (n : ℝ) ^ (α + 1 / 2) • fun ω ↦ X_n n (etaLeft n s) ω - X_n n s ω from rfl,
      eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    refine (mul_le_mul_of_nonneg_left hdiff_le (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
    rw [mul_comm C_g, ← mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [show thetaPred n α (X_n n) (A_mod n) s = fun ω ↦ A_mod n s ω +
      (n : ℝ) ^ (α + 1 / 2) * (X_n n (etaLeft n s) ω - X_n n s ω) from funext fun _ ↦ rfl]
  exact ⟨(hA_mem.ae_eq (hA_ae hn s hs).symm).add (hdiff_mem.const_mul _),
    (eLpNorm_add_toReal_le h1_le (hA_mem.ae_eq (hA_ae hn s hs).symm)
      (hdiff_mem.const_mul _)).trans (add_le_add (by rwa [eLpNorm_congr_ae (hA_ae hn s hs)])
        hsc_le)⟩

/-- Brownian integrability on `ℝ≥0` of $(t - s)^\alpha \mathbf{1}_{s < t} \sigma'(X_s)
\theta^{\mathrm{pred}}_{n,s}$ for every $n > 0$ and $t \le T$. -/
theorem brownianIntegrable_volterraKernel_deriv_thetaPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    BrownianIntegrable ℱ P (fun s ω ↦
      volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω) * thetaPred n α (X_n n) (A_mod n) s ω)) := by
  have h2_eq : ((2 * 1 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) := by norm_num
  obtain ⟨M, _, hbd⟩ :=
    memLp_thetaPred_two_mul_and_le hW hc hα_lo hα_hi hσ hX_n hX hA_pred hA_ae (k := 1) le_rfl
  exact brownianIntegrable_volterraKernel_deriv_mul_cl hα_lo hσ hσ' hX.stronglyPredictable
    (isStronglyPredictable_thetaPred (hX_n hn).stronglyPredictable (hA_pred hn))
    (fun s hs ↦ h2_eq ▸ (hbd hn hs).1) (fun s hs ↦ h2_eq ▸ (hbd hn hs).2) ht

/-- Pathwise `P`-a.e. equivalence of $\widetilde{A}^{n,1}_t + \widetilde{C}^n_t$ with the
Itô integral of $(t - s)^\alpha \mathbf{1}_{s < t} \sigma'(X_s)\theta^{\mathrm{pred}}_{n,s}$
at both time `t` and terminal time `T` (`main.tex:566–571`). -/
theorem tildeA1_add_tildeC_ae_eq_itoIntegral_thetaPred {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ((fun ω ↦ tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω) =ᵐ[P]
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * thetaPred n α (X_n n) (A_mod n) s ω')) t) ∧
    ((fun ω ↦ tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω) =ᵐ[P]
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * thetaPred n α (X_n n) (A_mod n) s ω')) T) := by
  have h2_eq : ((2 * 1 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) := by norm_num
  obtain ⟨M_A, _, hA_bd⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX (k := 1) le_rfl
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 1)
      le_rfl
  obtain ⟨C_g, _, hgrid⟩ :=
    eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T)
      (k := 1) le_rfl
  have hbi_A1 := brownianIntegrable_volterraKernel_deriv_mul_cl hα_lo hσ hσ' hX.stronglyPredictable
    (hA_pred hn) (M := M_A) (fun s hs ↦ h2_eq ▸ (hA_bd hn hs).1.ae_eq (hA_ae hn s hs).symm)
    (fun s hs ↦ by rw [eLpNorm_congr_ae (hA_ae hn s hs)]; exact h2_eq ▸ (hA_bd hn hs).2) ht
  have hDiff_pred : IsStronglyPredictable ℱ (fun s ω ↦ X_n n (etaLeft n s) ω - X_n n s ω) :=
    (isStronglyPredictable_etaLeft_comp (hX_n hn).stronglyPredictable.stronglyAdapted n).sub
      (hX_n hn).stronglyPredictable
  obtain ⟨hX_n_lp, _⟩ := hM_E hn (hX_n hn)
  have hbi_C_raw := brownianIntegrable_volterraKernel_deriv_mul_cl hα_lo hσ hσ'
    hX.stronglyPredictable hDiff_pred (M := C_g * (n : ℝ) ^ (-(α + 1 / 2)))
    (fun s hs ↦ h2_eq ▸ ((hX_n_lp _ ((etaLeft_le n s).trans hs)).sub (hX_n_lp s hs)))
    (fun s hs ↦ by
      rw [show (fun ω ↦ X_n n (etaLeft n s) ω - X_n n s ω) =
        -(fun ω ↦ X_n n s ω - X_n n (etaLeft n s) ω) from by ext ω; simp, eLpNorm_neg]
      exact h2_eq ▸ (hgrid hn (hX_n hn) s hs).2) ht
  let c : ℝ := (n : ℝ) ^ (α + 1 / 2)
  let H_θ : ℝ≥0 → Ω → ℝ := fun s ω' ↦
    volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * thetaPred n α (X_n n) (A_mod n) s ω')
  have hadd := (hW.itoIntegral_add_indist hc hbi_A1 (hbi_C_raw.const_mul c)).ae_eq_eval t
  rw [show (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * A_mod n s ω')) +
      (fun (s : ℝ≥0) ω' ↦ c * (volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * (X_n n (etaLeft n s) ω' - X_n n s ω')))) = H_θ from by
      ext s ω'; dsimp only [Pi.add_apply, H_θ, c]; rw [thetaPred_def]; ring] at hadd
  have ht_ae : (fun ω ↦ tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω) =ᵐ[P]
      hW.itoIntegral H_θ t := by
    filter_upwards [(hW.itoIntegral_const_mul_indist hc hbi_C_raw c).ae_eq_eval t, hadd] with
      ω hm ha
    dsimp only [Pi.add_apply] at ha; rw [tildeA1_def, tildeC_def, ha, hm]
  have hstop := (hW.itoIntegral_indicator_Iic_indist hc
    (brownianIntegrable_volterraKernel_deriv_thetaPred hW hc hα_lo hα_hi hσ hσ' hX_n hX hA_pred
      hA_ae hn ht) t).ae_eq_eval T
  rw [show (fun s ω' ↦ if s ≤ t then H_θ s ω' else 0) = H_θ from by
    ext s ω'; split_ifs with hst
    · rfl
    · dsimp only [H_θ]; rw [volterraKernel_def,
        ite_eq_right_iff.mpr fun hlt ↦ absurd (NNReal.coe_lt_coe.mp hlt).le hst, zero_mul],
    min_eq_right ht] at hstop
  exact ⟨ht_ae, ht_ae.trans hstop.symm⟩

/-! ### 2. Private weighted-$L^2$ integration, discretization, and equicontinuity helpers -/

section Helpers

theorem eLpNorm_two_toReal_sq_eq_integral_sq_cl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (eLpNorm g 2 P).toReal ^ 2 = ∫ ω, g ω ^ 2 ∂P := by
  have hL2 : eLpNorm g 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂P) := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
      ENNReal.ofNat_ne_top hg.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, one_div] at he
    rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
      show (fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (g ω ^ 2) from funext fun ω ↦ by
        rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
          sq_abs],
      ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  rw [ENNReal.rpow_two] at hL2
  have htr := congrArg ENNReal.toReal hL2
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htr

theorem measurable_uncurry_of_isStronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyPredictable ℱ Z) :
    Measurable (fun q : ℝ × Ω ↦ Z (Real.toNNReal q.1) q.2) :=
  ((hZ.mono ℱ.predictable_le_prod).measurable).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

theorem ae_not_mem_grid_Ioo (u₀ : ℝ) (n : ℕ) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 u₀)), ∀ k : ℕ, s ≠ (k : ℝ) / n := by
  refine ae_restrict_of_ae (ae_iff.mpr (measure_mono_null (fun s hs ↦ ?_)
    (measure_iUnion_null (s := fun k : ℕ ↦ ({(k : ℝ) / n} : Set ℝ)) fun k ↦
      measure_singleton _)))
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hs
  rcases hs with ⟨k, rfl⟩; exact Set.mem_iUnion.mpr ⟨k, Set.mem_singleton _⟩

theorem integral_sq_intervalIntegral_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ : ℝ} (hu₀ : 0 ≤ u₀) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_nn : ∀ s ∈ Ioc 0 u₀, 0 ≤ φ s)
    (hφ_int : IntegrableOn φ (Icc 0 u₀) volume) {G : ℝ → Ω → ℝ}
    (hG_meas : Measurable (Function.uncurry G)) {M : ℝ} (_hM : 0 ≤ M)
    (hG_bd : ∀ s ∈ Ioc 0 u₀, MemLp (G s) 2 P ∧ ∫ ω, G s ω ^ 2 ∂P ≤ M) {η : ℝ} (hη : 0 ≤ η)
    (hG_ae : ∀ᵐ s ∂(volume.restrict (Ioo 0 u₀)), ∫ ω, G s ω ^ 2 ∂P ≤ η)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u₀) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ φ s * G s ω) volume a b) ∧
      Integrable (fun ω ↦ (∫ s in a..b, φ s * G s ω) ^ 2) P ∧
      ∫ ω, (∫ s in a..b, φ s * G s ω) ^ 2 ∂P ≤ (∫ s in (0 : ℝ)..u₀, φ s) ^ 2 * η := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hsub : Ioc a b ⊆ Ioc 0 u₀ := Ioc_subset_Ioc ha hb
  have hφ_μ : Integrable φ μ := hφ_int.mono_set (hsub.trans Ioc_subset_Icc_self)
  have hm : Measurable (fun p : ℝ × Ω ↦ φ p.1 * G p.1 p.2) :=
    (hφ_meas.comp measurable_fst).mul hG_meas
  have hm2 : Measurable (fun p : ℝ × Ω ↦ φ p.1 * G p.1 p.2 ^ 2) :=
    (hφ_meas.comp measurable_fst).mul (hG_meas.pow_const 2)
  have hprod2 : Integrable (fun p : ℝ × Ω ↦ φ p.1 * G p.1 p.2 ^ 2) (μ.prod P) := by
    refine (integrable_prod_iff hm2.aestronglyMeasurable).mpr
      ⟨(ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        (hG_bd s (hsub hs)).1.integrable_sq.const_mul (φ s),
       (hφ_μ.const_mul M).mono'
        hm2.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hφs : 0 ≤ φ s := hφ_nn s (hsub hs)
    have heq_n : ∫ ω, ‖φ s * G s ω ^ 2‖ ∂P = φ s * ∫ ω, G s ω ^ 2 ∂P := by
      rw [← integral_const_mul]; congr 1 with ω
      rw [Real.norm_of_nonneg (mul_nonneg hφs (sq_nonneg _))]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_n]
    exact (mul_le_mul_of_nonneg_left (hG_bd s (hsub hs)).2 hφs).trans_eq (mul_comm _ _)
  have hp1 : ∀ᵐ p ∂(μ.prod P), p.1 ∈ Ioc a b :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P)).ae (ae_restrict_mem measurableSet_Ioc)
  have hprod : Integrable (fun p : ℝ × Ω ↦ φ p.1 * G p.1 p.2) (μ.prod P) :=
    ((hφ_μ.mul_prod (integrable_const (1 : ℝ))).fun_add hprod2).mono'
      hm.aestronglyMeasurable (hp1.mono fun p hp ↦ by
        have hφp : 0 ≤ φ p.1 := hφ_nn p.1 (hsub hp)
        have hbd : |G p.1 p.2| ≤ 1 + G p.1 p.2 ^ 2 := by
          nlinarith [sq_abs (G p.1 p.2), sq_nonneg (|G p.1 p.2| - 1)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφp]
        exact (mul_le_mul_of_nonneg_left hbd hφp).trans_eq (by ring))
  let Z : Ω → ℝ := fun ω ↦ ∫ s in a..b, φ s * G s ω
  have hsm_Z : StronglyMeasurable Z := by
    simp_rw [Z, intervalIntegral.integral_of_le hab]; exact hm.stronglyMeasurable.integral_prod_left
  have hφ_ab_le_C : ∫ s, φ s ∂μ ≤ ∫ s in (0 : ℝ)..u₀, φ s := by
    rw [intervalIntegral.integral_of_le hu₀]
    exact setIntegral_mono_set (hφ_int.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hφ_nn s hs) (Eventually.of_forall hsub)
  have hφ_ab_nn : 0 ≤ ∫ s, φ s ∂μ :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hφ_nn s (hsub hs)
  have hZ_dom : ∀ᵐ ω ∂P, Z ω ^ 2 ≤ (∫ s, φ s ∂μ) * ∫ s, φ s * G s ω ^ 2 ∂μ := by
    filter_upwards [hprod2.prod_left_ae] with ω hω2
    have hm1 : MemLp (fun s ↦ Real.sqrt (φ s)) 2 μ :=
      (memLp_two_iff_integrable_sq hφ_meas.sqrt.aestronglyMeasurable).mpr (hφ_μ.congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          (Real.sq_sqrt (hφ_nn s (hsub hs))).symm))
    have hm2_g : Measurable (fun s ↦ Real.sqrt (φ s) * G s ω) :=
      hφ_meas.sqrt.mul (hG_meas.comp (measurable_id.prodMk measurable_const))
    have hm2 : MemLp (fun s ↦ Real.sqrt (φ s) * G s ω) 2 μ :=
      (memLp_two_iff_integrable_sq hm2_g.aestronglyMeasurable).mpr
        (hω2.congr ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          dsimp only; rw [mul_pow, Real.sq_sqrt (hφ_nn s (hsub hs))]))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hm1 hm2
    have h_z : ∫ s, Real.sqrt (φ s) * (Real.sqrt (φ s) * G s ω) ∂μ = Z ω := by
      rw [show Z ω = ∫ s, φ s * G s ω ∂μ from intervalIntegral.integral_of_le hab]
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only; rw [← mul_assoc, Real.mul_self_sqrt (hφ_nn s (hsub hs))])
    have h_l : ∫ s, Real.sqrt (φ s) ^ 2 ∂μ = ∫ s, φ s ∂μ :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        Real.sq_sqrt (hφ_nn s (hsub hs)))
    have h_r : ∫ s, (Real.sqrt (φ s) * G s ω) ^ 2 ∂μ = ∫ s, φ s * G s ω ^ 2 ∂μ :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (hφ_nn s (hsub hs))])
    rwa [h_z, h_l, h_r] at hcs
  have hdom_int : Integrable (fun ω ↦ (∫ s, φ s ∂μ) * ∫ s, φ s * G s ω ^ 2 ∂μ) P :=
    hprod2.integral_prod_right.const_mul _
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := hdom_int.mono'
    (hsm_Z.pow 2).aestronglyMeasurable
    (hZ_dom.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hG_ae_μ : ∀ᵐ s ∂μ, ∫ ω, G s ω ^ 2 ∂P ≤ η :=
    MeasureTheory.ae_mono
      (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Measure.restrict_mono hsub le_rfl)
      hG_ae
  have hs_le : ∫ s, φ s * ∫ ω, G s ω ^ 2 ∂P ∂μ ≤ (∫ s, φ s ∂μ) * η := by
    refine (integral_mono_ae ?_ (hφ_μ.mul_const η) ?_).trans_eq (integral_mul_const _ _)
    · rw [show (fun s ↦ φ s * ∫ ω, G s ω ^ 2 ∂P) = fun s ↦ ∫ ω, φ s * G s ω ^ 2 ∂P from
        funext fun s ↦ (integral_const_mul _ _).symm]
      exact hprod2.integral_prod_left
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hG_ae_μ] with s hs hηs
      exact mul_le_mul_of_nonneg_left hηs (hφ_nn s (hsub hs))
  refine ⟨hprod.prod_left_ae.mono fun _ hω ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hω,
    hZ2_int, (integral_mono_ae hZ2_int hdom_int hZ_dom).trans ?_⟩
  rw [integral_const_mul, ← integral_integral_swap (f := fun s ω ↦ φ s * G s ω ^ 2) hprod2,
    setIntegral_congr_fun measurableSet_Ioc (fun _ _ ↦ integral_const_mul _ _)]
  exact (mul_le_mul_of_nonneg_left hs_le hφ_ab_nn).trans (by
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hφ_ab_nn hφ_ab_le_C 2) hη)

private lemma integral_sq_intervalIntegral_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T_r : ℝ} (hT : 0 ≤ T_r)
    {G : ℝ → Ω → ℝ} (hG_meas : Measurable (Function.uncurry G)) {M : ℝ} (hM : 0 ≤ M)
    (hG_bd : ∀ s ∈ Ioc 0 T_r, MemLp (G s) 2 P ∧ ∫ ω, G s ω ^ 2 ∂P ≤ M) {η : ℝ} (hη : 0 ≤ η)
    (hG_ae : ∀ᵐ s ∂(volume.restrict (Ioo 0 T_r)), ∫ ω, G s ω ^ 2 ∂P ≤ η)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T_r) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ G s ω) volume a b) ∧
      Integrable (fun ω ↦ (∫ s in a..b, G s ω) ^ 2) P ∧
      ∫ ω, (∫ s in a..b, G s ω) ^ 2 ∂P ≤ T_r ^ 2 * η := by
  simpa only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using
    integral_sq_intervalIntegral_mul_le hT (φ := fun _ ↦ 1) measurable_const
      (fun _ _ ↦ zero_le_one) (integrableOn_const (hs := measure_Icc_lt_top.ne)) hG_meas hM hG_bd
      hη hG_ae ha hab hb

private lemma intervalIntegral_step_slice_eq {Ω : Type*} {a₀ b₀ c : ℝ}
    (hab₀ : a₀ ≤ b₀) {a b : ℝ} (hab : a ≤ b) {g : ℝ → Ω → ℝ} {ω : Ω} :
    ∫ s in a..b, (if a₀ < s ∧ s ≤ b₀ then c else 0) * g s ω =
      c * ∫ s in (min b (max a a₀))..(min b (max a b₀)), g s ω := by
  let u : ℝ := min b (max a a₀); let v : ℝ := min b (max a b₀)
  have huv : u ≤ v := min_le_min le_rfl (max_le_max_left a hab₀)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le huv,
    ← integral_const_mul, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  congr 1 with s
  by_cases hs : s ∈ Ioc a b
  · by_cases h0 : a₀ < s ∧ s ≤ b₀
    · have hmem : s ∈ Ioc u v :=
        ⟨(min_le_right b _).trans_lt (max_lt_iff.mpr ⟨hs.1, h0.1⟩),
         le_min hs.2 (le_max_of_le_right h0.2)⟩
      simp [hs, h0, hmem]
    · have hnot : s ∉ Ioc u v := fun ⟨h1, h2⟩ ↦ by
        simp only [u, v, min_lt_iff, max_lt_iff, le_min_iff, le_max_iff] at h1 h2
        have hb0 : s ≤ b₀ := h2.2.resolve_left hs.1.not_ge
        rcases h1 with h1 | ⟨_, h1⟩
        exacts [hs.2.not_gt h1, h0 ⟨h1, hb0⟩]
      simp [hs, h0, hnot]
  · have hnot : s ∉ Ioc u v := fun h ↦ hs
      ⟨(le_min hab (le_max_left a a₀)).trans_lt h.1, h.2.trans (min_le_left b _)⟩
    simp [hs, hnot]

theorem integrableOn_rpow_sub_cl {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ α) (Icc 0 t) volume := by
  have hmaj : IntegrableOn (fun s : ℝ ↦ 1 + (t - s) ^ (2 * α)) (Icc 0 t) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (intervalIntegrable_const.add (TauCeti.intervalIntegrable_sub_rpow (by linarith) 0 t))
  refine hmaj.mono' ((measurable_const.sub measurable_id).pow_const α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hts _)]
  have hsq : ((t - s) ^ α) ^ 2 = (t - s) ^ (2 * α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hts, mul_comm]
  nlinarith [sq_nonneg ((t - s) ^ α - 1), hsq]

private lemma memLp_Z_intervalIntegral_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T_r M_Z4 : ℝ} (_hT : 0 ≤ T_r) (_hM_Z4 : 0 ≤ M_Z4)
    {Z : ℝ → Ω → ℝ} (hZ_meas : Measurable (Function.uncurry Z))
    (hZ_lp4 : ∀ s ∈ Icc 0 T_r, MemLp (Z s) 4 P ∧ ∫ ω, Z s ω ^ 4 ∂P ≤ M_Z4)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T_r) :
    MemLp (fun ω ↦ ∫ s in a..b, Z s ω) 4 P := by
  rcases hab.eq_or_lt with rfl | h_lt
  · simp only [intervalIntegral.integral_same]; exact MemLp.zero
  · let μ : Measure ℝ := volume.restrict (Ioc a b)
    have hZ_pow4_m : Measurable (fun p : ℝ × Ω ↦ Z p.1 p.2 ^ 4) := hZ_meas.pow_const 4
    have h442 : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have hZ_pow4_int : Integrable (fun p : ℝ × Ω ↦ Z p.1 p.2 ^ 4) (μ.prod P) := by
      refine (integrable_prod_iff hZ_pow4_m.aestronglyMeasurable).mpr
        ⟨(ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            let hm := (hZ_lp4 s ⟨ha.trans hs.1.le, hs.2.trans hb⟩).1
            ((hm.fun_mul (hpqr := h442) hm).integrable_sq).congr
              (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring),
         (integrable_const M_Z4).mono'
            hZ_pow4_m.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        integral_congr_ae (.of_forall fun ω ↦
          Real.norm_of_nonneg (Even.pow_nonneg (by decide : Even 4) _))]
      exact (hZ_lp4 s ⟨ha.trans hs.1.le, hs.2.trans hb⟩).2
    have hZ_int : Integrable (Function.uncurry Z) (μ.prod P) :=
      ((integrable_const (1 : ℝ)).fun_add hZ_pow4_int).mono'
        hZ_meas.stronglyMeasurable.aestronglyMeasurable (.of_forall fun p ↦ by
          change ‖Z p.1 p.2‖ ≤ 1 + Z p.1 p.2 ^ 4
          rw [Real.norm_eq_abs]
          rcases le_total |Z p.1 p.2| 1 with h1 | h1
          · linarith [Even.pow_nonneg (by decide : Even 4) (Z p.1 p.2)]
          · have h4 : |Z p.1 p.2| ≤ Z p.1 p.2 ^ 4 := (le_self_pow₀ h1 (by decide : 4 ≠ 0)).trans_eq
              (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
            linarith)
    let I : Ω → ℝ := fun ω ↦ ∫ s in a..b, Z s ω
    have hI_eq : ∀ ω, I ω = ∫ s, Z s ω ∂μ := fun ω ↦ intervalIntegral.integral_of_le h_lt.le
    have hI_sm : StronglyMeasurable I := by
      rw [show I = fun ω ↦ ∫ s, Z s ω ∂μ from funext hI_eq]
      exact hZ_meas.stronglyMeasurable.integral_prod_left
    have hI_pow4_ae : ∀ᵐ ω ∂P, I ω ^ 4 ≤ (b - a) ^ 3 * ∫ s, Z s ω ^ 4 ∂μ := by
      filter_upwards [hZ_int.prod_left_ae, hZ_pow4_int.prod_left_ae] with ω hω1 hω4
      have hconv := ConvexOn.map_set_average_le (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 4))
        (continuous_pow 4).continuousOn isClosed_univ
        (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h_lt)).ne')
        measure_Ioc_lt_top.ne (.of_forall fun _ ↦ mem_univ _) hω1 hω4
      dsimp only [Function.uncurry] at hconv
      simp only [setAverage_eq, Real.volume_real_Ioc_of_le h_lt.le, smul_eq_mul] at hconv
      have hba : 0 < b - a := sub_pos.mpr h_lt
      have h4 := mul_le_mul_of_nonneg_left hconv (pow_nonneg hba.le 4)
      rw [show (b - a) ^ 4 * ((b - a)⁻¹ * ∫ s in Ioc a b, Z s ω) ^ 4 = I ω ^ 4 by
          rw [hI_eq ω]; dsimp only [μ]; field_simp [hba.ne'],
        show (b - a) ^ 4 * ((b - a)⁻¹ * ∫ s in Ioc a b, Z s ω ^ 4) =
          (b - a) ^ 3 * ∫ s in Ioc a b, Z s ω ^ 4 by field_simp [hba.ne']] at h4
      exact h4
    have hI4_int : Integrable (fun ω ↦ I ω ^ 4) P :=
      (hZ_pow4_int.integral_prod_right.const_mul ((b - a) ^ 3)).mono'
        (hI_sm.pow 4).aestronglyMeasurable
        (hI_pow4_ae.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (by positivity)])
    refine memLp_iff.mpr ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hI_sm.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    rw [show (fun ω ↦ ‖I ω‖ₑ ^ (4 : ℝ)) = fun ω ↦ ‖I ω ^ 4‖ₑ from funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) from by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
        show |I ω| ^ 4 = I ω ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]]
    exact (hasFiniteIntegral_iff_eNorm.mp hI4_int.2).ne

theorem prod_memLp_two_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {g z : Ω → ℝ} {Mg Mz : ℝ} (hMg : 0 ≤ Mg) (hg : MemLp g 4 P) (hg_bd : ∫ ω, g ω ^ 4 ∂P ≤ Mg)
    (hz : MemLp z 4 P) (hz_bd : ∫ ω, z ω ^ 4 ∂P ≤ Mz) :
    MemLp (fun ω ↦ g ω * z ω) 2 P ∧
      ∫ ω, (g ω * z ω) ^ 2 ∂P ≤ Real.sqrt Mg * Real.sqrt Mz := by
  have h442 : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (by simpa only [sq] using hg.fun_mul (hpqr := h442) hg : MemLp (fun ω ↦ g ω ^ 2) 2 P)
    (by simpa only [sq] using hz.fun_mul (hpqr := h442) hz : MemLp (fun ω ↦ z ω ^ 2) 2 P)
  simp_rw [show ∀ ω, g ω ^ 2 * z ω ^ 2 = (g ω * z ω) ^ 2 by intro; ring,
    show ∀ ω, (g ω ^ 2) ^ 2 = g ω ^ 4 by intro; ring,
    show ∀ ω, (z ω ^ 2) ^ 2 = z ω ^ 4 by intro; ring] at hcs
  refine ⟨hg.fun_mul (hpqr := h442) hz, ?_⟩
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _), ← Real.sqrt_mul hMg]
  exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul hg_bd hz_bd
    (integral_nonneg fun _ ↦ by positivity) hMg))

private lemma tendsto_sup_step_mul_collapse {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T_r M_f4 M_Z4 : ℝ}
    (hT : 0 < T_r) (hM_f4 : 0 ≤ M_f4) (hM_Z4 : 0 ≤ M_Z4)
    {f : ℝ → Ω → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_lp4 : ∀ s ∈ Icc 0 T_r, MemLp (f s) 4 P ∧ ∫ ω, f s ω ^ 4 ∂P ≤ M_f4)
    (hf_uc : ∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc 0 T_r, ∀ t ∈ Icc 0 T_r,
      |s - t| ≤ δ → ∫ ω, (f s ω - f t ω) ^ 4 ∂P ≤ η)
    {Z : ℕ → ℝ → Ω → ℝ} (hZ_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (Z n)))
    (hZ_lp4 : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 T_r, MemLp (Z n s) 4 P ∧ ∫ ω, Z n s ω ^ 4 ∂P ≤ M_Z4)
    (hZ_dec : ∀ ε_Z > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ c d : ℝ,
      0 ≤ c → c ≤ d → d ≤ T_r → ∫ ω, (∫ s in c..d, Z n s ω) ^ 4 ∂P < ε_Z) :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T_r →
      ∫ ω, (∫ s in a..b, f s ω * Z n s ω) ^ 2 ∂P < ε := by
  intro ε hε
  let M_Z2 : ℝ := Real.sqrt M_Z4
  let η : ℝ := (ε / (8 * T_r ^ 2 * (M_Z2 + 1) + 1)) ^ 2
  obtain ⟨δ, hδ_pos, hδ⟩ := hf_uc η (sq_pos_of_pos (div_pos hε (by positivity)))
  let K : ℕ := Nat.ceil (T_r / δ) + 1
  have hK_r : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_pos _)
  let h : ℝ := T_r / K
  have hh_pos : 0 < h := div_pos hT hK_r
  have hh_le_δ : h ≤ δ := (div_le_iff₀ hK_r).mpr ((by field_simp [hδ_pos.ne'] :
    T_r = (T_r / δ) * δ).symm ▸ (mul_le_mul_of_nonneg_right (by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (T_r / δ)]) hδ_pos.le).trans_eq
      (mul_comm _ _))
  let pt : Fin K → ℝ := fun r ↦ (r : ℝ) * h
  let hi : Fin K → ℝ := fun r ↦ ((r + 1 : ℕ) : ℝ) * h
  have hpt_mem : ∀ r : Fin K, pt r ∈ Icc 0 T_r := fun r ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le,
     (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r.isLt.le) hh_pos.le).trans_eq
       (by dsimp only [h]; field_simp [hK_r.ne'])⟩
  let gp : Fin K → ℝ → Ω → ℝ := fun r s ω ↦ if pt r < s ∧ s ≤ hi r then f (pt r) ω else 0
  have hgp_m : ∀ r : Fin K, Measurable (Function.uncurry (gp r)) := fun r ↦
    (hf_meas.comp (measurable_const.prodMk measurable_snd)).ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)) measurable_const
  let f_K : ℝ → Ω → ℝ := fun s ω ↦ ∑ r : Fin K, gp r s ω
  have hf_K_meas : Measurable (Function.uncurry f_K) := Finset.measurable_sum _ fun r _ ↦ hgp_m r
  have hf_K_eq : ∀ s ∈ Ioc 0 T_r,
      ∃ r₀ : Fin K, pt r₀ < s ∧ s ≤ hi r₀ ∧ ∀ ω, f_K s ω = f (pt r₀) ω := fun s hs ↦ by
    have hs_div_le : s / h ≤ (K : ℝ) := (div_le_iff₀ hh_pos).mpr
      (hs.2.trans_eq (by dsimp only [h]; field_simp [hK_r.ne']))
    let n₀ : ℕ := Nat.ceil (s / h)
    have hn₀_pos : 1 ≤ n₀ :=
      Nat.one_le_iff_ne_zero.mpr (mt Nat.ceil_eq_zero.mp (div_pos hs.1 hh_pos).not_ge)
    let r₀ : Fin K := ⟨n₀ - 1, by have := Nat.ceil_le.mpr hs_div_le; omega⟩
    have hr₀_val : (r₀ : ℕ) = n₀ - 1 := rfl
    have hr₀_lo : pt r₀ < s := by
      dsimp only [pt]; rw [← lt_div_iff₀ hh_pos]; by_contra! hle
      have := Nat.ceil_le.mpr hle; omega
    have hr₀_hi : s ≤ hi r₀ := by
      dsimp only [hi]; rw [← div_le_iff₀ hh_pos, hr₀_val, Nat.sub_add_cancel hn₀_pos]
      exact Nat.le_ceil _
    refine ⟨r₀, hr₀_lo, hr₀_hi, fun ω ↦ ?_⟩
    dsimp only [f_K, gp]
    rw [Finset.sum_eq_single r₀ (fun r _ hr_ne ↦ ite_eq_right_iff.mpr fun hrs ↦
        False.elim (hr_ne (Fin.ext (by
          by_contra! hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · linarith [hrs.2, mul_le_mul_of_nonneg_right (by exact_mod_cast hlt :
              ((r + 1 : ℕ) : ℝ) ≤ (r₀ : ℝ)) hh_pos.le]
          · linarith [hrs.1, mul_le_mul_of_nonneg_right (by exact_mod_cast hlt :
              ((r₀ + 1 : ℕ) : ℝ) ≤ (r : ℝ)) hh_pos.le]))))
      (fun h ↦ (h (Finset.mem_univ r₀)).elim)]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hr₀_lo, hr₀_hi⟩).elim
  let ε_Z : ℝ := (ε / (4 * (K : ℝ) ^ 2 * (Real.sqrt M_f4 + 1))) ^ 2
  obtain ⟨N, hN1, hN⟩ := hZ_dec ε_Z (sq_pos_of_pos (div_pos hε (by positivity)))
  refine ⟨N, hN1, fun n hn a b ha hab hbT ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hN1.trans hn)
  have hprod_lp2 : ∀ (g : ℝ → Ω → ℝ) (M_g4 : ℝ), 0 ≤ M_g4 →
      (∀ s ∈ Ioc 0 T_r, MemLp (g s) 4 P ∧ ∫ ω, g s ω ^ 4 ∂P ≤ M_g4) →
      ∀ s ∈ Ioc 0 T_r, MemLp (fun ω ↦ g s ω * Z n s ω) 2 P ∧
        ∫ ω, (g s ω * Z n s ω) ^ 2 ∂P ≤ Real.sqrt M_g4 * Real.sqrt M_Z4 :=
    fun g M_g4 hMg hg s hs ↦ prod_memLp_two_of_memLp_four hMg (hg s hs).1 (hg s hs).2
      (hZ_lp4 hn_pos s ⟨hs.1.le, hs.2⟩).1 (hZ_lp4 hn_pos s ⟨hs.1.le, hs.2⟩).2
  have hfK_lp4 : ∀ s ∈ Ioc 0 T_r, MemLp (f_K s) 4 P ∧ ∫ ω, f_K s ω ^ 4 ∂P ≤ M_f4 := fun s hs ↦ by
    obtain ⟨r₀, _, _, hr₀⟩ := hf_K_eq s hs
    rw [show f_K s = f (pt r₀) from funext hr₀]; exact hf_lp4 (pt r₀) (hpt_mem r₀)
  let D : ℝ → Ω → ℝ := fun s ω ↦ f s ω - f_K s ω
  have hdiff_lp4 : ∀ s ∈ Ioc 0 T_r,
      MemLp (D s) 4 P ∧ ∫ ω, D s ω ^ 4 ∂P ≤ η := fun s hs ↦ by
    obtain ⟨r₀, hr₀_lo, hr₀_hi, hr₀⟩ := hf_K_eq s hs
    refine ⟨(hf_lp4 s ⟨hs.1.le, hs.2⟩).1.sub
        (by rw [show f_K s = f (pt r₀) from funext hr₀]; exact (hf_lp4 (pt r₀) (hpt_mem r₀)).1),
      by simp_rw [D, hr₀]; refine hδ s ⟨hs.1.le, hs.2⟩ (pt r₀) (hpt_mem r₀) ?_
         have hdiff_h : hi r₀ - pt r₀ = h := by dsimp only [hi, pt]; push_cast; ring
         rw [abs_of_pos (sub_pos.mpr hr₀_lo)]; linarith⟩
  let hi1 (G : ℝ → Ω → ℝ) (hm : Measurable (Function.uncurry G)) (Mg : ℝ) (hMg : 0 ≤ Mg)
      (hg : ∀ s ∈ Ioc 0 T_r, MemLp (G s) 2 P ∧ ∫ ω, G s ω ^ 2 ∂P ≤ Mg) :=
    integral_sq_intervalIntegral_one_le hT.le hm hMg hg hMg
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hg s ⟨hs.1, hs.2.le⟩).2) ha hab hbT
  have hD_int_sq := hi1 (fun s ω ↦ D s ω * Z n s ω)
    ((hf_meas.sub hf_K_meas).mul (hZ_meas hn_pos)) _ (by positivity)
    (hprod_lp2 D η (sq_nonneg _) hdiff_lp4)
  have hf_int_sq := hi1 (fun s ω ↦ f s ω * Z n s ω)
    (hf_meas.mul (hZ_meas hn_pos)) _ (by positivity)
    (hprod_lp2 f M_f4 hM_f4 fun s hs ↦ hf_lp4 s ⟨hs.1.le, hs.2⟩)
  have hfK_int_sq := hi1 (fun s ω ↦ f_K s ω * Z n s ω)
    (hf_K_meas.mul (hZ_meas hn_pos)) _ (by positivity) (hprod_lp2 f_K M_f4 hM_f4 hfK_lp4)
  have hgp_int : ∀ r : Fin K, ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ gp r s ω * Z n s ω) volume a b :=
    fun r ↦ (hi1 (fun s ω ↦ gp r s ω * Z n s ω) ((hgp_m r).mul (hZ_meas hn_pos)) _ (by positivity)
      (hprod_lp2 (gp r) M_f4 hM_f4 fun s _ ↦ by
        dsimp only [gp]; split_ifs
        exacts [hf_lp4 (pt r) (hpt_mem r), ⟨MemLp.zero, by simp [hM_f4]⟩])).1
  let u : Fin K → ℝ := fun r ↦ min b (max a (pt r))
  let v : Fin K → ℝ := fun r ↦ min b (max a (hi r))
  have huv_bd : ∀ r : Fin K, 0 ≤ u r ∧ u r ≤ v r ∧ v r ≤ T_r := fun r ↦
    ⟨le_min (ha.trans hab) (le_max_of_le_left ha), min_le_min le_rfl (max_le_max_left a
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (r : ℕ)) hh_pos.le)),
      (min_le_left _ _).trans hbT⟩
  have hfK_ae_sum : ∀ᵐ ω ∂P,
      ∫ s in a..b, f_K s ω * Z n s ω = ∑ r : Fin K, f (pt r) ω * ∫ s in u r..v r, Z n s ω := by
    filter_upwards [ae_all_iff.mpr hgp_int] with ω hω
    rw [show (fun s ↦ f_K s ω * Z n s ω) = fun s ↦ ∑ r : Fin K, gp r s ω * Z n s ω from
      funext fun s ↦ Finset.sum_mul _ _ _, intervalIntegral.integral_finsetSum fun r _ ↦ hω r]
    exact Finset.sum_congr rfl fun r _ ↦ intervalIntegral_step_slice_eq
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (r : ℕ)) hh_pos.le) hab
  have hae_split : ∀ᵐ ω ∂P, (∫ s in a..b, f s ω * Z n s ω) ^ 2 ≤
      2 * (∫ s in a..b, D s ω * Z n s ω) ^ 2 +
        2 * (∑ r : Fin K, f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2 := by
    filter_upwards [hD_int_sq.1, hfK_int_sq.1, hfK_ae_sum] with ω hD hfK hsum
    rw [show (fun s ↦ f s ω * Z n s ω) = fun s ↦ D s ω * Z n s ω + f_K s ω * Z n s ω from
      funext fun s ↦ by dsimp only [D]; ring, intervalIntegral.integral_add hD hfK, hsum]
    nlinarith [sq_nonneg ((∫ s in a..b, D s ω * Z n s ω) -
      ∑ r : Fin K, f (pt r) ω * ∫ s in u r..v r, Z n s ω)]
  have hpiece_bd : ∀ r : Fin K,
      Integrable (fun ω ↦ (f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2) P ∧
        ∫ ω, (f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2 ∂P ≤ Real.sqrt M_f4 * Real.sqrt ε_Z := by
    intro r
    have h := prod_memLp_two_of_memLp_four hM_f4 (hf_lp4 (pt r) (hpt_mem r)).1
      (hf_lp4 (pt r) (hpt_mem r)).2 (memLp_Z_intervalIntegral_four hT.le hM_Z4 (hZ_meas hn_pos)
        (hZ_lp4 hn_pos) (huv_bd r).1 (huv_bd r).2.1 (huv_bd r).2.2)
      (hN n hn (u r) (v r) (huv_bd r).1 (huv_bd r).2.1 (huv_bd r).2.2).le
    exact ⟨h.1.integrable_sq, h.2⟩
  have hsum_int : Integrable (fun ω ↦
      (∑ r : Fin K, f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2) P :=
    hfK_int_sq.2.1.congr (hfK_ae_sum.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hmain_le : ∫ ω, (∫ s in a..b, f s ω * Z n s ω) ^ 2 ∂P ≤
      2 * ∫ ω, (∫ s in a..b, D s ω * Z n s ω) ^ 2 ∂P +
        2 * ∫ ω, (∑ r : Fin K, f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2 ∂P :=
    (integral_mono_ae hf_int_sq.2.1 ((hD_int_sq.2.1.const_mul 2).fun_add
      (hsum_int.const_mul 2)) hae_split).trans_eq (by
        rw [integral_add (hD_int_sq.2.1.const_mul 2) (hsum_int.const_mul 2),
          integral_const_mul, integral_const_mul])
  have hD_term : 2 * ∫ ω, (∫ s in a..b, D s ω * Z n s ω) ^ 2 ∂P < ε / 4 := by
    have hbd1 : T_r ^ 2 * (Real.sqrt η * M_Z2) < ε / 8 := by
      rw [Real.sqrt_sq (div_nonneg hε.le (by positivity)),
        show T_r ^ 2 * (ε / (8 * T_r ^ 2 * (M_Z2 + 1) + 1) * M_Z2) =
          ε * (T_r ^ 2 * M_Z2) / (8 * T_r ^ 2 * (M_Z2 + 1) + 1) by ring,
        div_lt_div_iff₀ (by positivity : 0 < 8 * T_r ^ 2 * (M_Z2 + 1) + 1) (by norm_num)]
      nlinarith [sq_nonneg T_r]
    dsimp only [M_Z2] at hbd1; linarith [hD_int_sq.2.2, hbd1]
  have hK_term : 2 * ∫ ω, (∑ r : Fin K, f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2 ∂P ≤ ε / 2 := by
    have hsq_sum : ∫ ω, (∑ r : Fin K, f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2 ∂P ≤
        (K : ℝ) * ∑ r : Fin K, ∫ ω, (f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2 ∂P := by
      rw [← integral_finsetSum _ fun r _ ↦ (hpiece_bd r).1, ← integral_const_mul]
      refine integral_mono hsum_int ((integrable_finsetSum _ fun r _ ↦
        (hpiece_bd r).1).const_mul _) fun ω ↦ ?_
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
          (f := fun r ↦ f (pt r) ω * ∫ s in u r..v r, Z n s ω)
    have hsum_le : ∑ r : Fin K, ∫ ω, (f (pt r) ω * ∫ s in u r..v r, Z n s ω) ^ 2 ∂P ≤
        (K : ℝ) * (Real.sqrt M_f4 * Real.sqrt ε_Z) :=
      (Finset.sum_le_sum fun r _ ↦ (hpiece_bd r).2).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hbd2 : (K : ℝ) * ((K : ℝ) * (Real.sqrt M_f4 * Real.sqrt ε_Z)) ≤ ε / 4 := by
      rw [Real.sqrt_sq (div_nonneg hε.le (by positivity)),
        show (K : ℝ) * ((K : ℝ) * (Real.sqrt M_f4 *
            (ε / (4 * (K : ℝ) ^ 2 * (Real.sqrt M_f4 + 1))))) =
          ε * ((K : ℝ) ^ 2 * Real.sqrt M_f4) / (4 * (K : ℝ) ^ 2 * (Real.sqrt M_f4 + 1)) by ring,
        div_le_div_iff₀ (by positivity : 0 < 4 * (K : ℝ) ^ 2 * (Real.sqrt M_f4 + 1)) (by norm_num)]
      nlinarith [sq_nonneg (K : ℝ)]
    linarith [hsq_sum.trans (mul_le_mul_of_nonneg_left hsum_le hK_r.le), hbd2]
  linarith [hmain_le, hD_term, hK_term]

theorem tendsto_sup_phi_mul_collapse {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {u₀ M_f4 M_Z4 : ℝ}
    (hu₀ : 0 ≤ u₀) (hM_f4 : 0 ≤ M_f4) (hM_Z4 : 0 ≤ M_Z4)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ s ∈ Icc 0 u₀, 0 ≤ φ s)
    (hφ_int : IntegrableOn φ (Icc 0 u₀) volume) (hφ_cont : ContinuousOn φ (Ico 0 u₀))
    {f : ℝ → Ω → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_lp4 : ∀ s ∈ Icc 0 u₀, MemLp (f s) 4 P ∧ ∫ ω, f s ω ^ 4 ∂P ≤ M_f4)
    (hf_uc : ∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc 0 u₀, ∀ t ∈ Icc 0 u₀,
      |s - t| ≤ δ → ∫ ω, (f s ω - f t ω) ^ 4 ∂P ≤ η)
    {Z : ℕ → ℝ → Ω → ℝ} (hZ_meas : ∀ {n : ℕ}, 0 < n → Measurable (Function.uncurry (Z n)))
    (hZ_lp4 : ∀ {n : ℕ}, 0 < n → ∀ s ∈ Icc 0 u₀, MemLp (Z n s) 4 P ∧ ∫ ω, Z n s ω ^ 4 ∂P ≤ M_Z4)
    (hZ_dec : ∀ ε_Z > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ c d : ℝ,
      0 ≤ c → c ≤ d → d ≤ u₀ → ∫ ω, (∫ s in c..d, Z n s ω) ^ 4 ∂P < ε_Z) :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ u₀ →
      Integrable (fun ω ↦ (∫ s in a..b, φ s * (f s ω * Z n s ω)) ^ 2) P ∧
        ∫ ω, (∫ s in a..b, φ s * (f s ω * Z n s ω)) ^ 2 ∂P < ε := by
  intro ε hε
  rcases eq_or_lt_of_le hu₀ with rfl | hu₀_pos
  · refine ⟨1, le_rfl, fun _ _ a b ha hab hb ↦ ?_⟩
    have rfl_ab : a = b := by linarith
    simp [rfl_ab, hε]
  · let M_p2 : ℝ := Real.sqrt M_f4 * Real.sqrt M_Z4 + 1
    have hMp2_pos : 0 < M_p2 := by positivity
    let ε_φ : ℝ := Real.sqrt (ε / (16 * M_p2))
    have hεφ_pos : 0 < ε_φ := Real.sqrt_pos.mpr (div_pos hε (by positivity))
    obtain ⟨m, a₀, b₀, c₀, hab₀, hc₀_nn, hφ_approx⟩ :=
      exists_step_approx_of_integrableOn_continuousOn_Ico hu₀ hφ_int hφ_cont hεφ_pos
    have hc₀ : ∀ j, 0 ≤ c₀ j := hc₀_nn fun s hs ↦ hφ_nn s (Ico_subset_Icc_self hs)
    let φ_j : Fin m → ℝ → ℝ := fun j s ↦ if a₀ j < s ∧ s ≤ b₀ j then c₀ j else 0
    let φ_step : ℝ → ℝ := fun s ↦ ∑ j : Fin m, φ_j j s
    have hφ_j_m : ∀ j, Measurable (φ_j j) := fun j ↦
      measurable_const.ite (measurableSet_Ioi.inter measurableSet_Iic) measurable_const
    have hφ_step_m : Measurable φ_step := Finset.measurable_sum _ fun j _ ↦ hφ_j_m j
    have hφ_j_nn : ∀ j s, 0 ≤ φ_j j s := fun j s ↦ by
      dsimp only [φ_j]; split_ifs; exacts [hc₀ j, le_rfl]
    have hφ_step_nn : ∀ s, 0 ≤ φ_step s := fun s ↦ Finset.sum_nonneg fun j _ ↦ hφ_j_nn j s
    have hφ_j_int : ∀ j, IntegrableOn (φ_j j) (Icc 0 u₀) volume := fun j ↦
      (integrableOn_const (C := c₀ j) (hs := measure_Icc_lt_top.ne)).mono'
        (hφ_j_m j).aestronglyMeasurable (.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (hφ_j_nn j s)]; dsimp only [φ_j]; split_ifs <;> simp [hc₀ j])
    have hφ_step_int : IntegrableOn φ_step (Icc 0 u₀) volume :=
      integrable_finsetSum Finset.univ fun j _ ↦ hφ_j_int j
    let φ' : ℝ → ℝ := fun s ↦ |φ s - φ_step s|
    have hφ'_m : Measurable φ' := continuous_abs.measurable.comp (hφ_meas.sub hφ_step_m)
    let C_step : ℝ := ∑ j : Fin m, c₀ j ^ 2 + 1
    have hC_step_pos : 0 < C_step := by positivity
    let ε_j : ℝ := ε / (4 * ((m : ℝ) + 1) * C_step)
    obtain ⟨N, hN1, hN⟩ := tendsto_sup_step_mul_collapse hu₀_pos hM_f4 hM_Z4 hf_meas hf_lp4 hf_uc
      hZ_meas hZ_lp4 hZ_dec ε_j (div_pos hε (by positivity))
    refine ⟨N, hN1, fun n hn a b ha hab hb ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hN1.trans hn)
    let fZ : ℝ → Ω → ℝ := fun s ω ↦ f s ω * Z n s ω
    have hfZ_m : Measurable (Function.uncurry fZ) := hf_meas.mul (hZ_meas hn_pos)
    have hfZ_bd : ∀ s ∈ Ioc 0 u₀, MemLp (fZ s) 2 P ∧ ∫ ω, fZ s ω ^ 2 ∂P ≤ M_p2 := fun s hs ↦
      let hp := prod_memLp_two_of_memLp_four hM_f4 (hf_lp4 s ⟨hs.1.le, hs.2⟩).1
        (hf_lp4 s ⟨hs.1.le, hs.2⟩).2 (hZ_lp4 hn_pos s ⟨hs.1.le, hs.2⟩).1
        (hZ_lp4 hn_pos s ⟨hs.1.le, hs.2⟩).2
      ⟨hp.1, hp.2.trans (le_add_of_nonneg_right zero_le_one)⟩
    let G' : ℝ → Ω → ℝ := fun s ω ↦ if 0 ≤ φ s - φ_step s then fZ s ω else -(fZ s ω)
    have hG'_m : Measurable (Function.uncurry G') := hfZ_m.ite
      (measurableSet_le measurable_const
        ((hφ_meas.comp measurable_fst).sub (hφ_step_m.comp measurable_fst))) hfZ_m.neg
    have hG'_bd : ∀ s ∈ Ioc 0 u₀, MemLp (G' s) 2 P ∧ ∫ ω, G' s ω ^ 2 ∂P ≤ M_p2 := fun s hs ↦
      ⟨by by_cases h : 0 ≤ φ s - φ_step s
          · exact (hfZ_bd s hs).1.ae_eq (.of_forall fun ω ↦ by
              dsimp only [G']; rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim])
          · exact ((hfZ_bd s hs).1.neg).ae_eq (.of_forall fun ω ↦ by
              dsimp only [G', Pi.neg_apply]; rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]),
       by have hsq : ∀ ω, G' s ω ^ 2 = fZ s ω ^ 2 := fun ω ↦ by
            dsimp only [G']; split_ifs <;> simp
          simp_rw [hsq]; exact (hfZ_bd s hs).2⟩
    let hi_mul (ψ : ℝ → ℝ) (hm : Measurable ψ) (hnn : ∀ s ∈ Ioc 0 u₀, 0 ≤ ψ s)
        (hint : IntegrableOn ψ (Icc 0 u₀) volume) (G : ℝ → Ω → ℝ)
        (hGm : Measurable (Function.uncurry G))
        (hGb : ∀ s ∈ Ioc 0 u₀, MemLp (G s) 2 P ∧ ∫ ω, G s ω ^ 2 ∂P ≤ M_p2) :=
      integral_sq_intervalIntegral_mul_le hu₀ hm hnn hint hGm hMp2_pos.le hGb hMp2_pos.le
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hGb s ⟨hs.1, hs.2.le⟩).2) ha hab hb
    have h_main := (hi_mul φ hφ_meas (fun s hs ↦ hφ_nn s (Ioc_subset_Icc_self hs)) hφ_int fZ
      hfZ_m hfZ_bd).2.1
    have h_rem := hi_mul φ' hφ'_m (fun _ _ ↦ abs_nonneg _) (hφ_int.sub hφ_step_int).abs G'
      hG'_m hG'_bd
    have hae_j : ∀ j : Fin m, ∀ᵐ ω ∂P,
        IntervalIntegrable (fun s ↦ φ_j j s * fZ s ω) volume a b := fun j ↦
      (hi_mul (φ_j j) (hφ_j_m j) (fun s _ ↦ hφ_j_nn j s) (hφ_j_int j) fZ hfZ_m hfZ_bd).1
    let u : Fin m → ℝ := fun j ↦ min b (max a (a₀ j))
    let v : Fin m → ℝ := fun j ↦ min b (max a (b₀ j))
    have huv_bd : ∀ j : Fin m, 0 ≤ u j ∧ u j ≤ v j ∧ v j ≤ u₀ := fun j ↦
      ⟨le_min (ha.trans hab) (le_max_of_le_left ha),
        min_le_min le_rfl (max_le_max_left a (hab₀ j).2.1), (min_le_left _ _).trans hb⟩
    have hpiece_int : ∀ j : Fin m, Integrable (fun ω ↦ (∫ s in u j..v j, fZ s ω) ^ 2) P :=
      fun j ↦ (integral_sq_intervalIntegral_one_le hu₀ hfZ_m hMp2_pos.le hfZ_bd hMp2_pos.le
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hfZ_bd s ⟨hs.1, hs.2.le⟩).2)
        (huv_bd j).1 (huv_bd j).2.1 (huv_bd j).2.2).2.1
    have h_step := (hi_mul φ_step hφ_step_m (fun s _ ↦ hφ_step_nn s) hφ_step_int fZ
      hfZ_m hfZ_bd).2.1
    have hsum_int : Integrable (fun ω ↦ (∑ j : Fin m, c₀ j * ∫ s in u j..v j, fZ s ω) ^ 2) P :=
      h_step.congr ((ae_all_iff.mpr hae_j).mono fun ω hj ↦ by
        dsimp only
        rw [show (fun s ↦ φ_step s * fZ s ω) = fun s ↦ ∑ j : Fin m, φ_j j s * fZ s ω from
          funext fun s ↦ Finset.sum_mul _ _ _, intervalIntegral.integral_finsetSum fun j _ ↦ hj j]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral_step_slice_eq (hab₀ j).2.1 hab)
    have hae_split : ∀ᵐ ω ∂P, (∫ s in a..b, φ s * fZ s ω) ^ 2 ≤
        2 * (∫ s in a..b, φ' s * G' s ω) ^ 2 +
          2 * (∑ j : Fin m, c₀ j * ∫ s in u j..v j, fZ s ω) ^ 2 := by
      filter_upwards [h_rem.1, ae_all_iff.mpr hae_j] with ω hr hj
      have hpt : (fun s ↦ φ s * fZ s ω) =
          fun s ↦ φ' s * G' s ω + ∑ j : Fin m, φ_j j s * fZ s ω := by
        ext s; dsimp only [φ', G', φ_step]; rw [← Finset.sum_mul]
        by_cases h0 : 0 ≤ φ s - ∑ j : Fin m, φ_j j s
        · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h0).elim), abs_of_nonneg h0]; ring
        · rw [ite_eq_right_iff.mpr (fun h' ↦ (h0 h').elim), abs_of_neg (not_le.mp h0)]; ring
      have hsum_ii : IntervalIntegrable (fun s ↦ ∑ j : Fin m, φ_j j s * fZ s ω) volume a b := by
        rw [show (fun s ↦ ∑ j : Fin m, φ_j j s * fZ s ω) =
            ∑ j : Fin m, fun s ↦ φ_j j s * fZ s ω from by ext s; simp]
        exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hj j
      have hadd : ∫ s in a..b, φ s * fZ s ω =
          (∫ s in a..b, φ' s * G' s ω) + ∑ j : Fin m, c₀ j * ∫ s in u j..v j, fZ s ω := by
        rw [hpt, intervalIntegral.integral_add hr hsum_ii,
          intervalIntegral.integral_finsetSum fun j _ ↦ hj j]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral_step_slice_eq (hab₀ j).2.1 hab
      rw [hadd]
      nlinarith [sq_nonneg ((∫ s in a..b, φ' s * G' s ω) -
        ∑ j : Fin m, c₀ j * ∫ s in u j..v j, fZ s ω)]
    have hrem_bd : ∫ ω, (∫ s in a..b, φ' s * G' s ω) ^ 2 ∂P ≤ ε / 16 := by
      have hsq := pow_le_pow_left₀ (intervalIntegral.integral_nonneg hu₀_pos.le fun _ _ ↦
        abs_nonneg _) hφ_approx.le 2
      have hεφ2 : ε_φ ^ 2 * M_p2 ≤ ε / 16 := by
        dsimp only [ε_φ]; rw [Real.sq_sqrt (div_nonneg hε.le (by positivity))]
        exact (by field_simp [hMp2_pos.ne'] : (ε / (16 * M_p2)) * M_p2 = ε / 16).le
      exact h_rem.2.2.trans ((mul_le_mul_of_nonneg_right hsq hMp2_pos.le).trans hεφ2)
    have hstep_bd : ∫ ω, (∑ j : Fin m, c₀ j * ∫ s in u j..v j, fZ s ω) ^ 2 ∂P ≤ ε / 4 := by
      have hmul_int : ∀ j : Fin m,
          Integrable (fun ω ↦ c₀ j ^ 2 * (∫ s in u j..v j, fZ s ω) ^ 2) P :=
        fun j ↦ (hpiece_int j).const_mul _
      have hsq_sum : ∫ ω, (∑ j : Fin m, c₀ j * ∫ s in u j..v j, fZ s ω) ^ 2 ∂P ≤
          (m : ℝ) * ∑ j : Fin m, c₀ j ^ 2 * ∫ ω, (∫ s in u j..v j, fZ s ω) ^ 2 ∂P := by
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ fun j _ ↦ hmul_int j, ← integral_const_mul]
        refine integral_mono hsum_int ((integrable_finsetSum _ fun j _ ↦
          hmul_int j).const_mul _) fun ω ↦ ?_
        simpa only [Finset.card_univ, Fintype.card_fin, mul_pow] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
            (f := fun j ↦ c₀ j * ∫ s in u j..v j, fZ s ω)
      have hsum_le : ∑ j : Fin m, c₀ j ^ 2 * ∫ ω, (∫ s in u j..v j, fZ s ω) ^ 2 ∂P ≤
          C_step * ε_j :=
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (hN n hn (u j) (v j) (huv_bd j).1 (huv_bd j).2.1 (huv_bd j).2.2).le
          (sq_nonneg _)).trans (by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      have hm_le : (m : ℝ) * (C_step * ε_j) ≤ ε / 4 := by
        dsimp only [ε_j]
        calc (m : ℝ) * (C_step * (ε / (4 * ((m : ℝ) + 1) * C_step)))
            = ((m : ℝ) / ((m : ℝ) + 1)) * (ε / 4) := by field_simp [hC_step_pos.ne']
          _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one))
              (by positivity)
          _ = ε / 4 := one_mul _
      exact hsq_sum.trans ((mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg m)).trans hm_le)
    have hmain_le : ∫ ω, (∫ s in a..b, φ s * fZ s ω) ^ 2 ∂P ≤
        2 * ∫ ω, (∫ s in a..b, φ' s * G' s ω) ^ 2 ∂P +
          2 * ∫ ω, (∑ j : Fin m, c₀ j * ∫ s in u j..v j, fZ s ω) ^ 2 ∂P := by
      refine (integral_mono_ae h_main ((h_rem.2.1.const_mul 2).fun_add (hsum_int.const_mul 2))
        hae_split).trans_eq ?_
      rw [integral_add (h_rem.2.1.const_mul 2) (hsum_int.const_mul 2),
        integral_const_mul, integral_const_mul]
    exact ⟨h_main, by linarith⟩

private lemma holder884_cl : ENNReal.HolderTriple 8 8 4 :=
  .of_toReal (by norm_num [Real.holderTriple_iff])

private lemma holder442_cl : ENNReal.HolderTriple 4 4 2 :=
  .of_toReal (by norm_num [Real.holderTriple_iff])

private lemma memLp_pow_four_two_of_eight_cl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {h : Ω → ℝ} (hh : MemLp h 8 P) : MemLp (fun ω ↦ h ω ^ 4) 2 P := by
  have h2 : MemLp (fun ω ↦ h ω ^ 2) 4 P := by
    simpa only [sq] using hh.fun_mul (hpqr := holder884_cl) hh
  simpa only [show ∀ x : ℝ, x ^ 4 = x ^ 2 * x ^ 2 by intro; ring] using
    h2.fun_mul (hpqr := holder442_cl) h2

private lemma integrable_pow_eight_cl {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {h : Ω → ℝ} (hh : MemLp h 8 P) : Integrable (fun ω ↦ h ω ^ 8) P := by
  simpa only [show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro; ring] using
    (memLp_pow_four_two_of_eight_cl hh).integrable_sq

private lemma add_pow_two_mul_le_cl (k : ℕ) (a b : ℝ) :
    (a + b) ^ (2 * k) ≤ 2 ^ (2 * k) * (a ^ (2 * k) + b ^ (2 * k)) := by
  have he : Even (2 * k) := even_two_mul k
  have hle : |a + b| ≤ 2 * max |a| |b| :=
    (abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  have hsq : ∀ x : ℝ, |x| ^ (2 * k) = x ^ (2 * k) := fun x ↦ by
    rw [pow_mul, sq_abs, ← pow_mul]
  calc (a + b) ^ (2 * k) = |a + b| ^ (2 * k) := (hsq _).symm
    _ ≤ (2 * max |a| |b|) ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) hle _
    _ = 2 ^ (2 * k) * (max |a| |b|) ^ (2 * k) := mul_pow _ _ _
    _ ≤ 2 ^ (2 * k) * (a ^ (2 * k) + b ^ (2 * k)) := by
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h, hsq]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (he.pow_nonneg a)) (by positivity)
        · rw [max_eq_left h, hsq]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (he.pow_nonneg b)) (by positivity)

private lemma prod_deriv_sigma_lp8_and_uc {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
  have hσ_bd : ∀ u ≤ T, MemLp (fun ω ↦ σ (X u ω)) 16 P ∧
      (eLpNorm (fun ω ↦ σ (X u ω)) 16 P).toReal ≤ M_σ16 := fun u hu ↦
    let h := memLp_sigma_comp_and_le hσ (k := 8) (by norm_num) hX.stronglyPredictable (hX_lp16 u hu)
    ⟨by simpa using h.1, (by simpa using h.2 : (eLpNorm _ 16 P).toReal ≤ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_le16 u hu) L.coe_nonneg))⟩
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
      (integrable_pow_eight_cl ((hσ_bd _ hsT).1.abs.mono_exponent (by norm_num))).const_mul _
    refine ⟨hmem8, (integral_mono (integrable_pow_eight_cl hmem8) hint_rhs fun ω ↦ by
      have hg8 : g s ω ^ 8 = |g s ω| ^ 8 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hg8, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmono ω) 8).trans ?_⟩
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
  have h16_8 : ENNReal.HolderTriple 16 16 8 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hΔ16 : MemLp Δ 16 P := ((hX_lp16 s₀ hsT).sub (hX_lp16 t₀ htT)).abs
  have hΔ2_8 : MemLp (fun ω ↦ Δ ω ^ 2) 8 P := by
    simpa only [sq] using hΔ16.fun_mul (hpqr := h16_8) hΔ16
  have hΔ8_lp2 : MemLp (fun ω ↦ Δ ω ^ 8) 2 P :=
    (memLp_pow_four_two_of_eight_cl hΔ2_8).ae_eq (.of_forall fun _ ↦ by ring)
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
      simpa only [sq] using ha.fun_mul (hpqr := h16_8) ha
    exact (memLp_pow_four_two_of_eight_cl ha2).ae_eq (.of_forall fun _ ↦ by ring)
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
      rw [show (g s ω - g t ω) ^ 8 = |g s ω - g t ω| ^ 8 by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 8
    refine h4.trans ((add_pow_two_mul_le_cl 4 _ _).trans_eq ?_)
    have hβp : (Δ ω ^ β) ^ 8 = Δ ω ^ (8 * β) := by
      rw [← Real.rpow_natCast (Δ ω ^ β) 8, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    norm_num only; rw [mul_pow, mul_pow, hβp, mul_pow, ← pow_mul]; ring
  have hint_le : ∫ ω, (g s ω - g t ω) ^ 8 ∂P ≤ C_A * |s - t| ^ e₁ + C_B * |s - t| ^ e₂ := by
    refine (integral_mono (integrable_pow_eight_cl ((hg_lp8 s hs).1.sub (hg_lp8 t ht).1))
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

private lemma lp4_and_sq_lp4_of_lp8_uc {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
      (memLp_pow_four_two_of_eight_cl hf)
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, probReal_univ] at hcs
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide : Even 4) _)]
    exact Real.sqrt_le_sqrt (hcs.trans (by
      simpa only [show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro; ring] using hB))
  refine ⟨fun s hs ↦ ⟨(hg_lp8 s hs).1.mono_exponent (by norm_num),
      h_cs (hg_lp8 s hs).1 (hg_lp8 s hs).2⟩,
    fun η hη ↦ let ⟨δ, hδ, h⟩ := hg_uc (η ^ 2) (sq_pos_of_pos hη); ⟨δ, hδ, fun s hs t ht hst ↦
      (h_cs ((hg_lp8 s hs).1.sub (hg_lp8 t ht).1) (h s hs t ht hst)).trans_eq (Real.sqrt_sq hη.le)⟩,
    fun s hs ↦ ⟨(by simpa only [sq] using
        (hg_lp8 s hs).1.fun_mul (hpqr := holder884_cl) (hg_lp8 s hs).1 :
        MemLp (fun ω ↦ g s ω ^ 2) 4 P),
      by simpa only [show ∀ x : ℝ, (x ^ 2) ^ 4 = x ^ 8 by intro; ring] using (hg_lp8 s hs).2⟩,
    fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, huc⟩ :=
    hg_uc (η ^ 2 / (512 * M_g8 + 1)) (div_pos (sq_pos_of_pos hη) (by positivity))
  refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
  have hsub4 := memLp_pow_four_two_of_eight_cl ((hg_lp8 s hs).1.sub (hg_lp8 t ht).1)
  have hadd4 := memLp_pow_four_two_of_eight_cl ((hg_lp8 s hs).1.add (hg_lp8 t ht).1)
  have hadd8 : ∫ ω, (g s ω + g t ω) ^ 8 ∂P ≤ 512 * M_g8 := by
    have h1 := integral_mono (integrable_pow_eight_cl ((hg_lp8 s hs).1.add (hg_lp8 t ht).1))
      (((integrable_pow_eight_cl (hg_lp8 s hs).1).fun_add
        (integrable_pow_eight_cl (hg_lp8 t ht).1)).const_mul 256)
      fun ω ↦ by
        change (g s ω + g t ω) ^ 8 ≤ 256 * (g s ω ^ 8 + g t ω ^ 8)
        simpa only [show 2 * 4 = 8 by rfl, show (2 : ℝ) ^ 8 = 256 by norm_num] using
          add_pow_two_mul_le_cl 4 (g s ω) (g t ω)
    dsimp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (integrable_pow_eight_cl (hg_lp8 s hs).1)
      (integrable_pow_eight_cl (hg_lp8 t ht).1)] at h1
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

end Helpers

end

end

end Papers.arxiv_2203_02460
