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

public import Papers.arxiv_2203_02460.LimitProcess
public import Papers.arxiv_2203_02460.FirstTermLimit
public import Papers.arxiv_2203_02460.ErrorEquation
public import Papers.arxiv_2203_02460.ModifiedError
public import Papers.arxiv_2203_02460.LimitSVE
public import Papers.arxiv_2203_02460.Defs
public import Papers.arxiv_2203_02460.VolterraSolution
public import Papers.arxiv_2203_02460.EulerScheme
public import PaperLib.Probability.CentralLimitTheorem.StableConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Papers.arxiv_2203_02460.ModifiedErrorBounds
import Papers.arxiv_2203_02460.DiscreteApproximation
import Papers.arxiv_2203_02460.VolterraSVE
import Papers.arxiv_2203_02460.VolterraKernel
import PaperLib.Probability.FiltrationEnlargement.ProductBrownian
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Main Limit Theorems (`Proposition prop45` and `Theorem mainthm`)

This module proves:
- **Proposition `prop45`** (`tendstoStably_vec_tildeY1`, `tendstoInDistribution_vec_tildeY1`,
  repaired with `kappa2True`);
- **Theorem `mainthm` (ii)** (`tendstoStably_vec_errorRemY1`,
  `tendstoInDistribution_vec_errorRemY1`, `tendstoInDistribution_vec_errorRemY1_prod`,
  repaired with `kappa2True`);
- **Theorem `mainthm` (i)** (`tendstoStablyKernel_vec_termA_etaGrid`,
  `tendstoInDistribution_vec_termA_etaGrid`, repaired for `t_i ∈ (0, T]`);
- `tendsto_integral_sq_errorRemY1_etaGrid_sub`: uniform `L^2` grid-continuity of `errorRemY1`;
- Product-space filtration and Ito integral lifting lemmas for independent Brownian motions.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02460

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Topology NNReal ENNReal

/-! ### 3. Proposition `prop45`, Theorem `mainthm` (i)–(ii), and Grid-Continuity Helper -/

section MainTheorems

private lemma integral_sq_eq_eLpNorm_two_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, f ω ^ 2 ∂P = (eLpNorm f 2 P).toReal ^ 2 := by
  have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
    ENNReal.ofNat_ne_top hf.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, one_div] at he
  have ha : ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) = eLpNorm f 2 P ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
      he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have hb := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.rpow_two, ENNReal.toReal_pow] at hb
  exact hb

private lemma integral_sq_sub_le_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, (f ω - g ω) ^ 2 ∂P ≤ 2 * ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, g ω ^ 2 ∂P := by
  have h := integral_mono (f := fun ω ↦ (f ω - g ω) ^ 2)
    (g := fun ω ↦ 2 * f ω ^ 2 + 2 * g ω ^ 2) (hf.sub hg).integrable_sq
    ((hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2))
    fun ω ↦ by nlinarith [sq_nonneg (f ω + g ω)]
  rwa [integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at h

private lemma integral_sq_add_three_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b c : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) (hc : MemLp c 2 P) :
    ∫ ω, (a ω + b ω + c ω) ^ 2 ∂P ≤
      3 * ∫ ω, a ω ^ 2 ∂P + 3 * ∫ ω, b ω ^ 2 ∂P + 3 * ∫ ω, c ω ^ 2 ∂P := by
  have ha3 : Integrable (fun ω ↦ 3 * a ω ^ 2) P := ha.integrable_sq.const_mul 3
  have hb3 : Integrable (fun ω ↦ 3 * b ω ^ 2) P := hb.integrable_sq.const_mul 3
  have hc3 : Integrable (fun ω ↦ 3 * c ω ^ 2) P := hc.integrable_sq.const_mul 3
  have hab3 : Integrable (fun ω ↦ 3 * a ω ^ 2 + 3 * b ω ^ 2) P := ha3.add hb3
  have h := integral_mono (f := fun ω ↦ (a ω + b ω + c ω) ^ 2)
    (g := fun ω ↦ (3 * a ω ^ 2 + 3 * b ω ^ 2) + 3 * c ω ^ 2)
    ((ha.add hb).add hc).integrable_sq (hab3.add hc3)
    fun ω ↦ by nlinarith [sq_nonneg (a ω - b ω), sq_nonneg (b ω - c ω), sq_nonneg (a ω - c ω)]
  rwa [integral_add hab3 hc3, integral_add ha3 hb3,
    integral_const_mul, integral_const_mul, integral_const_mul] at h

private lemma tildeA_eq_tildeA_firstTerm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (σ : ℝ → ℝ)
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeA hW n α σ X t ω = tildeA_firstTerm hW n α σ X t ω := by
  rw [tildeA_def, tildeA_firstTerm_def, N_n_1_def]
  have hfn : (fun (s : ℝ≥0) (_ : Ω) ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) =
      fun (s : ℝ≥0) (_ : Ω) ↦ if (s : ℝ) < (t : ℝ) then psi1 n α (s : ℝ) (t : ℝ) else 0 := by
    ext s _; exact psi1Kernel_def n α (t : ℝ) (s : ℝ)
  rw [hfn]; ring

lemma memLp_and_bdd_termA_sub_tildeA {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ B > 0, ∀ {n : ℕ}, 0 < n → ∀ t ≤ T,
      MemLp (termA hW n α σ (X_n n) t) 2 P ∧ MemLp (tildeA hW n α σ X t) 2 P ∧
      (eLpNorm (termA hW n α σ (X_n n) t) 2 P).toReal ≤ B ∧
      ∫ ω, (termA hW n α σ (X_n n) t ω - tildeA hW n α σ X t ω) ^ 2 ∂P ≤ B := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨M_E, hM_E_nn, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 1)
      le_rfl
  obtain ⟨C₁, hC₁_pos, h_ineq1⟩ := lema2_psi1 hα_lo hα_hi
  obtain ⟨M_A, _, hA_unif⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX (k := 1) le_rfl
  let M_σE : ℝ := |σ 0| + (L : ℝ) * M_E
  let M_tA : ℝ := M_σE * Real.sqrt C₁
  refine ⟨max M_tA (2 * M_tA ^ 2 + 2 * M_A ^ 2 + 1), by positivity, fun {n} hn t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hX_n_lp, hX_n_le⟩ := hM_E hn (hX_n hn)
  have hZ_E := isStronglyPredictable_etaLeft_comp (hX_n hn).stronglyPredictable.stronglyAdapted n
  have hσ_E := isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E
  have hσ_E_bd : ∀ s ≤ T, MemLp (fun ω ↦ σ (X_n n (etaLeft n s) ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X_n n (etaLeft n s) ω)) (2 * 1 : ℕ) P).toReal ≤ M_σE := fun s hs ↦ by
    have hsm := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hZ_E
      (hX_n_lp _ ((etaLeft_le n s).trans hs))
    refine ⟨hsm.1, hsm.2.trans ?_⟩
    have hle_e := hX_n_le (etaLeft n s) ((etaLeft_le n s).trans hs)
    have hL_nn : (0 : ℝ) ≤ L := L.coe_nonneg
    dsimp only [M_σE]; nlinarith
  have hf_int := intervalIntegrable_psi1Kernel_sq hn hα_lo t.coe_nonneg
  have hmem_raw := memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc (k := 1) le_rfl
    (measurable_psi1Kernel n α (t : ℝ)) (fun _ hs ↦ psi1Kernel_eq_zero_of_le hs) hσ_E
    (fun s hs ↦ (hσ_E_bd s (hs.2.trans ht)).1) measurable_const
    (fun s hs ↦ (hσ_E_bd s (hs.2.trans ht)).2)
    (by simpa only [mul_pow] using hf_int.mul_const (M_σE ^ 2))
  have hbd_raw := eLpNorm_kernel_itoIntegral_two_mul_le_const (t := t) hW hc (k := 1) le_rfl
    (measurable_psi1Kernel n α (t : ℝ)) (fun _ hs ↦ psi1Kernel_eq_zero_of_le hs) hσ_E
    (fun s hs ↦ (hσ_E_bd s (hs.2.trans ht)).1) (by positivity)
    (fun s hs ↦ (hσ_E_bd s (hs.2.trans ht)).2) hf_int
  have htA_eq : termA hW n α σ (X_n n) t = (n : ℝ) ^ (α + 1 / 2) • hW.itoIntegral
      (fun s ω' ↦ psi1Kernel n α (t : ℝ) (s : ℝ) * σ (X_n n (etaLeft n s) ω')) t := by
    ext ω; rw [termA_def]; rfl
  have htA_lp : MemLp (termA hW n α σ (X_n n) t) 2 P := by
    rw [htA_eq, h2_eq]; exact hmem_raw.const_smul _
  have hA_lp : MemLp (tildeA hW n α σ X t) 2 P := h2_eq ▸ (hA_unif hn ht).1
  have htA_norm : (eLpNorm (termA hW n α σ (X_n n) t) 2 P).toReal ≤ M_tA := by
    rw [htA_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), h2_eq]
    have hsqrt1 : Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) = 1 := by norm_num
    rw [hsqrt1, one_mul] at hbd_raw
    have hpsi_le : ∫ s in (0 : ℝ)..(t : ℝ), psi1Kernel n α (t : ℝ) s ^ 2 ≤
        C₁ * (n : ℝ) ^ (-(2 * α + 1)) := by
      have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), psi1Kernel n α (t : ℝ) s ^ 2 =
          ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg,
          intervalIntegral.integral_of_le t.coe_nonneg]
        refine setIntegral_congr_ae₀ measurableSet_Ioc.nullMeasurableSet ?_
        have hne : ∀ᵐ s ∂volume, s ≠ (t : ℝ) := by
          rw [ae_iff]; simpa only [not_not,
            Set.ofPred_eq_eq_singleton] using measure_singleton (t : ℝ)
        filter_upwards [hne] with s hst hs
        rw [psi1Kernel_eq_of_lt (lt_of_le_of_ne hs.2 hst)]
      rw [hcongr, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _), mul_comm]
      exact h_ineq1 n hn (t : ℝ) t.coe_nonneg
    calc (n : ℝ) ^ (α + 1 / 2) * (eLpNorm _ (2 * 1 : ℕ) P).toReal
        ≤ (n : ℝ) ^ (α + 1 / 2) * (M_σE * Real.sqrt (C₁ * (n : ℝ) ^ (-(2 * α + 1)))) :=
          mul_le_mul_of_nonneg_left (hbd_raw.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt hpsi_le) (by positivity))) (by positivity)
      _ = M_tA := by
          rw [Real.sqrt_mul hC₁_pos.le, Real.sqrt_eq_rpow ((n : ℝ) ^ (-(2 * α + 1))),
            ← Real.rpow_mul hn_pos.le]
          have hpow : (n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(2 * α + 1) * (1 / 2)) = 1 := by
            rw [← Real.rpow_add hn_pos]; ring_nf; exact Real.rpow_zero _
          calc (n : ℝ) ^ (α + 1 / 2) * (M_σE * (Real.sqrt C₁ * (n : ℝ) ^ (-(2 * α + 1) * (1 / 2))))
              = M_σE * Real.sqrt C₁ * ((n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(2 * α +
                1) * (1 / 2))) := by
                ring
            _ = M_tA := by rw [hpow, mul_one]
  have hsq_le : ∫ ω, (termA hW n α σ (X_n n) t ω - tildeA hW n α σ X t ω) ^ 2 ∂P ≤
      2 * M_tA ^ 2 + 2 * M_A ^ 2 + 1 := by
    refine (integral_sq_sub_le_two_mul htA_lp hA_lp).trans ?_
    rw [integral_sq_eq_eLpNorm_two_sq htA_lp, integral_sq_eq_eLpNorm_two_sq hA_lp]
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg htA_norm 2
    have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (h2_eq ▸ (hA_unif hn ht).2) 2
    linarith
  exact ⟨htA_lp, hA_lp, htA_norm.trans (le_max_left _ _), hsq_le.trans (le_max_right _ _)⟩

/-- **Proposition `prop45` (repaired with `kappa2True`, `main.tex:1617–1624`)**:
`ℱ^W_T`-stable convergence of the decomposed modified error vector
$(\widetilde{Y}^{n,1}_{t_i})$ toward $(\widetilde{Y}^{\infty,1}_{t_i})$. -/
theorem tendstoStably_vec_tildeY1
    {Ω ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {tildeY A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    {Y_inf : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (htildeY : ∀ {n : ℕ}, 0 < n → IsReformedErrorSolution 𝒢 P hW n α T σ σ' (X_n n) X (tildeY n))
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable 𝒢 (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True α) α T σ σ' X Y_inf)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) :
    TendstoStably
      (fun n ω ↦ WithLp.toLp 2 fun i : ι ↦ tildeY1 (tildeY (n + 1)) (A_mod (n + 1)) (ts i) ω)
      atTop (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_inf (ts i) ω)
      (Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) T) P := by
  classical
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨F_mod, hF_pred, hF_ae, hF_lp_unif⟩ :=
    exists_stronglyPredictable_mod_tildeA1_add_tildeC hW hcW hα_lo hα_hi hσ hσ'
      hX_n hX hA_pred hA_ae
  obtain ⟨_, _, hF_bd⟩ := hF_lp_unif (k := 1) le_rfl
  obtain ⟨F_inf, hFinf_pred, _, hFinf_ae, hFinf_lp_unif, _⟩ :=
    exists_stronglyPredictable_mod_limitForcing hW hcW hB hcB (kappa2True α) hα_lo hα_hi hσ hσ' hX
  obtain ⟨_, _, hFinf_bd⟩ := hFinf_lp_unif (k := 1) le_rfl
  have hY_nm_ex := fun n m (hn : 0 < n) (hm : 0 < m) ↦
    exists_isDiscreteVolterraSolution hW hcW hm hα_lo hα_hi hσ hσ' hX.stronglyPredictable
      (hF_pred hn) (fun t ht ↦ h2_eq ▸ (hF_bd hn t ht).1) (fun t ht ↦ h2_eq ▸ (hF_bd hn t ht).2)
  let Y_nm : ℕ → ℕ → ℝ≥0 → Ω → ℝ := fun n m ↦
    if h : 0 < n ∧ 0 < m then (hY_nm_ex n m h.1 h.2).choose else 0
  have hY_nm_sol : ∀ {n m : ℕ}, 0 < n → 0 < m →
      IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X (F_mod n) (Y_nm n m) := fun {n m} hn hm ↦ by
    simp only [Y_nm, dite_eq_left (⟨hn, hm⟩ : 0 < n ∧
      0 < m)]; exact (hY_nm_ex n m hn hm).choose_spec.1
  have hY_inf_ex := fun m (hm : 0 < m) ↦
    exists_isDiscreteVolterraSolution hW hcW hm hα_lo hα_hi hσ hσ' hX.stronglyPredictable
      hFinf_pred (fun t ht ↦ h2_eq ▸ (hFinf_bd t ht).1) (fun t ht ↦ h2_eq ▸ (hFinf_bd t ht).2)
  let Y_inf_m : ℕ → ℝ≥0 → Ω → ℝ := fun m ↦ if hm : 0 < m then (hY_inf_ex m hm).choose else 0
  have hY_inf_sol : ∀ {m : ℕ}, 0 < m →
      IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F_inf (Y_inf_m m) := fun {m} hm ↦ by
    simp only [Y_inf_m, dite_eq_left hm]; exact (hY_inf_ex m hm).choose_spec.1
  obtain ⟨_, _, hA_lp⟩ := memLp_tildeA_two_mul_and_le hW hcW hα_lo hα_hi hσ hX (k := 1) le_rfl
  have htildeY1_lp : ∀ n : ℕ, ∀ t ≤ T, MemLp (tildeY1 (tildeY (n + 1)) (A_mod (n + 1)) t) 2 P :=
    fun n t ht ↦ by
      rw [show tildeY1 (tildeY (n + 1)) (A_mod (n + 1)) t =
          tildeY (n + 1) t - A_mod (n + 1) t by ext ω; exact tildeY1_def _ _ _ _]
      exact ((htildeY (Nat.succ_pos n)).memLp_two t ht).sub
        ((h2_eq ▸ (hA_lp (Nat.succ_pos n) ht).1).ae_eq (hA_ae (Nat.succ_pos n) t ht).symm)
  have hunif := tendsto_unif_integral_sq_tildeY1_sub_discrete hW hcW hα_lo hα_hi hσ hσ'
    hX_n hX hA_pred hA_ae htildeY hF_pred hF_ae hY_nm_sol
  obtain ⟨C₂, _, hlim2⟩ := exists_integral_sq_limitError_sub_discrete_le hW hcW hB hcB
    (kappa2True α) hα_lo hα_hi hσ hσ' hX hY_inf hFinf_pred hFinf_ae hY_inf_sol
  refine tendstoStably_of_L2_approx
    (X_m := fun n m ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_nm (n + 1) m (ts i) ω)
    (Y_m := fun m ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_inf_m m (ts i) ω)
    (Filtration.natural W _ |>.le T)
    (fun n ↦ (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦
        (htildeY1_lp n (ts i) (hts i)).aestronglyMeasurable.aemeasurable))
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦
        (hY_inf.toGeneral.memLp_two (ts i) (hts i)).aestronglyMeasurable.aemeasurable))
    (fun {m} hm ↦ tendstoStably_vec_discrete_fixed_m (Y_nm := fun n ↦ Y_nm n m)
      (Y_inf_m := Y_inf_m m) hW hcW hB hcB hInd hα_lo hα_hi T X₀ hσ hσ'
      hβ0 hβ1 hσ'_hol hX_n hX hA_pred hA_ae hF_ae hFinf_ae hm
      (fun {n} hn t ht ↦ by
        simp only [Y_nm, dite_eq_left (⟨hn, hm⟩ : 0 < n ∧ 0 < m)]
        exact (hY_nm_ex n m hn hm).choose_spec.2 t ht)
      (fun t ht ↦ by simp only [Y_inf_m,
        dite_eq_left hm]; exact (hY_inf_ex m hm).choose_spec.2 t ht)
      (fun t ht ↦ ((hY_inf_sol hm).memLp_two t ht).aestronglyMeasurable.aemeasurable) hts)
    (fun {m} hm n i ↦ (htildeY1_lp n (ts i) (hts i)).sub
      ((hY_nm_sol (Nat.succ_pos n) hm).memLp_two (ts i) (hts i)))
    (fun {m} hm i ↦ ((hY_inf_sol hm).memLp_two (ts i) (hts i)).sub
      (hY_inf.toGeneral.memLp_two (ts i) (hts i)))
    (fun ε hε ↦ by
      obtain ⟨M, hM⟩ := hunif ε hε
      exact ⟨M, fun {m} hm _ n i ↦ hM hm (Nat.succ_pos n) (ts i) (hts i)⟩)
    (fun i ↦ by
      have hpow : Tendsto (fun m : ℕ ↦ C₂ * (m : ℝ) ^ (-(2 * α + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α + 1)).comp
            tendsto_natCast_atTop_atTop).const_mul C₂
      refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hpow
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [show (fun ω ↦ (Y_inf_m m (ts i) ω - Y_inf (ts i) ω) ^ 2) =
        fun ω ↦ (Y_inf (ts i) ω - Y_inf_m m (ts i) ω) ^ 2 by ext ω; ring]
      exact hlim2 hm (ts i) (hts i))

/-- **Proposition `prop45` in distribution (repaired with `kappa2True`, `main.tex:1617–1624`)**. -/
theorem tendstoInDistribution_vec_tildeY1
    {Ω ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {tildeY A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    {Y_inf : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (htildeY : ∀ {n : ℕ}, 0 < n → IsReformedErrorSolution 𝒢 P hW n α T σ σ' (X_n n) X (tildeY n))
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable 𝒢 (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True α) α T σ σ' X Y_inf)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) :
    TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 fun i : ι ↦ tildeY1 (tildeY (n + 1)) (A_mod (n + 1)) (ts i) ω)
      atTop (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_inf (ts i) ω) (fun _ ↦ P) P :=
  (tendstoStably_vec_tildeY1 hW hcW hB hcB hInd hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol
    hX_n hX htildeY hA_pred hA_ae hY_inf hts).tendstoInDistribution

private lemma exists_tildeY_A_mod_and_err_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X) :
    ∃ tildeY A_mod : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ {n : ℕ}, 0 < n → IsReformedErrorSolution 𝒢 P hW n α T σ σ' (X_n n) X (tildeY n)) ∧
      (∀ {n : ℕ}, 0 < n → IsStronglyPredictable 𝒢 (A_mod n)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s) ∧
      (∀ {n : ℕ}, 0 < n → ∀ t ≤ T,
        MemLp (errorRemY1 hW n α σ (X_n n) X t) 2 P ∧
        MemLp (tildeY1 (tildeY n) (A_mod n) t) 2 P) ∧
      (∀ {n : ℕ}, 0 < n → BddAbove (Set.range fun t : Set.Iic T ↦
        ∫ ω, (tildeY1 (tildeY n) (A_mod n) t.1 ω -
          errorRemY1 hW n α σ (X_n n) X t.1 ω) ^ 2 ∂P)) ∧
      Tendsto (fun n : ℕ ↦ ⨆ t : Set.Iic T,
          ∫ ω, (tildeY1 (tildeY n) (A_mod n) t.1 ω -
            errorRemY1 hW n α σ (X_n n) X t.1 ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  classical
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have htY_ex := fun n (hn : 0 < n) ↦
    exists_isReformedErrorSolution hW hcW hn hα_lo hα_hi hσ hσ' (hX_n hn) hX
  have hA_ex := fun n (hn : 0 < n) ↦
    exists_stronglyPredictable_mod_tildeA hW hcW hn hα_lo hα_hi hσ hX
  let tildeY : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ if hn : 0 < n then (htY_ex n hn).choose else 0
  let A_mod : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ if hn : 0 < n then (hA_ex n hn).choose else 0
  have htildeY : ∀ {n : ℕ}, 0 < n →
    IsReformedErrorSolution 𝒢 P hW n α T σ σ' (X_n n) X (tildeY n) :=
    fun {n} hn ↦ by simp only [tildeY, dite_eq_left hn]; exact (htY_ex n hn).choose_spec.1
  have hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable 𝒢 (A_mod n) :=
    fun {n} hn ↦ by simp only [A_mod, dite_eq_left hn]; exact (hA_ex n hn).choose_spec.1
  have hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ T, A_mod n s =ᵐ[P] tildeA hW n α σ X s :=
    fun {n} hn ↦ by simp only [A_mod, dite_eq_left hn]; exact (hA_ex n hn).choose_spec.2.1
  obtain ⟨B_A, _, hbd_A⟩ := memLp_and_bdd_termA_sub_tildeA hW hcW hα_lo hα_hi hσ hX_n hX
  obtain ⟨M_N, _, hN_unif⟩ :=
    eLpNorm_normalizedError_two_mul_le hW hcW hα_lo hα_hi X₀ hσ (T := T) (k := 1) le_rfl
  obtain ⟨C_tY1, _, htY1_bd⟩ := integral_sq_tildeY1_le_unif hW hcW hα_lo hα_hi (T := T) X₀ hσ hσ'
  have hnorm_lp : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, MemLp (normalizedError n α (X_n n) X t) 2 P :=
    fun {n} hn t ht ↦ by
      rw [show normalizedError n α (X_n n) X t =
          (n : ℝ) ^ (α + 1 / 2) • (X_n n t - X t) by ext ω; exact normalizedError_def _ _ _ _ _ _]
      exact ((hX_n hn).memLp_two t ht |>.sub (hX.memLp_two t ht)).const_smul _
  have hmem : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T,
      MemLp (errorRemY1 hW n α σ (X_n n) X t) 2 P ∧ MemLp (tildeY1 (tildeY n) (A_mod n) t) 2 P :=
    fun {n} hn t ht ↦ by
      have hrem_ae : (fun ω ↦ normalizedError n α (X_n n) X t ω - termA hW n α σ (X_n n) t ω) =ᵐ[P]
          errorRemY1 hW n α σ (X_n n) X t := by
        filter_upwards [normalizedError_eq_termA_add_errorRemY1_ae hW hcW hn hα_lo hα_hi hσ
          (hX_n hn) hX ht] with ω hω; linarith
      refine ⟨((hnorm_lp hn t ht).sub (hbd_A hn t ht).1).ae_eq hrem_ae, ?_⟩
      rw [show tildeY1 (tildeY n) (A_mod n) t = tildeY n t - A_mod n t by
        ext ω; exact tildeY1_def _ _ _ _]
      exact ((htildeY hn).memLp_two t ht).sub ((hbd_A hn t ht).2.1.ae_eq (hA_ae hn t ht).symm)
  refine ⟨tildeY, A_mod, htildeY, hA_pred, hA_ae, hmem, fun {n} hn ↦ ?_,
    tendsto_sup_integral_sq_tildeY1_sub_errorRemY1 hW hcW hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol
      hX_n hX htildeY hA_ae⟩
  refine ⟨2 * C_tY1 + 4 * M_N ^ 2 + 4 * B_A ^ 2, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 := htY1_bd hn (hX_n hn) hX (htildeY hn) (hA_ae hn) t.1 t.2
  have hrem_ae : errorRemY1 hW n α σ (X_n n) X t.1 =ᵐ[P]
      fun ω ↦ normalizedError n α (X_n n) X t.1 ω - termA hW n α σ (X_n n) t.1 ω := by
    filter_upwards [normalizedError_eq_termA_add_errorRemY1_ae hW hcW hn hα_lo hα_hi hσ
      (hX_n hn) hX t.2] with ω hω; linarith
  have hN_sq : ∫ ω, normalizedError n α (X_n n) X t.1 ω ^ 2 ∂P ≤ M_N ^ 2 := by
    rw [integral_sq_eq_eLpNorm_two_sq (hnorm_lp hn t.1 t.2)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (h2_eq ▸ hN_unif hn (hX_n hn) hX t.1 t.2) 2
  have htA_sq : ∫ ω, termA hW n α σ (X_n n) t.1 ω ^ 2 ∂P ≤ B_A ^ 2 := by
    rw [integral_sq_eq_eLpNorm_two_sq (hbd_A hn t.1 t.2).1]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hbd_A hn t.1 t.2).2.2.1 2
  have hrem_sq : ∫ ω, errorRemY1 hW n α σ (X_n n) X t.1 ω ^ 2 ∂P ≤ 2 * M_N ^ 2 + 2 * B_A ^ 2 := by
    rw [integral_congr_ae (hrem_ae.mono fun ω hω ↦ by rw [hω])]
    linarith [integral_sq_sub_le_two_mul (hnorm_lp hn t.1 t.2) (hbd_A hn t.1 t.2).1]
  linarith [integral_sq_sub_le_two_mul (hmem hn t.1 t.2).2 (hmem hn t.1 t.2).1]

/-- **Theorem `mainthm` (ii) (repaired with `kappa2True`, `main.tex:169–190`)**:
`ℱ^W_T`-stable convergence of the remainder error vector $(Y^{n,1}_{t_i})$ toward the solution
$(\widetilde{Y}^{\infty,1}_{t_i})$ of the limiting stochastic Volterra equation. -/
theorem tendstoStably_vec_errorRemY1
    {Ω ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X Y_inf : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True α) α T σ σ' X Y_inf)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) :
    TendstoStably
      (fun n ω ↦ WithLp.toLp 2 fun i : ι ↦ errorRemY1 hW n α σ (X_n n) X (ts i) ω)
      atTop (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_inf (ts i) ω)
      (Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) T) P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨tildeY, A_mod, htildeY, hA_pred, hA_ae, hmem, hbdd, hsup⟩ :=
    exists_tildeY_A_mod_and_err_L2 hW hcW hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX
  have hst_tY1 := tendstoStably_vec_tildeY1 hW hcW hB hcB hInd hα_lo hα_hi T X₀ hσ hσ'
    hβ0 hβ1 hσ'_hol hX_n hX htildeY hA_pred hA_ae hY_inf hts
  have hrem_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ errorRemY1 hW n α σ (X_n n) X (ts i) ω) P :=
    fun n ↦ ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ by
      simp_rw [errorRemY1_def]
      exact measurable_const.mul (measurable_itoIntegral_always hW _ (ts i)))).aemeasurable
  have hst_shift := tendstoStably_of_L2_sub_tendsto hst_tY1 (fun n ↦ hrem_meas (n + 1))
    (.of_forall fun n i ↦ (hmem (Nat.succ_pos n) (ts i) (hts i)).1.sub
      (hmem (Nat.succ_pos n) (ts i) (hts i)).2)
    (fun i ↦ by
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (hsup.comp (tendsto_add_atTop_nat 1))
      rw [show (fun ω ↦ (errorRemY1 hW (n + 1) α σ (X_n (n + 1)) X (ts i) ω -
          tildeY1 (tildeY (n + 1)) (A_mod (n + 1)) (ts i) ω) ^ 2) =
        fun ω ↦ (tildeY1 (tildeY (n + 1)) (A_mod (n + 1)) (ts i) ω -
          errorRemY1 hW (n + 1) α σ (X_n (n + 1)) X (ts i) ω) ^ 2 by ext ω; ring]
      exact le_ciSup (hbdd (Nat.succ_pos n)) ⟨ts i, hts i⟩)
  rw [tendstoStably_iff_forall_cond_charFun] at hst_shift ⊢
  obtain ⟨hm, _, hY_m, hcf⟩ := hst_shift
  exact ⟨hm, hrem_meas, hY_m, fun F hF hFP u ↦ (tendsto_add_atTop_iff_nat 1).mp (hcf F hF hFP u)⟩

/-- **Theorem `mainthm` (ii) in distribution (repaired with `kappa2True`, `main.tex:169–190`)** on a
common filtered space `(Ω, 𝒢, P)` carrying independent Brownian motions `W` and `B`. -/
theorem tendstoInDistribution_vec_errorRemY1
    {Ω ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X Y_inf : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True α) α T σ σ' X Y_inf)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) :
    TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 fun i : ι ↦ errorRemY1 hW n α σ (X_n n) X (ts i) ω)
      atTop (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ Y_inf (ts i) ω) (fun _ ↦ P) P :=
  (tendstoStably_vec_errorRemY1 hW hcW hB hcB hInd hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol
    hX_n hX hY_inf hts).tendstoInDistribution

lemma termA_sub_tildeA_L2_hyp
    {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) {t : ι → ℝ≥0} (ht_le : ∀ i, t i ≤ T) :
    (∀ n, AEMeasurable
      (fun ω ↦ WithLp.toLp 2 fun i ↦ termA hW n α σ (X_n n) (etaGridNN n (t i)) ω) P) ∧
    (∀ᶠ n in atTop, ∀ i : ι, MemLp (fun ω ↦
      termA hW n α σ (X_n n) (etaGridNN n (t i)) ω -
        tildeA_firstTerm hW n α σ X (etaGridNN n (t i)) ω) 2 P) ∧
    (∀ i : ι, Tendsto (fun n ↦ ∫ ω,
      (termA hW n α σ (X_n n) (etaGridNN n (t i)) ω -
        tildeA_firstTerm hW n α σ X (etaGridNN n (t i)) ω) ^ 2 ∂P) atTop (𝓝 0)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨B_A, _, hbd_A⟩ := memLp_and_bdd_termA_sub_tildeA hW hc hα_lo hα_hi hσ hX_n hX
  have hsup := tendsto_sup_integral_sq_termA_sub_tildeA hW hc hα_lo hα_hi hσ hX_n hX
  refine ⟨fun n ↦ ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ by
        simp_rw [termA_def]
        exact measurable_const.mul (measurable_itoIntegral_always hW _ _))).aemeasurable,
    eventually_atTop.mpr ⟨1, fun n hn i ↦ by
      have hle : etaGridNN n (t i) ≤ T := (etaGridNN_le hn (t i)).trans (ht_le i)
      have hsub := (hbd_A hn _ hle).1.sub (hbd_A hn _ hle).2.1
      convert hsub using 1; ext ω; simp only [Pi.sub_apply, tildeA_eq_tildeA_firstTerm]⟩,
    fun i ↦ by
      refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hsup
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hle : etaGridNN n (t i) ≤ T := (etaGridNN_le hn (t i)).trans (ht_le i)
      have hbdd : BddAbove (Set.range fun s : Set.Iic T ↦
          ∫ ω, (termA hW n α σ (X_n n) s.1 ω - tildeA hW n α σ X s.1 ω) ^ 2 ∂P) :=
        ⟨B_A, by rintro _ ⟨s, rfl⟩; exact (hbd_A hn s.1 s.2).2.2.2⟩
      simpa only [← tildeA_eq_tildeA_firstTerm] using le_ciSup hbdd ⟨etaGridNN n (t i), hle⟩⟩

/-- **Theorem `mainthm` (i) (`ℱ^W_T`-stable kernel convergence, repaired for `t_i ∈ (0, T]`,
`main.tex:162–167`)**: joint stable convergence of $(A^n_{\eta_n(t_i)})$ toward the conditional
Gaussian kernel with independent marginals $\mathcal{N}(0, \kappa_1(\alpha)^2 \sigma(X_{t_i})^2)$.
-/
theorem tendstoStablyKernel_vec_termA_etaGrid
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ι → ℝ≥0} (ht_pos : ∀ i, 0 < t i) (ht_le : ∀ i, t i ≤ T) :
    ∃ X_nat : ℝ≥0 → Ω → ℝ,
      IsVolterraSolution
        (Filtration.natural W
          (fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable))
        P
        (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
          (fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable))
        α T X₀ σ X_nat ∧
      (∀ s ≤ T, X s =ᵐ[P] X_nat s) ∧
      TendstoStablyKernel
        (fun n ω ↦ WithLp.toLp 2 fun i ↦ termA hW n α σ (X_n n) (etaGridNN n (t i)) ω)
        atTop
        (fun ω ↦ (multivariateGaussian 0
          ((kappa1Sq α) • Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0)).map
          (fun z ↦ WithLp.toLp 2 fun i ↦ σ (X_nat (t i) ω) * z.ofLp i))
        (Filtration.natural W
          (fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable) T) P := by
  obtain ⟨X_nat, hX_nat, hae, hst⟩ :=
    tendstoStablyKernel_vec_tildeA_etaGrid hW hc hα_lo hα_hi T X₀ hσ hX ht_pos ht_le
  obtain ⟨hm, hlp, hlim⟩ := termA_sub_tildeA_L2_hyp hW hc hα_lo hα_hi hσ hX_n hX ht_le
  exact ⟨X_nat, hX_nat, hae, tendstoStablyKernel_of_L2_sub_tendsto hst hm hlp hlim⟩

/-- **Theorem `mainthm` (i) in distribution (repaired for `t_i ∈ (0, T]`, `main.tex:162–167`)**:
joint convergence in distribution of $(A^n_{\eta_n(t_i)})$ toward
$(\kappa_1(\alpha) \sigma(X_{t_i}) Z_i)$ with $(Z_i)$ standard Gaussian independent of $W$. -/
theorem tendstoInDistribution_vec_termA_etaGrid
    {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ι → ℝ≥0} (ht_pos : ∀ i, 0 < t i) (ht_le : ∀ i, t i ≤ T)
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ι → Ω' → ℝ}
    (hZ : HasLaw (fun ω' ↦ WithLp.toLp 2 fun i ↦ Z i ω')
      (multivariateGaussian 0 (Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0)) P') :
    TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 fun i ↦ termA hW n α σ (X_n n) (etaGridNN n (t i)) ω)
      atTop
      (fun p : Ω × Ω' ↦ WithLp.toLp 2 fun i ↦ kappa1 α * σ (X (t i) p.1) * Z i p.2)
      (fun _ ↦ P) (P.prod P') := by
  obtain ⟨hm, hlp, hlim⟩ := termA_sub_tildeA_L2_hyp hW hc hα_lo hα_hi hσ hX_n hX ht_le
  exact tendstoInDistribution_of_L2_sub_tendsto
    (tendstoInDistribution_vec_tildeA_etaGrid hW hc hα_lo hα_hi T X₀ hσ hX ht_pos ht_le hZ)
    hm hlp hlim

/-- Uniform $L^2$ grid-continuity of `errorRemY1` at any $t \in [0, T]$ (helper for Corollary `cor`
combining Parts (i) and (ii) of Theorem `mainthm`). -/
theorem tendsto_integral_sq_errorRemY1_etaGrid_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (errorRemY1 hW n α σ (X_n n) X (etaGridNN n t) ω -
        errorRemY1 hW n α σ (X_n n) X t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨tildeY, A_mod, htildeY, hA_pred, hA_ae, hmem, hbdd, hsup⟩ :=
    exists_tildeY_A_mod_and_err_L2 hW hc hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX
  obtain ⟨C_A1, hC_A1_pos, hA1_hol⟩ :=
    integral_sq_tildeA1_sub_le hW hc hα_lo hα_hi hσ hσ' hX hA_pred hA_ae
  obtain ⟨C_C, hC_C_pos, hC_hol⟩ := integral_sq_tildeC_sub_le hW hc hα_lo hα_hi (T := T) X₀ hσ hσ'
  obtain ⟨C_Y1, hC_Y1_pos, hY1_unif⟩ :=
    integral_sq_tildeY1_le_unif hW hc hα_lo hα_hi (T := T) X₀ hσ hσ'
  obtain ⟨C_V, hC_V_pos, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  obtain ⟨M_A, _, hA_unif⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX (k := 1) le_rfl
  obtain ⟨_, _, hA1_unif⟩ :=
    memLp_tildeA1_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX hA_pred hA_ae (k := 1) le_rfl
  obtain ⟨_, _, hC_unif⟩ := memLp_tildeC_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX (k := 1) le_rfl
  let C_hol : ℝ := 3 * C_A1 + 3 * C_C + 3 * ((L : ℝ) * Real.sqrt C_Y1) ^ 2 * C_V
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      6 * (⨆ s : Set.Iic T, ∫ ω, (tildeY1 (tildeY n) (A_mod n) s.1 ω -
        errorRemY1 hW n α σ (X_n n) X s.1 ω) ^ 2 ∂P) +
      3 * C_hol * (n : ℝ) ^ (-(2 * α + 1))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ 3 * C_hol * (n : ℝ) ^ (-(2 * α + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α + 1)).comp
          tendsto_natCast_atTop_atTop).const_mul (3 * C_hol)
    simpa only [mul_zero, add_zero] using (hsup.const_mul 6).add hpow
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop 1] with n hn
  let s_n : ℝ≥0 := etaGridNN n t
  have hs_le_t : s_n ≤ t := etaGridNN_le hn t
  have hs_le_T : s_n ≤ T := hs_le_t.trans ht
  have h1 := (hmem hn s_n hs_le_T).1.sub (hmem hn s_n hs_le_T).2
  have h2 := (hmem hn s_n hs_le_T).2.sub (hmem hn t ht).2
  have h3 := (hmem hn t ht).2.sub (hmem hn t ht).1
  have hsplit := integral_sq_add_three_le h1 h2 h3
  simp only [Pi.sub_apply] at hsplit
  rw [show (fun ω ↦ ((errorRemY1 hW n α σ (X_n n) X s_n ω - tildeY1 (tildeY n) (A_mod n) s_n ω) +
        (tildeY1 (tildeY n) (A_mod n) s_n ω - tildeY1 (tildeY n) (A_mod n) t ω) +
        (tildeY1 (tildeY n) (A_mod n) t ω - errorRemY1 hW n α σ (X_n n) X t ω)) ^ 2) =
      fun ω ↦ (errorRemY1 hW n α σ (X_n n) X s_n ω - errorRemY1 hW n α σ (X_n n) X t ω) ^ 2 by
        ext ω; ring,
    show (fun ω ↦ (errorRemY1 hW n α σ (X_n n) X s_n ω - tildeY1 (tildeY n) (A_mod n) s_n ω) ^ 2) =
      fun ω ↦ (tildeY1 (tildeY n) (A_mod n) s_n ω - errorRemY1 hW n α σ (X_n n) X s_n ω) ^ 2 by
        ext ω; ring] at hsplit
  have hdt : |(s_n : ℝ) - (t : ℝ)| ≤ (n : ℝ)⁻¹ := by
    rw [abs_sub_comm, etaGridNN_coe, abs_of_nonneg (sub_nonneg.mpr (etaGrid_le hn t.coe_nonneg))]
    exact self_sub_etaGrid_le_inv hn (t : ℝ)
  have hdt_pow : |(s_n : ℝ) - (t : ℝ)| ^ (2 * α + 1) ≤ (n : ℝ) ^ (-(2 * α + 1)) :=
    (Real.rpow_le_rpow (abs_nonneg _) hdt (by linarith)).trans_eq
      (by rw [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)])
  have hY1_gen := isGeneralVolterraSolution_tildeY1 hW hc hα_lo hσ hσ' hX.stronglyPredictable
    (htildeY hn) (hA_pred hn) (hA_ae hn)
    (fun s hs ↦ (h2_eq ▸ (hA_unif hn hs).1).ae_eq (hA_ae hn s hs).symm)
    ⟨M_A, fun s hs ↦ by rw [eLpNorm_congr_ae (hA_ae hn s hs), h2_eq]; exact (hA_unif hn hs).2⟩
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * tildeY1 (tildeY n) (A_mod n) s ω
  have hG_pred : IsStronglyPredictable ℱ G :=
    ((continuous_of_holder hβ0 hσ'_hol).measurable.comp
      hX.stronglyPredictable.measurable).stronglyMeasurable.mul hY1_gen.stronglyPredictable
  have hG_lp : ∀ s ≤ T, MemLp (G s) (2 * 1 : ℕ) P := fun s hs ↦ by
    rw [← h2_eq]
    refine (((hmem hn s hs).2).abs.const_mul (L : ℝ)).mono'
      ((hG_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' _)) (abs_nonneg _))
  have hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * Real.sqrt C_Y1 :=
    fun s hs ↦ by
      have hY1_lp := (hmem hn s hs).2
      have hY1_e : (eLpNorm (tildeY1 (tildeY n) (A_mod n) s) 2 P).toReal ≤ Real.sqrt C_Y1 :=
        (Real.le_sqrt ENNReal.toReal_nonneg hC_Y1_pos.le).mpr
          ((integral_sq_eq_eLpNorm_two_sq hY1_lp).symm.le.trans
            (hY1_unif hn (hX_n hn) hX (htildeY hn) (hA_ae hn) s hs))
      have hle_e : eLpNorm (G s) 2 P ≤
          ENNReal.ofReal (L : ℝ) * eLpNorm (tildeY1 (tildeY n) (A_mod n) s) 2 P :=
        calc eLpNorm (G s) 2 P
            ≤ eLpNorm ((L : ℝ) • fun ω ↦ tildeY1 (tildeY n) (A_mod n) s ω) 2 P :=
              eLpNorm_mono (hG_lp s hs).aestronglyMeasurable fun ω ↦ by
                simp only [G, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg L.coe_nonneg]
                exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' _))
                  (abs_nonneg _)
          _ = ENNReal.ofReal (L : ℝ) * eLpNorm (tildeY1 (tildeY n) (A_mod n) s) 2 P := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal L.coe_nonneg]
      rw [← h2_eq]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY1_lp.eLpNorm_ne_top)
        hle_e).trans (by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal L.coe_nonneg]
          exact mul_le_mul_of_nonneg_left hY1_e L.coe_nonneg)
  have hI_lp : ∀ r ≤ T,
      MemLp (hW.itoIntegral (fun u ω' ↦ volterraKernel α (r : ℝ) (u : ℝ) * G u ω') r) 2 P :=
    fun r hr ↦ hW.memLp_itoIntegral hc
      (brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (r : ℝ))
        (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred (k := 1) le_rfl
        (fun s hs ↦ hG_lp s (hs.2.trans hr)) (fun s hs ↦ hG_le s (hs.2.trans hr))
        (intervalIntegrable_volterraKernel_sq hα_lo r.coe_nonneg)) r
  have hI_hol : ∫ ω,
    (hW.itoIntegral (fun u ω' ↦ volterraKernel α (s_n : ℝ) (u : ℝ) * G u ω') s_n ω -
      hW.itoIntegral (fun u ω' ↦ volterraKernel α (t : ℝ) (u : ℝ) * G u ω') t ω) ^ 2 ∂P ≤
      ((L : ℝ) * Real.sqrt C_Y1) ^ 2 * C_V * |(s_n : ℝ) - (t : ℝ)| ^ (2 * α + 1) := by
    have hbd := hker_V (k := 1) le_rfl hs_le_t hG_pred (fun s hs ↦ hG_lp s (hs.2.trans ht))
      (by positivity) (fun s hs ↦ hG_le s (hs.2.trans ht))
    have hsqrt1 : Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) = 1 := by norm_num
    rw [hsqrt1, one_mul, ← h2_eq] at hbd
    have hswap : ∫ ω,
        (hW.itoIntegral (fun u ω' ↦ volterraKernel α (s_n : ℝ) (u : ℝ) * G u ω') s_n ω -
          hW.itoIntegral (fun u ω' ↦ volterraKernel α (t : ℝ) (u : ℝ) * G u ω') t ω) ^ 2 ∂P =
      ∫ ω, ((hW.itoIntegral (fun u ω' ↦ volterraKernel α (t : ℝ) (u : ℝ) * G u ω') t -
        hW.itoIntegral (fun u ω' ↦ volterraKernel α (s_n : ℝ) (u : ℝ) * G u ω') s_n) ω) ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)
    rw [hswap, integral_sq_eq_eLpNorm_two_sq ((hI_lp t ht).sub (hI_lp s_n hs_le_T))]
    have hpow2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hbd 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hC_V_pos.le,
      ← Real.rpow_natCast (((t : ℝ) - (s_n : ℝ)) ^ (α + 1 / 2)) 2,
      ← Real.rpow_mul (sub_nonneg.mpr (by exact_mod_cast hs_le_t)),
      show (α + 1 / 2) * (2 : ℕ) = 2 * α + 1 by push_cast; ring,
      ← abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hs_le_t : (s_n : ℝ) ≤ (t : ℝ))),
      abs_sub_comm] at hpow2
    exact hpow2
  have hY1_inc : ∫ ω, (tildeY1 (tildeY n) (A_mod n) s_n ω -
    tildeY1 (tildeY n) (A_mod n) t ω) ^ 2 ∂P ≤
      C_hol * (n : ℝ) ^ (-(2 * α + 1)) := by
    have hY1_eq : (fun ω ↦ (tildeY1 (tildeY n) (A_mod n) s_n ω -
          tildeY1 (tildeY n) (A_mod n) t ω) ^ 2) =ᵐ[P]
        fun ω ↦ ((tildeA1 hW α σ' X (A_mod n) s_n ω - tildeA1 hW α σ' X (A_mod n) t ω) +
          (tildeC hW n α σ' (X_n n) X s_n ω - tildeC hW n α σ' (X_n n) X t ω) +
          (hW.itoIntegral (fun u ω' ↦ volterraKernel α (s_n : ℝ) (u : ℝ) * G u ω') s_n ω -
           hW.itoIntegral (fun u ω' ↦ volterraKernel α (t : ℝ) (u : ℝ) * G u ω') t ω)) ^ 2 := by
      filter_upwards [hY1_gen.eq_ae s_n hs_le_T, hY1_gen.eq_ae t ht] with ω h1' h2'
      rw [h1', h2']; ring
    rw [integral_congr_ae hY1_eq]
    have h3s := integral_sq_add_three_le
      ((h2_eq ▸ (hA1_unif hn s_n hs_le_T).1).sub (h2_eq ▸ (hA1_unif hn t ht).1))
      ((h2_eq ▸ (hC_unif hn (hX_n hn) hs_le_T).1).sub (h2_eq ▸ (hC_unif hn (hX_n hn) ht).1))
      ((hI_lp s_n hs_le_T).sub (hI_lp t ht))
    simp only [Pi.sub_apply] at h3s
    have h1' := hA1_hol hn hs_le_T ht
    have h2' := hC_hol hn (hX_n hn) hX.stronglyPredictable hs_le_T ht
    calc _ ≤ C_hol * |(s_n : ℝ) - (t : ℝ)| ^ (2 * α + 1) := by dsimp only [C_hol]; linarith
      _ ≤ C_hol * (n : ℝ) ^ (-(2 * α + 1)) := mul_le_mul_of_nonneg_left hdt_pow (by positivity)
  have hs1 := le_ciSup (hbdd hn) ⟨s_n, hs_le_T⟩
  have hs2 := le_ciSup (hbdd hn) ⟨t, ht⟩
  linarith

end MainTheorems

/-! ### 4. Product-Space Lifting for Theorem `mainthm` (ii) -/

section ProductSpace

/-- Product filtration `(ℱ t).prod (ℱ' t)` on `Ω × Ω'`. -/
def prodFiltration {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    (ℱ : Filtration ℝ≥0 mΩ) (ℱ' : Filtration ℝ≥0 mΩ') : Filtration ℝ≥0 (mΩ.prod mΩ') where
  seq t := (ℱ t).prod (ℱ' t)
  mono' _ _ hst := MeasurableSpace.prod_mono (ℱ.mono hst) (ℱ'.mono hst)
  le' t := MeasurableSpace.prod_mono (ℱ.le t) (ℱ'.le t)

lemma isFilteredPreBrownianReal_prod_snd {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsFilteredPreBrownianReal ℱ' B P') :
    IsFilteredPreBrownianReal (prodFiltration ℱ ℱ') (fun t (p : Ω × Ω') ↦ B t p.2)
      (P.prod P') := by
  have hBl := hB.prod_left mΩ P
  exact Adapted.isFilteredPreBrownianReal
    (fun t ↦ (hB.adapted t).comp (@measurable_snd Ω Ω' (ℱ t) (ℱ' t)))
    hBl.eval_zero_ae_eq_zero (fun _ _ hst ↦ hBl.hasLaw_sub_of_le hst)
    (fun s _ hst ↦ indep_of_indep_of_le_right (hBl.indep_sub hst)
      (MeasurableSpace.prod_mono (ℱ.le s) le_rfl))

lemma isFilteredPreBrownianReal_prod_fst {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredPreBrownianReal (prodFiltration ℱ ℱ') (fun t (p : Ω × Ω') ↦ W t p.1)
      (P.prod P') := by
  refine Adapted.isFilteredPreBrownianReal
    (fun t ↦ (hW.adapted t).comp (@measurable_fst Ω Ω' (ℱ t) (ℱ' t)))
    (measurePreserving_fst.quasiMeasurePreserving.ae hW.eval_zero_ae_eq_zero)
    (fun _ _ hst ↦ (hW.hasLaw_sub_of_le hst).fun_comp measurePreserving_fst.hasLaw)
    fun s t hst ↦ ?_
  have hm : MeasurableSpace.comap (W t - W s) inferInstance ≤ mΩ :=
    (((hW.adapted t).mono (ℱ.le t) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl)).comap_le
  have hind_sw := Filtration.indep_comap_snd_productInit (ℱ := ℱ) P' hm (hW.indep_sub hst)
  rw [Indep_iff] at hind_sw ⊢
  intro A B hA hB
  obtain ⟨U, hU, rfl⟩ := hA
  have hA' : MeasurableSet[(MeasurableSpace.comap (W t - W s) inferInstance).comap
        (Prod.snd : Ω' × Ω → Ω)]
      ((Prod.snd : Ω' × Ω → Ω) ⁻¹' ((W t - W s) ⁻¹' U)) :=
    ⟨(W t - W s) ⁻¹' U, ⟨U, hU, rfl⟩, rfl⟩
  have hB' : MeasurableSet[mΩ'.prod (ℱ s)] (Prod.swap ⁻¹' B) :=
    MeasurableSpace.prod_mono (ℱ'.le s) le_rfl _
      (((@measurable_snd Ω' Ω (ℱ' s) (ℱ s)).prodMk (@measurable_fst Ω' Ω (ℱ' s) (ℱ s))) hB)
  have hA_eq : ((fun p : Ω × Ω' ↦ W t p.1) - fun p : Ω × Ω' ↦ W s p.1) ⁻¹' U =
      Prod.swap ⁻¹' ((Prod.snd : Ω' × Ω → Ω) ⁻¹' ((W t - W s) ⁻¹' U)) := by ext ⟨a, b⟩; rfl
  have hB_eq : B = Prod.swap ⁻¹' (Prod.swap ⁻¹' B) := by ext ⟨a, b⟩; rfl
  have hsw_meas : ∀ S : Set (Ω' × Ω), MeasurableSet[mΩ'.prod mΩ] S →
      (P.prod P') (Prod.swap ⁻¹' S) = (P'.prod P) S := fun S hS ↦
    Measure.measurePreserving_swap.measure_preimage hS.nullMeasurableSet
  have hA'_m : MeasurableSet[mΩ'.prod mΩ] ((Prod.snd : Ω' × Ω → Ω) ⁻¹' ((W t - W s) ⁻¹' U)) :=
    measurable_snd (hm _ ⟨U, hU, rfl⟩)
  have hB'_m : MeasurableSet[mΩ'.prod mΩ] (Prod.swap ⁻¹' B) :=
    MeasurableSpace.prod_mono le_rfl (ℱ.le s) _ hB'
  rw [hA_eq, hB_eq, ← Set.preimage_inter, hsw_meas _ (hA'_m.inter hB'_m),
    hsw_meas _ hA'_m, hsw_meas _ hB'_m]
  exact hind_sw _ _ hA' hB'

lemma measurable_prodMap_fst_predictable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} (ℱ : Filtration ℝ≥0 mΩ) (ℱ' : Filtration ℝ≥0 mΩ') :
    Measurable[(prodFiltration ℱ ℱ').predictable, ℱ.predictable]
      (Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.fst : Ω × Ω' → Ω)) := by
  change @Measurable (ℝ≥0 × (Ω × Ω')) (ℝ≥0 × Ω) (prodFiltration ℱ ℱ').predictable
    (MeasurableSpace.generateFrom _) (Prod.map id Prod.fst)
  refine @measurable_generateFrom (ℝ≥0 × (Ω × Ω')) (ℝ≥0 × Ω)
    (prodFiltration ℱ ℱ').predictable _ (Prod.map id Prod.fst) ?_
  rintro _ (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · rw [show Prod.map id (Prod.fst : Ω × Ω' → Ω) ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A) =
      {(⊥ : ℝ≥0)} ×ˢ (Prod.fst ⁻¹' A) by ext ⟨t, p⟩; simp [Prod.map]]
    exact measurableSet_predictable_singleton_bot_prod (𝓕 := prodFiltration ℱ ℱ')
      ((@measurable_fst Ω Ω' (ℱ ⊥) (ℱ' ⊥)) hA)
  · rw [show Prod.map id (Prod.fst : Ω × Ω' → Ω) ⁻¹' (Set.Ioi i ×ˢ A) =
      Set.Ioi i ×ˢ (Prod.fst ⁻¹' A) by ext ⟨t, p⟩; simp [Prod.map]]
    exact measurableSet_predictable_Ioi_prod (𝓕 := prodFiltration ℱ ℱ')
      ((@measurable_fst Ω Ω' (ℱ i) (ℱ' i)) hA)

lemma brownianIntegrable_prod_fst {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ} (ℱ' : Filtration ℝ≥0 mΩ')
    {P : Measure Ω} [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {H : ℝ≥0 → Ω → ℝ} (hH : TauCeti.BrownianIntegrable ℱ P H) :
    TauCeti.BrownianIntegrable (prodFiltration ℱ ℱ') (P.prod P') (fun t p ↦ H t p.1) where
  isStronglyPredictable := hH.isStronglyPredictable.comp_measurable
    (measurable_prodMap_fst_predictable ℱ ℱ')
  memLp t := by
    have hmp : MeasurePreserving (Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.fst : Ω × Ω' → Ω))
        ((Measure.comap NNReal.toReal (volume.restrict (Set.Ioc 0 (t : ℝ)))).prod (P.prod P'))
        ((Measure.comap NNReal.toReal (volume.restrict (Set.Ioc 0 (t : ℝ)))).prod P) :=
      (MeasurePreserving.id _).prod measurePreserving_fst
    exact (hH.memLp t).comp_measurePreserving hmp

open TauCeti.Finance in
lemma itoIntegral_prod_fst_indist {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ} (ℱ' : Filtration ℝ≥0 mΩ')
    {P : Measure Ω} [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hH : TauCeti.BrownianIntegrable ℱ P H) :
    (isFilteredPreBrownianReal_prod_fst (ℱ' := ℱ') (P' := P') hW).itoIntegral
      (fun t p ↦ H t p.1) ≡ᵐ[P.prod P'] fun t p ↦ hW.itoIntegral H t p.1 := by
  let hW' := isFilteredPreBrownianReal_prod_fst (ℱ' := ℱ') (P' := P') hW
  have hc' : ∀ᵐ p ∂(P.prod P'), Continuous fun t ↦ W t p.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae hc
  have hH' := brownianIntegrable_prod_fst ℱ' P' hH
  rw [indist_iff_forall_ae_eq (hW'.ae_continuous_itoIntegral hc' hH')
    (measurePreserving_fst.quasiMeasurePreserving.ae (hW.ae_continuous_itoIntegral hc hH))]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha_lp (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m) (.of_forall (hb m j hj))
  let a' (m j : ℕ) (p : Ω × Ω') : ℝ := a m j p.1
  have ha' (m j : ℕ) (hj : j < n m) :
      StronglyMeasurable[(prodFiltration ℱ ℱ') (τ m j)] (a' m j) :=
    (ha m j hj).comp_measurable (@measurable_fst Ω Ω' (ℱ _) (ℱ' _))
  have ha'_lp (m j : ℕ) (hj : j < n m) : MemLp (a' m j) 2 (P.prod P') :=
    (ha_lp m j hj).comp_measurePreserving measurePreserving_fst
  have herr' : Tendsto (fun m ↦ eLpNorm
      (fun q : ℝ≥0 × (Ω × Ω') ↦ simpleHolding (τ m) (n m) (a' m) q.1 q.2 - H q.1 q.2.1) 2
        ((timeMeasure t).prod (P.prod P'))) atTop (𝓝 0) := by
    have hmp := (MeasurePreserving.id (timeMeasure t)).prod
      (measurePreserving_fst (μ := P) (ν := P'))
    have heq (m : ℕ) : eLpNorm (fun q : ℝ≥0 × (Ω × Ω') ↦
        simpleHolding (τ m) (n m) (a' m) q.1 q.2 -
          H q.1 q.2.1) 2 ((timeMeasure t).prod (P.prod P')) =
        eLpNorm (fun q : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 - H q.1 q.2) 2
          ((timeMeasure t).prod P) := by
      rw [show (fun q : ℝ≥0 × (Ω × Ω') ↦ simpleHolding (τ m) (n m) (a' m) q.1 q.2 - H q.1 q.2.1) =
        (fun q : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 - H q.1 q.2) ∘
          Prod.map id Prod.fst by
            ext ⟨u, p⟩; simp only [Function.comp_apply, Prod.map_apply, id_eq, simpleHolding_def,
              a']]
      exact eLpNorm_comp_measurePreserving (((isStronglyPredictable_simpleHolding (ha m)).mono
        ℱ.predictable_le_prod).sub
          (hH.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable hmp
    simp_rw [heq]; exact herr t
  have hlim1 := (hW'.isBrownianItoIntegral_itoIntegral hc' hH').tendsto_simpleGains t n τ a'
    (fun m ↦ (hτ m).monotoneOn) ha' ha'_lp herr'
  have hlim2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (a' m) (fun s p ↦ W s p.1) t - fun p ↦ hW.itoIntegral H t p.1) 2
        (P.prod P')) atTop (𝓝 0) := by
    have heq (m : ℕ) : eLpNorm
        (simpleGains (τ m) (n m) (a' m) (fun s p ↦ W s p.1) t - fun p ↦ hW.itoIntegral H t p.1) 2
          (P.prod P') = eLpNorm (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t) 2 P := by
      rw [show (simpleGains (τ m) (n m) (a' m) (fun s p ↦ W s p.1) t -
        fun p ↦ hW.itoIntegral H t p.1) =
        (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t) ∘ Prod.fst by
          ext p; simp only [Pi.sub_apply, Function.comp_apply, simpleGains_def, a']]
      exact eLpNorm_comp_measurePreserving
        ((hW.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha_lp m) t).aestronglyMeasurable.sub
          (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable) measurePreserving_fst
    simp_rw [heq]
    exact (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha_lp (herr t)
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW'.memLp_simpleGains (hτ m).monotoneOn (ha' m) (ha'_lp m) t)
    (hW'.memLp_itoIntegral hc' hH' t)
    ((hW.memLp_itoIntegral hc hH t).comp_measurePreserving measurePreserving_fst)
    hlim1 hlim2

/-- **Theorem `mainthm` (ii) in distribution on the product space `Ω × Ω'` (repaired with
`kappa2True`, `main.tex:169–190`)**: given `(Ω, ℱ, P, W)` carrying `(X, X_n)` and a separate space
`(Ω', ℱ', P', B)` carrying an independent Brownian motion `B`, there exists a limiting Volterra
error solution `Y_inf` on `(Ω × Ω', P.prod P')` such that the finite-dimensional distributions of
$(Y^{n,1}_{t_i})$ under `P` converge to those of $(\widetilde{Y}^{\infty,1}_{t_i})$ under
`P.prod P'`. -/
theorem tendstoInDistribution_vec_errorRemY1_prod
    {Ω Ω' ι : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {mΩ' : MeasurableSpace Ω'} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ' B P') (hcB : ∀ᵐ ω' ∂P', Continuous fun t ↦ B t ω')
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {ts : ι → ℝ≥0} (hts : ∀ i, ts i ≤ T) :
    ∃ (𝒢 : Filtration ℝ≥0 (mΩ.prod mΩ'))
      (hW_prod : IsFilteredPreBrownianReal 𝒢 (fun t p ↦ W t p.1) (P.prod P'))
      (hB_prod : IsFilteredPreBrownianReal 𝒢 (fun t p ↦ B t p.2) (P.prod P'))
      (Y_inf : ℝ≥0 → Ω × Ω' → ℝ),
      IsLimitErrorSolution 𝒢 (P.prod P') hW_prod hB_prod (kappa2True α) α T σ σ'
        (fun t p ↦ X t p.1) Y_inf ∧
      TendstoInDistribution
        (fun n ω ↦ WithLp.toLp 2 fun i : ι ↦ errorRemY1 hW n α σ (X_n n) X (ts i) ω)
        atTop (fun p ↦ WithLp.toLp 2 fun i : ι ↦ Y_inf (ts i) p) (fun _ ↦ P) (P.prod P') := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  let 𝒢 := prodFiltration ℱ ℱ'
  let hW_prod := isFilteredPreBrownianReal_prod_fst (ℱ' := ℱ') (P' := P') hW
  let hB_prod := isFilteredPreBrownianReal_prod_snd (ℱ := ℱ) (P := P) hB
  have hcW_prod : ∀ᵐ p ∂(P.prod P'), Continuous fun t ↦ W t p.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae hcW
  have hcB_prod : ∀ᵐ p ∂(P.prod P'), Continuous fun t ↦ B t p.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hcB
  have hInd : Indep
      (⨆ s, Filtration.natural (fun t (p : Ω × Ω') ↦ W t p.1)
        (fun t ↦ ((hW_prod.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural (fun t (p : Ω × Ω') ↦ B t p.2)
        (fun t ↦ ((hB_prod.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (P.prod P') := by
    refine indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (Filtration.indep_comap_fst_comap_snd_prod P P')
        (iSup_le fun s ↦ iSup₂_le fun t _ ↦ ?_))
      (iSup_le fun s ↦ iSup₂_le fun t _ ↦ ?_)
    · change MeasurableSpace.comap (B t ∘ Prod.snd) _ ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (((hB.adapted t).mono (ℱ'.le t) le_rfl).comap_le)
    · change MeasurableSpace.comap (W t ∘ Prod.fst) _ ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (((hW.adapted t).mono (ℱ.le t) le_rfl).comap_le)
  have hX_prod : IsVolterraSolution 𝒢 (P.prod P') hW_prod α T X₀ σ (fun t p ↦ X t p.1) := by
    rw [isVolterraSolution_def]
    obtain ⟨M_X, hM_X⟩ := hX.eLpNorm_two_bdd
    refine ⟨hX.stronglyPredictable.comp_measurable (measurable_prodMap_fst_predictable ℱ ℱ'),
      fun t ht ↦ (hX.memLp_two t ht).comp_measurePreserving measurePreserving_fst,
      ⟨M_X, fun t ht ↦ by
        change (eLpNorm (X t ∘ Prod.fst) 2 (P.prod P')).toReal ≤ M_X
        rw [eLpNorm_comp_measurePreserving (hX.memLp_two t ht).aestronglyMeasurable
          measurePreserving_fst]; exact hM_X t ht⟩, fun t ht ↦ ?_⟩
    have hσ_bd : ∀ s ≤ T, MemLp (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P ∧
        (eLpNorm (fun ω ↦ σ (X s ω)) (2 * 1 : ℕ) P).toReal ≤ |σ 0| + (L : ℝ) * M_X := fun s hs ↦ by
      have hsm := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hX.stronglyPredictable
        (h2_eq ▸ hX.memLp_two s hs)
      refine ⟨hsm.1, hsm.2.trans ?_⟩
      have hle_e := hM_X s hs
      have hL_nn : (0 : ℝ) ≤ L := L.coe_nonneg
      rw [← h2_eq]; nlinarith
    have hbi := brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
      (isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable) le_rfl
      (fun s hs ↦ (hσ_bd s (hs.2.trans ht)).1) (fun s hs ↦ (hσ_bd s (hs.2.trans ht)).2)
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (hX.eq_ae t ht),
      (itoIntegral_prod_fst_indist ℱ' P' hW hcW hbi).ae_eq_eval t] with p hp1 hp2
    rw [hp1, hp2]
  have hX_n_prod : ∀ {n : ℕ}, 0 < n →
      IsEulerVolterraSolution 𝒢 (P.prod P') hW_prod n α T X₀ σ (fun t p ↦ X_n n t p.1) :=
    fun {n} hn ↦ by
      obtain ⟨M_E, hM_E⟩ := (hX_n hn).eLpNorm_two_bdd
      refine ⟨(hX_n hn).stronglyPredictable.comp_measurable
          (measurable_prodMap_fst_predictable ℱ ℱ'),
        fun t ht ↦ ((hX_n hn).memLp_two t ht).comp_measurePreserving measurePreserving_fst,
        ⟨M_E, fun t ht ↦ by
          change (eLpNorm (X_n n t ∘ Prod.fst) 2 (P.prod P')).toReal ≤ M_E
          rw [eLpNorm_comp_measurePreserving ((hX_n hn).memLp_two t ht).aestronglyMeasurable
            measurePreserving_fst]; exact hM_E t ht⟩, fun t ht ↦ ?_⟩
      have hZ_E :=
        isStronglyPredictable_etaLeft_comp (hX_n hn).stronglyPredictable.stronglyAdapted n
      have hσ_bd : ∀ s ≤ T, MemLp (fun ω ↦ σ (X_n n (etaLeft n s) ω)) (2 * 1 : ℕ) P ∧
          (eLpNorm (fun ω ↦ σ (X_n n (etaLeft n s) ω)) (2 * 1 : ℕ) P).toReal ≤
            |σ 0| + (L : ℝ) * M_E := fun s hs ↦ by
        have hsm := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hZ_E
          (h2_eq ▸ (hX_n hn).memLp_two _ ((etaLeft_le n s).trans hs))
        refine ⟨hsm.1, hsm.2.trans ?_⟩
        have hle_e := hM_E _ ((etaLeft_le n s).trans hs)
        have hL_nn : (0 : ℝ) ≤ L := L.coe_nonneg
        rw [← h2_eq]; nlinarith
      have hbi := brownianIntegrable_kernel_mul_const (measurable_eulerVolterraKernel n α (t : ℝ))
        (fun _ hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs])
        (isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E) le_rfl
        (fun s hs ↦ (hσ_bd s (hs.2.trans ht)).1) (fun s hs ↦ (hσ_bd s (hs.2.trans ht)).2)
        (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t.coe_nonneg)
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ((hX_n hn).eq_ae t ht),
        (itoIntegral_prod_fst_indist ℱ' P' hW hcW hbi).ae_eq_eval t] with p hp1 hp2
      rw [hp1, hp2]
  obtain ⟨Y_inf, hY_inf, _⟩ := exists_isLimitErrorSolution hW_prod hcW_prod hB_prod hcB_prod
    (kappa2True α) hα_lo hα_hi hσ hσ' hX_prod
  have hdist := tendstoInDistribution_vec_errorRemY1 hW_prod hcW_prod hB_prod hcB_prod hInd
    hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol hX_n_prod hX_prod hY_inf hts
  have hrem_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ errorRemY1 hW n α σ (X_n n) X (ts i) ω) P :=
    fun n ↦ ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ by
      simp_rw [errorRemY1_def]
      exact measurable_const.mul (measurable_itoIntegral_always hW _ (ts i)))).aemeasurable
  refine ⟨𝒢, hW_prod, hB_prod, Y_inf, hY_inf, hrem_meas, hdist.aemeasurable_limit, ?_⟩
  refine hdist.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmap_eq : (P.prod P').map (fun p ↦ WithLp.toLp 2 fun i : ι ↦
      errorRemY1 hW_prod n α σ (fun t p ↦ X_n n t p.1) (fun t p ↦ X t p.1) (ts i) p) =
      P.map (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ errorRemY1 hW n α σ (X_n n) X (ts i) ω) := by
    have hae_vec : (fun p : Ω × Ω' ↦ WithLp.toLp 2 fun i : ι ↦
        errorRemY1 hW_prod n α σ (fun t p ↦ X_n n t p.1) (fun t p ↦ X t p.1) (ts i) p) =ᵐ[P.prod P']
        (fun ω ↦ WithLp.toLp 2 fun i : ι ↦ errorRemY1 hW n α σ (X_n n) X (ts i) ω) ∘ Prod.fst := by
      have hae_i : ∀ i : ι,
        errorRemY1 hW_prod n α σ (fun t p ↦ X_n n t p.1) (fun t p ↦ X t p.1) (ts i) =ᵐ[P.prod P']
          fun p ↦ errorRemY1 hW n α σ (X_n n) X (ts i) p.1 := fun i ↦ by
        obtain ⟨M_E, hM_E⟩ := (hX_n hn).eLpNorm_two_bdd
        obtain ⟨M_X, hM_X⟩ := hX.eLpNorm_two_bdd
        have hZ_E :=
          isStronglyPredictable_etaLeft_comp (hX_n hn).stronglyPredictable.stronglyAdapted n
        let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ (X_n n (etaLeft n s) ω) - σ (X s ω)
        have hD_pred : IsStronglyPredictable ℱ D :=
          (isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E).sub
            (isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable)
        have hD_bd : ∀ s ≤ T, MemLp (D s) (2 * 1 : ℕ) P ∧
            (eLpNorm (D s) (2 * 1 : ℕ) P).toReal ≤
              2 * |σ 0| + (L : ℝ) * (M_E + M_X) := fun s hs ↦ by
          have h1 := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hZ_E
            (h2_eq ▸ (hX_n hn).memLp_two _ ((etaLeft_le n s).trans hs))
          have h2 := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hX.stronglyPredictable
            (h2_eq ▸ hX.memLp_two s hs)
          refine ⟨h1.1.sub h2.1, ?_⟩
          have htri := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.1.eLpNorm_ne_top,
            h2.1.eLpNorm_ne_top⟩)
            (eLpNorm_sub_le (by norm_num))).trans_eq
            (ENNReal.toReal_add h1.1.eLpNorm_ne_top h2.1.eLpNorm_ne_top)
          have hle1 := hM_E _ ((etaLeft_le n s).trans hs)
          have hle2 := hM_X s hs
          have hL_nn : (0 : ℝ) ≤ L := L.coe_nonneg
          rw [← h2_eq] at h1 h2 htri ⊢
          have hD_eq : D s = (fun ω ↦ σ (X_n n (etaLeft n s) ω)) - fun ω ↦ σ (X s ω) := rfl
          rw [hD_eq]
          nlinarith [h1.2, h2.2, htri]
        have hbi := brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (ts i : ℝ))
          (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hD_pred le_rfl
          (fun s hs ↦ (hD_bd s (hs.2.trans (hts i))).1)
            (fun s hs ↦ (hD_bd s (hs.2.trans (hts i))).2)
          (intervalIntegrable_volterraKernel_sq hα_lo (ts i).coe_nonneg)
        filter_upwards [(itoIntegral_prod_fst_indist ℱ' P' hW hcW hbi).ae_eq_eval (ts i)] with p hp
        simp only [errorRemY1_def]; rw [hp]
      filter_upwards [ae_all_iff.mpr hae_i] with p hp; ext i; exact hp i
    rw [Measure.map_congr hae_vec, ← AEMeasurable.map_map_of_aemeasurable
      (by rw [measurePreserving_fst.map_eq]; exact hrem_meas n)
      measurable_fst.aemeasurable, measurePreserving_fst.map_eq]
  exact Subtype.ext hmap_eq

end ProductSpace

end Papers.arxiv_2203_02460
