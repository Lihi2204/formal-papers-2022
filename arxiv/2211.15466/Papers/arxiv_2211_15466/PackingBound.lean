module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Hutter, Thomas Allard, Helmut
   Bölcskei, "Metric entropy of causal, discrete-time LTI systems", arXiv:2211.15466,
   https://arxiv.org/abs/2211.15466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15466.MetricEntropySetup

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2211_15466.HardyOperatorNorm

/-!
# Explicit $(2\epsilon)$-Packing Lower Bound for $\mathcal{C}(a, b)$ (`\label{lem:packing}`)

This module formalizes Section 3 (`Lemma 3.1`, `\label{lem:packing}`) of Clemens Hutter,
Thomas Allard, and Helmut Bölcskei,
*Metric entropy of causal, discrete-time LTI systems* (`arXiv:2211.15466`).

## Main declarations

* `Papers.«arxiv-2211.15466».gammaConst`: base-2 logarithm $\gamma := \log_2(e) = (\log 2)^{-1}$.
* `Papers.«arxiv-2211.15466».packingCutoff`, `Papers.«arxiv-2211.15466».packingSteps`,
  `Papers.«arxiv-2211.15466».packingStepSize`, `Papers.«arxiv-2211.15466».packingKernel`,
  `Papers.«arxiv-2211.15466».packingSystem`, `Papers.«arxiv-2211.15466».packingSet`: explicit
  time-domain quantized impulse-response packing $\mathcal{P} \subset \mathcal{C}(a, b)$.
* `Papers.«arxiv-2211.15466».packingSet_subset_ltiDecayClass`: proof that
  $\mathcal{P} \subseteq \mathcal{C}(a, b)$.
* `Papers.«arxiv-2211.15466».isSeparated_packingSet`: proof that $\mathcal{P}$ is a
  $(2\epsilon)$-packing in $(\mathcal{C}(a, b), \rho)$.
* `Papers.«arxiv-2211.15466».encard_packingSet`,
  `Papers.«arxiv-2211.15466».logb_card_packingSet_ge`: explicit cardinality and non-asymptotic
  $(2\epsilon)$-packing cardinality lower bound (`\eqref{eq:packing_precise}`, `Lemma 3.1`; the
  asymptotic form `exists_two_mul_packing_ltiDecayClass` lives in `MainTheorem.lean`).

## Source correspondence

* `main.tex` (`arXiv:2211.15466`):
  - `\eqref{eq:packing}`, `\eqref{eq:packing_def}`: `packingCutoff`, `packingSteps`,
    `packingStepSize`, `packingKernel`, `packingSystem`, `packingSet`.
  - `\eqref{teq:normeq}`–`\eqref{teq:epsilon}`: `isSeparated_packingSet`.
  - `\eqref{eq:packing_precise}`: `encard_packingSet`, `logb_card_packingSet_ge`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_15466

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BigOperators

/-! ### Packing Parameters and Quantized Impulse Responses (`\eqref{eq:packing_def}`) -/

section PackingConstruction

/-- The scaling constant $\gamma := \log_2(e)$. -/
def gammaConst : ℝ := Real.logb 2 (Real.exp 1)

lemma gammaConst_def : gammaConst = Real.logb 2 (Real.exp 1) := rfl

lemma gammaConst_pos : 0 < gammaConst := by
  rw [gammaConst_def, Real.logb_pos_iff (by norm_num) (Real.exp_pos 1)]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

lemma logb_two_eq_gammaConst_mul_log {x : ℝ} :
    Real.logb 2 x = gammaConst * Real.log x := by
  rw [gammaConst_def, Real.logb, Real.logb, Real.log_exp, one_div, inv_mul_eq_div]

/-- Truncation horizon $C_1 := \lceil \frac{1}{b} \log(a / \epsilon) \rceil - 1$ for the
packing construction (`Lemma 3.1`). -/
def packingCutoff (a b ε : ℝ) : ℕ :=
  Int.toNat (⌈(1 / b) * Real.log (a / ε)⌉ - 1)

/-- Number of quantization intervals $n_t := \lceil \frac{a e^{-bt}}{\epsilon} \rceil - 1$ at
time index $t$ (`Lemma 3.1`). -/
def packingSteps (a b ε : ℝ) (t : ℕ) : ℕ :=
  Int.toNat (⌈a * Real.exp (-b * t) / ε⌉ - 1)

/-- Quantization spacing $\delta_t := \frac{2 a e^{-bt}}{n_t}$ at time index $t$
(`Lemma 3.1`). -/
def packingStepSize (a b ε : ℝ) (t : ℕ) : ℝ :=
  (2 * a * Real.exp (-b * t)) / (packingSteps a b ε t : ℝ)

/-- Multi-index type $\{0, \dots, n_0\} \times \dots \times \{0, \dots, n_{C_1}\}$. -/
abbrev PackingIndex (a b ε : ℝ) : Type :=
  ∀ t : Fin (packingCutoff a b ε + 1), Fin (packingSteps a b ε t + 1)

/-- Quantized impulse response $\widetilde{k}_{i_0, \dots, i_{C_1}}[t]$
(`\eqref{eq:packing_def}`). -/
def packingKernel (a b ε : ℝ) (idx : PackingIndex a b ε) (t : ℕ) : ℝ :=
  if h : t ≤ packingCutoff a b ε then
    -a * Real.exp (-b * t) + ((idx ⟨t, Nat.lt_succ_of_le h⟩ : ℕ) : ℝ) * packingStepSize a b ε t
  else 0

lemma packingCutoff_cast_eq {a b ε : ℝ} (hb : 0 < b) (hε0 : 0 < ε) (hεa : ε < a) :
    ((packingCutoff a b ε : ℕ) : ℤ) = ⌈(1 / b) * Real.log (a / ε)⌉ - 1 := by
  have hgt1 : 1 < a / ε := (one_lt_div hε0).mpr hεa
  have hlog_pos : 0 < Real.log (a / ε) := Real.log_pos hgt1
  have hpos : 0 < (1 / b) * Real.log (a / ε) := mul_pos (one_div_pos.mpr hb) hlog_pos
  have hceil_ge : (1 : ℤ) ≤ ⌈(1 / b) * Real.log (a / ε)⌉ := Int.ceil_pos.mpr hpos
  exact Int.toNat_of_nonneg (by omega)

lemma packingCutoff_cast_real_eq {a b ε : ℝ} (hb : 0 < b) (hε0 : 0 < ε) (hεa : ε < a) :
    (packingCutoff a b ε : ℝ) = (⌈(1 / b) * Real.log (a / ε)⌉ : ℝ) - 1 := by
  have h := packingCutoff_cast_eq hb hε0 hεa
  exact_mod_cast h

lemma packingCutoff_lt {a b ε : ℝ} (hb : 0 < b) (hε0 : 0 < ε) (hεa : ε < a) :
    (packingCutoff a b ε : ℝ) < (1 / b) * Real.log (a / ε) := by
  rw [packingCutoff_cast_real_eq hb hε0 hεa]
  have hceil := Int.ceil_lt_add_one ((1 / b) * Real.log (a / ε))
  linarith

lemma exp_neg_div_gt_one_of_le_packingCutoff {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) {t : ℕ} (ht : t ≤ packingCutoff a b ε) :
    1 < a * Real.exp (-b * t) / ε := by
  have ht_lt : (t : ℝ) < (1 / b) * Real.log (a / ε) :=
    lt_of_le_of_lt (Nat.cast_le.mpr ht) (packingCutoff_lt hb hε0 hεa)
  have hbt_lt : b * (t : ℝ) < Real.log (a / ε) := by
    have := mul_lt_mul_of_pos_left ht_lt hb
    rwa [one_div, mul_inv_cancel_left₀ hb.ne'] at this
  have hneg_gt : Real.log (ε / a) < -b * (t : ℝ) := by
    rw [Real.log_div hε0.ne' ha.ne']
    rw [Real.log_div ha.ne' hε0.ne'] at hbt_lt
    linarith
  have hexp_gt : ε / a < Real.exp (-b * (t : ℝ)) := by
    calc ε / a = Real.exp (Real.log (ε / a)) := (Real.exp_log (div_pos hε0 ha)).symm
      _ < Real.exp (-b * (t : ℝ)) := Real.exp_lt_exp.mpr hneg_gt
  rw [one_lt_div hε0, ← div_lt_iff₀' ha]
  exact hexp_gt

lemma packingSteps_cast_eq {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) {t : ℕ} (ht : t ≤ packingCutoff a b ε) :
    ((packingSteps a b ε t : ℕ) : ℤ) = ⌈a * Real.exp (-b * t) / ε⌉ - 1 := by
  have hgt1 := exp_neg_div_gt_one_of_le_packingCutoff ha hb hε0 hεa ht
  have hceil_ge : (2 : ℤ) ≤ ⌈a * Real.exp (-b * t) / ε⌉ := by
    have : (1 : ℤ) < ⌈a * Real.exp (-b * t) / ε⌉ := Int.lt_ceil.mpr (by exact_mod_cast hgt1)
    omega
  exact Int.toNat_of_nonneg (by omega)

lemma packingSteps_pos {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) {t : ℕ} (ht : t ≤ packingCutoff a b ε) :
    1 ≤ packingSteps a b ε t := by
  have hgt1 := exp_neg_div_gt_one_of_le_packingCutoff ha hb hε0 hεa ht
  have hceil_ge : (2 : ℤ) ≤ ⌈a * Real.exp (-b * t) / ε⌉ := by
    have : (1 : ℤ) < ⌈a * Real.exp (-b * t) / ε⌉ := Int.lt_ceil.mpr (by exact_mod_cast hgt1)
    omega
  have hcast := packingSteps_cast_eq ha hb hε0 hεa ht
  omega

lemma two_mul_eps_lt_packingStepSize {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) {t : ℕ} (ht : t ≤ packingCutoff a b ε) :
    2 * ε < packingStepSize a b ε t := by
  have hnt_pos : (0 : ℝ) < (packingSteps a b ε t : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (packingSteps_pos ha hb hε0 hεa ht))
  have hnt_lt : (packingSteps a b ε t : ℝ) < a * Real.exp (-b * t) / ε := by
    have hcast : (packingSteps a b ε t : ℝ) = (⌈a * Real.exp (-b * t) / ε⌉ : ℝ) - 1 := by
      exact_mod_cast packingSteps_cast_eq ha hb hε0 hεa ht
    rw [hcast]
    linarith [Int.ceil_lt_add_one (a * Real.exp (-b * t) / ε)]
  rw [packingStepSize, lt_div_iff₀ hnt_pos]
  have h1 : (packingSteps a b ε t : ℝ) * ε < a * Real.exp (-b * t) :=
    (lt_div_iff₀ hε0).mp hnt_lt
  linarith

/-- LTI system $\widetilde{\mathcal{L}}_{i_0, \dots, i_{C_1}}$ corresponding to `packingKernel`. -/
def packingSystem (a b ε : ℝ) (idx : PackingIndex a b ε) : CausalLTISystem :=
  CausalLTISystem.ofSummableAbs (packingKernel a b ε idx) (by
    refine summable_of_ne_finset_zero (s := Finset.range (packingCutoff a b ε + 1)) fun t ht ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at ht
    simp [packingKernel, not_le.mpr ht])

@[simp, grind =]
lemma packingSystem_impulse (a b ε : ℝ) (idx : PackingIndex a b ε) (t : ℕ) :
    (packingSystem a b ε idx).impulse t = packingKernel a b ε idx t :=
  rfl

/-- The finite collection $\mathcal{P}$ of quantized LTI systems (`\eqref{eq:packing}`). -/
def packingSet (a b ε : ℝ) : Set CausalLTISystem :=
  Set.range (packingSystem a b ε)

/-- Every element of $\mathcal{P}$ lies in $\mathcal{C}(a, b)$ (`Lemma 3.1`). -/
theorem packingSet_subset_ltiDecayClass {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) :
    packingSet a b ε ⊆ ltiDecayClass a b := by
  rintro _ ⟨idx, rfl⟩ t
  rw [packingSystem_impulse, packingKernel]
  split_ifs with ht
  · have hnt_pos : (0 : ℝ) < (packingSteps a b ε t : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (packingSteps_pos ha hb hε0 hεa ht))
    have hidx_le : ((idx ⟨t, Nat.lt_succ_of_le ht⟩ : ℕ) : ℝ) ≤ (packingSteps a b ε t : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ (idx ⟨t, Nat.lt_succ_of_le ht⟩).2)
    have hδ_pos : 0 < packingStepSize a b ε t := by
      have := two_mul_eps_lt_packingStepSize ha hb hε0 hεa ht
      linarith
    have hlow : -a * Real.exp (-b * t) ≤
        -a * Real.exp (-b * t) + ((idx ⟨t, Nat.lt_succ_of_le ht⟩ : ℕ) : ℝ) *
          packingStepSize a b ε t := by
      have : 0 ≤ ((idx ⟨t, Nat.lt_succ_of_le ht⟩ : ℕ) : ℝ) * packingStepSize a b ε t := by
        positivity
      linarith
    have hhigh : -a * Real.exp (-b * t) + ((idx ⟨t, Nat.lt_succ_of_le ht⟩ : ℕ) : ℝ) *
        packingStepSize a b ε t ≤ a * Real.exp (-b * t) := by
      calc -a * Real.exp (-b * t) + ((idx ⟨t, Nat.lt_succ_of_le ht⟩ : ℕ) : ℝ) *
            packingStepSize a b ε t
          ≤ -a * Real.exp (-b * t) + (packingSteps a b ε t : ℝ) * packingStepSize a b ε t := by
              gcongr
        _ = -a * Real.exp (-b * t) + 2 * a * Real.exp (-b * t) := by
              rw [packingStepSize, mul_div_cancel₀ _ hnt_pos.ne']
        _ = a * Real.exp (-b * t) := by ring
    exact abs_le.mpr ⟨by linarith [hlow], hhigh⟩
  · simp only [abs_zero]
    positivity

private lemma abs_impulse_sub_le_dist (L L' : CausalLTISystem) (ℓ : ℕ) :
    |L.impulse ℓ - L'.impulse ℓ| ≤ dist L L' := by
  have hk : Memℓp (L.impulse : ℕ → ℝ) ⊤ := L.impulse.2
  have hk' : Memℓp (L'.impulse : ℕ → ℝ) ⊤ := L'.impulse.2
  have hkC : Memℓp (fun t ↦ (L.impulse t : ℂ)) ⊤ := L.impulse_complex_memℓp_infty
  have hk'C : Memℓp (fun t ↦ (L'.impulse t : ℂ)) ⊤ := L'.impulse_complex_memℓp_infty
  have hdiff_z : IsInHardyInfty
      (zTransform fun t ↦ (((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) t : ℂ)) :=
    (L.isInHardyInfty.sub L'.isInHardyInfty).congr_ball fun z hz ↦ by
      rw [Pi.sub_apply, ← zTransform_sub hkC hk'C hz]
      congr 1; ext t; simp [Pi.sub_apply, Complex.ofReal_sub]
  have hdiff_z' : IsInHardyInfty
      (zTransform ((fun t ↦ (L.impulse t : ℂ)) - (fun t ↦ (L'.impulse t : ℂ)))) :=
    hdiff_z.congr_ball fun _ _ ↦ by
      congr 1; ext t; simp [Pi.sub_apply, Complex.ofReal_sub]
  have hdist_eq : dist L L' =
      sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ‖toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) x)
          (memℓp_causalConvReal_two (hk.sub hk') hdiff_z x.2)‖) '' { x | ‖x‖ = 1 }) :=
    hardyInftyNorm_sub_eq_sSup_real_lpTwo_unit hk hk' L.isInHardyInfty L'.isInHardyInfty
  have he0_mem : Memℓp (fun t : ℕ ↦ if t = 0 then (1 : ℝ) else 0) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
    simp only [Finset.mem_singleton] at ht
    simp [ht]
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := toLpR _ he0_mem
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) e0
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
      rw [h, tsum_eq_single 0]
      · simp [e0]
      · intro t ht; simp [e0, ht]
    nlinarith [norm_nonneg e0]
  have hconv_e0 : causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) e0 ℓ =
      L.impulse ℓ - L'.impulse ℓ := by
    rw [causalConvReal_def, Finset.sum_eq_single ℓ]
    · simp [e0, Pi.sub_apply]
    · intro τ hτ hne
      have hle : τ ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
      have hsub_ne : ℓ - τ ≠ 0 := by omega
      simp [e0, hsub_ne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) hnot
  have hBdd : BddAbove ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      ‖toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) x)
        (memℓp_causalConvReal_two (hk.sub hk') hdiff_z x.2)‖) '' { x | ‖x‖ = 1 }) := by
    refine ⟨dist L L', ?_⟩
    rintro _ ⟨u, hu1, rfl⟩
    have huC_mem : Memℓp (fun t ↦ (u t : ℂ)) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      simpa [ENNReal.toReal_ofNat] using u.2.summable (by norm_num)
    let uC : lp (fun _ : ℕ ↦ ℂ) 2 := toLpC (fun t ↦ (u t : ℂ)) huC_mem
    have huC1 : ‖uC‖ = 1 := by
      have hsq : ‖uC‖ ^ 2 = ‖u‖ ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) uC
        have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
        rw [h1, h2]
        refine tsum_congr fun t ↦ ?_
        simp [uC]
      rw [hu1] at hsq
      nlinarith [norm_nonneg uC]
    have hnorm_eq : ‖toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) u)
        (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)‖ =
        ‖toLpC (causalConv ((fun t ↦ (L.impulse t : ℂ)) - (fun t ↦ (L'.impulse t : ℂ))) uC)
          (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2)‖ := by
      have hsq : ‖toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) u)
          (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)‖ ^ 2 =
          ‖toLpC (causalConv ((fun t ↦ (L.impulse t : ℂ)) - (fun t ↦ (L'.impulse t : ℂ))) uC)
            (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2)‖ ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
          (toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) u)
            (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2))
        have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
          (toLpC (causalConv ((fun t ↦ (L.impulse t : ℂ)) - (fun t ↦ (L'.impulse t : ℂ))) uC)
            (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2))
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
        rw [h1, h2]
        refine tsum_congr fun t ↦ ?_
        have hconv_eq : ((causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) u t : ℝ) :
            ℂ) = causalConv ((fun s ↦ (L.impulse s : ℂ)) - (fun s ↦ (L'.impulse s : ℂ))) uC t := by
          rw [ofReal_causalConvReal]
          congr 1; ext s; simp [Pi.sub_apply, Complex.ofReal_sub]
        simp only [toLpR_apply, toLpC_apply, Real.norm_eq_abs, sq_abs]
        rw [← hconv_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) u)
          (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)),
        norm_nonneg (toLpC (causalConv ((fun t ↦ (L.impulse t : ℂ)) -
          (fun t ↦ (L'.impulse t : ℂ))) uC) (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2))]
    have huC_in : IsInHardyTwo (zTransform uC) :=
      (isInHardyTwo_zTransform_iff_memℓp (uC.2.of_exponent_ge le_top)).mpr uC.2
    have hcongr : EqOn ((L.transfer - L'.transfer) * zTransform uC)
        (zTransform (causalConv ((fun t ↦ (L.impulse t : ℂ)) - (fun t ↦ (L'.impulse t : ℂ))) uC))
        (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      simp only [Pi.mul_apply, Pi.sub_apply, CausalLTISystem.transfer_def,
        zTransform_sub hkC hk'C hz,
        zTransform_causalConv (hkC.sub hk'C) (uC.2.of_exponent_ge le_top) hz]
    dsimp only
    calc ‖toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) u)
            (memℓp_causalConvReal_two (hk.sub hk') hdiff_z u.2)‖
        = ‖toLpC (causalConv ((fun t ↦ (L.impulse t : ℂ)) - (fun t ↦ (L'.impulse t : ℂ))) uC)
            (memℓp_causalConv_two (hkC.sub hk'C) hdiff_z' uC.2)‖ := hnorm_eq
      _ = hardyTwoNorm (zTransform
            (causalConv ((fun t ↦ (L.impulse t : ℂ)) - (fun t ↦ (L'.impulse t : ℂ))) uC)) :=
          (hardyTwoNorm_zTransform_eq_norm_lp _).symm
      _ = hardyTwoNorm ((L.transfer - L'.transfer) * zTransform uC) :=
          (hardyTwoNorm_congr_ball hcongr).symm
      _ ≤ hardyInftyNorm (L.transfer - L'.transfer) * hardyTwoNorm (zTransform uC) :=
          hardyTwoNorm_mul_le (L.isInHardyInfty.sub L'.isInHardyInfty) huC_in
      _ = dist L L' := by
          rw [hardyTwoNorm_zTransform_eq_norm_lp uC, huC1, mul_one,
            CausalLTISystem.dist_eq_hardyInftyNorm]
  let y := toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) e0)
    (memℓp_causalConvReal_two (hk.sub hk') hdiff_z e0.2)
  calc |L.impulse ℓ - L'.impulse ℓ|
      = ‖y ℓ‖ := by
        change |L.impulse ℓ - L'.impulse ℓ| =
          |causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) e0 ℓ|
        rw [hconv_e0]
    _ ≤ ‖y‖ := lp.norm_apply_le_norm (by norm_num) y ℓ
    _ ≤ sSup ((fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
          ‖toLpR (causalConvReal ((L.impulse : ℕ → ℝ) - (L'.impulse : ℕ → ℝ)) x)
            (memℓp_causalConvReal_two (hk.sub hk') hdiff_z x.2)‖) '' { x | ‖x‖ = 1 }) :=
        le_csSup hBdd ⟨e0, he0_norm, rfl⟩
    _ = dist L L' := hdist_eq.symm

/-- Injectivity of `packingSystem a b ε` and $(2\epsilon)$-separation of `packingSet a b ε`
(`Lemma 3.1`). -/
theorem isSeparated_packingSet {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) :
    Metric.IsSeparated (2 * Real.toNNReal ε) (packingSet a b ε) := by
  rintro _ ⟨idx₁, rfl⟩ _ ⟨idx₂, rfl⟩ hne
  have hidx_ne : idx₁ ≠ idx₂ := fun h ↦ hne (by rw [h])
  have hexists : ∃ t : Fin (packingCutoff a b ε + 1), idx₁ t ≠ idx₂ t := by
    by_contra! hall
    exact hidx_ne (funext hall)
  obtain ⟨t, ht_ne⟩ := hexists
  have ht_le : (t : ℕ) ≤ packingCutoff a b ε := Nat.lt_succ_iff.mp t.2
  have hdiff_coord : 2 * ε < |(packingSystem a b ε idx₁).impulse t -
      (packingSystem a b ε idx₂).impulse t| := by
    simp only [packingSystem_impulse, packingKernel]
    split_ifs
    have hsub : (-a * Real.exp (-b * (t : ℕ)) + ((idx₁ t : ℕ) : ℝ) * packingStepSize a b ε t) -
        (-a * Real.exp (-b * (t : ℕ)) + ((idx₂ t : ℕ) : ℝ) * packingStepSize a b ε t) =
        (((idx₁ t : ℕ) : ℝ) - ((idx₂ t : ℕ) : ℝ)) * packingStepSize a b ε t := by ring
    rw [hsub, abs_mul]
    have hδ_pos : 0 < packingStepSize a b ε t := by
      have := two_mul_eps_lt_packingStepSize ha hb hε0 hεa ht_le
      linarith
    rw [abs_of_pos hδ_pos]
    have h1_le : (1 : ℝ) ≤ |((idx₁ t : ℕ) : ℝ) - ((idx₂ t : ℕ) : ℝ)| := by
      have hne_nat : (idx₁ t : ℕ) ≠ (idx₂ t : ℕ) := Fin.val_ne_of_ne ht_ne
      have hne_int : ((idx₁ t : ℕ) : ℤ) - ((idx₂ t : ℕ) : ℤ) ≠ 0 := by omega
      have h1_int : (1 : ℤ) ≤ |((idx₁ t : ℕ) : ℤ) - ((idx₂ t : ℕ) : ℤ)| :=
        Int.one_le_abs hne_int
      exact_mod_cast h1_int
    calc 2 * ε < packingStepSize a b ε t := two_mul_eps_lt_packingStepSize ha hb hε0 hεa ht_le
      _ = 1 * packingStepSize a b ε t := (one_mul _).symm
      _ ≤ |((idx₁ t : ℕ) : ℝ) - ((idx₂ t : ℕ) : ℝ)| * packingStepSize a b ε t :=
          mul_le_mul_of_nonneg_right h1_le hδ_pos.le
  have hdist_gt : 2 * ε < dist (packingSystem a b ε idx₁) (packingSystem a b ε idx₂) :=
    lt_of_lt_of_le hdiff_coord (abs_impulse_sub_le_dist _ _ t)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), Real.coe_toNNReal _ hε0.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)).mpr hdist_gt

theorem packingSystem_injective {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) :
    Function.Injective (packingSystem a b ε) := by
  intro idx₁ idx₂ heq
  by_contra hne
  have hsep := isSeparated_packingSet ha hb hε0 hεa
    ⟨idx₁, rfl⟩ ⟨idx₂, rfl⟩ (fun h ↦ by
      obtain ⟨t, ht⟩ : ∃ t, idx₁ t ≠ idx₂ t := by
        by_contra! hall; exact hne (funext hall)
      have ht_le : (t : ℕ) ≤ packingCutoff a b ε := Nat.lt_succ_iff.mp t.2
      have h0 := congrArg (fun L : CausalLTISystem ↦ L.impulse t) h
      simp only [packingSystem_impulse, packingKernel, ht_le, ↓reduceDIte] at h0
      have hδ_pos : 0 < packingStepSize a b ε t := by
        have := two_mul_eps_lt_packingStepSize ha hb hε0 hεa ht_le; linarith
      have hmul_eq : ((idx₁ t : ℕ) : ℝ) * packingStepSize a b ε t =
          ((idx₂ t : ℕ) : ℝ) * packingStepSize a b ε t := by linarith
      have hval_eq : ((idx₁ t : ℕ) : ℝ) = ((idx₂ t : ℕ) : ℝ) :=
        mul_right_cancel₀ hδ_pos.ne' hmul_eq
      exact ht (Fin.ext (Nat.cast_injective hval_eq)))
  simp [heq] at hsep

/-- Cardinality $M_{2\epsilon} = \prod_{t=0}^{C_1} (1 + n_t)$ of the packing $\mathcal{P}$
(`Lemma 3.1`). -/
theorem encard_packingSet {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) :
    (packingSet a b ε).encard =
      ((∏ t ∈ Finset.range (packingCutoff a b ε + 1), (1 + packingSteps a b ε t) : ℕ) : ℕ∞) := by
  rw [packingSet, (packingSystem_injective ha hb hε0 hεa).encard_range,
    ENat.card_eq_coe_fintype_card, Fintype.card_pi]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun t ↦ 1 + packingSteps a b ε t)]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Fintype.card_fin, add_comm]

/-- Non-asymptotic lower bound (`\eqref{eq:packing_precise}`) on $\log_2 M_{2\epsilon}$:
$$\log_2 M_{2\epsilon} \ge \frac{\gamma}{2b} \left(\log\left(\frac{a}{\epsilon}\right)\right)^2
- \frac{\gamma}{2} \log\left(\frac{a}{\epsilon}\right) - \frac{b\gamma}{2}.$$ -/
theorem logb_card_packingSet_ge {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hεa : ε < a) :
    (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2 -
      (gammaConst / 2) * Real.log (a / ε) - (b * gammaConst) / 2 ≤
      Real.logb 2 (∏ t ∈ Finset.range (packingCutoff a b ε + 1),
        (1 + packingSteps a b ε t) : ℕ) := by
  set C₁ : ℕ := packingCutoff a b ε
  have hprod_ne : ∀ t ∈ Finset.range (C₁ + 1),
      ((1 + packingSteps a b ε t : ℕ) : ℝ) ≠ 0 := fun _ _ ↦ by positivity
  rw [Nat.cast_prod, Real.logb_prod (Finset.range (C₁ + 1)) _ hprod_ne]
  have hterm_ge : ∀ t ∈ Finset.range (C₁ + 1),
      gammaConst * (Real.log (a / ε) - b * (t : ℝ)) ≤
        Real.logb 2 ((1 + packingSteps a b ε t : ℕ) : ℝ) := by
    intro t ht
    have ht_le : t ≤ C₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hcast : ((1 + packingSteps a b ε t : ℕ) : ℝ) = (⌈a * Real.exp (-b * t) / ε⌉ : ℝ) := by
      have hc := packingSteps_cast_eq ha hb hε0 hεa ht_le
      push_cast
      have : ((packingSteps a b ε t : ℕ) : ℝ) = (⌈a * Real.exp (-b * t) / ε⌉ : ℝ) - 1 := by
        exact_mod_cast hc
      linarith
    rw [hcast, logb_two_eq_gammaConst_mul_log]
    refine mul_le_mul_of_nonneg_left ?_ gammaConst_pos.le
    have hpos_arg : 0 < a * Real.exp (-b * t) / ε := by positivity
    have hlog_le : Real.log (a * Real.exp (-b * t) / ε) ≤
        Real.log (⌈a * Real.exp (-b * t) / ε⌉ : ℝ) :=
      Real.log_le_log hpos_arg (Int.le_ceil _)
    have hlog_eq : Real.log (a * Real.exp (-b * t) / ε) = Real.log (a / ε) - b * (t : ℝ) := by
      rw [mul_div_right_comm, Real.log_mul (div_pos ha hε0).ne' (Real.exp_ne_zero _),
        Real.log_exp]
      ring
    linarith
  have hsum_ge : ∑ t ∈ Finset.range (C₁ + 1), gammaConst * (Real.log (a / ε) - b * (t : ℝ)) ≤
      ∑ t ∈ Finset.range (C₁ + 1), Real.logb 2 ((1 + packingSteps a b ε t : ℕ) : ℝ) :=
    Finset.sum_le_sum hterm_ge
  have hsum_eval : ∑ t ∈ Finset.range (C₁ + 1), gammaConst * (Real.log (a / ε) - b * (t : ℝ)) =
      gammaConst * ((C₁ + 1 : ℝ) * Real.log (a / ε) -
        b * ((C₁ : ℝ) * ((C₁ : ℝ) + 1) / 2)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hnat_sum : (∑ t ∈ Finset.range (C₁ + 1), (t : ℝ)) = (C₁ : ℝ) * ((C₁ : ℝ) + 1) / 2 := by
      have h2 : (∑ t ∈ Finset.range (C₁ + 1), t) * 2 = (C₁ + 1) * C₁ :=
        Finset.sum_range_id_mul_two (C₁ + 1)
      have h2r : ((∑ t ∈ Finset.range (C₁ + 1), t : ℕ) : ℝ) * 2 =
          ((C₁ + 1 : ℕ) : ℝ) * (C₁ : ℝ) := by exact_mod_cast h2
      push_cast at h2r
      linarith
    rw [hnat_sum]
    push_cast
    ring
  set u : ℝ := (1 / b) * Real.log (a / ε)
  have hu_pos : 0 < u := mul_pos (one_div_pos.mpr hb) (Real.log_pos ((one_lt_div hε0).mpr hεa))
  have hC1_eq : (C₁ : ℝ) + 1 = (⌈u⌉ : ℝ) := by
    have := packingCutoff_cast_real_eq hb hε0 hεa
    dsimp [C₁, u] at this ⊢
    linarith
  have hceil_ge : u ≤ (⌈u⌉ : ℝ) := Int.le_ceil u
  have hceil_lt : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one u
  have hlog_eq_bu : Real.log (a / ε) = b * u := by
    dsimp [u]
    field_simp [hb.ne']
  have hquad : (gammaConst / (2 * b)) * (Real.log (a / ε)) ^ 2 -
      (gammaConst / 2) * Real.log (a / ε) - (b * gammaConst) / 2 ≤
      gammaConst * ((C₁ + 1 : ℝ) * Real.log (a / ε) -
        b * ((C₁ : ℝ) * ((C₁ : ℝ) + 1) / 2)) := by
    rw [hC1_eq, show (C₁ : ℝ) = (⌈u⌉ : ℝ) - 1 by linarith, hlog_eq_bu]
    have h1 : (b / 2) * (u ^ 2 - u - 1) ≤
        (⌈u⌉ : ℝ) * (b * u) - b * (((⌈u⌉ : ℝ) - 1) * (⌈u⌉ : ℝ) / 2) := by
      have hsq : ((⌈u⌉ : ℝ) - u) ^ 2 ≤ 1 := by
        nlinarith [hceil_ge, hceil_lt]
      have hid : (⌈u⌉ : ℝ) * (b * u) - b * (((⌈u⌉ : ℝ) - 1) * (⌈u⌉ : ℝ) / 2) =
          (b / 2) * (u ^ 2 + (⌈u⌉ : ℝ) - ((⌈u⌉ : ℝ) - u) ^ 2) := by ring
      have hdiff_eq : (b / 2) * (u ^ 2 + (⌈u⌉ : ℝ) - ((⌈u⌉ : ℝ) - u) ^ 2) -
          (b / 2) * (u ^ 2 - u - 1) =
          (b / 2) * (((⌈u⌉ : ℝ) - u) + 2 * u + (1 - ((⌈u⌉ : ℝ) - u) ^ 2)) := by ring
      have hpos_prod : 0 ≤ (b / 2) * (((⌈u⌉ : ℝ) - u) + 2 * u + (1 - ((⌈u⌉ : ℝ) - u) ^ 2)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have h2 : (gammaConst / (2 * b)) * (b * u) ^ 2 - (gammaConst / 2) * (b * u) -
        (b * gammaConst) / 2 = gammaConst * ((b / 2) * (u ^ 2 - u - 1)) := by
      field_simp [hb.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 gammaConst_pos.le
  linarith

end PackingConstruction

end Papers.arxiv_2211_15466
