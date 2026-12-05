/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.GlobalNegInnerKernel
public import Papers.arxiv_2208_11864.GlobalPosInnerKernel
public import Papers.arxiv_2208_11864.PerezKernelQ

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Positive-Inner-Product ($b > 0$) Potential Boundedness

Formalizes the modular and Luxemburg norm boundedness of the global positive-inner-product part
(`b = 2⟨x, y⟩ > 0`) of the Gaussian Riesz potential on $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$
from Section 2 (lines 955–1075) of Navas, Pineda, and Urbina (`arXiv:2208.11864`), assembling the
kernel bounds (`global_pos_inner_gaussianRieszKernel_bound_small`,
`global_pos_inner_gaussianRieszKernel_bound_large`), Dalmasso–Scotto exponential weight transfer
(`exp_perezU_weight_transfer`), Hardy–Littlewood maximal domination for kernel $P(x, y)$
(`perezKernelP_integral_le_maximal`, `MemClassB.varLpNorm_hardyLittlewoodMaximal_le`), and the
modular bound for kernel $Q(x, y)$ (`perezKernelQ_modular_bound`).

## Main declarations

- `Papers.«arxiv-2208.11864».globalPosInnerSet`,
  `Papers.«arxiv-2208.11864».globalPosInnerSet_eq_compl_globalNegInnerSet`,
  `Papers.«arxiv-2208.11864».globalPosInnerOp`.
- `Papers.«arxiv-2208.11864».global_pos_inner_potential_modular_bound`,
  `Papers.«arxiv-2208.11864».global_pos_inner_potential_bounded`.

## Source correspondence

- `main.tex`:
  - Section 2, line 621: `globalPosInnerSet`, `globalPosInnerSet_eq_compl_globalNegInnerSet`.
  - Section 2, lines 955–1075: `globalPosInnerOp`,
    `global_pos_inner_potential_modular_bound`, `global_pos_inner_potential_bounded`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory MeasureTheory.VariableLebesgue Set Filter
open scoped ENNReal

section GlobalPositiveInnerPotential

/-- Positive-inner-product region $E_x = \{y \in \mathbb{R}^d : b(x, y) > 0\}$ where
$b(x, y) = 2\langle x, y\rangle$ (Section 2, line 621). -/
@[expose] noncomputable def globalPosInnerSet (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | 0 < perezB x y}

/-- Definitional unfolding of `globalPosInnerSet`. -/
lemma globalPosInnerSet_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    globalPosInnerSet d x = {y | 0 < perezB x y} := rfl

/-- Complementarity between `globalPosInnerSet` and `globalNegInnerSet`:
$E_x = (E_x^c)^c$. -/
lemma globalPosInnerSet_eq_compl_globalNegInnerSet (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    globalPosInnerSet d x = (globalNegInnerSet d x)ᶜ := by
  ext y
  simp only [globalPosInnerSet_def, globalNegInnerSet_def, perezB_def, Set.mem_compl_iff,
    Set.mem_ofPred_eq, not_le]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Global positive-inner-product part of the Gaussian Riesz potential:
$\int_{B_h(x)^c \cap E_x} N_{\beta/2}(x, y) f(y)\,dy$. -/
@[expose] noncomputable def globalPosInnerOp (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x, gaussianRieszKernel d β x y * f y

/-- Definitional unfolding of `globalPosInnerOp`. -/
lemma globalPosInnerOp_def (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    globalPosInnerOp d β f x =
      ∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        gaussianRieszKernel d β x y * f y := rfl

private lemma continuous_of_isLocalLogHolder {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hloc : IsLocalLogHolder Set.univ p) : Continuous p := by
  obtain ⟨C₁, hC₁, hloc_bd⟩ := isLocalLogHolder_iff.mp hloc
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨1 / Real.exp (C₁ / ε), by positivity, fun y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simpa [Real.dist_eq] using hε
  · have hdist_pos : 0 < ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm]; exact dist_pos.mpr (Ne.symm hxy)
    have hdist_lt : ‖x - y‖ < 1 / Real.exp (C₁ / ε) := by
      simpa [dist_eq_norm, norm_sub_rev] using hy
    have hexp_lt : Real.exp (C₁ / ε) < 1 / ‖x - y‖ := by
      rw [lt_div_iff₀ hdist_pos, mul_comm]
      exact (lt_div_iff₀ (Real.exp_pos _)).mp hdist_lt
    have hsum_gt : Real.exp (C₁ / ε) < Real.exp 1 + 1 / ‖x - y‖ := by
      linarith [Real.exp_pos 1]
    have hlog_gt : C₁ / ε < Real.log (Real.exp 1 + 1 / ‖x - y‖) := by
      rw [← Real.log_exp (C₁ / ε)]
      exact Real.log_lt_log (Real.exp_pos _) hsum_gt
    have hlog_pos : 0 < Real.log (Real.exp 1 + 1 / ‖x - y‖) :=
      Real.log_pos (by linarith [Real.one_le_exp zero_le_one, one_div_pos.mpr hdist_pos])
    have hdiv_lt : C₁ / Real.log (Real.exp 1 + 1 / ‖x - y‖) < ε := by
      rw [div_lt_iff₀ hlog_pos]
      have h1 : C₁ = ε * (C₁ / ε) := by field_simp [hε.ne']
      nlinarith
    have hpy := hloc_bd y (Set.mem_univ y) x (Set.mem_univ x)
    rw [norm_sub_rev] at hpy
    simpa [Real.dist_eq] using hpy.trans_lt hdiv_lt

private lemma memP_of_isLocalLogHolder_Icc {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {pMin pMax : ℝ} (hpMin : 1 < pMin) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax)
    (hloc : IsLocalLogHolder Set.univ p) : MemP p := by
  rw [memP_iff]
  refine ⟨(continuous_of_isLocalLogHolder hloc).measurable, ?_, ?_⟩
  · rw [expInfUniv_eq_sInf_range]
    have hinf : pMin ≤ sInf (Set.range p) :=
      le_csInf (Set.range_nonempty p) fun _ ⟨x, hx⟩ ↦ hx ▸ (hbd x).1
    exact hpMin.trans_le hinf
  · exact ⟨pMax, fun _ ⟨x, hx⟩ ↦ hx ▸ (hbd x).2⟩

private lemma measurableSet_posInnerSlice (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x) :=
  (Metric.isOpen_ball.measurableSet.compl).inter
    (isOpen_lt continuous_const
      ((continuous_const.inner continuous_id).const_mul (2 : ℝ))).measurableSet

private lemma measurableSet_posInnerProd (d : ℕ) :
    MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ (hyperbolicBall d q.1)ᶜ ∩ globalPosInnerSet d q.1} := by
  have hball : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ hyperbolicBall d q.1} := by
    simp_rw [hyperbolicBall_def, Metric.mem_ball, dist_eq_norm]
    exact measurableSet_lt (continuous_snd.sub continuous_fst).norm.measurable
      (measurable_const.mul ((measurable_hyperbolicRadius d).comp measurable_fst))
  have hpos : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ globalPosInnerSet d q.1} := by
    simp_rw [globalPosInnerSet_def, perezB_def, Set.mem_ofPred_eq]
    exact measurableSet_lt measurable_const
      ((continuous_fst.inner continuous_snd).measurable.const_mul (2 : ℝ))
  exact hball.compl.inter hpos

private lemma globalPosInnerOp_aestronglyMeasurable {d : ℕ} (β : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (globalPosInnerOp d β f) volume := by
  have hk_meas : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianRieszKernel d β q.1 q.2) volume := aemeasurable_gaussianRieszKernel_fn
  have h_ind_meas : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalPosInnerSet d r.1}.indicator
          (fun r ↦ gaussianRieszKernel d β r.1 r.2 * f r.2) q) (volume.prod volume) :=
    (hk_meas.mul hf_meas.comp_snd).indicator (measurableSet_posInnerProd d)
  refine h_ind_meas.integral_prod_right'.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
      {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalPosInnerSet d r.1}.indicator
        (fun r ↦ gaussianRieszKernel d β r.1 r.2 * f r.2) (x, y)) =
      ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x).indicator
        (fun y ↦ gaussianRieszKernel d β x y * f y) := by
    ext y
    by_cases hy : y ∈ (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
        (show (x, y) ∈ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalPosInnerSet d r.1} from hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
        (show (x, y) ∉ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalPosInnerSet d r.1} from hy)]
  rw [hrew, integral_indicator (measurableSet_posInnerSlice d x), globalPosInnerOp_def]

private lemma global_pos_inner_modular_and_ae_integrable (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 1 ≤ β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemPGammaInf p)
    (hloc : IsLocalLogHolder Set.univ p) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      AEStronglyMeasurable f volume →
      Integrable (fun y ↦ |f y| ^ p y * gaussianDensity d y) volume →
      (∫ y : EuclideanSpace ℝ (Fin d), |f y| ^ p y * gaussianDensity d y) ≤ 1 →
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
          (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x))) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin d),
        (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) ≤ C := by
  have hd_pos_nat : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  have hp_memP : MemP p := memP_of_isLocalLogHolder_Icc hpMin hbd hloc
  have hp_meas : Measurable p := hp_memP.memP1.memP0.1
  have hp_classB : MemClassB p := hp.memClassB_of_isLocalLogHolder hp_memP hloc
  obtain ⟨pInf, hpInf_gt1, hexp⟩ := exp_perezU_weight_transfer hp hpMin hbd
  have h1pInf_pos : 0 < 1 - 1 / pInf :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans hpInf_gt1)).mpr hpInf_gt1)
  have hbeta_gap : 0 < β / 2 - min (β / 4) (1 / 2) := by
    have h1 : min (β / 4) (1 / 2) ≤ β / 4 := min_le_left _ _
    linarith
  let epsBound : ℝ := min (1 / (d : ℝ)) ((2 / (d : ℝ)) * (β / 2 - min (β / 4) (1 / 2)))
  have hepsBound_pos : 0 < epsBound := lt_min (by positivity) (by positivity)
  let ε : ℝ := min (1 - 1 / pInf) epsBound / 2
  have hε0 : 0 < ε := by positivity
  have hε_pInf : ε < 1 - 1 / pInf :=
    (half_lt_self (lt_min h1pInf_pos hepsBound_pos)).trans_le (min_le_left _ _)
  have hε_kern : ε < epsBound :=
    (half_lt_self (lt_min h1pInf_pos hepsBound_pos)).trans_le (min_le_right _ _)
  obtain ⟨hαInf_pos, C_w, hC_w, hw_trans⟩ := hexp hε0 hε_pInf
  set αInf : ℝ := (1 - ε) / 2 - |1 / pInf - (1 - ε) / 2|
  obtain ⟨C_sm, hC_sm, hsm_bd⟩ :=
    global_pos_inner_gaussianRieszKernel_bound_small (d := d) hβ hε0 hε_kern
  obtain ⟨C_lg, hC_lg, hlg_bd⟩ :=
    global_pos_inner_gaussianRieszKernel_bound_large (d := d) hβ hε0 hε_kern
  obtain ⟨C_P, hC_P, hP_bd⟩ := perezKernelP_integral_le_maximal (d := d) hαInf_pos
  obtain ⟨C_M, hC_M, hM_bd⟩ :=
    Papers.arxiv_2208_11864.MemClassB.varLpNorm_hardyLittlewoodMaximal_le hp_classB
  obtain ⟨C_Q, hC_Q, hQ_bd⟩ :=
    perezKernelQ_modular_bound (d := d) hαInf_pos hpMin hpMax hp hp_meas.aestronglyMeasurable hbd
  let K_pi : ℝ := Real.pi ^ ((d : ℝ) / 2)
  have hK_pi_ge1 : 1 ≤ K_pi :=
    Real.one_le_rpow (one_le_two.trans Real.two_le_pi) (by positivity)
  let R_M : ℝ := max 1 (C_M * K_pi)
  have hR_M_ge1 : 1 ≤ R_M := le_max_left _ _
  have hR_M_pos : 0 < R_M := zero_lt_one.trans_le hR_M_ge1
  let A_P : ℝ := C_sm * C_w * C_P
  let A_Q : ℝ := C_lg * C_w
  let C_tot : ℝ := Real.pi ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ pMax *
    (max 1 (A_P ^ pMax) * R_M ^ pMax + max 1 (A_Q ^ pMax) * C_Q)
  refine ⟨C_tot, by positivity, fun f hf_meas hf_int hf_le1 ↦ ?_⟩
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ |f y| * Real.exp (-‖y‖ ^ 2 / p y)
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ by dsimp [h]; positivity
  have hh_meas : AEStronglyMeasurable h volume := by
    have hexp_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-‖y‖ ^ 2 / p y)) :=
      Real.measurable_exp.comp (((continuous_norm.pow 2).neg.measurable).div hp_meas)
    exact hf_meas.norm.mul hexp_meas.aestronglyMeasurable
  have h_hmod_le : ∫⁻ y, ENNReal.ofReal |h y / K_pi| ^ p y ≤ 1 := by
    have hK_pi_pos : 0 < K_pi := zero_lt_one.trans_le hK_pi_ge1
    have hhp_eq : ∀ y, h y ^ p y = K_pi * (|f y| ^ p y * gaussianDensity d y) := by
      intro y
      have hpy_pos : 0 < p y := hpMin_pos.trans_le (hbd y).1
      dsimp [h, K_pi]
      rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
        div_mul_cancel₀ _ hpy_pos.ne', gaussianDensity_def]
      have hpi : Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add Real.pi_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      calc |f y| ^ p y * Real.exp (-‖y‖ ^ 2)
          = (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2)) *
              (|f y| ^ p y * Real.exp (-‖y‖ ^ 2)) := by rw [hpi, one_mul]
        _ = _ := by ring
    have hpt : ∀ y, ENNReal.ofReal |h y / K_pi| ^ p y ≤
        ENNReal.ofReal (|f y| ^ p y * gaussianDensity d y) := by
      intro y
      have hpy_pos : 0 < p y := hpMin_pos.trans_le (hbd y).1
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpy_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_div, abs_of_pos hK_pi_pos, abs_of_nonneg (hh_nn y),
        Real.div_rpow (hh_nn y) hK_pi_pos.le, hhp_eq y]
      have hdiv_le : K_pi / K_pi ^ p y ≤ 1 :=
        div_le_one_of_le₀ (Real.self_le_rpow_of_one_le hK_pi_ge1 (hpMin.le.trans (hbd y).1))
          (by positivity)
      calc K_pi * (|f y| ^ p y * gaussianDensity d y) / K_pi ^ p y
          = (K_pi / K_pi ^ p y) * (|f y| ^ p y * gaussianDensity d y) := by ring
        _ ≤ 1 * (|f y| ^ p y * gaussianDensity d y) :=
            mul_le_mul_of_nonneg_right hdiv_le
              (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (gaussianDensity_pos d y).le)
        _ = |f y| ^ p y * gaussianDensity d y := one_mul _
    calc ∫⁻ y, ENNReal.ofReal |h y / K_pi| ^ p y
        ≤ ∫⁻ y, ENNReal.ofReal (|f y| ^ p y * gaussianDensity d y) := lintegral_mono hpt
      _ = ENNReal.ofReal (∫ y, |f y| ^ p y * gaussianDensity d y) :=
          (ofReal_integral_eq_lintegral_ofReal hf_int
            (Eventually.of_forall fun y ↦
              mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (gaussianDensity_pos d y).le)).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hf_le1
      _ = 1 := ENNReal.ofReal_one
  have hh_norm_le : varLpNorm p Set.univ h ≤ ENNReal.ofReal K_pi := by
    refine varLpNorm_le_of_varModular_le_one (ENNReal.ofReal_pos.mpr (by positivity))
      ENNReal.ofReal_lt_top ?_
    rw [varModular_def, Measure.restrict_univ, ENNReal.toReal_ofReal (by positivity)]
    exact h_hmod_le
  have hh_mem : MemVarLp p Set.univ h :=
    (memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0 (by simpa using hh_meas)).mpr
      (hh_norm_le.trans_lt ENNReal.ofReal_lt_top)
  have hMh_le : varLpNorm p Set.univ (fun x ↦ (hardyLittlewoodMaximal h x).toReal) ≤
      ENNReal.ofReal R_M := by
    calc varLpNorm p Set.univ (fun x ↦ (hardyLittlewoodMaximal h x).toReal)
        ≤ ENNReal.ofReal C_M * varLpNorm p Set.univ h := hM_bd h hh_mem
      _ ≤ ENNReal.ofReal C_M * ENNReal.ofReal K_pi := mul_le_mul_right hh_norm_le _
      _ = ENNReal.ofReal (C_M * K_pi) := (ENNReal.ofReal_mul hC_M.le).symm
      _ ≤ ENNReal.ofReal R_M := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  let Mh : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (hardyLittlewoodMaximal h x).toReal
  have hMh_meas : AEStronglyMeasurable Mh volume :=
    (measurable_hardyLittlewoodMaximal h).ennreal_toReal.aestronglyMeasurable
  have hMh_enn_lt : varLpNormENNReal p Set.univ (hardyLittlewoodMaximal h) < ⊤ := by
    have hbd_enn :=
      MeasureTheory.VariableLebesgue.MemClassB.varLpNormENNReal_hardyLittlewoodMaximal_le hp_classB
    obtain ⟨C', _, hbd'⟩ := hbd_enn
    exact (hbd' h hh_mem).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hh_norm_le.trans_lt ENNReal.ofReal_lt_top))
  have hMh_ae_lt : ∀ᵐ x ∂volume, hardyLittlewoodMaximal h x < ⊤ := by
    have hne := ae_ne_top_of_varLpNormENNReal_lt_top hp_memP.memP1.memP0
      (measurable_hardyLittlewoodMaximal h).aemeasurable.restrict hMh_enn_lt
    rw [Measure.restrict_univ] at hne
    filter_upwards [hne] with x hx
    exact lt_top_iff_ne_top.mpr hx
  have hMh_int_and_le : Integrable (fun x ↦ Mh x ^ p x) volume ∧
      (∫ x, Mh x ^ p x) ≤ R_M ^ pMax := by
    have hMh_mem : MemVarLp p Set.univ Mh :=
      (memVarLp_iff_varLpNorm_lt_top hp_memP.memP1.memP0 (by simpa using hMh_meas)).mpr
        (hMh_le.trans_lt ENNReal.ofReal_lt_top)
    by_cases hMh0 : varLpNorm p Set.univ Mh = 0
    · have hae0 : Mh =ᵐ[volume] 0 := by
        simpa using (varLpNorm_eq_zero_iff_ae hp_memP.memP1.memP0
          (by simpa using hMh_meas)).mp hMh0
      have hint0 : Integrable (fun x ↦ Mh x ^ p x) volume :=
        (integrable_zero _ _ _).congr (hae0.mono fun x hx ↦ by
          simp [hx, Real.zero_rpow (hpMin_pos.trans_le (hbd x).1).ne'])
      have hint_eq0 : ∫ x, Mh x ^ p x = 0 :=
        integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by
          simp [hx, Real.zero_rpow (hpMin_pos.trans_le (hbd x).1).ne'])
      rw [hint_eq0]
      exact ⟨hint0, by positivity⟩
    · set r : ℝ := (varLpNorm p Set.univ Mh).toReal
      have hr_lt : varLpNorm p Set.univ Mh < ⊤ := hMh_le.trans_lt ENNReal.ofReal_lt_top
      have hr_pos : 0 < r := ENNReal.toReal_pos hMh0 hr_lt.ne
      have hr_le : r ≤ R_M := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMh_le
        rwa [ENNReal.toReal_ofReal hR_M_pos.le] at this
      have hmod_le1 : ∫⁻ x, ENNReal.ofReal |Mh x / r| ^ p x ≤ 1 := by
        have h1 := varModular_div_varLpNorm_le_one hp_memP.memP1.memP0 hMh_mem hMh0
        rwa [varModular_def, Measure.restrict_univ] at h1
      have hdom_enn : ∫⁻ x, ENNReal.ofReal (Mh x ^ p x) ≤ ENNReal.ofReal (R_M ^ pMax) := by
        have hpt : ∀ x, ENNReal.ofReal (Mh x ^ p x) ≤
            ENNReal.ofReal (R_M ^ pMax) * ENNReal.ofReal |Mh x / r| ^ p x := by
          intro x
          have hpx_pos : 0 < p x := hpMin_pos.trans_le (hbd x).1
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpx_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr_pow : r ^ p x ≤ R_M ^ pMax :=
            (Real.rpow_le_rpow hr_pos.le hr_le hpx_pos.le).trans
              (Real.rpow_le_rpow_of_exponent_le hR_M_ge1 (hbd x).2)
          have hMh_nn : 0 ≤ Mh x := ENNReal.toReal_nonneg
          calc Mh x ^ p x = (r * |Mh x / r|) ^ p x := by
                rw [abs_div, abs_of_pos hr_pos, abs_of_nonneg hMh_nn, mul_div_cancel₀ _ hr_pos.ne']
            _ = r ^ p x * |Mh x / r| ^ p x := Real.mul_rpow hr_pos.le (abs_nonneg _)
            _ ≤ R_M ^ pMax * |Mh x / r| ^ p x :=
                mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg (abs_nonneg _) _)
        calc ∫⁻ x, ENNReal.ofReal (Mh x ^ p x)
            ≤ ∫⁻ x, ENNReal.ofReal (R_M ^ pMax) * ENNReal.ofReal |Mh x / r| ^ p x :=
              lintegral_mono hpt
          _ = ENNReal.ofReal (R_M ^ pMax) * ∫⁻ x, ENNReal.ofReal |Mh x / r| ^ p x :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (R_M ^ pMax) * 1 := by gcongr
          _ = ENNReal.ofReal (R_M ^ pMax) := mul_one _
      have hint_Mh : Integrable (fun x ↦ Mh x ^ p x) volume := by
        refine ⟨(hMh_meas.aemeasurable.pow hp_meas.aemeasurable).aestronglyMeasurable, ?_⟩
        have hlin_eq : (∫⁻ x, ‖Mh x ^ p x‖ₑ) = ∫⁻ x, ENNReal.ofReal (Mh x ^ p x) := by
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        rw [hasFiniteIntegral_iff_eNorm, hlin_eq]
        exact hdom_enn.trans_lt ENNReal.ofReal_lt_top
      have hle_Mh : (∫ x, Mh x ^ p x) ≤ R_M ^ pMax := by
        have hof : ENNReal.ofReal (∫ x, Mh x ^ p x) ≤ ENNReal.ofReal (R_M ^ pMax) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_Mh
            (Eventually.of_forall fun x ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
          exact hdom_enn
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
      exact ⟨hint_Mh, hle_Mh⟩
  obtain ⟨hMh_int, hMh_pow_le⟩ := hMh_int_and_le
  obtain ⟨hQ_y_int, hQ_x_int, hQ_le⟩ := hQ_bd f hf_meas hf_int hf_le1
  let J : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∫ y : EuclideanSpace ℝ (Fin d), perezKernelQ d αInf x y * h y
  have hker_pt : ∀ x y : EuclideanSpace ℝ (Fin d),
      y ∈ (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x →
      |gaussianRieszKernel d β x y| * |f y| * Real.exp (-‖x‖ ^ 2 / p x) ≤
        (C_sm * C_w) * (perezKernelP d αInf x y * h y) +
          (C_lg * C_w) * (perezKernelQ d αInf x y * h y) := by
    intro x y hy
    have hy_ball : y ∉ hyperbolicBall d x := hy.1
    have hb : 0 < perezB x y := hy.2
    have hx_mem : x ∈ hyperbolicBall d x := by
      rw [hyperbolicBall_def, Metric.mem_ball, dist_self]
      exact mul_pos hd_pos (hyperbolicRadius_pos x)
    have hxy : x ≠ y := fun h0 ↦ hy_ball (h0 ▸ hx_mem)
    have hP_nn : 0 ≤ perezKernelP d αInf x y * h y := by
      rw [perezKernelP_def]; exact mul_nonneg (by positivity) (hh_nn y)
    have hQ_nn : 0 ≤ perezKernelQ d αInf x y * h y := by
      rw [perezKernelQ_def]; exact mul_nonneg (by positivity) (hh_nn y)
    have hexp_fact : Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) *
          Real.exp (-‖x‖ ^ 2 / p x) * |f y| ≤
        C_w * Real.exp (-αInf * ‖x + y‖ * ‖x - y‖) * h y := by
      have hexp_diff : Real.exp (-‖x‖ ^ 2 / p x) =
          Real.exp (‖y‖ ^ 2 / p y - ‖x‖ ^ 2 / p x) * Real.exp (-‖y‖ ^ 2 / p y) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) * Real.exp (-‖x‖ ^ 2 / p x) * |f y|
          = (Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) *
              Real.exp (‖y‖ ^ 2 / p y - ‖x‖ ^ 2 / p x)) * h y := by
            rw [hexp_diff]; dsimp [h]; ring
        _ ≤ (C_w * Real.exp (-αInf * ‖x + y‖ * ‖x - y‖)) * h y :=
            mul_le_mul_of_nonneg_right (hw_trans x y hb hxy) (hh_nn y)
    by_cases hcase : ‖x‖ ≤ 1 ∨ ‖x - y‖ < 1
    · have hk_sm := hsm_bd x y hb hxy hy_ball hcase
      have h1 : |gaussianRieszKernel d β x y| * |f y| * Real.exp (-‖x‖ ^ 2 / p x) ≤
          (C_sm * C_w) * (perezKernelP d αInf x y * h y) := by
        calc |gaussianRieszKernel d β x y| * |f y| * Real.exp (-‖x‖ ^ 2 / p x)
            ≤ (C_sm * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y (perezT0 x y))) *
                |f y| * Real.exp (-‖x‖ ^ 2 / p x) := by
              gcongr
          _ = C_sm * ‖x + y‖ ^ d * (Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) *
                Real.exp (-‖x‖ ^ 2 / p x) * |f y|) := by ring
          _ ≤ C_sm * ‖x + y‖ ^ d * (C_w * Real.exp (-αInf * ‖x + y‖ * ‖x - y‖) * h y) := by
              gcongr
          _ = (C_sm * C_w) * (perezKernelP d αInf x y * h y) := by
              rw [perezKernelP_def]; ring
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hQ_nn))
    · push Not at hcase
      have hk_lg := hlg_bd x y hb hxy hy_ball hcase.1.le hcase.2
      have hexp_q : Real.exp (-αInf * ‖x + y‖ * ‖x - y‖) ≤ Real.exp (-αInf * ‖x + y‖) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : αInf * ‖x + y‖ ≤ αInf * ‖x + y‖ * ‖x - y‖ :=
          le_mul_of_one_le_right (mul_nonneg hαInf_pos.le (norm_nonneg _)) hcase.2
        linarith
      have h2 : |gaussianRieszKernel d β x y| * |f y| * Real.exp (-‖x‖ ^ 2 / p x) ≤
          (C_lg * C_w) * (perezKernelQ d αInf x y * h y) := by
        calc |gaussianRieszKernel d β x y| * |f y| * Real.exp (-‖x‖ ^ 2 / p x)
            ≤ (C_lg * ‖x + y‖ ^ (d + 1) * Real.exp (-(1 - ε) * perezU x y (perezT0 x y))) *
                |f y| * Real.exp (-‖x‖ ^ 2 / p x) := by
              gcongr
          _ = C_lg * ‖x + y‖ ^ (d + 1) * (Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) *
                Real.exp (-‖x‖ ^ 2 / p x) * |f y|) := by ring
          _ ≤ C_lg * ‖x + y‖ ^ (d + 1) * (C_w * Real.exp (-αInf * ‖x + y‖ * ‖x - y‖) * h y) := by
              gcongr
          _ ≤ C_lg * ‖x + y‖ ^ (d + 1) * (C_w * Real.exp (-αInf * ‖x + y‖) * h y) := by
              gcongr
          _ = (C_lg * C_w) * (perezKernelQ d αInf x y * h y) := by
              rw [perezKernelQ_def]; ring
      exact h2.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hP_nn))
  have hk_meas : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianRieszKernel d β q.1 q.2) volume := aemeasurable_gaussianRieszKernel_fn
  have hae_x_int_and_pt : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x)) ∧
      (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) * Real.exp (-‖x‖ ^ 2 / p x) ≤
      A_P * Mh x + A_Q * J x := by
    filter_upwards [hk_meas.prodMk_left, hMh_ae_lt] with x hsec hMx_lt
    obtain ⟨hP_int_set, hP_le_set⟩ := hP_bd x h hh_nn hh_meas hMx_lt
    have hset_meas := measurableSet_posInnerSlice d x
    have hP_int_slice : Integrable (fun y ↦ perezKernelP d αInf x y * h y)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x)) :=
      hP_int_set.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    have hQ_int_slice : Integrable (fun y ↦ perezKernelQ d αInf x y * h y)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x)) :=
      (hQ_y_int x).restrict
    have hmaj_slice : Integrable (fun y ↦
        (C_sm * C_w) * (perezKernelP d αInf x y * h y) +
          (C_lg * C_w) * (perezKernelQ d αInf x y * h y))
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x)) :=
      (hP_int_slice.const_mul _).add (hQ_int_slice.const_mul _)
    have hexp_x_pos : 0 < Real.exp (-‖x‖ ^ 2 / p x) := Real.exp_pos _
    have habs_exp_int : Integrable (fun y ↦
        |gaussianRieszKernel d β x y| * |f y| * Real.exp (-‖x‖ ^ 2 / p x))
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x)) := by
      refine hmaj_slice.mono' ((hsec.norm.mul hf_meas.norm).mul
        aestronglyMeasurable_const).restrict ?_
      filter_upwards [ae_restrict_mem hset_meas] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        hexp_x_pos.le)]
      exact hker_pt x y hy
    have habs_int : Integrable (fun y ↦ |gaussianRieszKernel d β x y| * |f y|)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x)) := by
      have heq : (fun y ↦ |gaussianRieszKernel d β x y| * |f y|) =
          (fun y ↦ (|gaussianRieszKernel d β x y| * |f y| * Real.exp (-‖x‖ ^ 2 / p x)) *
            Real.exp (‖x‖ ^ 2 / p x)) := by
        ext y; rw [mul_assoc, ← Real.exp_add, show -‖x‖ ^ 2 / p x + ‖x‖ ^ 2 / p x = 0 by ring,
          Real.exp_zero, mul_one]
      rw [heq]; exact habs_exp_int.mul_const _
    have hkf_int : Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x)) := by
      refine habs_int.mono' (hsec.mul hf_meas).restrict (Eventually.of_forall fun y ↦ ?_)
      simp [Real.norm_eq_abs]
    have hP_mono : (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        perezKernelP d αInf x y * h y) ≤ C_P * Mh x := by
      have hsub := setIntegral_mono_set hP_int_set (Eventually.of_forall fun y ↦ by
        dsimp only; rw [perezKernelP_def]; exact mul_nonneg (by positivity) (hh_nn y))
        (Eventually.of_forall (inter_subset_right (s := (hyperbolicBall d x)ᶜ)
          (t := globalPosInnerSet d x)))
      exact hsub.trans hP_le_set
    have hQ_mono : (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        perezKernelQ d αInf x y * h y) ≤ J x :=
      setIntegral_le_integral (hQ_y_int x) (Eventually.of_forall fun y ↦ by
        dsimp only; rw [perezKernelQ_def]; exact mul_nonneg (by positivity) (hh_nn y))
    have hint_bd : (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) * Real.exp (-‖x‖ ^ 2 / p x) ≤
        A_P * Mh x + A_Q * J x := by
      calc (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
              |gaussianRieszKernel d β x y| * |f y|) * Real.exp (-‖x‖ ^ 2 / p x)
          = ∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
              |gaussianRieszKernel d β x y| * |f y| * Real.exp (-‖x‖ ^ 2 / p x) :=
            (integral_mul_const _ _).symm
        _ ≤ ∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
              ((C_sm * C_w) * (perezKernelP d αInf x y * h y) +
                (C_lg * C_w) * (perezKernelQ d αInf x y * h y)) :=
            setIntegral_mono_on habs_exp_int hmaj_slice hset_meas fun y hy ↦ hker_pt x y hy
        _ = (C_sm * C_w) * (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
                perezKernelP d αInf x y * h y) +
              (C_lg * C_w) * (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
                perezKernelQ d αInf x y * h y) := by
            rw [integral_add (hP_int_slice.const_mul _) (hQ_int_slice.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (C_sm * C_w) * (C_P * Mh x) + (C_lg * C_w) * J x := by gcongr
        _ = A_P * Mh x + A_Q * J x := by dsimp [A_P, A_Q]; ring
    exact ⟨hkf_int, hint_bd⟩
  have houter_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) volume := by
    have h_ind_meas : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalPosInnerSet d r.1}.indicator
            (fun r ↦ |gaussianRieszKernel d β r.1 r.2| * |f r.2|) q) (volume.prod volume) :=
      (hk_meas.norm.mul hf_meas.norm.comp_snd).indicator (measurableSet_posInnerProd d)
    have hint_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) volume := by
      refine h_ind_meas.integral_prod_right'.congr (Eventually.of_forall fun x ↦ ?_)
      have hset_meas := measurableSet_posInnerSlice d x
      dsimp only
      have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
          {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalPosInnerSet d r.1}.indicator
            (fun r ↦ |gaussianRieszKernel d β r.1 r.2| * |f r.2|) (x, y)) =
          ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x).indicator
            (fun y ↦ |gaussianRieszKernel d β x y| * |f y|) := by
        ext y
        by_cases hy : y ∈ (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
            (show (x, y) ∈ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalPosInnerSet d r.1} from hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
            (show (x, y) ∉ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalPosInnerSet d r.1} from hy)]
      rw [hrew, integral_indicator hset_meas]
    exact ((hint_meas.aemeasurable.pow hp_meas.aemeasurable).aestronglyMeasurable).mul
      (measurable_gaussianDensity d).aestronglyMeasurable
  let G_dom : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    Real.pi ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ pMax *
      (max 1 (A_P ^ pMax) * Mh x ^ p x + max 1 (A_Q ^ pMax) * J x ^ p x)
  have hG_dom_int : Integrable G_dom volume :=
    ((hMh_int.const_mul _).add (hQ_x_int.const_mul _)).const_mul _
  have houter_pt_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x ≤ G_dom x := by
    filter_upwards [hae_x_int_and_pt] with x hx
    have hpx_pos : 0 < p x := hpMin_pos.trans_le (hbd x).1
    have hMh_nn : 0 ≤ Mh x := ENNReal.toReal_nonneg
    have hJ_nn : 0 ≤ J x := integral_nonneg fun y ↦ by
      rw [perezKernelQ_def]; exact mul_nonneg (by positivity) (hh_nn y)
    have hI_nn : 0 ≤ ∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y| :=
      setIntegral_nonneg (measurableSet_posInnerSlice d x) fun _ _ ↦ by positivity
    have hid_dens : (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x =
        Real.pi ^ (-(d : ℝ) / 2) *
          ((∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
            |gaussianRieszKernel d β x y| * |f y|) * Real.exp (-‖x‖ ^ 2 / p x)) ^ p x := by
      rw [gaussianDensity_def, Real.mul_rpow hI_nn (Real.exp_pos _).le, ← Real.exp_mul,
        div_mul_cancel₀ _ hpx_pos.ne']
      ring
    have hpow_sum : (A_P * Mh x + A_Q * J x) ^ p x ≤
        (2 : ℝ) ^ pMax * ((A_P * Mh x) ^ p x + (A_Q * J x) ^ p x) := by
      have hmax_sum : A_P * Mh x + A_Q * J x ≤ 2 * max (A_P * Mh x) (A_Q * J x) := by
        linarith [le_max_left (A_P * Mh x) (A_Q * J x), le_max_right (A_P * Mh x) (A_Q * J x)]
      have hmax_pow : max (A_P * Mh x) (A_Q * J x) ^ p x ≤
          (A_P * Mh x) ^ p x + (A_Q * J x) ^ p x := by
        rcases le_total (A_P * Mh x) (A_Q * J x) with h12 | h21
        · rw [max_eq_right h12]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ A_P * Mh x) (p x)]
        · rw [max_eq_left h21]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ A_Q * J x) (p x)]
      calc (A_P * Mh x + A_Q * J x) ^ p x
          ≤ (2 * max (A_P * Mh x) (A_Q * J x)) ^ p x :=
            Real.rpow_le_rpow (by positivity) hmax_sum hpx_pos.le
        _ = (2 : ℝ) ^ p x * max (A_P * Mh x) (A_Q * J x) ^ p x :=
            Real.mul_rpow zero_le_two (le_max_of_le_left (by positivity))
        _ ≤ (2 : ℝ) ^ pMax * ((A_P * Mh x) ^ p x + (A_Q * J x) ^ p x) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (hbd x).2) hmax_pow
              (by positivity) (by positivity)
    have hAP_pow : A_P ^ p x ≤ max 1 (A_P ^ pMax) := by
      by_cases h1 : 1 ≤ A_P
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (hbd x).2).trans (le_max_right _ _)
      · push Not at h1
        exact (Real.rpow_le_one (by positivity) h1.le hpx_pos.le).trans (le_max_left _ _)
    have hAQ_pow : A_Q ^ p x ≤ max 1 (A_Q ^ pMax) := by
      by_cases h1 : 1 ≤ A_Q
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (hbd x).2).trans (le_max_right _ _)
      · push Not at h1
        exact (Real.rpow_le_one (by positivity) h1.le hpx_pos.le).trans (le_max_left _ _)
    rw [hid_dens]
    calc Real.pi ^ (-(d : ℝ) / 2) *
          ((∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
            |gaussianRieszKernel d β x y| * |f y|) * Real.exp (-‖x‖ ^ 2 / p x)) ^ p x
        ≤ Real.pi ^ (-(d : ℝ) / 2) * (A_P * Mh x + A_Q * J x) ^ p x :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (mul_nonneg hI_nn (Real.exp_pos _).le) hx.2 hpx_pos.le)
            (Real.rpow_pos_of_pos Real.pi_pos _).le
      _ ≤ Real.pi ^ (-(d : ℝ) / 2) *
            ((2 : ℝ) ^ pMax * ((A_P * Mh x) ^ p x + (A_Q * J x) ^ p x)) :=
          mul_le_mul_of_nonneg_left hpow_sum (Real.rpow_pos_of_pos Real.pi_pos _).le
      _ = Real.pi ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ pMax *
            (A_P ^ p x * Mh x ^ p x + A_Q ^ p x * J x ^ p x) := by
          rw [Real.mul_rpow (by positivity) hMh_nn, Real.mul_rpow (by positivity) hJ_nn]; ring
      _ ≤ G_dom x := by
          dsimp [G_dom]
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right hAP_pow (Real.rpow_nonneg hMh_nn _))
            (mul_le_mul_of_nonneg_right hAQ_pow (Real.rpow_nonneg hJ_nn _))) (by positivity)
  have houter_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) volume := by
    refine hG_dom_int.mono' houter_meas ?_
    filter_upwards [houter_pt_ae] with x hx
    have hnn : 0 ≤ (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x :=
      mul_nonneg (Real.rpow_nonneg (setIntegral_nonneg (measurableSet_posInnerSlice d x)
        fun _ _ ↦ by positivity) _) (gaussianDensity_pos d x).le
    rwa [Real.norm_of_nonneg hnn]
  refine ⟨hae_x_int_and_pt.mono fun _ hx ↦ hx.1, houter_int, ?_⟩
  calc ∫ x : EuclideanSpace ℝ (Fin d),
        (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x
      ≤ ∫ x : EuclideanSpace ℝ (Fin d), G_dom x :=
        integral_mono_ae houter_int hG_dom_int houter_pt_ae
    _ = Real.pi ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ pMax *
          (max 1 (A_P ^ pMax) * (∫ x, Mh x ^ p x) + max 1 (A_Q ^ pMax) * ∫ x, J x ^ p x) := by
        dsimp [G_dom]
        rw [integral_const_mul, integral_add (hMh_int.const_mul _) (hQ_x_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ C_tot := by
        dsimp [C_tot]
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hMh_pow_le (by positivity))
          (mul_le_mul_of_nonneg_left hQ_le (by positivity))) (by positivity)

/-- **Global positive-inner-product ($b > 0$) potential modular bound**
(Section 2, lines 962–1065): for $d \ge 1$, $\beta \ge 1$,
$p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap LH_0(\mathbb{R}^d)$ with
$1 < p_{\min} \le p(x) \le p_{\max} < \infty$, and
$\int_{\mathbb{R}^d} |f(y)|^{p(y)} \gamma_d(dy) \le 1$,
$\int_{\mathbb{R}^d} \bigl(\int_{B_h(x)^c \cap E_x} |N_{\beta/2}(x, y)| |f(y)|\,dy\bigr)^{p(x)}
\gamma_d(dx) \le C$. -/
theorem global_pos_inner_potential_modular_bound (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 1 ≤ β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemPGammaInf p)
    (hloc : IsLocalLogHolder Set.univ p) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      AEStronglyMeasurable f volume →
      Integrable (fun y ↦ |f y| ^ p y * gaussianDensity d y) volume →
      (∫ y : EuclideanSpace ℝ (Fin d), |f y| ^ p y * gaussianDensity d y) ≤ 1 →
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin d),
        (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) ≤ C := by
  obtain ⟨C, hC, hmain⟩ :=
    global_pos_inner_modular_and_ae_integrable d hβ hpMin hpMax hp hloc hbd
  exact ⟨C, hC, fun f hf_meas hf_int hf_le1 ↦ (hmain f hf_meas hf_int hf_le1).2⟩

/-- **Global positive-inner-product ($b > 0$) potential boundedness** on
$L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$ (Section 2, lines 962–1075): for $d \ge 1$, $\beta \ge 1$,
and $p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \cap LH_0(\mathbb{R}^d)$ with
$1 < p_{\min} \le p(x) \le p_{\max} < \infty$, the operator `globalPosInnerOp d β` is a.e.
well-defined and bounded on `MeasureTheory.MemVarLp p · (gaussianMeasure d)`. -/
theorem global_pos_inner_potential_bounded (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 1 ≤ β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : MemPGammaInf p)
    (hloc : IsLocalLogHolder Set.univ p) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.MemVarLp p f (gaussianMeasure d) →
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
          (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x))) ∧
      MeasureTheory.MemVarLp p (globalPosInnerOp d β f) (gaussianMeasure d) ∧
      MeasureTheory.varLpNorm p (globalPosInnerOp d β f) (gaussianMeasure d) ≤
        C * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
  have hp_meas : Measurable p := (continuous_of_isLocalLogHolder hloc).measurable
  have hp_gm : MeasureTheory.IsBoundedExponent p (gaussianMeasure d) pMin pMax :=
    isBoundedExponent_gaussianMeasure hpMin.le hpMax hp_meas.aemeasurable hbd
  obtain ⟨C_mod, hC_mod, hmain⟩ :=
    global_pos_inner_modular_and_ae_integrable d hβ hpMin hpMax hp hloc hbd
  have hnorm_bd := varLpNorm_gaussianMeasure_homogeneous_le hp_gm (globalPosInnerOp d β)
    (fun f _ hf0 ↦ Eventually.of_forall fun x ↦ by
      rw [globalPosInnerOp_def]
      exact integral_eq_zero_of_ae (ae_restrict_of_ae (hf0.mono fun y hy ↦ by simp [hy])))
    (fun f hf ↦ globalPosInnerOp_aestronglyMeasurable β
      (aestronglyMeasurable_gaussianMeasure_iff.mp hf.1))
    (fun f r hr _ ↦ Eventually.of_forall fun x ↦ by
      rw [globalPosInnerOp_def, globalPosInnerOp_def]
      have heq : (fun y ↦ gaussianRieszKernel d β x y * f y) =
          (fun y ↦ r * (gaussianRieszKernel d β x y * (f y / r))) := by
        ext y; field_simp [hr.ne']
      rw [heq, integral_const_mul, abs_mul, abs_of_pos hr])
    (fun g hg_meas hg_int hg_le1 ↦ by
      obtain ⟨_, habs_int, habs_le⟩ := hmain g hg_meas hg_int hg_le1
      have hT_meas := globalPosInnerOp_aestronglyMeasurable β hg_meas
      have hpt : ∀ x, |globalPosInnerOp d β g x| ^ p x * gaussianDensity d x ≤
          (∫ y in (hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x,
            |gaussianRieszKernel d β x y| * |g y|) ^ p x * gaussianDensity d x := by
        intro x
        have hpx_nn : 0 ≤ p x := (zero_lt_one.trans hpMin).le.trans (hbd x).1
        refine mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) ?_ hpx_nn) (gaussianDensity_pos d x).le
        rw [globalPosInnerOp_def, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
        exact Eventually.of_forall fun y ↦ by dsimp only; rw [Real.norm_eq_abs, abs_mul]
      have hT_int : Integrable (fun x ↦ |globalPosInnerOp d β g x| ^ p x * gaussianDensity d x)
          volume := by
        refine habs_int.mono'
          ((hT_meas.norm.aemeasurable.pow hp_meas.aemeasurable).aestronglyMeasurable.mul
            (measurable_gaussianDensity d).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (gaussianDensity_pos d x).le)]
        exact hpt x
      exact ⟨hT_int, (integral_mono hT_int habs_int hpt).trans habs_le⟩)
  refine ⟨max 1 C_mod, by positivity, fun f hf ↦ ?_⟩
  have hint_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalPosInnerSet d x)) := by
    by_cases hf0 : MeasureTheory.varLpNorm p f (gaussianMeasure d) = 0
    · have hae0 : f =ᵐ[volume] 0 := ae_gaussianMeasure_iff.mp
        ((MeasureTheory.varLpNorm_eq_zero_iff_ae_eq_zero hp_gm hf).mp hf0)
      refine Eventually.of_forall fun x ↦ ?_
      exact (integrable_zero _ _ _).congr (ae_restrict_of_ae (hae0.mono fun y hy ↦ by simp [hy]))
    · set r : ℝ := MeasureTheory.varLpNorm p f (gaussianMeasure d)
      have hr_pos : 0 < r := lt_of_le_of_ne (MeasureTheory.varLpNorm_nonneg _ _ _) (Ne.symm hf0)
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y / r
      have hg_mem : MeasureTheory.MemVarLp p g (gaussianMeasure d) := by
        rw [show g = r⁻¹ • f from by ext y; simp [g, div_eq_mul_inv, mul_comm]]
        exact hf.const_smul hp_gm.ae_pos r⁻¹
      have hg_meas : AEStronglyMeasurable g volume :=
        aestronglyMeasurable_gaussianMeasure_iff.mp hg_mem.1
      have hg_rpow_int : Integrable (fun y ↦ |g y| ^ p y) (gaussianMeasure d) := by
        simpa only [Real.norm_eq_abs] using
          ((MeasureTheory.memVarLp_iff_integrable_rpow hp_gm).mp hg_mem).2
      have hg_int : Integrable (fun y ↦ |g y| ^ p y * gaussianDensity d y) volume := by
        rw [gaussianMeasure_def, integrable_withDensity_iff
          (measurable_gaussianDensity d).ennreal_ofReal] at hg_rpow_int
        · refine hg_rpow_int.congr (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [ENNReal.toReal_ofReal (gaussianDensity_pos d y).le, mul_comm]
        · exact ae_of_all _ fun y ↦ ENNReal.ofReal_lt_top
      have hg_mod_eq : MeasureTheory.varLpModular p g (gaussianMeasure d) =
          ∫ y, |g y| ^ p y * gaussianDensity d y :=
        varLpModular_gaussianMeasure_eq (fun y ↦ (zero_lt_one.trans hpMin).trans_le (hbd y).1)
          hp_meas.aemeasurable hg_meas hg_int
      have hg_mod_one : (∫ y, |g y| ^ p y * gaussianDensity d y) = 1 := by
        rw [← hg_mod_eq, ← MeasureTheory.varLpModular_div_varLpNorm_eq_one hp_gm hf hf0,
          MeasureTheory.varLpModular_def]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [g]; rw [Real.norm_eq_abs, abs_div, abs_of_pos hr_pos]; rfl
      refine (hmain g hg_meas hg_int hg_mod_one.le).1.mono fun x hx ↦ ?_
      have heq : (fun y ↦ gaussianRieszKernel d β x y * f y) =
          (fun y ↦ r * (gaussianRieszKernel d β x y * g y)) := by
        ext y; dsimp [g]; field_simp [hr_pos.ne']
      rw [heq]
      exact hx.const_mul r
  exact ⟨hint_ae, hnorm_bd f hf⟩

end GlobalPositiveInnerPotential

end Papers.arxiv_2208_11864
