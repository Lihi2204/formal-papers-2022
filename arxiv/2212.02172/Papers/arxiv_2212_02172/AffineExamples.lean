module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington,
   "Boundedness and compactness of weighted composition operators and monomial operators",
   arXiv:2212.02172, https://arxiv.org/abs/2212.02172, DOI:
   https://doi.org/10.1007/s00013-023-01909-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02172.AffineIndex

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Section 3 Affine-Index Examples ($T_1$, $T_2$, $T_3$)

Formalizes the three non-flat affine-index monomial operator examples $T_1 f(x) = f(x^2)$,
$T_2 f(x) = \int_0^x f(t^2)\,dt$, and $T_3 f(x) = \int_0^x t f(t^2)\,dt$ on $L^2(0, 1)$ from
Chalendar and Partington, *Boundedness and compactness of weighted composition operators and
monomial operators* (`arXiv:2212.02172v1`), Section 3 (`main.tex` lines 408–446) under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02172

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### 1. Operator $T_1$: $T_1 f(x) = f(x^2)$ (`main.tex:410, 415, 419, 422-423`) -/

/-- Pointwise formula for the composition operator $(T_1 f)(x) = f(x^2)$. -/
def opT1Fun (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f (x ^ 2)

/-- Definitional formula for `opT1Fun`. -/
theorem opT1Fun_def : opT1Fun = fun (f : ℝ → ℂ) (x : ℝ) ↦ f (x ^ 2) := by rfl

/-- Evaluation formula for `opT1Fun`. -/
@[simp]
theorem opT1Fun_apply (f : ℝ → ℂ) (x : ℝ) : opT1Fun f x = f (x ^ 2) := by rfl

/-- Monomial action $T_1(x^n) = x^{2n}$. -/
theorem opT1Fun_pow (n : ℕ) (x : ℝ) :
    opT1Fun (fun t : ℝ ↦ (t : ℂ) ^ n) x = (x : ℂ) ^ (2 * n) := by
  simp only [opT1Fun_apply, Complex.ofReal_pow]
  rw [← pow_mul, mul_comm]

/-- The witness function $x \mapsto x^{-1/3}$ belongs to $L^2(0, 1)$. -/
theorem memLp_neg_one_third :
    MemLp (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ (-(1 / 3 : ℂ)) else 0) 2 unitIntervalMeasure :=
  memLp_monomialFun (p := -(1 / 3 : ℂ)) (by norm_num)

/-- $T_1(x^{-1/3}) = x^{-2/3}$ does not belong to $L^2(0, 1)$, witnessing elementary unboundedness
of $T_1$. -/
theorem not_memLp_opT1Fun_neg_one_third :
    ¬ MemLp (opT1Fun (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ (-(1 / 3 : ℂ)) else 0)) 2
      unitIntervalMeasure := by
  intro hmem
  have hint_cc : IntegrableOn
      (fun x : ℝ ↦ ‖opT1Fun (fun t : ℝ ↦ if 0 < t then (t : ℂ) ^ (-(1 / 3 : ℂ)) else 0) x‖ ^ 2)
      (Icc (0 : ℝ) 1) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hint_oc : IntegrableOn
      (fun x : ℝ ↦ ‖opT1Fun (fun t : ℝ ↦ if 0 < t then (t : ℂ) ^ (-(1 / 3 : ℂ)) else 0) x‖ ^ 2)
      (Ioc (0 : ℝ) 1) volume := by
    rwa [← integrableOn_Icc_iff_integrableOn_Ioc]
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(4 / 3 : ℝ))) (Ioc (0 : ℝ) 1) volume := by
    refine hint_oc.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    have hx_pos : 0 < x := hx.1
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    simp only [opT1Fun_apply, ite_eq_left_iff.mpr (absurd hx2_pos)]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx2_pos]
    have hre : (-(1 / 3 : ℂ)).re = -(1 / 3 : ℝ) := by norm_num
    rw [hre, ← Real.rpow_natCast ((x ^ 2) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hx2_pos.le,
      ← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
    congr 1; norm_num
  let M : ℝ := ∫ x in Ioc (0 : ℝ) 1, x ^ (-(4 / 3 : ℝ))
  let K : ℝ := max 2 (M + 2)
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  let δ : ℝ := K⁻¹ ^ 3
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    have hK_inv : K⁻¹ ≤ 1 / 2 := (inv_anti₀ (by norm_num) hK_ge2).trans_eq (by norm_num)
    have h3 : K⁻¹ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hK_inv 3
    linarith
  have hmono : ∫ x in Ioc δ 1, x ^ (-(4 / 3 : ℝ)) ≤ M :=
    setIntegral_mono_set hint_rpow
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ Real.rpow_nonneg hx.1.le _)
      (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_left hδ_pos.le hx)
  have h0_not : (0 : ℝ) ∉ uIcc δ 1 := by
    rw [uIcc_of_le hδ_lt1.le]; exact fun h0 ↦ hδ_pos.not_ge h0.1
  have hval : ∫ x in Ioc δ 1, x ^ (-(4 / 3 : ℝ)) = 3 * (K - 1) := by
    rw [← intervalIntegral.integral_of_le hδ_lt1.le,
      integral_rpow (Or.inr ⟨by norm_num, h0_not⟩)]
    have hpow : δ ^ (-(4 / 3 : ℝ) + 1) = K := by
      have h1 : -(4 / 3 : ℝ) + 1 = -(1 / 3 : ℝ) := by norm_num
      rw [h1]
      dsimp only [δ]
      rw [← Real.rpow_natCast (K⁻¹) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
    rw [Real.one_rpow, hpow]
    ring
  have hMK : M + 2 ≤ K := le_max_right _ _
  linarith

/-- Associated affine composition symbol $\varphi_1(s) = 2s - 1/2$ for $T_1$. -/
def opT1SymbolPhi (s : ℂ) : ℂ :=
  2 * s - 1 / 2

/-- Definitional formula for `opT1SymbolPhi`. -/
theorem opT1SymbolPhi_def : opT1SymbolPhi = fun s : ℂ ↦ 2 * s - 1 / 2 := by rfl

/-- Evaluation formula for `opT1SymbolPhi`. -/
@[simp]
theorem opT1SymbolPhi_apply (s : ℂ) : opT1SymbolPhi s = 2 * s - 1 / 2 := by rfl

/-- `opT1SymbolPhi` coincides with `affineMonomialSymbolPhi 2 0`. -/
theorem opT1SymbolPhi_eq_affine : opT1SymbolPhi = affineMonomialSymbolPhi 2 0 := by
  ext s
  rw [opT1SymbolPhi_apply, affineMonomialSymbolPhi_apply]
  push_cast
  ring

/-- Interpolation identity $\varphi_1(n + 1/2) = 2n + 1/2$. -/
theorem opT1SymbolPhi_nat_add_half (n : ℕ) :
    opT1SymbolPhi ((n : ℂ) + 1 / 2) = 2 * (n : ℂ) + 1 / 2 := by
  rw [opT1SymbolPhi_apply]; ring

/-- $\varphi_1(s) = 2s - 1/2$ does not map $\mathbb{C}_+$ into itself. -/
theorem not_mapsTo_opT1SymbolPhi :
    ¬ MapsTo opT1SymbolPhi openRightHalfPlane openRightHalfPlane := by
  intro hmaps
  have hmem : (1 / 8 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have him := mem_openRightHalfPlane_iff.mp (hmaps hmem)
  simp only [opT1SymbolPhi_apply] at him
  norm_num at him

/-- `opT1SymbolPhi` is not a half-plane composition symbol. -/
theorem not_isHalfPlaneCompositionSymbol_opT1SymbolPhi :
    ¬ IsHalfPlaneCompositionSymbol opT1SymbolPhi :=
  fun hφ ↦ not_mapsTo_opT1SymbolPhi hφ.mapsTo

/-- No bounded linear operator $T$ on $L^2(0, 1)$ satisfies $T(x^n) = x^{2n}$. -/
theorem not_exists_monomialOperator_T1 :
    ¬ ∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
      IsAffineIndexMonomialOperator T (fun _ : ℕ ↦ (1 : ℂ)) 2 0 (by norm_num) (by norm_num) := by
  rintro ⟨T, hT⟩
  have hw : (1 / 8 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  let G : HalfPlaneH2Space := HalfPlaneH2Space.reproducingKernel (1 / 8 : ℂ)
  let F : HalfPlaneH2Space := (hardyConj T).adjoint G
  let m : ℂ → ℂ := fun s ↦ (2 * s - 3 / 8) / (s + 1)
  have hm_cont : ContinuousOn m closedRightHalfPlane := by
    refine (continuousOn_const.mul continuousOn_id |>.sub continuousOn_const).div
      (continuousOn_id.add continuousOn_const) fun s hs h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre; linarith [mem_closedRightHalfPlane_iff.mp hs]
  have hm_diff : DifferentiableOn ℂ m openRightHalfPlane := by
    refine (((differentiableOn_const 2).mul differentiableOn_id).sub
      (differentiableOn_const _)).div (differentiableOn_id.add (differentiableOn_const 1))
      fun s hs h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre; linarith [mem_openRightHalfPlane_iff.mp hs]
  have hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ 2 + 19 / 8 := fun s hs ↦ by
    have hs1 : s + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, one_re, zero_re] at hre; linarith [mem_openRightHalfPlane_iff.mp hs]
    have hsplit : m s = 2 - (19 / 8 : ℂ) / (s + 1) := by dsimp [m]; field_simp [hs1]; ring
    have hden : 1 ≤ ‖s + 1‖ := by
      calc (1 : ℝ) ≤ (s + 1).re := by simp; linarith [mem_openRightHalfPlane_iff.mp hs]
        _ ≤ ‖s + 1‖ := Complex.re_le_norm _
    rw [hsplit]
    calc ‖(2 : ℂ) - (19 / 8 : ℂ) / (s + 1)‖
        ≤ ‖(2 : ℂ)‖ + ‖(19 / 8 : ℂ) / (s + 1)‖ := norm_sub_le _ _
      _ = 2 + (19 / 8) / ‖s + 1‖ := by rw [norm_div]; norm_num
      _ ≤ 2 + (19 / 8) / 1 := by gcongr
      _ = 2 + 19 / 8 := by ring
  have hsm0 : IsInHalfPlaneSmirnov (fun s : ℂ ↦ m s * HalfPlaneH2Space.canonicalExt F s) :=
    (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt F).mul_of_continuousOn_of_norm_le
      hm_cont hm_diff hm_le
  have hsm1 : IsInHalfPlaneSmirnov
      (HalfPlaneH2Space.canonicalExt (HalfPlaneH2Space.reproducingKernel 1)) :=
    HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt _
  have h1_open : (1 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have heq_open : EqOn (fun s : ℂ ↦ m s * HalfPlaneH2Space.canonicalExt F s)
      (HalfPlaneH2Space.canonicalExt (HalfPlaneH2Space.reproducingKernel 1))
      openRightHalfPlane := by
    refine eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq hsm0 hsm1
      (fun m n h ↦ by
        have hre := congrArg Complex.re h
        simp only [add_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat, add_left_inj,
          Nat.cast_inj] at hre
        exact hre)
      not_isHalfPlaneBlaschkeSeq_nat_add_half
      (fun n ↦ by
        rw [mem_openRightHalfPlane_iff]
        simp only [add_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat]; positivity)
      (fun n ↦ ?_)
    have hn_mem : ((n : ℂ) + 1 / 2) ∈ openRightHalfPlane := by
      rw [mem_openRightHalfPlane_iff]
      simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat]; positivity
    have hp_mem : star (((2 * (n : ℝ) + 0 : ℝ) : ℂ)) + 1 / 2 ∈ openRightHalfPlane := by
      rw [mem_openRightHalfPlane_iff]
      simp only [add_re, star_def, conj_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [ofReal_natCast]
    rw [HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane F hn_mem,
      HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hn_mem,
      hardyConj_adjoint_eval_nat_add_half ((isAffineIndexMonomialOperator_iff.mp hT) n),
      HalfPlaneH2Space.reproducingKernel_eval hw hp_mem,
      HalfPlaneH2Space.reproducingKernel_eval h1_open hn_mem,
      star_one, one_mul]
    have hden1 : 2 * ((n : ℂ) + 1 / 2) - 3 / 8 ≠ 0 := fun h0 ↦ by
      rw [show (3 / 8 : ℂ) = ((3 / 8 : ℝ) : ℂ) by norm_num] at h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_re, natCast_re,
        one_div, inv_re, normSq_ofNat, ofReal_re, zero_re] at hre
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hden2 : star (((2 * (n : ℝ) + 0 : ℝ) : ℂ)) + 1 / 2 + star (1 / 8 : ℂ) =
        2 * ((n : ℂ) + 1 / 2) - 3 / 8 := by
      simp only [Complex.star_def]
      rw [Complex.conj_ofReal, show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num,
        Complex.conj_ofReal]
      push_cast; ring
    rw [hden2]
    dsimp [m]
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hden1, one_div]
  have hs0 : (3 / 16 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have hval := heq_open hs0
  dsimp only at hval
  have hm0 : m (3 / 16 : ℂ) = 0 := by dsimp [m]; norm_num
  rw [hm0, zero_mul, HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hs0,
    HalfPlaneH2Space.reproducingKernel_eval h1_open hs0] at hval
  norm_num at hval

/-! ### 2. Operator $T_2$: $T_2 f(x) = \int_0^x f(t^2)\,dt$ (`main.tex:411, 415, 425-437`) -/

/-- Monomial action $T_2(x^n) = \int_0^x (t^2)^n\,dt = \frac{x^{2n+1}}{2n+1}$. -/
theorem integral_sq_pow_unitInterval (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioc 0 x, ((t : ℂ) ^ 2) ^ n) = (x : ℂ) ^ (2 * n + 1) / (2 * (n : ℂ) + 1) := by
  have heq : (fun t : ℝ ↦ ((t : ℂ) ^ 2) ^ n) = fun t : ℝ ↦ ((t ^ (2 * n) : ℝ) : ℂ) := by
    ext t; rw [← pow_mul, ← Complex.ofReal_pow]
  rw [heq, integral_complex_ofReal, ← intervalIntegral.integral_of_le hx, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Complex.ofReal_div, Complex.ofReal_pow]
  push_cast
  ring

/-- Repaired $L^2(0, 1)$ blow-up witness $f(t) = \mathbf{1}_{(0, 1/2)}(t) / (\sqrt{t}\log t)$ for
$T_2$. -/
def opT2WitnessFun (t : ℝ) : ℂ :=
  if 0 < t ∧ t < 1 / 2 then (((Real.sqrt t * Real.log t)⁻¹ : ℝ) : ℂ) else 0

/-- Definitional formula for `opT2WitnessFun`. -/
theorem opT2WitnessFun_def :
    opT2WitnessFun = fun t : ℝ ↦
      if 0 < t ∧ t < 1 / 2 then (((Real.sqrt t * Real.log t)⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- Evaluation formula for `opT2WitnessFun`. -/
@[simp]
theorem opT2WitnessFun_apply (t : ℝ) :
    opT2WitnessFun t =
      if 0 < t ∧ t < 1 / 2 then (((Real.sqrt t * Real.log t)⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- `opT2WitnessFun` belongs to $L^2(0, 1)$ because
$\int_0^{1/2} \frac{dt}{t (\log t)^2} = \frac{1}{\log 2} < \infty$. -/
theorem memLp_opT2WitnessFun : MemLp opT2WitnessFun 2 unitIntervalMeasure := by
  have hmeas : Measurable opT2WitnessFun := by
    have heq : opT2WitnessFun = (Ioo (0 : ℝ) (1 / 2)).indicator
        (fun t : ℝ ↦ (((Real.sqrt t * Real.log t)⁻¹ : ℝ) : ℂ)) := by
      ext t
      rw [opT2WitnessFun_apply]
      by_cases ht : 0 < t ∧ t < 1 / 2
      · rw [indicator_of_mem (mem_Ioo.mpr ht), ite_eq_left_iff.mpr (absurd ht)]
      · rw [indicator_of_notMem (mt mem_Ioo.mp ht), ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    rw [heq]
    exact (Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_sqrt.measurable.mul Real.measurable_log).inv)).indicator
      measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    MeasureTheory.setLIntegral_congr Ioc_ae_eq_Icc.symm]
  let g : ℝ → ℝ := fun t ↦ (t * (Real.log t) ^ 2)⁻¹
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ) \ {1}) := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have ht_ne1 : t ≠ 1 := ht.2
    have hlog_ne : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht_pos ht_ne1
    have hmul_ne : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht_pos.ne' (pow_ne_zero 2 hlog_ne)
    exact (continuousAt_id.mul ((Real.continuousAt_log ht_pos.ne').pow 2)).inv₀
      hmul_ne |>.continuousWithinAt
  have hg_sub_int : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∫ t in Ioc δ (1 / 2), g t ≤ (Real.log 2)⁻¹ := by
    intro δ hδ0 hδ1
    have hderiv : ∀ t ∈ uIcc δ (1 / 2),
        HasDerivAt (fun y : ℝ ↦ -(Real.log y)⁻¹) (g t) t := fun t ht ↦ by
      rw [uIcc_of_le hδ1.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ0 ht.1
      have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 (by norm_num)
      have hlog_ne : Real.log t ≠ 0 := (Real.log_neg ht_pos ht_lt1).ne
      have hd := (Real.hasDerivAt_log ht_pos.ne').inv hlog_ne
      refine hd.neg.congr_deriv ?_
      dsimp only [g]
      field_simp [ht_pos.ne', hlog_ne]
    have hcont_sub : ContinuousOn g (uIcc δ (1 / 2)) := by
      rw [uIcc_of_le hδ1.le]
      exact hg_cont.mono fun t ht ↦
        ⟨lt_of_lt_of_le hδ0 ht.1, (lt_of_le_of_lt ht.2 (by norm_num)).ne⟩
    rw [← intervalIntegral.integral_of_le hδ1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_sub.intervalIntegrable]
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog_δ : Real.log δ < 0 := Real.log_neg hδ0 (lt_trans hδ1 (by norm_num))
    rw [hlog_half, inv_neg, neg_neg, sub_neg_eq_add]
    linarith [inv_neg''.mpr hlog_δ]
  let s : ℕ → Set ℝ := fun n ↦ Ioc (1 / ((n : ℝ) + 3)) (1 / 2)
  have hs_dir : Directed (· ⊆ ·) s :=
    Monotone.directed_le (fun _ _ hmn ↦ Ioc_subset_Ioc_left (by gcongr))
  have hs_union : ⋃ n : ℕ, s n = Ioc (0 : ℝ) (1 / 2) := by
    ext t
    simp only [mem_iUnion, s, mem_Ioc]
    constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (by positivity) h1, h2⟩
    · rintro ⟨ht0, ht2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
      refine ⟨n, ?_, ht2⟩
      have hn1 : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
      exact hn1.trans_lt hn
  have hlint_half : ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (g t) ≤
      ENNReal.ofReal ((Real.log 2)⁻¹) := by
    rw [← hs_union, MeasureTheory.setLIntegral_iUnion_of_directed _ hs_dir]
    refine iSup_le fun n ↦ ?_
    have hδ0 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    have hδ1 : 1 / ((n : ℝ) + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcont_n : ContinuousOn g (Icc (1 / ((n : ℝ) + 3)) (1 / 2)) :=
      hg_cont.mono fun t ht ↦ ⟨lt_of_lt_of_le hδ0 ht.1, (lt_of_le_of_lt ht.2 (by norm_num)).ne⟩
    have hint_n : IntegrableOn g (s n) volume := by
      rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      exact hcont_n.integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        dsimp only [g]; have : 0 < t := lt_trans hδ0 ht.1; positivity)]
    exact ENNReal.ofReal_le_ofReal (hg_sub_int _ hδ0 hδ1)
  have hle_ind : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖opT2WitnessFun t‖ ^ 2) ≤
      ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (g t) := by
    rw [← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator (s := Ioc (0 : ℝ) (1 / 2)) measurableSet_Ioc]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ Ioc (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem ht]
      by_cases ht_lt : t < 1 / 2
      · have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
        rw [indicator_of_mem ht1]
        have hpt : ‖opT2WitnessFun t‖ ^ 2 = g t := by
          rw [opT2WitnessFun_apply, ite_eq_left_iff.mpr (absurd ⟨ht.1, ht_lt⟩),
            Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, Real.sq_sqrt ht.1.le]
        rw [hpt]
      · have ht_eq : t = 1 / 2 := le_antisymm ht.2 (not_lt.mp ht_lt)
        by_cases ht1 : t ∈ Ioc (0 : ℝ) 1
        · rw [indicator_of_mem ht1, opT2WitnessFun_apply,
            ite_eq_right_iff.mpr (fun h ↦ by rw [ht_eq] at h; exact absurd h.2 (lt_irrefl _))]
          simp
        · rw [indicator_of_notMem ht1]; exact zero_le
    · have hnot : ¬ (0 < t ∧ t < 1 / 2) := fun h ↦ ht ⟨h.1, h.2.le⟩
      by_cases ht1 : t ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem ht1, indicator_of_notMem ht, opT2WitnessFun_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        simp
      · rw [indicator_of_notMem ht1, indicator_of_notMem ht]
  exact hle_ind.trans_lt (hlint_half.trans_lt ENNReal.ofReal_lt_top)

/-- For every $x > 0$, $t \mapsto f(t^2)$ is not integrable on $(0, x)$ for $f =$
`opT2WitnessFun`, witnessing unboundedness of $T_2$. -/
theorem not_integrableOn_opT2WitnessFun_sq (x : ℝ) (hx : 0 < x) :
    ¬ IntegrableOn (fun t : ℝ ↦ opT2WitnessFun (t ^ 2)) (Ioc 0 x) volume := by
  intro hint
  let m : ℝ := min x (1 / 2)
  have hm_pos : 0 < m := lt_min hx (by norm_num)
  have hm_le_x : m ≤ x := min_le_left _ _
  have hm_le_half : m ≤ 1 / 2 := min_le_right _ _
  have hint_m : IntegrableOn (fun t : ℝ ↦ ‖opT2WitnessFun (t ^ 2)‖) (Ioc 0 m) volume :=
    (hint.mono_set (Ioc_subset_Ioc_right hm_le_x)).norm
  let M : ℝ := ∫ t in Ioc 0 m, ‖opT2WitnessFun (t ^ 2)‖
  let L : ℝ := max 1 (2 * M + Real.log (-Real.log m) + 1)
  let δ : ℝ := min (m / 2) (Real.exp (-Real.exp L))
  have hδ_pos : 0 < δ := lt_min (half_pos hm_pos) (Real.exp_pos _)
  have hδ_lt_m : δ < m := (min_le_left _ _).trans_lt (half_lt_self hm_pos)
  have hpt : ∀ t ∈ Icc δ m, ‖opT2WitnessFun (t ^ 2)‖ = -(2 * t * Real.log t)⁻¹ := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    have ht_le_half : t ≤ 1 / 2 := ht.2.trans hm_le_half
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have ht2_lt : t ^ 2 < 1 / 2 := by nlinarith
    have hlog_neg : Real.log t < 0 :=
      Real.log_neg ht_pos (lt_of_le_of_lt ht_le_half (by norm_num))
    rw [opT2WitnessFun_apply, ite_eq_left_iff.mpr (absurd ⟨ht2_pos, ht2_lt⟩), Complex.norm_real,
      Real.norm_eq_abs, Real.sqrt_sq ht_pos.le, Real.log_pow, Nat.cast_ofNat]
    have hprod_neg : t * (2 * Real.log t) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
    rw [abs_inv, abs_of_neg hprod_neg, ← neg_inv]
    congr 1; ring
  have hderiv : ∀ t ∈ uIcc δ m,
      HasDerivAt (fun y : ℝ ↦ -(1 / 2) * Real.log (-Real.log y))
        (-(2 * t * Real.log t)⁻¹) t := fun t ht ↦ by
    rw [uIcc_of_le hδ_lt_m.le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    have ht_lt1 : t < 1 := lt_of_le_of_lt (ht.2.trans hm_le_half) (by norm_num)
    have hlog_neg : Real.log t < 0 := Real.log_neg ht_pos ht_lt1
    have h1 := (Real.hasDerivAt_log ht_pos.ne').neg
    have h2 := (Real.hasDerivAt_log (neg_pos.mpr hlog_neg).ne').comp t h1
    refine (h2.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    field_simp [ht_pos.ne', hlog_neg.ne]
  have hcont : ContinuousOn (fun t : ℝ ↦ -(2 * t * Real.log t)⁻¹) (uIcc δ m) := fun t ht ↦ by
    rw [uIcc_of_le hδ_lt_m.le] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    have ht_lt1 : t < 1 := lt_of_le_of_lt (ht.2.trans hm_le_half) (by norm_num)
    have hlog_ne : Real.log t ≠ 0 := (Real.log_neg ht_pos ht_lt1).ne
    have hmul_ne : 2 * t * Real.log t ≠ 0 := mul_ne_zero (by positivity) hlog_ne
    exact ((continuousAt_const.mul continuousAt_id |>.mul (Real.continuousAt_log ht_pos.ne')).inv₀
      hmul_ne).neg.continuousWithinAt
  have hint_eq : ∫ t in Ioc δ m, ‖opT2WitnessFun (t ^ 2)‖ =
      (1 / 2 : ℝ) * (Real.log (-Real.log δ) - Real.log (-Real.log m)) := by
    have hcongr : ∫ t in Ioc δ m, ‖opT2WitnessFun (t ^ 2)‖ =
        ∫ t in Ioc δ m, -(2 * t * Real.log t)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hpt t ⟨ht.1.le, ht.2⟩
    rw [hcongr, ← intervalIntegral.integral_of_le hδ_lt_m.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    ring
  have hmono : ∫ t in Ioc δ m, ‖opT2WitnessFun (t ^ 2)‖ ≤ M :=
    setIntegral_mono_set hint_m (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_left hδ_pos.le hx)
  have hlog_δ : L ≤ Real.log (-Real.log δ) := by
    have hδ_le : δ ≤ Real.exp (-Real.exp L) := min_le_right _ _
    have h1 : Real.log δ ≤ -Real.exp L := by
      have := Real.log_le_log hδ_pos hδ_le
      rwa [Real.log_exp] at this
    have h2 : Real.exp L ≤ -Real.log δ := by linarith
    have := Real.log_le_log (Real.exp_pos L) h2
    rwa [Real.log_exp] at this
  have hL_ge2 : 2 * M + Real.log (-Real.log m) + 1 ≤ L := le_max_right _ _
  linarith

/-- Associated affine composition symbol $\varphi_2(s) = 2s + 1/2$ for $T_2$. -/
def opT2SymbolPhi (s : ℂ) : ℂ :=
  2 * s + 1 / 2

/-- Definitional formula for `opT2SymbolPhi`. -/
theorem opT2SymbolPhi_def : opT2SymbolPhi = fun s : ℂ ↦ 2 * s + 1 / 2 := by rfl

/-- Evaluation formula for `opT2SymbolPhi`. -/
@[simp]
theorem opT2SymbolPhi_apply (s : ℂ) : opT2SymbolPhi s = 2 * s + 1 / 2 := by rfl

/-- `opT2SymbolPhi` coincides with `affineMonomialSymbolPhi 2 1`. -/
theorem opT2SymbolPhi_eq_affine : opT2SymbolPhi = affineMonomialSymbolPhi 2 1 := by
  ext s
  rw [opT2SymbolPhi_apply, affineMonomialSymbolPhi_apply]
  push_cast
  ring

/-- Interpolation identity $\varphi_2(n + 1/2) = 2n + 3/2$. -/
theorem opT2SymbolPhi_nat_add_half (n : ℕ) :
    opT2SymbolPhi ((n : ℂ) + 1 / 2) = 2 * (n : ℂ) + 3 / 2 := by
  rw [opT2SymbolPhi_apply]; ring

/-- `opT2SymbolPhi` is a half-plane composition symbol. -/
theorem isHalfPlaneCompositionSymbol_opT2SymbolPhi :
    IsHalfPlaneCompositionSymbol opT2SymbolPhi := by
  rw [opT2SymbolPhi_eq_affine, isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff]
  exact ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩

/-- Associated Smirnov weight $h_2(s) = (2s)^{-1}$ for $T_2$. -/
def opT2SymbolH (s : ℂ) : ℂ :=
  (2 * s)⁻¹

/-- Definitional formula for `opT2SymbolH`. -/
theorem opT2SymbolH_def : opT2SymbolH = fun s : ℂ ↦ (2 * s)⁻¹ := by rfl

/-- Evaluation formula for `opT2SymbolH`. -/
@[simp]
theorem opT2SymbolH_apply (s : ℂ) : opT2SymbolH s = (2 * s)⁻¹ := by rfl

/-- Interpolation identity $h_2(n + 1/2) = \overline{(2n + 1)^{-1}}$. -/
theorem opT2SymbolH_nat_add_half (n : ℕ) :
    opT2SymbolH ((n : ℂ) + 1 / 2) = star ((2 * (n : ℂ) + 1)⁻¹) := by
  rw [opT2SymbolH_apply]
  have hreal : 2 * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  congr 1; push_cast; ring

/-- $h_2(s) = (2s)^{-1}$ belongs to the right half-plane Smirnov class `IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_opT2SymbolH : IsInHalfPlaneSmirnov opT2SymbolH := by
  have hs_ne : ∀ s ∈ openRightHalfPlane, s ≠ 0 := fun s hs h0 ↦ by
    have hre := mem_openRightHalfPlane_iff.mp hs; rw [h0, zero_re] at hre; linarith
  have hdiff : DifferentiableOn ℂ opT2SymbolH openRightHalfPlane := by
    rw [opT2SymbolH_def]
    exact ((differentiableOn_const 2).mul differentiableOn_id).inv
      fun s hs ↦ mul_ne_zero (by norm_num) (hs_ne s hs)
  have hlim : ∀ᵐ ω : ℝ, Tendsto (fun η : ℝ ↦ opT2SymbolH ((η : ℂ) + I * (ω : ℂ)))
      (𝓝[>] 0) (𝓝 (opT2SymbolH (I * (ω : ℂ)))) := by
    have hne0 : ∀ᵐ ω : ℝ, ω ≠ 0 := by
      rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton, Real.volume_singleton]
    filter_upwards [hne0] with ω hω
    have hne_c : 2 * (I * (ω : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
    have hpt : Tendsto (fun η : ℝ ↦ (η : ℂ) + I * (ω : ℂ)) (𝓝[>] 0) (𝓝 (I * (ω : ℂ))) := by
      have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using h0.add tendsto_const_nhds
    rw [opT2SymbolH_def]
    exact (tendsto_const_nhds.mul hpt).inv₀ hne_c
  have h1_open : (1 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have hbound : HasHalfPlaneVerticalL2Bound
      (fun s : ℂ ↦ s ^ 1 * opT2SymbolH s / (s + 1) ^ 1) := by
    refine ((HalfPlaneH2Space.hasHalfPlaneVerticalL2Bound_eval
      (HalfPlaneH2Space.reproducingKernel 1)).smul (2 : ℂ)⁻¹).congr fun s hs ↦ ?_
    dsimp only
    rw [HalfPlaneH2Space.reproducingKernel_eval h1_open hs, star_one, pow_one, pow_one,
      opT2SymbolH_apply]
    have hs0 := hs_ne s hs
    have hs1 : s + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, one_re, zero_re] at hre; linarith [mem_openRightHalfPlane_iff.mp hs]
    field_simp [hs0, hs1]
  exact IsInHalfPlaneSmirnov.of_ae_tendsto_of_rational_hasHalfPlaneVerticalL2Bound
    hdiff hlim hbound

private lemma not_integrableOn_opT2SymbolH_sq {b : ℝ} (hb : 0 < b) :
    ¬ IntegrableOn (fun ω : ℝ ↦ ‖opT2SymbolH (I * (ω : ℂ))‖ ^ 2) (Ioc 0 b) volume := by
  intro hint_oc
  let M : ℝ := ∫ ω in Ioc 0 b, ‖opT2SymbolH (I * (ω : ℂ))‖ ^ 2
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  let δ : ℝ := min (b / 2) (4 * (M + (4 * b)⁻¹ + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hmono : ∫ ω in Ioc δ b, ‖opT2SymbolH (I * (ω : ℂ))‖ ^ 2 ≤ M :=
    setIntegral_mono_set hint_oc (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_left hδ_pos.le hx)
  have hpt : ∀ ω ∈ Ioc δ b,
      ‖opT2SymbolH (I * (ω : ℂ))‖ ^ 2 = (1 / 4 : ℝ) * ω ^ (-2 : ℝ) := fun ω hω ↦ by
    have hω_pos : 0 < ω := lt_trans hδ_pos hω.1
    rw [opT2SymbolH_apply, norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hω_pos, show ‖(2 : ℂ)‖ = 2 by norm_num, one_mul,
      Real.rpow_neg hω_pos.le, Real.rpow_two]
    ring
  have h0_not : (0 : ℝ) ∉ uIcc δ b := by
    rw [uIcc_of_le hδ_lt.le]; exact fun h0 ↦ hδ_pos.not_ge h0.1
  have hval : ∫ ω in Ioc δ b, ‖opT2SymbolH (I * (ω : ℂ))‖ ^ 2 = (4 * δ)⁻¹ - (4 * b)⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, ← intervalIntegral.integral_of_le hδ_lt.le,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, h0_not⟩),
      show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp [hδ_pos.ne', hb.ne']
    ring
  have hinv_le : M + (4 * b)⁻¹ + 1 ≤ (4 * δ)⁻¹ := by
    have hδ_le : δ ≤ (4 * (M + (4 * b)⁻¹ + 1))⁻¹ := min_le_right _ _
    have h4 : 4 * (M + (4 * b)⁻¹ + 1) ≤ δ⁻¹ :=
      (le_inv_comm₀ hδ_pos (by positivity)).mp hδ_le
    rw [mul_inv 4 δ]
    linarith
  linarith

/-- $|h_2(iy)|^2 = (4y^2)^{-1}$ is not locally integrable near $y = 0$, so `opT2SymbolH` fails
`HasUniformUnitIntervalL2Bound`. -/
theorem not_hasUniformUnitIntervalL2Bound_opT2SymbolH :
    ¬ HasUniformUnitIntervalL2Bound opT2SymbolH := by
  intro hbound
  have hint_cc := (hasUniformUnitIntervalL2Bound_iff.mp hbound).1 0
  rw [zero_add, integrableOn_Icc_iff_integrableOn_Ioc] at hint_cc
  exact not_integrableOn_opT2SymbolH_sq zero_lt_one hint_cc

/-- For $T_2$, the Carleson square $Q_{0, 1}$ has infinite $\mu_{h_2, \varphi_2}$-measure. -/
theorem weightedCompMeasure_opT2_carlesonSquare_eq_top :
    weightedCompMeasure opT2SymbolH opT2SymbolPhi (halfPlaneCarlesonSquare 0 1) = ⊤ := by
  rw [opT2SymbolPhi_eq_affine,
    weightedCompMeasure_affine_carlesonSquare_of_le opT2SymbolH (by norm_num) (by norm_num)
      (by norm_num)]
  by_contra hlt
  have hfin : (∫⁻ ω in Icc ((0 - 1 : ℝ) / 2) ((0 + 1 : ℝ) / 2),
      ENNReal.ofReal (‖opT2SymbolH (I * (ω : ℂ))‖ ^ 2)) < ⊤ :=
    lt_top_iff_ne_top.mpr hlt
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ ‖opT2SymbolH (I * (ω : ℂ))‖ ^ 2)
      (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) :=
    (isInHalfPlaneSmirnov_opT2SymbolH.aestronglyMeasurable_boundary.norm.pow 2).restrict
  have hint_half : IntegrableOn (fun ω : ℝ ↦ ‖opT2SymbolH (I * (ω : ℂ))‖ ^ 2)
      (Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    convert hfin using 2
    norm_num
  exact not_integrableOn_opT2SymbolH_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (hint_half.mono_set fun ω hω ↦ ⟨by linarith [hω.1], hω.2⟩)

/-- $\mu_{h_2, \varphi_2}$ is not a half-plane Carleson measure. -/
theorem not_isHalfPlaneCarlesonMeasure_opT2 :
    ¬ IsHalfPlaneCarlesonMeasure (weightedCompMeasure opT2SymbolH opT2SymbolPhi) := by
  intro hμ
  obtain ⟨C, hC⟩ := isHalfPlaneCarlesonMeasure_iff.mp hμ
  have hsq := (isHalfPlaneCarlesonMeasureWith_iff.mp hC).2 (t := 0) (L := 1) zero_lt_one
  rw [weightedCompMeasure_opT2_carlesonSquare_eq_top] at hsq
  exact ne_of_lt
    (lt_of_le_of_lt hsq (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)) rfl

/-- No bounded linear operator $T$ on $L^2(0, 1)$ satisfies
$T(x^n) = (2n + 1)^{-1} x^{2n + 1}$. -/
theorem not_exists_monomialOperator_T2 :
    ¬ ∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
      IsAffineIndexMonomialOperator T (fun n : ℕ ↦ (2 * (n : ℂ) + 1)⁻¹) 2 1
        (by norm_num) (by norm_num) := by
  rw [exists_affineIndexMonomialOperator_iff_hasUniformUnitIntervalL2Bound
    (by norm_num) (by norm_num) isInHalfPlaneSmirnov_opT2SymbolH opT2SymbolH_nat_add_half]
  exact not_hasUniformUnitIntervalL2Bound_opT2SymbolH

/-! ### 3. Operator $T_3$: $T_3 f(x) = \int_0^x t f(t^2)\,dt$ (`main.tex:412, 416, 439-445`) -/

/-- Pointwise formula for the compact integral operator $(T_3 f)(x) = \int_0^x t f(t^2)\,dt$. -/
def opT3Fun (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioc 0 x, (t : ℂ) * f (t ^ 2)

/-- Definitional formula for `opT3Fun`. -/
theorem opT3Fun_def :
    opT3Fun = fun (f : ℝ → ℂ) (x : ℝ) ↦ ∫ t in Ioc 0 x, (t : ℂ) * f (t ^ 2) := by rfl

/-- Evaluation formula for `opT3Fun`. -/
@[simp]
theorem opT3Fun_apply (f : ℝ → ℂ) (x : ℝ) :
    opT3Fun f x = ∫ t in Ioc 0 x, (t : ℂ) * f (t ^ 2) := by rfl

/-- Monomial action $T_3(x^n) = \int_0^x t (t^2)^n\,dt = \frac{x^{2n+2}}{2n+2}$. -/
theorem opT3Fun_pow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    opT3Fun (fun t : ℝ ↦ (t : ℂ) ^ n) x = (x : ℂ) ^ (2 * n + 2) / (2 * (n : ℂ) + 2) := by
  rw [opT3Fun_apply]
  have heq : (fun t : ℝ ↦ (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ n) =
      fun t : ℝ ↦ ((t ^ (2 * n + 1) : ℝ) : ℂ) := by
    ext t
    rw [Complex.ofReal_pow, Complex.ofReal_pow, ← pow_mul, ← pow_succ']
  rw [heq, integral_complex_ofReal, ← intervalIntegral.integral_of_le hx, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Complex.ofReal_div, Complex.ofReal_pow]
  push_cast
  ring

private lemma image_sq_Ioo {x : ℝ} (hx : 0 ≤ x) :
    (fun t : ℝ ↦ t ^ 2) '' Ioo 0 x = Ioo 0 (x ^ 2) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, htx⟩, rfl⟩
      exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
    · rintro ⟨hu0, hux⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
      exact (Real.sqrt_lt' hx_pos).mpr hux

private lemma injOn_sq_nonneg {s : Set ℝ} (hs : ∀ t ∈ s, 0 ≤ t) :
    InjOn (fun t : ℝ ↦ t ^ 2) s := fun a ha b hb hab ↦ by
  have := congrArg Real.sqrt hab
  rwa [Real.sqrt_sq (hs a ha), Real.sqrt_sq (hs b hb)] at this

private lemma hasDerivWithinAt_sq_set (s : Set ℝ) :
    ∀ t ∈ s, HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * t) s t := fun t _ ↦
  (hasDerivAt_pow 2 t).hasDerivWithinAt.congr_deriv (by ring)

private lemma quasiMeasurePreserving_sq_Ioc :
    QuasiMeasurePreserving (fun t : ℝ ↦ t ^ 2)
      (volume.restrict (Ioc 0 1)) unitIntervalMeasure := by
  refine ⟨(continuous_pow 2).measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs_meas hs ↦ ?_⟩
  rw [Measure.map_apply (continuous_pow 2).measurable hs_meas]
  have hIoo : (volume.restrict (Ioo (0 : ℝ) 1)) s = 0 := by
    rw [Measure.restrict_apply hs_meas]
    rw [Measure.restrict_apply hs_meas] at hs
    exact measure_mono_null (Set.inter_subset_inter_right s Ioo_subset_Icc_self) hs
  have hlint : ∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal |2 * t| * s.indicator 1 (t ^ 2) = 0 := by
    rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (hasDerivWithinAt_sq_set _) (injOn_sq_nonneg fun _ ht ↦ ht.1.le) (s.indicator 1),
      image_sq_Ioo zero_le_one, one_pow, lintegral_indicator_one hs_meas]
    exact hIoo
  have hae0 := (lintegral_eq_zero_iff
    ((((continuous_const.mul continuous_id).abs).measurable.ennreal_ofReal).mul
      ((measurable_one.indicator hs_meas).comp (continuous_pow 2).measurable))).mp hlint
  have hae_notMem : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ^ 2 ∉ s := by
    filter_upwards [hae0, ae_restrict_mem measurableSet_Ioo] with t ht hmem hts
    dsimp only [Pi.mul_apply, Function.comp_def, Pi.zero_apply, id_eq] at ht
    rw [Set.indicator_of_mem hts, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at ht
    linarith [abs_pos.mpr (show 2 * t ≠ 0 by linarith [hmem.1])]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hzero := ae_iff.mp hae_notMem
  simp only [not_not] at hzero
  exact hzero

/-- For $f \in L^2(0, 1)$ and $x \in [0, 1]$, the integrand $t \mapsto t f(t^2)$ is integrable
on $(0, x]$. -/
theorem integrableOn_opT3_integrand {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) * f (t ^ 2)) (Ioc 0 x) volume := by
  have hmeas_1 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) * f (t ^ 2))
      (volume.restrict (Ioc 0 1)) :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_sq_Ioc)
  have hmeas_x : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) * f (t ^ 2))
      (volume.restrict (Ioc 0 x)) :=
    hmeas_1.mono_set (Ioc_subset_Ioc_right hx.2)
  refine ⟨hmeas_x, ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [hasFiniteIntegral_def]
  · have hf1 : Integrable f unitIntervalMeasure := hf.integrable (by norm_num)
    have hf_fin : ∫⁻ u : ℝ in Icc 0 1, ‖f u‖ₑ < ⊤ := hf1.hasFiniteIntegral
    have hlint : ∫⁻ t in Ioc 0 x, ‖(t : ℂ) * f (t ^ 2)‖ₑ ≤
        ENNReal.ofReal (1 / 2) * ∫⁻ u in Icc 0 1, ‖f u‖ₑ := by
      rw [MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      have hhalf : ∫⁻ t in Ioo 0 x, ‖(t : ℂ) * f (t ^ 2)‖ₑ =
          ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioo 0 x, ENNReal.ofReal |2 * t| * ‖f (t ^ 2)‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [eNorm_mul, ← ofReal_norm (t : ℂ), Complex.norm_real,
          Real.norm_of_nonneg ht.1.le, abs_of_pos (by linarith [ht.1]), ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring
      rw [hhalf, ← MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (hasDerivWithinAt_sq_set _) (injOn_sq_nonneg fun _ ht ↦ ht.1.le) (fun u ↦ ‖f u‖ₑ),
        image_sq_Ioo hx_pos.le]
      exact mul_le_mul_right (lintegral_mono_set (s := Ioo 0 (x ^ 2)) (t := Icc 0 1) fun u hu ↦
        ⟨hu.1.le, hu.2.le.trans (by nlinarith [hx.1, hx.2])⟩) _
    exact hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin)

private lemma integral_norm_le_norm_toLp {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    ∫ u in Icc (0 : ℝ) 1, ‖f u‖ ≤ ‖hf.toLp f‖ := by
  let g : Lp ℝ 2 unitIntervalMeasure := hf.norm.toLp (fun u : ℝ ↦ ‖f u‖)
  let u₁ : Lp ℝ 2 unitIntervalMeasure := muntzPowerLp 0 (by norm_num)
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      have h := inner_muntzPowerLp (α := 0) (β := 0) (by norm_num) (by norm_num)
      rw [real_inner_self_eq_norm_sq] at h
      simpa [u₁] using h
    nlinarith [norm_nonneg u₁]
  have hg_norm : ‖g‖ = ‖hf.toLp f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.norm.coeFn_toLp,
      eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_norm f hf.aestronglyMeasurable]
  have hinter : ∫ u in Icc (0 : ℝ) 1, ‖f u‖ = ⟪u₁, g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_muntzPowerLp 0 (by norm_num), hf.norm.coeFn_toLp] with u hu hg_ae
    rw [hu, hg_ae, Real.rpow_zero, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real, mul_one]
  calc ∫ u in Icc (0 : ℝ) 1, ‖f u‖ = ⟪u₁, g⟫_ℝ := hinter
    _ ≤ ‖⟪u₁, g⟫_ℝ‖ := Real.le_norm_self _
    _ ≤ ‖u₁‖ * ‖g‖ := norm_inner_le_norm u₁ g
    _ = ‖hf.toLp f‖ := by rw [hu₁_norm, hg_norm, one_mul]

private lemma norm_opT3Fun_le_half_norm {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖opT3Fun f x‖ ≤ (1 / 2) * ‖hf.toLp f‖ := by
  rw [opT3Fun_apply]
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, norm_zero]
    positivity
  · have hnorm_le : ‖∫ t in Ioc 0 x, (t : ℂ) * f (t ^ 2)‖ ≤
        ∫ t in Ioc 0 x, ‖(t : ℂ) * f (t ^ 2)‖ := norm_integral_le_integral_norm _
    have hpt : ∀ t ∈ Ioo 0 x, ‖(t : ℂ) * f (t ^ 2)‖ = (1 / 2 : ℝ) * (|2 * t| • ‖f (t ^ 2)‖) := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        abs_of_pos (by linarith [ht.1]), smul_eq_mul]
      ring
    have hsub : ∫ t in Ioc 0 x, ‖(t : ℂ) * f (t ^ 2)‖ =
        (1 / 2 : ℝ) * ∫ u in Ioo 0 (x ^ 2), ‖f u‖ := by
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
        setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
        ← MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (hasDerivWithinAt_sq_set _) (injOn_sq_nonneg fun _ ht ↦ ht.1.le) (fun u ↦ ‖f u‖),
        image_sq_Ioo hx_pos.le]
    have hf_int : IntegrableOn (fun u : ℝ ↦ ‖f u‖) (Icc 0 1) volume :=
      (hf.integrable (by norm_num)).norm
    have hsub_oo : Ioo 0 (x ^ 2) ⊆ Icc 0 1 := fun u hu ↦
      ⟨hu.1.le, hu.2.le.trans (by nlinarith [hx.1, hx.2])⟩
    have hle_cc : ∫ u in Ioo 0 (x ^ 2), ‖f u‖ ≤ ∫ u in Icc 0 1, ‖f u‖ :=
      setIntegral_mono_set hf_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hsub_oo.eventuallySubset
    calc ‖∫ t in Ioc 0 x, (t : ℂ) * f (t ^ 2)‖
        ≤ ∫ t in Ioc 0 x, ‖(t : ℂ) * f (t ^ 2)‖ := hnorm_le
      _ = (1 / 2 : ℝ) * ∫ u in Ioo 0 (x ^ 2), ‖f u‖ := hsub
      _ ≤ (1 / 2 : ℝ) * ∫ u in Icc 0 1, ‖f u‖ := by gcongr
      _ ≤ (1 / 2 : ℝ) * ‖hf.toLp f‖ := by gcongr; exact integral_norm_le_norm_toLp hf

/-- For $f \in L^2(0, 1)$, $T_3 f$ is continuous on $[0, 1]$. -/
theorem continuousOn_opT3Fun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    ContinuousOn (opT3Fun f) (Icc 0 1) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * f (t ^ 2)) (Icc 0 1) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrableOn_opT3_integrand hf ⟨zero_le_one, le_rfl⟩
  refine (intervalIntegral.continuousOn_primitive_Icc hint).congr fun x _ ↦ ?_
  dsimp only
  rw [opT3Fun_apply, integral_Icc_eq_integral_Ioc]

/-- For $f \in L^2(0, 1)$, $T_3 f \in L^2(0, 1)$. -/
theorem memLp_opT3Fun {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure) :
    MemLp (opT3Fun f) 2 unitIntervalMeasure := by
  have hmeas : AEStronglyMeasurable (opT3Fun f) unitIntervalMeasure :=
    (continuousOn_opT3Fun hf).aestronglyMeasurable measurableSet_Icc
  refine MemLp.of_bound hmeas ((1 / 2 : ℝ) * ‖hf.toLp f‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact norm_opT3Fun_le_half_norm hf hx

/-- $L^2$-norm bound $\|T_3 f\|_2 \le \frac{1}{2} \|f\|_2$. -/
theorem norm_toLp_opT3Fun_le (f : Lp ℂ 2 unitIntervalMeasure) :
    ‖(memLp_opT3Fun (Lp.memLp f)).toLp (opT3Fun f)‖ ≤ (1 / 2) * ‖f‖ := by
  have huniv : measureUnivNNReal unitIntervalMeasure = 1 := by
    apply ENNReal.coe_inj.mp
    rw [coe_measureUnivNNReal, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hae : ∀ᵐ x : ℝ ∂unitIntervalMeasure,
      ‖((memLp_opT3Fun (Lp.memLp f)).toLp (opT3Fun f) : ℝ → ℂ) x‖ ≤ (1 / 2) * ‖f‖ := by
    filter_upwards [(memLp_opT3Fun (Lp.memLp f)).coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with x hx hmem
    rw [hx, show ‖f‖ = ‖(Lp.memLp f).toLp f‖ by simp]
    exact norm_opT3Fun_le_half_norm (Lp.memLp f) hmem
  have h := Lp.norm_le_of_ae_bound (show (0 : ℝ) ≤ (1 / 2) * ‖f‖ by positivity) hae
  simpa [huniv] using h

private lemma opT3Fun_congr_ae {f₁ f₂ : ℝ → ℂ} (h : f₁ =ᵐ[unitIntervalMeasure] f₂)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : opT3Fun f₁ x = opT3Fun f₂ x := by
  rw [opT3Fun_apply, opT3Fun_apply]
  refine integral_congr_ae ?_
  have hsq := quasiMeasurePreserving_sq_Ioc.ae_eq_comp h
  have hsub : volume.restrict (Ioc 0 x) ≤ volume.restrict (Ioc 0 1) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl
  filter_upwards [ae_mono hsub hsq] with t ht
  dsimp only [Function.comp_def] at ht
  rw [ht]

/-- The bounded linear integral operator $T_3 : L^2(0, 1) \to L^2(0, 1)$,
$(T_3 f)(x) = \int_0^x t f(t^2)\,dt$. -/
def opT3 : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_opT3Fun (Lp.memLp f)).toLp (opT3Fun f)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_opT3Fun (Lp.memLp (f + g))).coeFn_toLp,
          Lp.coeFn_add ((memLp_opT3Fun (Lp.memLp f)).toLp (opT3Fun f))
            ((memLp_opT3Fun (Lp.memLp g)).toLp (opT3Fun g)),
          (memLp_opT3Fun (Lp.memLp f)).coeFn_toLp,
          (memLp_opT3Fun (Lp.memLp g)).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x hfg hadd hf hg hx
        rw [hfg, hadd, Pi.add_apply, hf, hg,
          opT3Fun_congr_ae (Lp.coeFn_add f g) hx, opT3Fun_apply, opT3Fun_apply, opT3Fun_apply]
        have heq : (fun t : ℝ ↦ (t : ℂ) * (f + g : ℝ → ℂ) (t ^ 2)) =
            fun t : ℝ ↦ (t : ℂ) * f (t ^ 2) + (t : ℂ) * g (t ^ 2) := by
          ext t; simp [mul_add]
        rw [heq, integral_add (integrableOn_opT3_integrand (Lp.memLp f) hx)
          (integrableOn_opT3_integrand (Lp.memLp g) hx)]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_opT3Fun (Lp.memLp (c • f))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_opT3Fun (Lp.memLp f)).toLp (opT3Fun f)),
          (memLp_opT3Fun (Lp.memLp f)).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x hcf hsmul hf hx
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf,
          opT3Fun_congr_ae (Lp.coeFn_smul c f) hx, opT3Fun_apply, opT3Fun_apply]
        have heq : (fun t : ℝ ↦ (t : ℂ) * (c • (f : ℝ → ℂ)) (t ^ 2)) =
            fun t : ℝ ↦ c • ((t : ℂ) * f (t ^ 2)) := by
          ext t; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [heq, integral_smul] }
    (1 / 2) norm_toLp_opT3Fun_le

/-- Definitional formula for `opT3`. -/
theorem opT3_def :
    (opT3 : Lp ℂ 2 unitIntervalMeasure → Lp ℂ 2 unitIntervalMeasure) =
      fun f ↦ (memLp_opT3Fun (Lp.memLp f)).toLp (opT3Fun f) := by rfl

/-- Pointwise evaluation of `opT3`. -/
@[simp]
theorem opT3_apply (f : Lp ℂ 2 unitIntervalMeasure) :
    opT3 f = (memLp_opT3Fun (Lp.memLp f)).toLp (opT3Fun f) := by rfl

/-- Almost-everywhere evaluation formula $(T_3 f)(x) = \int_0^x t f(t^2)\,dt$ on `[0, 1]`. -/
theorem opT3_apply_ae (f : Lp ℂ 2 unitIntervalMeasure) :
    (opT3 f : ℝ → ℂ) =ᵐ[unitIntervalMeasure] opT3Fun f := by
  rw [opT3_apply]
  exact (memLp_opT3Fun (Lp.memLp f)).coeFn_toLp

/-- Operator norm bound $\|T_3\| \le 1/2$. -/
theorem opT3_norm_le : ‖opT3‖ ≤ 1 / 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) norm_toLp_opT3Fun_le

/-- Monomial identity $T_3(x^n) = (2n + 2)^{-1} x^{2n + 2}$ in $L^2(0, 1)$. -/
theorem opT3_natMonomialLp (n : ℕ) :
    opT3 (natMonomialLp n) =
      (2 * (n : ℂ) + 2)⁻¹ • monomialLp (((2 * (n : ℝ) + 2 : ℝ) : ℂ)) (by simp; linarith) := by
  rw [Lp.ext_iff]
  have hmem := coeFn_monomialLp_ae_cpow (((2 * (n : ℝ) + 2 : ℝ) : ℂ)) (by simp; linarith)
  filter_upwards [opT3_apply_ae (natMonomialLp n),
    Lp.coeFn_smul ((2 * (n : ℂ) + 2)⁻¹)
      (monomialLp (((2 * (n : ℝ) + 2 : ℝ) : ℂ)) (by simp; linarith)),
    hmem, ae_restrict_mem measurableSet_Icc] with x hT3 hsmul hmon hx
  rw [hT3, hsmul, Pi.smul_apply, hmon, smul_eq_mul,
    opT3Fun_congr_ae (coeFn_natMonomialLp_ae n) hx, opT3Fun_pow n hx.1]
  have hcpow : (x : ℂ) ^ (((2 * (n : ℝ) + 2 : ℝ) : ℂ)) = (x : ℂ) ^ (2 * n + 2) := by
    rw [show (((2 * (n : ℝ) + 2 : ℝ) : ℂ)) = ((2 * n + 2 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
  rw [hcpow, div_eq_inv_mul]

/-- $T_3$ is an affine-index monomial operator with $a = 2$, $b = 2$, and
$c_n = (2n + 2)^{-1}$. -/
theorem isAffineIndexMonomialOperator_opT3 :
    IsAffineIndexMonomialOperator opT3 (fun n : ℕ ↦ (2 * (n : ℂ) + 2)⁻¹) 2 2
      (by norm_num) (by norm_num) := by
  rw [isAffineIndexMonomialOperator_iff]
  intro n
  exact opT3_natMonomialLp n

/-- Associated affine composition symbol $\varphi_3(s) = 2s + 3/2$ for $T_3$. -/
def opT3SymbolPhi (s : ℂ) : ℂ :=
  2 * s + 3 / 2

/-- Definitional formula for `opT3SymbolPhi`. -/
theorem opT3SymbolPhi_def : opT3SymbolPhi = fun s : ℂ ↦ 2 * s + 3 / 2 := by rfl

/-- Evaluation formula for `opT3SymbolPhi`. -/
@[simp]
theorem opT3SymbolPhi_apply (s : ℂ) : opT3SymbolPhi s = 2 * s + 3 / 2 := by rfl

/-- `opT3SymbolPhi` coincides with `affineMonomialSymbolPhi 2 2`. -/
theorem opT3SymbolPhi_eq_affine : opT3SymbolPhi = affineMonomialSymbolPhi 2 2 := by
  ext s
  rw [opT3SymbolPhi_apply, affineMonomialSymbolPhi_apply]
  push_cast
  ring

/-- Interpolation identity $\varphi_3(n + 1/2) = 2n + 5/2$. -/
theorem opT3SymbolPhi_nat_add_half (n : ℕ) :
    opT3SymbolPhi ((n : ℂ) + 1 / 2) = 2 * (n : ℂ) + 5 / 2 := by
  rw [opT3SymbolPhi_apply]; ring

/-- `opT3SymbolPhi` is a half-plane composition symbol. -/
theorem isHalfPlaneCompositionSymbol_opT3SymbolPhi :
    IsHalfPlaneCompositionSymbol opT3SymbolPhi := by
  rw [opT3SymbolPhi_eq_affine, isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff]
  exact ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩

/-- Associated Smirnov weight $h_3(s) = (2s + 1)^{-1}$ for $T_3$. -/
def opT3SymbolH (s : ℂ) : ℂ :=
  (2 * s + 1)⁻¹

/-- Definitional formula for `opT3SymbolH`. -/
theorem opT3SymbolH_def : opT3SymbolH = fun s : ℂ ↦ (2 * s + 1)⁻¹ := by rfl

/-- Evaluation formula for `opT3SymbolH`. -/
@[simp]
theorem opT3SymbolH_apply (s : ℂ) : opT3SymbolH s = (2 * s + 1)⁻¹ := by rfl

/-- Interpolation identity $h_3(n + 1/2) = \overline{(2n + 2)^{-1}}$. -/
theorem opT3SymbolH_nat_add_half (n : ℕ) :
    opT3SymbolH ((n : ℂ) + 1 / 2) = star ((2 * (n : ℂ) + 2)⁻¹) := by
  rw [opT3SymbolH_apply]
  have hreal : 2 * (n : ℂ) + 2 = ((2 * (n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  congr 1; push_cast; ring

/-- $h_3(s) = (2s + 1)^{-1}$ belongs to the right half-plane Smirnov class
`IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_opT3SymbolH : IsInHalfPlaneSmirnov opT3SymbolH := by
  have hhalf_open : (1 / 2 : ℂ) ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]; norm_num
  have hsm := (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt
    (HalfPlaneH2Space.reproducingKernel (1 / 2 : ℂ))).smul (2 : ℂ)⁻¹
  refine hsm.congr_ae (fun s hs ↦ ?_) (Filter.Eventually.of_forall fun ω ↦ ?_)
  · dsimp only
    rw [HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hs,
      HalfPlaneH2Space.reproducingKernel_eval hhalf_open hs, opT3SymbolH_apply]
    have hstar : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    rw [hstar, ← mul_inv, mul_add]
    norm_num
  · have hmem : I * (ω : ℂ) ∈ closedRightHalfPlane := by
      rw [mem_closedRightHalfPlane_iff]; simp
    rw [HalfPlaneH2Space.reproducingKernel_canonicalExt hhalf_open hmem, opT3SymbolH_apply]
    have hstar : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    rw [hstar, ← mul_inv, mul_add]
    norm_num

/-- `(opT3SymbolH, opT3SymbolPhi)` is a monomial symbol pair for $T_3$. -/
theorem isMonomialSymbolPair_opT3 :
    IsMonomialSymbolPair (fun n : ℕ ↦ (2 * (n : ℂ) + 2)⁻¹)
      (fun n : ℕ ↦ ((2 * (n : ℝ) + 2 : ℝ) : ℂ)) opT3SymbolH opT3SymbolPhi := by
  rw [isMonomialSymbolPair_iff]
  refine ⟨isInHalfPlaneSmirnov_opT3SymbolH, isHalfPlaneCompositionSymbol_opT3SymbolPhi,
    opT3SymbolH_nat_add_half, fun n _ ↦ ?_⟩
  rw [opT3SymbolPhi_nat_add_half, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- $h_3 \in L^2(i\mathbb{R})$ since
$|h_3(i\omega)|^2 = (1 + 4\omega^2)^{-1} \le (1 + \omega^2)^{-1}$. -/
theorem integrable_norm_sq_opT3SymbolH :
    Integrable (fun ω : ℝ ↦ ‖opT3SymbolH (I * (ω : ℂ))‖ ^ 2) volume := by
  have hsq : ∀ ω : ℝ, ‖opT3SymbolH (I * (ω : ℂ))‖ ^ 2 = (1 + 4 * ω ^ 2)⁻¹ := fun ω ↦ by
    rw [opT3SymbolH_apply, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, mul_re, re_ofNat, im_ofNat, I_re, zero_mul, I_im, one_mul, ofReal_im,
      sub_zero, one_re, add_im, mul_im, ofReal_re, add_zero, one_im, zero_add]
    ring_nf
  have hcont : Continuous (fun ω : ℝ ↦ ‖opT3SymbolH (I * (ω : ℂ))‖ ^ 2) := by
    simp_rw [hsq]
    exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).inv₀ fun ω ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      nlinarith [sq_nonneg ω]
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), hsq ω]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ω])

/-- $\mu_{h_3, \varphi_3}$ is a half-plane Carleson measure. -/
theorem isHalfPlaneCarlesonMeasure_opT3 :
    IsHalfPlaneCarlesonMeasure (weightedCompMeasure opT3SymbolH opT3SymbolPhi) := by
  rw [opT3SymbolPhi_eq_affine,
    isHalfPlaneCarlesonMeasure_affine_iff isInHalfPlaneSmirnov_opT3SymbolH
      (by norm_num) (by norm_num),
    hasUniformUnitIntervalL2Bound_iff]
  refine ⟨fun _ ↦ integrable_norm_sq_opT3SymbolH.integrableOn,
    ∫ ω : ℝ, ‖opT3SymbolH (I * (ω : ℂ))‖ ^ 2, fun t ↦ ?_⟩
  exact setIntegral_le_integral integrable_norm_sq_opT3SymbolH
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- $\mu_{h_3, \varphi_3}$ is concentrated on the vertical line $\{s : \mathrm{Re}(s) = 3/2\}$. -/
theorem weightedCompMeasure_opT3_concentrated :
    weightedCompMeasure opT3SymbolH opT3SymbolPhi {s : ℂ | s.re ≠ 3 / 2} = 0 := by
  have hmeas : MeasurableSet {s : ℂ | s.re ≠ 3 / 2} :=
    (isClosed_eq Complex.continuous_re continuous_const).measurableSet.compl
  rw [weightedCompMeasure_apply opT3SymbolH isHalfPlaneCompositionSymbol_opT3SymbolPhi hmeas]
  have hempty : {ω : ℝ | opT3SymbolPhi (I * (ω : ℂ)) ∈ {s : ℂ | s.re ≠ 3 / 2}} = ∅ := by
    ext ω
    simp [opT3SymbolPhi_apply, add_re, mul_re]
  rw [hempty, setLIntegral_empty]

/-- $T_3$ is a compact operator on $L^2(0, 1)$ since $h_3 \in L^2(i\mathbb{R})$. -/
theorem isCompactOperator_opT3 : IsCompactOperator opT3 :=
  isCompactOperator_affineIndexMonomialOperator_of_isInHalfPlaneSmirnov_integrable
    isAffineIndexMonomialOperator_opT3 (by norm_num) (by norm_num)
    isInHalfPlaneSmirnov_opT3SymbolH opT3SymbolH_nat_add_half integrable_norm_sq_opT3SymbolH

end Papers.arxiv_2212_02172

end
