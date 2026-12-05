module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07110.ResolventDamped

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Left Shear-Force and Multiplier Resolvent Bounds (`arXiv:2212.07110v1`, §5)

Under standard Lean axioms, this module formalizes the high-frequency resolvent estimates on the
undamped sub-interval `(0, ℓ₀)` from §5 (Lemma 5.5 and the spatial-multiplier core of Lemma 5.6)
of `arXiv:2212.07110v1`:

* **Lemma 5.5**: `undamped_vVel_deriv_resolvent_bound`,
  `undamped_v_d3_resolvent_bound`, `left_d3_zero_sq_identity`, and
  `left_d3_zero_sq_resolvent_bound`.
* **Lemma 5.6 multiplier core (`\label{vV}`, `\eqref{quasifine}`, `\eqref{R1xxx}`)**:
  `mulQLp` on `L²(0, ℓ₀)` and `mulQHk1` on `H¹(0, ℓ₀)`, together with
  `undamped_multiplier_energy_identity`, `undamped_interface_d2_d1_resolvent_bound`,
  `undamped_mulQ_v_deriv_vVelHat_resolvent_bound`, `undamped_mulQ_vHat_deriv_vVel_resolvent_bound`,
  and `undamped_energy_le_d2_zero_add_resolvent`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### 1. Undamped Interpolation Bounds and Left Shear-Force Estimate -/

private abbrev uΩ (ℓ₀ : ℝ) : Opens ℝ := intervalOpens 0 ℓ₀
private abbrev uL2 (ℓ₀ : ℝ) := Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))
private abbrev uRes {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ} (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : BeamState ℓ₀ ℓ hℓ₀ hℓ := beamResolventSol hℓ₀ hℓ lam zHat
private abbrev uV2 {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ} (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : H2Left ℓ₀ hℓ₀ := domainV2 (beamResolventSol hℓ₀ hℓ lam zHat)
private abbrev uV4 {ℓ₀ ℓ : ℝ} {hℓ₀ : 0 < ℓ₀} {hℓ : ℓ₀ < ℓ} (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : HkOpen1D (intervalOpens 0 ℓ₀) 4 :=
  domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)
private lemma norm_imag_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ℝ) (u : E) : ‖(Complex.I * (lam : ℂ)) • u‖ = |lam| * ‖u‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
private lemma starRingEnd_imag_mul_real (lam : ℝ) :
    (starRingEnd ℂ) (Complex.I * (lam : ℂ)) = -(Complex.I * (lam : ℂ)) := by
  rw [starRingEnd_apply, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
private lemma re_star_mul_self (c : ℂ) : (star c * c).re = ‖c‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
private lemma re_inner_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by rw [← inner_conj_symm x y, Complex.conj_re]
private lemma re_inner_self_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
private lemma norm_h2Left_deriv_le {ℓ₀ : ℝ} {hℓ₀ : 0 < ℓ₀} (w : H2Left ℓ₀ hℓ₀) :
    ‖hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) w.val‖ ≤ hkClampedPoincareConst 0 ℓ₀ * ‖w‖ :=
  (norm_hkIterDerivL_le _ 1 2 (by omega) w.val).trans (norm_val_h2Left_le w)
private lemma add_sq_le_two_sq_add_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])
private lemma rpow_neg_div_half_le_twelfth {K L Q : ℝ} (hK : 0 ≤ K) (hL₁ : 1 ≤ L) (hQ : 0 ≤ Q) :
    K / L ^ (1 / 2 : ℝ) * Q ≤ K / L ^ (1 / 12 : ℝ) * Q :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK
    (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hL₁) _)
    (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))) hQ
private lemma rpow_le_of_exp {K α β L S : ℝ} (hK : 0 ≤ K) (hL₁ : 1 ≤ L) (hS : 0 ≤ S)
    (hαβ : α ≤ β) : K * L ^ α * S ≤ K * L ^ β * S :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL₁ hαβ) hK) hS
private lemma re_inner_hkIterDerivL_self_succ {a b : ℝ} (hab : a < b) {j k : ℕ}
    (hj : j + 1 ≤ k) (f : HkOpen1D (intervalOpens a b) k) :
    (⟪hkIterDerivL (intervalOpens a b) j k (Nat.le_of_succ_le hj) f,
        hkIterDerivL (intervalOpens a b) (j + 1) k hj f⟫_ℂ).re =
      (1 / 2) * ‖hkIterEvalL hab hj (rightEndpt hab) f‖ ^ 2 -
        (1 / 2) * ‖hkIterEvalL hab hj (leftEndpt hab) f‖ ^ 2 := by
  have hre := congrArg Complex.re (inner_hkIterDerivL_succ_right hab hj hj f f)
  rw [show (⟨b, Set.right_mem_Icc.mpr hab.le⟩ : Set.Icc a b) = rightEndpt hab from rfl,
    show (⟨a, Set.left_mem_Icc.mpr hab.le⟩ : Set.Icc a b) = leftEndpt hab from rfl,
    Complex.sub_re, Complex.sub_re, re_star_mul_self, re_star_mul_self,
    re_inner_symm (hkIterDerivL (intervalOpens a b) j k (Nat.le_of_succ_le hj) f)] at hre; linarith
private lemma norm_hkIterDerivL_le_lower {Ω : Opens ℝ} {j k : ℕ} (hjk : j ≤ k)
    (u : HkOpen1D Ω k) : ‖hkIterDerivL Ω j k hjk u‖ ≤ ‖hkLowerOrderLeL Ω j k hjk u‖ := by
  rw [← hkIterDerivL_hkLowerOrderLeL _ (le_rfl : j ≤ j) hjk]; exact norm_hkIterDerivL_le _ j j _ _
private lemma rpow_one_sub_half {j : ℕ}
    (h : ((j + 1 : ℕ) - (j : ℕ) : ℝ) / ((j + 2 : ℕ) - (j : ℕ) : ℝ) = 1 / 2) :
    1 - ((j + 1 : ℕ) - (j : ℕ) : ℝ) / ((j + 2 : ℕ) - (j : ℕ) : ℝ) = 1 / 2 := by rw [h]; norm_num
private lemma interp_half_resolvent_step {U A B T c_int c_top c₀ L S : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc_int : 0 ≤ c_int) (hc_top : 0 ≤ c_top) (hc₀ : 0 ≤ c₀)
    (hL₁ : 1 ≤ L) (hS : 0 ≤ S) (hU : U ≤ c_int * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ))
    (hbA : A ≤ c₀ * S) (htop : B ≤ c_top * (A + T)) (hbT : T ≤ L * S) :
    U ≤ (c_int * c₀ ^ (1 / 2 : ℝ) * (c_top * (c₀ + 1)) ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) * S := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL₁
  have hbB : B ≤ (c_top * (c₀ + 1)) * L * S := htop.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (hbA.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hS hL₁) hc₀)) hbT)
    hc_top).trans_eq (by ring))
  have hcB : 0 ≤ c_top * (c₀ + 1) := mul_nonneg hc_top (by linarith)
  have hS2 : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) = S := by
    rcases eq_or_lt_of_le hS with rfl | hSp; · simp
    · rw [← Real.rpow_add hSp]; norm_num
  refine hU.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA hbA (by norm_num)) hc_int)
    (Real.rpow_le_rpow hB hbB (by norm_num)) (Real.rpow_nonneg hB _) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow hc₀ hS, Real.mul_rpow (mul_nonneg hcB hL.le) hS, Real.mul_rpow hcB hL.le]
  calc _ = (c_int * c₀ ^ (1 / 2 : ℝ) * (c_top * (c₀ + 1)) ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) *
        (S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hS2]
private lemma mul_zHat_le_two_rpow {U K L X Y α β : ℝ}
    (hK : 0 ≤ K) (hL₁ : 1 ≤ L) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hαβ : α ≤ β)
    (hU : U ≤ K * L ^ α * (X + Y)) : U * Y ≤ (2 * K) * L ^ β * (X ^ 2 + Y ^ 2) := by
  have hXY : (X + Y) * Y ≤ 2 * (X ^ 2 + Y ^ 2) := by nlinarith [sq_nonneg (X - Y), sq_nonneg X]
  exact ((mul_le_mul_of_nonneg_right (hU.trans (rpow_le_of_exp hK hL₁ (add_nonneg hX hY) hαβ))
    hY).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hXY (mul_nonneg hK
    (Real.rpow_nonneg (lt_of_lt_of_le one_pos hL₁).le β))).trans_eq (by ring))
private lemma abs_re_inner_le_of_mul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b : E} {K L X Y α β : ℝ} (hK : 0 ≤ K) (hL₁ : 1 ≤ L) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hαβ : α ≤ β) (ha : ‖a‖ ≤ K * L ^ α * (X + Y)) (hb : ‖b‖ ≤ Y) :
    |(⟪a, b⟫_ℂ).re| ≤ (2 * K) * L ^ β * (X ^ 2 + Y ^ 2) :=
  ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) a b)).trans
    ((mul_le_mul ha hb (norm_nonneg b) (by positivity)).trans
      (mul_zHat_le_two_rpow hK hL₁ hX hY hαβ le_rfl))
private lemma div_rpow_half_of_mul_lam {U K L Q : ℝ} (hL₁ : 1 ≤ L)
    (hmul : L * U ≤ K * L ^ (1 / 2 : ℝ) * Q) : U ≤ K / L ^ (1 / 2 : ℝ) * Q := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL₁
  have hL_half : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL]; norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
  refine le_of_mul_le_mul_left ?_ hL
  calc L * (U * L ^ (1 / 2 : ℝ)) = (L * U) * L ^ (1 / 2 : ℝ) := by ring
    _ ≤ (K * L ^ (1 / 2 : ℝ) * Q) * L ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hL _).le
    _ = L * (K * Q) := by linear_combination (K * Q) * hL_half

/-- High-frequency `L²(0, ℓ₀)` slope bound for the undamped velocity component:
`‖V_x‖_{L²(0, ℓ₀)} ≤ c * |λ|^{1/2} * (‖z‖_ℋ + ‖ẑ‖_ℋ)` for `1 ≤ |λ|`. -/
theorem undamped_vVel_deriv_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterDerivL (intervalOpens 0 ℓ₀) 1 2 (by omega) (domainV2 z).val‖ ≤
        c * |lam| ^ (1 / 2 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by
  obtain ⟨c_int, hc_int, hint⟩ :=
    interpolation_hkOpen1D_interval hℓ₀ (j := 0) (k := 1) (m := 2) zero_lt_one one_lt_two
  obtain ⟨c_top, hc_top, htop⟩ := exists_norm_hkOpen1D_le_value_add_topDeriv hℓ₀ 2
  refine ⟨c_int * (1 : ℝ) ^ (1 / 2 : ℝ) * (c_top * (1 + 1)) ^ (1 / 2 : ℝ),
    by positivity, fun lam hlam zHat ↦ ?_⟩; dsimp only
  have hint_V := hint (uV2 lam zHat).val
  have h0eq : hkLowerOrderLeL (uΩ ℓ₀) 0 2 (Nat.zero_le 2) (uV2 lam zHat).val =
      (hkZeroEquivLp (uΩ ℓ₀)).symm (hkValueL (uΩ ℓ₀) 2 (uV2 lam zHat).val) :=
    hkValueL_injective _ 0 (by rw [hkValueL_hkLowerOrderLeL, hkValueL_zero_symm_hkZeroEquivLp])
  have h12 : ((1 : ℕ) - (0 : ℕ) : ℝ) / ((2 : ℕ) - (0 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [rpow_one_sub_half (j := 0) h12, h12, h0eq, LinearIsometryEquiv.norm_map] at hint_V
  have hbA : ‖hkValueL (uΩ ℓ₀) 2 (uV2 lam zHat).val‖ ≤ 1 * (‖uRes lam zHat‖ + ‖zHat‖) := by
    rw [domainV2_spec, one_mul]
    exact (norm_vVel_le _).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hbT : ‖hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uV2 lam zHat).val‖ ≤
      |lam| * (‖uRes lam zHat‖ + ‖zHat‖) := by
    rw [show hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uV2 lam zHat).val =
        (Complex.I * (lam : ℂ)) • hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uRes lam zHat).v.val -
          hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl zHat.v.val by
      rw [← beamResolventSol_R1s_deriv hℓ₀ hℓ lam zHat 2 le_rfl]; abel]
    refine (norm_sub_le _ _).trans ?_; rw [norm_imag_mul_smul, ← H2Left.norm_def, ← H2Left.norm_def]
    linarith [mul_le_mul_of_nonneg_left (norm_v_le (uRes lam zHat)) (abs_nonneg lam),
      (norm_v_le zHat).trans (le_mul_of_one_le_left (norm_nonneg zHat) hlam)]
  exact interp_half_resolvent_step (norm_nonneg _) (norm_nonneg _) hc_int.le hc_top.le zero_le_one
    hlam (add_nonneg (norm_nonneg _) (norm_nonneg _))
    ((norm_hkIterDerivL_le_lower _ _).trans hint_V) hbA (htop (uV2 lam zHat).val) hbT

/-- High-frequency `L²(0, ℓ₀)` third-derivative bound for the undamped deflection:
`‖v_{xxx}‖_{L²(0, ℓ₀)} ≤ c * |λ|^{1/2} * (‖z‖_ℋ + ‖ẑ‖_ℋ)` for `1 ≤ |λ|`. -/
theorem undamped_v_d3_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterDerivL (intervalOpens 0 ℓ₀) 3 4 (by omega) (domainV4 z)‖ ≤
        c * |lam| ^ (1 / 2 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by
  obtain ⟨c_int, hc_int, hint⟩ :=
    interpolation_hkOpen1D_interval hℓ₀ (j := 2) (k := 3) (m := 4) (by omega) (by omega)
  obtain ⟨c_top, hc_top, htop⟩ := exists_norm_hkOpen1D_le_lower_add_topDeriv hℓ₀ (by omega : 2 ≤ 4)
  have hc₀ := hkClampedPoincareConst_pos 0 ℓ₀
  refine ⟨c_int * (hkClampedPoincareConst 0 ℓ₀) ^ (1 / 2 : ℝ) *
      (c_top * (hkClampedPoincareConst 0 ℓ₀ + 1)) ^ (1 / 2 : ℝ),
    by positivity, fun lam hlam zHat ↦ ?_⟩; dsimp only
  have hint_v := hint (uV4 lam zHat)
  have h12 : ((3 : ℕ) - (2 : ℕ) : ℝ) / ((4 : ℕ) - (2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [rpow_one_sub_half (j := 2) h12, h12] at hint_v
  have hbA : ‖hkLowerOrderLeL (uΩ ℓ₀) 2 4 (by omega) (uV4 lam zHat)‖ ≤
      hkClampedPoincareConst 0 ℓ₀ * (‖uRes lam zHat‖ + ‖zHat‖) := by
    rw [domainV4_spec]; exact (norm_val_h2Left_le _).trans (mul_le_mul_of_nonneg_left
      ((norm_v_le _).trans (le_add_of_nonneg_right (norm_nonneg _))) hc₀.le)
  have hbT : ‖hkIterDerivL (uΩ ℓ₀) 4 4 le_rfl (uV4 lam zHat)‖ ≤
      |lam| * (‖uRes lam zHat‖ + ‖zHat‖) := by
    rw [show hkIterDerivL (uΩ ℓ₀) 4 4 le_rfl (uV4 lam zHat) =
        zHat.vVel - (Complex.I * (lam : ℂ)) • (uRes lam zHat).vVel by
      rw [← beamResolventSol_R2s hℓ₀ hℓ lam zHat]; abel]
    refine (norm_sub_le _ _).trans ?_; rw [norm_imag_mul_smul]
    linarith [(norm_vVel_le zHat).trans (le_mul_of_one_le_left (norm_nonneg zHat) hlam),
      mul_le_mul_of_nonneg_left (norm_vVel_le (uRes lam zHat)) (abs_nonneg lam)]
  exact interp_half_resolvent_step (norm_nonneg _) (norm_nonneg _) hc_int.le hc_top.le hc₀.le
    hlam (add_nonneg (norm_nonneg _) (norm_nonneg _))
    ((norm_hkIterDerivL_le_lower _ _).trans hint_v) hbA (htop (uV4 lam zHat)) hbT

/-- Exact sesquilinear integration-by-parts identity testing the undamped velocity equation
against `v_{xxx}` on `(0, ℓ₀)`. -/
theorem left_d3_zero_sq_identity {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    let z := beamResolventSol hℓ₀ hℓ lam zHat
    (1 / 2) * ‖hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) (domainV4 z)‖ ^ 2 =
      (1 / 2) * ‖hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀) (domainV4 z)‖ ^ 2 +
        (1 / 2) * ‖h2LeftDerivEvalRightL hℓ₀ (domainV2 z)‖ ^ 2 +
        ((Complex.I * (lam : ℂ)) *
          (star (hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (domainV4 z)) *
            h2LeftEvalRightL hℓ₀ (domainV2 z))).re +
        (⟪hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl zHat.v.val,
            hkIterDerivL (intervalOpens 0 ℓ₀) 1 2 (by omega) (domainV2 z).val⟫_ℂ).re -
        (⟪hkIterDerivL (intervalOpens 0 ℓ₀) 3 4 (by omega) (domainV4 z), zHat.vVel⟫_ℂ).re := by
  dsimp only
  have hR2 := congrArg (fun g ↦ ⟪hkIterDerivL (uΩ ℓ₀) 3 4 (by omega) (uV4 lam zHat), g⟫_ℂ)
    (beamResolventSol_R2s hℓ₀ hℓ lam zHat)
  rw [inner_add_right, inner_smul_right] at hR2
  have h4 := re_inner_hkIterDerivL_self_succ hℓ₀ (by omega : 3 + 1 ≤ 4) (uV4 lam zHat)
  have hibp1 := inner_hkIterDerivL_succ_left hℓ₀ (by omega : 2 + 1 ≤ 4) (by omega : 0 + 1 ≤ 2)
    (uV4 lam zHat) (uV2 lam zHat).val
  rw [show (⟨0, Set.left_mem_Icc.mpr hℓ₀.le⟩ : Set.Icc 0 ℓ₀) = leftEndpt hℓ₀ from rfl,
    show (⟨ℓ₀, Set.right_mem_Icc.mpr hℓ₀.le⟩ : Set.Icc 0 ℓ₀) = rightEndpt hℓ₀ from rfl,
    (uV2 lam zHat).eval_zero, mul_zero, sub_zero, hkIterDerivL_zero, domainV2_spec,
    ← h2LeftEvalRightL_apply hℓ₀ (uV2 lam zHat)] at hibp1; dsimp only [Nat.reduceAdd] at hibp1
  have hv2_eq : hkIterDerivL (uΩ ℓ₀) 2 4 (by omega) (uV4 lam zHat) =
      hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uRes lam zHat).v.val := by
    rw [← domainV4_spec (beamResolventSol hℓ₀ hℓ lam zHat), hkIterDerivL_hkLowerOrderLeL]
  have hR1 := sub_eq_iff_eq_add'.mp (beamResolventSol_R1s_deriv hℓ₀ hℓ lam zHat 2 le_rfl)
  have hterm1 : (Complex.I * (lam : ℂ)) *
        ⟪hkIterDerivL (uΩ ℓ₀) 3 4 (by omega) (uV4 lam zHat), (uRes lam zHat).vVel⟫_ℂ =
      (Complex.I * (lam : ℂ)) * (star (hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀)
            (uV4 lam zHat)) * h2LeftEvalRightL hℓ₀ (uV2 lam zHat)) +
        ⟪hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uV2 lam zHat).val,
          hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val⟫_ℂ +
        ⟪hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl zHat.v.val,
          hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val⟫_ℂ := by
    rw [hibp1, mul_sub, hv2_eq, sub_eq_add_neg, ← neg_mul, show -(Complex.I * (lam : ℂ)) *
        ⟪hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uRes lam zHat).v.val,
          hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val⟫_ℂ =
        ⟪(Complex.I * (lam : ℂ)) • hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uRes lam zHat).v.val,
          hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val⟫_ℂ by
      rw [inner_smul_left, starRingEnd_imag_mul_real], hR1, inner_add_left, add_assoc]
  have hVx_re : (⟪hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uV2 lam zHat).val,
        hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val⟫_ℂ).re =
      (1 / 2) * ‖h2LeftDerivEvalRightL hℓ₀ (uV2 lam zHat)‖ ^ 2 := by
    rw [re_inner_symm, re_inner_hkIterDerivL_self_succ hℓ₀ (by omega : 1 + 1 ≤ 2)
        (uV2 lam zHat).val, (uV2 lam zHat).deriv_eval_zero, norm_zero, zero_pow two_ne_zero,
      mul_zero, sub_zero, ← h2LeftDerivEvalRightL_apply hℓ₀ (uV2 lam zHat)]
  have hre_tot := congrArg Complex.re hR2
  rw [Complex.add_re, hterm1, Complex.add_re, Complex.add_re, hVx_re, h4] at hre_tot; linarith

/-- Pointwise left-boundary shear-force resolvent bound
`|v_{xxx}(0)|² ≤ c * |λ|^{5/6} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)` for `1 ≤ |λ|`. -/
theorem left_d3_zero_sq_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) (domainV4 z)‖ ^ 2 ≤
        c * |lam| ^ (5 / 6 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c_tr, hc_tr, htr⟩ := interface_damped_trace_bounds hℓ₀ hℓ
  obtain ⟨c_Vx, hc_Vx, hVx⟩ := undamped_vVel_deriv_resolvent_bound hℓ₀ hℓ
  obtain ⟨c_d3, hc_d3, hd3⟩ := undamped_v_d3_resolvent_bound hℓ₀ hℓ
  refine ⟨7 * c_tr + 4 * c_Vx + 4 * c_d3, by linarith, fun lam hlam zHat ↦ ?_⟩; dsimp only
  have hQ : 0 ≤ ‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2 := by positivity
  have hL_pos : 0 < |lam| := lt_of_lt_of_le one_pos hlam
  obtain ⟨hp1, hp2, hp3, _⟩ := htr lam hlam zHat
  have hid := left_d3_zero_sq_identity hℓ₀ hℓ lam zHat
  have hW_bd := hp2.trans (rpow_le_of_exp hc_tr.le hlam hQ (by norm_num : (2 / 3 : ℝ) ≤ 5 / 6))
  have hb_d3 : ‖hkIterEvalL hℓ₀ (by omega : 3 < 4) (rightEndpt hℓ₀) (uV4 lam zHat)‖ ^ 2 ≤
      4 * c_tr * |lam| ^ (5 / 6 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
    rw [domain_trans_d3]; linarith [add_sq_le_two_sq_add_sq (hkIterEvalL hℓ (by omega : 3 < 4)
      (leftEndpt hℓ) (domainW4 (beamResolventSol hℓ₀ hℓ lam zHat)))
      (h2RightDerivEvalLeftL hℓ (domainW2 (beamResolventSol hℓ₀ hℓ lam zHat)))]
  have hb_Vx : ‖h2LeftDerivEvalRightL hℓ₀ (uV2 lam zHat)‖ ^ 2 ≤
      c_tr * |lam| ^ (5 / 6 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
    rwa [domainV2_trans_deriv]
  have hb_prod : 2 * ((Complex.I * (lam : ℂ)) *
        (star (hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (uV4 lam zHat)) *
          h2LeftEvalRightL hℓ₀ (uV2 lam zHat))).re ≤
      2 * c_tr * |lam| ^ (5 / 6 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
    rw [domain_trans_d2, domainV2_trans_val]
    set w2 := hkIterEvalL hℓ (by omega : 2 < 4) (leftEndpt hℓ)
      (domainW4 (beamResolventSol hℓ₀ hℓ lam zHat))
    set W0 := h2RightEvalLeftL hℓ (domainW2 (beamResolventSol hℓ₀ hℓ lam zHat))
    have hre_le : ((Complex.I * (lam : ℂ)) * (star w2 * W0)).re ≤ |lam| * ‖w2‖ * ‖W0‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_assoc])
    have hab_sq : (|lam| * ‖w2‖ * ‖W0‖) ^ 2 ≤
        (c_tr * |lam| ^ (3 / 4 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul hp3 hp1 (sq_nonneg _) (by positivity)) (sq_nonneg |lam|)
      have hpow : |lam| ^ (1 / 6 : ℝ) * |lam| ^ (1 / 3 : ℝ) * (|lam| ^ (3 / 4 : ℝ)) ^ 2 =
          |lam| ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos,
          ← Real.rpow_add hL_pos, ← Real.rpow_natCast |lam| 2]; norm_num
      rw [mul_pow, mul_pow, mul_assoc (|lam| ^ 2)]; refine hm.trans_eq ?_
      field_simp [(Real.rpow_pos_of_pos hL_pos (1 / 6 : ℝ)).ne',
        (Real.rpow_pos_of_pos hL_pos (1 / 3 : ℝ)).ne']; rw [← hpow]; ring
    linarith [le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hab_sq,
      rpow_le_of_exp hc_tr.le hlam hQ (by norm_num : (3 / 4 : ℝ) ≤ 5 / 6)]
  have hb_in1 : 2 * (⟪hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl zHat.v.val,
        hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val⟫_ℂ).re ≤
      4 * c_Vx * |lam| ^ (5 / 6 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
    rw [re_inner_symm]; linarith [(le_abs_self _).trans (abs_re_inner_le_of_mul_le hc_Vx.le hlam
      (norm_nonneg _) (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) ≤ 5 / 6) (hVx lam hlam zHat)
      ((H2Left.norm_def _).symm.trans_le (norm_v_le zHat)))]
  have hb_in2 : -2 * (⟪hkIterDerivL (uΩ ℓ₀) 3 4 (by omega) (uV4 lam zHat), zHat.vVel⟫_ℂ).re ≤
      4 * c_d3 * |lam| ^ (5 / 6 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) :=
    by linarith [(neg_le_abs _).trans (abs_re_inner_le_of_mul_le hc_d3.le hlam (norm_nonneg _)
      (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) ≤ 5 / 6) (hd3 lam hlam zHat) (norm_vVel_le zHat))]
  linarith

/-! ### 2. Spatial Multiplier `q(x) = x - ℓ₀` on `L²(0, ℓ₀)` and `H¹(0, ℓ₀)` -/

private lemma norm_sq_mulQ_le {ℓ₀ x : ℝ} {g : ℂ} (hℓ₀ : 0 < ℓ₀) (hx : x ∈ Set.Ioo 0 ℓ₀) :
    ‖((x - ℓ₀ : ℝ) : ℂ) * g‖ ^ 2 ≤ ℓ₀ ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, hℓ₀]⟩) 2) (sq_nonneg _)
private lemma memLp_mulQ {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (g : uL2 ℓ₀) :
    MemLp (fun x : ℝ ↦ ((x - ℓ₀ : ℝ) : ℂ) * g x) 2 ((volume : Measure ℝ).restrict (uΩ ℓ₀)) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ ((x - ℓ₀ : ℝ) : ℂ) * g x)
      ((volume : Measure ℝ).restrict (uΩ ℓ₀)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable g)
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (((Lp.memLp g).norm.integrable_sq).const_mul (ℓ₀ ^ 2)).mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_mulQ_le hℓ₀ hx

/-- Bounded `ℂ`-linear multiplication operator `g ↦ (x - ℓ₀) g` on `L²(0, ℓ₀)`. -/
def mulQLp {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) :
    Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) →L[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mulQ hℓ₀ g).toLp (fun x : ℝ ↦ ((x - ℓ₀ : ℝ) : ℂ) * g x)
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [(memLp_mulQ hℓ₀ (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mulQ hℓ₀ f).toLp _) ((memLp_mulQ hℓ₀ g).toLp _),
          (memLp_mulQ hℓ₀ f).coeFn_toLp, (memLp_mulQ hℓ₀ g).coeFn_toLp] with x hfg h1 hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg, h1, Pi.add_apply, mul_add])
      map_smul' := fun c g ↦ Lp.ext (by
        filter_upwards [(memLp_mulQ hℓ₀ (c • g)).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((memLp_mulQ hℓ₀ g).toLp _), (memLp_mulQ hℓ₀ g).coeFn_toLp]
          with x hcg h1 hsm hg
        rw [RingHom.id_apply, hcg, hsm, Pi.smul_apply, smul_eq_mul, hg, h1,
          Pi.smul_apply, smul_eq_mul]; ring) }
    ℓ₀ fun g ↦ by
      set P := (memLp_mulQ hℓ₀ g).toLp (fun x : ℝ ↦ ((x - ℓ₀ : ℝ) : ℂ) * g x)
      change ‖P‖ ≤ ℓ₀ * ‖g‖
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hℓ₀.le (norm_nonneg g)) ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq P, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq g,
        ← MeasureTheory.integral_const_mul]
      refine integral_mono_ae (Lp.memLp P).norm.integrable_sq
        (((Lp.memLp g).norm.integrable_sq).const_mul (ℓ₀ ^ 2)) ?_
      filter_upwards [(memLp_mulQ hℓ₀ g).coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
        with x hx hxI
      change ‖P x‖ ^ 2 ≤ ℓ₀ ^ 2 * ‖g x‖ ^ 2; rw [hx]; exact norm_sq_mulQ_le hℓ₀ hxI

/-- Almost-everywhere evaluation formula for `mulQLp hℓ₀ g` on `(0, ℓ₀)`. -/
theorem coeFn_mulQLp {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀),
      mulQLp hℓ₀ g x = ((x - ℓ₀ : ℝ) : ℂ) * g x := (memLp_mulQ hℓ₀ g).coeFn_toLp

/-- Pointwise `L²(0, ℓ₀)` norm bound `‖(x - ℓ₀) g‖_{L²(0, ℓ₀)} ≤ ℓ₀ * ‖g‖_{L²(0, ℓ₀)}`. -/
theorem norm_mulQLp_le {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) : ‖mulQLp hℓ₀ g‖ ≤ ℓ₀ * ‖g‖ :=
  ((mulQLp hℓ₀).le_opNorm g).trans (mul_le_mul_of_nonneg_right
    (by rw [mulQLp]; exact LinearMap.mkContinuous_norm_le _ hℓ₀.le _) (norm_nonneg g))

/-- Self-adjointness of `mulQLp hℓ₀` with respect to the complex `L²(0, ℓ₀)` inner product. -/
theorem inner_mulQLp_right {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (f g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) :
    ⟪f, mulQLp hℓ₀ g⟫_ℂ = ⟪mulQLp hℓ₀ f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulQLp hℓ₀ f, coeFn_mulQLp hℓ₀ g] with x hxf hxg
  rw [RCLike.inner_apply, RCLike.inner_apply, hxf, hxg, map_mul, Complex.conj_ofReal]; ring

/-- Spatial multiplier `u ↦ (x - ℓ₀) u` on `H¹(0, ℓ₀)` constructed via its weak derivative
`u + (x - ℓ₀) u_x` and left trace `-ℓ₀ u(0)`. -/
def mulQHk1 {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (u : HkOpen1D (intervalOpens 0 ℓ₀) 1) : HkOpen1D (intervalOpens 0 ℓ₀) 1 :=
  leftAntiderivHkL hℓ₀ 0 ((hkZeroEquivLp (intervalOpens 0 ℓ₀)).symm (hkValueL (intervalOpens 0 ℓ₀) 1
      u + mulQLp hℓ₀ (hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl u))) +
    ((-ℓ₀ : ℂ) * hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) u) •
      hkOfContDiff hℓ₀ 1 (fun _ : ℝ ↦ (1 : ℂ)) contDiff_const

@[simp, grind =]
theorem hkDerivL_mulQHk1 {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (u : HkOpen1D (intervalOpens 0 ℓ₀) 1) :
    hkDerivL (intervalOpens 0 ℓ₀) 0 (mulQHk1 hℓ₀ u) =
      (hkZeroEquivLp (intervalOpens 0 ℓ₀)).symm (hkValueL (intervalOpens 0 ℓ₀) 1 u +
        mulQLp hℓ₀ (hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl u)) := by
  have h0 : hkDerivL (uΩ ℓ₀) 0 (hkOfContDiff hℓ₀ 1 (fun _ : ℝ ↦ (1 : ℂ)) contDiff_const) = 0 := by
    apply hkValueL_injective (uΩ ℓ₀) 0; rw [map_zero, hkDerivL_hkOfContDiff, Lp.ext_iff]
    filter_upwards [hkIterDerivL_hkOfContDiff_ae hℓ₀ (j := 0) (k := 0) le_rfl
        (deriv (fun _ : ℝ ↦ (1 : ℂ))) ((contDiff_succ_iff_deriv (n := (0 : ℕ∞))).mp
          contDiff_const).2.2,
      Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ).restrict (uΩ ℓ₀))] with t ht h0
    rw [hkIterDerivL_zero, iteratedDeriv_zero] at ht; rw [ht, h0, deriv_const, Pi.zero_apply]
  change hkDerivL (uΩ ℓ₀) 0 (_ + _) = _
  rw [map_add, hkDerivL_leftAntiderivHkL, map_smul, h0, smul_zero, add_zero]

/-- Product-rule formula `(q u)_x = u + q u_x` in `L²(0, ℓ₀)` for `mulQHk1 hℓ₀ u`. -/
theorem hkIterDerivL_one_mulQHk1 {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (u : HkOpen1D (intervalOpens 0 ℓ₀) 1) :
    hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl (mulQHk1 hℓ₀ u) =
      hkValueL (intervalOpens 0 ℓ₀) 1 u +
        mulQLp hℓ₀ (hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl u) := by
  rw [hkIterDerivL_succ_apply, hkDerivL_mulQHk1, hkIterDerivL_zero]
  exact hkValueL_zero_symm_hkZeroEquivLp _ _

@[simp, grind =]
theorem hkIterEvalL_mulQHk1 {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (x : Set.Icc 0 ℓ₀)
    (u : HkOpen1D (intervalOpens 0 ℓ₀) 1) :
    hkIterEvalL hℓ₀ zero_lt_one x (mulQHk1 hℓ₀ u) =
      ((x.1 - ℓ₀ : ℝ) : ℂ) * hkIterEvalL hℓ₀ zero_lt_one x u := by
  let u₀ := hkValueL (uΩ ℓ₀) 1 u; let d := hkIterDerivL (uΩ ℓ₀) 1 1 le_rfl u
  change hkIterEvalL hℓ₀ zero_lt_one x (_ + _) = _
  rw [map_add, hkIterEvalL_zero_leftAntiderivHkL, hkValueL_zero_symm_hkZeroEquivLp,
    map_smul, hkIterEvalL_hkOfContDiff, iteratedDeriv_zero, smul_eq_mul, mul_one]
  rcases eq_or_lt_of_le x.2.1 with hx0 | _
  · obtain rfl : x = leftEndpt hℓ₀ := Subtype.ext hx0.symm
    rw [coe_leftEndpt, intervalIntegral.integral_same, zero_sub, Complex.ofReal_neg, zero_add]
  · set Q : ℝ → ℂ := fun t ↦ ((t - ℓ₀ : ℝ) : ℂ)
    set U : ℝ → ℂ := fun t ↦ hkRepL hℓ₀ le_rfl u (Set.projIcc 0 ℓ₀ hℓ₀.le t)
    have hQ : IsInH1Interval 0 x.1 Q :=
      isInH1Interval_of_contDiff (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))
    have hQ_deriv : ∀ t : ℝ, deriv Q t = 1 := fun t ↦ HasDerivAt.deriv (by
      simpa [Q, Complex.ofReal_sub] using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const
        (ℓ₀ : ℂ))
    have hU_full : IsInH1Interval 0 ℓ₀ U := isInH1Interval_hkIterRepL hℓ₀ zero_lt_one u
    obtain ⟨hU_cont, w', hw', hmem⟩ := isInH1Interval_iff.mp hU_full
    have hU_sub : IsInH1Interval 0 x.1 U := isInH1Interval_iff.mpr
      ⟨hU_cont.mono (Set.Icc_subset_Icc le_rfl x.2.2), w',
        hw'.mono (show (⟨Set.Ioo 0 x.1, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Set.Ioo 0 ℓ₀, isOpen_Ioo⟩ from
          Set.Ioo_subset_Ioo le_rfl x.2.2),
        hmem.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo le_rfl x.2.2) le_rfl)⟩
    have hibp := integral_deriv_mul_star_add_mul_deriv_star x.2.1 hQ hU_sub.star
    simp only [star_star, deriv_star_complex, hQ_deriv, one_mul] at hibp
    have hU0_ae := hkValueL_ae_eq_hkRepL hℓ₀ le_rfl u
    have hU1_ae : (d : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 ℓ₀)] deriv U :=
      hU_full.ae_eq_deriv ((hasWeakLineDerivOn_hkIterDerivL (uΩ ℓ₀) 0 1 le_rfl u).congr_ae hU0_ae)
    have hcongr : ∫ s in (0 : ℝ)..x.1, (u₀ + mulQLp hℓ₀ d) s =
        ∫ s in (0 : ℝ)..x.1, (U s + Q s * deriv U s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_add u₀ (mulQLp hℓ₀ d)),
        (ae_restrict_iff' measurableSet_Ioo).mp hU0_ae, (ae_restrict_iff' measurableSet_Ioo).mp
        (coeFn_mulQLp hℓ₀ d), (ae_restrict_iff' measurableSet_Ioo).mp hU1_ae, volume.ae_ne x.1]
        with s hadd hs0 hmul hs1 hne hsI
      rw [uIoc_of_le x.2.1] at hsI
      have hs_oo : s ∈ Set.Ioo 0 ℓ₀ := ⟨hsI.1, (lt_of_le_of_ne hsI.2 hne).trans_le x.2.2⟩
      rw [hadd hs_oo, Pi.add_apply, hs0 hs_oo, hmul hs_oo, hs1 hs_oo]
    have hU_int : IntervalIntegrable U volume 0 x.1 :=
      ((hkRepL hℓ₀ le_rfl u).continuous.comp continuous_projIcc).intervalIntegrable 0 x.1
    have hQU_int : IntervalIntegrable (fun s ↦ Q s * deriv U s) volume 0 x.1 := by
      simpa only [star_star] using intervalIntegrable_mul_star_of_isInL2Interval x.2.1
        hQ.isInL2Interval (isInL2Interval_iff.mpr hU_sub.memLp_deriv).star
    dsimp only [u₀, d, uΩ] at hcongr
    rw [hcongr, intervalIntegral.integral_add hU_int hQU_int, hibp]
    have hUx : U x.1 = hkIterEvalL hℓ₀ zero_lt_one x u := by
      simp only [U, hkIterEvalL_def, hkIterRepL_zero, Set.projIcc_of_mem hℓ₀.le x.2]
    have hU0 : U 0 = hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) u := by
      simp only [U, hkIterEvalL_def, hkIterRepL_zero,
        Set.projIcc_of_mem hℓ₀.le (Set.left_mem_Icc.mpr hℓ₀.le)]; rfl
    rw [hUx, hU0]; dsimp only [Q]; push_cast; ring

@[grind =]
theorem hkValueL_mulQHk1 {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (u : HkOpen1D (intervalOpens 0 ℓ₀) 1) :
    hkValueL (intervalOpens 0 ℓ₀) 1 (mulQHk1 hℓ₀ u) =
      mulQLp hℓ₀ (hkValueL (intervalOpens 0 ℓ₀) 1 u) := by
  apply Lp.ext; filter_upwards [hkValueL_ae_eq_hkRepL hℓ₀ le_rfl (mulQHk1 hℓ₀ u),
    coeFn_mulQLp hℓ₀ (hkValueL (uΩ ℓ₀) 1 u), hkValueL_ae_eq_hkRepL hℓ₀ le_rfl u,
    ae_restrict_mem measurableSet_Ioo] with t ht1 hmul ht2 htI
  rw [ht1, hmul, ht2, Set.projIcc_of_mem hℓ₀.le (Set.Ioo_subset_Icc_self htI)]
  exact hkIterEvalL_mulQHk1 hℓ₀ ⟨t, Set.Ioo_subset_Icc_self htI⟩ u

private lemma inner_mulQLp_hkIterDerivL_succ {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) {j k : ℕ}
    (hj : j + 1 ≤ k) (u : HkOpen1D (uΩ ℓ₀) 1) (g : HkOpen1D (uΩ ℓ₀) k) :
    ⟪mulQLp hℓ₀ (hkValueL (uΩ ℓ₀) 1 u), hkIterDerivL (uΩ ℓ₀) (j + 1) k hj g⟫_ℂ =
      (ℓ₀ : ℂ) * (star (hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) u) *
          hkIterEvalL hℓ₀ (Nat.lt_of_succ_le hj) (leftEndpt hℓ₀) g) -
        ⟪hkValueL (uΩ ℓ₀) 1 u + mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 1 1 le_rfl u),
          hkIterDerivL (uΩ ℓ₀) j k (Nat.le_of_succ_le hj) g⟫_ℂ := by
  have hibp := inner_hkIterDerivL_succ_right hℓ₀ (le_rfl : 0 + 1 ≤ 1) hj (mulQHk1 hℓ₀ u) g
  have hr : hkIterEvalL hℓ₀ zero_lt_one ⟨ℓ₀, Set.right_mem_Icc.mpr hℓ₀.le⟩ (mulQHk1 hℓ₀ u) = 0 := by
    rw [hkIterEvalL_mulQHk1]; simp
  rw [hr, star_zero, zero_mul, zero_sub,
    show (⟨0, Set.left_mem_Icc.mpr hℓ₀.le⟩ : Set.Icc 0 ℓ₀) = leftEndpt hℓ₀ from rfl,
    hkIterEvalL_mulQHk1, coe_leftEndpt, zero_sub, Complex.ofReal_neg, hkIterDerivL_zero,
    hkValueL_mulQHk1, hkIterDerivL_one_mulQHk1] at hibp
  rw [hibp, star_mul, show star (-(ℓ₀ : ℂ)) = -(ℓ₀ : ℂ) by simp]; ring

private lemma re_inner_mulQLp_deriv_self {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (u : HkOpen1D (uΩ ℓ₀) 1) :
    (⟪mulQLp hℓ₀ (hkValueL (uΩ ℓ₀) 1 u), hkIterDerivL (uΩ ℓ₀) 1 1 le_rfl u⟫_ℂ).re =
      (ℓ₀ / 2) * ‖hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) u‖ ^ 2 -
        (1 / 2) * ‖hkValueL (uΩ ℓ₀) 1 u‖ ^ 2 := by
  have h0 := inner_mulQLp_hkIterDerivL_succ hℓ₀ (le_rfl : 0 + 1 ≤ 1) u u
  dsimp only [Nat.reduceAdd] at h0
  rw [hkIterDerivL_zero, inner_add_left,
    ← inner_mulQLp_right hℓ₀ (hkIterDerivL (uΩ ℓ₀) 1 1 le_rfl u) (hkValueL (uΩ ℓ₀) 1 u)] at h0
  have h := congrArg Complex.re h0
  rw [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, re_star_mul_self, re_inner_self_norm_sq,
    re_inner_symm (mulQLp hℓ₀ (hkValueL (uΩ ℓ₀) 1 u))] at h; linarith

private lemma inner_mulQLp_h2Left_deriv_d4 {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (w : H2Left ℓ₀ hℓ₀)
    (v : HkOpen1D (uΩ ℓ₀) 4) :
    ⟪mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) w.val),
        hkIterDerivL (uΩ ℓ₀) 4 4 le_rfl v⟫_ℂ =
      -⟪hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) w.val +
          mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl w.val),
        hkIterDerivL (uΩ ℓ₀) 3 4 (by omega) v⟫_ℂ := by
  let w₁ := hkDerivL (uΩ ℓ₀) 1 w.val
  have hibp := inner_mulQLp_hkIterDerivL_succ hℓ₀ (by omega : 3 + 1 ≤ 4) w₁ v
  have hw0 : hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) w₁ = 0 := w.deriv_eval_zero
  rw [hw0, star_zero, zero_mul, mul_zero, zero_sub,
    show hkValueL (uΩ ℓ₀) 1 w₁ = hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) w.val by
      rw [hkIterDerivL_succ_apply, hkIterDerivL_zero],
    show hkIterDerivL (uΩ ℓ₀) 1 1 le_rfl w₁ =
      hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl w.val from rfl] at hibp; exact hibp

private lemma abs_re_mul_I_lam_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam : ℝ) (a b : E) : |lam| * |(⟪a, b⟫_ℂ).re| ≤ ‖⟪(Complex.I * (lam : ℂ)) • a, b⟫_ℂ‖ := by
  rw [inner_smul_left, norm_mul, starRingEnd_imag_mul_real, norm_neg, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg lam)
private lemma abs_re_mul_I_lam_right_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam : ℝ) (a b : E) : |lam| * |(⟪a, b⟫_ℂ).re| ≤ ‖⟪a, (Complex.I * (lam : ℂ)) • b⟫_ℂ‖ := by
  rw [inner_smul_right, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg lam)

/-! ### 3. Multiplier Identities, Remainder Bounds, and Undamped Energy Reduction -/

/-- Exact multiplier identity testing the undamped velocity equation against `(x - ℓ₀) v_x`
on `(0, ℓ₀)`. -/
theorem undamped_multiplier_energy_identity {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    let z := beamResolventSol hℓ₀ hℓ lam zHat
    (3 / 2) * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v‖ ^ 2 +
        (1 / 2) * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel‖ ^ 2 =
      (ℓ₀ / 2) * ‖hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) (domainV4 z)‖ ^ 2 +
        (hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (domainV4 z) *
          star (hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀) (domainV4 z))).re +
        (⟪mulQLp hℓ₀
            (hkIterDerivL (intervalOpens 0 ℓ₀) 1 2 (by omega)
              (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val), zHat.vVel⟫_ℂ).re +
        (⟪mulQLp hℓ₀ (hkIterDerivL (intervalOpens 0 ℓ₀) 1 2 (by omega) zHat.v.val),
          (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel⟫_ℂ).re := by
  dsimp only
  have hR2 := congrArg (fun g ↦ ⟪mulQLp hℓ₀
    (hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uRes lam zHat).v.val), g⟫_ℂ)
    (beamResolventSol_R2s hℓ₀ hℓ lam zHat)
  rw [inner_add_right, inner_smul_right] at hR2
  have hV_re : (⟪hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val,
        mulQLp hℓ₀ (uRes lam zHat).vVel⟫_ℂ).re = -(1 / 2) * ‖(uRes lam zHat).vVel‖ ^ 2 := by
    have hq := re_inner_mulQLp_deriv_self hℓ₀
      (hkLowerOrderLeL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val)
    rw [show hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀)
        (hkLowerOrderLeL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val) = 0 by
      rw [hkIterEvalL_hkLowerOrderLeL hℓ₀ zero_lt_one (by omega : 1 ≤ 2)]
      exact (uV2 lam zHat).eval_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub,
      hkValueL_hkLowerOrderLeL, domainV2_spec,
      hkIterDerivL_hkLowerOrderLeL _ (le_rfl : 1 ≤ 1) (by omega : 1 ≤ 2)] at hq
    rw [re_inner_symm, hq]; ring
  have hR1 := sub_eq_iff_eq_add'.mp (beamResolventSol_R1s_deriv hℓ₀ hℓ lam zHat 1 (by omega))
  have hterm1 : ((Complex.I * (lam : ℂ)) * ⟪mulQLp hℓ₀
        (hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uRes lam zHat).v.val),
        (uRes lam zHat).vVel⟫_ℂ).re = (1 / 2) * ‖(uRes lam zHat).vVel‖ ^ 2 -
      (⟪mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) zHat.v.val),
        (uRes lam zHat).vVel⟫_ℂ).re := by
    rw [← inner_mulQLp_right, show (Complex.I * (lam : ℂ)) *
          ⟪hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uRes lam zHat).v.val,
            mulQLp hℓ₀ (uRes lam zHat).vVel⟫_ℂ =
        -⟪(Complex.I * (lam : ℂ)) • hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uRes lam zHat).v.val,
          mulQLp hℓ₀ (uRes lam zHat).vVel⟫_ℂ by
      rw [inner_smul_left, starRingEnd_imag_mul_real, neg_mul, neg_neg],
      hR1, inner_add_left, ← inner_mulQLp_right hℓ₀ _ (uRes lam zHat).vVel, Complex.neg_re,
      Complex.add_re, hV_re]; ring
  have hibp_4 := inner_mulQLp_h2Left_deriv_d4 hℓ₀ (uRes lam zHat).v (uV4 lam zHat)
  rw [inner_add_left] at hibp_4
  have hv1_eq : hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uRes lam zHat).v.val =
      hkIterDerivL (uΩ ℓ₀) 1 4 (by omega) (uV4 lam zHat) := by
    rw [← domainV4_spec (beamResolventSol hℓ₀ hℓ lam zHat), hkIterDerivL_hkLowerOrderLeL]
  have hv2_eq : hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uRes lam zHat).v.val =
      hkIterDerivL (uΩ ℓ₀) 2 4 (by omega) (uV4 lam zHat) := by
    rw [← domainV4_spec (beamResolventSol hℓ₀ hℓ lam zHat), hkIterDerivL_hkLowerOrderLeL]
  have h13_re : (⟪hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uRes lam zHat).v.val,
        hkIterDerivL (uΩ ℓ₀) 3 4 (by omega) (uV4 lam zHat)⟫_ℂ).re =
      (hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (uV4 lam zHat) *
        star (hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀) (uV4 lam zHat))).re -
        ‖(uRes lam zHat).v‖ ^ 2 := by
    have hibp_13 := inner_hkIterDerivL_succ_right hℓ₀ (by omega : 1 + 1 ≤ 4) (by omega : 2 + 1 ≤ 4)
      (uV4 lam zHat) (uV4 lam zHat)
    rw [show (⟨0, Set.left_mem_Icc.mpr hℓ₀.le⟩ : Set.Icc 0 ℓ₀) = leftEndpt hℓ₀ from rfl,
      show (⟨ℓ₀, Set.right_mem_Icc.mpr hℓ₀.le⟩ : Set.Icc 0 ℓ₀) = rightEndpt hℓ₀ from rfl,
      domainV4_deriv_eval_zero (beamResolventSol hℓ₀ hℓ lam zHat), star_zero, zero_mul, sub_zero]
      at hibp_13; dsimp only [Nat.reduceAdd] at hibp_13
    have hre13 := congrArg Complex.re hibp_13
    rw [Complex.sub_re, mul_comm (star _), re_inner_self_norm_sq, ← hv2_eq,
      ← H2Left.norm_def] at hre13; rwa [hv1_eq]
  let vxx₁ := hkDerivL (uΩ ℓ₀) 1 (hkDerivL (uΩ ℓ₀) 2 (hkLowerOrderL (uΩ ℓ₀) 3 (uV4 lam zHat)))
  have hq2_re : (⟪mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uRes lam zHat).v.val),
        hkIterDerivL (uΩ ℓ₀) 3 4 (by omega) (uV4 lam zHat)⟫_ℂ).re =
      (ℓ₀ / 2) * ‖hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) (uV4 lam zHat)‖ ^ 2 -
        (1 / 2) * ‖(uRes lam zHat).v‖ ^ 2 := by
    have hq := re_inner_mulQLp_deriv_self hℓ₀ vxx₁
    rwa [show hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) vxx₁ =
        hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) (uV4 lam zHat) by
      rw [← hkIterEvalL_hkLowerOrderLeL hℓ₀ (by omega : 2 < 3) (Nat.le_succ 3),
        hkLowerOrderLeL_succ_self]; rfl,
      show hkValueL (uΩ ℓ₀) 1 vxx₁ = hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl (uRes lam zHat).v.val by
      rw [show hkValueL (uΩ ℓ₀) 1 vxx₁ = hkIterDerivL (uΩ ℓ₀) 2 3 (by omega)
        (hkLowerOrderL (uΩ ℓ₀) 3 (uV4 lam zHat)) from rfl, hkIterDerivL_hkLowerOrderL, hv2_eq],
      show hkIterDerivL (uΩ ℓ₀) 1 1 le_rfl vxx₁ =
        hkIterDerivL (uΩ ℓ₀) 3 4 (by omega) (uV4 lam zHat) by
      rw [show hkIterDerivL (uΩ ℓ₀) 1 1 le_rfl vxx₁ = hkIterDerivL (uΩ ℓ₀) 3 3 le_rfl
        (hkLowerOrderL (uΩ ℓ₀) 3 (uV4 lam zHat)) from rfl, hkIterDerivL_hkLowerOrderL],
      ← H2Left.norm_def] at hq
  rw [hibp_4] at hR2; have hre_tot := congrArg Complex.re hR2
  rw [Complex.add_re, hterm1, Complex.neg_re, Complex.add_re, h13_re, hq2_re] at hre_tot; linarith

private lemma h2Left_deriv_right_eval_le {ℓ₀ : ℝ} {hℓ₀ : 0 < ℓ₀} (v : H2Left ℓ₀ hℓ₀) :
    ‖hkIterEvalL hℓ₀ (by omega : 1 < 2) (rightEndpt hℓ₀) v.val‖ ≤
      hkGagliardoConst 0 ℓ₀ * (hkClampedPoincareConst 0 ℓ₀ + 1) * ‖v‖ := by
  have hc_p := (hkClampedPoincareConst_pos 0 ℓ₀).le
  have hm1 : ‖hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) v.val‖ ≤
      (hkClampedPoincareConst 0 ℓ₀ + 1) * ‖v‖ := by linarith [norm_h2Left_deriv_le v, norm_nonneg v]
  have hm2 : ‖hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) v.val‖ +
      ‖hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl v.val‖ ≤ (hkClampedPoincareConst 0 ℓ₀ + 1) * ‖v‖ := by
    linarith [norm_h2Left_deriv_le v, (H2Left.norm_def v).symm.le]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg (hkGagliardoConst_pos hℓ₀).le
    (by linarith)) (norm_nonneg v)) ((norm_hkIterEvalL_sq_le_gagliardo hℓ₀ (by omega : 1 + 1 ≤ 2)
    (rightEndpt hℓ₀) v.val).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hm1 (sq_nonneg _)) hm2
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith)
    (norm_nonneg v)))).trans_eq (by ring)))

/-- Interface remainder estimate
`|Re (v_{xx}(ℓ₀) conj(v_x(ℓ₀)))| ≤ c / |λ|^{1/12} * (‖z‖² + ‖ẑ‖²)` for `1 ≤ |λ|`. -/
theorem undamped_interface_d2_d1_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      |(hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (domainV4 z) *
          star (hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀) (domainV4 z))).re| ≤
        c / |lam| ^ (1 / 12 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c₃, hc₃, hp₃⟩ := interface_w_d2_sq_bound hℓ₀ hℓ
  let C_v := hkGagliardoConst 0 ℓ₀ * (hkClampedPoincareConst 0 ℓ₀ + 1)
  have hc_v : 0 < C_v := mul_pos (hkGagliardoConst_pos hℓ₀)
    (by linarith [hkClampedPoincareConst_pos 0 ℓ₀])
  refine ⟨2 * Real.sqrt c₃ * C_v, by positivity, fun lam hlam zHat ↦ ?_⟩; dsimp only
  have hvxx_bd : ‖hkIterEvalL hℓ₀ (by omega : 2 < 4) (rightEndpt hℓ₀) (uV4 lam zHat)‖ ≤
      (Real.sqrt c₃ / |lam| ^ (1 / 12 : ℝ)) * (‖uRes lam zHat‖ + ‖zHat‖) := by
    rw [domain_trans_d2]; refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      ((hp₃ lam hlam zHat).trans ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt hc₃.le,
      show (|lam| ^ (1 / 12 : ℝ)) ^ 2 = |lam| ^ (1 / 6 : ℝ) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (lt_of_lt_of_le one_pos hlam).le]; norm_num]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg (norm_nonneg (uRes lam zHat)) (norm_nonneg zHat)]) (by positivity)
  have hvx_bd : ‖hkIterEvalL hℓ₀ (by omega : 1 < 4) (rightEndpt hℓ₀) (uV4 lam zHat)‖ ≤
      C_v * ‖uRes lam zHat‖ := by
    rw [← hkIterEvalL_hkLowerOrderLeL hℓ₀ (by omega : 1 < 2) (by omega : 2 ≤ 4), domainV4_spec]
    exact (h2Left_deriv_right_eval_le (uRes lam zHat).v).trans
      (mul_le_mul_of_nonneg_left (norm_v_le _) hc_v.le)
  have hXY : (‖uRes lam zHat‖ + ‖zHat‖) * ‖uRes lam zHat‖ ≤
      2 * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
    nlinarith [sq_nonneg (‖uRes lam zHat‖ - ‖zHat‖), sq_nonneg ‖zHat‖]
  refine ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])).trans
    ((mul_le_mul hvxx_bd hvx_bd (norm_nonneg _) (by positivity)).trans ?_)
  calc _ = (Real.sqrt c₃ / |lam| ^ (1 / 12 : ℝ) * C_v) *
          ((‖uRes lam zHat‖ + ‖zHat‖) * ‖uRes lam zHat‖) := by ring
    _ ≤ (Real.sqrt c₃ / |lam| ^ (1 / 12 : ℝ) * C_v) *
          (2 * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2)) := mul_le_mul_of_nonneg_left hXY (by positivity)
    _ = _ := by ring

/-- First multiplier source-term estimate
`|Re ⟪(x - ℓ₀) v_x, V̂⟫_{L²(0, ℓ₀)}| ≤ c / |λ|^{1/2} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)` for `1 ≤ |λ|`. -/
theorem undamped_mulQ_v_deriv_vVelHat_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      |(⟪mulQLp hℓ₀
          (hkIterDerivL (intervalOpens 0 ℓ₀) 1 2 (by omega)
            (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val), zHat.vVel⟫_ℂ).re| ≤
        c / |lam| ^ (1 / 2 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c_Vx, hc_Vx, hVx⟩ := undamped_vVel_deriv_resolvent_bound hℓ₀ hℓ
  have hc_p := hkClampedPoincareConst_pos 0 ℓ₀
  refine ⟨2 * ℓ₀ * (c_Vx + hkClampedPoincareConst 0 ℓ₀), by positivity, fun lam hlam zHat ↦ ?_⟩
  dsimp only; refine div_rpow_half_of_mul_lam hlam ?_
  have hmul_lam : |lam| * |(⟪mulQLp hℓ₀
        (hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uRes lam zHat).v.val), zHat.vVel⟫_ℂ).re| ≤
      ℓ₀ * (‖hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uV2 lam zHat).val‖ +
        ‖hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) zHat.v.val‖) * ‖zHat‖ := by
    rw [← inner_mulQLp_right]
    have h1 := abs_re_mul_I_lam_le lam
      (hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) (uRes lam zHat).v.val) (mulQLp hℓ₀ zHat.vVel)
    rw [sub_eq_iff_eq_add'.mp (beamResolventSol_R1s_deriv hℓ₀ hℓ lam zHat 1 (by omega))] at h1
    exact h1.trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul (norm_add_le _ _)
      ((norm_mulQLp_le hℓ₀ _).trans (mul_le_mul_of_nonneg_left (norm_vVel_le zHat) hℓ₀.le))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)))
  have hvHat_x : ‖hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) zHat.v.val‖ ≤
      hkClampedPoincareConst 0 ℓ₀ * |lam| ^ (1 / 2 : ℝ) * (‖uRes lam zHat‖ + ‖zHat‖) :=
    ((norm_h2Left_deriv_le zHat.v).trans (mul_le_mul_of_nonneg_left
      ((norm_v_le zHat).trans (le_add_of_nonneg_left (norm_nonneg _))) hc_p.le)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hlam (by norm_num))) hc_p.le)
  exact hmul_lam.trans (by linarith [mul_le_mul_of_nonneg_left (mul_zHat_le_two_rpow
    (add_nonneg hc_Vx.le hc_p.le) hlam (norm_nonneg (uRes lam zHat)) (norm_nonneg zHat) le_rfl
    ((add_le_add (hVx lam hlam zHat) hvHat_x).trans_eq (by ring))) hℓ₀.le])

/-- Second multiplier source-term estimate
`|Re ⟪(x - ℓ₀) v̂_x, V⟫_{L²(0, ℓ₀)}| ≤ c / |λ|^{1/2} * (‖z‖²_ℋ + ‖ẑ‖²_ℋ)` for `1 ≤ |λ|`. -/
theorem undamped_mulQ_vHat_deriv_vVel_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      |(⟪mulQLp hℓ₀ (hkIterDerivL (intervalOpens 0 ℓ₀) 1 2 (by omega) zHat.v.val),
        (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel⟫_ℂ).re| ≤
        c / |lam| ^ (1 / 2 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c_d3, hc_d3, hd3⟩ := undamped_v_d3_resolvent_bound hℓ₀ hℓ
  have hc_p := hkClampedPoincareConst_pos 0 ℓ₀
  refine ⟨ℓ₀ * hkClampedPoincareConst 0 ℓ₀ + 2 * (hkClampedPoincareConst 0 ℓ₀ + ℓ₀) * c_d3,
    by positivity, fun lam hlam zHat ↦ ?_⟩; dsimp only; refine div_rpow_half_of_mul_lam hlam ?_
  have hvHat_x_le := (norm_h2Left_deriv_le zHat.v).trans
    (mul_le_mul_of_nonneg_left (norm_v_le zHat) hc_p.le)
  have h1 := abs_re_mul_I_lam_right_le lam
    (mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) zHat.v.val)) (uRes lam zHat).vVel
  rw [eq_sub_of_add_eq (beamResolventSol_R2s hℓ₀ hℓ lam zHat), inner_sub_right,
    inner_mulQLp_h2Left_deriv_d4 hℓ₀ zHat.v (uV4 lam zHat), sub_neg_eq_add] at h1
  have hp1 : ‖⟪mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) zHat.v.val), zHat.vVel⟫_ℂ‖ ≤
      (ℓ₀ * hkClampedPoincareConst 0 ℓ₀) * |lam| ^ (1 / 2 : ℝ) *
        (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
    have hcs := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul
      ((norm_mulQLp_le hℓ₀ _).trans (mul_le_mul_of_nonneg_left hvHat_x_le hℓ₀.le))
      (norm_vVel_le zHat) (norm_nonneg _) (by positivity))
    have hY2 : ‖zHat‖ ^ 2 ≤ |lam| ^ (1 / 2 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) :=
      (le_add_of_nonneg_left (sq_nonneg ‖uRes lam zHat‖)).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hlam (by norm_num)))
    exact (hcs.trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hY2 (mul_nonneg hℓ₀.le hc_p.le)).trans_eq (by ring))
  have hp2 : ‖⟪hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) zHat.v.val +
        mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl zHat.v.val),
        hkIterDerivL (uΩ ℓ₀) 3 4 (by omega) (uV4 lam zHat)⟫_ℂ‖ ≤
      (2 * (hkClampedPoincareConst 0 ℓ₀ + ℓ₀) * c_d3) * |lam| ^ (1 / 2 : ℝ) *
        (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) := by
    have hq2 := (norm_mulQLp_le hℓ₀ (hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl zHat.v.val)).trans
      (mul_le_mul_of_nonneg_left ((H2Left.norm_def _).symm.trans_le (norm_v_le zHat)) hℓ₀.le)
    have hsum : ‖hkIterDerivL (uΩ ℓ₀) 1 2 (by omega) zHat.v.val +
          mulQLp hℓ₀ (hkIterDerivL (uΩ ℓ₀) 2 2 le_rfl zHat.v.val)‖ ≤
        (hkClampedPoincareConst 0 ℓ₀ + ℓ₀) * ‖zHat‖ := (norm_add_le _ _).trans (by linarith)
    have hcs := (norm_inner_le_norm (𝕜 := ℂ) _ (hkIterDerivL (uΩ ℓ₀) 3 4 (by omega)
        (uV4 lam zHat))).trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
    exact (hcs.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_zHat_le_two_rpow hc_d3.le
      hlam (norm_nonneg (uRes lam zHat)) (norm_nonneg zHat) le_rfl (hd3 lam hlam zHat))
      (by positivity : 0 ≤ hkClampedPoincareConst 0 ℓ₀ + ℓ₀)).trans_eq (by ring))
  exact h1.trans ((norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring)))

/-- High-frequency multiplier reduction bounding the undamped segment energy
`‖v‖²_{H²_l(0, ℓ₀)} + ‖V‖²_{L²(0, ℓ₀)}` by `ℓ₀ |v_{xx}(0)|²` plus an `O(|λ|^{-1/12})`
remainder for `1 ≤ |λ|`. -/
theorem undamped_energy_le_d2_zero_add_resolvent {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      let z := beamResolventSol hℓ₀ hℓ lam zHat
      ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v‖ ^ 2 + ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel‖ ^ 2 ≤
        ℓ₀ * ‖hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) (domainV4 z)‖ ^ 2 +
          c / |lam| ^ (1 / 12 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ^ 2 + ‖zHat‖ ^ 2) := by
  obtain ⟨c₁, hc₁, hb₁⟩ := undamped_interface_d2_d1_resolvent_bound hℓ₀ hℓ
  obtain ⟨c₂, hc₂, hb₂⟩ := undamped_mulQ_v_deriv_vVelHat_resolvent_bound hℓ₀ hℓ
  obtain ⟨c₃, hc₃, hb₃⟩ := undamped_mulQ_vHat_deriv_vVel_resolvent_bound hℓ₀ hℓ
  refine ⟨2 * (c₁ + c₂ + c₃), by linarith, fun lam hlam zHat ↦ ?_⟩; dsimp only
  have hid := undamped_multiplier_energy_identity hℓ₀ hℓ lam zHat
  have hr1 := (le_abs_self _).trans (hb₁ lam hlam zHat)
  have hr2 := ((le_abs_self _).trans (hb₂ lam hlam zHat)).trans
    (rpow_neg_div_half_le_twelfth hc₂.le hlam (by positivity))
  have hr3 := ((le_abs_self _).trans (hb₃ lam hlam zHat)).trans
    (rpow_neg_div_half_le_twelfth hc₃.le hlam (by positivity))
  linarith [sq_nonneg ‖(uRes lam zHat).v‖,
    show 2 * (c₁ / |lam| ^ (1 / 12 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) +
      c₂ / |lam| ^ (1 / 12 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) +
      c₃ / |lam| ^ (1 / 12 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2)) =
      2 * (c₁ + c₂ + c₃) / |lam| ^ (1 / 12 : ℝ) * (‖uRes lam zHat‖ ^ 2 + ‖zHat‖ ^ 2) from by ring]

end Papers.arxiv_2212_07110
end
