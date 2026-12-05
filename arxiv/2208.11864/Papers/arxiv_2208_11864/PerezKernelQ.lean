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

public import Papers.arxiv_2208_11864.PerezKernelP

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution Kernel $Q(x, y)$ Variable-Exponent Modular Bound

Formalizes the auxiliary kernel $Q(x, y) = \|x + y\|^{d + 1} e^{-\alpha_\infty \|x + y\|}$ and
proves its variable-exponent modular bound via Schur–Young $L^q$-convolution (`q = p_{\min}`,
`q = p_\infty`) and Cruz-Uribe–Fiorenza Lemma 3.26 tail comparison from Section 2 (lines
1009–1065) of Navas, Pineda, and Urbina (`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».perezKernelQ`,
  `Papers.«arxiv-2208.11864».perezKernelQ_modular_bound`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 1009–1065 (Dalmasso–Scotto 2017 / Cruz-Uribe–Fiorenza Lemma 3.26):
    `perezKernelQ`, `perezKernelQ_modular_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory MeasureTheory.VariableLebesgue Set

section PerezKernelQ

variable {d : ℕ}

/-- Auxiliary kernel $Q(x, y) = \|x + y\|^{d + 1} e^{-\alpha_\infty \|x + y\|}$ (line 999). -/
@[expose] noncomputable def perezKernelQ (d : ℕ) (αInf : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x + y‖ ^ (d + 1) * Real.exp (-αInf * ‖x + y‖)

/-- Definitional unfolding of `perezKernelQ`. -/
lemma perezKernelQ_def (d : ℕ) (αInf : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    perezKernelQ d αInf x y = ‖x + y‖ ^ (d + 1) * Real.exp (-αInf * ‖x + y‖) := rfl

private lemma exists_logHolderAtInf_bounds [NeZero d] {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemPGammaInf p) {pMin pMax : ℝ} (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ pInf C₂ : ℝ, pMin ≤ pInf ∧ pInf ≤ pMax ∧ 0 < C₂ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), |p x - pInf| ≤ C₂ / Real.log (Real.exp 1 + ‖x‖) := by
  obtain ⟨pInf, C₂, hC₂, hdecay⟩ := isLogHolderAtInf_iff.mp (obs_pgammaInf_isLogHolderAtInf hp hbd)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hstep : ∀ {δ : ℝ}, 0 < δ → ∃ z : EuclideanSpace ℝ (Fin d), |p z - pInf| < δ := by
    intro δ hδ
    set R := Real.exp (C₂ / δ + 1)
    have hR_pos : 0 < R := Real.exp_pos _
    have hnorm : ‖R • e₀‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he₀_norm, mul_one]
    have hlog_ge : C₂ / δ + 1 ≤ Real.log (Real.exp 1 + R) := by
      calc C₂ / δ + 1 = Real.log R := (Real.log_exp _).symm
        _ ≤ Real.log (Real.exp 1 + R) := Real.log_le_log hR_pos (by linarith [Real.exp_pos 1])
    have hlog_pos : 0 < Real.log (Real.exp 1 + R) :=
      Real.log_pos (by linarith [Real.one_le_exp zero_le_one, hR_pos])
    have h0 : C₂ = δ * (C₂ / δ) := by field_simp [hδ.ne']
    have hdiv : C₂ / Real.log (Real.exp 1 + R) < δ := by
      rw [div_lt_iff₀ hlog_pos]; nlinarith
    have h1 := hdecay (R • e₀) (Set.mem_univ _)
    rw [hnorm] at h1
    exact ⟨R • e₀, h1.trans_lt hdiv⟩
  refine ⟨pInf, C₂, ?_, ?_, hC₂, fun x ↦ hdecay x (Set.mem_univ x)⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨z, hz⟩ := hstep (show 0 < pMin - pInf by linarith)
    linarith [(hbd z).1, le_abs_self (p z - pInf)]
  · by_contra hlt; push Not at hlt
    obtain ⟨z, hz⟩ := hstep (show 0 < pInf - pMax by linarith)
    linarith [(hbd z).2, neg_le_abs (p z - pInf)]

private lemma convolution_exp_kernel_rpow_integral_le {αInf q : ℝ} (hα : 0 < αInf)
    (hq : 1 < q) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_nn : ∀ y, 0 ≤ u y)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_q_int : Integrable (fun y ↦ u y ^ q) volume) :
    let K : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z‖ ^ (d + 1) * Real.exp (-αInf * ‖z‖)
    let M : ℝ := max 1 (∫ z : EuclideanSpace ℝ (Fin d), K z)
    (∀ x, Integrable (fun y ↦ K (x + y) * u y) volume) ∧
      Integrable (fun x ↦ (∫ y, K (x + y) * u y) ^ q) volume ∧
      (∫ x, (∫ y, K (x + y) * u y) ^ q) ≤ M ^ (q + 1) * ∫ y, u y ^ q := by
  intro K M
  have hK_cont : Continuous K :=
    (continuous_norm.pow (d + 1)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
  have hK_nn : ∀ z, 0 ≤ K z := fun z ↦ by dsimp [K]; positivity
  have hK_int : Integrable K volume := by
    have h1 := integrable_rpow_mul_exp_neg_norm d (m := (d : ℝ) + 1) (α := αInf) (by positivity) hα
    refine h1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [K]; rw [← Real.rpow_natCast]; push_cast; rfl
  obtain ⟨CK, hCK, hK_bdd⟩ := rpow_mul_exp_neg_le_const (m := (d : ℝ) + 1) (α := αInf)
    (by positivity) hα
  have hK_le_CK : ∀ z, K z ≤ CK := fun z ↦ by
    have h1 := hK_bdd ‖z‖ (norm_nonneg z)
    dsimp [K]; rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  let IK : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), K z
  have hIK_nn : 0 ≤ IK := integral_nonneg hK_nn
  have hM_ge1 : 1 ≤ M := le_max_left 1 IK
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hIK_le_M : IK ≤ M := le_max_right 1 IK
  have hKx_int : ∀ x, Integrable (fun y ↦ K (x + y)) volume := fun x ↦
    hK_int.comp_add_left x
  have hKx_eq : ∀ x, (∫ y, K (x + y)) = IK := fun x ↦ integral_add_left_eq_self K x
  have hKy_int : ∀ y, Integrable (fun x ↦ K (x + y)) volume := fun y ↦
    hK_int.comp_add_right y
  have hKy_eq : ∀ y, (∫ x, K (x + y)) = IK := fun y ↦ integral_add_right_eq_self K y
  let q' : ℝ := q / (q - 1)
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq
  have hq'_pos : 0 < q' := div_pos (zero_lt_one.trans hq) hq_sub_pos
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_conj : Real.HolderConjugate q q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp [q']; field_simp [hq_sub_pos.ne']; ring
  have hq_inv : 1 / q + 1 / q' = 1 := by simpa only [one_div] using hq_conj.inv_add_inv_eq_one
  have hKuq_int : ∀ x, Integrable (fun y ↦ K (x + y) * u y ^ q) volume := by
    intro x
    refine (hu_q_int.const_mul CK).mono'
      ((hK_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable.mul
        (hu_meas.aemeasurable.pow_const q).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ K (x + y) * u y ^ q := mul_nonneg (hK_nn _) (Real.rpow_nonneg (hu_nn y) q)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hK_le_CK _) (Real.rpow_nonneg (hu_nn y) q)
  have hKu_int : ∀ x, Integrable (fun y ↦ K (x + y) * u y) volume := by
    intro x
    refine (((hKx_int x).div_const q').add ((hKuq_int x).div_const q)).mono'
      ((hK_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable.mul hu_meas)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ K (x + y) * u y := mul_nonneg (hK_nn _) (hu_nn y)
    rw [Real.norm_of_nonneg hnn]
    have hy := hq_conj.mul_le_rpow_div_add_rpow_div
      (s := K (x + y) ^ (1 / q) * u y) (t := K (x + y) ^ (1 / q'))
      (mul_nonneg (Real.rpow_nonneg (hK_nn _) _) (hu_nn y))
      (Real.rpow_nonneg (hK_nn _) _)
    have hab : (K (x + y) ^ (1 / q) * u y) * K (x + y) ^ (1 / q') = K (x + y) * u y := by
      calc (K (x + y) ^ (1 / q) * u y) * K (x + y) ^ (1 / q')
          = (K (x + y) ^ (1 / q) * K (x + y) ^ (1 / q')) * u y := by ring
        _ = K (x + y) ^ (1 / q + 1 / q') * u y := by
              rw [← Real.rpow_add' (hK_nn _) (by positivity)]
        _ = K (x + y) * u y := by rw [hq_inv, Real.rpow_one]
    have haq : (K (x + y) ^ (1 / q) * u y) ^ q = K (x + y) * u y ^ q := by
      rw [Real.mul_rpow (Real.rpow_nonneg (hK_nn _) _) (hu_nn y),
        ← Real.rpow_mul (hK_nn _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hbq' : (K (x + y) ^ (1 / q')) ^ q' = K (x + y) := by
      rw [← Real.rpow_mul (hK_nn _), one_div_mul_cancel hq'_pos.ne', Real.rpow_one]
    rw [hab, haq, hbq'] at hy
    change K (x + y) * u y ≤ K (x + y) / q' + K (x + y) * u y ^ q / q
    linarith
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, K (x + y) * u y ^ q
  have hH_nn : ∀ x, 0 ≤ H x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (hK_nn _) (Real.rpow_nonneg (hu_nn y) q)
  have hpt_q : ∀ x, (∫ y, K (x + y) * u y) ^ q ≤ M ^ q * H x := by
    intro x
    by_cases hHx0 : H x = 0
    · have hae0 : ∀ᵐ y ∂volume, K (x + y) * u y ^ q = 0 :=
        (integral_eq_zero_iff_of_nonneg
          (fun y ↦ mul_nonneg (hK_nn _) (Real.rpow_nonneg (hu_nn y) q)) (hKuq_int x)).mp hHx0
      have hae_ku : ∀ᵐ y ∂volume, K (x + y) * u y = 0 := by
        refine hae0.mono fun y hy ↦ ?_
        rcases mul_eq_zero.mp hy with hK0 | huq0
        · rw [hK0, zero_mul]
        · rw [(Real.rpow_eq_zero (hu_nn y) hq_pos.ne').mp huq0, mul_zero]
      rw [integral_eq_zero_of_ae hae_ku, Real.zero_rpow hq_pos.ne', hHx0, mul_zero]
    · have hHx_pos : 0 < H x := lt_of_le_of_ne (hH_nn x) (Ne.symm hHx0)
      let t : ℝ := (H x / M) ^ (1 / (q * q'))
      have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hHx_pos hM_pos) _
      have hdom_y : ∀ y, K (x + y) * u y ≤
          (t ^ (-q) / q) * (K (x + y) * u y ^ q) + (t ^ q' / q') * K (x + y) := by
        intro y
        have hy := hq_conj.mul_le_rpow_div_add_rpow_div
          (s := t⁻¹ * K (x + y) ^ (1 / q) * u y) (t := t * K (x + y) ^ (1 / q'))
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (Real.rpow_nonneg (hK_nn _) _))
            (hu_nn y))
          (mul_nonneg ht_pos.le (Real.rpow_nonneg (hK_nn _) _))
        have hab : (t⁻¹ * K (x + y) ^ (1 / q) * u y) * (t * K (x + y) ^ (1 / q')) =
            K (x + y) * u y := by
          calc (t⁻¹ * K (x + y) ^ (1 / q) * u y) * (t * K (x + y) ^ (1 / q'))
              = (t⁻¹ * t) * (K (x + y) ^ (1 / q) * K (x + y) ^ (1 / q')) * u y := by ring
            _ = 1 * K (x + y) ^ (1 / q + 1 / q') * u y := by
                  rw [inv_mul_cancel₀ ht_pos.ne', ← Real.rpow_add' (hK_nn _) (by positivity)]
            _ = K (x + y) * u y := by rw [hq_inv, Real.rpow_one, one_mul]
        have haq : (t⁻¹ * K (x + y) ^ (1 / q) * u y) ^ q =
            t ^ (-q) * (K (x + y) * u y ^ q) := by
          rw [Real.mul_rpow (by positivity) (hu_nn y),
            Real.mul_rpow (inv_nonneg.mpr ht_pos.le) (Real.rpow_nonneg (hK_nn _) _),
            Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le,
            ← Real.rpow_mul (hK_nn _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          ring
        have hbq' : (t * K (x + y) ^ (1 / q')) ^ q' = t ^ q' * K (x + y) := by
          rw [Real.mul_rpow ht_pos.le (Real.rpow_nonneg (hK_nn _) _),
            ← Real.rpow_mul (hK_nn _), one_div_mul_cancel hq'_pos.ne', Real.rpow_one]
        rw [hab, haq, hbq'] at hy
        calc K (x + y) * u y ≤ t ^ (-q) * (K (x + y) * u y ^ q) / q +
              t ^ q' * K (x + y) / q' := hy
          _ = (t ^ (-q) / q) * (K (x + y) * u y ^ q) + (t ^ q' / q') * K (x + y) := by ring
      have hint_step : (∫ y, K (x + y) * u y) ≤
          (t ^ (-q) / q) * H x + (t ^ q' / q') * M := by
        calc ∫ y, K (x + y) * u y
            ≤ ∫ y, ((t ^ (-q) / q) * (K (x + y) * u y ^ q) + (t ^ q' / q') * K (x + y)) :=
              integral_mono (hKu_int x)
                (((hKuq_int x).const_mul _).add ((hKx_int x).const_mul _)) hdom_y
          _ = (t ^ (-q) / q) * H x + (t ^ q' / q') * IK := by
              rw [integral_add ((hKuq_int x).const_mul _) ((hKx_int x).const_mul _),
                integral_const_mul, integral_const_mul, hKx_eq x]
          _ ≤ (t ^ (-q) / q) * H x + (t ^ q' / q') * M := by
              have : 0 ≤ t ^ q' / q' := by positivity
              nlinarith
      have ht_neg_q : t ^ (-q) * H x = H x ^ (1 / q) * M ^ (1 / q') := by
        have h1 : t ^ (-q) = (H x / M) ^ (-1 / q') := by
          dsimp [t]
          rw [← Real.rpow_mul (by positivity)]
          congr 1; field_simp [hq_pos.ne', hq'_pos.ne']
        rw [h1, Real.div_rpow hHx_pos.le hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
        have hHx_id : H x ^ (-1 / q') * H x = H x ^ (1 / q) := by
          calc H x ^ (-1 / q') * H x = H x ^ (-1 / q') * H x ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = H x ^ (-1 / q' + 1) := (Real.rpow_add hHx_pos _ _).symm
            _ = H x ^ (1 / q) := by congr 1; rw [neg_div]; linarith [hq_inv]
        have hM_id : M ^ (-(-1 / q')) = M ^ (1 / q') := by congr 1; ring
        calc H x ^ (-1 / q') * M ^ (-(-1 / q')) * H x
            = (H x ^ (-1 / q') * H x) * M ^ (-(-1 / q')) := by ring
          _ = H x ^ (1 / q) * M ^ (1 / q') := by rw [hHx_id, hM_id]
      have ht_q' : t ^ q' * M = H x ^ (1 / q) * M ^ (1 / q') := by
        have h1 : t ^ q' = (H x / M) ^ (1 / q) := by
          dsimp [t]
          rw [← Real.rpow_mul (by positivity)]
          congr 1; field_simp [hq_pos.ne', hq'_pos.ne']
        rw [h1, Real.div_rpow hHx_pos.le hM_pos.le]
        have hM_id : (M ^ (1 / q))⁻¹ * M = M ^ (1 / q') := by
          rw [← Real.rpow_neg hM_pos.le]
          calc M ^ (-(1 / q)) * M = M ^ (-(1 / q)) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = M ^ (-(1 / q) + 1) := (Real.rpow_add hM_pos _ _).symm
            _ = M ^ (1 / q') := by congr 1; linarith [hq_inv]
        calc H x ^ (1 / q) / M ^ (1 / q) * M
            = H x ^ (1 / q) * ((M ^ (1 / q))⁻¹ * M) := by rw [div_eq_mul_inv]; ring
          _ = H x ^ (1 / q) * M ^ (1 / q') := by rw [hM_id]
      have hint_le_gm : (∫ y, K (x + y) * u y) ≤ H x ^ (1 / q) * M ^ (1 / q') := by
        calc ∫ y, K (x + y) * u y ≤ (t ^ (-q) / q) * H x + (t ^ q' / q') * M := hint_step
          _ = (1 / q) * (t ^ (-q) * H x) + (1 / q') * (t ^ q' * M) := by ring
          _ = (1 / q + 1 / q') * (H x ^ (1 / q) * M ^ (1 / q')) := by rw [ht_neg_q, ht_q']; ring
          _ = H x ^ (1 / q) * M ^ (1 / q') := by rw [hq_inv, one_mul]
      calc (∫ y, K (x + y) * u y) ^ q
          ≤ (H x ^ (1 / q) * M ^ (1 / q')) ^ q :=
            Real.rpow_le_rpow (integral_nonneg fun y ↦ mul_nonneg (hK_nn _) (hu_nn y))
              hint_le_gm hq_pos.le
        _ = M ^ (q - 1) * H x := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hHx_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one,
              ← Real.rpow_mul hM_pos.le]
            have hqq' : 1 / q' * q = q - 1 := by
              have hsub : 1 / q' = 1 - 1 / q := by linarith
              rw [hsub]; field_simp [hq_pos.ne']
            rw [hqq', mul_comm]
        _ ≤ M ^ q * H x :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)) (hH_nn x)
  have hΦ_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ K (p.1 + p.2) * u p.2 ^ q)
      (volume.prod volume) :=
    ((hK_cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable).mul
      ((hu_meas.aemeasurable.pow_const q).aestronglyMeasurable.comp_snd)
  have hΦ_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ K (p.1 + p.2) * u p.2 ^ q)
      (volume.prod volume) := by
    rw [integrable_prod_iff' hΦ_meas]
    refine ⟨Filter.Eventually.of_forall fun y ↦ (hKy_int y).mul_const (u y ^ q), ?_⟩
    have heq : (fun y ↦ ∫ x, ‖K (x + y) * u y ^ q‖) = (fun y ↦ IK * u y ^ q) := by
      ext y
      have h1 : ∀ x, ‖K (x + y) * u y ^ q‖ = K (x + y) * u y ^ q := fun x ↦
        Real.norm_of_nonneg (mul_nonneg (hK_nn _) (Real.rpow_nonneg (hu_nn y) q))
      simp_rw [h1, integral_mul_const, hKy_eq y]
    rw [heq]; exact hu_q_int.const_mul IK
  have hH_int : Integrable H volume := hΦ_prod.integral_prod_left
  have hH_int_eq : (∫ x, H x) = IK * ∫ y, u y ^ q := by
    calc ∫ x, H x = ∫ y, ∫ x, K (x + y) * u y ^ q := MeasureTheory.integral_integral_swap hΦ_prod
      _ = ∫ y, IK * u y ^ q := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [integral_mul_const, hKy_eq y, mul_comm]
      _ = IK * ∫ y, u y ^ q := integral_const_mul _ _
  have hT_meas : AEStronglyMeasurable (fun x ↦ (∫ y, K (x + y) * u y) ^ q) volume := by
    have h1 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ K (p.1 + p.2) * u p.2)
        (volume.prod volume) :=
      ((hK_cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable).mul
        hu_meas.comp_snd
    exact (h1.integral_prod_right'.aemeasurable.pow_const q).aestronglyMeasurable
  have hTq_int : Integrable (fun x ↦ (∫ y, K (x + y) * u y) ^ q) volume := by
    refine (hH_int.const_mul (M ^ q)).mono' hT_meas (Filter.Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ (∫ y, K (x + y) * u y) ^ q :=
      Real.rpow_nonneg (integral_nonneg fun y ↦ mul_nonneg (hK_nn _) (hu_nn y)) q
    rw [Real.norm_of_nonneg hnn]
    exact hpt_q x
  refine ⟨hKu_int, hTq_int, ?_⟩
  calc ∫ x, (∫ y, K (x + y) * u y) ^ q
      ≤ ∫ x, M ^ q * H x := integral_mono hTq_int (hH_int.const_mul (M ^ q)) hpt_q
    _ = M ^ q * (IK * ∫ y, u y ^ q) := by rw [integral_const_mul, hH_int_eq]
    _ ≤ M ^ q * (M * ∫ y, u y ^ q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hIK_le_M
            (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_nn y) q))
          (by positivity)
    _ = M ^ (q + 1) * ∫ y, u y ^ q := by
        rw [Real.rpow_add_one hM_pos.ne']; ring

/-- **Modular bound for kernel $Q(x, y)$** (lines 1009–1065): for $d \ge 1$, $\alpha_\infty > 0$,
and $p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$ with $1 < p_{\min} \le p(x) \le p_{\max} <
\infty$, there exists $C > 0$ such that for every measurable $f$ with $\int |f(y)|^{p(y)}
\gamma_d(dy) \le 1$, the convolution $\int Q(x, y) |f(y)| e^{-\|y\|^2 / p(y)}\,dy$ exists for all
$x$ and satisfies $\int_{\mathbb{R}^d} \bigl(\int_{\mathbb{R}^d} Q(x, y) |f(y)|
e^{-\|y\|^2 / p(y)}\,dy\bigr)^{p(x)}\,dx \le C$. -/
theorem perezKernelQ_modular_bound [NeZero d] {αInf pMin pMax : ℝ} (hα : 0 < αInf)
    (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemPGammaInf p) (hp_meas : AEStronglyMeasurable p volume)
    (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      AEStronglyMeasurable f volume →
      Integrable (fun y ↦ |f y| ^ p y * gaussianDensity d y) volume →
      (∫ y : EuclideanSpace ℝ (Fin d), |f y| ^ p y * gaussianDensity d y) ≤ 1 →
      (∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) volume) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∫ y : EuclideanSpace ℝ (Fin d),
          perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) ^ p x) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin d),
        (∫ y : EuclideanSpace ℝ (Fin d),
          perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) ^ p x) ≤ C := by
  obtain ⟨pInf, C₂, hpInf_lo, hpInf_hi, hC₂, hdecay⟩ := exists_logHolderAtInf_bounds hp hbd
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  have hpInf_gt1 : 1 < pInf := hpMin.trans_le hpInf_lo
  have hpInf_pos : 0 < pInf := zero_lt_one.trans hpInf_gt1
  have hpMax_pos : 0 < pMax := hpMin_pos.trans_le hpMax
  let K : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z‖ ^ (d + 1) * Real.exp (-αInf * ‖z‖)
  let M : ℝ := max 1 (∫ z : EuclideanSpace ℝ (Fin d), K z)
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hK_int : Integrable K volume := by
    have h1 := integrable_rpow_mul_exp_neg_norm d (m := (d : ℝ) + 1) (α := αInf) (by positivity) hα
    refine h1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [K]; rw [← Real.rpow_natCast]; push_cast; rfl
  obtain ⟨CK, hCK, hK_bdd⟩ := rpow_mul_exp_neg_le_const (m := (d : ℝ) + 1) (α := αInf)
    (by positivity) hα
  have hK_le_CK : ∀ z, K z ≤ CK := fun z ↦ by
    have h1 := hK_bdd ‖z‖ (norm_nonneg z)
    dsimp [K]; rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  let I₀ : ℝ := Real.pi ^ ((d : ℝ) / 2)
  have hI₀_pos : 0 < I₀ := Real.rpow_pos_of_pos Real.pi_pos _
  let N : ℝ := (d : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hint_tail : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ((Real.exp 1 + ‖y‖) ^ (-N)) ^ pMin) volume := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) < N * pMin := by
      rw [finrank_euclideanSpace_fin]; dsimp [N]; nlinarith
    refine (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
      (r := N * pMin) hfin).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact (((continuous_const.add continuous_norm).measurable.pow_const (-N)).pow_const
        pMin).aestronglyMeasurable
    · have hbase1 : 1 + ‖y‖ ≤ Real.exp 1 + ‖y‖ := by linarith [Real.one_le_exp zero_le_one]
      have hpos1 : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
      have hnn : 0 ≤ ((Real.exp 1 + ‖y‖) ^ (-N)) ^ pMin := by positivity
      rw [Real.norm_of_nonneg hnn, ← Real.rpow_mul (by linarith)]
      have hneg : -N * pMin = -(N * pMin) := by ring
      rw [hneg]
      exact Real.rpow_le_rpow_of_nonpos hpos1 hbase1 (by nlinarith)
  let I_tail : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ((Real.exp 1 + ‖y‖) ^ (-N)) ^ pMin
  have hI_tail_nn : 0 ≤ I_tail := integral_nonneg fun _ ↦ by positivity
  let D₁ : ℝ := max 1 (M + CK * I₀)
  have hD₁_ge1 : 1 ≤ D₁ := le_max_left 1 _
  have hD₁_pos : 0 < D₁ := zero_lt_one.trans_le hD₁_ge1
  let C_cu : ℝ := Real.exp (C₂ * N)
  let C : ℝ := (2 : ℝ) ^ pMax *
    (D₁ ^ (pMax - pMin) * (M ^ (pMin + 1) * I₀) +
      M ^ pMax * (C_cu * (M ^ (pInf + 1) * (C_cu * I₀ + I_tail)) + I_tail))
  refine ⟨C, by positivity, fun f hf_meas hf_int hf_le1 ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ |f y| * Real.exp (-‖y‖ ^ 2 / p y)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by dsimp [g]; positivity
  have hg_meas : AEStronglyMeasurable g volume := by
    have h1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y‖ ^ 2 / p y) volume :=
      ((continuous_norm.pow 2).neg.measurable.aemeasurable.div
        hp_meas.aemeasurable).aestronglyMeasurable
    exact hf_meas.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable h1)
  have hgp_eq : ∀ y, g y ^ p y = I₀ * (|f y| ^ p y * gaussianDensity d y) := by
    intro y
    have hpy_pos : 0 < p y := hpMin_pos.trans_le (hbd y).1
    dsimp [g, I₀]
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, gaussianDensity_def]
    have hexp : -‖y‖ ^ 2 / p y * p y = -‖y‖ ^ 2 := div_mul_cancel₀ _ hpy_pos.ne'
    have hpi : Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add Real.pi_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [hexp]; calc |f y| ^ p y * Real.exp (-‖y‖ ^ 2)
        = (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2)) *
            (|f y| ^ p y * Real.exp (-‖y‖ ^ 2)) := by rw [hpi, one_mul]
      _ = _ := by ring
  have hgp_int : Integrable (fun y ↦ g y ^ p y) volume := by
    simpa [hgp_eq] using hf_int.const_mul I₀
  have hgp_le : (∫ y, g y ^ p y) ≤ I₀ := by
    simp_rw [hgp_eq]; rw [integral_const_mul]
    exact mul_le_of_le_one_right hI₀_pos.le hf_le1
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if 1 ≤ g y then g y else 0
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if g y < 1 then g y else 0
  have hg_split : ∀ y, g y = g₁ y + g₂ y := fun y ↦ by
    dsimp [g₁, g₂]; split_ifs with h1 h2 <;> linarith
  have hg₁_nn : ∀ y, 0 ≤ g₁ y := fun y ↦ by dsimp [g₁]; split_ifs <;> [exact hg_nn y; exact le_rfl]
  have hg₂_nn : ∀ y, 0 ≤ g₂ y := fun y ↦ by dsimp [g₂]; split_ifs <;> [exact hg_nn y; exact le_rfl]
  have hg₂_le1 : ∀ y, g₂ y ≤ 1 := fun y ↦ by
    dsimp [g₂]; split_ifs with h1 <;> [exact h1.le; exact zero_le_one]
  have hg₁_meas : AEStronglyMeasurable g₁ volume := by
    refine (hg_meas.indicator (measurableSet_le (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      measurable_const hg_meas.measurable_mk)).congr ?_
    filter_upwards [hg_meas.ae_eq_mk] with y hy
    change Set.indicator {z | (1 : ℝ) ≤ hg_meas.mk g z} g y = g₁ y
    rw [Set.indicator_apply]
    by_cases h1 : (1 : ℝ) ≤ g y
    · have hmk : (1 : ℝ) ≤ hg_meas.mk g y := by simpa [hy] using h1
      simp [Set.mem_ofPred_eq, h1, hmk, g₁]
    · have hmk : ¬ (1 : ℝ) ≤ hg_meas.mk g y := by simpa [hy] using h1
      simp [Set.mem_ofPred_eq, h1, hmk, g₁]
  have hg₂_meas : AEStronglyMeasurable g₂ volume := by
    refine (hg_meas.indicator (measurableSet_lt (g := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      hg_meas.measurable_mk measurable_const)).congr ?_
    filter_upwards [hg_meas.ae_eq_mk] with y hy
    change Set.indicator {z | hg_meas.mk g z < (1 : ℝ)} g y = g₂ y
    rw [Set.indicator_apply]
    by_cases h1 : g y < 1
    · have hmk : hg_meas.mk g y < 1 := by simpa [hy] using h1
      simp [Set.mem_ofPred_eq, h1, hmk, g₂]
    · have hmk : ¬ hg_meas.mk g y < 1 := by simpa [hy] using h1
      simp [Set.mem_ofPred_eq, h1, hmk, g₂]
  have hg₁_rpow_le : ∀ y, g₁ y ^ pMin ≤ g y ^ p y := by
    intro y; dsimp [g₁]; split_ifs with h1
    · exact Real.rpow_le_rpow_of_exponent_le h1 (hbd y).1
    · rw [Real.zero_rpow hpMin_pos.ne']
      exact Real.rpow_nonneg (hg_nn y) _
  have hg₁_q_int : Integrable (fun y ↦ g₁ y ^ pMin) volume :=
    hgp_int.mono' (hg₁_meas.aemeasurable.pow_const pMin).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg₁_nn y) pMin)]; exact hg₁_rpow_le y)
  have hg₁_q_le : (∫ y, g₁ y ^ pMin) ≤ I₀ :=
    (integral_mono hg₁_q_int hgp_int hg₁_rpow_le).trans hgp_le
  have hg₂_p_le : ∀ y, g₂ y ^ p y ≤ g y ^ p y := by
    intro y; dsimp [g₂]; split_ifs with h1
    · exact le_rfl
    · rw [Real.zero_rpow (hpMin_pos.trans_le (hbd y).1).ne']
      exact Real.rpow_nonneg (hg_nn y) _
  have hg₂_p_int : Integrable (fun y ↦ g₂ y ^ p y) volume :=
    hgp_int.mono' (hg₂_meas.aemeasurable.pow hp_meas.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg₂_nn y) _)]; exact hg₂_p_le y)
  have hg₂_p_le_I₀ : (∫ y, g₂ y ^ p y) ≤ I₀ :=
    (integral_mono hg₂_p_int hgp_int hg₂_p_le).trans hgp_le
  have hg₂_q_int : Integrable (fun y ↦ g₂ y ^ pInf) volume :=
    ((hg₂_p_int.const_mul C_cu).add hint_tail).mono'
      (hg₂_meas.aemeasurable.pow_const pInf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg₂_nn y) pInf)]
        exact rpow_expInf_le_exp_mul_rpow_add_tail hC₂.le hN_pos hpMin_pos hpInf_lo
          (hg₂_nn y) (hg₂_le1 y) (hdecay y))
  obtain ⟨hKg₁_int, hTg₁_q_int, hTg₁_q_le⟩ :=
    convolution_exp_kernel_rpow_integral_le hα hpMin hg₁_nn hg₁_meas hg₁_q_int
  obtain ⟨hKg₂_int, hTg₂_q_int, hTg₂_q_le⟩ :=
    convolution_exp_kernel_rpow_integral_le hα hpInf_gt1 hg₂_nn hg₂_meas hg₂_q_int
  let Tg₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, K (x + y) * g₁ y
  let Tg₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, K (x + y) * g₂ y
  have hTg₁_nn : ∀ x, 0 ≤ Tg₁ x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (by dsimp [K]; positivity) (hg₁_nn y)
  have hTg₂_nn : ∀ x, 0 ≤ Tg₂ x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (by dsimp [K]; positivity) (hg₂_nn y)
  have hQ_int : ∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) volume := by
    intro x
    have hrew : (fun y ↦ perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) =
        (fun y ↦ K (x + y) * g₁ y + K (x + y) * g₂ y) := by
      ext y; dsimp [K]; change _ = K (x + y) * g₁ y + K (x + y) * g₂ y
      rw [perezKernelQ_def, show |f y| * Real.exp (-‖y‖ ^ 2 / p y) = g y from rfl, hg_split y]; ring
    rw [hrew]
    exact (hKg₁_int x).add (hKg₂_int x)
  have hTg_eq : ∀ x, (∫ y, perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) =
      Tg₁ x + Tg₂ x := by
    intro x
    have hrew : (fun y ↦ perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) =
        (fun y ↦ K (x + y) * g₁ y + K (x + y) * g₂ y) := by
      ext y; dsimp [K]; change _ = K (x + y) * g₁ y + K (x + y) * g₂ y
      rw [perezKernelQ_def, show |f y| * Real.exp (-‖y‖ ^ 2 / p y) = g y from rfl, hg_split y]; ring
    rw [hrew, integral_add (hKg₁_int x) (hKg₂_int x)]
  have hTg₁_le_D₁ : ∀ x, Tg₁ x ≤ D₁ := by
    intro x
    have hg₁_le_q : ∀ y, g₁ y ≤ 1 + g₁ y ^ pMin := by
      intro y; dsimp [g₁]; split_ifs with h1
      · linarith [Real.self_le_rpow_of_one_le h1 hpMin.le]
      · linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) pMin]
    have hdom : ∀ y, K (x + y) * g₁ y ≤ K (x + y) + CK * g₁ y ^ pMin := by
      intro y
      have hK_nn : 0 ≤ K (x + y) := by dsimp [K]; positivity
      calc K (x + y) * g₁ y ≤ K (x + y) * (1 + g₁ y ^ pMin) :=
            mul_le_mul_of_nonneg_left (hg₁_le_q y) hK_nn
        _ = K (x + y) + K (x + y) * g₁ y ^ pMin := by ring
        _ ≤ K (x + y) + CK * g₁ y ^ pMin := by gcongr; exact hK_le_CK _
    have hint1 : Integrable (fun y ↦ K (x + y)) volume := hK_int.comp_add_left x
    calc Tg₁ x ≤ ∫ y, (K (x + y) + CK * g₁ y ^ pMin) :=
          integral_mono (hKg₁_int x) (hint1.add (hg₁_q_int.const_mul CK)) hdom
      _ = (∫ y, K (x + y)) + CK * ∫ y, g₁ y ^ pMin := by
          rw [integral_add hint1 (hg₁_q_int.const_mul CK), integral_const_mul]
      _ ≤ M + CK * I₀ := by
          rw [integral_add_left_eq_self K x]
          exact add_le_add (le_max_right 1 _) (mul_le_mul_of_nonneg_left hg₁_q_le hCK.le)
      _ ≤ D₁ := le_max_right 1 _
  have hTg₁_p_le : ∀ x, Tg₁ x ^ p x ≤ D₁ ^ (pMax - pMin) * Tg₁ x ^ pMin := by
    intro x
    have hdiv_le1 : Tg₁ x / D₁ ≤ 1 := (div_le_one hD₁_pos).mpr (hTg₁_le_D₁ x)
    have hpow := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (hTg₁_nn x) hD₁_pos.le)
      hdiv_le1 hpMin_pos.le (hbd x).1
    rw [Real.div_rpow (hTg₁_nn x) hD₁_pos.le, Real.div_rpow (hTg₁_nn x) hD₁_pos.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hD₁_pos _)] at hpow
    calc Tg₁ x ^ p x ≤ Tg₁ x ^ pMin / D₁ ^ pMin * D₁ ^ p x := hpow
      _ = (D₁ ^ p x / D₁ ^ pMin) * Tg₁ x ^ pMin := by ring
      _ ≤ (D₁ ^ pMax / D₁ ^ pMin) * Tg₁ x ^ pMin :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD₁_ge1 (hbd x).2)
              (by positivity)) (Real.rpow_nonneg (hTg₁_nn x) pMin)
      _ = D₁ ^ (pMax - pMin) * Tg₁ x ^ pMin := by
          rw [← Real.rpow_sub hD₁_pos]
  have hTg₂_le_M : ∀ x, Tg₂ x ≤ M := by
    intro x
    have hint1 : Integrable (fun y ↦ K (x + y)) volume := hK_int.comp_add_left x
    calc Tg₂ x ≤ ∫ y, K (x + y) :=
          integral_mono (hKg₂_int x) hint1 fun y ↦
            mul_le_of_le_one_right (by dsimp [K]; positivity) (hg₂_le1 y)
      _ = ∫ z, K z := integral_add_left_eq_self K x
      _ ≤ M := le_max_right 1 _
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Tg₂ x / M
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦ div_nonneg (hTg₂_nn x) hM_pos.le
  have hG_le1 : ∀ x, G x ≤ 1 := fun x ↦ (div_le_one hM_pos).mpr (hTg₂_le_M x)
  have hG_meas : AEStronglyMeasurable G volume := by
    have hK_prod : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ K (q.1 + q.2) * g₂ q.2)
        (volume.prod volume) :=
      (((continuous_norm.pow (d + 1)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_norm))).comp
          (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul hg₂_meas.comp_snd
    have hTg₂_meas : AEStronglyMeasurable Tg₂ volume := hK_prod.integral_prod_right'
    have hG_eq : G = fun x ↦ Tg₂ x * M⁻¹ := by ext x; simp [G, div_eq_mul_inv]
    rw [hG_eq]
    exact hTg₂_meas.mul aestronglyMeasurable_const
  have hG_inf_int : Integrable (fun x ↦ G x ^ pInf) volume := by
    have heq : (fun x ↦ G x ^ pInf) = (fun x ↦ M ^ (-pInf) * Tg₂ x ^ pInf) := by
      ext x; dsimp [G]
      rw [Real.div_rpow (hTg₂_nn x) hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le, mul_comm]
    rw [heq]; exact hTg₂_q_int.const_mul _
  have hG_inf_le : (∫ x, G x ^ pInf) ≤ M ^ (pInf + 1) * ∫ y, g₂ y ^ pInf := by
    have heq : (fun x ↦ G x ^ pInf) = (fun x ↦ M ^ (-pInf) * Tg₂ x ^ pInf) := by
      ext x; dsimp [G]
      rw [Real.div_rpow (hTg₂_nn x) hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le, mul_comm]
    rw [heq, integral_const_mul]
    have hM_neg_le1 : M ^ (-pInf) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hM_ge1 (by linarith)
    calc M ^ (-pInf) * ∫ x, Tg₂ x ^ pInf ≤ 1 * ∫ x, Tg₂ x ^ pInf :=
          mul_le_mul_of_nonneg_right hM_neg_le1
            (integral_nonneg fun x ↦ Real.rpow_nonneg (hTg₂_nn x) pInf)
      _ = ∫ x, Tg₂ x ^ pInf := one_mul _
      _ ≤ M ^ (pInf + 1) * ∫ y, g₂ y ^ pInf := hTg₂_q_le
  have hg₂_inf_bound : (∫ y, g₂ y ^ pInf) ≤ C_cu * I₀ + I_tail := by
    have hcu2 := lemma_cruzUribe_fiorenza_3_26_second (ρ := p) (ρInf := pInf) (C₂ := C₂)
      (N := N) (ρMin := pMin) hC₂.le hN_pos hpMin_pos hpInf_lo hdecay MeasurableSet.univ
      (hg₂_meas.aemeasurable.pow_const pInf).aestronglyMeasurable.restrict
      (fun y _ ↦ ⟨hg₂_nn y, hg₂_le1 y⟩) hg₂_p_int.restrict hint_tail.restrict
    simp only [Measure.restrict_univ] at hcu2
    have hC_cu_nn : 0 ≤ C_cu := by dsimp [C_cu]; positivity
    dsimp only [C_cu, I_tail] at hC_cu_nn ⊢
    calc ∫ y, g₂ y ^ pInf
        ≤ (Real.exp (C₂ * N) * ∫ y, g₂ y ^ p y) +
            ∫ y : EuclideanSpace ℝ (Fin d), ((Real.exp 1 + ‖y‖) ^ (-N)) ^ pMin := hcu2
      _ ≤ (Real.exp (C₂ * N) * I₀) +
            ∫ y : EuclideanSpace ℝ (Fin d), ((Real.exp 1 + ‖y‖) ^ (-N)) ^ pMin := by
          gcongr
  have hG_p_meas : AEStronglyMeasurable (fun x ↦ G x ^ p x) volume :=
    (hG_meas.aemeasurable.pow hp_meas.aemeasurable).aestronglyMeasurable
  have hG_p_int : Integrable (fun x ↦ G x ^ p x) volume := by
    refine ((hG_inf_int.const_mul C_cu).add hint_tail).mono' hG_p_meas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hG_nn x) _)]
    exact rpow_le_exp_mul_rpow_add_tail hC₂.le hN_pos hpMin_pos (hbd x).1 (hG_nn x) (hG_le1 x)
      (hdecay x)
  have hG_p_bound : (∫ x, G x ^ p x) ≤
      C_cu * (M ^ (pInf + 1) * (C_cu * I₀ + I_tail)) + I_tail := by
    have hcu1 := lemma_cruzUribe_fiorenza_3_26_first (ρ := p) (ρInf := pInf) (C₂ := C₂)
      (N := N) (ρMin := pMin) hC₂.le hN_pos hpMin_pos hdecay (fun y ↦ (hbd y).1)
      MeasurableSet.univ hG_p_meas.restrict (fun x _ ↦ ⟨hG_nn x, hG_le1 x⟩)
      hG_inf_int.restrict hint_tail.restrict
    simp only [Measure.restrict_univ] at hcu1
    have hstep1 : (∫ x, G x ^ pInf) ≤ M ^ (pInf + 1) * (C_cu * I₀ + I_tail) :=
      hG_inf_le.trans (mul_le_mul_of_nonneg_left hg₂_inf_bound (by positivity))
    dsimp only [C_cu, I_tail] at hstep1 ⊢
    calc ∫ x, G x ^ p x
        ≤ (Real.exp (C₂ * N) * ∫ x, G x ^ pInf) +
            ∫ y : EuclideanSpace ℝ (Fin d), ((Real.exp 1 + ‖y‖) ^ (-N)) ^ pMin := hcu1
      _ ≤ (Real.exp (C₂ * N) * (M ^ (pInf + 1) * ((Real.exp (C₂ * N) * I₀) +
              ∫ y : EuclideanSpace ℝ (Fin d), ((Real.exp 1 + ‖y‖) ^ (-N)) ^ pMin))) +
            ∫ y : EuclideanSpace ℝ (Fin d), ((Real.exp 1 + ‖y‖) ^ (-N)) ^ pMin := by
          gcongr
  have hTg₂_p_le : ∀ x, Tg₂ x ^ p x ≤ M ^ pMax * G x ^ p x := by
    intro x
    have heq : Tg₂ x = M * G x := by dsimp [G]; field_simp [hM_pos.ne']
    rw [heq, Real.mul_rpow hM_pos.le (hG_nn x)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hM_ge1 (hbd x).2) (Real.rpow_nonneg (hG_nn x) _)
  let RHS : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (2 : ℝ) ^ pMax * (D₁ ^ (pMax - pMin) * Tg₁ x ^ pMin + M ^ pMax * G x ^ p x)
  have hRHS_int : Integrable RHS volume :=
    ((hTg₁_q_int.const_mul _).add (hG_p_int.const_mul _)).const_mul _
  have hpt_main : ∀ x,
      (∫ y, perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) ^ p x ≤ RHS x := by
    intro x
    rw [hTg_eq x]
    have hpx_pos : 0 < p x := hpMin_pos.trans_le (hbd x).1
    have hsum_le : Tg₁ x + Tg₂ x ≤ 2 * max (Tg₁ x) (Tg₂ x) := by
      linarith [le_max_left (Tg₁ x) (Tg₂ x), le_max_right (Tg₁ x) (Tg₂ x)]
    have hmax_pow : max (Tg₁ x) (Tg₂ x) ^ p x ≤ Tg₁ x ^ p x + Tg₂ x ^ p x := by
      rcases le_total (Tg₁ x) (Tg₂ x) with h12 | h21
      · rw [max_eq_right h12]; linarith [Real.rpow_nonneg (hTg₁_nn x) (p x)]
      · rw [max_eq_left h21]; linarith [Real.rpow_nonneg (hTg₂_nn x) (p x)]
    calc (Tg₁ x + Tg₂ x) ^ p x
        ≤ (2 * max (Tg₁ x) (Tg₂ x)) ^ p x :=
          Real.rpow_le_rpow (by linarith [hTg₁_nn x, hTg₂_nn x]) hsum_le hpx_pos.le
      _ = (2 : ℝ) ^ p x * max (Tg₁ x) (Tg₂ x) ^ p x :=
          Real.mul_rpow zero_le_two (le_max_of_le_left (hTg₁_nn x))
      _ ≤ (2 : ℝ) ^ pMax * (Tg₁ x ^ p x + Tg₂ x ^ p x) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (hbd x).2)
            hmax_pow (by positivity) (by positivity)
      _ ≤ RHS x :=
          mul_le_mul_of_nonneg_left (add_le_add (hTg₁_p_le x) (hTg₂_p_le x)) (by positivity)
  have hK_prod_meas : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, AEStronglyMeasurable u volume →
      AEStronglyMeasurable (fun x ↦ ∫ y, K (x + y) * u y) volume := by
    intro u hu
    have h1 : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ K (q.1 + q.2) * u q.2)
        (volume.prod volume) :=
      (((continuous_norm.pow (d + 1)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_norm))).comp
          (continuous_fst.add continuous_snd)).aestronglyMeasurable.mul hu.comp_snd
    exact h1.integral_prod_right'
  have hmain_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ y, perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) ^ p x) volume := by
    have hrew : (fun x ↦
        (∫ y, perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) ^ p x) =
        (fun x ↦ (Tg₁ x + Tg₂ x) ^ p x) := by ext x; rw [hTg_eq x]
    rw [hrew]
    exact (((hK_prod_meas hg₁_meas).add (hK_prod_meas hg₂_meas)).aemeasurable.pow
      hp_meas.aemeasurable).aestronglyMeasurable
  have hmain_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ y, perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) ^ p x) volume :=
    hRHS_int.mono' hmain_meas (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg
        (Real.rpow_nonneg (by rw [hTg_eq x]; linarith [hTg₁_nn x, hTg₂_nn x]) _)]
      exact hpt_main x)
  refine ⟨hQ_int, hmain_int, ?_⟩
  calc ∫ x, (∫ y, perezKernelQ d αInf x y * (|f y| * Real.exp (-‖y‖ ^ 2 / p y))) ^ p x
      ≤ ∫ x, RHS x := integral_mono hmain_int hRHS_int hpt_main
    _ = (2 : ℝ) ^ pMax * (D₁ ^ (pMax - pMin) * (∫ x, Tg₁ x ^ pMin) +
          M ^ pMax * ∫ x, G x ^ p x) := by
        dsimp [RHS]
        rw [integral_const_mul, integral_add (hTg₁_q_int.const_mul _) (hG_p_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (2 : ℝ) ^ pMax * (D₁ ^ (pMax - pMin) * (M ^ (pMin + 1) * I₀) +
          M ^ pMax * (C_cu * (M ^ (pInf + 1) * (C_cu * I₀ + I_tail)) + I_tail)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left
            (hTg₁_q_le.trans (mul_le_mul_of_nonneg_left hg₁_q_le (by positivity))) (by positivity))
          (mul_le_mul_of_nonneg_left hG_p_bound (by positivity))) (by positivity)
    _ = C := rfl

end PerezKernelQ

end Papers.arxiv_2208_11864
