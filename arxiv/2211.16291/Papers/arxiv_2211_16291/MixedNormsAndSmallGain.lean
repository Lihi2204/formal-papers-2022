module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.TransferAnalysis

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Mixed `H`/`L` Norm Inequalities and Small-Gain Theorem

This module proves the `L_∞`/`H_∞` and `L_2`/`H_2` triangle and mixed product inequalities
(`arxiv.tex` Appendix B, Lemmas 7–8, `lemma:G1_G_2_norm_ineq_H_L_mixed_inf` and
`lemma:G1_G_2_norm_ineq_H_L_mixed_2`, `arxiv.tex:1938–1991`) and the small-gain theorem
establishing closed-loop invertibility, `RH_∞` stability, and the `(1 - ‖·‖_{H_∞})⁻¹` bound
(`arxiv.tex` Appendix B, Lemma 9, `lemma:small-gain-type-inequality`, `arxiv.tex:1995–2005`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Mixed `H`/`L` Norm Inequalities (Appendix B, Lemmas 7–8) -/

section MixedNormInequalities

theorem lInfNorm_add_le {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {F G : Matrix p m (RatFunc ℝ)} (hF : MemRLInf F) (hG : MemRLInf G) :
    lInfNorm (F + G) ≤ lInfNorm F + lInfNorm G := by
  refine ciSup_le fun ω ↦ ?_
  rw [evalTransfer_add (fun i j ↦ hF.2 i j ω) (fun i j ↦ hG.2 i j ω)]
  refine (matrixOpNorm_add_le _ _).trans ?_
  exact add_le_add
    (le_ciSup (bddAbove_lInfNorm_of_memRLInf hF) ω)
    (le_ciSup (bddAbove_lInfNorm_of_memRLInf hG) ω)

theorem hInfNorm_add_le {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {F G : Matrix p m (RatFunc ℝ)} (hF : MemRHInf F) (hG : MemRHInf G) :
    hInfNorm (F + G) ≤ hInfNorm F + hInfNorm G :=
  lInfNorm_add_le hF.memRLInf hG.memRLInf

theorem lInfNorm_mul_le {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]
    [DecidableEq q] [DecidableEq m]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRLInf F) (hG : MemRLInf G) :
    lInfNorm (F * G) ≤ lInfNorm F * lInfNorm G := by
  refine ciSup_le fun ω ↦ ?_
  rw [evalTransfer_mul (fun i k ↦ hF.2 i k ω) (fun k j ↦ hG.2 k j ω)]
  refine (matrixOpNorm_mul_le _ _).trans ?_
  exact mul_le_mul
    (le_ciSup (bddAbove_lInfNorm_of_memRLInf hF) ω)
    (le_ciSup (bddAbove_lInfNorm_of_memRLInf hG) ω)
    (matrixOpNorm_nonneg _) (hInfNorm_nonneg hF)

theorem hInfNorm_mul_lInf_le {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]
    [DecidableEq q] [DecidableEq m]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRHInf F) (hG : MemRLInf G) :
    hInfNorm (F * G) ≤ hInfNorm F * lInfNorm G :=
  lInfNorm_mul_le hF.memRLInf hG

theorem lInfNorm_mul_hInf_le {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]
    [DecidableEq q] [DecidableEq m]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRLInf F) (hG : MemRHInf G) :
    hInfNorm (F * G) ≤ lInfNorm F * hInfNorm G :=
  lInfNorm_mul_le hF hG.memRLInf

theorem hInfNorm_mul_le {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]
    [DecidableEq q] [DecidableEq m]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRHInf F) (hG : MemRHInf G) :
    hInfNorm (F * G) ≤ hInfNorm F * hInfNorm G :=
  lInfNorm_mul_le hF.memRLInf hG.memRLInf

private lemma sqrt_integral_add_le_of_sqrt_le {f g h : ℝ → ℝ}
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) (hh_int : Integrable h volume)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hpt : ∀ x, Real.sqrt (f x) ≤ Real.sqrt (g x) + Real.sqrt (h x)) :
    Real.sqrt (∫ x, f x) ≤ Real.sqrt (∫ x, g x) + Real.sqrt (∫ x, h x) := by
  set If := ∫ x, f x
  set Ig := ∫ x, g x
  set Ih := ∫ x, h x
  have hIg0 : 0 ≤ Ig := integral_nonneg hg0
  have hIh0 : 0 ≤ Ih := integral_nonneg hh0
  have hsq_pt : ∀ x, f x ≤ g x + h x + 2 * (Real.sqrt (g x) * Real.sqrt (h x)) := fun x ↦ by
    have hsum_nn : 0 ≤ Real.sqrt (g x) + Real.sqrt (h x) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (f x)]) (hpt x)
    rw [Real.sq_sqrt (hf0 x)] at h1
    nlinarith [Real.sq_sqrt (hg0 x), Real.sq_sqrt (hh0 x)]
  by_cases hgz : Ig = 0
  · have hae : g =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hg0 hg_int).mp hgz
    have hf_le : f ≤ᵐ[volume] h := by
      filter_upwards [hae] with x hx
      have h1 := hsq_pt x
      rw [hx] at h1
      simpa using h1
    have hIf_le : If ≤ Ih := integral_mono_ae hf_int hh_int hf_le
    rw [hgz, Real.sqrt_zero, zero_add]
    exact Real.sqrt_le_sqrt hIf_le
  · by_cases hhz : Ih = 0
    · have hae : h =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg hh0 hh_int).mp hhz
      have hf_le : f ≤ᵐ[volume] g := by
        filter_upwards [hae] with x hx
        have h1 := hsq_pt x
        rw [hx] at h1
        simpa using h1
      have hIf_le : If ≤ Ig := integral_mono_ae hf_int hg_int hf_le
      rw [hhz, Real.sqrt_zero, add_zero]
      exact Real.sqrt_le_sqrt hIf_le
    · have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg0 (Ne.symm hgz)
      have hIh_pos : 0 < Ih := lt_of_le_of_ne hIh0 (Ne.symm hhz)
      set t : ℝ := Real.sqrt Ih / Real.sqrt Ig
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hIh_pos) (Real.sqrt_pos.mpr hIg_pos)
      have hpt_amgm : ∀ x, f x ≤ (1 + t) * g x + (1 + t⁻¹) * h x := fun x ↦ by
        have h1 := hsq_pt x
        have hsq : 0 ≤ (Real.sqrt t * Real.sqrt (g x) - Real.sqrt t⁻¹ * Real.sqrt (h x)) ^ 2 :=
          sq_nonneg _
        have hmul : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
          rw [← Real.sqrt_mul ht_pos.le, mul_inv_cancel₀ ht_pos.ne', Real.sqrt_one]
        have hexp : (Real.sqrt t * Real.sqrt (g x) - Real.sqrt t⁻¹ * Real.sqrt (h x)) ^ 2 =
            t * g x + t⁻¹ * h x - 2 * (Real.sqrt (g x) * Real.sqrt (h x)) := by
          calc (Real.sqrt t * Real.sqrt (g x) - Real.sqrt t⁻¹ * Real.sqrt (h x)) ^ 2
              = (Real.sqrt t) ^ 2 * (Real.sqrt (g x)) ^ 2 +
                  (Real.sqrt t⁻¹) ^ 2 * (Real.sqrt (h x)) ^ 2 -
                  2 * (Real.sqrt t * Real.sqrt t⁻¹) * (Real.sqrt (g x) * Real.sqrt (h x)) := by
                ring
            _ = t * g x + t⁻¹ * h x - 2 * (Real.sqrt (g x) * Real.sqrt (h x)) := by
                rw [Real.sq_sqrt ht_pos.le, Real.sq_sqrt (inv_nonneg.mpr ht_pos.le),
                  Real.sq_sqrt (hg0 x), Real.sq_sqrt (hh0 x), hmul, mul_one]
        linarith
      have hIf_le : If ≤ (1 + t) * Ig + (1 + t⁻¹) * Ih := by
        calc If ≤ ∫ x, ((1 + t) * g x + (1 + t⁻¹) * h x) :=
              integral_mono hf_int ((hg_int.const_mul _).add (hh_int.const_mul _)) hpt_amgm
          _ = (1 + t) * Ig + (1 + t⁻¹) * Ih := by
              rw [integral_add (hg_int.const_mul _) (hh_int.const_mul _), integral_const_mul,
                integral_const_mul]
      have hid : (1 + t) * Ig + (1 + t⁻¹) * Ih = (Real.sqrt Ig + Real.sqrt Ih) ^ 2 := by
        have hsg : Real.sqrt Ig ^ 2 = Ig := Real.sq_sqrt hIg0
        have hsh : Real.sqrt Ih ^ 2 = Ih := Real.sq_sqrt hIh0
        have hsg_ne : Real.sqrt Ig ≠ 0 := (Real.sqrt_pos.mpr hIg_pos).ne'
        have hsh_ne : Real.sqrt Ih ≠ 0 := (Real.sqrt_pos.mpr hIh_pos).ne'
        dsimp [t]
        field_simp
        nlinarith
      rw [hid] at hIf_le
      exact (Real.sqrt_le_sqrt hIf_le).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem l2Norm_add_le {p m : Type*} [Fintype p] [Fintype m]
    {F G : Matrix p m (RatFunc ℝ)} (hF : MemRL2 F) (hG : MemRL2 G) :
    l2Norm (F + G) ≤ l2Norm F + l2Norm G := by
  have hFG : MemRL2 (F + G) :=
    ⟨isStrictlyProper_add hF.1 hG.1, hasNoImagPole_add hF.2 hG.2⟩
  have htri : Real.sqrt (∫ ω : ℝ, matrixFrobNormSq (evalTransfer (F + G) (Complex.I * ω))) ≤
      Real.sqrt (∫ ω : ℝ, matrixFrobNormSq (evalTransfer F (Complex.I * ω))) +
      Real.sqrt (∫ ω : ℝ, matrixFrobNormSq (evalTransfer G (Complex.I * ω))) := by
    refine sqrt_integral_add_le_of_sqrt_le
      (integrable_matrixFrobNormSq_evalTransfer_of_memRL2 hFG)
      (integrable_matrixFrobNormSq_evalTransfer_of_memRL2 hF)
      (integrable_matrixFrobNormSq_evalTransfer_of_memRL2 hG)
      (fun _ ↦ matrixFrobNormSq_nonneg _)
      (fun _ ↦ matrixFrobNormSq_nonneg _)
      (fun _ ↦ matrixFrobNormSq_nonneg _) fun ω ↦ ?_
    rw [evalTransfer_add (fun i j ↦ hF.2 i j ω) (fun i j ↦ hG.2 i j ω)]
    exact matrixFrobNormSq_add_sqrt_le _ _
  have hpi0 : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
  rw [l2Norm_def, l2Norm_def, l2Norm_def, l2NormSq_def, l2NormSq_def, l2NormSq_def,
    Real.sqrt_mul hpi0, Real.sqrt_mul hpi0, Real.sqrt_mul hpi0, ← mul_add]
  exact mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)

theorem h2Norm_add_le {p m : Type*} [Fintype p] [Fintype m]
    {F G : Matrix p m (RatFunc ℝ)} (hF : MemRH2 F) (hG : MemRH2 G) :
    h2Norm (F + G) ≤ h2Norm F + h2Norm G :=
  l2Norm_add_le hF.memRL2 hG.memRL2

theorem l2Norm_mul_left_le {p q m : Type*} [Fintype p] [Fintype q] [Fintype m] [DecidableEq q]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRLInf F) (hG : MemRL2 G) :
    l2Norm (F * G) ≤ lInfNorm F * l2Norm G := by
  have hFG : MemRL2 (F * G) :=
    ⟨isProper_mul_isStrictlyProper hF.1 hG.1, hasNoImagPole_mul hF.2 hG.2⟩
  have hpt : ∀ ω : ℝ, matrixFrobNormSq (evalTransfer (F * G) (Complex.I * ω)) ≤
      lInfNorm F ^ 2 * matrixFrobNormSq (evalTransfer G (Complex.I * ω)) := fun ω ↦ by
    rw [evalTransfer_mul (fun i k ↦ hF.2 i k ω) (fun k j ↦ hG.2 k j ω)]
    refine (matrixFrobNormSq_mul_left_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (matrixFrobNormSq_nonneg _)
    have hnn : 0 ≤ matrixOpNorm (evalTransfer F (Complex.I * (ω : ℂ))) + lInfNorm F :=
      add_nonneg (matrixOpNorm_nonneg _) (hInfNorm_nonneg hF)
    exact sq_le_sq' (by linarith) (le_ciSup (bddAbove_lInfNorm_of_memRLInf hF) ω)
  have hint : ∫ ω : ℝ, matrixFrobNormSq (evalTransfer (F * G) (Complex.I * ω)) ≤
      lInfNorm F ^ 2 * ∫ ω : ℝ, matrixFrobNormSq (evalTransfer G (Complex.I * ω)) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_matrixFrobNormSq_evalTransfer_of_memRL2 hFG)
      ((integrable_matrixFrobNormSq_evalTransfer_of_memRL2 hG).const_mul _) hpt
  rw [l2Norm_def, l2Norm_def]
  calc Real.sqrt (l2NormSq (F * G))
      = Real.sqrt ((2 * Real.pi)⁻¹ *
          ∫ ω : ℝ, matrixFrobNormSq (evalTransfer (F * G) (Complex.I * ω))) :=
        congrArg Real.sqrt (l2NormSq_def (F * G))
    _ ≤ Real.sqrt (lInfNorm F ^ 2 * l2NormSq G) := by
        refine Real.sqrt_le_sqrt ?_
        have hpi : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
        calc (2 * Real.pi)⁻¹ *
              ∫ ω : ℝ, matrixFrobNormSq (evalTransfer (F * G) (Complex.I * ω))
            ≤ (2 * Real.pi)⁻¹ * (lInfNorm F ^ 2 *
                ∫ ω : ℝ, matrixFrobNormSq (evalTransfer G (Complex.I * ω))) :=
              mul_le_mul_of_nonneg_left hint hpi
          _ = lInfNorm F ^ 2 * l2NormSq G := by rw [l2NormSq_def]; ring
    _ = lInfNorm F * Real.sqrt (l2NormSq G) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hInfNorm_nonneg hF)]

theorem h2Norm_mul_left_le {p q m : Type*} [Fintype p] [Fintype q] [Fintype m] [DecidableEq q]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRHInf F) (hG : MemRL2 G) :
    h2Norm (F * G) ≤ hInfNorm F * l2Norm G :=
  l2Norm_mul_left_le hF.memRLInf hG

theorem l2Norm_mul_right_le {p q m : Type*} [Fintype p] [Fintype q] [Fintype m] [DecidableEq m]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRL2 F) (hG : MemRLInf G) :
    l2Norm (F * G) ≤ l2Norm F * lInfNorm G := by
  have hFG : MemRL2 (F * G) :=
    ⟨isStrictlyProper_mul_isProper hF.1 hG.1, hasNoImagPole_mul hF.2 hG.2⟩
  have hpt : ∀ ω : ℝ, matrixFrobNormSq (evalTransfer (F * G) (Complex.I * ω)) ≤
      matrixFrobNormSq (evalTransfer F (Complex.I * ω)) * lInfNorm G ^ 2 := fun ω ↦ by
    rw [evalTransfer_mul (fun i k ↦ hF.2 i k ω) (fun k j ↦ hG.2 k j ω)]
    refine (matrixFrobNormSq_mul_right_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (matrixFrobNormSq_nonneg _)
    have hnn : 0 ≤ matrixOpNorm (evalTransfer G (Complex.I * (ω : ℂ))) + lInfNorm G :=
      add_nonneg (matrixOpNorm_nonneg _) (hInfNorm_nonneg hG)
    exact sq_le_sq' (by linarith) (le_ciSup (bddAbove_lInfNorm_of_memRLInf hG) ω)
  have hint : ∫ ω : ℝ, matrixFrobNormSq (evalTransfer (F * G) (Complex.I * ω)) ≤
      (∫ ω : ℝ, matrixFrobNormSq (evalTransfer F (Complex.I * ω))) * lInfNorm G ^ 2 := by
    rw [← integral_mul_const]
    exact integral_mono (integrable_matrixFrobNormSq_evalTransfer_of_memRL2 hFG)
      ((integrable_matrixFrobNormSq_evalTransfer_of_memRL2 hF).mul_const _) hpt
  rw [l2Norm_def, l2Norm_def]
  calc Real.sqrt (l2NormSq (F * G))
      = Real.sqrt ((2 * Real.pi)⁻¹ *
          ∫ ω : ℝ, matrixFrobNormSq (evalTransfer (F * G) (Complex.I * ω))) :=
        congrArg Real.sqrt (l2NormSq_def (F * G))
    _ ≤ Real.sqrt (l2NormSq F * lInfNorm G ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hpi : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
        calc (2 * Real.pi)⁻¹ *
              ∫ ω : ℝ, matrixFrobNormSq (evalTransfer (F * G) (Complex.I * ω))
            ≤ (2 * Real.pi)⁻¹ * ((∫ ω : ℝ, matrixFrobNormSq (evalTransfer F (Complex.I * ω))) *
                lInfNorm G ^ 2) := mul_le_mul_of_nonneg_left hint hpi
          _ = l2NormSq F * lInfNorm G ^ 2 := by rw [l2NormSq_def]; ring
    _ = Real.sqrt (l2NormSq F) * lInfNorm G := by
        rw [Real.sqrt_mul (l2NormSq_nonneg F), Real.sqrt_sq (hInfNorm_nonneg hG)]

theorem h2Norm_mul_right_le {p q m : Type*} [Fintype p] [Fintype q] [Fintype m] [DecidableEq m]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRH2 F) (hG : MemRLInf G) :
    h2Norm (F * G) ≤ h2Norm F * lInfNorm G :=
  l2Norm_mul_right_le hF.memRL2 hG

theorem h2Norm_mul_le_hInf_mul_h2 {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]
    [DecidableEq q] {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRHInf F) (hG : MemRH2 G) :
    h2Norm (F * G) ≤ hInfNorm F * h2Norm G :=
  h2Norm_mul_left_le hF hG.memRL2

theorem h2Norm_mul_le_h2_mul_hInf {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]
    [DecidableEq m] {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRH2 F) (hG : MemRHInf G) :
    h2Norm (F * G) ≤ h2Norm F * hInfNorm G :=
  h2Norm_mul_right_le hF hG.memRLInf

end MixedNormInequalities

/-! ### 2. Small-Gain Theorem and Norm Bound (Appendix B, Lemma 9) -/

section SmallGain

private lemma matrixOpNorm_sub_mulVec_lower {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℂ) (x : EuclideanSpace ℂ p) :
    (1 - matrixOpNorm M) * ‖x‖ ≤ ‖WithLp.toLp 2 ((1 - M) *ᵥ x.ofLp)‖ := by
  have heq : WithLp.toLp 2 ((1 - M) *ᵥ x.ofLp) = x - WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    ext i; simp [Matrix.sub_mulVec]
  have hmul : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ matrixOpNorm M * ‖x‖ := by
    simpa [matrixOpNorm_def] using Matrix.l2_opNorm_mulVec M x
  have htri : ‖x‖ - ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ ‖WithLp.toLp 2 ((1 - M) *ᵥ x.ofLp)‖ := by
    rw [heq]; exact norm_sub_norm_le _ _
  nlinarith

theorem isUnit_and_inv_opNorm_le_of_matrixOpNorm_lt_one {p : Type*} [Fintype p]
    [DecidableEq p] {M : Matrix p p ℂ} (hM : matrixOpNorm M < 1) :
    IsUnit (1 - M) ∧ matrixOpNorm (1 - M)⁻¹ ≤ (1 - matrixOpNorm M)⁻¹ := by
  have h1m : 0 < 1 - matrixOpNorm M := sub_pos.mpr hM
  have hinj : Function.Injective (1 - M).mulVec := fun v w hvw ↦ by
    have hv : (1 - M) *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    have hlow := matrixOpNorm_sub_mulVec_lower M (WithLp.toLp 2 (v - w))
    rw [hv] at hlow
    have hnorm0 : ‖(WithLp.toLp 2 (v - w) : EuclideanSpace ℂ p)‖ = 0 := by
      have h0 : (1 - matrixOpNorm M) * ‖(WithLp.toLp 2 (v - w) : EuclideanSpace ℂ p)‖ ≤ 0 := by
        simpa using hlow
      have hle : ‖(WithLp.toLp 2 (v - w) : EuclideanSpace ℂ p)‖ ≤ 0 :=
        nonpos_of_mul_nonpos_right h0 h1m
      exact le_antisymm hle (norm_nonneg _)
    have hx0 : (WithLp.toLp 2 (v - w) : EuclideanSpace ℂ p) = 0 := norm_eq_zero.mp hnorm0
    ext i
    have hdiff : v i - w i = 0 := congrArg (fun x : EuclideanSpace ℂ p ↦ x.ofLp i) hx0
    exact sub_eq_zero.mp hdiff
  have hunit : IsUnit (1 - M) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hunit, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  change ‖(Matrix.toEuclideanLin (1 - M)⁻¹).toContinuousLinearMap‖ ≤ (1 - matrixOpNorm M)⁻¹
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1m.le) fun w ↦ ?_
  let x : EuclideanSpace ℂ p := WithLp.toLp 2 ((1 - M)⁻¹ *ᵥ w.ofLp)
  have hxw : (1 - M) *ᵥ x.ofLp = w.ofLp := by
    change (1 - M) *ᵥ ((1 - M)⁻¹ *ᵥ w.ofLp) = w.ofLp
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (1 - M) ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec]
  have hlow := matrixOpNorm_sub_mulVec_lower M x
  rw [hxw] at hlow
  have hw_eq : (WithLp.toLp 2 w.ofLp : EuclideanSpace ℂ p) = w := rfl
  rw [hw_eq] at hlow
  have hx_norm : ‖(Matrix.toEuclideanLin (1 - M)⁻¹).toContinuousLinearMap w‖ = ‖x‖ := rfl
  rw [hx_norm, inv_mul_eq_div]
  exact (le_div_iff₀' h1m).mpr hlow

private lemma denomPolyℂ_zsmul_units_ne_zero (u : ℤˣ) {f : RatFunc ℝ} {s : ℂ}
    (hf : (denomPolyℂ f).eval s ≠ 0) :
    (denomPolyℂ (u • f)).eval s ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa [Units.smul_def] using hf
  · simpa [Units.smul_def] using hf

private lemma evalEntry_zsmul_units (u : ℤˣ) (f : RatFunc ℝ) (s : ℂ) :
    evalEntry (u • f) s = u • evalEntry f s := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def]

private lemma denomPolyℂ_finset_prod_ne_zero {ι : Type*} (S : Finset ι)
    (g : ι → RatFunc ℝ) {s : ℂ} (hg : ∀ i ∈ S, (denomPolyℂ (g i)).eval s ≠ 0) :
    (denomPolyℂ (∏ i ∈ S, g i)).eval s ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact evalEntry_denom_dvd (RatFunc.denom_mul_dvd _ _) fun h0 ↦ by
      rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
      exact mul_ne_zero (hg a (Finset.mem_insert_self a S))
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)) h0

private lemma evalEntry_finset_prod {ι : Type*} (S : Finset ι)
    (g : ι → RatFunc ℝ) {s : ℂ} (hg : ∀ i ∈ S, (denomPolyℂ (g i)).eval s ≠ 0) :
    evalEntry (∏ i ∈ S, g i) s = ∏ i ∈ S, evalEntry (g i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, evalEntry_mul
      (hg a (Finset.mem_insert_self a S))
      (denomPolyℂ_finset_prod_ne_zero S g fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

private lemma denomPolyℂ_det_ne_zero {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p (RatFunc ℝ)} {s : ℂ}
    (hs : ∀ i j, (denomPolyℂ (M i j)).eval s ≠ 0) :
    (denomPolyℂ M.det).eval s ≠ 0 := by
  classical
  rw [Matrix.det_apply]
  suffices h : ∀ S : Finset (Equiv.Perm p),
      (denomPolyℂ (∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : p, M (σ k) k)).eval s ≠ 0 from
    h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert σ S hσ ih =>
    rw [Finset.sum_insert hσ]
    refine evalEntry_denom_dvd (RatFunc.denom_add_dvd _ _) fun h0 ↦ ?_
    rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
    have hterm : (denomPolyℂ (Equiv.Perm.sign σ • ∏ k : p, M (σ k) k)).eval s ≠ 0 :=
      denomPolyℂ_zsmul_units_ne_zero _
        (denomPolyℂ_finset_prod_ne_zero _ _ fun k _ ↦ hs (σ k) k)
    exact mul_ne_zero hterm ih h0

private lemma evalEntry_det {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p (RatFunc ℝ)} {s : ℂ}
    (hs : ∀ i j, (denomPolyℂ (M i j)).eval s ≠ 0) :
    evalEntry M.det s = (evalTransfer M s).det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply]
  suffices h : ∀ S : Finset (Equiv.Perm p),
      (denomPolyℂ (∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : p, M (σ k) k)).eval s ≠ 0 ∧
      evalEntry (∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : p, M (σ k) k) s =
        ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : p, evalEntry (M (σ k) k) s from
    (h Finset.univ).2
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert σ S hσ ih =>
    rw [Finset.sum_insert hσ, Finset.sum_insert hσ]
    have hterm_den : (denomPolyℂ (Equiv.Perm.sign σ • ∏ k : p, M (σ k) k)).eval s ≠ 0 :=
      denomPolyℂ_zsmul_units_ne_zero _
        (denomPolyℂ_finset_prod_ne_zero _ _ fun k _ ↦ hs (σ k) k)
    have hsum_den : (denomPolyℂ ((Equiv.Perm.sign σ • ∏ k : p, M (σ k) k) +
        ∑ τ ∈ S, Equiv.Perm.sign τ • ∏ k : p, M (τ k) k)).eval s ≠ 0 :=
      evalEntry_denom_dvd (RatFunc.denom_add_dvd _ _) fun h0 ↦ by
        rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
        exact mul_ne_zero hterm_den ih.1 h0
    refine ⟨hsum_den, ?_⟩
    rw [evalEntry_add hterm_den ih.1, ih.2, evalEntry_zsmul_units,
      evalEntry_finset_prod _ _ fun k _ ↦ hs (σ k) k]

private lemma isUnit_sub_limitAtInf_of_lt_one {p : Type*} [Fintype p] [DecidableEq p]
    {F : Matrix p p (RatFunc ℝ)} (hF : MemRHInf F) (hlt : hInfNorm F < 1) :
    IsUnit (1 - limitAtInf F) := by
  have hD_norm : matrixOpNorm ((limitAtInf F).map Complex.ofReal) < 1 :=
    (matrixOpNorm_limitAtInf_le_lInfNorm hF.memRLInf).trans_lt hlt
  have hD_unit : IsUnit (1 - (limitAtInf F).map Complex.ofReal) :=
    (isUnit_and_inv_opNorm_le_of_matrixOpNorm_lt_one hD_norm).1
  have hdet_c_ne : (1 - (limitAtInf F).map Complex.ofReal).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hD_unit)
  have hmap_eq : (1 - limitAtInf F).map Complex.ofRealHom =
      1 - (limitAtInf F).map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdet_r_ne : (1 - limitAtInf F).det ≠ 0 := by
    intro h0
    apply hdet_c_ne
    rw [← hmap_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_r_ne)

private lemma isProper_inv_sub_of_memRHInf_lt_one {p : Type*} [Fintype p] [DecidableEq p]
    {F : Matrix p p (RatFunc ℝ)} (hF : MemRHInf F) (hlt : hInfNorm F < 1) :
    IsProper (1 - F)⁻¹ := by
  set D : Matrix p p ℝ := limitAtInf F
  set φ : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set D_rf : Matrix p p (RatFunc ℝ) := D.map φ
  set S : Matrix p p (RatFunc ℝ) := F - D_rf
  have hS_sp : IsStrictlyProper S := fun i j ↦ by
    simpa [S, D_rf, D, φ, RatFunc.algebraMap_eq_C] using
      isStrictlyProperEntry_sub_limitAtInfEntry (hF.1 i j)
  have hD_unit : IsUnit (1 - D) := isUnit_sub_limitAtInf_of_lt_one hF hlt
  have hD_rf_unit : IsUnit (1 - D_rf) := by
    have hmap : 1 - D_rf = (1 - D).map φ := by
      ext i j; by_cases hij : i = j <;> simp [D_rf, hij]
    rw [hmap, ← RingHom.mapMatrix_apply]
    have hdet_u : IsUnit (1 - D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD_unit
    have hdet_map : (φ.mapMatrix (1 - D)).det = φ (1 - D).det := (RingHom.map_det φ (1 - D)).symm
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet_map]; exact RingHom.isUnit_map φ hdet_u)
  have hD_rf_inv_eq : (1 - D_rf)⁻¹ = ((1 - D)⁻¹).map φ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : 1 - D_rf = (1 - D).map φ := by
      ext i j; by_cases hij : i = j <;> simp [D_rf, hij]
    rw [h1, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD_unit), map_one]
  have hD_rf_inv_prop : IsProper (1 - D_rf)⁻¹ := by
    rw [hD_rf_inv_eq]
    intro i j
    simp [φ, RatFunc.algebraMap_eq_C]
  set S' : Matrix p p (RatFunc ℝ) := (1 - D_rf)⁻¹ * S
  have hS'_sp : IsStrictlyProper S' := isProper_mul_isStrictlyProper hD_rf_inv_prop hS_sp
  obtain ⟨hS'_unit, hS'_inv_prop⟩ := isUnit_one_sub_and_isProper_inv_of_isStrictlyProper hS'_sp
  have hfac : 1 - F = (1 - D_rf) * (1 - S') := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD_rf_unit),
      Matrix.one_mul]
    simp [S]
  have hinv_eq : (1 - F)⁻¹ = (1 - S')⁻¹ * (1 - D_rf)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - S') (1 - S')⁻¹ _,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS'_unit),
      Matrix.one_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD_rf_unit)]
  rw [hinv_eq]
  exact isProper_mul hS'_inv_prop hD_rf_inv_prop

private lemma hasNoClosedRHPPole_inv_sub_of_memRHInf_lt_one {p : Type*} [Fintype p] [DecidableEq p]
    {F : Matrix p p (RatFunc ℝ)} (hF : MemRHInf F) (hlt : hInfNorm F < 1) :
    HasNoClosedRHPPole (1 - F)⁻¹ := by
  classical
  set M : Matrix p p (RatFunc ℝ) := 1 - F
  have hM_pole : HasNoClosedRHPPole M :=
    hasNoClosedRHPPole_sub hasNoClosedRHPPole_one hF.2
  let q : Polynomial ℝ := ∏ i : p, ∏ j : p, (M i j).denom
  have hq_dvd : ∀ i j : p, (M i j).denom ∣ q := fun i j ↦
    dvd_trans (Finset.dvd_prod_of_mem (fun b : p ↦ (M i b).denom) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun a : p ↦ ∏ b : p, (M a b).denom) (Finset.mem_univ i))
  have hq_ne : q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact (M i j).denom_ne_zero
  choose c hc using hq_dvd
  set ψ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  let A : Matrix p p ℝ[X] := Matrix.of fun i j ↦ (M i j).num * c i j
  have hA_eq : A.map ψ = ψ q • M := by
    ext i j
    simp only [A, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hden0 : ψ (M i j).denom ≠ 0 := RatFunc.algebraMap_ne_zero (M i j).denom_ne_zero
    have hM_eq : ψ (M i j).denom * M i j = ψ (M i j).num := by
      conv_lhs => arg 2; rw [← RatFunc.num_div_denom (M i j)]
      exact mul_div_cancel₀ _ hden0
    rw [map_mul, hc i j, map_mul, mul_comm (ψ (M i j).denom), mul_assoc, hM_eq, mul_comm]
  have hq_poly_ne : ∀ s : ℂ, 0 ≤ s.re → (q.map Complex.ofRealHom).eval s ≠ 0 := by
    intro s hs
    have hprod_ne : ∀ (S : Finset p) (g : p → Polynomial ℝ),
        (∀ x ∈ S, ((g x).map Complex.ofRealHom).eval s ≠ 0) →
        ((∏ x ∈ S, g x).map Complex.ofRealHom).eval s ≠ 0 := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Polynomial.map_mul, Polynomial.eval_mul]
        exact mul_ne_zero (hg a (Finset.mem_insert_self a S))
          (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    exact hprod_ne Finset.univ _ fun i _ ↦
      hprod_ne Finset.univ _ fun j _ ↦ hM_pole i j s hs
  have hAdet_ne_at : ∀ s : ℂ, 0 ≤ s.re → (A.det.map Complex.ofRealHom).eval s ≠ 0 := by
    intro s hs
    have hs_op : matrixOpNorm (evalTransfer F s) < 1 :=
      (matrixOpNorm_evalTransfer_le_hInfNorm hF hs).trans_lt hlt
    have hMs_unit : IsUnit (evalTransfer M s) := by
      have heq : evalTransfer M s = 1 - evalTransfer F s := by
        rw [evalTransfer_sub (fun i j ↦ hasNoClosedRHPPole_one i j s hs)
          (fun i j ↦ hF.2 i j s hs), evalTransfer_one]
      rw [heq]
      exact (isUnit_and_inv_opNorm_le_of_matrixOpNorm_lt_one hs_op).1
    have hMs_det_ne : (evalTransfer M s).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hMs_unit)
    have hM_det_eval : evalEntry M.det s ≠ 0 := by
      rw [evalEntry_det (fun i j ↦ hM_pole i j s hs)]
      exact hMs_det_ne
    have hM_det_den : (denomPolyℂ M.det).eval s ≠ 0 :=
      denomPolyℂ_det_ne_zero fun i j ↦ hM_pole i j s hs
    have hdet_rel : ψ A.det = ψ (q ^ Fintype.card p) * M.det := by
      have h1 : (A.map ψ).det = ψ A.det := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rw [← h1, hA_eq, Matrix.det_smul, map_pow]
    have hqpow_den : (denomPolyℂ (ψ (q ^ Fintype.card p))).eval s ≠ 0 :=
      evalEntry_denom_dvd ((RatFunc.denom_dvd one_ne_zero).2 ⟨q ^ Fintype.card p, by simp [ψ]⟩)
        (by simp)
    have hev_eq := congrArg (fun x ↦ evalEntry x s) hdet_rel
    rw [evalEntry_algebraMap_poly, evalEntry_mul hqpow_den hM_det_den,
      evalEntry_algebraMap_poly, Polynomial.map_pow, Polynomial.eval_pow] at hev_eq
    rw [hev_eq]
    exact mul_ne_zero (pow_ne_zero _ (hq_poly_ne s hs)) hM_det_eval
  have hAdet_ne0 : A.det ≠ 0 := by
    intro h0
    have hev := hAdet_ne_at 0 le_rfl
    simp [h0] at hev
  have hAmap_unit : IsUnit (A.map ψ) := by
    rw [← RingHom.mapMatrix_apply]
    have hdet_unit : IsUnit (ψ A.det) :=
      isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero hAdet_ne0)
    have hdet_map : (ψ.mapMatrix A).det = ψ A.det := (RingHom.map_det ψ A).symm
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet_map]; exact hdet_unit)
  have hMinv_eq : M⁻¹ = ψ q • (A.map ψ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc M * (ψ q • (A.map ψ)⁻¹)
        = (ψ q • M) * (A.map ψ)⁻¹ := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (A.map ψ) * (A.map ψ)⁻¹ := by rw [hA_eq]
      _ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAmap_unit)
  intro i j s hs
  have hadj : (A.map ψ).adjugate = A.adjugate.map ψ := (ψ.map_adjugate A).symm
  have hdetA : (A.map ψ).det = ψ A.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hentry : M⁻¹ i j = ψ (q * A.adjugate i j) / ψ A.det := by
    rw [hMinv_eq, Matrix.inv_def, Ring.inverse_eq_inv, hadj, hdetA]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_mul_inv, map_mul]
    ring
  rw [hentry]
  exact evalEntry_denom_dvd ((RatFunc.denom_dvd hAdet_ne0).2 ⟨_, rfl⟩) (hAdet_ne_at s hs)

/-- **Small-gain theorem for `RH_∞`**: if `F ∈ RH_∞` has `‖F‖_{H_∞} < 1`, then `1 - F` is
invertible, `(1 - F)⁻¹ ∈ RH_∞`, and `‖(1 - F)⁻¹‖_{H_∞} ≤ (1 - ‖F‖_{H_∞})⁻¹`. -/
theorem smallGain_memRHInf_and_inv_norm_le {p : Type*} [Fintype p] [DecidableEq p]
    {F : Matrix p p (RatFunc ℝ)} (hF : MemRHInf F) (hlt : hInfNorm F < 1) :
    IsUnit (1 - F) ∧ MemRHInf (1 - F)⁻¹ ∧ hInfNorm (1 - F)⁻¹ ≤ (1 - hInfNorm F)⁻¹ := by
  have h1F_pole : HasNoClosedRHPPole (1 - F) :=
    hasNoClosedRHPPole_sub hasNoClosedRHPPole_one hF.2
  have hinv_prop : IsProper (1 - F)⁻¹ := isProper_inv_sub_of_memRHInf_lt_one hF hlt
  have hinv_pole : HasNoClosedRHPPole (1 - F)⁻¹ :=
    hasNoClosedRHPPole_inv_sub_of_memRHInf_lt_one hF hlt
  have hinv_mem : MemRHInf (1 - F)⁻¹ := ⟨hinv_prop, hinv_pole⟩
  have hunit : IsUnit (1 - F) := by
    have h0 : (evalTransfer (1 - F) 0).det ≠ 0 := by
      have h0_op : matrixOpNorm (evalTransfer F 0) < 1 :=
        (matrixOpNorm_evalTransfer_le_hInfNorm hF le_rfl).trans_lt hlt
      have hu := (isUnit_and_inv_opNorm_le_of_matrixOpNorm_lt_one h0_op).1
      rw [evalTransfer_sub (fun i j ↦ hasNoClosedRHPPole_one i j 0 le_rfl)
        (fun i j ↦ hF.2 i j 0 le_rfl), evalTransfer_one]
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    have hdet_ne : (1 - F).det ≠ 0 := by
      intro hd0
      have hev := evalEntry_det (fun i j ↦ h1F_pole i j 0 le_rfl)
      rw [hd0, evalEntry_zero] at hev
      exact h0 hev.symm
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hunit, hinv_mem, ?_⟩
  refine ciSup_le fun ω ↦ ?_
  have hs : 0 ≤ (Complex.I * (ω : ℂ)).re := by simp
  have hω_op : matrixOpNorm (evalTransfer F (Complex.I * ω)) ≤ hInfNorm F :=
    matrixOpNorm_evalTransfer_le_hInfNorm hF hs
  have hinv_bd :=
    (isUnit_and_inv_opNorm_le_of_matrixOpNorm_lt_one (hω_op.trans_lt hlt)).2
  have hev_inv := (evalTransfer_inv_eq hunit
    (fun i j ↦ h1F_pole i j (Complex.I * ω) hs)
    (fun i j ↦ hinv_pole i j (Complex.I * ω) hs)).2
  rw [evalTransfer_sub (fun i j ↦ hasNoClosedRHPPole_one i j (Complex.I * ω) hs)
    (fun i j ↦ hF.2 i j (Complex.I * ω) hs), evalTransfer_one] at hev_inv
  rw [hev_inv]
  refine hinv_bd.trans ?_
  have h1 : 0 < 1 - hInfNorm F := sub_pos.mpr hlt
  exact inv_anti₀ h1 (sub_le_sub_left hω_op 1)

/-- **Small-gain product theorem** (`arxiv.tex` Appendix B, Lemma 9,
`lemma:small-gain-type-inequality`): if `G₁ ∈ RH_∞`, `G₂ ∈ RL_∞`, `G₁ * G₂ ∈ RH_∞`, and
`‖G₁‖_{H_∞} * ‖G₂‖_{L_∞} < 1`, then `1 - G₁ * G₂` is invertible, `(1 - G₁ * G₂)⁻¹ ∈ RH_∞`, and
`‖(1 - G₁ * G₂)⁻¹‖_{H_∞} ≤ (1 - ‖G₁‖_{H_∞} * ‖G₂‖_{L_∞})⁻¹`. -/
theorem smallGain_prod_memRHInf_and_inv_norm_le {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    {G₁ : Matrix p q (RatFunc ℝ)} {G₂ : Matrix q p (RatFunc ℝ)}
    (hG₁ : MemRHInf G₁) (hG₂ : MemRLInf G₂) (hG₁₂ : MemRHInf (G₁ * G₂))
    (hlt : hInfNorm G₁ * lInfNorm G₂ < 1) :
    IsUnit (1 - G₁ * G₂) ∧ MemRHInf (1 - G₁ * G₂)⁻¹ ∧
      hInfNorm (1 - G₁ * G₂)⁻¹ ≤ (1 - hInfNorm G₁ * lInfNorm G₂)⁻¹ := by
  have hprod_le : hInfNorm (G₁ * G₂) ≤ hInfNorm G₁ * lInfNorm G₂ :=
    hInfNorm_mul_lInf_le hG₁ hG₂
  obtain ⟨hu, hmem, hbd⟩ :=
    smallGain_memRHInf_and_inv_norm_le hG₁₂ (hprod_le.trans_lt hlt)
  refine ⟨hu, hmem, hbd.trans ?_⟩
  exact inv_anti₀ (sub_pos.mpr hlt) (sub_le_sub_left hprod_le 1)

/-- Special case of `arxiv.tex` Appendix B, Lemma 9 when both `G₁, G₂ ∈ RH_∞`. -/
theorem smallGain_rhInf_prod_memRHInf_and_inv_norm_le {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    {G₁ : Matrix p q (RatFunc ℝ)} {G₂ : Matrix q p (RatFunc ℝ)}
    (hG₁ : MemRHInf G₁) (hG₂ : MemRHInf G₂)
    (hlt : hInfNorm G₁ * hInfNorm G₂ < 1) :
    IsUnit (1 - G₁ * G₂) ∧ MemRHInf (1 - G₁ * G₂)⁻¹ ∧
      hInfNorm (1 - G₁ * G₂)⁻¹ ≤ (1 - hInfNorm G₁ * hInfNorm G₂)⁻¹ :=
  smallGain_prod_memRHInf_and_inv_norm_le hG₁ hG₂.memRLInf (memRHInf_mul hG₁ hG₂) hlt

end SmallGain

end Papers.arxiv_2211_16291
