module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu, Derrick
   Wing Kwan Ng, "ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
   Communication, and Powering", arXiv:2211.10605 (v1), https://arxiv.org/abs/2211.10605v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10605.SystemModel
public import Papers.arxiv_2211_10605.PointTarget
public import Papers.arxiv_2211_10605.PointTargetDual
public import Papers.arxiv_2211_10605.PointTargetSolution
public import Papers.arxiv_2211_10605.ExtendedTargetSolution
public import Papers.arxiv_2211_10605.ColocatedRE

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2211_10605.ExtendedTarget

/-!
# Joint Non-Vacuity Domain Witnesses ($M \ge 2, N_{\mathrm{S}} > M$)

This module establishes explicit, non-degenerate joint witnesses on $M = 2, N_{\mathrm{S}} = 3$
verifying that all standing hypotheses of the main point-target, extended-target, low-SNR, and
co-located R-E TS/PS results hold simultaneously under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_10605.witness_joint_pointTarget_P1`
* `Papers.arxiv_2211_10605.witness_joint_extendedTarget_P2_P3_TS_PS`
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-- **Joint Non-Vacuity Witness for Point-Target $(\mathrm{P}1)$**: on $M = 2, N_{\mathrm{S}} = 3$
($N_{\mathrm{S}} > M > 1$), $\theta = 0, \alpha = 1, L = 1, \sigma_{\mathrm{S}}^2 =
\sigma_{\mathrm{ID}}^2 = 1, P = 10, \Gamma_{\mathrm{EH}} = 1, \Gamma_{\mathrm{S}} = 1$,
$\boldsymbol{H}_{\mathrm{ID}} = [1, 0]$, $\boldsymbol{H}_{\mathrm{EH}} = [1, 1]$, the Slater point
$\boldsymbol{S}_0 = \boldsymbol{I}_2$ satisfies all strict feasibility and Schur-complement
hypotheses of `slater_strong_duality_P1` jointly with global C-min optimality
`pointCMinValue_le_pointTargetCRB`. -/
theorem witness_joint_pointTarget_P1 :
    let A := pointTargetSteeringMatrix 2 3 0
    let Adot := pointTargetDerivMatrix 2 3 0
    let H_ID : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
    let H_EH : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
    let S₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
    S₀.PosDef ∧ 1 < harvestedEnergy H_EH S₀ ∧ RCLike.re S₀.trace < 10 ∧
    (pointCRBSchurMatrix A Adot (Γ_S1 1 1 1 1) S₀).PosDef ∧
    (∃ S_hat : Matrix (Fin 2) (Fin 2) ℂ,
      IsSchurFeasibleP1 1 1 1 A Adot H_EH 1 1 10 S_hat ∧
      pointCMinValue 2 3 1 1 1 10 0 ≤ pointTargetCRB 1 1 1 A Adot (pointCMinCovariance 2 10 0) ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ, IsFeasibleP1 1 1 1 A Adot H_EH 1 1 10 S →
        achievableRate 1 H_ID S ≤ achievableRate 1 H_ID S_hat)) ∧
    (∃ (lam nu z₁ z₃ : ℝ) (z₂ : ℂ), 0 ≤ lam ∧ 0 ≤ nu ∧ (dualZMatrix z₁ z₂ z₃).PosSemidef ∧
      (pointDualD 2 3 1 A Adot H_EH lam nu z₁ z₃ z₂).PosSemidef) := by
  intro A Adot H_ID H_EH S₀
  have hS₀_pd : S₀.PosDef := Matrix.PosDef.one
  have hEH₀ : 1 < harvestedEnergy H_EH S₀ := by
    have hmul : H_EH * S₀ * H_EHᴴ = !![(2 : ℂ)] := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [H_EH, S₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [harvestedEnergy_def, hmul]; simp [Matrix.trace]
  have hTr₀ : RCLike.re S₀.trace < 10 := by simp [S₀, Matrix.trace_one]; norm_num
  have ha0 : ulaSteeringVec 2 0 = ![1, 1] := by ext k; fin_cases k <;> simp [ulaSteeringVec_apply]
  have hadot0 : ulaSteeringDerivVec 2 0 =
      ![((-Real.pi / 2 : ℝ) : ℂ) * Complex.I, ((Real.pi / 2 : ℝ) : ℂ) * Complex.I] := by
    ext k; fin_cases k <;> simp [ulaSteeringDerivVec_apply, ulaPhaseOffset_apply, mul_comm] <;> ring
  have htr_vv : ∀ u v : Fin 2 → ℂ, (Matrix.vecMulVec (star u) v).trace = star u ⬝ᵥ v :=
    fun u v ↦ by
      have h := trace_vecMulVec_star_mul u v (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rwa [Matrix.mul_one, Matrix.one_mulVec, dotProduct_comm] at h
  have hAA : crb1TraceAA A S₀ = 6 := by
    rw [crb1TraceAA_def, conjTranspose_mul_pointTargetSteeringMatrix]
    dsimp only [S₀]
    rw [Matrix.mul_one, Matrix.trace_smul, htr_vv, ha0]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hAdotA : crb1TraceAdotA A Adot S₀ = 0 := by
    rw [crb1TraceAdotA_def, conjTranspose_pointTargetDerivMatrix_mul_pointTargetSteeringMatrix]
    dsimp only [S₀]
    rw [Matrix.mul_one, Matrix.trace_smul, htr_vv, ha0, hadot0]
    simp [dotProduct, Fin.sum_univ_two, map_ofNat]; ring
  have hAdotAdot : crb1TraceAdotAdot Adot S₀ = (11 / 2) * Real.pi ^ 2 := by
    rw [crb1TraceAdotAdot_def, conjTranspose_mul_pointTargetDerivMatrix]
    dsimp only [S₀]
    rw [Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      dotProduct_star_ulaSteeringDerivVec_self, htr_vv, htr_vv]
    have hcr : ∑ k : Fin 3, (ulaPhaseOffset 3 k * Real.cos 0) ^ 2 = 2 * Real.pi ^ 2 := by
      simp [Fin.sum_univ_three, ulaPhaseOffset_apply]; ring
    have hdd : star (ulaSteeringDerivVec 2 0) ⬝ᵥ ulaSteeringDerivVec 2 0 =
        ((Real.pi ^ 2 / 2 : ℝ) : ℂ) := by
      rw [hadot0]
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      apply Complex.ext
      · simp [sq]; ring
      · simp [sq]
    have haa : star (ulaSteeringVec 2 0) ⬝ᵥ ulaSteeringVec 2 0 = (2 : ℂ) := by
      rw [ha0]; simp [dotProduct, Fin.sum_univ_two]; norm_num
    rw [hdd, haa, hcr]
    simp only [smul_eq_mul, map_add, RCLike.re_to_complex]
    rw [show ((3 : ℕ) : ℂ) * ((Real.pi ^ 2 / 2 : ℝ) : ℂ) = ((3 * (Real.pi ^ 2 / 2) : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
    rw [show ((2 * Real.pi ^ 2 : ℝ) : ℂ) * (2 : ℂ) = ((2 * Real.pi ^ 2 * 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
    ring
  have hSchur₀ : (pointCRBSchurMatrix A Adot (Γ_S1 1 1 1 1) S₀).PosDef := by
    rw [pointCRBSchurMatrix_def, hAA, hAdotA, hAdotAdot, Γ_S1_def,
      posDef_hermitianTwoByTwo_iff]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    norm_num at *; nlinarith
  have hSlater := slater_strong_duality_P1 H_ID A Adot H_EH 1 1 10 one_pos one_pos one_ne_zero
    one_pos one_pos hS₀_pd hEH₀ hTr₀ hSchur₀
  obtain ⟨S_hat, hS_hat_schur, hR_eq, _, hS_hat_ub⟩ := hSlater.1
  obtain ⟨lam, nu, z₁, z₃, z₂, hlam, hnu, hZ, _, hD, _, _⟩ := hSlater.2
  have hcmin_le : pointCMinValue 2 3 1 1 1 10 0 ≤
      pointTargetCRB 1 1 1 A Adot (pointCMinCovariance 2 10 0) := by
    rw [pointTargetCRB_pointCMinCovariance 1 1 1 10 0 (by omega) (by omega) (by norm_num)]
  refine ⟨hS₀_pd, hEH₀, hTr₀, hSchur₀, ⟨S_hat, hS_hat_schur, hcmin_le, fun S hS ↦ ?_⟩,
    ⟨lam, nu, z₁, z₃, z₂, hlam, hnu, hZ, hD⟩⟩
  rw [hR_eq]; exact hS_hat_ub S hS

/-- **Joint Non-Vacuity Witness for Extended-Target $(\mathrm{P}2)$, $(\mathrm{P}3)$, and Co-Located
R-E TS/PS**: on $M = 2, N_{\mathrm{S}} = 3, N_{\mathrm{ID}} = N_{\mathrm{EH}} = 1, L = 1,
\sigma_{\mathrm{S}}^2 = \sigma_{\mathrm{ID}}^2 = 1$ with shared single-antenna channel
$\boldsymbol{g} = [1, 0]^T$ ($r = 1, d = 1$), `prop3_p2_equiv_p2_2`, `prop4_optimalP3`,
`posDef_reconstructP2Cov_lowSNROpt`, `singleAntenna_ts_pareto_tightness`,
`singleAntenna_ps_pareto_tightness`, and `tsParetoRate_lt_psParetoRate` all hold jointly. -/
theorem witness_joint_extendedTarget_P2_P3_TS_PS :
    let g : Fin 2 → ℂ := ![1, 0]
    let G := Matrix.replicateRow (Fin 1) (star g)
    let V₁ : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
    let V₀ : Matrix (Fin 2) (Fin 1) ℂ := !![0; 1]
    (V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧ V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧
      G * V₀ = 0) ∧
    (IsOptimalP3 1 (H_ID_tilde G V₁) (H_EH_tilde G V₁) 1 (5 / 4) 5 !![(4 : ℂ)] 1 ∧
      (reconstructP2Cov V₁ V₀ !![(4 : ℂ)] 1).PosDef ∧
      IsFeasibleP2 3 1 1 G 1 (15 / 4) 5 (reconstructP2Cov V₁ V₀ !![(4 : ℂ)] 1) ∧
      ∃ lam mu nu : ℝ, 0 ≤ lam ∧ 0 < mu ∧ 0 < nu ∧
        (lowSNRDualE (H_ID_tilde G V₁) (H_EH_tilde G V₁) lam nu).PosDef) ∧
    (∃ S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasibleTS 3 1 1 (1 / 2) G 1 (10 / 3) 10 S₁ S₂ ∧
      tsRate (1 / 2) 1 G S₁ = tsParetoRate (1 / 2) 1 2) ∧
    (∃ S : Matrix (Fin 2) (Fin 2) ℂ,
      IsFeasiblePS 3 1 1 (fun _ ↦ 1 / 2) G 1 (10 / 3) 10 S ∧
      psRate (fun _ ↦ 1 / 2) 1 G S = psParetoRate (1 / 2) 1 4 ∧
      tsParetoRate (1 / 2) 1 2 < psParetoRate (1 / 2) 1 4) := by
  intro g G V₁ V₀
  have h₁₁ : V₁ᴴ * V₁ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V₁, Matrix.mul_apply, Fin.sum_univ_two]
  have h₀₀ : V₀ᴴ * V₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V₀, Matrix.mul_apply, Fin.sum_univ_two]
  have h₁₀ : V₁ᴴ * V₀ = 0 := by ext i j; simp [V₁, V₀, Matrix.mul_apply, Fin.sum_univ_two]
  have h₀₁ : V₀ᴴ * V₁ = 0 := by ext i j; simp [V₁, V₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one,
      Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [V₁, V₀]
  have hGV₀ : G * V₀ = 0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [G, g, V₀]
  have hHt : H_ID_tilde G V₁ = !![(1 : ℂ)] := by
    rw [H_ID_tilde_def]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [G, g, V₁]
  have hHt_eh : H_EH_tilde G V₁ = !![(1 : ℂ)] := by rw [H_EH_tilde_def, ← H_ID_tilde_def, hHt]
  have hHt_ne : H_ID_tilde G V₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) h0
    rw [hHt] at this; simp at this
  let S₁_opt : Matrix (Fin 1) (Fin 1) ℂ := !![(4 : ℂ)]
  have hS₁_pd : S₁_opt.PosDef := by
    rw [show S₁_opt = Matrix.diagonal ![(4 : ℂ)] by
      ext i j; fin_cases i; fin_cases j; simp [S₁_opt], Matrix.posDef_diagonal_iff]
    intro i; norm_num [Complex.pos_iff]
  have hS₁_inv : S₁_opt⁻¹ = !![(1 / 4 : ℂ)] :=
    Matrix.inv_eq_right_inv <| by ext i j; fin_cases i; fin_cases j; simp [S₁_opt]
  have hOptP3 : IsOptimalP3 1 (H_ID_tilde G V₁) (H_EH_tilde G V₁) 1 (5 / 4) 5 S₁_opt 1 := by
    rw [isOptimalP3_def, isFeasibleP3_def]
    refine ⟨⟨hS₁_pd, by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_⟩, fun S₁' p₀' hF' ↦ ?_⟩
    · rw [hHt_eh, harvestedEnergy_def]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      simp [S₁_opt]
    · rw [hS₁_inv]; simp [Matrix.trace]; norm_num
    · simp [S₁_opt, Matrix.trace]; norm_num
    · rw [isFeasibleP3_def] at hF'
      have hp₀' : 0 < p₀' := hF'.2.2.1 one_pos
      have hx₁_pos : 0 < RCLike.re (S₁' 0 0) := (Complex.pos_iff.mp (hF'.1.diag_pos (i := 0))).1
      have hinv' : RCLike.re (S₁')⁻¹.trace = (RCLike.re (S₁' 0 0))⁻¹ := by
        have him : (S₁' 0 0).im = 0 := (Complex.pos_iff.mp (hF'.1.diag_pos (i := 0))).2.symm
        have h00 : S₁' 0 0 = ((RCLike.re (S₁' 0 0) : ℝ) : ℂ) := Complex.ext rfl him
        have hinv_mat : S₁'⁻¹ = !![(((RCLike.re (S₁' 0 0))⁻¹ : ℝ) : ℂ)] :=
          Matrix.inv_eq_right_inv <| by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_one]
            change S₁' 0 0 * (((RCLike.re (S₁' 0 0))⁻¹ : ℝ) : ℂ) = 1
            conv_lhs => left; rw [h00]
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hx₁_pos.ne', Complex.ofReal_one]
        rw [hinv_mat]; simp [Matrix.trace]
      have hCRB' := hF'.2.2.2.2.1; rw [hinv'] at hCRB'
      have hTr' := hF'.2.2.2.2.2; simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag,
        Nat.cast_one, one_mul] at hTr'
      have hmul_le : (RCLike.re (S₁' 0 0) + p₀') * ((RCLike.re (S₁' 0 0))⁻¹ + 1 / p₀') ≤
          (25 / 4 : ℝ) := by
        calc (RCLike.re (S₁' 0 0) + p₀') * ((RCLike.re (S₁' 0 0))⁻¹ + 1 / p₀')
            ≤ 5 * (5 / 4) := mul_le_mul hTr' (by simpa using hCRB') (by positivity) (by norm_num)
          _ = 25 / 4 := by norm_num
      have hquad : (RCLike.re (S₁' 0 0) + p₀') * ((RCLike.re (S₁' 0 0))⁻¹ + 1 / p₀') =
          2 + RCLike.re (S₁' 0 0) / p₀' + p₀' / RCLike.re (S₁' 0 0) := by
        field_simp [hx₁_pos.ne', hp₀'.ne']; ring
      rw [hquad] at hmul_le
      have hdiff_le : (RCLike.re (S₁' 0 0) - 4 * p₀') * (4 * RCLike.re (S₁' 0 0) - p₀') ≤ 0 := by
        have h := mul_le_mul_of_nonneg_right hmul_le (mul_pos hx₁_pos hp₀').le
        have hid : (2 + RCLike.re (S₁' 0 0) / p₀' + p₀' / RCLike.re (S₁' 0 0)) *
            (RCLike.re (S₁' 0 0) * p₀') =
            RCLike.re (S₁' 0 0) ^ 2 + p₀' ^ 2 + 2 * (RCLike.re (S₁' 0 0) * p₀') := by
          field_simp [hx₁_pos.ne', hp₀'.ne']; ring
        rw [hid] at h; linarith
      have hx_le_4p : RCLike.re (S₁' 0 0) ≤ 4 * p₀' := by
        by_contra hgt; push Not at hgt
        have h1 : 0 < RCLike.re (S₁' 0 0) - 4 * p₀' := by linarith
        have h2 : 0 < 4 * RCLike.re (S₁' 0 0) - p₀' := by linarith
        linarith [mul_pos h1 h2]
      have hx_le_4 : RCLike.re (S₁' 0 0) ≤ 4 := by linarith
      rw [lowSNRRate_def, lowSNRRate_def, hHt]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      simpa [S₁_opt] using hx_le_4
  let S₀_sl : Matrix (Fin 1) (Fin 1) ℂ := !![(2 : ℂ)]
  have hS₀_pd : S₀_sl.PosDef := by
    rw [show S₀_sl = Matrix.diagonal ![(2 : ℂ)] by
      ext i j; fin_cases i; fin_cases j; simp [S₀_sl], Matrix.posDef_diagonal_iff]
    intro i; norm_num [Complex.pos_iff]
  have hS₀_inv : S₀_sl⁻¹ = !![(1 / 2 : ℂ)] :=
    Matrix.inv_eq_right_inv <| by ext i j; fin_cases i; fin_cases j; simp [S₀_sl]
  have hSlater_EH : (1 : ℝ) < harvestedEnergy (H_EH_tilde G V₁) S₀_sl ∨ (1 : ℝ) ≤ 0 := by
    left; rw [hHt_eh, harvestedEnergy_def]
    have hmul : !![(1 : ℂ)] * S₀_sl * !![(1 : ℂ)]ᴴ = !![(2 : ℂ)] := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, S₀_sl]
    rw [hmul]; simp [Matrix.trace]
  have hSlater_CRB : RCLike.re S₀_sl⁻¹.trace + ((1 : ℕ) : ℝ) / (2 : ℝ) < (5 / 4 : ℝ) := by
    rw [hS₀_inv]; simp [Matrix.trace]; norm_num
  have hSlater_Tr : RCLike.re S₀_sl.trace + ((1 : ℕ) : ℝ) * (2 : ℝ) < 5 := by
    simp [S₀_sl, Matrix.trace]; norm_num
  obtain ⟨lam, mu, nu, hlam, hmu, hnu, hE_pd, _⟩ := prop4_optimalP3 1 one_pos (H_ID_tilde G V₁)
    hHt_ne (H_EH_tilde G V₁) hS₀_pd (p₀0 := 2) (by norm_num) (fun _ ↦ by norm_num) hSlater_EH
    hSlater_CRB hSlater_Tr hOptP3
  have hcov_pd : (reconstructP2Cov V₁ V₀ S₁_opt 1).PosDef :=
    (posDef_reconstructP2Cov_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum S₁_opt 1).mpr ⟨hS₁_pd, fun _ ↦ one_pos⟩
  have hF22_opt : IsFeasibleP2_2 1 (H_EH_tilde G V₁) 1 (Γ_S2 3 1 1 (15 / 4)) 5 S₁_opt 1 := by
    have hgs2 : Γ_S2 3 1 1 (15 / 4) = 5 / 4 := by rw [Γ_S2_def]; norm_num
    rw [hgs2, ← isFeasibleP3_iff_isFeasibleP2_2]
    exact ((isOptimalP3_def _ _ _ _ _ _ _ _).mp hOptP3).1
  have hcov_P2 : IsFeasibleP2 3 1 1 G 1 (15 / 4) 5 (reconstructP2Cov V₁ V₀ S₁_opt 1) :=
    ((prop3_p2_equiv_p2_2 (N_S := 3) (σ_S_sq := 1) (L := 1) (by omega) one_pos one_pos
      h₁₁ h₀₀ h₁₀ h₀₁ hsum hGV₀ hGV₀ 1 1 (15 / 4) 5 S₁_opt zero_le_one).1).mp hF22_opt
  have hg_ne : g ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [g] at this
  have hg_norm : RCLike.re (star g ⬝ᵥ g) = 1 := by simp [g, dotProduct]
  have hts := singleAntenna_ts_pareto_tightness (M := 2) (N_S := 3) (L := 1) (σ_S_sq := 1)
    (σ_ID_sq := 1) (τ := 1 / 2) (Γ_EH := 1) (Γ_S := 10 / 3) (P := 10) (Γ₁ := 2) (Γ₂ := 2)
    (g := g) (by omega) (by omega) one_pos one_pos one_pos (by norm_num) (by norm_num) hg_ne
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ ↦ by rw [hg_norm, Γ_S2_def]; norm_num, fun h ↦ by omega⟩
    (by rw [hg_norm, tsRequiredPower_def, Γ_S2_def]; norm_num)
  have hps := singleAntenna_ps_pareto_tightness (M := 2) (N_S := 3) (L := 1) (σ_S_sq := 1)
    (σ_ID_sq := 1) (ρ₁ := 1 / 2) (Γ_EH := 1) (Γ_S := 10 / 3) (P := 10) (Γ := 4)
    (g := g) (by omega) (by omega) one_pos one_pos one_pos (by norm_num) (by norm_num) hg_ne
    (by norm_num) (by norm_num)
    ⟨fun _ ↦ by rw [hg_norm, Γ_S2_def]; norm_num, fun h ↦ by omega⟩
    (by rw [hg_norm, psRequiredPower_def, Γ_S2_def]; norm_num)
  have hsep := tsParetoRate_lt_psParetoRate (M := 2) (g_norm_sq := 1) (Γ_S2 := 10 / 9)
    (τ := 1 / 2) (σ_ID_sq := 1) (Γ₁ := 2) (Γ₂ := 2) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num)
  have hsep_lt : tsParetoRate (1 / 2) 1 2 < psParetoRate (1 / 2) 1 4 := by
    have h := hsep.2.2.2.2.2.2
    rw [show (2 : ℝ) + 2 = 4 by norm_num, show (2 : ℝ) / 4 = 1 / 2 by norm_num] at h
    exact h
  refine ⟨⟨h₁₁, h₀₀, h₁₀, h₀₁, hsum, hGV₀⟩, ⟨hOptP3, hcov_pd, hcov_P2, lam, mu, nu, hlam, hmu,
    hnu, hE_pd⟩, ?_, ?_⟩
  · obtain ⟨S₁, S₂, hF_ts, _, hR_ts, _⟩ := hts
    exact ⟨S₁, S₂, hF_ts, hR_ts⟩
  · obtain ⟨S, hF_ps, _, hR_ps, _⟩ := hps
    exact ⟨S, hF_ps, hR_ps, hsep_lt⟩

end Papers.arxiv_2211_10605
