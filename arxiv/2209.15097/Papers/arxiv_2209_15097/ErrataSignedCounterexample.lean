module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v2), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.ErrataCounterexamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Omitted-`hsep` Counterexample for Repaired Signed `lem:sepa1` (`M → 1⁺`)

Compiling counterexample on genuine `gmmSample`, `laSimMatrix`, and `blockTargetVec` carriers
showing why even the repaired signed `lem_sepa1_repaired` statement requires a covariance-separation
lower bound `hsep` bounding `M` away from `1` (`arXiv:2209.15097v2`, `MAIN.tex` lines
1216–1241), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `MAIN.tex`, Appendix A.5.3 (`\label{lem:sepa1}`, lines
  1216–1241), and `Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

section SignedNoHsepCounterexample

private lemma three_lt_of_exp100000 {n : ℕ} (hn_ge : Real.exp 100000 ≤ (n : ℝ)) : 3 < n := by
  exact_mod_cast (by linarith [Real.add_one_le_exp (100000 : ℝ)] : (3 : ℝ) < n)

private lemma ten_pow6_le_of_exp100000 {n : ℕ} (hn_ge : Real.exp 100000 ≤ (n : ℝ)) :
    (10 ^ 6 : ℝ) ≤ (n : ℝ) := by
  have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100000) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
  linarith

private lemma log_sq_le_n_div_thousand {n : ℕ} (hn_log : 100000 ≤ Real.log (n : ℝ))
    (hn_pos : (0 : ℝ) < (n : ℝ)) : 10 ^ 6 * Real.log (n : ℝ) ≤ (n : ℝ) := by
  have hx := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.log (n : ℝ) by linarith only [hn_log]) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Real.exp_log hn_pos] at hx
  have hlog2 : (10 ^ 7 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hn_log]
  nlinarith only [hx, hlog2, hn_log]

private lemma signed_small_M_fail_on_event {n : ℕ} (hn_log : 100000 ≤ Real.log (n : ℝ))
    (hn_ge : Real.exp 100000 ≤ (n : ℝ)) {d : ℝ}
    (hd_low : 126 * √(Real.log (n : ℝ)) ≤ d) (hd_high : d ≤ 127 * √(Real.log (n : ℝ)))
    (ω : Fin n → Fin 1 → ℝ)
    (hE0 : ∀ i : Fin 3, ω ⟨i.1, by have := three_lt_of_exp100000 hn_ge; omega⟩ 0 ∈
      Set.Icc (9 * √(Real.log (n : ℝ))) (9 * √(Real.log (n : ℝ)) + 1))
    (hEj : ω ⟨3, three_lt_of_exp100000 hn_ge⟩ 0 ∈
      Set.Icc (-(27 * √(Real.log (n : ℝ)) + 1)) (-(27 * √(Real.log (n : ℝ)))))
    (hZbar1 : ‖clusterSampleMean
        (clusterFiber (fun i : Fin n ↦ if i.1 < 3 then (0 : Fin 2) else 1) 1)
        (fun i _ ↦ WithLp.toLp 2 (ω i)) ()‖ ≤ 1 / 10) :
    let z : Fin n → Fin 2 := fun i ↦ if i.1 < 3 then 0 else 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, d • e₀]
    let M : ℝ := 1 + (n : ℝ)⁻¹
    let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![1, M • 1]
    let Z : Fin n → Unit → EuclideanSpace ℝ (Fin 1) := fun i _ ↦ WithLp.toLp 2 (ω i)
    ¬ (∀ k l' l : Fin 2, l' ≠ l → ∀ j ∈ clusterFiber z l',
      ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
          ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
        (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (1 : ℝ) -
        centerSepResidual z μ Sigma l' l ≤
      (2 / ((clusterFiber z l).card : ℝ)) *
        blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ())) 0 k l' l j) := by
  intro z e₀ μ M Sigma Z h
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 100000) hn_ge
  have hn_gt10 : (10 ^ 6 : ℝ) ≤ (n : ℝ) := ten_pow6_le_of_exp100000 hn_ge
  have hn106 : 106 ≤ n := by exact_mod_cast (by linarith : (106 : ℝ) ≤ n)
  let j₀ : Fin n := ⟨3, by omega⟩
  have hj₀ : j₀ ∈ clusterFiber z 1 := by simp [mem_clusterFiber_iff, z, j₀]
  have hcard0 : (clusterFiber z 0).card = 3 :=
    card_clusterFiber_fin_range_eq z 0 0 3 (by omega) fun i ↦ by simp [z]
  have hcard1 : (clusterFiber z 1).card = n - 3 :=
    card_clusterFiber_fin_range_eq z 1 3 (n - 3) (by omega) fun i ↦ by
      simp only [z]; split_ifs <;> simp <;> omega
  have hne : ∀ m : Fin 2, (clusterFiber z m).Nonempty := fun m ↦ by
    rcases (show m = 0 ∨ m = 1 by fin_cases m <;> decide) with rfl | rfl
    · exact Finset.card_pos.mp (by rw [hcard0]; norm_num)
    · exact Finset.card_pos.mp (by rw [hcard1]; omega)
  have hM_gt : 1 < M := lt_add_of_pos_right 1 (inv_pos.mpr hn_pos)
  have hM_pos : 0 < M := by linarith
  have hM_le : M ≤ 1 + (1 / 1000000 : ℝ) := by
    dsimp [M]; linarith only [inv_anti₀ (by norm_num : (0 : ℝ) < 10 ^ 6) hn_gt10]
  have hSigma : ∀ m : Fin 2, (Sigma m).PosDef := fun m ↦ by
    fin_cases m <;> [exact Matrix.PosDef.one; exact smul_one_posDef_ec hM_pos]
  have hM_eq : covRatioOpNorm Sigma = M := by
    have hSeq : Sigma =
        fun k : Fin 2 ↦ if k.1 = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else M • 1 := by
      ext k i j; fin_cases k <;> rfl
    rw [hSeq]; exact covRatioOpNorm_two_scale_eq zero_lt_one le_rfl hM_gt.le
  have hineq := h 0 1 0 (by decide) j₀ hj₀
  have hdec := blockTargetVec_gmmSample_eq z hne μ hSigma Z 0 () 0 (by decide : (1 : Fin 2) ≠ 0) hj₀
  dsimp only at hdec
  set L : ℝ := √(Real.log (n : ℝ))
  have hL_ge : 316 ≤ L := Real.le_sqrt_of_sq_le (by linarith only [hn_log])
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hL2 : L ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (by linarith only [hn_log])
  let Zbar0 := clusterSampleMean (clusterFiber z 0) Z ()
  let Zbar1 := clusterSampleMean (clusterFiber z 1) Z ()
  have hZ0_eq : Zbar0 0 = (ω ⟨0, by omega⟩ 0 + ω ⟨1, by omega⟩ 0 + ω ⟨2, by omega⟩ 0) / 3 := by
    have hset : clusterFiber z 0 = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext i
      simp only [mem_clusterFiber_iff, z, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      split_ifs with hlt
      · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
      · exact ⟨fun h0 ↦ by simp at h0, fun h0 ↦ by omega⟩
    simp only [Zbar0, clusterSampleMean_def, hset]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_singleton]
    simp [Z]; ring
  have hZbar0_lo : 9 * L ≤ Zbar0 0 := by
    have h0 := (hE0 0).1; have h1 := (hE0 1).1; have h2 := (hE0 2).1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    linarith only [hZ0_eq, h0, h1, h2]
  have hZbar0_hi : Zbar0 0 ≤ 9 * L + 1 := by
    have h0 := (hE0 0).2; have h1 := (hE0 1).2; have h2 := (hE0 2).2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    linarith only [hZ0_eq, h0, h1, h2]
  have hZj0_lo : -(27 * L + 1) ≤ (Z j₀ ()) 0 := (hEj).1
  have hZj0_hi : (Z j₀ ()) 0 ≤ -(27 * L) := (hEj).2
  have hZbar1_abs : |Zbar1 0| ≤ 1 / 10 :=
    ((Real.norm_eq_abs (Zbar1 0)).symm ▸ PiLp.norm_apply_le Zbar1 0).trans hZbar1
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hS0 : Sigma 0 = 1 := by rfl
  have hS1 : Sigma 1 = M • 1 := by rfl
  have hd_nn : 0 ≤ d := by linarith only [hd_low, hL_pos]
  have hsig_k : ‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1)‖ ^ 2 = d ^ 2 := by
    rw [hS0, CFC.sqrt_one, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
      show μ 0 - μ 1 = (-d) • e₀ by simp [μ, neg_smul], norm_smul, he0_norm, mul_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
  have hdiff_sqrt : ‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1)‖ = d :=
    (sq_eq_sq₀ (norm_nonneg _) hd_nn).mp hsig_k
  have hZbar0_simp : clusterSampleMean (clusterFiber z 0)
      (fun i ω' ↦ (CFC.sqrt (Sigma 0)).toEuclideanLin (Z i ω')) () = Zbar0 := by
    rw [hS0, CFC.sqrt_one, Matrix.toLpLin_one]; simp [Zbar0]
  have hsmul_lin : ∀ v : EuclideanSpace ℝ (Fin 1),
      (√M • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin v = √M • v := fun v ↦ by ext r; simp
  have hlin_term : 2 * ⟪(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1),
      (CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin
        (clusterSampleMean (clusterFiber z 0) (fun i ω' ↦ (CFC.sqrt (Sigma 0)).toEuclideanLin
          (Z i ω')) () - (CFC.sqrt (Sigma (z j₀))).toEuclideanLin (Z j₀ ()))⟫ =
      -2 * d * (Zbar0 0 - √M * (Z j₀ ()) 0) := by
    have hzj : z j₀ = 1 := by simp [z, j₀]
    rw [hZbar0_simp, hS0, CFC.sqrt_one, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
      show μ 0 - μ 1 = (-d) • e₀ by simp [μ, neg_smul], hzj, hS1, cfcSqrt_smul_one_ec hM_pos.le,
      hsmul_lin]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      Fin.isValue, PiLp.smul_apply, smul_eq_mul, e₀, EuclideanSpace.single]; simp; ring
  have hsqrtM_le : √M ≤ 101 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hM_le]⟩
  have hW_ge : 36 * L ≤ Zbar0 0 - √M * (Z j₀ ()) 0 := by
    have hmul := mul_le_mul (Real.one_le_sqrt.mpr hM_gt.le)
      (by linarith only [hZj0_hi] : 27 * L ≤ -(Z j₀ ()) 0) (by positivity) (by positivity)
    linarith only [hZbar0_lo, hmul]
  have hcross_terms :
      2 * (⟪Zbar1, Z j₀ ()⟫ - ((clusterFiber z 1).card : ℝ)⁻¹ * 1) -
        (‖Zbar1‖ ^ 2 - ((clusterFiber z 1).card : ℝ)⁻¹ * 1) +
        (‖Zbar0‖ ^ 2 - ((clusterFiber z 0).card : ℝ)⁻¹ * 1) -
        2 * ⟪(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin
          (clusterSampleMean (clusterFiber z 0)
            (fun i ω' ↦ (CFC.sqrt (Sigma 0)).toEuclideanLin (Z i ω')) ()),
          (CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin
            ((CFC.sqrt (Sigma (z j₀))).toEuclideanLin (Z j₀ ()))⟫ ≤
      (9 * L + 1) ^ 2 + (202 / 100 : ℝ) * (9 * L + 1) * (27 * L + 1) + 6 * L + 1 := by
    have hzj : z j₀ = 1 := by simp [z, j₀]
    rw [hZbar0_simp, hS0, CFC.sqrt_one, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
      LinearMap.id_apply, hzj, hS1, cfcSqrt_smul_one_ec hM_pos.le, hsmul_lin]
    have h1 : ‖Zbar0‖ ^ 2 = (Zbar0 0) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    have h2 : (Zbar0 0) ^ 2 ≤ (9 * L + 1) ^ 2 := by nlinarith only [hZbar0_lo, hZbar0_hi, hL_pos]
    have h3 : ⟪Zbar1, Z j₀ ()⟫ = Zbar1 0 * (Z j₀ ()) 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
    have h4 : |Zbar1 0 * (Z j₀ ()) 0| ≤ (1 / 10) * (27 * L + 1) := (abs_mul _ _).trans_le
      (mul_le_mul hZbar1_abs (abs_le.mpr ⟨by linarith only [hZj0_lo],
        by linarith only [hZj0_hi, hL_pos]⟩) (abs_nonneg _) (by norm_num))
    have h5 : ⟪Zbar0, √M • Z j₀ ()⟫ = √M * (Zbar0 0 * (Z j₀ ()) 0) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
    have h6 : -(2 * √M * (Zbar0 0 * (Z j₀ ()) 0)) ≤
        (202 / 100 : ℝ) * (9 * L + 1) * (27 * L + 1) := by
      have hmax := mul_le_mul hZbar0_hi (by linarith only [hZj0_lo] : -(Z j₀ ()) 0 ≤ 27 * L + 1)
        (by linarith only [hZj0_hi, hL_pos]) (by linarith only [hL_pos])
      have hprod := mul_le_mul (by linarith only [hsqrtM_le] : 2 * √M ≤ 202 / 100) hmax
        (mul_nonneg (by linarith only [hZbar0_lo, hL_pos]) (by linarith only [hZj0_hi, hL_pos]))
        (by norm_num)
      linarith only [hprod]
    rw [h1, h3, h5]; linarith only [h2, (abs_le.mp h4).2, h6, sq_nonneg ‖Zbar1‖, hL_pos,
      (by positivity : 0 ≤ ((clusterFiber z 0).card : ℝ)⁻¹),
      (by positivity : 0 ≤ ((clusterFiber z 1).card : ℝ)⁻¹)]
  have hrel00 : relCovDiff (Sigma 0) (Sigma 0) = 0 := by simp [relCovDiff_def, hS0]
  have hrel01 : relCovDiff (Sigma 0) (Sigma 1) = (n : ℝ)⁻¹ • 1 := by
    rw [hS0, hS1, relCovDiff_def, inv_one, Matrix.mul_one, cfcSqrt_smul_one_ec hM_pos.le,
      smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hM_pos.le, show M = 1 + (n : ℝ)⁻¹ from rfl,
      add_smul, one_smul, add_sub_cancel_left]
  have hkl_quad_bd :
      ((1 : ℝ) * ‖relCovDiff (Sigma 0) (Sigma 1)‖ * klDivEigRatio (Sigma 0) (Sigma 1) +
        (⟪Z j₀ (), (relCovDiff (Sigma 0) (Sigma 1)).toEuclideanLin (Z j₀ ())⟫ -
          (relCovDiff (Sigma 0) (Sigma 1)).trace)) +
      ((1 : ℝ) * ‖relCovDiff (Sigma 0) (Sigma 0)‖ * klDivEigRatio (Sigma 0) (Sigma 0) +
        (((clusterFiber z 0).card : ℝ)⁻¹ * (∑ b ∈ clusterFiber z 0,
            ⟪Z b (), (relCovDiff (Sigma 0) (Sigma 0)).toEuclideanLin (Z b ())⟫) -
          (relCovDiff (Sigma 0) (Sigma 0)).trace)) ≤ 2 := by
    have hnorm_rcd : ‖relCovDiff (Sigma 0) (Sigma 1)‖ = (n : ℝ)⁻¹ := by
      rw [hrel01, l2_opNorm_smul_one_ec zero_lt_one, abs_of_pos (inv_pos.mpr hn_pos)]
    have hquad_rcd : ⟪Z j₀ (), (relCovDiff (Sigma 0) (Sigma 1)).toEuclideanLin (Z j₀ ())⟫ =
        (n : ℝ)⁻¹ * ‖Z j₀ ()‖ ^ 2 := by
      rw [hrel01, show ∀ v : EuclideanSpace ℝ (Fin 1),
          ((n : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin v = (n : ℝ)⁻¹ • v from
          fun v ↦ by ext r; simp,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hkl_le1 : klDivEigRatio (Sigma 0) (Sigma 1) ≤ 1 := by
      rw [show Sigma 0 = (1 : ℝ) • 1 by simp [hS0], show Sigma 1 = M • 1 from hS1,
        klDivEigRatio_smul_one_eq zero_lt_one zero_lt_one hM_pos hM_gt.ne',
        div_one, abs_of_pos (by linarith only [hM_gt]), div_le_one (by linarith only [hM_gt])]
      linarith only [Real.log_nonneg hM_gt.le]
    have hZj_sq : ‖Z j₀ ()‖ ^ 2 ≤ (27 * L + 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, ← sq_abs ((Z j₀ ()) 0)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith only [hZj0_lo], by linarith only [hZj0_hi, hL_pos]⟩) 2
    have hL2_le_n : (n : ℝ)⁻¹ * (27 * L + 1) ^ 2 ≤ 1 := by
      have h1 : (27 * L + 1) ^ 2 ≤ 1000 * L ^ 2 := by nlinarith only [hL_ge]
      have h2 : 1000 * L ^ 2 ≤ (n : ℝ) := by
        nlinarith only [log_sq_le_n_div_thousand hn_log hn_pos, hL2, hn_log]
      rw [mul_comm, ← div_eq_mul_inv, div_le_one hn_pos]; linarith only [h1, h2]
    have hk1 : (n : ℝ)⁻¹ * klDivEigRatio (Sigma 0) (Sigma 1) ≤ 1 := by
      nlinarith only [inv_anti₀ (by norm_num : (0 : ℝ) < 10 ^ 6) hn_gt10,
        klDivEigRatio_nonneg (hSigma 0) (hSigma 1), hkl_le1]
    simp only [hrel00, norm_zero, mul_zero, zero_mul, trace_zero, map_zero, LinearMap.zero_apply,
      inner_zero_right, Finset.sum_const_zero, sub_zero, zero_add]
    rw [hnorm_rcd, one_mul, hrel01, trace_smul, trace_one, Fintype.card_fin, Nat.cast_one,
      smul_eq_mul, mul_one, ← hrel01, hquad_rcd]
    linarith only [hk1, (by linarith only [inv_pos.mpr hn_pos] : -(n : ℝ)⁻¹ ≤ 0),
      mul_le_mul_of_nonneg_left hZj_sq (inv_pos.mpr hn_pos).le, hL2_le_n]
  have hlhs_eq : (2 / ((clusterFiber z 0).card : ℝ)) *
      blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ())) 0 0 1 0 j₀ ≤
      d ^ 2 - 72 * d * L + 572 * L ^ 2 + 97 * L + 8 := by
    have h01 : -((((clusterFiber z 1).card : ℝ)⁻¹ + ((clusterFiber z 0).card : ℝ)⁻¹) *
        (0 - (1 : ℝ))) = ((clusterFiber z 1).card : ℝ)⁻¹ + ((clusterFiber z 0).card : ℝ)⁻¹ := by
      ring
    simp only [Nat.cast_one, neg_mul, hsig_k, hlin_term] at hdec; rw [h01] at hdec
    have hcard0_inv : ((clusterFiber z 0).card : ℝ)⁻¹ = 1 / 3 := by rw [hcard0]; norm_num
    have hcard1_inv : ((clusterFiber z 1).card : ℝ)⁻¹ ≤ 1 / 100 := by
      rw [hcard1, one_div, inv_le_inv₀ (by exact_mod_cast (by omega : 0 < n - 3)) (by norm_num)]
      exact_mod_cast (by omega : 100 ≤ n - 3)
    have h1 : -2 * d * (Zbar0 0 - √M * (Z j₀ ()) 0) ≤ -72 * d * L := by
      nlinarith only [hW_ge, hd_nn]
    have hpoly : (9 * L + 1) ^ 2 + (202 / 100 : ℝ) * (9 * L + 1) * (27 * L + 1) + 6 * L + 1 ≤
        572 * L ^ 2 + 97 * L + 5 := by nlinarith only [sq_nonneg L, hL_pos]
    linarith only [hdec, hcard0_inv, hcard1_inv, h1, hcross_terms, hpoly, hkl_quad_bd]
  have hlog2n : Real.log ((n : ℝ) * 2) ≤ (101 / 100 : ℝ) * L ^ 2 := by
    rw [Real.log_mul hn_pos.ne' (by norm_num), hL2]; linarith only [Real.log_two_lt_d9, hn_log]
  set res := centerSepResidual z μ Sigma 1 0
  have hres_le : res ≤ (235 / 100 : ℝ) * d * L + 2 * L + 1 := by
    have hres_def : res = _ := centerSepResidual_def z μ Sigma 1 0
    rw [hcard0, hdiff_sqrt] at hres_def
    have hrt1 : √(Real.log ((n : ℝ) * 2) / ((3 : ℕ) : ℝ)) ≤ (235 / 400 : ℝ) * L :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [div_le_iff₀ (by norm_num), mul_pow]; norm_num; nlinarith only [hlog2n, sq_nonneg L]⟩
    have ht1 : 4 * √(Real.log ((n : ℝ) * 2) / ((3 : ℕ) : ℝ)) * d ≤ (235 / 100 : ℝ) * d * L := by
      nlinarith only [hrt1, hd_nn]
    have hcard1_ge : (3 : ℝ) ≤ ((clusterFiber z 1).card : ℝ) := by
      rw [hcard1]; exact_mod_cast (by omega : 3 ≤ n - 3)
    have hrt2 : √(2 * ((1 : ℕ) : ℝ) * Real.log ((n : ℝ) * 2)) ≤ (3 / 2 : ℝ) * L :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num; nlinarith only [hlog2n, sq_nonneg L]⟩
    have ht2 : 2 * (((3 : ℕ) : ℝ)⁻¹ + ((clusterFiber z 1).card : ℝ)⁻¹) *
        √(2 * ((1 : ℕ) : ℝ) * Real.log ((n : ℝ) * 2)) ≤ 2 * L := by
      have hinv_c1 : ((clusterFiber z 1).card : ℝ)⁻¹ ≤ 1 / 3 :=
        (one_div (3 : ℝ)) ▸ inv_anti₀ (by norm_num : (0 : ℝ) < 3) hcard1_ge
      have hmul := mul_le_mul (by norm_num; linarith only [hinv_c1] :
          2 * (((3 : ℕ) : ℝ)⁻¹ + ((clusterFiber z 1).card : ℝ)⁻¹) ≤ 2 * (1 / 3 + 1 / 3))
        hrt2 (Real.sqrt_nonneg _) (by positivity)
      linarith only [hmul]
    have hn3_ge : (n : ℝ) / 2 ≤ ((n - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; linarith only [hn_gt10]
    have hn_log2 : 10000 * Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith only [log_sq_le_n_div_thousand hn_log hn_pos, hn_log]
    have ht3 : 4 * ((clusterFiber z 1).card : ℝ)⁻¹ * Real.log ((n : ℝ) * 2) ≤ 1 := by
      rw [mul_assoc, mul_comm _ (Real.log ((n : ℝ) * 2)), ← mul_assoc,
        mul_inv_le_iff₀ (by linarith only [hcard1_ge]), hcard1]
      linarith only [hlog2n, hL2, hn3_ge, hn_log2]
    rw [show (n : ℝ) * ((2 : ℕ) : ℝ) = (n : ℝ) * 2 by norm_num] at hres_def
    linarith only [hres_def, ht1, ht2, ht3]
  have hM_inv : 1 - (1 / 1000000 : ℝ) ≤ M⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hM_pos]; exact hM_le.trans (by norm_num)
  set rhs := ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
      ‖(CFC.sqrt (Sigma 0))⁻¹.toEuclideanLin (μ 0 - μ 1)‖ ^ 2 +
    (((clusterFiber z 0).card : ℝ)⁻¹ + ((clusterFiber z 1).card : ℝ)⁻¹) * (1 : ℝ) - res
  have hrhs_ge : (1 / 2 : ℝ) * (1 - (1 / 1000000 : ℝ)) * d ^ 2 -
      (235 / 100 : ℝ) * d * L - 2 * L - 1 ≤ rhs := by
    have hrhs_eq : rhs = ((1 / 2 : ℝ) / M) * d ^ 2 +
        (((clusterFiber z 0).card : ℝ)⁻¹ + ((clusterFiber z 1).card : ℝ)⁻¹) * (1 : ℝ) - res := by
      dsimp [rhs]; rw [hM_eq, hsig_k]
    have hbeta : (1 / 2 : ℝ) * (1 - (1 / 1000000 : ℝ)) ≤ (1 / 2 : ℝ) / M :=
      (mul_le_mul_of_nonneg_left hM_inv (by norm_num)).trans_eq (div_eq_mul_inv _ _).symm
    have h1 := mul_le_mul_of_nonneg_right hbeta (sq_nonneg d)
    have h2 : 0 ≤ (((clusterFiber z 0).card : ℝ)⁻¹ +
        ((clusterFiber z 1).card : ℝ)⁻¹) * (1 : ℝ) := by
      positivity
    linarith only [hrhs_eq, h1, h2, hres_le]
  have hquad : (499999 / 1000000 : ℝ) * d ^ 2 - (235 / 100 : ℝ) * d * L - 2 * L - 1 -
      (d ^ 2 - 72 * d * L + 572 * L ^ 2 + 97 * L + 8) > 0 := by
    have hquad_d : 200 * L ^ 2 ≤
        -(500001 / 1000000 : ℝ) * d ^ 2 + (6965 / 100 : ℝ) * d * L - 572 * L ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd_low) (sub_nonneg.mpr hd_high), hL_pos]
    have hL200 : 99 * L + 9 < 200 * L ^ 2 := by nlinarith only [hL_ge]
    linarith only [hquad_d, hL200]
  have hfinal_rhs :
      (499999 / 1000000 : ℝ) * d ^ 2 ≤ (1 / 2 : ℝ) * (1 - (1 / 1000000 : ℝ)) * d ^ 2 := by
    nlinarith only [sq_nonneg d]
  have hineq' : rhs ≤ _ := hineq
  linarith only [hineq', hlhs_eq, hrhs_ge, hfinal_rhs, hquad]

private lemma signed_small_M_snr {n : ℕ} (hn_exp : Real.exp 100000 ≤ (n : ℝ)) :
    let z : Fin n → Fin 2 := fun i ↦ if i.1 < 3 then 0 else 1
    let M : ℝ := 1 + (n : ℝ)⁻¹
    let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![1, M • 1]
    ∃ d : ℝ, 126 * √(Real.log (n : ℝ)) ≤ d ∧ d ≤ 127 * √(Real.log (n : ℝ)) ∧
      4 * (1 + (500 : ℝ)) ^ 2 / (500 : ℝ) ^ 2 ≤ minHarmonicClusterSize z ∧
      4 * (1 + (500 : ℝ)) * M ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (999 / 1000 : ℝ) ^ 2) *
          (M ^ ((3 : ℝ) / 2) +
            √(M ^ 3 + ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (500 : ℝ))) *
              (((1 : ℝ) + 2 * √((1 : ℝ) * Real.log ((n : ℝ) * 2)) +
                4 * Real.log ((n : ℝ) * 2)) / (minHarmonicClusterSize z * Real.log n)))) *
          Real.log n ≤
        centroidSepSq ![0, d • EuclideanSpace.single 0 1] Sigma ∧
      M ^ 2 * (M - 1) ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (999 / 1000 : ℝ)) ^ 2) *
          (1 + 2 * (1 - (1 / 2 : ℝ)) * (1 - (999 / 1000 : ℝ)) / M *
            (3 * Real.log M + 4 * M * (M - 1) *
              ((1 : ℝ) + 2 * √((1 : ℝ) * Real.log ((n : ℝ) * 2)) +
                4 * Real.log ((n : ℝ) * 2)))) ≤
        centroidSepSq ![0, d • EuclideanSpace.single 0 1] Sigma := by
  intro z M Sigma
  have hn_log : 100000 ≤ Real.log (n : ℝ) :=
    (Real.log_exp 100000).symm.trans_le (Real.log_le_log (Real.exp_pos 100000) hn_exp)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 100000) hn_exp
  have hn_gt10 : (10 ^ 6 : ℝ) ≤ (n : ℝ) := ten_pow6_le_of_exp100000 hn_exp
  have hn6 : 6 ≤ n := by exact_mod_cast (by linarith : (6 : ℝ) ≤ n)
  have hM_gt : 1 < M := lt_add_of_pos_right 1 (inv_pos.mpr hn_pos)
  have hM_pos : 0 < M := by linarith
  have hM_le : M ≤ 1 + (1 / 1000000 : ℝ) := by
    dsimp [M]; linarith only [inv_anti₀ (by norm_num : (0 : ℝ) < 10 ^ 6) hn_gt10]
  have hcard0 : (clusterFiber z 0).card = 3 :=
    card_clusterFiber_fin_range_eq z 0 0 3 (by omega) fun i ↦ by simp [z]
  have hcard1 : (clusterFiber z 1).card = n - 3 :=
    card_clusterFiber_fin_range_eq z 1 3 (n - 3) (by omega) fun i ↦ by
      simp only [z]; split_ifs <;> simp <;> omega
  have hm_eq : minHarmonicClusterSize z = 6 * ((n - 3 : ℕ) : ℝ) / (n : ℝ) := by
    rw [minHarmonicClusterSize_def, dite_eq_left le_rfl]
    have hadd : ((3 : ℕ) : ℝ) + ((n - 3 : ℕ) : ℝ) = (n : ℝ) :=
      by exact_mod_cast (by omega : 3 + (n - 3) = n)
    have hval : ∀ q : Fin 2 × Fin 2, q.1 ≠ q.2 →
        (2 * ((clusterFiber z q.1).card : ℝ) * ((clusterFiber z q.2).card : ℝ)) /
          (((clusterFiber z q.1).card : ℝ) + ((clusterFiber z q.2).card : ℝ)) =
          6 * ((n - 3 : ℕ) : ℝ) / (n : ℝ) := fun ⟨a, b⟩ hq ↦ by
      rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 by fin_cases b <;> decide) with rfl | rfl
      · exact absurd rfl hq
      · rw [hcard0, hcard1, hadd]; norm_num
      · rw [hcard0, hcard1, add_comm ((n - 3 : ℕ) : ℝ), hadd]; ring
      · exact absurd rfl hq
    exact le_antisymm
      ((Finset.inf'_le _ (by simp : ((0, 1) : Fin 2 × Fin 2) ∈ _)).trans_eq
        (hval (0, 1) (by decide)))
      (Finset.le_inf' _ _ fun q hq ↦ (hval q (Finset.mem_filter.mp hq).2).ge)
  have hm_ge59 : (599 / 100 : ℝ) ≤ minHarmonicClusterSize z := by
    rw [hm_eq, le_div_iff₀ hn_pos, Nat.cast_sub (by omega : 3 ≤ n)]; linarith only [hn_gt10]
  have hm_ge : 4 * (1 + (500 : ℝ)) ^ 2 / (500 : ℝ) ^ 2 ≤ minHarmonicClusterSize z :=
    (by norm_num : 4 * (1 + (500 : ℝ)) ^ 2 / (500 : ℝ) ^ 2 ≤ (599 / 100 : ℝ)).trans hm_ge59
  let I : ℝ := (1 : ℝ) + 2 * √((1 : ℝ) * Real.log ((n : ℝ) * 2)) + 4 * Real.log ((n : ℝ) * 2)
  set S₁ : ℝ := 4 * (1 + (500 : ℝ)) * M ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (999 / 1000 : ℝ) ^ 2) *
    (M ^ ((3 : ℝ) / 2) + √(M ^ 3 + ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (500 : ℝ))) *
      (I / (minHarmonicClusterSize z * Real.log n)))) * Real.log n
  set S₂ : ℝ := M ^ 2 * (M - 1) ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (999 / 1000 : ℝ)) ^ 2) *
    (1 + 2 * (1 - (1 / 2 : ℝ)) * (1 - (999 / 1000 : ℝ)) / M *
      (3 * Real.log M + 4 * M * (M - 1) * I))
  have hlog2n_le : Real.log ((n : ℝ) * 2) ≤ (10001 / 10000 : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_mul hn_pos.ne' (by norm_num)]; linarith only [Real.log_two_lt_d9, hn_log]
  have hlog_sq : (100000 : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
    nlinarith only [hn_log]
  have hlog2n_nn : 0 ≤ Real.log ((n : ℝ) * 2) := Real.log_nonneg (by linarith only [hn_gt10])
  have hmin_pos : 0 < minHarmonicClusterSize z := by linarith only [hm_ge59]
  have hnlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hn_log]
  have hS1_lo : 16000 * Real.log (n : ℝ) ≤ S₁ := by
    have hM1 : 1 ≤ M := hM_gt.le
    have hM3 : 1 ≤ M ^ ((3 : ℝ) / 2) := Real.one_le_rpow hM1 (by norm_num)
    have h_nn : 0 ≤ ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (500 : ℝ))) *
        (I / (minHarmonicClusterSize z * Real.log n)) := by positivity
    have hrt : 1 ≤ √(M ^ 3 + ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (500 : ℝ))) *
        (I / (minHarmonicClusterSize z * Real.log n))) :=
      Real.one_le_sqrt.mpr (by linarith [one_le_pow₀ hM1 (n := 3), h_nn])
    have hcoef_ge : 8000 ≤
        4 * (1 + (500 : ℝ)) * M ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (999 / 1000 : ℝ) ^ 2) := by
      have h1 : 1 ≤ M ^ 2 := one_le_pow₀ hM1 (n := 2); norm_num; nlinarith only [h1]
    exact (by ring : 16000 * Real.log (n : ℝ) = (8000 * 2) * Real.log (n : ℝ)).symm ▸
      mul_le_mul_of_nonneg_right
        (mul_le_mul hcoef_ge (by linarith only [hM3, hrt]) (by norm_num) (by positivity))
        hnlog_pos.le
  have hS1_hi : S₁ ≤ 16120 * Real.log (n : ℝ) := by
    have hrt_log : 2 * √((1 : ℝ) * Real.log ((n : ℝ) * 2)) ≤ (1 / 100 : ℝ) * Real.log (n : ℝ) := by
      have hsq : √(Real.log ((n : ℝ) * 2)) ≤ (1 / 200 : ℝ) * Real.log (n : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hlog2n_le, hlog_sq]⟩
      rw [one_mul]; linarith only [hsq]
    have hfrac : I / (minHarmonicClusterSize z * Real.log n) ≤ 1 := by
      have hm_log := mul_le_mul_of_nonneg_right hm_ge59 hnlog_pos.le
      rw [div_le_one (by positivity)]; linarith only [hlog2n_le, hrt_log, hm_log, hn_log]
    have hM3 : M ^ ((3 : ℝ) / 2) ≤ 1 + (1 / 100000 : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hM_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hrt : √M ≤ 1 + (1 / 1000000 : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hM_le]⟩
      exact (mul_le_mul hM_le hrt (by positivity) (by positivity)).trans (by norm_num)
    have hrt_hi : √(M ^ 3 + ((1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (500 : ℝ))) *
        (I / (minHarmonicClusterSize z * Real.log n))) ≤ (1001 / 1000 : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hM3_pow : M ^ 3 ≤ 1 + (1 / 100000 : ℝ) :=
        (pow_le_pow_left₀ hM_pos.le hM_le 3).trans (by norm_num)
      have hcoef : (1 - (1 / 2 : ℝ)) ^ 2 * M / (1 + (500 : ℝ)) ≤ (1 / 1000 : ℝ) := by
        norm_num; linarith only [hM_le]
      linarith only [hM3_pow, mul_le_mul hcoef hfrac (by positivity) (by norm_num)]
    have hcoef_hi :
        4 * (1 + (500 : ℝ)) * M ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (999 / 1000 : ℝ) ^ 2) ≤ 8040 := by
      have hM2 : M ^ 2 ≤ 1 + (1 / 100000 : ℝ) :=
        (pow_le_pow_left₀ hM_pos.le hM_le 2).trans (by norm_num)
      norm_num; nlinarith only [hM2]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef_hi (add_le_add hM3 hrt_hi) (by positivity) (by norm_num))
      hnlog_pos.le).trans (by nlinarith only [hnlog_pos])
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_gt.le
  have hM1_nn : 0 ≤ M - 1 := sub_nonneg.mpr hM_gt.le
  have hpar_nn : 0 ≤ 1 + 2 * (1 - (1 / 2 : ℝ)) * (1 - (999 / 1000 : ℝ)) / M *
      (3 * Real.log M + 4 * M * (M - 1) * I) := by positivity
  have hS2_hi : S₂ ≤ 1 := by
    have hM1 : M - 1 = (n : ℝ)⁻¹ := by dsimp [M]; ring
    have hlogM : Real.log M ≤ (n : ℝ)⁻¹ := hM1 ▸ Real.log_le_sub_one_of_pos hM_pos
    have hinner : I ≤ 5 * Real.log (n : ℝ) := by
      have hrt : √((1 : ℝ) * Real.log ((n : ℝ) * 2)) ≤ (1 / 10 : ℝ) * Real.log (n : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by rw [one_mul]; nlinarith only [hlog2n_le, hlog_sq]⟩
      linarith only [hrt, hlog2n_le, hn_log]
    have hlog_div : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr
      ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith only [hn_pos]))
    have hpar : 1 + 2 * (1 - (1 / 2 : ℝ)) * (1 - (999 / 1000 : ℝ)) / M *
        (3 * Real.log M + 4 * M * (M - 1) * I) ≤ 2 := by
      have hfac : 2 * (1 - (1 / 2 : ℝ)) * (1 - (999 / 1000 : ℝ)) / M ≤ 1 / 1000 := by
        norm_num; exact div_le_self (by norm_num) hM_gt.le
      have h1 : 4 * M * (M - 1) * (5 * Real.log (n : ℝ)) ≤ 40 := by
        rw [hM1, show 4 * M * (n : ℝ)⁻¹ * (5 * Real.log (n : ℝ)) =
          20 * M * (Real.log (n : ℝ) / (n : ℝ)) by ring]
        exact (mul_le_mul (by linarith only [hM_le] : 20 * M ≤ 40) hlog_div (by positivity)
          (by norm_num)).trans (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 4 * M * (M - 1))
      have h3 : Real.log M ≤ 1 := hlogM.trans (inv_le_one_of_one_le₀ (by linarith only [hn_gt10]))
      linarith only [mul_le_mul hfac (by linarith only [hmul, h1, h3] :
        3 * Real.log M + 4 * M * (M - 1) * I ≤ 43) (by positivity) (by norm_num)]
    have hcoef : M ^ 2 * (M - 1) ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (999 / 1000 : ℝ)) ^ 2) ≤
        1 / 2 := by
      have h1 : M ^ 2 ≤ 2 := (pow_le_pow_left₀ hM_pos.le hM_le 2).trans (by norm_num)
      have hn2 : (10 ^ 12 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_gt10]
      rw [show M ^ 2 * (M - 1) ^ 2 / ((1 - (1 / 2 : ℝ)) ^ 2 * (1 - (999 / 1000 : ℝ)) ^ 2) =
        4000000 * M ^ 2 / (n : ℝ) ^ 2 by rw [hM1]; norm_num; ring, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4000000), hn2]
    exact (mul_le_mul hcoef hpar hpar_nn (by norm_num)).trans (by norm_num)
  have hS2_nn : 0 ≤ S₂ := by dsimp [S₂]; positivity
  let d : ℝ := √(M * max S₁ S₂)
  have hd_low : 126 * √(Real.log (n : ℝ)) ≤ d := Real.le_sqrt_of_sq_le <| by
    calc (126 * √(Real.log (n : ℝ))) ^ 2 = 126 ^ 2 * Real.log (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hnlog_pos.le]
      _ ≤ 16000 * Real.log (n : ℝ) := by gcongr; norm_num
      _ ≤ M * S₁ := (le_mul_of_one_le_left (by positivity) hM_gt.le).trans' hS1_lo
      _ ≤ M * max S₁ S₂ := mul_le_mul_of_nonneg_left (le_max_left _ _) hM_pos.le
  have hd_high : d ≤ 127 * √(Real.log (n : ℝ)) := Real.sqrt_le_iff.mpr ⟨by positivity, by
    have hmax := max_le hS1_hi (hS2_hi.trans (by linarith only [hn_log]))
    have hsq : (127 * √(Real.log (n : ℝ))) ^ 2 = 16129 * Real.log (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hnlog_pos.le]; norm_num
    nlinarith only [hsq, mul_le_mul hM_le hmax (by positivity) (by norm_num), hn_log]⟩
  have hDelta : max S₁ S₂ ≤ centroidSepSq ![0, d • EuclideanSpace.single 0 1] Sigma := by
    have hμ_eq : (![0, d • EuclideanSpace.single 0 1] : Fin 2 → EuclideanSpace ℝ (Fin 1)) =
        fun k : Fin 2 ↦ if k.1 = 0 then 0 else
          √(M * max S₁ S₂) • EuclideanSpace.single ⟨0, zero_lt_one⟩ 1 := by
      ext k r; fin_cases k <;> rfl
    have hSigma_eq : Sigma =
        fun k : Fin 2 ↦ if k.1 = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else M • 1 := by
      ext k i j; fin_cases k <;> rfl
    rw [hμ_eq, hSigma_eq,
      centroidSepSq_two_scale_eq zero_lt_one hM_gt.le (le_max_of_le_right hS2_nn)]
  exact ⟨d, hd_low, hd_high, hm_ge, (le_max_left S₁ S₂).trans hDelta,
    (le_max_right S₁ S₂).trans hDelta⟩

private lemma signed_small_M_prob {C : ℝ} {n : ℕ} (hn_exp : Real.exp 100000 ≤ (n : ℝ))
    (hn_C : 1000000 * max C 0 ≤ (n : ℝ)) {d : ℝ}
    (hd_low : 126 * √(Real.log (n : ℝ)) ≤ d) (hd_high : d ≤ 127 * √(Real.log (n : ℝ))) :
    let z : Fin n → Fin 2 := fun i ↦ if i.1 < 3 then 0 else 1
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, d • EuclideanSpace.single 0 1]
    let M : ℝ := 1 + (n : ℝ)⁻¹
    let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![1, M • 1]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin 1)),
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P) ∧
      P.real {ω | ∀ k l' l : Fin 2, l' ≠ l → ∀ j ∈ clusterFiber z l',
        ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * ((1 : ℕ) : ℝ) -
          centerSepResidual z μ Sigma l' l ≤
          (2 / ((clusterFiber z l).card : ℝ)) *
            blockTargetVec (clusterFiber z)
              (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) 0 k l' l j} <
        1 - 10 * (2 : ℝ) ^ 2 * (n : ℝ) ^ (-(500 : ℝ)) ∧
      P.real {ω | ∀ k l' l : Fin 2, l' ≠ l → ∀ j ∈ clusterFiber z l',
        ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * ((1 : ℕ) : ℝ) -
          centerSepResidual z μ Sigma l' l ≤
          (2 / ((clusterFiber z l).card : ℝ)) *
            blockTargetVec (clusterFiber z)
              (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) 0 k l' l j} <
        1 - C * (2 : ℝ) ^ 3 * (n : ℝ) ^ (-(500 : ℝ)) := by
  intro z μ M Sigma
  have hn_log : 100000 ≤ Real.log (n : ℝ) :=
    (Real.log_exp 100000).symm.trans_le (Real.log_le_log (Real.exp_pos 100000) hn_exp)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 100000) hn_exp
  have hn_gt10 : (10 ^ 6 : ℝ) ≤ (n : ℝ) := ten_pow6_le_of_exp100000 hn_exp
  have hn6 : 6 ≤ n := by exact_mod_cast (by linarith : (6 : ℝ) ≤ n)
  have hcard1 : (clusterFiber z 1).card = n - 3 :=
    card_clusterFiber_fin_range_eq z 1 3 (n - 3) (by omega) fun i ↦ by
      simp only [z]; split_ifs <;> simp <;> omega
  obtain ⟨hindep, hZ, hpi⟩ := exists_pi_product_stdGaussian 1 n
  let Ω := Fin n → Fin 1 → ℝ
  let P : Measure Ω := Measure.pi fun _ ↦ Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin 1) := fun i ω ↦ WithLp.toLp 2 (ω i)
  change iIndepFun Z P at hindep
  change ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P at hZ
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set L : ℝ := √(Real.log (n : ℝ))
  have hL_ge : 316 ≤ L := Real.le_sqrt_of_sq_le (by linarith only [hn_log])
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hL2 : L ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (by linarith only [hn_log])
  let a : ℝ := 9 * L; let b : ℝ := 27 * L
  let S_box : Fin n → Fin 1 → Set ℝ := fun i _ ↦
    if i.1 < 3 then Set.Icc a (a + 1) else if i.1 = 3 then Set.Icc (-(b + 1)) (-b) else Set.univ
  let E₆ : Set Ω := {ω | ∀ i r, ω i r ∈ S_box i r}
  have hPE₆ : (1 / 40 : ℝ) * (n : ℝ) ^ (-487 : ℝ) ≤ P.real E₆ := by
    have hpi1 := hpi S_box
    change P.real E₆ = ∏ i : Fin n, ∏ r : Fin 1, (gaussianReal 0 1).real (S_box i r) at hpi1
    rw [hpi1]; simp_rw [Fin.prod_univ_one]
    let S4 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    have hsplit : (∏ i : Fin n, (gaussianReal 0 1).real (S_box i 0)) =
        ((gaussianReal 0 1).real (Set.Icc a (a + 1))) ^ 3 *
          (gaussianReal 0 1).real (Set.Icc (-(b + 1)) (-b)) := by
      rw [← Finset.prod_subset (Finset.subset_univ S4) (fun i _ hi ↦ by
        have hi4 : 4 ≤ i.1 := by
          by_contra! hlt
          exact hi (by simp only [S4, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
        simp [S_box, show ¬ i.1 < 3 by omega, show i.1 ≠ 3 by omega, probReal_univ])]
      rw [Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
      simp only [S_box, Nat.zero_lt_succ, Nat.one_lt_succ_succ, ↓reduceIte,
        show (2 : ℕ) < 3 by omega, show ¬(3 : ℕ) < 3 by omega]; ring
    rw [hsplit]
    have hI0 := measureReal_gaussianReal_Icc_ge (a := a) (b := a + 1) (L := a + 1)
      (by linarith) (by dsimp [a]; linarith only [hL_pos]) le_rfl
    have hI1 := measureReal_gaussianReal_Icc_ge (a := -(b + 1)) (b := -b) (L := b + 1)
      (by linarith) le_rfl (by dsimp [b]; linarith only [hL_pos])
    simp only [add_sub_cancel_left, sub_neg_eq_add, neg_add_cancel_left, one_mul] at hI0 hI1
    have hmul := mul_le_mul (pow_le_pow_left₀ (gaussianPDFReal_nonneg 0 1 _) hI0 3) hI1
      (gaussianPDFReal_nonneg 0 1 _) (by positivity)
    have hpdf_eq : (gaussianPDFReal 0 1 (a + 1)) ^ 3 * gaussianPDFReal 0 1 (b + 1) =
        (2 * Real.pi)⁻¹ ^ 2 * Real.exp (-(3 * ((a + 1) ^ 2 / 2) + (b + 1) ^ 2 / 2)) := by
      rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, mul_pow,
        show (Real.exp (-((a + 1) ^ 2 / 2))) ^ 3 =
          Real.exp (3 * (-((a + 1) ^ 2 / 2))) by rw [← Real.exp_nat_mul]; ring_nf]
      have hsqrt2 : (√(2 * Real.pi))⁻¹ ^ 3 * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ ^ 2 := by
        rw [show (√(2 * Real.pi))⁻¹ ^ 3 * (√(2 * Real.pi))⁻¹ = ((√(2 * Real.pi))⁻¹ ^ 2) ^ 2
          by ring, inv_pow, Real.sq_sqrt (by positivity)]
      rw [mul_mul_mul_comm, hsqrt2, ← Real.exp_add]; ring_nf
    have hconst_ge : (1 / 40 : ℝ) ≤ (2 * Real.pi)⁻¹ ^ 2 := by
      rw [inv_pow, one_div, inv_le_inv₀ (by norm_num) (pow_pos (mul_pos two_pos Real.pi_pos) 2)]
      nlinarith only [Real.pi_lt_d2, Real.pi_pos]
    have hexp_ge : (n : ℝ) ^ (-487 : ℝ) ≤
        Real.exp (-(3 * ((a + 1) ^ 2 / 2) + (b + 1) ^ 2 / 2)) := by
      have hL_sq : 54 * L + 2 ≤ L ^ 2 := by nlinarith only [hL_ge]
      rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]; dsimp [a, b]
      linarith only [hL_sq, hL2,
        show 3 * ((9 * L + 1) ^ 2 / 2) + (27 * L + 1) ^ 2 / 2 = 486 * L ^ 2 + 54 * L + 2 by ring]
    exact (hpdf_eq ▸ mul_le_mul hconst_ge hexp_ge (by positivity) (by positivity)).trans hmul
  let BadZbar1 : Set Ω := {ω : Ω | 1 / 10 < ‖clusterSampleMean (clusterFiber z 1) Z ω‖}
  have hPBad : P.real BadZbar1 ≤ (n : ℝ) ^ (-495 : ℝ) := by
    have hq := measureReal_norm_clusterSampleMean_gt_le hindep hZ
      (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).posSemidef
      (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).posSemidef
      (clusterFiber z 1) (by linarith only [hn_log] : (0 : ℝ) ≤ 495 * Real.log (n : ℝ))
    simp only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_one, mul_one, hcard1] at hq
    have hexp_eq : Real.exp (-(495 * Real.log (n : ℝ))) = (n : ℝ) ^ (-495 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    have hle_thresh : gaussianQuadEnvelope (495 * Real.log (n : ℝ)) *
        √(((n - 3 : ℕ) : ℝ)⁻¹) ≤ 1 / 10 := by
      have henv : gaussianQuadEnvelope (495 * Real.log (n : ℝ)) ≤ 33 * L := by
        refine (gaussianQuadEnvelope_le_one_add_sqrt_two_mul (by linarith only [hn_log])).trans ?_
        have hrt : √(2 * (495 * Real.log (n : ℝ))) ≤ 32 * L :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, hL2]; linarith only [hL2, hn_log]⟩
        linarith only [hrt, hL_ge]
      have hn3_ge : (n : ℝ) / 2 ≤ ((n - 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; linarith only [hn_gt10]
      have hrt_inv : √(((n - 3 : ℕ) : ℝ)⁻¹) ≤ 1 / (330 * L) := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        rw [div_pow, one_pow, one_div,
          inv_le_inv₀ (by linarith only [hn3_ge, hn_gt10]) (by positivity)]
        nlinarith only [hn3_ge, log_sq_le_n_div_thousand hn_log hn_pos, hL2]
      exact (mul_le_mul henv hrt_inv (by positivity) (by positivity)).trans_eq
        (by have := hL_pos.ne'; field_simp [this]; norm_num)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (hq.trans_eq hexp_eq)
    simp only [BadZbar1, Set.mem_ofPred_eq] at hω ⊢; exact hle_thresh.trans_lt hω
  let Good : Set Ω := {ω | ∀ k l' l : Fin 2, l' ≠ l → ∀ j ∈ clusterFiber z l',
    ((1 / 2 : ℝ) / covRatioOpNorm Sigma) *
        ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
      (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * ((1 : ℕ) : ℝ) -
      centerSepResidual z μ Sigma l' l ≤
    (2 / ((clusterFiber z l).card : ℝ)) *
      blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) 0 k l' l j}
  have hdisj : Disjoint Good (E₆ ∩ BadZbar1ᶜ) := by
    rw [Set.disjoint_left]; intro ω hω ⟨hE, hBad⟩
    simp only [E₆, Set.mem_ofPred_eq, S_box] at hE
    simp only [BadZbar1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hBad
    have hE0 : ∀ i : Fin 3, ω ⟨i.1, by omega⟩ 0 ∈
        Set.Icc (9 * √(Real.log (n : ℝ))) (9 * √(Real.log (n : ℝ)) + 1) := fun i ↦ by
      have hi3 : i.1 < 3 := i.isLt; simpa [hi3, L, a] using hE ⟨i.1, by omega⟩ 0
    have hEj : ω ⟨3, by omega⟩ 0 ∈
        Set.Icc (-(27 * √(Real.log (n : ℝ)) + 1)) (-(27 * √(Real.log (n : ℝ)))) := by
      simpa [L, b] using hE ⟨3, by omega⟩ 0
    have hgmm_eq : gmmSample z μ Sigma Z ω =
        gmmSample (fun i : Fin n ↦ if i.1 < 3 then (0 : Fin 2) else 1)
          ![0, d • EuclideanSpace.single 0 1] ![1, (1 + (n : ℝ)⁻¹) • 1]
          (fun i (_ : Unit) ↦ WithLp.toLp 2 (ω i)) () := by
      funext i; simp only [gmmSample_apply, Z, z, μ, Sigma, M]
    refine signed_small_M_fail_on_event hn_log hn_exp hd_low hd_high ω hE0 hEj hBad
      fun k l' l hll j hj ↦ ?_
    have hω' := hω k l' l hll j hj; rw [hgmm_eq] at hω'
    simpa only [Sigma, μ, M, z, Nat.cast_one] using hω'
  have hmeas_E₆ : MeasurableSet E₆ := by
    have hset : E₆ = Set.pi Set.univ fun i : Fin n ↦ Set.pi Set.univ fun r : Fin 1 ↦ S_box i r :=
      Set.ext fun _ ↦ ⟨fun h _ _ _ _ ↦ h _ _, fun h i r ↦ h i trivial r trivial⟩
    rw [hset]; refine MeasurableSet.univ_pi fun i ↦ MeasurableSet.univ_pi fun r ↦ ?_
    dsimp [S_box]; split_ifs <;> first | exact measurableSet_Icc | exact MeasurableSet.univ
  have hmeas_Bad : MeasurableSet BadZbar1 := (isOpen_lt continuous_const (Continuous.norm (by
    change Continuous fun ω : Ω ↦ ((clusterFiber z 1).card : ℝ)⁻¹ •
      ∑ i ∈ clusterFiber z 1, (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm (ω i)
    fun_prop))).measurableSet
  have hprob_Good : P.real Good ≤ 1 - P.real E₆ + P.real BadZbar1 := by
    have h1 : P.real Good ≤ P.real (E₆ ∩ BadZbar1ᶜ)ᶜ :=
      measureReal_mono fun ω hω hmem ↦ Set.disjoint_left.mp hdisj hω hmem
    rw [probReal_compl_eq_one_sub (hmeas_E₆.inter hmeas_Bad.compl)] at h1
    have h2 : P.real E₆ ≤ P.real (E₆ ∩ BadZbar1ᶜ) + P.real BadZbar1 :=
      (measureReal_mono fun ω hω ↦ if hb : ω ∈ BadZbar1 then Or.inr hb else Or.inl ⟨hω, hb⟩).trans
        (measureReal_union_le _ _)
    linarith only [h1, h2]
  have hn_inv8 : (n : ℝ) ^ (-495 : ℝ) ≤ (1 / 120 : ℝ) * (n : ℝ) ^ (-487 : ℝ) := by
    have h1 : (n : ℝ) ^ (-8 : ℝ) ≤ 1 / 120 := by
      rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith only [pow_le_pow_left₀ (by norm_num) hn_gt10 7, hn_gt10]
    rw [show (n : ℝ) ^ (-495 : ℝ) = (n : ℝ) ^ (-8 : ℝ) * (n : ℝ) ^ (-487 : ℝ) by
      rw [← Real.rpow_add hn_pos]; norm_num]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
  have hGood_lt : P.real Good ≤ 1 - (1 / 60 : ℝ) * (n : ℝ) ^ (-487 : ℝ) := by
    linarith only [hprob_Good, hPE₆, hPBad, hn_inv8]
  have hn_inv13 : (n : ℝ) ^ (-(500 : ℝ)) = (n : ℝ) ^ (-13 : ℝ) * (n : ℝ) ^ (-487 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hpos_r : 0 < (n : ℝ) ^ (-487 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hn13 : (n : ℝ) ^ (-13 : ℝ) ≤ 1 / 4800 := by
    rw [show (-13 : ℝ) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
      Real.rpow_natCast, inv_le_comm₀ (by positivity) (by norm_num)]
    exact (hn_gt10.trans (le_self_pow₀ (by linarith) (by omega))).trans' (by norm_num)
  have hlt1 : P.real Good < 1 - 10 * (2 : ℝ) ^ 2 * (n : ℝ) ^ (-(500 : ℝ)) := by
    have h10 : 10 * (2 : ℝ) ^ 2 * (n : ℝ) ^ (-(500 : ℝ)) < (1 / 60 : ℝ) * (n : ℝ) ^ (-487 : ℝ) := by
      rw [hn_inv13, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hn13] :
        10 * (2 : ℝ) ^ 2 * (n : ℝ) ^ (-13 : ℝ) ≤ 1 / 120) hpos_r.le).trans_lt (by linarith)
    linarith only [hGood_lt, h10]
  have hlt2 : P.real Good < 1 - C * (2 : ℝ) ^ 3 * (n : ℝ) ^ (-(500 : ℝ)) := by
    have hinv1 : (n : ℝ) ^ (-13 : ℝ) ≤ (n : ℝ)⁻¹ :=
      (Real.rpow_neg_one (n : ℝ)) ▸ Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : max C 0 * 8 * (n : ℝ)⁻¹ ≤ 8 / 1000000 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hn_pos]; linarith only [hn_C]
    have h1 := (mul_le_mul (by linarith [le_max_left C 0] : C * (2 : ℝ) ^ 3 ≤ max C 0 * 8)
      hinv1 (Real.rpow_nonneg hn_pos.le _) (by positivity)).trans h2
    have hC_tail : C * (2 : ℝ) ^ 3 * (n : ℝ) ^ (-(500 : ℝ)) <
        (1 / 60 : ℝ) * (n : ℝ) ^ (-487 : ℝ) := by
      rw [hn_inv13, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h1 hpos_r.le).trans_lt (by linarith only [hpos_r])
    linarith only [hGood_lt, hC_tail]
  exact ⟨Ω, inferInstance, P, Z, hindep, hZ, hlt1, hlt2⟩

/-- **Omitted-`hsep` counterexample for repaired signed `lem:sepa1` (`M → 1⁺`)**: for any
`C : ℝ` and `0 < ε`, there exists a 2-cluster 1D GMM (`p = 1`, `n₀ = 3`, `δ = 500`, `β = 1 / 2`,
`η = 999 / 1000`, `Σ = ![1, (1 + n⁻¹) • 1]`, `1 < M < 1 + ε`, `4 (1 + δ)^2 / δ^2 ≤ m`)
satisfying both separation displays (`MAIN.tex` lines 1220–1227) on which even the repaired
signed `lem_sepa1_repaired` event without `hsep` has probability strictly less than
`1 - 10 * K^2 * n^{-δ}` and strictly less than `1 - C * K^3 * n^{-δ}`. -/
theorem errata_lem_sepa1_no_hsep_signed_counterexample (C ε : ℝ) (hε : 0 < ε) :
    ∃ (p n K : ℕ) (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
      (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (delta beta eta : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)),
      0 < p ∧ 2 ≤ n ∧ 2 ≤ K ∧ (∀ k, (Sigma k).PosDef) ∧
      1 < covRatioOpNorm Sigma ∧ covRatioOpNorm Sigma < 1 + ε ∧
      0 < delta ∧ 0 < beta ∧ beta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      4 * (1 + delta) ^ 2 / delta ^ 2 ≤ minHarmonicClusterSize z ∧
      4 * (1 + delta) * (covRatioOpNorm Sigma) ^ 2 / ((1 - beta) ^ 2 * eta ^ 2) *
          ((covRatioOpNorm Sigma) ^ ((3 : ℝ) / 2) +
            √((covRatioOpNorm Sigma) ^ 3 +
              ((1 - beta) ^ 2 * covRatioOpNorm Sigma / (1 + delta)) *
                (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                  4 * Real.log ((n : ℝ) * K)) /
                  (minHarmonicClusterSize z * Real.log n)))) * Real.log n ≤
          centroidSepSq μ Sigma ∧
      (covRatioOpNorm Sigma) ^ 2 * (covRatioOpNorm Sigma - 1) ^ 2 /
          ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
          (1 + 2 * (1 - beta) * (1 - eta) / covRatioOpNorm Sigma *
            (3 * Real.log (covRatioOpNorm Sigma) +
              4 * covRatioOpNorm Sigma * (covRatioOpNorm Sigma - 1) *
                ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                  4 * Real.log ((n : ℝ) * K)))) ≤ centroidSepSq μ Sigma ∧
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) ∧
      P.real {ω | ∀ k l' l : Fin K, l' ≠ l → ∀ j ∈ clusterFiber z l',
        (beta / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l ≤
          (2 / ((clusterFiber z l).card : ℝ)) *
            blockTargetVec (clusterFiber z)
              (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) 0 k l' l j} <
        1 - 10 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ∧
      P.real {ω | ∀ k l' l : Fin K, l' ≠ l → ∀ j ∈ clusterFiber z l',
        (beta / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l ≤
          (2 / ((clusterFiber z l).card : ℝ)) *
            blockTargetVec (clusterFiber z)
              (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) 0 k l' l j} <
        1 - C * (K : ℝ) ^ 3 * (n : ℝ) ^ (-delta) := by
  let N := max (Nat.ceil (Real.exp 100000) + 1)
    (max (Nat.ceil ε⁻¹ + 1) (Nat.ceil (1000000 * max C 0) + 1))
  obtain ⟨n, hn_exp, hn_eps, hn_C⟩ : ∃ n : ℕ,
      Real.exp 100000 ≤ (n : ℝ) ∧ ε⁻¹ < (n : ℝ) ∧ 1000000 * max C 0 ≤ (n : ℝ) :=
    ⟨N, (Nat.le_ceil _).trans
        (by exact_mod_cast le_trans (Nat.le_add_right _ 1) (le_max_left _ _)),
      (Nat.le_ceil ε⁻¹).trans_lt
        (by exact_mod_cast Nat.lt_of_succ_le (le_trans (le_max_left _ _) (le_max_right _ _))),
      (Nat.le_ceil _).trans (by
        exact_mod_cast le_trans (Nat.le_add_right _ 1)
          (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 100000) hn_exp
  have hn_ge : 2 ≤ n := by
    exact_mod_cast (by linarith [Real.add_one_le_exp (100000 : ℝ)] : (2 : ℝ) ≤ _).trans hn_exp
  let z : Fin n → Fin 2 := fun i ↦ if i.1 < 3 then 0 else 1
  let M : ℝ := 1 + (n : ℝ)⁻¹
  have hM_gt : 1 < M := lt_add_of_pos_right 1 (inv_pos.mpr hn_pos)
  let Sigma : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![1, M • 1]
  have hM_eq : covRatioOpNorm Sigma = M := (show Sigma = fun k : Fin 2 ↦ if k.1 = 0 then
    (1 : Matrix (Fin 1) (Fin 1) ℝ) else M • 1 from funext fun k ↦ by fin_cases k <;> rfl) ▸
    covRatioOpNorm_two_scale_eq zero_lt_one le_rfl hM_gt.le
  obtain ⟨d, hd_low, hd_high, hm_ge, hS1, hS2⟩ := signed_small_M_snr hn_exp
  obtain ⟨Ω, _, P, Z, hindep, hZ, hlt1, hlt2⟩ := signed_small_M_prob hn_exp hn_C hd_low hd_high
  refine ⟨1, n, 2, z, ![0, d • EuclideanSpace.single 0 1], Sigma, 500, 1 / 2, 999 / 1000,
    Ω, inferInstance, P, Z, zero_lt_one, hn_ge, le_rfl,
    fun m ↦ by fin_cases m <;> [exact Matrix.PosDef.one; exact smul_one_posDef_ec (by linarith)],
    hM_eq.symm ▸ hM_gt, hM_eq.symm ▸ (by
      linarith only [(inv_lt_comm₀ hn_pos hε).mpr hn_eps, show M = 1 + (n : ℝ)⁻¹ from rfl]),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hm_ge,
    by simpa only [hM_eq, Nat.cast_one, Nat.cast_ofNat] using hS1,
    by simpa only [hM_eq, Nat.cast_one, Nat.cast_ofNat] using hS2, hindep, hZ, hlt1, hlt2⟩

end SignedNoHsepCounterexample

end Papers.arxiv_2209_15097

end
