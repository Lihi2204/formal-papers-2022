module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.PartialColoringStep

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Partial Coloring Algorithm Proof (`thm:partial-coloring`)

This module completes the proof of Theorem 2.2 (`thm:partial-coloring`) of `arXiv:2206.04549v1` on
top of `PartialColoringStep.lean`:

1. **Main branch (`partialColoring_main_case`)**: for $N_{\mathrm{pc}} \le n$ and $m \le n^2$,
   combines Gaussian LP stability (`pcGauss_spec`), lattice quantization invariance via
   `lpMax_rescaled_quant_ge`, width-reduced MWU LP solving (`solveProgram_prob_spec`), independent
   coordinate rounding (`prob_indepRoundSignVec_matVec_sub_gt_le`), and uniform signs on heavy
   columns (`prob_uniformSignVec_matVec_gt_le`) to achieve success probability $\ge 1/2$.
2. **All-dimension theorem (`partialColoring_spec`)**: establishes the absolute constant
   $C_{\mathrm{pc}} > 0$ for all $m, n \in \mathbb{N}$ (combining the main branch, uniform
   $\{\pm 1\}^n$ signing when $m > n^2$, and deterministic $\mathbf{1}$ when $n < N_{\mathrm{pc}}$).
3. **Operation budget and non-vacuity (`partialColoring_spec_with_ops`,
   `partialColoring_witnessMatrix_spec`)**: bundles `partialColoringOps_le` with
   `partialColoring_spec` and instantiates the theorem on a non-degenerate matrix witness.

## Main declarations

- `Papers.arxiv_2206_04549.partialColoring_spec`: Theorem 2.2 (`thm:partial-coloring`).
- `Papers.arxiv_2206_04549.partialColoring_spec_with_ops`: Theorem 2.2 paired with the
  $\tilde{O}(\mathrm{nnz}(A) + n^2)$ operation count bound.
- `Papers.arxiv_2206_04549.partialColoring_witnessMatrix_spec`: concrete non-vacuity witness
  instantiating `partialColoring_spec` on `witnessMatrix`.

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`), Section 2:
Theorem 2.2 (`thm:partial-coloring`, lines 240--251 and proof at lines 291--312).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Main Branch ($N_{\mathrm{pc}} \le n$, $m \le n^2$) -/

section MainBranch

private lemma measurableSet_l2_ball_two_sqrt (n : ℕ) :
    MeasurableSet {g : Fin n → ℝ | vecL2Norm g ≤ 2 * √(n : ℝ)} := by
  have hcont : Continuous fun g : Fin n → ℝ ↦ vecL2Norm g := by
    simp only [vecL2Norm_apply, vecL2NormSq_apply]; fun_prop
  exact (isClosed_le hcont continuous_const).measurableSet

private lemma vecL2Norm_add_le {n : ℕ} (u w : Fin n → ℝ) :
    vecL2Norm (u + w) ≤ vecL2Norm u + vecL2Norm w := by
  rw [← Real.sqrt_sq (add_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg w)), vecL2Norm_apply]
  refine Real.sqrt_le_sqrt ?_
  have hid : vecL2NormSq (u + w) = vecL2NormSq u + 2 * dotProd u w + vecL2NormSq w := by
    simp only [vecL2NormSq_apply, Pi.add_apply, dotProd_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu2 : vecL2Norm u ^ 2 = vecL2NormSq u := by
    rw [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg u)]
  have hw2 : vecL2Norm w ^ 2 = vecL2NormSq w := by
    rw [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg w)]
  have hcs := (le_abs_self (dotProd u w)).trans (abs_dotProd_le_vecL2Norm u w)
  nlinarith

private lemma vecL2Norm_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin n → ℝ) :
    vecL2Norm (c • u) = c * vecL2Norm u := by
  rw [vecL2Norm_apply, vecL2Norm_apply, vecL2NormSq_apply, vecL2NormSq_apply]
  have hsum : ∑ j : Fin n, ((c • u) j) ^ 2 = c ^ 2 * ∑ j : Fin n, u j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma quantizedStep_success_prob {m n : ℕ} (hn : partialColoringThreshold ≤ n)
    (hm : m ≤ n ^ 2) {A' : Matrix (Fin m) (Fin n) ℝ} (hA' : maxEntryNorm A' ≤ 1)
    {C_pc : ℝ} (hC_pc_eta : 4 / pcEta ≤ C_pc) (hC_pc_cgp : 12 * pcCgp + 16 ≤ C_pc)
    (hC_pos : 0 < C_pc) (hH_card : ((heavyCols A'
      (max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ)))).card : ℝ) ≤
      (n : ℝ) / Real.log (n : ℝ))
    {g : Fin n → ℝ} {C_Alg : ℝ}
    (hg_l2 : vecL2Norm g ≤ 2 * √(n : ℝ)) (hC_mem : C_Alg ∈ Set.Icc pcCgp (2 * pcCgp))
    (hg_gp : ∀ x ∈ Discrepancy.spencerBody
        (lightZeroPadMatrix A' (max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ)))) C_Alg,
      dotProd g x / √(n : ℝ) ≥
        lpMax (lightZeroPadMatrix A'
          (max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ)))) C_Alg g / √(n : ℝ) -
        (1 / Real.log (n : ℝ)) * pcEta * √(n : ℝ) →
      ((Finset.univ.filter fun j : Fin n ↦ 1 - 1 / Real.log (n : ℝ) ≤ |x j|).card : ℝ) ≥
        pcEta * (n : ℝ)) :
    (92 / 100 : ℝ) ≤
      (quantizedStepAlg (partialColoringThreshold_spec.1.trans hn) A'
        (quantizeVec g) (quantizeScale n C_Alg)).prob
        (fun v ↦ (∀ j, |v j| ≤ 1) ∧
          (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
          vecLinfNorm (matVec A' v) ≤
            C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) := by
  classical
  have ht_spec := partialColoringThreshold_spec
  obtain ⟨_, h16_tail, _, hlog100, hcgp_hi, heta_hi, hlogsq_tail⟩ := ht_spec.2.2.2 n hn
  have hn_ge100 : 100 ≤ n := ht_spec.1.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
  have hlog_mn_ge : (1 / 2 : ℝ) < Real.log ((m : ℝ) / (n : ℝ) + 2) := by
    have h12 : (1 / 2 : ℝ) < Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith only [Real.exp_pos (1 / 2 : ℝ), hsq]
      exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr this
    exact h12.trans_le (Real.log_le_log zero_lt_two
      (by linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]))
  let T_heavy : ℝ := max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ))
  let H : Finset (Fin n) := heavyCols A' T_heavy
  let A_light : Matrix (Fin m) (Fin n) ℝ := lightZeroPadMatrix A' T_heavy
  let A_heavy : Matrix (Fin m) (Fin n) ℝ := heavyZeroPadMatrix A' T_heavy
  have hA_light_norm : maxEntryNorm A_light ≤ 1 :=
    (maxEntryNorm_lightZeroPad_le A' T_heavy).trans hA'
  let eps : ℝ := 1 / Real.log (n : ℝ)
  rw [quantizedStepAlg_def]
  set g_q := dequantizeVec (quantizeVec g)
  set C_q := dequantizeScale n (quantizeScale n C_Alg)
  set g_s := (1 - 1 / (4 * (n : ℝ) ^ 2)) • g_q
  set k_sp := Nat.floor T_heavy
  have hC1 : 1 ≤ C_Alg := pcCgp_ge_one.trans hC_mem.1
  have hC_hi : C_Alg ≤ 2 * pcCgp := hC_mem.2
  have hCq_1 : 1 ≤ C_q := pcCgp_ge_one.trans (le_max_left _ _)
  have hCq_le : C_q ≤ C_Alg := by
    have hS_pos : 0 < partialGridScale n := partialGridScale_pos (by omega)
    have hfl : (quantizeScale n C_Alg : ℝ) / partialGridScale n ≤ C_Alg := by
      rw [quantizeScale_apply, div_le_iff₀ hS_pos]; exact Int.floor_le _
    exact max_le hC_mem.1 hfl
  have hCq_2 : C_q ≤ √(Real.log (n : ℝ)) / 3 := (hCq_le.trans hC_hi).trans hcgp_hi
  have hCq_lb : C_Alg - 1 / partialGridScale n ≤ C_q := by
    have hS_pos : 0 < partialGridScale n := partialGridScale_pos (by omega)
    have hfl : C_Alg * partialGridScale n - 1 < (quantizeScale n C_Alg : ℝ) := by
      rw [quantizeScale_apply]; linarith [Int.lt_floor_add_one (C_Alg * partialGridScale n)]
    have hdiv : C_Alg - 1 / partialGridScale n ≤
        (quantizeScale n C_Alg : ℝ) / partialGridScale n := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hS_pos]; linarith only [hfl]
    exact hdiv.trans (le_max_right _ _)
  have hgq_diff : vecL2Norm (fun j ↦ g j - g_q j) ≤ 1 / (16 * (n : ℝ) ^ 3 * √(n : ℝ)) :=
    dequantizeVec_dist_le (by omega) g
  have hgq_l2 : vecL2Norm g_q ≤ 2 * √(n : ℝ) + 1 / (16 * (n : ℝ) ^ 3 * √(n : ℝ)) := by
    have htri : vecL2Norm g_q ≤ vecL2Norm g + vecL2Norm (fun j ↦ g j - g_q j) := by
      have h_eq1 : g_q = g + fun j ↦ g_q j - g j := by ext j; dsimp; ring
      have h_eq2 : vecL2Norm (fun j ↦ g_q j - g j) = vecL2Norm (fun j ↦ g j - g_q j) := by
        simp only [vecL2Norm_apply, vecL2NormSq_apply]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      conv_lhs => rw [h_eq1]
      rw [← h_eq2]
      exact vecL2Norm_add_le g (fun j ↦ g_q j - g j)
    linarith only [hg_l2, hgq_diff, htri]
  have hgs_l2 : vecL2Norm g_s ≤ 2 * √(n : ℝ) := by
    have hn_ge100_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge100
    have hc0 : 0 ≤ 1 - 1 / (4 * (n : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hn_ge100_r]
      rw [sub_nonneg, div_le_one (by positivity)]; exact this
    have hsm : vecL2Norm g_s = (1 - 1 / (4 * (n : ℝ) ^ 2)) * vecL2Norm g_q :=
      vecL2Norm_smul_of_nonneg hc0 g_q
    rw [hsm]
    have hsq_ge1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hn_ge100_r])
    have hstep1 : 1 / (16 * (n : ℝ) ^ 3 * √(n : ℝ)) ≤ √(n : ℝ) / (2 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq_ge_one : 1 ≤ √(n : ℝ) * √(n : ℝ) := by nlinarith only [hsq_ge1]
      have hn3_pos : 0 < 16 * (n : ℝ) ^ 3 := by positivity
      calc 1 * (2 * (n : ℝ) ^ 2) = 2 * (n : ℝ) ^ 2 := by ring
        _ ≤ 16 * (n : ℝ) ^ 3 * 1 := by nlinarith only [hn_ge100_r]
        _ ≤ 16 * (n : ℝ) ^ 3 * (√(n : ℝ) * √(n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq_ge_one hn3_pos.le
        _ = √(n : ℝ) * (16 * (n : ℝ) ^ 3 * √(n : ℝ)) := by ring
    have h1 : (1 - 1 / (4 * (n : ℝ) ^ 2)) * (2 * √(n : ℝ) + 1 / (16 * (n : ℝ) ^ 3 * √(n : ℝ))) ≤
        2 * √(n : ℝ) := by
      calc (1 - 1 / (4 * (n : ℝ) ^ 2)) * (2 * √(n : ℝ) + 1 / (16 * (n : ℝ) ^ 3 * √(n : ℝ)))
          ≤ (1 - 1 / (4 * (n : ℝ) ^ 2)) * (2 * √(n : ℝ) + √(n : ℝ) / (2 * (n : ℝ) ^ 2)) := by
            gcongr
        _ = 2 * √(n : ℝ) - √(n : ℝ) / (8 * (n : ℝ) ^ 4) := by field_simp; ring
        _ ≤ 2 * √(n : ℝ) := sub_le_self _ (by positivity)
    exact (mul_le_mul_of_nonneg_left hgq_l2 hc0).trans h1
  have hgs_diff : vecL2Norm (fun j ↦ g j - g_s j) ≤ 1 / (2 * (n : ℝ)) := by
    have htri : vecL2Norm (fun j ↦ g j - g_s j) ≤
        vecL2Norm (fun j ↦ g j - g_q j) + vecL2Norm (fun j ↦ (1 / (4 * (n : ℝ) ^ 2)) * g_q j) := by
      have h_eq : (fun j ↦ g j - g_s j) =
          (fun j ↦ g j - g_q j) + (fun j ↦ (1 / (4 * (n : ℝ) ^ 2)) * g_q j) := by
        ext j; dsimp [g_s]; ring
      rw [h_eq]
      exact vecL2Norm_add_le _ _
    have hsm2 : vecL2Norm (fun j ↦ (1 / (4 * (n : ℝ) ^ 2)) * g_q j) =
        (1 / (4 * (n : ℝ) ^ 2)) * vecL2Norm g_q :=
      vecL2Norm_smul_of_nonneg (by positivity) g_q
    have hn_ge100_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge100
    have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hn_ge100_r])
    have hq_ub : vecL2Norm g_q ≤ 3 * √(n : ℝ) := by
      have h1 : 1 / (16 * (n : ℝ) ^ 3 * √(n : ℝ)) ≤ √(n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hsq_sq : 1 ≤ √(n : ℝ) * √(n : ℝ) := by nlinarith only [hsq1]
        have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hn_ge100_r])
        have hn3_ge : (1 : ℝ) ≤ 16 * (n : ℝ) ^ 3 := by linarith only [hn3]
        nlinarith only [hsq_sq, hn3_ge]
      linarith only [hgq_l2, h1]
    have hpart1 : vecL2Norm (fun j ↦ g j - g_q j) ≤ 1 / (4 * (n : ℝ)) := by
      refine hgq_diff.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn2_ge : (1 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hn_ge100_r]
      have hprod1 : (1 : ℝ) ≤ 4 * (n : ℝ) ^ 2 * √(n : ℝ) := by
        simpa only [one_mul] using mul_le_mul hn2_ge hsq1 zero_le_one (by positivity)
      calc 1 * (4 * (n : ℝ)) = 4 * (n : ℝ) * 1 := by ring
        _ ≤ (4 * (n : ℝ)) * (4 * (n : ℝ) ^ 2 * √(n : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = 1 * (16 * (n : ℝ) ^ 3 * √(n : ℝ)) := by ring
    have hpart2 : (1 / (4 * (n : ℝ) ^ 2)) * vecL2Norm g_q ≤ 1 / (4 * (n : ℝ)) := by
      calc (1 / (4 * (n : ℝ) ^ 2)) * vecL2Norm g_q
          ≤ (1 / (4 * (n : ℝ) ^ 2)) * (3 * √(n : ℝ)) :=
              mul_le_mul_of_nonneg_left hq_ub (by positivity)
        _ ≤ 1 / (4 * (n : ℝ)) := by
            rw [mul_comm, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq_le : 3 * √(n : ℝ) ≤ (n : ℝ) := by
              have hsq : (3 * √(n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hn_pos.le]; nlinarith only [hn_ge100_r]
              have hle := Real.sqrt_le_sqrt hsq
              rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hn_pos.le] at hle
            nlinarith only [hn_ge100_r, hsq_le]
    have hadd_inv : (1 : ℝ) / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by ring
    linarith only [htri, hsm2, hpart1, hpart2, hadd_inv]
  have hsolve := solveProgram_prob_spec hm hn_ge100 hA_light_norm (zero_lt_one.trans_le hCq_1)
    hCq_2 hgs_l2 k_sp
  let T_round_fn : (Fin n → ℝ) → Finset (Fin n) := fun v₂' ↦
    Finset.univ.filter fun j : Fin n ↦ j ∉ H ∧ 1 - 2 * eps ≤ |v₂' j|
  let P_sol : (Fin n → ℝ) → Prop := fun v₂' ↦
    (∀ j, |v₂' j| ≤ 1) ∧
    vecLinfNorm (matVec A_light v₂') ≤ 2 * pcCgp * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ∧
    (pcEta / 2) * (n : ℝ) ≤ ((T_round_fn v₂').card : ℝ)
  have hP_sol_ge : 1 - (1 / 100 : ℝ) ≤
      (solveProgram hn_ge100 A_light C_q g_s k_sp).prob P_sol := by
    refine (by linarith only : 1 - (1 / 100 : ℝ) ≤ 99 / 100).trans (hsolve.trans
      (RandAlg.prob_mono _ fun v₂' ⟨hv_body, hv_opt⟩ ↦ ?_))
    have hv_box : ∀ j, |v₂' j| ≤ 1 := ((Discrepancy.mem_spencerBody_iff _ _ _).mp hv_body).1
    have hv_vec : vecLinfNorm (matVec A_light v₂') ≤
        2 * pcCgp * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
      have hbody2 : v₂' ∈ Discrepancy.spencerBody A_light (2 * pcCgp) :=
        Discrepancy.spencerBody_mono A_light (hCq_le.trans hC_hi) hv_body
      have hdisc := ((Discrepancy.mem_spencerBody_iff _ _ _).mp hbody2).2
      rw [vecLinfNorm_le_iff _ (mul_nonneg (mul_nonneg zero_le_two pcCgp_pos.le)
        (Real.sqrt_nonneg _))]
      intro i
      exact (hdisc i).trans_eq (Discrepancy.spencerThreshold_apply m n (2 * pcCgp))
    have hv_body_Alg : v₂' ∈ Discrepancy.spencerBody A_light C_Alg :=
      Discrepancy.spencerBody_mono A_light hCq_le hv_body
    have hlp_rescaled := lpMax_rescaled_quant_ge hn_ge100 A_light hC1 hC_hi hCq_lb hCq_le g g_s
      hg_l2 hgs_diff
    have hv_l2 : vecL2Norm v₂' ≤ √(n : ℝ) := vecL2Norm_le_sqrt_spencerBody hv_body
    have hdot_diff : |dotProd (fun j ↦ g j - g_s j) v₂'| ≤ 1 / (2 * √(n : ℝ)) := by
      have h_eq : (1 / (2 * (n : ℝ))) * √(n : ℝ) = 1 / (2 * √(n : ℝ)) := by
        have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
        nlinarith only [hsq]
      calc |dotProd (fun j ↦ g j - g_s j) v₂'|
          ≤ vecL2Norm (fun j ↦ g j - g_s j) * vecL2Norm v₂' := abs_dotProd_le_vecL2Norm _ _
        _ ≤ (1 / (2 * (n : ℝ))) * √(n : ℝ) :=
            mul_le_mul hgs_diff hv_l2 (vecL2Norm_nonneg _) (by positivity)
        _ = 1 / (2 * √(n : ℝ)) := h_eq
    have hdot_eq : dotProd g v₂' = dotProd g_s v₂' + dotProd (fun j ↦ g j - g_s j) v₂' := by
      rw [dotProd_apply, dotProd_apply, dotProd_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hinv2n : 1 / (2 * (n : ℝ)) ≤ √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
        have hlog_le : Real.log (n : ℝ) ≤ √(n : ℝ) := by linarith only [hlogsq_tail, hlog_pos]
        calc (Real.log (n : ℝ)) ^ 2 ≤ (√(n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_pos.le hlog_le 2
          _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge1
      calc 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
            one_div_le_one_div_of_le hn_pos (by linarith only [hn_pos])
        _ ≤ 1 / (Real.log (n : ℝ)) ^ 2 := one_div_le_one_div_of_le (by positivity) h1
        _ ≤ √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hsq1 (by positivity)
    have hdot_div_diff : |dotProd (fun j ↦ g j - g_s j) v₂'| / √(n : ℝ) ≤
        √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      calc |dotProd (fun j ↦ g j - g_s j) v₂'| / √(n : ℝ)
          ≤ (1 / (2 * √(n : ℝ))) / √(n : ℝ) := div_le_div_of_nonneg_right hdot_diff hsq_pos.le
        _ = 1 / (2 * (n : ℝ)) := by rw [div_div, mul_assoc, Real.mul_self_sqrt hn_pos.le]
        _ ≤ √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := hinv2n
    have hdot_div_ge : dotProd g v₂' / √(n : ℝ) ≥
        lpMax A_light C_Alg g / √(n : ℝ) - (3 / (Real.log (n : ℝ)) ^ 2) * √(n : ℝ) := by
      have h1 : -(√(n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
          dotProd (fun j ↦ g j - g_s j) v₂' / √(n : ℝ) := by
        have habs : |dotProd (fun j ↦ g j - g_s j) v₂' / √(n : ℝ)| ≤
            √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
          rwa [abs_div, abs_of_pos hsq_pos]
        exact (abs_le.mp habs).1
      rw [hdot_eq, add_div]
      linarith only [hv_opt, hlp_rescaled, h1, show (3 / (Real.log (n : ℝ)) ^ 2) * √(n : ℝ) =
        2 / (Real.log (n : ℝ)) ^ 2 * √(n : ℝ) + √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
    have h3_le : 3 / (Real.log (n : ℝ)) ^ 2 ≤ eps * pcEta := by
      have hheta : 1 / Real.log (n : ℝ) ≤ pcEta / 8 := heta_hi.trans (min_le_right _ _)
      have hmul : (3 : ℝ) / (Real.log (n : ℝ)) ^ 2 = (3 / Real.log (n : ℝ)) * eps := by
        dsimp [eps]; ring
      have h38 : 3 / Real.log (n : ℝ) ≤ 3 * (pcEta / 8) := by
        rw [show (3 : ℝ) / Real.log (n : ℝ) = 3 * (1 / Real.log (n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hheta (by norm_num)
      have hle_eta : 3 / Real.log (n : ℝ) ≤ pcEta := by linarith only [h38, pcEta_pos]
      have heps_nn : 0 ≤ eps := by dsimp [eps]; positivity
      rw [hmul, mul_comm eps pcEta]
      exact mul_le_mul_of_nonneg_right hle_eta heps_nn
    have hopt_gp : dotProd g v₂' / √(n : ℝ) ≥
        lpMax A_light C_Alg g / √(n : ℝ) - eps * pcEta * √(n : ℝ) := by
      have hmul : (3 / (Real.log (n : ℝ)) ^ 2) * √(n : ℝ) ≤ eps * pcEta * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right h3_le hsq_pos.le
      linarith only [hdot_div_ge, hmul]
    have hbig_gp := hg_gp v₂' hv_body_Alg hopt_gp
    have hsub_card : ((Finset.univ.filter fun j : Fin n ↦ 1 - eps ≤ |v₂' j|).card : ℝ) ≤
        ((T_round_fn v₂').card : ℝ) + (H.card : ℝ) := by
      have hsubset : Finset.univ.filter (fun j : Fin n ↦ 1 - eps ≤ |v₂' j|) ⊆
          T_round_fn v₂' ∪ H := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_union]
        by_cases hjH : j ∈ H
        · exact Or.inr hjH
        · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjH, ?_⟩)
          have heps_nn : 0 ≤ eps := by dsimp [eps]; positivity
          linarith only [hj.2, heps_nn]
      exact_mod_cast (Finset.card_le_card hsubset).trans (Finset.card_union_le (T_round_fn v₂') H)
    have hH_le : (H.card : ℝ) ≤ (pcEta / 2) * (n : ℝ) := by
      have h1 : eps ≤ pcEta / 8 := heta_hi.trans (min_le_right _ _)
      have hH1 : (H.card : ℝ) ≤ eps * (n : ℝ) := by
        change (H.card : ℝ) ≤ (1 / Real.log (n : ℝ)) * (n : ℝ)
        exact hH_card.trans_eq (by ring)
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
      have h2 : eps * (n : ℝ) ≤ (pcEta / 8) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hn_nn
      linarith only [hH1, h2, mul_nonneg pcEta_pos.le hn_nn]
    refine ⟨hv_box, hv_vec, ?_⟩
    linarith only [hbig_gp, hsub_card, hH_le]
  let P_tgt : (Fin n → ℝ) → Prop := fun v ↦ (∀ j, |v j| ≤ 1) ∧
    (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
    vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))
  have hbind1 := RandAlg.prob_bind_ge_one_sub (solveProgram hn_ge100 A_light C_q g_s k_sp)
    (roundCombineAlg A' T_heavy) P_sol P_tgt
    (ε₁ := 1 / 100) (ε₂ := 2 / 100) (by norm_num) (by norm_num) hP_sol_ge ?_
  · refine le_trans (by norm_num) hbind1
  · intro v₂' ⟨hv_box, hv_vec, hv_card⟩
    rw [roundCombineAlg_def]
    let T_r := Finset.univ.filter fun j : Fin n ↦ j ∉ H ∧ 1 - 2 * eps ≤ |v₂' j|
    let P_vl : (Fin n → ℝ) → Prop := fun v_l ↦
      (∀ j, |v_l j| ≤ 1) ∧
      (∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1) ∧
      vecLinfNorm (matVec A_light v_l) ≤
        (2 * pcCgp + 16) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))
    have heps_le18 : eps ≤ 1 / 8 := heta_hi.trans (min_le_left _ _)
    have hδ0 : 0 ≤ 2 * eps := by dsimp [eps]; positivity
    have hδ1 : 2 * eps ≤ 1 := by linarith only [heps_le18]
    let t_l : ℝ := 16 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))
    have htl_nn : 0 ≤ t_l := by positivity
    have hbern_pos : 0 < 2 * (n : ℝ) * (2 * eps) + 2 * t_l / 3 := by positivity
    have hbern := prob_indepRoundSignVec_matVec_sub_gt_le v₂' hv_box T_r hδ0 hδ1
      (fun j hj ↦ (Finset.mem_filter.mp hj).2.2) A_light
      (fun i j ↦ (abs_apply_le_maxEntryNorm A_light i j).trans hA_light_norm)
      htl_nn hbern_pos
    have hbern_tail : 2 * (m : ℝ) *
        Real.exp (-t_l ^ 2 / (2 * (2 * (n : ℝ) * (2 * eps) + 2 * t_l / 3))) ≤ 1 / 100 := by
      have hm_le_r : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
      have htl_sq : t_l ^ 2 = 256 * ((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
        dsimp [t_l]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      have htl_sq_ge : 128 * (n : ℝ) ≤ t_l ^ 2 := by
        rw [htl_sq]
        have h1 : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2) := by
          nlinarith only [hn_pos, hlog_mn_ge]
        linarith only [h1]
      have htl_ge_4 : 8 * √(n : ℝ) ≤ t_l := by
        dsimp [t_l]
        have hsq12 : (1 / 2 : ℝ) ≤ √(Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by linarith only [hlog_mn_ge])
        rw [Real.sqrt_mul (Nat.cast_nonneg n)]
        have hmul := mul_le_mul_of_nonneg_left hsq12 (Real.sqrt_nonneg (n : ℝ))
        linarith only [hmul]
      have hterm1 : 2 * (2 * (n : ℝ) * (2 * eps)) = 8 * (n : ℝ) / Real.log (n : ℝ) := by
        dsimp [eps]; ring
      have hterm2 : 2 * (2 * t_l / 3) = (4 / 3 : ℝ) * t_l := by ring
      have hnum_ge : 8 * Real.log (n : ℝ) * (2 * (2 * (n : ℝ) * (2 * eps) + 2 * t_l / 3)) ≤
          t_l ^ 2 := by
        have h1 : 8 * Real.log (n : ℝ) * (8 * (n : ℝ) / Real.log (n : ℝ)) = 64 * (n : ℝ) := by
          field_simp [hlog_pos.ne']; norm_num
        have h2 : 8 * Real.log (n : ℝ) * ((4 / 3 : ℝ) * t_l) ≤ (1 / 2 : ℝ) * t_l ^ 2 := by
          have hlt_tl : (32 / 3 : ℝ) * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * t_l := by
            have h14 : (32 / 3 : ℝ) * Real.log (n : ℝ) ≤ 4 * √(n : ℝ) := by
              linarith only [hlogsq_tail, Real.sqrt_nonneg (n : ℝ)]
            linarith only [h14, htl_ge_4]
          have hmul := mul_le_mul_of_nonneg_right hlt_tl htl_nn
          have hid : (32 / 3 : ℝ) * Real.log (n : ℝ) * t_l =
              8 * Real.log (n : ℝ) * ((4 / 3 : ℝ) * t_l) := by ring
          have hid2 : (1 / 2 : ℝ) * t_l * t_l = (1 / 2 : ℝ) * t_l ^ 2 := by ring
          linarith only [hmul, hid, hid2]
        have h_half1 : 64 * (n : ℝ) ≤ (1 / 2 : ℝ) * t_l ^ 2 := by linarith only [htl_sq_ge]
        calc 8 * Real.log (n : ℝ) * (2 * (2 * (n : ℝ) * (2 * eps) + 2 * t_l / 3))
            = 8 * Real.log (n : ℝ) * (8 * (n : ℝ) / Real.log (n : ℝ)) +
                8 * Real.log (n : ℝ) * ((4 / 3 : ℝ) * t_l) := by
              rw [mul_add, ← hterm1, ← hterm2]; ring
          _ = 64 * (n : ℝ) + 8 * Real.log (n : ℝ) * ((4 / 3 : ℝ) * t_l) := by rw [h1]
          _ ≤ (1 / 2 : ℝ) * t_l ^ 2 + (1 / 2 : ℝ) * t_l ^ 2 := add_le_add h_half1 h2
          _ = t_l ^ 2 := by ring
      have hexp_le : Real.exp (-t_l ^ 2 / (2 * (2 * (n : ℝ) * (2 * eps) + 2 * t_l / 3))) ≤
          Real.exp (-(16 : ℝ) * Real.log (n : ℝ) / 2) := by
        refine Real.exp_le_exp.mpr ?_
        rw [show -t_l ^ 2 / (2 * (2 * (n : ℝ) * (2 * eps) + 2 * t_l / 3)) =
            -(t_l ^ 2 / (2 * (2 * (n : ℝ) * (2 * eps) + 2 * t_l / 3))) by ring,
          show -(16 : ℝ) * Real.log (n : ℝ) / 2 = -(16 * Real.log (n : ℝ) / 2) by ring,
          neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hnum_ge]
      calc 2 * (m : ℝ) * Real.exp (-t_l ^ 2 / (2 * (2 * (n : ℝ) * (2 * eps) + 2 * t_l / 3)))
          ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-(16 : ℝ) * Real.log (n : ℝ) / 2) :=
            mul_le_mul (by linarith only [hm_le_r]) hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ 1 / 100 := h16_tail
    have hP_vl_ge : 1 - (1 / 100 : ℝ) ≤ (RandAlg.indepRoundSignVec v₂' T_r).prob P_vl := by
      have hbad : (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦ ¬ P_vl v_l) ≤ 1 / 100 := by
        have hsub : (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦ ¬ P_vl v_l) ≤
            (RandAlg.indepRoundSignVec v₂' T_r).prob
              (fun v_l ↦ ¬ ((∀ j, |v_l j| ≤ 1) ∧ (∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1))) +
            (RandAlg.indepRoundSignVec v₂' T_r).prob
              (fun v_l ↦ ∃ i : Fin m, t_l ≤ |matVec A_light v_l i - matVec A_light v₂' i|) := by
          calc (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦ ¬ P_vl v_l)
              ≤ (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦
                  ¬ ((∀ j, |v_l j| ≤ 1) ∧ (∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1)) ∨
                  ∃ i : Fin m, t_l ≤ |matVec A_light v_l i - matVec A_light v₂' i|) := by
                refine (RandAlg.indepRoundSignVec v₂' T_r).prob_mono fun v_l hv ↦ ?_
                by_contra hnot
                push Not at hnot
                apply hv
                refine ⟨hnot.1.1, hnot.1.2, ?_⟩
                have hrad_vl : 0 ≤ (2 * pcCgp + 16) *
                    √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
                  mul_nonneg (by linarith only [pcCgp_pos]) (Real.sqrt_nonneg _)
                rw [vecLinfNorm_le_iff _ hrad_vl]
                intro i
                have hlt := hnot.2 i
                have hsub_abs : |matVec A_light v_l i| ≤
                    |matVec A_light v₂' i| + |matVec A_light v_l i - matVec A_light v₂' i| := by
                  calc |matVec A_light v_l i|
                      = |matVec A_light v₂' i + (matVec A_light v_l i - matVec A_light v₂' i)| := by
                        ring_nf
                    _ ≤ _ := abs_add_le _ _
                have h2c : |matVec A_light v₂' i| ≤
                    2 * pcCgp * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
                  (abs_apply_le_vecLinfNorm (matVec A_light v₂') i).trans hv_vec
                have hsum : (2 * pcCgp + 16) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) =
                    2 * pcCgp * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) + t_l := by
                  dsimp [t_l]; ring
                linarith only [hlt, hsub_abs, h2c, hsum]
            _ ≤ _ + _ := (RandAlg.indepRoundSignVec v₂' T_r).prob_union_le _ _
        have hprob1 : (RandAlg.indepRoundSignVec v₂' T_r).prob
            (fun v_l ↦ (∀ j, |v_l j| ≤ 1) ∧ (∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1)) = 1 := by
          refine le_antisymm ((RandAlg.indepRoundSignVec v₂' T_r).prob_le_one _) ?_
          have h1 := RandAlg.prob_indepRoundSignVec_spec v₂' T_r
          have h2 := RandAlg.prob_indepRoundSignVec_abs_le_one v₂' hv_box T_r
          have hun : (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦
              ¬ ((∀ j, |v_l j| ≤ 1) ∧ (∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1))) = 0 := by
            have hle : (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦
                ¬ ((∀ j, |v_l j| ≤ 1) ∧ (∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1))) ≤
                (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦ ¬ ∀ j, |v_l j| ≤ 1) +
                (RandAlg.indepRoundSignVec v₂' T_r).prob
                  (fun v_l ↦ ¬ ((∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1) ∧
                    (∀ j ∉ T_r, v_l j = v₂' j))) := by
              calc _ ≤ (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦
                    (¬ ∀ j, |v_l j| ≤ 1) ∨
                    ¬ ((∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1) ∧ (∀ j ∉ T_r, v_l j = v₂' j))) :=
                  (RandAlg.indepRoundSignVec v₂' T_r).prob_mono fun _ h ↦ by tauto
                _ ≤ _ + _ := (RandAlg.indepRoundSignVec v₂' T_r).prob_union_le _ _
            have hnot_box :
                (RandAlg.indepRoundSignVec v₂' T_r).prob (fun v_l ↦ ¬ ∀ j, |v_l j| ≤ 1) = 0 := by
              rw [RandAlg.prob_compl, h2, sub_self]
            have hnot_tr : (RandAlg.indepRoundSignVec v₂' T_r).prob
                (fun v_l ↦ ¬ ((∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1) ∧
                  (∀ j ∉ T_r, v_l j = v₂' j))) = 0 := by
              rw [RandAlg.prob_compl, h1, sub_self]
            rw [hnot_box, hnot_tr, add_zero] at hle
            exact le_antisymm hle ((RandAlg.indepRoundSignVec v₂' T_r).prob_nonneg _)
          rw [RandAlg.prob_compl] at hun
          linarith only [hun]
        have hprob_neg1 : (RandAlg.indepRoundSignVec v₂' T_r).prob
            (fun v_l ↦ ¬ ((∀ j, |v_l j| ≤ 1) ∧ (∀ j ∈ T_r, v_l j = 1 ∨ v_l j = -1))) = 0 := by
          rw [RandAlg.prob_compl, hprob1, sub_self]
        rw [hprob_neg1, zero_add] at hsub
        exact hsub.trans (hbern.trans hbern_tail)
      rw [RandAlg.prob_compl] at hbad
      linarith only [hbad]
    refine (by norm_num : (1 - (2 / 100 : ℝ)) ≤ 1 - (1 / 100 + 1 / 100)).trans
      (RandAlg.prob_bind_ge_one_sub (RandAlg.indepRoundSignVec v₂' T_r)
        (fun v_l ↦ (RandAlg.uniformSignVec n).map
          (fun v_h j ↦ if j ∈ H then v_h j else v_l j) (2 * n))
        P_vl
        (fun v ↦ (∀ j, |v j| ≤ 1) ∧
          (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
          vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))
        (ε₁ := 1 / 100) (ε₂ := 1 / 100) (by norm_num) (by norm_num) hP_vl_ge ?_)
    intro v_l ⟨hvl_box, hvl_Tr, hvl_norm⟩
    rw [RandAlg.prob_map]
    let t_h : ℝ := 4 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))
    have hth_nn : 0 ≤ t_h := by positivity
    have hhoeff_tail : 2 * (m : ℝ) *
        Real.exp (-t_h ^ 2 / (2 * ((n : ℝ) / Real.log (n : ℝ)))) ≤ 1 / 100 := by
      have hm_le_r : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
      have hth_sq : t_h ^ 2 = 16 * ((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
        dsimp [t_h]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      have hden_pos : 0 < 2 * ((n : ℝ) / Real.log (n : ℝ)) := by positivity
      have hexp_arg : -t_h ^ 2 / (2 * ((n : ℝ) / Real.log (n : ℝ))) ≤
          -(4 * Real.log (n : ℝ)) := by
        rw [show -t_h ^ 2 / (2 * ((n : ℝ) / Real.log (n : ℝ))) =
            -(t_h ^ 2 / (2 * ((n : ℝ) / Real.log (n : ℝ)))) by ring,
          neg_le_neg_iff, le_div_iff₀ hden_pos]
        have h1 : 4 * Real.log (n : ℝ) * (2 * ((n : ℝ) / Real.log (n : ℝ))) = 8 * (n : ℝ) := by
          field_simp [hlog_pos.ne']; norm_num
        have h2 : 8 * (n : ℝ) ≤ t_h ^ 2 := by rw [hth_sq]; nlinarith only [hn_pos, hlog_mn_ge]
        linarith only [h1, h2]
      have hn4_eq : Real.exp (-(4 * Real.log (n : ℝ))) = ((n : ℝ) ^ 4)⁻¹ := by
        rw [show -(4 * Real.log (n : ℝ)) = Real.log (n : ℝ) * (-(4 : ℕ)) by norm_num; ring,
          ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
      have hn_ge100_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge100
      have htail4 : 2 * (n : ℝ) ^ 2 * Real.exp (-(4 * Real.log (n : ℝ))) ≤ 1 / 100 := by
        rw [hn4_eq]
        have h4 : (n : ℝ) ^ 2 * ((n : ℝ) ^ 4)⁻¹ = ((n : ℝ) ^ 2)⁻¹ := by
          rw [show (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]; field_simp [hn_pos.ne']
        rw [mul_assoc, h4, mul_inv_le_iff₀ (by positivity)]
        nlinarith only [hn_ge100_r]
      calc 2 * (m : ℝ) * Real.exp (-t_h ^ 2 / (2 * ((n : ℝ) / Real.log (n : ℝ))))
          ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-(4 * Real.log (n : ℝ))) :=
            mul_le_mul (by linarith only [hm_le_r]) (Real.exp_le_exp.mpr hexp_arg)
              (Real.exp_pos _).le (by positivity)
        _ ≤ 1 / 100 := htail4
    have hV_row : ∀ i : Fin m, rowL2NormSq A_heavy i ≤ (n : ℝ) / Real.log (n : ℝ) := fun i ↦
      (rowL2NormSq_heavyZeroPad_le A' hA' T_heavy i).trans hH_card
    have hhoeff := prob_uniformSignVec_matVec_gt_le A_heavy hV_row hth_nn
    have hbad_vh : (RandAlg.uniformSignVec n).prob (fun v_h ↦
        ¬ ((∀ j, |(if j ∈ H then v_h j else v_l j)| ≤ 1) ∧
          (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦
            (if j ∈ H then v_h j else v_l j) = 1 ∨
            (if j ∈ H then v_h j else v_l j) = -1).card : ℝ) ∧
          vecLinfNorm (matVec A' (fun j ↦ if j ∈ H then v_h j else v_l j)) ≤
            C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))) ≤ 1 / 100 := by
      have hsub : (RandAlg.uniformSignVec n).prob (fun v_h ↦
            ¬ ((∀ j, |(if j ∈ H then v_h j else v_l j)| ≤ 1) ∧
              (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦
                (if j ∈ H then v_h j else v_l j) = 1 ∨
                (if j ∈ H then v_h j else v_l j) = -1).card : ℝ) ∧
              vecLinfNorm (matVec A' (fun j ↦ if j ∈ H then v_h j else v_l j)) ≤
                C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))) ≤
          (RandAlg.uniformSignVec n).prob (fun v_h ↦ ¬ Discrepancy.IsSignVector v_h) +
          (RandAlg.uniformSignVec n).prob
            (fun v_h ↦ ∃ i : Fin m, t_h ≤ |matVec A_heavy v_h i|) := by
        calc _ ≤ (RandAlg.uniformSignVec n).prob (fun v_h ↦ ¬ Discrepancy.IsSignVector v_h ∨
                ∃ i : Fin m, t_h ≤ |matVec A_heavy v_h i|) := by
              refine (RandAlg.uniformSignVec n).prob_mono fun v_h hv_h ↦ ?_
              by_contra hnot
              push Not at hnot
              rcases hnot with ⟨hv_sign, hv_mat⟩
              apply hv_h
              refine ⟨fun j ↦ ?_, ?_, ?_⟩
              · by_cases hj : j ∈ H
                · simp [hj, (hv_sign.abs_eq_one j).le]
                · simp [hj, hvl_box j]
              · have hsub_T : T_r ⊆ Finset.univ.filter
                    (fun j : Fin n ↦ (if j ∈ H then v_h j else v_l j) = 1 ∨
                      (if j ∈ H then v_h j else v_l j) = -1) := by
                  intro j hj
                  rw [Finset.mem_filter]
                  have hj_mem := Finset.mem_filter.mp hj
                  refine ⟨Finset.mem_univ j, ?_⟩
                  simp only [hj_mem.2.1, ↓reduceIte]
                  exact hvl_Tr j hj
                have hcard_T : (T_r.card : ℝ) ≤
                    ((Finset.univ.filter fun j : Fin n ↦
                      (if j ∈ H then v_h j else v_l j) = 1 ∨
                        (if j ∈ H then v_h j else v_l j) = -1).card : ℝ) :=
                  by exact_mod_cast Finset.card_le_card hsub_T
                have hinv : (n : ℝ) / C_pc ≤ (pcEta / 2) * (n : ℝ) := by
                  have hfac_nn : 0 ≤ (pcEta / 2) * (n : ℝ) :=
                    mul_nonneg (half_pos pcEta_pos).le hn_pos.le
                  have h24 : 2 / pcEta ≤ 4 / pcEta :=
                    div_le_div_of_nonneg_right (by norm_num) pcEta_pos.le
                  have hmul : (n : ℝ) ≤ (pcEta / 2) * (n : ℝ) * C_pc := by
                    calc (n : ℝ) = (pcEta / 2) * (n : ℝ) * (2 / pcEta) := by
                          field_simp [pcEta_pos.ne']
                      _ ≤ (pcEta / 2) * (n : ℝ) * (4 / pcEta) :=
                          mul_le_mul_of_nonneg_left h24 hfac_nn
                      _ ≤ (pcEta / 2) * (n : ℝ) * C_pc :=
                          mul_le_mul_of_nonneg_left hC_pc_eta hfac_nn
                  exact (div_le_iff₀ hC_pos).mpr hmul
                exact hinv.trans (hv_card.trans hcard_T)
              · rw [matVec_split_heavy_light A' T_heavy v_h v_l]
                have hheavy : vecLinfNorm (matVec A_heavy v_h) ≤ t_h := by
                  rw [vecLinfNorm_le_iff _ hth_nn]
                  intro i; exact (hv_mat i).le
                have hsum_coeff : t_h + (2 * pcCgp + 16) *
                      √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤
                    C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
                  have h1 : 2 * pcCgp + 20 ≤ C_pc := by linarith only [pcCgp_ge_one, hC_pc_cgp]
                  calc t_h + (2 * pcCgp + 16) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))
                      = (2 * pcCgp + 20) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
                        dsimp [t_l, t_h]; ring
                    _ ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
                        mul_le_mul_of_nonneg_right h1 (by positivity)
                exact (vecLinfNorm_add_le _ _).trans ((add_le_add hheavy hvl_norm).trans hsum_coeff)
          _ ≤ _ + _ := (RandAlg.uniformSignVec n).prob_union_le _ _
      have hsign0 :
          (RandAlg.uniformSignVec n).prob (fun v_h ↦ ¬ Discrepancy.IsSignVector v_h) = 0 := by
        rw [RandAlg.prob_compl, RandAlg.prob_uniformSignVec_isSignVector, sub_self]
      rw [hsign0, zero_add] at hsub
      exact hsub.trans (hhoeff.trans hhoeff_tail)
    rw [RandAlg.prob_compl] at hbad_vh
    linarith only [hbad_vh]

private lemma partialColoring_main_case {m n : ℕ} (hn : partialColoringThreshold ≤ n)
    (hm : m ≤ n ^ 2) {A' : Matrix (Fin m) (Fin n) ℝ} (hA' : maxEntryNorm A' ≤ 1)
    {C_pc : ℝ} (hC_pc_eta : 4 / pcEta ≤ C_pc) (hC_pc_cgp : 12 * pcCgp + 16 ≤ C_pc) :
    (1 / 2 : ℝ) ≤
      (((Discrepancy.gaussianPiFin n).prod partialUnifMeasure).bind fun p ↦
        (quantizedStepAlg (partialColoringThreshold_spec.1.trans hn) A'
          (quantizeVec p.1) (quantizeScale n p.2)).dist.toMeasure).real
        {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
          (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
          vecLinfNorm (matVec A' v) ≤
            C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  classical
  have ht_spec := partialColoringThreshold_spec
  obtain ⟨hcexp_tail, _, _, hlog100, _, _, _⟩ := ht_spec.2.2.2 n hn
  have hn_ge100 : 100 ≤ n := ht_spec.1.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hC_pos : 0 < C_pc := by linarith [pcCgp_pos]
  let T_heavy : ℝ := max 1 (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ))
  have hT_pos : 0 < T_heavy := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let H : Finset (Fin n) := heavyCols A' T_heavy
  let A_light : Matrix (Fin m) (Fin n) ℝ := lightZeroPadMatrix A' T_heavy
  have hA_light_norm : maxEntryNorm A_light ≤ 1 :=
    (maxEntryNorm_lightZeroPad_le A' T_heavy).trans hA'
  have hH_card : (H.card : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    by_cases hnnz0 : matrixNnz A' = 0
    · have hle := card_heavyCols_le_div A' hT_pos
      rw [hnnz0, Nat.cast_zero, zero_div] at hle
      exact hle.trans (div_nonneg hn_pos.le hlog_pos.le)
    · have hnnz_pos : (0 : ℝ) < (matrixNnz A' : ℝ) := by positivity
      have hT_ge : Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ) ≤ T_heavy := le_max_right _ _
      have hT_pos2 : 0 < Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ) := by positivity
      calc (H.card : ℝ) ≤ (matrixNnz A' : ℝ) / T_heavy := card_heavyCols_le_div A' hT_pos
        _ ≤ (matrixNnz A' : ℝ) / (Real.log (n : ℝ) * (matrixNnz A' : ℝ) / (n : ℝ)) :=
            div_le_div_of_nonneg_left hnnz_pos.le hT_pos2 hT_ge
        _ = (n : ℝ) / Real.log (n : ℝ) := by field_simp [hn_pos.ne', hnnz_pos.ne', hlog_pos.ne']
  have hpc_gp := pcGauss_spec A_light hA_light_norm
  let eps : ℝ := 1 / Real.log (n : ℝ)
  let E_l2 : Set ((Fin n → ℝ) × ℝ) := {p | vecL2Norm p.1 ≤ 2 * √(n : ℝ)}
  let E_C : Set ((Fin n → ℝ) × ℝ) := {p | pcCgp ≤ p.2 ∧ p.2 ≤ 2 * pcCgp}
  let E_gp : Set ((Fin n → ℝ) × ℝ) :=
    {q : (Fin n → ℝ) × ℝ |
      ∀ x ∈ Discrepancy.spencerBody A_light q.2,
        dotProd q.1 x / √(n : ℝ) ≥
          lpMax A_light q.2 q.1 / √(n : ℝ) - eps * pcEta * √(n : ℝ) →
        ((Finset.univ.filter fun j : Fin n ↦ 1 - eps ≤ |x j|).card : ℝ) ≥ pcEta * (n : ℝ)}
  let Q_good : Set ((Fin n → ℝ) × ℝ) := E_gp ∩ (E_l2 ∩ E_C)
  let μ_prod := (Discrepancy.gaussianPiFin n).prod partialUnifMeasure
  have hE_l2_meas : MeasurableSet E_l2 := by
    have hcont : Continuous fun p : (Fin n → ℝ) × ℝ ↦ vecL2Norm p.1 := by
      simp only [vecL2Norm_apply, vecL2NormSq_apply]; fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hE_C_meas : MeasurableSet E_C := by
    change MeasurableSet (Prod.snd ⁻¹' Set.Icc pcCgp (2 * pcCgp))
    exact measurable_snd measurableSet_Icc
  have hμ_l2_compl : μ_prod.real E_l2ᶜ ≤ 1 / 100 := by
    have h1 : (Discrepancy.gaussianPiFin n).real {g | vecL2Norm g ≤ 2 * √(n : ℝ)}ᶜ ≤ 1 / 100 := by
      have hprob := hpc_gp.1
      rw [measureReal_def, MeasureTheory.prob_compl_eq_one_sub (measurableSet_l2_ball_two_sqrt n),
        ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one, ← measureReal_def]
      linarith
    have hprod_compl : μ_prod E_l2ᶜ =
        (Discrepancy.gaussianPiFin n) {g | vecL2Norm g ≤ 2 * √(n : ℝ)}ᶜ * 1 := by
      have h_eq : E_l2ᶜ = ({g : Fin n → ℝ | vecL2Norm g ≤ 2 * √(n : ℝ)}ᶜ) ×ˢ Set.univ := by
        ext p; simp [E_l2]
      rw [h_eq, Measure.prod_prod, measure_univ]
    rw [measureReal_def, hprod_compl, mul_one]; exact h1
  have hμ_C_compl : μ_prod.real E_Cᶜ = 0 := by
    have h_eq : E_Cᶜ = Set.univ ×ˢ (Set.Icc pcCgp (2 * pcCgp))ᶜ := by ext p; simp [E_C]
    rw [measureReal_def, h_eq, Measure.prod_prod, measure_univ, one_mul]
    have hIcc : partialUnifMeasure (Set.Icc pcCgp (2 * pcCgp)) = 1 := by
      have hC := pcCgp_pos
      rw [partialUnifMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), show 2 * pcCgp - pcCgp = pcCgp by ring,
        inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one]
    rw [MeasureTheory.prob_compl_eq_one_sub measurableSet_Icc, hIcc, tsub_self, ENNReal.toReal_zero]
  have hQ_good_prob : (79 / 100 : ℝ) ≤ μ_prod.real Q_good := by
    have hsplit1 : μ_prod (E_gp ∩ (E_l2 ∩ E_C)) + μ_prod (E_gp \ (E_l2 ∩ E_C)) = μ_prod E_gp :=
      MeasureTheory.measure_inter_add_sdiff E_gp (hE_l2_meas.inter hE_C_meas)
    have hdiff_le : μ_prod (E_gp \ (E_l2 ∩ E_C)) ≤ μ_prod E_l2ᶜ + μ_prod E_Cᶜ := by
      calc μ_prod (E_gp \ (E_l2 ∩ E_C))
          ≤ μ_prod (E_l2ᶜ ∪ E_Cᶜ) :=
            MeasureTheory.measure_mono fun p hp ↦ by
              rcases hp with ⟨_, hnot⟩; rw [Set.mem_inter_iff, not_and] at hnot
              by_cases h1 : p ∈ E_l2
              · exact Or.inr (hnot h1)
              · exact Or.inl h1
        _ ≤ μ_prod E_l2ᶜ + μ_prod E_Cᶜ := MeasureTheory.measure_union_le _ _
    have hreal :
        μ_prod.real E_gp - (μ_prod.real E_l2ᶜ + μ_prod.real E_Cᶜ) ≤ μ_prod.real Q_good := by
      have heq := congrArg ENNReal.toReal hsplit1
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at heq
      have hdiff_real :
          μ_prod.real (E_gp \ (E_l2 ∩ E_C)) ≤ μ_prod.real E_l2ᶜ + μ_prod.real E_Cᶜ := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hdiff_le
      change μ_prod.real Q_good + μ_prod.real (E_gp \ (E_l2 ∩ E_C)) = μ_prod.real E_gp at heq
      linarith
    have hgp45 : (4 / 5 : ℝ) ≤ μ_prod.real E_gp := hpc_gp.2
    linarith
  let enc : (Fin n → ℝ) × ℝ → (Fin n → ℤ) × ℤ := fun p ↦ (quantizeVec p.1, quantizeScale n p.2)
  let U : Set ((Fin n → ℝ) × ℝ) := enc ⁻¹' (enc '' Q_good)
  have hU_meas : MeasurableSet U :=
    (measurable_quantizePair n) (Set.Countable.measurableSet (Set.to_countable _))
  have hU_prob : (79 / 100 : ℝ) ≤ μ_prod.real U :=
    hQ_good_prob.trans (MeasureTheory.measureReal_mono (Set.subset_preimage_image enc Q_good)
      (measure_ne_top _ _))
  let S_target : Set (Fin n → ℝ) :=
    {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
      (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
      vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))}
  have hS_meas : MeasurableSet S_target := measurableSet_partialColoringTarget A' C_pc hC_pos.le
  let K : (Fin n → ℝ) × ℝ → Measure (Fin n → ℝ) := fun p ↦
    (quantizedStepAlg hn_ge100 A' (quantizeVec p.1) (quantizeScale n p.2)).dist.toMeasure
  have hK_meas : Measurable K := measurable_partialColoringKernel hn_ge100 A'
  have hbind : (μ_prod.bind K).real S_target = ∫ p, (K p).real S_target ∂μ_prod :=
    MeasureTheory.Measure.bind_apply_real hK_meas.aemeasurable hS_meas
      (.of_forall fun _ ↦ measure_ne_top _ _)
  have hpoint : ∀ p ∈ U, (92 / 100 : ℝ) ≤ (K p).real S_target := by
    intro p hpU
    rcases hpU with ⟨p', hp'Q, hp'_eq⟩
    rcases hp'Q with ⟨hp'_gp, hp'_l2, hp'_C⟩
    have hK_eq : K p = K p' := by
      have h1 : quantizeVec p.1 = quantizeVec p'.1 := (Prod.ext_iff.mp hp'_eq).1.symm
      have h2 : quantizeScale n p.2 = quantizeScale n p'.2 := (Prod.ext_iff.mp hp'_eq).2.symm
      dsimp only [K]; rw [h1, h2]
    rw [hK_eq]
    dsimp only [K]
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS_meas]
    exact quantizedStep_success_prob hn hm hA' hC_pc_eta hC_pc_cgp hC_pos hH_card
      hp'_l2 hp'_C hp'_gp
  have hK_real_meas : Measurable fun p : (Fin n → ℝ) × ℝ ↦ (K p).real S_target := by
    change Measurable fun p ↦ ((K p) S_target).toReal
    exact ((Measure.measurable_coe hS_meas).comp hK_meas).ennreal_toReal
  have h_le_ind : U.indicator (fun _ ↦ (92 / 100 : ℝ)) ≤ fun p ↦ (K p).real S_target := fun p ↦ by
    by_cases hp : p ∈ U
    · rw [Set.indicator_of_mem hp]; exact hpoint p hp
    · rw [Set.indicator_of_notMem hp]; exact ENNReal.toReal_nonneg
  have h_int_ind : Integrable (U.indicator fun _ : (Fin n → ℝ) × ℝ ↦ (92 / 100 : ℝ)) μ_prod :=
    (integrable_const (92 / 100 : ℝ)).indicator hU_meas
  have h_int_K : Integrable (fun p : (Fin n → ℝ) × ℝ ↦ (K p).real S_target) μ_prod := by
    refine Integrable.of_bound hK_real_meas.aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    have hprobK : IsProbabilityMeasure (K p) := by dsimp [K]; infer_instance
    rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg]
    exact MeasureTheory.measureReal_le_one
  have hmono := integral_mono h_int_ind h_int_K h_le_ind
  have hind_eq : ∫ p, U.indicator (fun _ ↦ (92 / 100 : ℝ)) p ∂μ_prod =
      (92 / 100 : ℝ) * μ_prod.real U := by
    rw [integral_indicator hU_meas, setIntegral_const, smul_eq_mul, mul_comm]
  have hmul_prob : (79 / 100 : ℝ) * (92 / 100 : ℝ) ≤ (92 / 100 : ℝ) * μ_prod.real U := by
    nlinarith
  rw [hbind]
  linarith

end MainBranch

/-! ### Section 2: Unconditional Partial Coloring Theorem (`thm:partial-coloring`) -/

section PartialColoringTheorem

/-- **Theorem 2.2 (`thm:partial-coloring`, `main.tex:240-251`)**: there exists an absolute
constant $C_{\mathrm{pc}} > 0$ such that for all $m, n \in \mathbb{N}$, all diagonal matrices
$\Lambda \in \mathbb{R}^{n \times n}$ with $\|\Lambda\|_{1\to\infty} \le 1$, and all matrices
$A \in \mathbb{R}^{m \times n}$ with $\|A\|_{1\to\infty} \le 1$, `partialColoring A Λ` is a Borel
probability measure on $\mathrm{Fin}\,n \to \mathbb{R}$ (with explicit operation budget
`partialColoringOps m n (matrixNnz A)` bounded by `partialColoringOps_le`) that with probability
at least $1/2$ outputs $v \in [-1, 1]^n$ having at least $C_{\mathrm{pc}}^{-1} n$ coordinates
in $\{\pm 1\}$ and $\|A \Lambda v\|_\infty \le C_{\mathrm{pc}} \sqrt{n \log(m/n + 2)}$. -/
theorem partialColoring_spec :
    ∃ C_pc : ℝ, 0 < C_pc ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ),
        Λ.IsDiag → maxEntryNorm Λ ≤ 1 → maxEntryNorm A ≤ 1 →
        (1 / 2 : ℝ) ≤ (partialColoring A Λ).real
          {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
            (n : ℝ) / C_pc ≤
              ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
            vecLinfNorm (matVec (A * Λ) v) ≤
              C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  let N_pc : ℕ := partialColoringThreshold
  let C_pc : ℝ := max (2 * (N_pc : ℝ)) (max (4 / pcEta) (12 * pcCgp + 16))
  have h100_Npc : 100 ≤ N_pc := partialColoringThreshold_spec.1
  have h200_le : (200 : ℝ) ≤ 2 * (N_pc : ℝ) := by exact_mod_cast (by omega : 200 ≤ 2 * N_pc)
  have h2Npc_le : 2 * (N_pc : ℝ) ≤ C_pc := le_max_left _ _
  have hC_pos : 0 < C_pc := by linarith
  refine ⟨C_pc, hC_pos, fun {m n} A Λ hΛ_diag hΛ_norm hA_norm ↦ ?_⟩
  let A' : Matrix (Fin m) (Fin n) ℝ := A * Matrix.diagonal Λ.diag
  have hA'_eq : A * Λ = A' := by rw [← hΛ_diag.diagonal_diag]
  have hA'_norm : maxEntryNorm A' ≤ 1 := by
    refine (maxEntryNorm_mul_diag_le A Λ.diag fun j ↦ ?_).trans hA_norm
    exact (abs_apply_le_maxEntryNorm Λ j j).trans hΛ_norm
  rw [hA'_eq, partialColoring_def]
  split_ifs with hn hm
  · exact partialColoring_main_case hn hm hA'_norm
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  · have hgt : n ^ 2 < m := not_le.mp hm
    have hn_ge : 100 ≤ n := partialColoringThreshold_spec.1.trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hC_ge16 : 16 ≤ C_pc := by
      have := pcCgp_pos
      linarith [le_max_right (4 / pcEta) (12 * pcCgp + 16),
        le_max_right (2 * (N_pc : ℝ)) (max (4 / pcEta) (12 * pcCgp + 16))]
    have hlog_mn : 0 ≤ Real.log ((m : ℝ) / (n : ℝ) + 2) := by
      refine Real.log_nonneg ?_; linarith [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]
    have hrad_nn : 0 ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by positivity
    let S_good : Set (Fin n → ℝ) :=
      {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
        (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
        vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))}
    have hm_set : MeasurableSet S_good := measurableSet_partialColoringTarget A' C_pc hC_pos.le
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hm_set]
    change (1 / 2 : ℝ) ≤ (RandAlg.uniformSignVec n).prob (fun v ↦ v ∈ S_good)
    have hsub : (RandAlg.uniformSignVec n).prob
        (fun v ↦ Discrepancy.IsSignVector v ∧
          vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) ≤
        (RandAlg.uniformSignVec n).prob (fun v ↦ v ∈ S_good) := by
      refine (RandAlg.uniformSignVec n).prob_mono
        fun v ⟨hv_sign, hv_norm⟩ ↦ ⟨fun j ↦ ?_, ?_, hv_norm⟩
      · exact (hv_sign.abs_eq_one j).le
      · have hfilt : Finset.univ.filter (fun j : Fin n ↦ v j = 1 ∨ v j = -1) = Finset.univ := by
          ext j; simp [hv_sign j]
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
        exact div_le_self (Nat.cast_nonneg n) (by linarith)
    refine le_trans ?_ hsub
    have hcompl : 1 - (RandAlg.uniformSignVec n).prob (fun v ↦ ∃ i : Fin m,
        C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤ |matVec A' v i|) ≤
        (RandAlg.uniformSignVec n).prob (fun v ↦ Discrepancy.IsSignVector v ∧
          vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) := by
      have hbad : (RandAlg.uniformSignVec n).prob (fun v ↦
          ¬ (Discrepancy.IsSignVector v ∧
            vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))) ≤
          (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v) +
          (RandAlg.uniformSignVec n).prob (fun v ↦ ∃ i : Fin m,
            C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤ |matVec A' v i|) := by
        calc (RandAlg.uniformSignVec n).prob (fun v ↦
              ¬ (Discrepancy.IsSignVector v ∧
                vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))))
            ≤ (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v ∨
                ¬ (vecLinfNorm (matVec A' v) ≤
                  C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))) :=
              (RandAlg.uniformSignVec n).prob_mono fun _ h ↦ by tauto
          _ ≤ _ + _ := (RandAlg.uniformSignVec n).prob_union_le _ _
          _ ≤ _ + _ := by
              refine add_le_add le_rfl ((RandAlg.uniformSignVec n).prob_mono fun v hv ↦ ?_)
              rw [vecLinfNorm_le_iff _ hrad_nn] at hv
              push Not at hv
              rcases hv with ⟨i, hi⟩
              exact ⟨i, hi.le⟩
      have hsign0 : (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v) = 0 := by
        rw [RandAlg.prob_compl, RandAlg.prob_uniformSignVec_isSignVector, sub_self]
      rw [RandAlg.prob_compl] at hbad
      linarith
    refine le_trans ?_ hcompl
    have hrow : ∀ i : Fin m, rowL2NormSq A' i ≤ (n : ℝ) := fun i ↦ by
      rw [rowL2NormSq_apply]
      calc ∑ j : Fin n, (A' i j) ^ 2
          ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
              ((abs_apply_le_maxEntryNorm A' i j).trans hA'_norm) 2
        _ = (n : ℝ) := by simp
    have hhoeff := prob_uniformSignVec_matVec_gt_le A' hrow hrad_nn
    set r : ℝ := (m : ℝ) / (n : ℝ) + 2
    have hm_r : (n : ℝ) ^ 2 < (m : ℝ) := by exact_mod_cast hgt
    have hn_lt_div : (n : ℝ) < (m : ℝ) / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by nlinarith)
    have hn_lt_r : (n : ℝ) < r := by dsimp [r]; linarith
    have hr_ge : (102 : ℝ) ≤ r := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      dsimp [r]; linarith
    have hlog_r_pos : 0 < Real.log r := Real.log_pos (by linarith)
    have hsq_eq : (C_pc * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ)) =
        (C_pc ^ 2 / 2) * Real.log r := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
    have hcp2 : (128 : ℝ) ≤ C_pc ^ 2 / 2 := by nlinarith
    have hexp_le : Real.exp (-((C_pc ^ 2 / 2) * Real.log r)) ≤ r ^ (-128 : ℝ) := by
      calc Real.exp (-((C_pc ^ 2 / 2) * Real.log r))
          ≤ Real.exp (-(128 * Real.log r)) :=
              Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcp2 hlog_r_pos.le))
        _ = r ^ (-128 : ℝ) := by rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
    have hm_le_r2 : (m : ℝ) ≤ (n : ℝ) * r := by
      have h1 : (m : ℝ) / (n : ℝ) ≤ r := by dsimp [r]; linarith
      exact (div_le_iff₀ hn_pos).mp h1 |>.trans_eq (mul_comm _ _)
    have hm_le_rsq : (m : ℝ) ≤ r ^ 2 := by nlinarith [hn_lt_r.le]
    have hr126 : (4 : ℝ) ≤ r ^ (126 : ℕ) :=
      (by norm_num : (4 : ℝ) ≤ 102 ^ 126).trans (pow_le_pow_left₀ (by norm_num) hr_ge 126)
    have hr_pos : 0 < r := by linarith
    have hcomb : (m : ℝ) * r ^ (-128 : ℝ) ≤ (r ^ (126 : ℕ))⁻¹ := by
      calc (m : ℝ) * r ^ (-128 : ℝ)
          ≤ r ^ 2 * r ^ (-128 : ℝ) := mul_le_mul_of_nonneg_right hm_le_rsq (by positivity)
        _ = r ^ ((2 : ℕ) : ℝ) * r ^ (-128 : ℝ) := by rw [Real.rpow_natCast]
        _ = r ^ ((2 : ℝ) + -128) := (Real.rpow_add hr_pos _ _).symm
        _ = r ^ (-(126 : ℕ) : ℝ) := by norm_num
        _ = (r ^ (126 : ℕ))⁻¹ := by rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    have htail : 2 * (m : ℝ) * Real.exp
        (-(C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) ^ 2 / (2 * (n : ℝ))) ≤
        1 / 2 := by
      have hneg : -(C_pc * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ)) =
          -((C_pc ^ 2 / 2) * Real.log r) := by
        rw [neg_div, hsq_eq]
      change 2 * (m : ℝ) * Real.exp (-(C_pc * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ))) ≤ 1 / 2
      rw [hneg]
      have hm_rpow : (m : ℝ) * Real.exp (-((C_pc ^ 2 / 2) * Real.log r)) ≤
          (m : ℝ) * r ^ (-128 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg m)
      have hinv4 : (r ^ (126 : ℕ))⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hr126
      calc 2 * (m : ℝ) * Real.exp (-((C_pc ^ 2 / 2) * Real.log r))
          = 2 * ((m : ℝ) * Real.exp (-((C_pc ^ 2 / 2) * Real.log r))) := by ring
        _ ≤ 2 * ((m : ℝ) * r ^ (-128 : ℝ)) := by linarith
        _ ≤ 2 * (r ^ (126 : ℕ))⁻¹ := by linarith
        _ ≤ 2 * (1 / 4 : ℝ) := by linarith
        _ = 1 / 2 := by norm_num
    linarith
  · have hn_lt : n < N_pc := not_le.mp hn
    have hm_set : MeasurableSet
        {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
          (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
          vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} :=
      measurableSet_partialColoringTarget A' C_pc hC_pos.le
    have hmem : (fun _ : Fin n ↦ (1 : ℝ)) ∈
        {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
          (n : ℝ) / C_pc ≤ ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
          vecLinfNorm (matVec A' v) ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
      refine ⟨fun _ ↦ by norm_num, ?_, ?_⟩
      · have hfilt : Finset.univ.filter (fun _j : Fin n ↦ (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) =
            Finset.univ := by ext j; simp
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
        exact div_le_self (Nat.cast_nonneg n) (by linarith)
      · have hmv : vecLinfNorm (matVec A' (fun _ : Fin n ↦ (1 : ℝ))) ≤ (n : ℝ) := by
          refine (vecLinfNorm_matVec_le_of_maxEntryNorm_le_one A' _ hA'_norm).trans_eq ?_; simp
        have hn_le_Cpc : (n : ℝ) ≤ C_pc * (1 / 2 : ℝ) := by
          have h1 : (n : ℝ) ≤ (N_pc : ℝ) := by exact_mod_cast hn_lt.le
          linarith
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ) + 2) := by
          have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have : Real.exp (1 / 2 : ℝ) < 2 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
                rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
            exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr this |>.le
          exact hhalf.trans (Real.log_le_log zero_lt_two
            (by linarith [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]))
        rcases eq_or_ne n 0 with rfl | hn_ne
        · rw [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero]; simpa using hmv
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn_ne
          have hsq : (1 / 2 : ℝ) ≤ √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact Real.sqrt_le_sqrt (by nlinarith)
          calc vecLinfNorm (matVec A' (fun _ : Fin n ↦ (1 : ℝ)))
              ≤ (n : ℝ) := hmv
            _ ≤ C_pc * (1 / 2 : ℝ) := hn_le_Cpc
            _ ≤ C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
                mul_le_mul_of_nonneg_left hsq hC_pos.le
    rw [measureReal_def, Measure.dirac_apply' _ hm_set, Set.indicator_of_mem hmem,
      Pi.one_apply, ENNReal.toReal_one]
    norm_num

/-- Combined operation-count and probabilistic partial-coloring guarantee for **Theorem 2.2
(`thm:partial-coloring`)**. -/
theorem partialColoring_spec_with_ops :
    ∃ C_pc : ℝ, 0 < C_pc ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ),
        Λ.IsDiag → maxEntryNorm Λ ≤ 1 → maxEntryNorm A ≤ 1 →
        (partialColoringAlg A Λ).dist = partialColoring A Λ ∧
        (partialColoringAlg A Λ).maxOps ≤ partialColoringOps m n (matrixNnz A) ∧
        partialColoringOps m n (matrixNnz A) ≤
          (10 ^ 20 + 10) * (matrixNnz A + n ^ 2 + 1) * (Nat.log2 (n + 2) + 2) ^ 28 ∧
        (1 / 2 : ℝ) ≤ (partialColoringAlg A Λ).dist.real
          {v : Fin n → ℝ | (∀ j, |v j| ≤ 1) ∧
            (n : ℝ) / C_pc ≤
              ((Finset.univ.filter fun j : Fin n ↦ v j = 1 ∨ v j = -1).card : ℝ) ∧
            vecLinfNorm (matVec (A * Λ) v) ≤
              C_pc * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨C_pc, hC_pos, hspec⟩ := partialColoring_spec
  refine ⟨C_pc, hC_pos, fun A Λ hΛ_diag hΛ_norm hA_norm ↦ ?_⟩
  have hdist := partialColoringAlg_dist A Λ
  exact ⟨hdist, partialColoringAlg_maxOps_le A Λ, partialColoringOps_le _ _ (matrixNnz A),
    by rw [hdist]; exact hspec A Λ hΛ_diag hΛ_norm hA_norm⟩

/-- Concrete non-vacuity witness instantiating `partialColoring_spec_with_ops` on
`witnessMatrix` with diagonal scaling $\Lambda = \mathrm{diag}(1, -1/2, 1)$. -/
theorem partialColoring_witnessMatrix_spec :
    let Λ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -(1 / 2), 1]
    Λ.IsDiag ∧ maxEntryNorm Λ ≤ 1 ∧ maxEntryNorm witnessMatrix ≤ 1 ∧
      (partialColoringAlg witnessMatrix Λ).maxOps ≤
        (10 ^ 20 + 10) * (matrixNnz witnessMatrix + 3 ^ 2 + 1) * (Nat.log2 (3 + 2) + 2) ^ 28 := by
  intro Λ
  refine ⟨Matrix.isDiag_diagonal _, ?_, maxEntryNorm_witnessMatrix.le,
    (partialColoringAlg_maxOps_le witnessMatrix Λ).trans
      (partialColoringOps_le 2 3 (matrixNnz witnessMatrix))⟩
  rw [maxEntryNorm_le_iff _ zero_le_one]
  intro i j
  by_cases hij : i = j
  · subst hij; simp only [Λ, Matrix.diagonal_apply_eq]; fin_cases i <;> norm_num
  · simp [Λ, Matrix.diagonal_apply_ne _ hij]

end PartialColoringTheorem

end Papers.arxiv_2206_04549
