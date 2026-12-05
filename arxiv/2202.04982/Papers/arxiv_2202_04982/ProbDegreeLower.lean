module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04982.ProbDegreeExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Probabilistic Degree Lower Bounds (`arXiv:2202.04982`, Section 4.2.3)

Completes Section 4.2 by proving `lemma_pdeg_f_weak` (`lem:preg-f-weak-char+`), `lemma_pdeg_h`
(`lem:preg-h-char+`), the main symmetric classification theorem `theorem_pdeg_lbd` (`thm:pdeglbd`),
the constant-function counterexamples `not_lemma_pdeg_f_weak_const` and
`not_theorem_pdeg_lbd_const`, and the non-vacuity witness `theorem_pdeg_lbd_nonvacuous`.
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
open scoped BigOperators

private noncomputable def symWeakBound (p n : ℕ) (g : BooleanFunction n) (ε : ℝ) : ℝ := by
  classical
  exact
    if ∃ a : ℕ, symPeriod g = p ^ a then
      min (symPeriod g : ℝ) (Real.sqrt ((n : ℝ) * Real.log (1 / ε)))
    else
      Real.sqrt ((n : ℝ) * Real.log (1 / ε))

/-- Central-error regime `ε' ∈ [2^{-n / (10000 p²)}, exp (-10000 p²)]` of Lemma 4.10
(`lem:preg-f-weak-char+`). -/
private lemma lemma_pdeg_f_weak_central {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} (hn_big : 200000000 * (p : ℝ) ^ 4 ≤ (n : ℝ))
    {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h)
    (hnot_small : ¬ ((∃ a : ℕ, symPeriod g = p ^ a) ∧ symPeriod g ≤ 2000))
    {ε' : ℝ} (hlo : (2 : ℝ) ^ (-(n : ℝ) / (10000 * (p : ℝ) ^ 2)) ≤ ε')
    (hhi : ε' ≤ Real.exp (-10000 * (p : ℝ) ^ 2)) :
    (1 / (4 * 10 ^ 9 * (p : ℝ) ^ 4)) * symWeakBound p n g ε' ≤
      (probDegree F ε' f : ℝ) := by
  classical
  unfold symWeakBound
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp2_4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp2]
  have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by nlinarith only [hp2_4]
  have hp_le_p4 : (p : ℝ) ≤ (p : ℝ) ^ 4 :=
    by simpa using pow_le_pow_right₀ (by linarith only [hp2] : (1 : ℝ) ≤ p) (by omega : 1 ≤ 4)
  have hlog2_lt : Real.log 2 < 1 := by
    have h0 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    simpa using Real.log_lt_log (by norm_num) (show (2 : ℝ) < Real.exp 1 by linarith)
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hf_symm : f.IsSymmetric := hd.f_eq_xor ▸ isSymmetric_boolXor hd.g_symm hd.h_symm
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hε'_pos : 0 < ε' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlo
  set b := symPeriod g
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  set S' := Real.sqrt ((n : ℝ) * Real.log (1 / ε'))
  have hL'_lo : 10000 * (p : ℝ) ^ 2 ≤ Real.log (1 / ε') := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hε'_pos hhi; rw [Real.log_exp] at this; linarith
  have hL'_pos : 0 < Real.log (1 / ε') := lt_of_lt_of_le (by positivity) hL'_lo
  have hL'_hi : Real.log (1 / ε') ≤ (n : ℝ) / (10000 * (p : ℝ) ^ 2) := by
    rw [one_div, Real.log_inv]
    have hll := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hlo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp, neg_div] at hll
    have hmul : (n : ℝ) / (10000 * (p : ℝ) ^ 2) * Real.log 2 ≤ (n : ℝ) / (10000 * (p : ℝ) ^ 2) :=
      mul_le_of_le_one_right (by positivity) hlog2_lt.le
    linarith
  have hS'_lo : 100 * (p : ℝ) * Real.sqrt (n : ℝ) ≤ S' := by
    rw [show 100 * (p : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) * (10000 * (p : ℝ) ^ 2)) by
      rw [Real.sqrt_mul hn0, show 10000 * (p : ℝ) ^ 2 = (100 * (p : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (by positivity), mul_comm]]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL'_lo hn0)
  have hS'_hi : S' ≤ (n : ℝ) / 200 := by
    have hsq : S' ^ 2 ≤ ((n : ℝ) / 200) ^ 2 := by
      dsimp only [S']; rw [Real.sq_sqrt (by positivity)]
      have h1 : (n : ℝ) / (10000 * (p : ℝ) ^ 2) ≤ (n : ℝ) / 40000 :=
        div_le_div_of_nonneg_left hn0 (by norm_num) (by linarith only [hp2_4])
      nlinarith only [hL'_hi, h1, hn0]
    exact le_of_sq_le_sq hsq (by positivity)
  have hε'_lo_n : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε' :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h1 : (n : ℝ) / (10000 * (p : ℝ) ^ 2) ≤ (n : ℝ) :=
        div_le_self hn0 (by linarith only [hp2_4])
      rw [neg_div]; linarith only [h1])) hlo
  have hε'_13 : ε' ≤ 1 / 3 := hhi.trans (by
    have h3 : (3 : ℝ) ≤ Real.exp (10000 * (p : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (10000 * (p : ℝ) ^ 2)]
    rw [show -10000 * (p : ℝ) ^ 2 = -(10000 * (p : ℝ) ^ 2) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3)
  by_cases haper : S' < (b : ℝ)
  · have ha := lemma_aperiodic (F := F) hp hd hε'_lo_n hε'_13 haper
    refine (mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith only [hp4]))
      ?_ (by split_ifs <;> positivity) (by positivity)).trans ha
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hb_le_S' : (b : ℝ) ≤ S' := not_lt.mp haper
  have hb_200 : 200 * b ≤ n := by
    exact_mod_cast (show 200 * (b : ℝ) ≤ (n : ℝ) by linarith only [hb_le_S', hS'_hi])
  by_cases hpow : ∃ a : ℕ, b = p ^ a
  · have hb_gt : 2000 < b := by
      by_contra hle; exact hnot_small ⟨hpow, not_lt.mp hle⟩
    rw [ite_eq_left_iff.mpr (absurd hpow), min_eq_left hb_le_S']
    have hex_mδ : ∃ (m : ℕ) (δ : ℝ),
        20 * b ≤ m ∧ m ≤ n ∧ m % 2 = n % 2 ∧
        max ε' ((2 : ℝ) ^ (-(m : ℝ))) ≤ δ ∧ δ ≤ 1 / 3 ∧
        Real.sqrt ((m : ℝ) * Real.log (1 / δ)) < (b : ℝ) ∧
        (b : ℝ) / 20 ≤ Real.sqrt ((m : ℝ) * Real.log (1 / δ)) := by
      by_cases hb_sn : (b : ℝ) ≤ 10 * Real.sqrt (n : ℝ)
      · have hb2_n : b ^ 2 ≤ 100 * n := by
          have h0 := mul_le_mul hb_sn hb_sn hb0 (by positivity)
          rw [show 10 * Real.sqrt (n : ℝ) * (10 * Real.sqrt (n : ℝ)) =
            100 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
            Real.mul_self_sqrt hn0, ← sq] at h0
          exact_mod_cast h0
        have hb2_b : 2001 * b ≤ b ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right b (by omega)
        set M₀ := b ^ 2 / 100
        set m := if M₀ % 2 = n % 2 then M₀ else M₀ - 1
        have hm_lo : M₀ - 1 ≤ m := by dsimp [m]; split_ifs <;> omega
        have hm_hi : m ≤ M₀ := by dsimp [m]; split_ifs <;> omega
        have hm_20b : 20 * b ≤ m := by omega
        have hlog3_lo : (1 : ℝ) ≤ Real.log 3 := by
          simpa using Real.log_le_log (Real.exp_pos 1)
            (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3))
        have hlog3_hi : Real.log 3 ≤ 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h3 : (3 : ℝ) ≤ Real.exp 2 := by
            have h0 := mul_le_mul h2 h2 (by norm_num) (Real.exp_nonneg 1)
            rw [← Real.exp_add] at h0; norm_num at h0 ⊢; linarith
          simpa using Real.log_le_log (by norm_num) h3
        refine ⟨m, 1 / 3, hm_20b, by omega, by dsimp [m]; split_ifs <;> omega,
          max_le hε'_13 ?_, le_rfl, ?_, ?_⟩
        · calc (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
                linarith only [hmr])
            _ ≤ 1 / 3 := by norm_num
        · rw [one_div_one_div, ← Real.sqrt_sq hb0]
          refine Real.sqrt_lt_sqrt (by positivity) ?_
          have hmr : (m : ℝ) ≤ (b : ℝ) ^ 2 / 100 :=
            (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show m * 100 ≤ b ^ 2 by omega))
          have hb_pos : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
          nlinarith only [hmr, hlog3_hi, hb_pos]
        · rw [one_div_one_div, show (b : ℝ) / 20 = Real.sqrt ((b : ℝ) ^ 2 / 400) by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hb0,
              show Real.sqrt 400 = 20 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
          have hmr : (b : ℝ) ^ 2 / 200 ≤ (m : ℝ) :=
            (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show b ^ 2 ≤ m * 200 by omega))
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          exact Real.sqrt_le_sqrt (by nlinarith only [hmr, hlog3_lo, hm_nn])
      · have hb_gt_sn : 10 * Real.sqrt (n : ℝ) < (b : ℝ) := not_le.mp hb_sn
        have hb2_gt : 100 * (n : ℝ) < (b : ℝ) ^ 2 := by
          have h0 := mul_lt_mul' hb_gt_sn.le hb_gt_sn (by positivity) (by positivity)
          rwa [show 10 * Real.sqrt (n : ℝ) * (10 * Real.sqrt (n : ℝ)) =
            100 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
            Real.mul_self_sqrt hn0, ← sq] at h0
        set M₀ := n / 2
        set m := if M₀ % 2 = n % 2 then M₀ else M₀ - 1
        have hm_20b : 20 * b ≤ m := by dsimp [m]; split_ifs <;> omega
        have hm_hi : m ≤ n / 2 := by dsimp [m]; split_ifs <;> omega
        have hm_ge : (n : ℝ) / 4 ≤ (m : ℝ) := by
          have hnr : (n : ℝ) ≤ 4 * (m : ℝ) := by
            exact_mod_cast (show n ≤ 4 * m by dsimp [m]; split_ifs <;> omega)
          linarith only [hnr]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        set δ := max ε' (Real.exp (-(b : ℝ) ^ 2 / (2 * (m : ℝ))))
        have hδ_13 : δ ≤ 1 / 3 := by
          refine max_le hε'_13 ?_
          have h2m : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * m ≤ n by omega)
          have h100 : 100 ≤ (b : ℝ) ^ 2 / (2 * (m : ℝ)) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith only [hb2_gt, h2m])
          have h3 : (3 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
          have he100 : Real.exp (-(b : ℝ) ^ 2 / (2 * (m : ℝ))) ≤ Real.exp (-100) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [h100])
          refine he100.trans ?_
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) h3
        refine ⟨m, δ, hm_20b, by omega, by dsimp [m]; split_ifs <;> omega,
          max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _)), hδ_13, ?_, ?_⟩
        · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine Real.exp_le_exp.mpr ?_
          have hbm : 40 * (b : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (show 40 * b ≤ m by dsimp [m]; split_ifs <;> omega)
          have hdiv : (b : ℝ) ^ 2 / (2 * (m : ℝ)) ≤ (m : ℝ) / 2 :=
            (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hbm, hb0])
          have hml : (m : ℝ) / 2 ≤ Real.log 2 * (m : ℝ) := by
            have := mul_le_mul_of_nonneg_right hlog2_gt hm_pos.le; linarith
          rw [neg_div]; linarith only [hdiv, hml]
        · rw [← Real.sqrt_sq hb0]
          have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
            Real.log_nonneg ((one_le_div (lt_of_lt_of_le hε'_pos (le_max_left _ _))).mpr
              (by linarith only [hδ_13]))
          refine Real.sqrt_lt_sqrt (mul_nonneg hm_pos.le hlogδ_nn) ?_
          have hlog_δ : Real.log (1 / δ) ≤ (b : ℝ) ^ 2 / (2 * (m : ℝ)) := by
            rw [one_div, Real.log_inv]
            have hl := Real.log_le_log (Real.exp_pos _)
              (show Real.exp (-(b : ℝ) ^ 2 / (2 * (m : ℝ))) ≤ δ from le_max_right _ _)
            rw [Real.log_exp, neg_div] at hl; linarith only [hl]
          calc (m : ℝ) * Real.log (1 / δ) ≤ (m : ℝ) * ((b : ℝ) ^ 2 / (2 * (m : ℝ))) :=
                mul_le_mul_of_nonneg_left hlog_δ hm_pos.le
            _ = (b : ℝ) ^ 2 / 2 := by field_simp
            _ < (b : ℝ) ^ 2 := half_lt_self (by positivity)
        · have hmin : (b : ℝ) ^ 2 / 4 ≤ (m : ℝ) * Real.log (1 / δ) := by
            dsimp only [δ]
            rcases max_choice ε' (Real.exp (-(b : ℝ) ^ 2 / (2 * (m : ℝ)))) with hδ | hδ
            · rw [hδ]
              have hS2 : (b : ℝ) ^ 2 ≤ (n : ℝ) * Real.log (1 / ε') := by
                have h0 := mul_le_mul hb_le_S' hb_le_S' hb0 (Real.sqrt_nonneg _)
                rwa [← sq, Real.mul_self_sqrt (by positivity)] at h0
              nlinarith only [hS2, hm_ge, hL'_pos]
            · rw [hδ, one_div, Real.log_inv, Real.log_exp, neg_div, neg_neg,
                show (m : ℝ) * ((b : ℝ) ^ 2 / (2 * (m : ℝ))) = (b : ℝ) ^ 2 / 2 by field_simp]
              linarith [sq_nonneg (b : ℝ)]
          calc (b : ℝ) / 20 ≤ (b : ℝ) / 2 := by linarith only [hb0]
            _ = Real.sqrt ((b : ℝ) ^ 2 / 4) := by
              rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hb0,
                show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
            _ ≤ Real.sqrt ((m : ℝ) * Real.log (1 / δ)) := Real.sqrt_le_sqrt hmin
    obtain ⟨m, δ, hm_20b, hmn, hm_par, hδ_lo, hδ_hi, hP3, hP4⟩ := hex_mδ
    set t₀ := (n - m) / 2
    have ht₀_le : t₀ ≤ n - m := by omega
    set Ffn := symRestrict hmn t₀ f
    have hF_sym : Ffn.IsSymmetric := isSymmetric_symRestrict hmn ht₀_le hf_symm
    obtain ⟨G, H, hGH⟩ := exists_standardDecomp hF_sym
    have hb_le_G : b ≤ symPeriod G := by
      by_contra hlt
      have hi_lt : symPeriod G < b := not_le.mp hlt
      have hi_pos : 1 ≤ symPeriod G := symPeriod_pos G
      have hmod : (n / 2) % b ≠ (n / 2 + symPeriod G) % b := fun heq ↦
        not_le_of_gt hi_lt (Nat.le_of_dvd hi_pos (by
          simpa only [add_tsub_cancel_left] using
            (Nat.modEq_iff_dvd' (Nat.le_add_right (n / 2) (symPeriod G))).mp heq))
      have hwin := corollary_string (rfl : symPeriod g = b) (by omega)
        (i := n / 2) (j := n / 2 + symPeriod G) (by omega) (by omega) hmod
      refine hwin (List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_)
      have hjb : j < b := by simpa using hj₁
      have hfg_mid : ∀ k < 2 * b, spec g (n / 2 + k) = spec f (n / 2 + k) := fun k _ ↦
        hd.agree_middle _ (mem_middleInterval_iff.mpr ⟨by omega, by omega⟩)
      have hfF : ∀ k < 2 * b, spec f (n / 2 + k) = spec Ffn (m / 2 + k) := fun k _ ↦ by
        rw [spec_symRestrict hmn ht₀_le (by omega) hf_symm]; congr 1; omega
      have hFG : ∀ k < 2 * b, spec Ffn (m / 2 + k) = spec G (m / 2 + k) := fun k _ ↦
        (hGH.agree_middle _ (mem_middleInterval_iff.mpr ⟨by omega, by omega⟩)).symm
      simp only [getElem_specWindow]
      rw [hfg_mid j (by omega), hfF j (by omega), hFG j (by omega),
        show n / 2 + symPeriod G + j = n / 2 + (symPeriod G + j) by omega,
        hfg_mid _ (by omega), hfF _ (by omega), hFG _ (by omega),
        show m / 2 + (symPeriod G + j) = (m / 2 + j) + symPeriod G by omega]
      exact spec_eq_spec_add_symPeriod G (by omega)
    have ha := lemma_aperiodic (F := F) hp hGH (le_trans (le_max_right _ _) hδ_lo) hδ_hi
      (lt_of_lt_of_le hP3 (by exact_mod_cast hb_le_G))
    have hrest : IsSymRestriction f Ffn := isSymRestriction_symRestrict hmn ht₀_le f
    have hmono : (probDegree F δ Ffn : ℝ) ≤ (probDegree F ε' f : ℝ) := by
      exact_mod_cast (observation_pdeg_restriction F
        (le_trans hε'_pos.le (le_trans (le_max_left _ _) hδ_lo)) hrest).trans
        (probDegree_antitone hε'_pos.le (le_trans (le_max_left _ _) hδ_lo) f)
    calc (1 / (4 * 10 ^ 9 * (p : ℝ) ^ 4)) * (b : ℝ)
        = (1 / (200000000 * (p : ℝ) ^ 4)) * ((b : ℝ) / 20) := by ring
      _ ≤ (1 / (200000000 * (p : ℝ) ^ 4)) * Real.sqrt ((m : ℝ) * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left hP4 (by positivity)
      _ ≤ (probDegree F ε' f : ℝ) := ha.trans hmono
  · rw [ite_eq_right_iff.mpr (fun h_if ↦ absurd h_if hpow)]
    have hex : ∃ a : ℕ, S' / 4 < (p : ℝ) ^ (a + 1) := by
      obtain ⟨B, hB⟩ := exists_nat_gt (S' / 4)
      have hBp : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hp.one_lt
      exact ⟨B, hB.trans_le (by exact_mod_cast (show B ≤ p ^ (B + 1) by omega))⟩
    let a := Nat.find hex
    have ha_hi : S' / 4 < (p : ℝ) ^ (a + 1) := Nat.find_spec hex
    have ha_lo : (p : ℝ) ^ a ≤ S' / 4 := by
      by_cases ha0 : a = 0
      · rw [ha0, pow_zero]
        have hsn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hn_big, hp4])
        nlinarith only [hS'_lo, hsn1, hp2]
      · exact not_lt.mp fun hlt ↦
          Nat.find_min hex (show a - 1 < a by omega) (by rwa [show a - 1 + 1 = a by omega])
    set n₁ := p ^ a
    have hn₁_r : (n₁ : ℝ) = (p : ℝ) ^ a := by dsimp only [n₁]; push_cast; rfl
    have hn₁_gt : S' / (4 * (p : ℝ)) < (n₁ : ℝ) := by
      rw [hn₁_r, div_lt_iff₀ (by positivity)]
      have h4 : S' < 4 * (p : ℝ) ^ (a + 1) := by linarith only [ha_hi]
      rw [pow_succ] at h4; linarith only [h4]
    have hn₁_lo : 25 * Real.sqrt (n : ℝ) ≤ (n₁ : ℝ) :=
      ((le_div_iff₀ (by positivity)).mpr (by linarith only [hS'_lo])).trans hn₁_gt.le
    have hn₁_800 : 800 * n₁ ≤ n := by
      exact_mod_cast (show 800 * (n₁ : ℝ) ≤ (n : ℝ) by linarith only [hn₁_r, ha_lo, hS'_hi])
    set b₁ := n₁ % b
    have hb₁_pos : 1 ≤ b₁ := by
      by_contra h0
      have h0' : n₁ % b = 0 := by change b₁ = 0; omega
      obtain ⟨c, _, hbc⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mod_eq_zero h0')
      exact hpow ⟨c, hbc⟩
    have hb₁_lt : b₁ < b := Nat.mod_lt _ (symPeriod_pos g)
    have hex_r₀ : ∃ r₀, r₀ + b₁ ≤ n ∧ spec g r₀ ≠ spec g (r₀ + b₁) := by
      by_contra hall; push Not at hall
      exact not_lt_of_ge (symPeriod_le ⟨hb₁_pos, hall⟩) hb₁_lt
    obtain ⟨r₀, hr₀_le, hr₀_ne⟩ := hex_r₀
    set r := n / 2 + (r₀ + b * (n + 1) - n / 2) % b
    have hr_mod : r % b = r₀ % b := by
      have hbn1 : n / 2 ≤ b * (n + 1) :=
        (Nat.div_le_self n 2).trans ((Nat.le_succ n).trans
          (Nat.le_mul_of_pos_left (n + 1) (symPeriod_pos g)))
      dsimp only [r]
      rw [Nat.add_mod_mod, show n / 2 + (r₀ + b * (n + 1) - n / 2) = r₀ + b * (n + 1) by omega,
        mul_comm b, Nat.add_mul_mod_self_right]
    have hr_lt : r < n / 2 + b := Nat.add_lt_add_left (Nat.mod_lt _ (symPeriod_pos g)) _
    have hr_f_sep : spec f r ≠ spec f (r + n₁) := by
      have hr_mid : r ∈ middleInterval n := mem_middleInterval_iff.mpr ⟨by omega, by omega⟩
      have hrn_mid : r + n₁ ∈ middleInterval n := mem_middleInterval_iff.mpr ⟨by omega, by omega⟩
      have h1 := spec_eq_spec_mod_symPeriod g (show r ≤ n by omega)
      have h2 := spec_eq_spec_mod_symPeriod g (show r + n₁ ≤ n by omega)
      have h3 := spec_eq_spec_mod_symPeriod g (show r₀ ≤ n by omega)
      have h4 := spec_eq_spec_mod_symPeriod g hr₀_le
      have hrm : (r + n₁) % b = (r₀ + b₁) % b := by
        rw [Nat.add_mod r n₁ b, hr_mod, show n₁ % b = b₁ from rfl,
          ← Nat.mod_eq_of_lt hb₁_lt, ← Nat.add_mod, Nat.mod_eq_of_lt hb₁_lt]
      rw [← hd.agree_middle r hr_mid, ← hd.agree_middle (r + n₁) hrn_mid, h1, h2]
      change spec g (r % b) ≠ spec g ((r + n₁) % b)
      rw [hr_mod, hrm]; exact fun heq ↦ hr₀_ne ((h3.trans heq).trans h4.symm)
    set m := (n + 1) / 2
    have hmn : m ≤ n := by omega
    set a₀ := r + n₁ - m / 2
    have ha₀_le : a₀ ≤ n - m := by omega
    set Ffn := symRestrict hmn a₀ f
    have hF_sep : spec Ffn (m / 2) ≠ spec Ffn (m / 2 - n₁) := by
      rw [spec_symRestrict hmn ha₀_le (Nat.div_le_self m 2) hf_symm,
        spec_symRestrict hmn ha₀_le (by omega) hf_symm,
        show m / 2 + a₀ = r + n₁ by omega, show m / 2 - n₁ + a₀ = r by omega]
      exact hr_f_sep.symm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    set ℓ : ℝ := (n₁ : ℝ) ^ 2 / (m : ℝ)
    have hℓ_lo : 100 ≤ ℓ := by
      rw [le_div_iff₀ hm_pos]
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hn₁2 : 625 * (n : ℝ) ≤ (n₁ : ℝ) ^ 2 := by
        have h0 := mul_le_mul hn₁_lo hn₁_lo (by positivity) (Nat.cast_nonneg n₁)
        rwa [show 25 * Real.sqrt (n : ℝ) * (25 * Real.sqrt (n : ℝ)) =
          625 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
          Real.mul_self_sqrt hn0, ← sq] at h0
      linarith only [hm_le, hn₁2]
    have hnm2 : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
    have hℓ_hi : ℓ ≤ (1 / 2) * Real.log (1 / ε') := by
      rw [div_le_iff₀ hm_pos]
      have hn₁2 : (n₁ : ℝ) ^ 2 ≤ (n : ℝ) * Real.log (1 / ε') / 16 := by
        have h0 : (n₁ : ℝ) ^ 2 ≤ (S' / 4) ^ 2 := hn₁_r ▸ pow_le_pow_left₀ (by positivity) ha_lo 2
        dsimp only [S'] at h0
        rwa [div_pow, Real.sq_sqrt (by positivity), show (4 : ℝ) ^ 2 = 16 by norm_num] at h0
      nlinarith only [hnm2, hn₁2, hL'_pos]
    have hε'_lo_m : (2 : ℝ) ^ (-(m : ℝ) / 100) ≤ ε' :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have h1 : (n : ℝ) / (10000 * (p : ℝ) ^ 2) ≤ (m : ℝ) / 100 :=
          (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
            (by nlinarith only [hnm2, hp2_4, hn0])
        rw [neg_div, neg_div]; linarith only [h1])) hlo
    have hcor := corollary_special_case_pdeg (F := F) hp hε'_lo_m
      (hhi.trans (Real.exp_le_exp.mpr (by linarith only [hp2_4]))) (rfl : n₁ = p ^ a)
      (by rw [mul_div_cancel₀ _ (ne_of_gt hm_pos), Real.sqrt_sq (Nat.cast_nonneg n₁)])
      hℓ_lo hℓ_hi (isSymmetric_symRestrict hmn ha₀_le hf_symm) hF_sep
    have hrest : IsSymRestriction f Ffn := isSymRestriction_symRestrict hmn ha₀_le f
    have hrest_d : (probDegree F ε' Ffn : ℝ) ≤ (probDegree F ε' f : ℝ) := by
      exact_mod_cast observation_pdeg_restriction F hε'_pos.le hrest
    calc (1 / (4 * 10 ^ 9 * (p : ℝ) ^ 4)) * S'
        ≤ (1 / (300 * (p : ℝ))) * S' :=
          mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (by positivity) (by linarith only [hp_le_p4]))
            (Real.sqrt_nonneg _)
      _ ≤ (n₁ : ℝ) / 75 := by
          rw [show (1 / (300 * (p : ℝ))) * S' = (S' / (4 * (p : ℝ))) / 75 by ring]
          linarith only [hn₁_gt]
      _ ≤ (probDegree F ε' f : ℝ) := hcor.trans hrest_d

/-- **Lemma 4.10 (`lem:preg-f-weak-char+`, `main.tex:1085–1093`, sharp form)**: over a field `F`
of prime characteristic `p`, for any `n : ℕ`, any nonconstant `f ∈ sB_n` with standard
decomposition `(g, h)`, and any `ε ∈ [2^{-n}, 1 / 3]`:
* if `per(g)` is not a power of `p`, then `pdeg_ε^F(f) = Ω_p(√(n log(1 / ε)))`;
* if `per(g)` is a power of `p`, then `pdeg_ε^F(f) = Ω_p(min {per(g), √(n log(1 / ε))})`.
For constant `f` (`per(g) = 1 = p^0`, `B(h) = 0`), `pdeg_ε^F(f) = 0`; see
`not_lemma_pdeg_f_weak_const` and `README.md` (`## Formalization Notes`). -/
theorem lemma_pdeg_f_weak {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h)
    (hnonconst : ∃ x y : BitString n, f x ≠ f y)
    {ε : ℝ} (hε_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    ((¬ ∃ a : ℕ, symPeriod g = p ^ a) →
      (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
        (probDegree F ε f : ℝ)) ∧
    ((∃ a : ℕ, symPeriod g = p ^ a) →
      (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) *
          min (symPeriod g : ℝ) (Real.sqrt ((n : ℝ) * Real.log (1 / ε))) ≤
        (probDegree F ε f : ℝ)) := by
  classical
  suffices hmain :
      (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) *
        (if ∃ a : ℕ, symPeriod g = p ^ a then
          min (symPeriod g : ℝ) (Real.sqrt ((n : ℝ) * Real.log (1 / ε)))
        else Real.sqrt ((n : ℝ) * Real.log (1 / ε))) ≤
      (probDegree F ε f : ℝ) by
    refine ⟨fun hnp ↦ ?_, fun hp' ↦ ?_⟩
    · rwa [ite_eq_right_iff.mpr (fun h_if ↦ absurd h_if hnp)] at hmain
    · rwa [ite_eq_left_iff.mpr (absurd hp')] at hmain
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp4_le_p6 : (p : ℝ) ^ 4 ≤ (p : ℝ) ^ 6 :=
    pow_le_pow_right₀ (by linarith only [hp2]) (by omega)
  have hp5_le_p6 : (p : ℝ) ^ 5 ≤ (p : ℝ) ^ 6 :=
    pow_le_pow_right₀ (by linarith only [hp2]) (by omega)
  have hp6 : (1 : ℝ) ≤ (p : ℝ) ^ 6 := by
    have : (1 : ℝ) ^ 6 ≤ (p : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h0 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    simpa using Real.log_lt_log (by norm_num) h2e
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_le_n : Real.log (1 / ε) ≤ (n : ℝ) * Real.log 2 := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at this; linarith
  have hpdeg1 : (1 : ℝ) ≤ (probDegree F ε f : ℝ) := by
    obtain ⟨x, y, hxy⟩ := hnonconst
    exact_mod_cast one_le_probDegree_of_ne hε_pos.le (by linarith) hxy
  -- Helper: target quantity is `≤ √(n log(1/ε))`
  let target (ε' : ℝ) : ℝ :=
    if ∃ a : ℕ, symPeriod g = p ^ a then
      min (symPeriod g : ℝ) (Real.sqrt ((n : ℝ) * Real.log (1 / ε')))
    else Real.sqrt ((n : ℝ) * Real.log (1 / ε'))
  have htarget_le_S : ∀ ε' : ℝ, target ε' ≤ Real.sqrt ((n : ℝ) * Real.log (1 / ε')) := by
    intro ε'; dsimp [target]; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hf_symm : f.IsSymmetric := hd.f_eq_xor ▸ isSymmetric_boolXor hd.g_symm hd.h_symm
  -- Small `n < 2 · 10^8 · p^4`
  by_cases hn_small : (n : ℝ) < 200000000 * (p : ℝ) ^ 4
  · have hS_le : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      conv_rhs => rw [← Real.sqrt_sq hn0]
      exact Real.sqrt_le_sqrt (by nlinarith)
    calc
      (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) * target ε
        ≤ (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) * (200000000 * (p : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left ((htarget_le_S ε).trans (hS_le.trans hn_small.le))
            (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
      _ ≤ (probDegree F ε f : ℝ) := hpdeg1
  have hn_big : 200000000 * (p : ℝ) ^ 4 ≤ (n : ℝ) := not_lt.mp hn_small
  -- Small `per(g) ≤ 2000` when `per(g)` is a power of `p`
  by_cases hpow_small : (∃ a : ℕ, symPeriod g = p ^ a) ∧ symPeriod g ≤ 2000
  · have ht_le : target ε ≤ 2000 := by
      dsimp [target]; rw [ite_eq_left_iff.mpr (absurd hpow_small.1)]
      exact (min_le_left _ _).trans (by exact_mod_cast hpow_small.2)
    calc
      (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) * target ε
        ≤ (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) * 2000 :=
          mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
      _ ≤ (probDegree F ε f : ℝ) := hpdeg1
  have hcentral : ∀ ε' : ℝ,
      (2 : ℝ) ^ (-(n : ℝ) / (10000 * (p : ℝ) ^ 2)) ≤ ε' →
      ε' ≤ Real.exp (-10000 * (p : ℝ) ^ 2) →
      (1 / (4 * 10 ^ 9 * (p : ℝ) ^ 4)) * target ε' ≤ (probDegree F ε' f : ℝ) := by
    intro ε' hlo hhi
    have hc := lemma_pdeg_f_weak_central (F := F) hp hn_big hd hpow_small hlo hhi
    unfold symWeakBound at hc; exact hc
  -- Reduce general `ε ∈ [2^{-n}, 1 / 3]` to `[ε_bot, ε_top]`
  set ε_bot := (2 : ℝ) ^ (-(n : ℝ) / (10000 * (p : ℝ) ^ 2))
  set ε_top := Real.exp (-10000 * (p : ℝ) ^ 2)
  have hbot_top : ε_bot ≤ ε_top := by
    dsimp only [ε_bot, ε_top]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have : 10000 * (p : ℝ) ^ 2 ≤ (n : ℝ) / (10000 * (p : ℝ) ^ 2) * Real.log 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    rw [neg_div, mul_neg, mul_comm (Real.log 2)]; linarith
  have hlog_nn : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith only [hε_hi]))
  by_cases hlow : ε < ε_bot
  · have hc := hcentral ε_bot le_rfl hbot_top
    have hmono : (probDegree F ε_bot f : ℝ) ≤ (probDegree F ε f : ℝ) := by
      exact_mod_cast probDegree_antitone hε_pos.le hlow.le f
    have hS_rat : (1 / (100 * (p : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
        Real.sqrt ((n : ℝ) * Real.log (1 / ε_bot)) := by
      have hLb : Real.log (1 / ε_bot) = (n : ℝ) * Real.log 2 / (10000 * (p : ℝ) ^ 2) := by
        dsimp [ε_bot]; rw [one_div, Real.log_inv, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.log_exp]; ring
      rw [show (1 / (100 * (p : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) =
        Real.sqrt ((n : ℝ) * (Real.log (1 / ε) / (10000 * (p : ℝ) ^ 2))) by
        rw [show (n : ℝ) * (Real.log (1 / ε) / (10000 * (p : ℝ) ^ 2)) =
          ((n : ℝ) * Real.log (1 / ε)) / ((100 * (p : ℝ)) ^ 2) by ring,
          Real.sqrt_div (mul_nonneg (Nat.cast_nonneg n) hlog_nn),
          Real.sqrt_sq (by positivity), one_div_mul_eq_div]]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (by rw [hLb]; exact div_le_div_of_nonneg_right hlog_le_n (by positivity))
        (Nat.cast_nonneg n))
    have ht_rat : (1 / (100 * (p : ℝ))) * target ε ≤ target ε_bot := by
      dsimp [target]; split_ifs
      · refine le_min ?_ ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
          hS_rat)
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
          (mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one (by positivity)).mpr
            (by linarith)))
      · exact hS_rat
    calc
      (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) * target ε
        ≤ (1 / (4 * 10 ^ 11 * (p : ℝ) ^ 5)) * target ε :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
            (by dsimp [target]; split_ifs <;> positivity)
      _ = (1 / (4 * 10 ^ 9 * (p : ℝ) ^ 4)) * ((1 / (100 * (p : ℝ))) * target ε) := by ring
      _ ≤ (probDegree F ε f : ℝ) :=
          (mul_le_mul_of_nonneg_left ht_rat (by positivity)).trans (hc.trans hmono)
  have htarget_nn : ∀ ε' : ℝ, 0 ≤ target ε' := fun ε' ↦ by
    dsimp only [target]; split_ifs <;> positivity
  by_cases hmid : ε ≤ ε_top
  · exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      (htarget_nn ε)).trans (hcentral ε (not_lt.mp hlow) hmid)
  · have hc := hcentral ε_top hbot_top le_rfl
    have her := probDegree_exp_neg_le F hε_pos.le hε_hi (M := 10000 * (p : ℝ) ^ 2) (by nlinarith) f
    rw [show -(10000 * (p : ℝ) ^ 2) = -10000 * (p : ℝ) ^ 2 by ring] at her
    have ht_mono : target ε ≤ target ε_top := by
      have hS_mono : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
          Real.sqrt ((n : ℝ) * Real.log (1 / ε_top)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (one_div_le_one_div_of_le (Real.exp_pos _)
            (not_le.mp hmid).le)) (Nat.cast_nonneg n))
      dsimp [target]; split_ifs
      · exact min_le_min_left _ hS_mono
      · exact hS_mono
    have htop_le : (1 / (4 * 10 ^ 9 * (p : ℝ) ^ 4)) * target ε ≤
        630000 * (p : ℝ) ^ 2 * (probDegree F ε f : ℝ) :=
      ((mul_le_mul_of_nonneg_left ht_mono (by positivity)).trans hc).trans
        (by
          rw [show (630000 : ℝ) * (p : ℝ) ^ 2 = 63 * (10000 * (p : ℝ) ^ 2) by ring]
          exact her)
    have h1 : (1 / (252 * 10 ^ 13 * (p : ℝ) ^ 6)) * target ε ≤ (probDegree F ε f : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity)).mp
        (show target ε / (4 * 10 ^ 9 * (p : ℝ) ^ 4) ≤
          630000 * (p : ℝ) ^ 2 * (probDegree F ε f : ℝ) by rwa [one_div_mul_eq_div] at htop_le)
      nlinarith
    exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      (htarget_nn ε)).trans h1

/-- Counterexample showing that the literal statement of Lemma 4.10 (`lem:preg-f-weak-char+`,
`main.tex:1085–1093`) without excluding constant `f ∈ sB_n` fails for every positive constant `c`,
every `n ≥ 1`, and every `ε ∈ [2^{-n}, 1 / 3]`: for `f ≡ 0`, `(g, h) = (0, 0)` has
`per(g) = 1 = p^0`, `min {per(g), √(n ln (1 / ε))} = 1`, and `pdeg_ε^F(f) = 0`. -/
theorem not_lemma_pdeg_f_weak_const (F : Type*) [Field F] (p : ℕ)
    {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    ∃ f g h : BooleanFunction n,
      IsStandardDecomp f g h ∧ (∃ a : ℕ, symPeriod g = p ^ a) ∧ boundedness h = 0 ∧
      ¬ (c * min (symPeriod g : ℝ) (Real.sqrt ((n : ℝ) * Real.log (1 / ε))) ≤
          (probDegree F ε f : ℝ)) := by
  let z : BooleanFunction n := fun _ ↦ false
  have hz_sym : z.IsSymmetric := fun _ _ _ ↦ rfl
  have hz_per : symPeriod z = 1 :=
    le_antisymm (symPeriod_le ⟨le_rfl, fun i _ ↦ by simp [z]⟩) (symPeriod_pos z)
  have hhd : IsStandardDecomp z z z :=
    ⟨hz_sym, hz_sym, fun _ _ ↦ rfl, fun _ _ _ ↦ by rw [hz_per]; exact symPeriod_pos _,
      funext fun _ ↦ by simp [z]⟩
  have hz_B : boundedness z = 0 :=
    Nat.eq_zero_of_le_zero (boundedness_le fun i j _ _ _ _ ↦ by simp [z])
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have hmin : min (symPeriod z : ℝ) (Real.sqrt ((n : ℝ) * Real.log (1 / ε))) = 1 := by
    rw [hz_per, Nat.cast_one]
    apply min_eq_left
    conv_lhs => rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : (1 : ℝ) ≤ Real.log (1 / ε) := by
      have he : Real.exp 1 ≤ 1 / ε :=
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
          (by rw [le_div_iff₀ hε_pos]; linarith)
      simpa using Real.log_le_log (Real.exp_pos 1) he
    nlinarith
  refine ⟨z, z, z, hhd, ⟨0, by simp [hz_per]⟩, hz_B, not_le.mpr ?_⟩
  rw [hmin, mul_one, probDegree_const hε_pos.le false, Nat.cast_zero]
  exact hc

/-- **Lemma 4.11 (`lem:preg-h-char+`, `main.tex:1158–1164`)**: over a field `F` of prime
characteristic `p`, for any `n ≥ 5`, any `f ∈ sB_n` with standard decomposition `(g, h)` satisfying
`B(h) ≥ 1`, and any `ε ∈ [2^{-n}, 1 / 3]`,
`pdeg_ε^F(h) ≥ (1 / (4 · 10^8 · p^4)) (√(B(h) ln (1 / ε)) + ln (1 / ε))`
(`= Ω_p(√(B(h) log(1 / ε)) + log(1 / ε))`). -/
theorem lemma_pdeg_h {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} (hn : 5 ≤ n) {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h)
    (hb : 1 ≤ boundedness h)
    {ε : ℝ} (hε_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    (1 / (400000000 * (p : ℝ) ^ 4)) *
        (Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε)) ≤
      (probDegree F ε h : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    simpa using pow_le_pow_left₀ zero_le_one hp1 4
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith)
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h0 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    simpa using Real.log_lt_log (by norm_num) h2e
  have hlog_le_n : Real.log (1 / ε) ≤ (n : ℝ) * Real.log 2 := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at this; linarith
  set b := boundedness h
  have hb_obs : b ≤ ceilDiv3 n + 1 := (observation_decomp hd).2
  have hb_obs' : b ≤ (n + 2) / 3 + 1 := by simpa only [ceilDiv3_eq] using hb_obs
  have hw₀ : ceilDiv3 n + 1 ∈ middleInterval n :=
    mem_middleInterval_iff.mpr ⟨by rw [ceilDiv3_eq], by rw [ceilDiv3_eq]; omega⟩
  have hf0 : spec h (ceilDiv3 n + 1) = false := hd.spec_h_middle_eq_false hw₀
  have hb_bd : ∀ w, b ≤ w → w ≤ n - b → spec h w = false := fun w hw1 hw2 ↦
    (isKBounded_boundedness h w (ceilDiv3 n + 1) hw1 hw2
      (by rw [ceilDiv3_eq]; omega) (by rw [ceilDiv3_eq]; omega)).trans hf0
  have hb_min : spec h (b - 1) = true ∨ spec h (n - (b - 1)) = true := by
    by_contra hboth; push Not at hboth
    have h0 : ∀ w, b - 1 ≤ w → w ≤ n - (b - 1) → spec h w = false := fun w hw1 hw2 ↦ by
      by_cases h1 : w = b - 1
      · subst h1; cases hx : spec h (b - 1) <;> simp_all
      by_cases h2 : w = n - (b - 1)
      · subst h2; cases hx : spec h (n - (b - 1)) <;> simp_all
      exact hb_bd w (by omega) (by omega)
    have hbd' : IsKBounded n h (b - 1) := fun i j hi1 hi2 hj1 hj2 ↦ by
      rw [h0 i hi1 hi2, h0 j hj1 hj2]
    exact not_lt_of_ge (boundedness_le hbd') (by omega)
  have hpdeg1 : (1 : ℝ) ≤ (probDegree F ε h : ℝ) := by
    have hcn : ceilDiv3 n + 1 ≤ n := by rw [ceilDiv3_eq]; omega
    rcases hb_min with ht | ht
    · have hb1n : b - 1 ≤ n := by omega
      exact_mod_cast one_le_probDegree_of_ne hε_pos.le (by linarith)
        (x := canonicalWeightVec n (b - 1)) (y := canonicalWeightVec n (ceilDiv3 n + 1))
        (by rw [spec_of_le _ hb1n] at ht; rw [spec_of_le _ hcn] at hf0; rw [ht, hf0]; decide)
    · have hb1n : n - (b - 1) ≤ n := by omega
      exact_mod_cast one_le_probDegree_of_ne hε_pos.le (by linarith)
        (x := canonicalWeightVec n (n - (b - 1))) (y := canonicalWeightVec n (ceilDiv3 n + 1))
        (by rw [spec_of_le _ hb1n] at ht; rw [spec_of_le _ hcn] at hf0; rw [ht, hf0]; decide)
  by_cases hn200 : n < 200
  · have hsum_le : Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε) ≤ 400 := by
      have hbn : (b : ℝ) ≤ 200 := by
        exact_mod_cast (boundedness_le_dim h).trans hn200.le
      have hln : Real.log (1 / ε) ≤ 200 := by
        have hnr : (n : ℝ) ≤ 200 := by exact_mod_cast hn200.le
        nlinarith
      have hsq : Real.sqrt ((b : ℝ) * Real.log (1 / ε)) ≤ 200 := by
        rw [show (200 : ℝ) = Real.sqrt (200 * 200) by
          rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    calc
      (1 / (400000000 * (p : ℝ) ^ 4)) *
          (Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))
        ≤ (1 / (400000000 * (p : ℝ) ^ 4)) * 400 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
      _ ≤ (probDegree F ε h : ℝ) := hpdeg1
  have hn_ge : 200 ≤ n := not_lt.mp hn200
  -- Orient `h` via input complement so `spec h₁ (n - b + 1) = true`
  have hwt_not : ∀ x : BitString n, weight (fun i ↦ !x i) = n - weight x := fun x ↦ by
    have hp' := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ x i = true)
    have hc' : univ.filter (fun i : Fin n ↦ ¬(x i = true)) =
        univ.filter (fun i : Fin n ↦ (!x i) = true) := by ext i; cases x i <;> simp
    rw [hc', card_univ, Fintype.card_fin] at hp'
    change weight x + weight (fun i ↦ !x i) = n at hp'; omega
  set h₁ : BooleanFunction n :=
    if spec h (n - (b - 1)) then h else fun x ↦ h (fun i ↦ !x i)
  have hh₁_sym : h₁.IsSymmetric := by
    dsimp [h₁]; split_ifs
    · exact hd.h_symm
    · intro x y hxy; exact hd.h_symm _ _ (by rw [hwt_not, hwt_not, hxy])
  have hh₁_deg : probDegree F ε h₁ = probDegree F ε h := by
    dsimp [h₁]; split_ifs
    · rfl
    · exact probDegree_comp_not hε_pos.le h
  have hh₁_zero : ∀ w, b ≤ w → w ≤ n - b → spec h₁ w = false := by
    intro w hw1 hw2
    have hwn : w ≤ n := by omega
    dsimp [h₁]; split_ifs
    · exact hb_bd w hw1 hw2
    · rw [spec_of_le _ hwn]
      rw [hd.h_symm _ (canonicalWeightVec n (n - w)) (by
        rw [hwt_not, weight_canonicalWeightVec hwn,
          weight_canonicalWeightVec (by omega)])]
      rw [← spec_of_le h (show n - w ≤ n by omega)]
      exact hb_bd (n - w) (by omega) (by omega)
  have hh₁_top : spec h₁ (n - b + 1) = true := by
    have hidx : n - (b - 1) = n - b + 1 := by omega
    have htn : n - b + 1 ≤ n := by omega
    have hb1n : b - 1 ≤ n := by omega
    dsimp [h₁]
    by_cases hs : spec h (n - (b - 1)) = true
    · simp only [hs, ↓reduceIte, ← hidx]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hb1 : spec h (b - 1) = true := by rcases hb_min with ht | ht <;> simp_all
      rw [spec_of_le _ htn]
      rw [hd.h_symm _ (canonicalWeightVec n (b - 1)) (by
        rw [hwt_not, weight_canonicalWeightVec htn, weight_canonicalWeightVec hb1n,
          show n - (n - b + 1) = b - 1 by omega])]
      rwa [← spec_of_le h hb1n]
  rw [← hh₁_deg]
  -- Case split on `ε ≤ 2^{-b / 1000}` vs `ε > 2^{-b / 1000}`
  by_cases hcase1 : ε ≤ (2 : ℝ) ^ (-(b : ℝ) / 1000)
  · have hb_le_L : (b : ℝ) ≤ 2000 * Real.log (1 / ε) := by
      rw [one_div, Real.log_inv]
      have hl := Real.log_le_log hε_pos hcase1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at hl
      have hlog2_hi : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      nlinarith
    have hsum_le : Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε) ≤
        51 * Real.log (1 / ε) := by
      have : Real.sqrt ((b : ℝ) * Real.log (1 / ε)) ≤ 50 * Real.log (1 / ε) := by
        rw [show 50 * Real.log (1 / ε) = Real.sqrt (2500 * Real.log (1 / ε) ^ 2) by
          rw [show 2500 * Real.log (1 / ε) ^ 2 = (50 * Real.log (1 / ε)) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    set m := (n + 3) / 4
    set a₀ := n - b + 1 - m
    have ha₀_le : a₀ ≤ n - m := by dsimp [a₀, m]; omega
    set H := symRestrict (show m ≤ n by omega) a₀ h₁
    have hH_eq : H = thr m m := by
      have hH_sym : H.IsSymmetric := isSymmetric_symRestrict _ ha₀_le hh₁_sym
      funext x
      have hwx : weight x ≤ m := by
        simpa [weight] using card_filter_le (univ : Finset (Fin m)) (fun i ↦ x i = true)
      rw [hH_sym _ (canonicalWeightVec m (weight x)) (weight_canonicalWeightVec hwx).symm]
      rw [← spec_of_le H hwx, spec_symRestrict _ ha₀_le hwx hh₁_sym]
      change _ = decide (m ≤ weight x)
      by_cases hwm : weight x = m
      · rw [hwm, show m + a₀ = n - b + 1 by dsimp [a₀, m]; omega, hh₁_top]
        simp
      · rw [hh₁_zero _ (by dsimp [a₀, m]; omega) (by dsimp [a₀, m]; omega)]
        simp [show ¬ (m ≤ weight x) by omega]
    have hthr_lbd : (1 / 4000000 : ℝ) * Real.log (1 / ε) ≤ (probDegree F ε h₁ : ℝ) := by
      have hrest_rel : IsSymRestriction h₁ H :=
        isSymRestriction_symRestrict (show m ≤ n by omega) ha₀_le h₁
      have hrest : ∀ δ ≥ 0, probDegree F δ (thr m m) ≤ probDegree F δ h₁ := fun δ hδ ↦ by
        rw [← hH_eq]; exact observation_pdeg_restriction F hδ hrest_rel
      by_cases hεm : (2 : ℝ) ^ (-(m : ℝ)) ≤ ε
      · have ht := lemma_thr_lbd F (n := m) (t := m) (by omega) le_rfl hεm hε_hi
        have hpos : 0 ≤ Real.sqrt ((min m (m + 1 - m) : ℕ) * Real.log (1 / ε)) :=
          Real.sqrt_nonneg _
        have hr : (probDegree F ε (thr m m) : ℝ) ≤ (probDegree F ε h₁ : ℝ) := by
          exact_mod_cast hrest ε hε_pos.le
        linarith
      · set ε₀ := (2 : ℝ) ^ (-(m : ℝ))
        have hε₀_13 : ε₀ ≤ 1 / 3 := by
          calc
            ε₀ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
                linarith)
            _ ≤ 1 / 3 := by norm_num
        have ht := lemma_thr_lbd F (n := m) (t := m) (by omega) le_rfl (ε := ε₀) le_rfl hε₀_13
        have hL₀ : Real.log (1 / ε) ≤ 4 * Real.log (1 / ε₀) := by
          have heq : Real.log (1 / ε₀) = (m : ℝ) * Real.log 2 := by
            dsimp [ε₀]; rw [one_div, Real.log_inv, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              Real.log_exp]; ring
          have : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show n ≤ 4 * m by omega)
          rw [heq]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        have hr : (probDegree F ε₀ (thr m m) : ℝ) ≤ (probDegree F ε h₁ : ℝ) := by
          exact_mod_cast (hrest ε₀ (by positivity)).trans
            (probDegree_antitone hε_pos.le (not_le.mp hεm).le h₁)
        linarith [Real.sqrt_nonneg ((min m (m + 1 - m) : ℕ) * Real.log (1 / ε₀))]
    calc
      (1 / (400000000 * (p : ℝ) ^ 4)) * (Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))
        ≤ (51 / (400000000 * (p : ℝ) ^ 4)) * Real.log (1 / ε) := by
          rw [show (51 : ℝ) / (400000000 * (p : ℝ) ^ 4) * Real.log (1 / ε) =
            (1 / (400000000 * (p : ℝ) ^ 4)) * (51 * Real.log (1 / ε)) by ring]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / 4000000 : ℝ) * Real.log (1 / ε) :=
          mul_le_mul_of_nonneg_right (div_le_div_iff₀ (by positivity) (by norm_num) |>.mpr
            (by nlinarith)) hlog_pos.le
      _ ≤ (probDegree F ε h₁ : ℝ) := hthr_lbd
  · -- Case 2: `ε > 2^{-b / 1000}`, so `log(1 / ε) < b / 1000`
    have hL_lt_b : Real.log (1 / ε) < (b : ℝ) / 1000 := by
      rw [one_div, Real.log_inv]
      have hl := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) (not_le.mp hcase1)
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at hl
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      nlinarith
    have hsum_le : Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε) ≤
        2 * Real.sqrt ((b : ℝ) * Real.log (1 / ε)) := by
      have : Real.log (1 / ε) ≤ Real.sqrt ((b : ℝ) * Real.log (1 / ε)) := by
        conv_lhs => rw [← Real.sqrt_sq hlog_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    by_cases hb100 : b < 100
    · have hsq : Real.sqrt ((b : ℝ) * Real.log (1 / ε)) ≤ 100 := by
        rw [show (100 : ℝ) = Real.sqrt (100 * 100) by
          rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
        have hbr : (b : ℝ) ≤ 100 := by exact_mod_cast hb100.le
        exact Real.sqrt_le_sqrt (by nlinarith)
      calc
        (1 / (400000000 * (p : ℝ) ^ 4)) *
            (Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))
          ≤ (1 / (400000000 * (p : ℝ) ^ 4)) * 200 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
        _ ≤ (probDegree F ε h₁ : ℝ) := by rwa [hh₁_deg]
    have hb_ge : 100 ≤ b := not_lt.mp hb100
    set M := 2 * b - 2
    have hMn : M ≤ n := by dsimp [M]; omega
    set H := symRestrict hMn (n - M) h₁
    have hH_sym : H.IsSymmetric := isSymmetric_symRestrict hMn le_rfl hh₁_sym
    obtain ⟨G, H', hGH'⟩ := exists_standardDecomp hH_sym
    have hG_per : b / 4 < symPeriod G := by
      by_contra hle
      set d := symPeriod G
      have hd1 : 1 ≤ d := symPeriod_pos G
      have hd_hi : d ≤ b / 4 := not_lt.mp hle
      have h1_mid : b - 1 ∈ middleInterval M :=
        mem_middleInterval_iff.mpr ⟨by dsimp [M]; omega, by dsimp [M]; omega⟩
      have h0_mid : b - 1 - d ∈ middleInterval M :=
        mem_middleInterval_iff.mpr ⟨by dsimp [M]; omega, by dsimp [M]; omega⟩
      have hG1 : spec G (b - 1) = true := by
        rw [hGH'.agree_middle _ h1_mid, spec_symRestrict hMn le_rfl (by omega) hh₁_sym,
          show b - 1 + (n - M) = n - b + 1 by dsimp [M]; omega]
        exact hh₁_top
      have hG0 : spec G (b - 1 - d) = false := by
        rw [hGH'.agree_middle _ h0_mid, spec_symRestrict hMn le_rfl (by omega) hh₁_sym]
        exact hh₁_zero _ (by dsimp [M]; omega) (by dsimp [M]; omega)
      have hper := spec_eq_spec_add_symPeriod G (i := b - 1 - d) (by omega)
      rw [show b - 1 - d + d = b - 1 by omega, hG0, hG1] at hper
      exact Bool.false_ne_true hper
    have hS_lt_G : Real.sqrt ((M : ℝ) * Real.log (1 / ε)) < (symPeriod G : ℝ) := by
      have h1 : Real.sqrt ((M : ℝ) * Real.log (1 / ε)) < (b : ℝ) / 5 := by
        rw [show (b : ℝ) / 5 = Real.sqrt ((b : ℝ) ^ 2 / 25) by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg b),
            show Real.sqrt 25 = 5 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        have hMr : (M : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (show M ≤ 2 * b by omega)
        have : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      have h2 : (b : ℝ) / 5 ≤ (symPeriod G : ℝ) := by
        have hbg : b ≤ 5 * symPeriod G := by omega
        have hbgr : (b : ℝ) ≤ 5 * (symPeriod G : ℝ) := by exact_mod_cast hbg
        linarith
      exact lt_of_lt_of_le h1 h2
    have hεM : (2 : ℝ) ^ (-(M : ℝ)) ≤ ε :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show b ≤ M by omega)
        linarith)) (not_le.mp hcase1).le
    have ha := lemma_aperiodic (F := F) hp hGH' hεM hε_hi hS_lt_G
    have hrest_rel : IsSymRestriction h₁ H := isSymRestriction_symRestrict hMn le_rfl h₁
    have hrest : (probDegree F ε H : ℝ) ≤ (probDegree F ε h₁ : ℝ) := by
      exact_mod_cast observation_pdeg_restriction F hε_pos.le hrest_rel
    have hbM : Real.sqrt ((b : ℝ) * Real.log (1 / ε)) ≤
        Real.sqrt ((M : ℝ) * Real.log (1 / ε)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show b ≤ M by omega)) hlog_pos.le)
    calc
      (1 / (400000000 * (p : ℝ) ^ 4)) *
          (Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))
        ≤ (1 / (200000000 * (p : ℝ) ^ 4)) * Real.sqrt ((M : ℝ) * Real.log (1 / ε)) := by
          rw [show (1 / (200000000 * (p : ℝ) ^ 4)) * Real.sqrt ((M : ℝ) * Real.log (1 / ε)) =
            (1 / (400000000 * (p : ℝ) ^ 4)) * (2 * Real.sqrt ((M : ℝ) * Real.log (1 / ε))) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith only [hsum_le, hbM]) (by positivity)
      _ ≤ (probDegree F ε h₁ : ℝ) := ha.trans hrest

/-- The exact 3-branch lower-bound expression of Theorem 4.3 (`thm:pdeglbd`, `main.tex:909–918`)
for a symmetric Boolean function `f ∈ sB_n` with standard decomposition `(g, h)`. -/
noncomputable def symPdegLowerBound (p n : ℕ) (g h : BooleanFunction n) (ε : ℝ) : ℝ := by
  classical
  let S := Real.sqrt ((n : ℝ) * Real.log (1 / ε))
  exact
    if 1 < symPeriod g ∧ ¬ ∃ a : ℕ, symPeriod g = p ^ a then
      S
    else if (∃ a : ℕ, symPeriod g = p ^ a) ∧ boundedness h = 0 then
      min S (symPeriod g : ℝ)
    else
      min S ((symPeriod g : ℝ) +
        Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))

/-- **Theorem 4.3 (`thm:pdeglbd`, `main.tex:905–920`, tight probabilistic degree lower bounds for
all symmetric Boolean functions over positive characteristic)**: over any field `F` of prime
characteristic `p`, for every `n : ℕ`, every nonconstant symmetric Boolean function `f ∈ sB_n`,
every standard decomposition `(g, h)` of `f`, and every `ε ∈ [2^{-n}, 1 / 3]`,
`pdeg_ε^F(f) ≥ c_p · symPdegLowerBound p n g h ε` with explicit positive constant
`c_p = 1 / (10^{25} p^{10})`. For constant `f` (`per(g) = 1 = p^0`, `B(h) = 0`), `pdeg_ε^F(f) = 0`;
see `not_theorem_pdeg_lbd_const` and `README.md` (`## Formalization Notes`). -/
theorem theorem_pdeg_lbd {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h)
    (hnonconst : ∃ x y : BitString n, f x ≠ f y)
    {ε : ℝ} (hε_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    (1 / (10 ^ 25 * (p : ℝ) ^ 10)) * symPdegLowerBound p n g h ε ≤
      (probDegree F ε f : ℝ) := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp6 : (1 : ℝ) ≤ (p : ℝ) ^ 6 := by
    have : (1 : ℝ) ^ 6 ≤ (p : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    linarith
  have hp10 : (p : ℝ) ^ 6 ≤ (p : ℝ) ^ 10 := by
    have h4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
      simpa using pow_le_pow_left₀ zero_le_one hp1 4
    have : (p : ℝ) ^ 10 = (p : ℝ) ^ 6 * (p : ℝ) ^ 4 := by ring
    nlinarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h0 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    simpa using Real.log_lt_log (by norm_num) h2e
  have hlog_le_n : Real.log (1 / ε) ≤ (n : ℝ) * Real.log 2 := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at this; linarith
  -- Small `n < 5`
  by_cases hn5 : n < 5
  · obtain ⟨x, y, hxy⟩ := hnonconst
    have h1 : (1 : ℝ) ≤ (probDegree F ε f : ℝ) := by
      exact_mod_cast one_le_probDegree_of_ne hε_pos.le (by linarith) hxy
    have hS5 : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ 5 := by
      rw [show (5 : ℝ) = Real.sqrt 25 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      have hn5r : (n : ℝ) ≤ 5 := by exact_mod_cast hn5.le
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hln5 : Real.log (1 / ε) ≤ 5 :=
        hlog_le_n.trans ((mul_le_of_le_one_right hn0 hlog2_lt.le).trans hn5r)
      exact Real.sqrt_le_sqrt (by nlinarith only [hn5r, hn0, hln5])
    have hlbd_le : symPdegLowerBound p n g h ε ≤ 5 := by
      unfold symPdegLowerBound; dsimp only
      change (if 1 < symPeriod g ∧ ¬∃ a, symPeriod g = p ^ a then _ else _) ≤ 5
      split_ifs
      · exact hS5
      · exact (min_le_left _ _).trans hS5
      · exact (min_le_left _ _).trans hS5
    calc
      (1 / (10 ^ 25 * (p : ℝ) ^ 10)) * symPdegLowerBound p n g h ε
        ≤ (1 / (10 ^ 25 * (p : ℝ) ^ 10)) * 5 :=
          mul_le_mul_of_nonneg_left hlbd_le (by positivity)
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
      _ ≤ (probDegree F ε f : ℝ) := h1
  have hn_ge : 5 ≤ n := not_lt.mp hn5
  have hweak_both := lemma_pdeg_f_weak (F := F) hp hd hnonconst hε_lo hε_hi
  set S := Real.sqrt ((n : ℝ) * Real.log (1 / ε))
  unfold symPdegLowerBound; dsimp only
  change _ * (if 1 < symPeriod g ∧ ¬∃ a, symPeriod g = p ^ a then S else _) ≤ _
  -- Branch 1: `per(g) > 1` and not a power of `p`
  by_cases hb1 : 1 < symPeriod g ∧ ¬ ∃ a : ℕ, symPeriod g = p ^ a
  · rw [ite_eq_left_iff.mpr (absurd hb1)]
    exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      (Real.sqrt_nonneg _)).trans (hweak_both.1 hb1.2)
  rw [ite_eq_right_iff.mpr (fun h_if ↦ absurd h_if hb1)]
  have hpow : ∃ a : ℕ, symPeriod g = p ^ a := by
    by_contra hnp
    have hgt1 : 1 < symPeriod g := by
      have hge := symPeriod_pos g
      have hne : symPeriod g ≠ 1 := fun h1 ↦ hnp ⟨0, by simp [h1]⟩
      omega
    exact hb1 ⟨hgt1, hnp⟩
  have hweak := hweak_both.2 hpow
  -- Branch 2: `per(g)` is a power of `p` and `B(h) = 0`
  by_cases hb2 : (∃ a : ℕ, symPeriod g = p ^ a) ∧ boundedness h = 0
  · rw [ite_eq_left_iff.mpr (absurd hb2), min_comm]
    exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
      (le_min (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).trans hweak
  rw [ite_eq_right_iff.mpr (fun h_if ↦ absurd h_if hb2)]
  -- Branch 3: `per(g) = p^a` and `B(h) ≥ 1`
  obtain ⟨a, ha⟩ := hpow
  have hBh_pos : 1 ≤ boundedness h := by
    have : boundedness h ≠ 0 := fun h0 ↦ hb2 ⟨⟨a, ha⟩, h0⟩
    omega
  by_cases hper_big : S ≤ (symPeriod g : ℝ)
  · rw [min_eq_right hper_big] at hweak
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
        (Real.sqrt_nonneg _)).trans hweak)
  have hper_lt : (symPeriod g : ℝ) < S := not_le.mp hper_big
  rw [min_eq_left hper_lt.le] at hweak
  have hlbd_h := lemma_pdeg_h (F := F) hp hn_ge hd hBh_pos hε_lo hε_hi
  -- Combine via `pdeg_ε(f) ≥ c · (per(g) + pdeg_ε(h))` (`main.tex:1197–1207`)
  have hcomb : (1 / (2 * 10 ^ 16 * (p : ℝ) ^ 6)) *
      ((symPeriod g : ℝ) + (probDegree F ε h : ℝ)) ≤ (probDegree F ε f : ℝ) := by
    by_cases h4 : probDegree F ε h ≤ 4 * symPeriod g
    · have hr : (probDegree F ε h : ℝ) ≤ 4 * (symPeriod g : ℝ) := by exact_mod_cast h4
      calc
        (1 / (2 * 10 ^ 16 * (p : ℝ) ^ 6)) * ((symPeriod g : ℝ) + (probDegree F ε h : ℝ))
          ≤ (1 / (4 * 10 ^ 15 * (p : ℝ) ^ 6)) * (symPeriod g : ℝ) := by
            have : (0 : ℝ) < 1 / (2 * 10 ^ 16 * (p : ℝ) ^ 6) := by positivity
            rw [show 1 / (4 * 10 ^ 15 * (p : ℝ) ^ 6) =
              5 * (1 / (2 * 10 ^ 16 * (p : ℝ) ^ 6)) by ring]
            nlinarith
        _ ≤ (1 / (3 * 10 ^ 15 * (p : ℝ) ^ 6)) * (symPeriod g : ℝ) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by nlinarith))
              (Nat.cast_nonneg _)
        _ ≤ (probDegree F ε f : ℝ) := hweak
    · -- `h = f ⊕ g`, so `pdeg_ε(h) ≤ 2 (pdeg_{ε/2}(f) + pdeg_{ε/2}(g)) ≤ 260 pdeg_ε(f) + 2 per(g)`
      have hgt : 4 * (symPeriod g : ℝ) < (probDegree F ε h : ℝ) := by exact_mod_cast not_le.mp h4
      have hg_ubd : probDegree F (ε / 2) g ≤ symPeriod g := by
        obtain ⟨Q, _, hQdeg, hQev⟩ := exists_periodic_prime_pow_poly F hp (ℓ := a)
          (g := g) (s := spec g) (fun x ↦ (spec_weight_eq hd.g_symm x).symm)
          (fun i hi ↦ ha ▸ spec_eq_spec_add_symPeriod g (ha.symm ▸ hi))
        exact probDegree_le_of_approximates (P := ProbPoly.pure Q)
          ((ProbPoly.degree_pure Q).le.trans (hQdeg.trans (by omega)))
          (ProbPoly.approximates_pure hQev (by positivity))
      let xor2 : BooleanFunction 2 := fun y ↦ xor (y 0) (y 1)
      have hxor_deg : probDegree F 0 xor2 ≤ 2 := by
        let Qx : MvPolynomial (Fin 2) F := X 0 + X 1 - C 2 * (X 0 * X 1)
        have hQd : Qx.totalDegree ≤ 2 := by
          dsimp [Qx]; rw [sub_eq_add_neg]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))
          · rw [totalDegree_neg]
            refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]
            exact (totalDegree_mul _ _).trans (by simp)
        refine probDegree_le_of_approximates (P := ProbPoly.pure Qx)
          ((ProbPoly.degree_pure Qx).le.trans hQd)
          (ProbPoly.approximates_pure (fun y ↦ ?_) le_rfl)
        dsimp [Qx, xor2]
        cases h0 : y 0 <;> cases h1 : y 1 <;> simp [h0, h1, bitVal]; ring
      have hh_eq : h = fun x ↦ xor2 (fun j : Fin 2 ↦ if j = 0 then f x else g x) := by
        funext x; rw [hd.h_eq, boolXor_apply]; rfl
      have hcomp := probDegree_comp_le F (k := 2) (m := n)
        xor2 (fun j : Fin 2 ↦ if j = 0 then f else g) (ε := 0) (δ := ε / 2) le_rfl (by positivity)
      have hsup_le : univ.sup (fun j : Fin 2 ↦ probDegree F (ε / 2) (if j = 0 then f else g)) ≤
          probDegree F (ε / 2) f + probDegree F (ε / 2) g := by
        refine Finset.sup_le fun j _ ↦ ?_
        fin_cases j <;> simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero]
        · exact Nat.le_add_right _ _
        · exact Nat.le_add_left _ _
      have hh_le : probDegree F ε h ≤ 260 * probDegree F ε f + 2 * symPeriod g := by
        have h1 : probDegree F ε h ≤ 2 * (probDegree F (ε / 2) f + probDegree F (ε / 2) g) := by
          rw [hh_eq]
          refine (probDegree_antitone (by positivity) (show 0 + (2 : ℝ) * (ε / 2) ≤ ε by linarith)
            _).trans (hcomp.trans (Nat.mul_le_mul hxor_deg hsup_le))
        have hf2 := probDegree_half_le F hε_pos hε_hi f
        omega
      have hh_r : (probDegree F ε h : ℝ) ≤
          260 * (probDegree F ε f : ℝ) + 2 * (symPeriod g : ℝ) := by exact_mod_cast hh_le
      calc
        (1 / (2 * 10 ^ 16 * (p : ℝ) ^ 6)) * ((symPeriod g : ℝ) + (probDegree F ε h : ℝ))
          ≤ (1 / 650 : ℝ) * ((symPeriod g : ℝ) + (probDegree F ε h : ℝ)) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
              (by positivity)
        _ ≤ (probDegree F ε f : ℝ) := by linarith
  have hsum : (1 / (400000000 * (p : ℝ) ^ 4)) *
      ((symPeriod g : ℝ) +
        Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε)) ≤
      (symPeriod g : ℝ) + (probDegree F ε h : ℝ) := by
    have : (1 / (400000000 * (p : ℝ) ^ 4)) * (symPeriod g : ℝ) ≤ (symPeriod g : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _)
        ((div_le_one (by positivity)).mpr (by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
          have : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by simpa using pow_le_pow_left₀ zero_le_one hp1 4
          linarith))
    linarith
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
  calc
    (1 / (10 ^ 25 * (p : ℝ) ^ 10)) *
        ((symPeriod g : ℝ) +
          Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))
      ≤ (1 / (2 * 10 ^ 16 * (p : ℝ) ^ 6)) * ((1 / (400000000 * (p : ℝ) ^ 4)) *
          ((symPeriod g : ℝ) +
            Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))) := by
        have hlog_nn : 0 ≤ Real.log (1 / ε) :=
          Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith only [hε_hi]))
        rw [← mul_assoc, one_div_mul_one_div]
        refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_)
          (by positivity)
        rw [show 2 * 10 ^ 16 * (p : ℝ) ^ 6 * (400000000 * (p : ℝ) ^ 4) =
          (8 * 10 ^ 24) * (p : ℝ) ^ 10 by ring]
        have : (0 : ℝ) < (p : ℝ) ^ 10 := by positivity
        linarith
    _ ≤ (1 / (2 * 10 ^ 16 * (p : ℝ) ^ 6)) * ((symPeriod g : ℝ) + (probDegree F ε h : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (probDegree F ε f : ℝ) := hcomb

/-- Counterexample showing that for every constant symmetric Boolean function `f ∈ sB_n` (`n ≥ 1`),
`symPdegLowerBound p n g h ε = 1` whereas `pdeg_ε^F(f) = 0`; see `README.md`
(`## Formalization Notes`). -/
theorem not_theorem_pdeg_lbd_const (F : Type*) [Field F] (p : ℕ)
    {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε_lo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    ∃ f g h : BooleanFunction n,
      IsStandardDecomp f g h ∧
      ¬ (c * symPdegLowerBound p n g h ε ≤ (probDegree F ε f : ℝ)) := by
  classical
  obtain ⟨f, g, h, hd, hpow, hB0, hnot⟩ := not_lemma_pdeg_f_weak_const F p hc hn hε_lo hε_hi
  refine ⟨f, g, h, hd, ?_⟩
  unfold symPdegLowerBound; dsimp only
  change ¬(c * (if 1 < symPeriod g ∧ ¬∃ a, symPeriod g = p ^ a then _ else _) ≤ _)
  rw [ite_eq_right_iff.mpr (fun h_if ↦ absurd h_if (fun h1 ↦ h1.2 hpow)),
    ite_eq_left_iff.mpr (absurd ⟨hpow, hB0⟩), min_comm]
  exact hnot

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_pdeg_lbd` across all
symmetric Boolean functions over any field `F` and parameter `p`: on `n = 12` variables
with `ε = 1 / 4 ∈ [2^{-12}, 1 / 3]`, the exact threshold `f = EThr_{12}^1` is nonconstant and
symmetric with a genuine standard decomposition `(g, h)` having `B(h) = 2 ≥ 1` and
`pdeg_{1/4}^F(f) ≥ 1`. -/
theorem theorem_pdeg_lbd_nonvacuous (F : Type*) [Field F] (p : ℕ) :
    let n := 12
    let ε : ℝ := 1 / 4
    let f : BooleanFunction n := ethr n 1
    (2 : ℝ) ^ (-(n : ℝ)) ≤ ε ∧ ε ≤ 1 / 3 ∧ f.IsSymmetric ∧
    (∃ x y : BitString n, f x ≠ f y) ∧
    ∃ g h : BooleanFunction n,
      IsStandardDecomp f g h ∧ 1 ≤ boundedness h ∧
      0 < symPdegLowerBound p n g h ε ∧ 1 ≤ probDegree F ε f := by
  classical
  intro n ε f
  have hlo : (2 : ℝ) ^ (-(n : ℝ)) ≤ ε := by dsimp [n, ε]; norm_num
  have hhi : ε ≤ 1 / 3 := by dsimp [ε]; norm_num
  have hsym : f.IsSymmetric := isSymmetric_ethr 12 1
  have hnc : ∃ x y : BitString n, f x ≠ f y :=
    ⟨canonicalWeightVec 12 1, canonicalWeightVec 12 0, by
      dsimp [f, n]; rw [ethr_canonicalWeightVec (by omega), ethr_canonicalWeightVec (by omega)]
      decide⟩
  obtain ⟨g, h, hd⟩ := exists_standardDecomp hsym
  have hg0 : ∀ w ≤ 12, spec g w = false := by
    have hper1 : symPeriod g = 1 := by
      refine le_antisymm ((hd.min_period (fun _ ↦ false) (fun _ _ _ ↦ rfl) fun w hw ↦ ?_).trans
        (symPeriod_le ⟨le_rfl, fun i _ ↦ by simp⟩))
        (symPeriod_pos g)
      have hw' := mem_middleInterval_iff.mp hw
      have hw_gt : 1 < w := by dsimp [n] at hw'; omega
      have hwn : w ≤ 12 := by dsimp [n] at hw'; omega
      have hf_w : spec f w = false := by
        rw [show f = ethr 12 1 from rfl, spec_ethr hwn]; exact decide_eq_false (by omega)
      exact (spec_false w).trans hf_w.symm
    intro w hw
    have h05 : spec g 5 = spec g 0 := by
      have h5m := spec_eq_spec_mod_symPeriod g (show 5 ≤ 12 by omega)
      rwa [hper1, Nat.mod_one] at h5m
    rw [spec_eq_spec_mod_symPeriod g hw, hper1, Nat.mod_one, ← h05]
    have h5 := hd.agree_middle 5
      (mem_middleInterval_iff.mpr ⟨by dsimp [n]; omega, by dsimp [n]; omega⟩)
    rw [h5, show f = ethr 12 1 from rfl, spec_ethr (show 5 ≤ 12 by omega)]; decide
  have hBh : 1 ≤ boundedness h := by
    by_contra h0
    have hbd : IsKBounded 12 h 0 := by
      have : boundedness h = 0 := by omega
      simpa [this] using isKBounded_boundedness h
    have hh15 := hbd 1 5 (by omega) (by omega) (by omega) (by omega)
    have hh5 : spec h 5 = false :=
      hd.spec_h_middle_eq_false
        (mem_middleInterval_iff.mpr ⟨by dsimp [n]; omega, by dsimp [n]; omega⟩)
    have hh1 : spec h 1 = true := by
      rw [hd.h_eq, spec_boolXor f g (show 1 ≤ 12 by omega), hg0 1 (by omega),
        show f = ethr 12 1 from rfl, spec_ethr (show 1 ≤ 12 by omega)]
      decide
    exact Bool.false_ne_true (hh5.symm.trans (hh15.symm.trans hh1))
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by dsimp [ε]; norm_num)
  have hpos_lbd : 0 < symPdegLowerBound p n g h ε := by
    unfold symPdegLowerBound; dsimp only
    change 0 < (if 1 < symPeriod g ∧ ¬∃ a, symPeriod g = p ^ a then _ else _)
    have hS : 0 < Real.sqrt ((n : ℝ) * Real.log (1 / ε)) :=
      Real.sqrt_pos.mpr (by dsimp [n]; positivity)
    have hp' : 0 < (symPeriod g : ℝ) := Nat.cast_pos.mpr (symPeriod_pos g)
    split_ifs
    · exact hS
    · exact lt_min hS hp'
    · exact lt_min hS (by positivity)
  have hpdeg : 1 ≤ probDegree F ε f := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact one_le_probDegree_of_ne (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num) hxy
  exact ⟨hlo, hhi, hsym, hnc, g, h, hd, hBh, hpos_lbd, hpdeg⟩

end Papers.arxiv_2202_04982
