module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.Spectra
public import Papers.arxiv_2208_00910.SphericalFunctions
public import Papers.arxiv_2208_00910.GeneralizedHitting

import Mathlib.Analysis.Complex.Exponential

/-!
# Semi-Homogeneous Eigenvalue Map and Inverse Formula

Formalization of Section 8.2 eigenvalue-map identities of Casadio Tarabusi and Picardello
(`arXiv:2208.00910v2`) under standard Lean axioms:

1. Hyperbolic cosine representation `semihomEigenvalueSq_eq_cosh`
   (`eq:the_semihomogeneous_eigenvalue_map_squared`).
2. Exact complex zero locus `semihomEigenvalueSq_eq_zero_iff` and open-strip containment
   `semihomEigenvalueSq_zero_re_mem_Ioo`.
3. Explicit logarithmic branch `semihomInvEigenvalueMap` and exact right-inverse identity
   `semihomEigenvalueSq_semihomInvEigenvalueMap`
   (`eq:the_semihomoheneous_inverses-of_the_eigenvalue_map`).
4. Band-endpoint characterizations `hitProdB = ±1` in terms of `z`
   (`eq:B(gamma)=+-1_n_terms_of_z`) and two-root fundamental-strip multiplicity
   `exists_two_strip_roots_semihomEigenvalueSq`.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
Section 8.2 (`eq:the_semihomogeneous_eigenvalue_map_squared`,
`eq:the_semihomoheneous_inverses-of_the_eigenvalue_map`, `eq:B(gamma)=+-1_n_terms_of_z`).
-/

public section

namespace Papers.arxiv_2208_00910

section EigenvalueMapGeometry

private lemma qmean_ne_zero_c' {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'

private lemma one_lt_qmean_geom {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    1 < qmean qPlus qMinus := by
  rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
  exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus (zero_lt_one.trans hm))

private lemma log_qmean_eq_half_add {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    2 * Complex.log (qmean qPlus qMinus : ℂ) =
      Complex.log ((qPlus : ℂ) * (qMinus : ℂ)) := by
  have hp_pos : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have hm_pos : (0 : ℝ) < qMinus := Nat.cast_pos.mpr hm
  have hqm_pos := qmean_pos hp hm
  have hlog : 2 * Real.log (qmean qPlus qMinus) = Real.log ((qPlus : ℝ) * (qMinus : ℝ)) := by
    rw [show (2 : ℝ) * Real.log (qmean qPlus qMinus) =
        ((2 : ℕ) : ℝ) * Real.log (qmean qPlus qMinus) by norm_num,
      ← Real.log_pow, qmean_sq]
  rw [← Complex.ofReal_log hqm_pos.le, show ((qPlus : ℂ) * (qMinus : ℂ)) =
      (((qPlus : ℝ) * (qMinus : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (mul_pos hp_pos hm_pos).le]
  exact_mod_cast hlog

private lemma cpow_two_mul_qmean_eq_add_sub_one {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) (z : ℂ) :
    (qmean qPlus qMinus : ℂ) ^ (2 * z) + (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) =
      2 * (qmean qPlus qMinus : ℂ) *
        Complex.cosh (Complex.log ((qPlus : ℂ) * qMinus) * (z - 1 / 2)) := by
  have hqm0 := qmean_ne_zero_c' hp hm
  have hlog := log_qmean_eq_half_add hp hm
  have hexp_log : Complex.exp (Complex.log (qmean qPlus qMinus : ℂ)) = (qmean qPlus qMinus : ℂ) :=
    Complex.exp_log hqm0
  have hexp_pos : Complex.exp (Complex.log ((qPlus : ℂ) * qMinus) * (z - 1 / 2)) =
      (qmean qPlus qMinus : ℂ) ^ (2 * z) / (qmean qPlus qMinus : ℂ) := by
    rw [← hlog, show 2 * Complex.log (qmean qPlus qMinus : ℂ) * (z - 1 / 2) =
        Complex.log (qmean qPlus qMinus : ℂ) * (2 * z) -
          Complex.log (qmean qPlus qMinus : ℂ) by ring,
      Complex.exp_sub, hexp_log, Complex.cpow_def_of_ne_zero hqm0]
  have hexp_neg : Complex.exp (-(Complex.log ((qPlus : ℂ) * qMinus) * (z - 1 / 2))) =
      (qmean qPlus qMinus : ℂ) ^ (2 * (1 - z)) / (qmean qPlus qMinus : ℂ) := by
    rw [← hlog, show -(2 * Complex.log (qmean qPlus qMinus : ℂ) * (z - 1 / 2)) =
        Complex.log (qmean qPlus qMinus : ℂ) * (2 * (1 - z)) -
          Complex.log (qmean qPlus qMinus : ℂ) by ring,
      Complex.exp_sub, hexp_log, Complex.cpow_def_of_ne_zero hqm0]
  rw [Complex.cosh, hexp_pos, hexp_neg]
  field_simp [hqm0]

/-- Hyperbolic cosine form of the squared semi-homogeneous eigenvalue map
(`eq:the_semihomogeneous_eigenvalue_map_squared`). -/
theorem semihomEigenvalueSq_eq_cosh {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (z : ℂ) :
    semihomEigenvalueSq qPlus qMinus z =
      ((qPlus : ℂ) + (qMinus : ℂ) +
          2 * (qmean qPlus qMinus : ℂ) *
            Complex.cosh (Complex.log ((qPlus : ℂ) * qMinus) * (z - 1 / 2))) /
        (((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1)) := by
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  rw [semihomEigenvalueSq_eq_halvedLaplacianGammaPlus hp hm z, halvedLaplacianGammaPlus_def,
    cpow_two_mul_qmean_eq_add_sub_one hp hm z]
  field_simp [hm0, hp1, hm1]
  ring

/-- Exact complex zero locus of `semihomEigenvalueSq qPlus qMinus z` (`L2683`). -/
theorem semihomEigenvalueSq_eq_zero_iff {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    (z : ℂ) :
    semihomEigenvalueSq qPlus qMinus z = 0 ↔
      ∃ k : ℤ, ∃ s : Bool,
        z = 1 / 2 +
          ((if s then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
              (Complex.log (qPlus : ℂ) - Complex.log (qMinus : ℂ)) +
            (2 * (k : ℂ) + 1) * Real.pi * Complex.I) /
            (Complex.log (qPlus : ℂ) + Complex.log (qMinus : ℂ)) := by
  have hp0 : (qPlus : ℂ) ≠ 0 := by exact_mod_cast (by omega : qPlus ≠ 0)
  have hm0 : (qMinus : ℂ) ≠ 0 := by exact_mod_cast (by omega : qMinus ≠ 0)
  have hden : ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero qPlus)
      (by exact_mod_cast Nat.succ_ne_zero qMinus)
  have hlog_pos : 0 < Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) :=
    add_pos (Real.log_pos (by exact_mod_cast hp)) (Real.log_pos (by exact_mod_cast hm))
  have hlog_sum_ne : Complex.log (qPlus : ℂ) + Complex.log (qMinus : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg qPlus),
      ← Complex.ofReal_log (Nat.cast_nonneg qMinus), ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  have hpair : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 →
      (a ^ z + b ^ (1 - z) = 0 ↔
        ∃ k : ℤ, z * (Complex.log a + Complex.log b) =
          Complex.log b + (2 * (k : ℂ) + 1) * Real.pi * Complex.I) := by
    intro a b ha hb
    rw [add_eq_zero_iff_eq_neg, Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero hb,
      show -Complex.exp (Complex.log b * (1 - z)) =
          Complex.exp (Complex.log b * (1 - z) + Real.pi * Complex.I) by
        rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring,
      Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linear_combination hk
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; linear_combination hk
  rw [semihomEigenvalueSq_def, div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    hpair hp0 hm0, hpair hm0 hp0]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨k, false, ?_⟩
      apply mul_right_cancel₀ hlog_sum_ne
      rw [add_mul, div_mul_cancel₀ _ hlog_sum_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linear_combination hk
    · refine ⟨k, true, ?_⟩
      apply mul_right_cancel₀ hlog_sum_ne
      rw [add_mul, div_mul_cancel₀ _ hlog_sum_ne]
      simp only [↓reduceIte]
      linear_combination hk
  · rintro ⟨k, false | true, rfl⟩
    · left; refine ⟨k, ?_⟩
      rw [add_mul, div_mul_cancel₀ _ hlog_sum_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · right; refine ⟨k, ?_⟩
      rw [add_mul, add_comm (Complex.log (qMinus : ℂ)) (Complex.log (qPlus : ℂ)),
        div_mul_cancel₀ _ hlog_sum_ne]
      simp only [↓reduceIte]; ring

/-- Every root of `semihomEigenvalueSq qPlus qMinus z = 0` lies in the open strip
`{0 < z.re < 1}` (`L2683`). -/
theorem semihomEigenvalueSq_zero_re_mem_Ioo {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {z : ℂ} (hz : semihomEigenvalueSq qPlus qMinus z = 0) : 0 < z.re ∧ z.re < 1 := by
  obtain ⟨k, s, rfl⟩ := (semihomEigenvalueSq_eq_zero_iff hp hm z).mp hz
  have hlp : 0 < Real.log (qPlus : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hlm : 0 < Real.log (qMinus : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hsum_pos : 0 < Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) := add_pos hlp hlm
  have hlsum : (Complex.log (qPlus : ℂ) + Complex.log (qMinus : ℂ)) =
      ((Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg qPlus),
      ← Complex.ofReal_log (Nat.cast_nonneg qMinus), ← Complex.ofReal_add]
  have hldiff : (Complex.log (qPlus : ℂ) - Complex.log (qMinus : ℂ)) =
      ((Real.log (qPlus : ℝ) - Real.log (qMinus : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg qPlus),
      ← Complex.ofReal_log (Nat.cast_nonneg qMinus), ← Complex.ofReal_sub]
  have h12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hre_num : ∀ c : ℝ,
      (((c : ℂ) * ((Real.log (qPlus : ℝ) - Real.log (qMinus : ℝ) : ℝ) : ℂ) +
        (2 * (k : ℂ) + 1) * Real.pi * Complex.I)).re =
        c * (Real.log (qPlus : ℝ) - Real.log (qMinus : ℝ)) := fun c ↦ by
    have him : ((2 * (k : ℂ) + 1) * Real.pi * Complex.I).re = 0 := by
      have hk : (2 * (k : ℂ) + 1) * Real.pi = (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) := by
        push_cast; ring
      rw [hk, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, him, add_zero]
  rw [hlsum, hldiff]
  cases s
  · have hzre :
        (1 / 2 + ((if false then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
            ((Real.log (qPlus : ℝ) - Real.log (qMinus : ℝ) : ℝ) : ℂ) +
            (2 * (k : ℂ) + 1) * Real.pi * Complex.I) /
            ((Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) : ℝ) : ℂ)).re =
          Real.log (qMinus : ℝ) / (Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ)) := by
      rw [ite_eq_right Bool.false_ne_true, Complex.add_re, h12, Complex.div_ofReal_re,
        show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, hre_num]
      field_simp [hsum_pos.ne']; ring
    rw [hzre]
    exact ⟨div_pos hlm hsum_pos, (div_lt_one hsum_pos).mpr (by linarith)⟩
  · have hzre :
        (1 / 2 + ((if true then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) *
            ((Real.log (qPlus : ℝ) - Real.log (qMinus : ℝ) : ℝ) : ℂ) +
            (2 * (k : ℂ) + 1) * Real.pi * Complex.I) /
            ((Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ) : ℝ) : ℂ)).re =
          Real.log (qPlus : ℝ) / (Real.log (qPlus : ℝ) + Real.log (qMinus : ℝ)) := by
      rw [ite_eq_left rfl, Complex.add_re, h12, Complex.div_ofReal_re,
        show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, hre_num]
      field_simp [hsum_pos.ne']; ring
    rw [hzre]
    exact ⟨div_pos hlp hsum_pos, (div_lt_one hsum_pos).mpr (by linarith)⟩

/-- Explicit branch of the inverse eigenvalue map `z(γ)`
(`eq:the_semihomoheneous_inverses-of_the_eigenvalue_map`). -/
noncomputable def semihomInvEigenvalueMap (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (Complex.log
        ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) +
            cutRoot qPlus qMinus γ) / 2) /
      Complex.log (qmean qPlus qMinus : ℂ))

/-- Definitional unfolding of `semihomInvEigenvalueMap`. -/
theorem semihomInvEigenvalueMap_def (qPlus qMinus : ℕ) (γ : ℂ) :
    semihomInvEigenvalueMap qPlus qMinus γ =
      (1 / 2 : ℂ) *
        (Complex.log
            ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) +
                cutRoot qPlus qMinus γ) / 2) /
          Complex.log (qmean qPlus qMinus : ℂ)) := by rfl

/-- Exact right-inverse property of `semihomInvEigenvalueMap`:
`γ(z(γ))^2 = γ^2` for all `γ : ℂ` when `1 < qPlus` and `1 < qMinus`. -/
theorem semihomEigenvalueSq_semihomInvEigenvalueMap {qPlus qMinus : ℕ} (hp : 1 < qPlus)
    (hm : 1 < qMinus) (γ : ℂ) :
    semihomEigenvalueSq qPlus qMinus (semihomInvEigenvalueMap qPlus qMinus γ) = γ ^ 2 := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm_gt1 : 1 < qmean qPlus qMinus := one_lt_qmean_geom hp hm
  have hqm0 : (qmean qPlus qMinus : ℂ) ≠ 0 := qmean_ne_zero_c' hp0 hm0
  have hlog_pos : 0 < Real.log (qmean qPlus qMinus) := Real.log_pos hqm_gt1
  have hlog_ne : Complex.log (qmean qPlus qMinus : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (zero_lt_one.trans hqm_gt1).le]
    exact Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  have hmul := hitProdB_mul_tilde hp0 hm0 γ
  have hBtilde0 : hitProdBTilde qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hw_eq : (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) +
      cutRoot qPlus qMinus γ) / 2 =
      (qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ := by
    rw [hitProdBTilde_eq]; field_simp [hqm0]
  have hw_ne : (qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ ≠ 0 :=
    mul_ne_zero hqm0 hBtilde0
  have hpow1 : (qmean qPlus qMinus : ℂ) ^ (2 * semihomInvEigenvalueMap qPlus qMinus γ) =
      (qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ := by
    rw [semihomInvEigenvalueMap_def, hw_eq, Complex.cpow_def_of_ne_zero hqm0]
    have hexp : Complex.log (qmean qPlus qMinus : ℂ) *
        (2 * ((1 / 2 : ℂ) * (Complex.log ((qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ) /
          Complex.log (qmean qPlus qMinus : ℂ)))) =
        Complex.log ((qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ) := by
      field_simp [hlog_ne]
    rw [hexp, Complex.exp_log hw_ne]
  have hpow2 : (qmean qPlus qMinus : ℂ) ^ (2 * (1 - semihomInvEigenvalueMap qPlus qMinus γ)) =
      (qmean qPlus qMinus : ℂ) * hitProdB qPlus qMinus γ := by
    have hadd : (qmean qPlus qMinus : ℂ) ^ (2 * semihomInvEigenvalueMap qPlus qMinus γ) *
        (qmean qPlus qMinus : ℂ) ^ (2 * (1 - semihomInvEigenvalueMap qPlus qMinus γ)) =
        (qmean qPlus qMinus : ℂ) ^ (2 : ℕ) := by
      rw [← Complex.cpow_add _ _ hqm0, show 2 * semihomInvEigenvalueMap qPlus qMinus γ +
          2 * (1 - semihomInvEigenvalueMap qPlus qMinus γ) = (2 : ℕ) by push_cast; ring,
        Complex.cpow_natCast]
    rw [hpow1] at hadd
    apply mul_left_cancel₀ hw_ne
    calc (qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ *
          (qmean qPlus qMinus : ℂ) ^ (2 * (1 - semihomInvEigenvalueMap qPlus qMinus γ))
        = (qmean qPlus qMinus : ℂ) ^ 2 := hadd
      _ = (qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ *
          ((qmean qPlus qMinus : ℂ) * hitProdB qPlus qMinus γ) := by
          have := hitProdB_mul_tilde hp0 hm0 γ
          linear_combination -(qmean qPlus qMinus : ℂ) ^ 2 * this
  have hsum := hitProdB_add_tilde qPlus qMinus γ
  have hΓ : (qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ +
      (qmean qPlus qMinus : ℂ) * hitProdB qPlus qMinus γ =
      gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) := by
    rw [show (qmean qPlus qMinus : ℂ) * hitProdBTilde qPlus qMinus γ +
        (qmean qPlus qMinus : ℂ) * hitProdB qPlus qMinus γ =
        (qmean qPlus qMinus : ℂ) * (hitProdB qPlus qMinus γ + hitProdBTilde qPlus qMinus γ) by
      ring, hsum, deltaParam_def, gammaSqParam_def]
    field_simp [hqm0]
  rw [semihomEigenvalueSq_eq_halvedLaplacianGammaPlus hp0 hm0, halvedLaplacianGammaPlus_def,
    hpow1, hpow2, hΓ, gammaSqParam_def]
  have hp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  field_simp [hm0.ne', hp1, hm1]
  ring

private lemma qmean_cpow_two_sub_one_eq_iff {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    (z : ℂ) :
    ((qmean qPlus qMinus : ℂ) ^ (2 * z - 1) = 1 ↔
        ∃ k : ℤ, z = 1 / 2 + (k : ℂ) * Real.pi * Complex.I /
          Complex.log (qmean qPlus qMinus : ℂ)) ∧
      ((qmean qPlus qMinus : ℂ) ^ (2 * z - 1) = -1 ↔
        ∃ k : ℤ, z = 1 / 2 + ((k : ℂ) + 1 / 2) * Real.pi * Complex.I /
          Complex.log (qmean qPlus qMinus : ℂ)) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm_gt1 : 1 < qmean qPlus qMinus := one_lt_qmean_geom hp hm
  have hqm0 : (qmean qPlus qMinus : ℂ) ≠ 0 := qmean_ne_zero_c' hp0 hm0
  have hlog_pos : 0 < Real.log (qmean qPlus qMinus) := Real.log_pos hqm_gt1
  have hlog_ne : Complex.log (qmean qPlus qMinus : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (zero_lt_one.trans hqm_gt1).le]
    exact Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  constructor
  · rw [Complex.cpow_def_of_ne_zero hqm0, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      apply mul_right_cancel₀ hlog_ne
      rw [add_mul, div_mul_cancel₀ _ hlog_ne]
      linear_combination (1 / 2 : ℂ) * hk
    · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩
      rw [show 2 * (1 / 2 + (k : ℂ) * Real.pi * Complex.I /
          Complex.log (qmean qPlus qMinus : ℂ)) - 1 =
          2 * (k : ℂ) * Real.pi * Complex.I / Complex.log (qmean qPlus qMinus : ℂ) by ring,
        mul_div_cancel₀ _ hlog_ne]
      ring
  · rw [Complex.cpow_def_of_ne_zero hqm0,
      show (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) from Complex.exp_pi_mul_I.symm,
      Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      apply mul_right_cancel₀ hlog_ne
      rw [add_mul, div_mul_cancel₀ _ hlog_ne]
      linear_combination (1 / 2 : ℂ) * hk
    · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩
      rw [show 2 * (1 / 2 + ((k : ℂ) + 1 / 2) * Real.pi * Complex.I /
          Complex.log (qmean qPlus qMinus : ℂ)) - 1 =
          (2 * (k : ℂ) + 1) * Real.pi * Complex.I / Complex.log (qmean qPlus qMinus : ℂ) by ring,
        mul_div_cancel₀ _ hlog_ne]
      ring

private lemma semihomEigenvalueSq_hitProdB_pair {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ z : ℂ} (hγz : γ ^ 2 = semihomEigenvalueSq qPlus qMinus z) :
    hitProdB qPlus qMinus γ = (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) ∨
      hitProdB qPlus qMinus γ = (qmean qPlus qMinus : ℂ) ^ (1 - 2 * z) := by
  have hqm0 := qmean_ne_zero_c' hp hm
  have hΓ := gammaSqParam_eq_of_sq_eq_semihomEigenvalueSq hp hm hγz
  have hsum := hitProdB_sq hp hm γ
  have h1 : (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) * (qmean qPlus qMinus : ℂ) ^ (1 - 2 * z) = 1 :=
    by rw [← Complex.cpow_add _ _ hqm0, show (2 * z - 1) + (1 - 2 * z) = 0 by ring,
      Complex.cpow_zero]
  have h2 : (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) + (qmean qPlus qMinus : ℂ) ^ (1 - 2 * z) =
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) /
        (qmean qPlus qMinus : ℂ) := by
    rw [hΓ, show 2 * z - 1 = 2 * z + (-1) by ring,
      show 1 - 2 * z = 2 * (1 - z) + (-1) by ring,
      Complex.cpow_add _ _ hqm0, Complex.cpow_add _ _ hqm0, Complex.cpow_neg_one]
    field_simp [hqm0]
    ring
  have hquad : (hitProdB qPlus qMinus γ - (qmean qPlus qMinus : ℂ) ^ (2 * z - 1)) *
      (hitProdB qPlus qMinus γ - (qmean qPlus qMinus : ℂ) ^ (1 - 2 * z)) = 0 := by
    calc _ = hitProdB qPlus qMinus γ ^ 2 -
            ((qmean qPlus qMinus : ℂ) ^ (2 * z - 1) + (qmean qPlus qMinus : ℂ) ^ (1 - 2 * z)) *
              hitProdB qPlus qMinus γ +
            (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) * (qmean qPlus qMinus : ℂ) ^ (1 - 2 * z) := by
          ring
      _ = 0 := by rw [h1, h2, hsum]; ring
  rcases mul_eq_zero.mp hquad with h | h <;>
    [exact Or.inl (sub_eq_zero.mp h); exact Or.inr (sub_eq_zero.mp h)]

/-- Exact characterization of `hitProdB qPlus qMinus γ = 1` (`γ = ±b`) in terms of `z`
(`eq:B(gamma)=+-1_n_terms_of_z`). -/
theorem hitProdB_eq_one_iff_of_sq_eq_semihomEigenvalueSq {qPlus qMinus : ℕ} (hp : 1 < qPlus)
    (hm : 1 < qMinus) {γ z : ℂ} (hγz : γ ^ 2 = semihomEigenvalueSq qPlus qMinus z) :
    hitProdB qPlus qMinus γ = 1 ↔
      (qmean qPlus qMinus : ℂ) ^ z = (qmean qPlus qMinus : ℂ) ^ (1 - z) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm0 := qmean_ne_zero_c' hp0 hm0
  have hpow_iff : (qmean qPlus qMinus : ℂ) ^ z = (qmean qPlus qMinus : ℂ) ^ (1 - z) ↔
      (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) = 1 := by
    have hne : (qmean qPlus qMinus : ℂ) ^ (1 - z) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hqm0)
    rw [← div_eq_one_iff_eq hne, ← Complex.cpow_sub _ _ hqm0,
      show z - (1 - z) = 2 * z - 1 by ring]
  rw [hpow_iff]
  rcases semihomEigenvalueSq_hitProdB_pair hp0 hm0 hγz with h | h <;> rw [h]
  have hinv : (qmean qPlus qMinus : ℂ) ^ (1 - 2 * z) =
      ((qmean qPlus qMinus : ℂ) ^ (2 * z - 1))⁻¹ := by
    rw [← Complex.cpow_neg, show -(2 * z - 1) = 1 - 2 * z by ring]
  rw [hinv, inv_eq_one]

/-- Integer lattice characterization of `hitProdB = 1` (`eq:B(gamma)=+-1_n_terms_of_z`). -/
theorem hitProdB_eq_one_iff_exists_int {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {γ z : ℂ} (hγz : γ ^ 2 = semihomEigenvalueSq qPlus qMinus z) :
    hitProdB qPlus qMinus γ = 1 ↔
      ∃ k : ℤ, z = 1 / 2 + (k : ℂ) * Real.pi * Complex.I /
        Complex.log (qmean qPlus qMinus : ℂ) := by
  rw [hitProdB_eq_one_iff_of_sq_eq_semihomEigenvalueSq hp hm hγz]
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm0 := qmean_ne_zero_c' hp0 hm0
  have hne : (qmean qPlus qMinus : ℂ) ^ (1 - z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hqm0)
  rw [← div_eq_one_iff_eq hne, ← Complex.cpow_sub _ _ hqm0,
    show z - (1 - z) = 2 * z - 1 by ring]
  exact (qmean_cpow_two_sub_one_eq_iff hp hm z).1

/-- Exact characterization of `hitProdB qPlus qMinus γ = -1` (`γ = ±a`) in terms of `z`
(`eq:B(gamma)=+-1_n_terms_of_z`). -/
theorem hitProdB_eq_neg_one_iff_of_sq_eq_semihomEigenvalueSq {qPlus qMinus : ℕ} (hp : 1 < qPlus)
    (hm : 1 < qMinus) {γ z : ℂ} (hγz : γ ^ 2 = semihomEigenvalueSq qPlus qMinus z) :
    hitProdB qPlus qMinus γ = -1 ↔
      (qmean qPlus qMinus : ℂ) ^ z = -(qmean qPlus qMinus : ℂ) ^ (1 - z) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm0 := qmean_ne_zero_c' hp0 hm0
  have hpow_iff : (qmean qPlus qMinus : ℂ) ^ z = -(qmean qPlus qMinus : ℂ) ^ (1 - z) ↔
      (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) = -1 := by
    have hne : (qmean qPlus qMinus : ℂ) ^ (1 - z) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hqm0)
    rw [show (qmean qPlus qMinus : ℂ) ^ z = (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) *
        (qmean qPlus qMinus : ℂ) ^ (1 - z) by
      rw [← Complex.cpow_add _ _ hqm0, show 2 * z - 1 + (1 - z) = z by ring]]
    exact ⟨fun h ↦ mul_right_cancel₀ hne (by linear_combination h),
      fun h ↦ by rw [h, neg_one_mul]⟩
  rw [hpow_iff]
  rcases semihomEigenvalueSq_hitProdB_pair hp0 hm0 hγz with h | h <;> rw [h]
  have hinv : (qmean qPlus qMinus : ℂ) ^ (1 - 2 * z) =
      ((qmean qPlus qMinus : ℂ) ^ (2 * z - 1))⁻¹ := by
    rw [← Complex.cpow_neg, show -(2 * z - 1) = 1 - 2 * z by ring]
  rw [hinv, inv_eq_iff_eq_inv, inv_neg, inv_one]

/-- Integer lattice characterization of `hitProdB = -1` (`eq:B(gamma)=+-1_n_terms_of_z`). -/
theorem hitProdB_eq_neg_one_iff_exists_int {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {γ z : ℂ} (hγz : γ ^ 2 = semihomEigenvalueSq qPlus qMinus z) :
    hitProdB qPlus qMinus γ = -1 ↔
      ∃ k : ℤ, z = 1 / 2 + ((k : ℂ) + 1 / 2) * Real.pi * Complex.I /
        Complex.log (qmean qPlus qMinus : ℂ) := by
  rw [hitProdB_eq_neg_one_iff_of_sq_eq_semihomEigenvalueSq hp hm hγz]
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm0 := qmean_ne_zero_c' hp0 hm0
  have hne : (qmean qPlus qMinus : ℂ) ^ (1 - z) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hqm0)
  rw [show (qmean qPlus qMinus : ℂ) ^ z = -(qmean qPlus qMinus : ℂ) ^ (1 - z) ↔
      (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) = -1 by
    rw [show (qmean qPlus qMinus : ℂ) ^ z = (qmean qPlus qMinus : ℂ) ^ (2 * z - 1) *
        (qmean qPlus qMinus : ℂ) ^ (1 - z) by
      rw [← Complex.cpow_add _ _ hqm0, show 2 * z - 1 + (1 - z) = z by ring]]
    exact ⟨fun h ↦ mul_right_cancel₀ hne (by linear_combination h),
      fun h ↦ by rw [h, neg_one_mul]⟩]
  exact (qmean_cpow_two_sub_one_eq_iff hp hm z).2

/-- Strip multiplicity (`L2726`): for every `γ : ℂ`, there exist two distinct roots `z₁ ≠ z₂`
of `semihomEigenvalueSq qPlus qMinus z = γ^2` in the fundamental half-open strip
`-π / ln 𝔮 < Im z ≤ π / ln 𝔮`. -/
theorem exists_two_strip_roots_semihomEigenvalueSq {qPlus qMinus : ℕ} (hp : 1 < qPlus)
    (hm : 1 < qMinus) (γ : ℂ) :
    let h := Real.pi / Real.log (qmean qPlus qMinus)
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ (-h < z₁.im ∧ z₁.im ≤ h) ∧ (-h < z₂.im ∧ z₂.im ≤ h) ∧
      semihomEigenvalueSq qPlus qMinus z₁ = γ ^ 2 ∧
      semihomEigenvalueSq qPlus qMinus z₂ = γ ^ 2 := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm_gt1 : 1 < qmean qPlus qMinus := one_lt_qmean_geom hp hm
  have hqm_pos : 0 < qmean qPlus qMinus := zero_lt_one.trans hqm_gt1
  have hlog_pos : 0 < Real.log (qmean qPlus qMinus) := Real.log_pos hqm_gt1
  let h : ℝ := Real.pi / Real.log (qmean qPlus qMinus)
  let z₁ : ℂ := semihomInvEigenvalueMap qPlus qMinus γ
  have hz₁_eq : semihomEigenvalueSq qPlus qMinus z₁ = γ ^ 2 :=
    semihomEigenvalueSq_semihomInvEigenvalueMap hp hm γ
  have hlog_c : Complex.log (qmean qPlus qMinus : ℂ) = (Real.log (qmean qPlus qMinus) : ℂ) :=
    (Complex.ofReal_log hqm_pos.le).symm
  have hz₁_im : z₁.im =
      (Complex.log ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) +
        cutRoot qPlus qMinus γ) / 2)).im / (2 * Real.log (qmean qPlus qMinus)) := by
    dsimp only [z₁, semihomInvEigenvalueMap]
    rw [hlog_c, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have him : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [hre, him]; ring
  have hlog_im := Complex.neg_pi_lt_log_im
    ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) + cutRoot qPlus qMinus γ) / 2)
  have hlog_im_le := Complex.log_im_le_pi
    ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) + cutRoot qPlus qMinus γ) / 2)
  have hz₁_lo : -(h / 2) < z₁.im := by
    rw [hz₁_im]; dsimp only [h]
    rw [show -(Real.pi / Real.log (qmean qPlus qMinus) / 2) =
        (-Real.pi) / (2 * Real.log (qmean qPlus qMinus)) by ring]
    exact div_lt_div_of_pos_right hlog_im (by positivity)
  have hz₁_hi : z₁.im ≤ h / 2 := by
    rw [hz₁_im]; dsimp only [h]
    rw [show Real.pi / Real.log (qmean qPlus qMinus) / 2 =
        Real.pi / (2 * Real.log (qmean qPlus qMinus)) by ring]
    exact div_le_div_of_nonneg_right hlog_im_le (by positivity)
  have hh_pos : 0 < h := div_pos Real.pi_pos hlog_pos
  have hz₁_strip : -h < z₁.im ∧ z₁.im ≤ h := ⟨by linarith, by linarith⟩
  by_cases hhalf : z₁ = 1 / 2
  · let z₂ : ℂ := 1 / 2 + (h : ℂ) * Complex.I
    refine ⟨z₁, z₂, ?_, hz₁_strip, ?_, hz₁_eq, ?_⟩
    · intro heq
      have him := congrArg Complex.im heq
      rw [hhalf] at him
      simp [z₂] at him
      exact hh_pos.ne' him.symm
    · have him2 : z₂.im = h := by simp [z₂]
      rw [him2]; exact ⟨by linarith, le_rfl⟩
    · rw [← hz₁_eq, hhalf, semihomEigenvalueSq_eq_cosh hp0 hm0,
        semihomEigenvalueSq_eq_cosh hp0 hm0]
      congr 2
      have harg : Complex.log ((qPlus : ℂ) * (qMinus : ℂ)) * (z₂ - 1 / 2) =
          2 * (Real.pi : ℂ) * Complex.I := by
        rw [← log_qmean_eq_half_add hp0 hm0, hlog_c]
        simp only [z₂, h, add_sub_cancel_left]
        push_cast; field_simp [hlog_pos.ne']
      rw [harg, show (2 : ℂ) * Real.pi * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_two_pi,
        Complex.ofReal_one]
      simp
  · refine ⟨z₁, 1 - z₁, ?_, hz₁_strip, ?_, hz₁_eq, ?_⟩
    · intro heq; apply hhalf
      have h2 : (2 : ℂ) * z₁ = 1 := by linear_combination heq
      exact eq_div_of_mul_eq (by norm_num) (by linear_combination h2)
    · simp only [Complex.sub_im, Complex.one_im, zero_sub]
      exact ⟨by linarith, by linarith⟩
    · rw [semihomEigenvalueSq_one_sub, hz₁_eq]

end EigenvalueMapGeometry

end Papers.arxiv_2208_00910
