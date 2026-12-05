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

public import Papers.arxiv_2208_00910.SpectralGeometry
public import Papers.arxiv_2208_00910.Spectra
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.GeneralizedHitting
public import Papers.arxiv_2208_00910.RadialWalk
public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# $\ell^p$-Spectral Radius of $\mu_1$ and Joint Non-Vacuity Witnesses

Formalization of the $\ell^p$-spectral radius formula (Section 9,
`theo:spectral_radius_in_semi-homogeneous_lp`), monotonicity and asymptotic limit `1`
(`Fig:spectral_radius_for_p'=4.32`), and joint non-vacuity witnesses on concrete infinite
semi-homogeneous trees (`semiHomogeneousTree 2 5`, `semiHomogeneousTree 5 2`, and
`semiHomogeneousTree 3 3`) under standard Lean axioms.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
Section 9 (`theo:spectral_radius_in_semi-homogeneous_lp`, `eq:rho_p`,
`Fig:spectral_radius_for_p'=4.32`).
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Exact $\ell^p$-Spectral Radius Formula (`theo:spectral_radius_in_semi-homogeneous_lp`) -/

section SpectralRadiusFormula

/-- Closed-form $\ell^p$-spectral radius of `laplacianCLM` on $T_{q_+, q_-}$:
`√((q_+ + q_- + 𝔮^(2/p) + 𝔮^(2/p')) / ((q_+ + 1)(q_- + 1)))`, using `2 - 2/p.toReal` so that
`p = ∞` (`p.toReal = 0`) cleanly yields `2/p' = 2`. -/
noncomputable def spectralRadiusVal (qPlus qMinus : ℕ) (p : ℝ≥0∞) : ℝ :=
  Real.sqrt (((qPlus : ℝ) + qMinus + (qmean qPlus qMinus) ^ (2 / p.toReal) +
    (qmean qPlus qMinus) ^ (2 - 2 / p.toReal)) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)))

theorem spectralRadiusVal_def (qPlus qMinus : ℕ) (p : ℝ≥0∞) :
    spectralRadiusVal qPlus qMinus p =
      Real.sqrt (((qPlus : ℝ) + qMinus + (qmean qPlus qMinus) ^ (2 / p.toReal) +
        (qmean qPlus qMinus) ^ (2 - 2 / p.toReal)) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) :=
  by rfl

theorem spectralRadiusVal_nonneg (qPlus qMinus : ℕ) (p : ℝ≥0∞) :
    0 ≤ spectralRadiusVal qPlus qMinus p := Real.sqrt_nonneg _

theorem spectralRadiusVal_pos {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (p : ℝ≥0∞) : 0 < spectralRadiusVal qPlus qMinus p := by
  have hqm := qmean_pos hp hm
  rw [spectralRadiusVal_def]
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))

private lemma rpow_two_div_add_two_sub_eq_tau (qPlus qMinus : ℕ) (p : ℝ≥0∞) :
    (qmean qPlus qMinus) ^ (2 / p.toReal) + (qmean qPlus qMinus) ^ (2 - 2 / p.toReal) =
      (qmean qPlus qMinus) ^ (1 + tauExp p) + (qmean qPlus qMinus) ^ (1 - tauExp p) := by
  rw [tauExp_def]
  rcases le_or_gt (2 / p.toReal - 1) 0 with h | h
  · rw [abs_of_nonpos h]
    rw [show (1 + -(2 / p.toReal - 1) : ℝ) = 2 - 2 / p.toReal by ring,
      show (1 - -(2 / p.toReal - 1) : ℝ) = 2 / p.toReal by ring, add_comm]
  · rw [abs_of_pos h]
    rw [show (1 + (2 / p.toReal - 1) : ℝ) = 2 / p.toReal by ring,
      show (1 - (2 / p.toReal - 1) : ℝ) = 2 - 2 / p.toReal by ring]

/-- Square of `spectralRadiusVal` equals the rightmost endpoint `η + α` of `sigmaEllipse`. -/
theorem spectralRadiusVal_sq_eq_add_sigmaSemiMajor (qPlus qMinus : ℕ) (p : ℝ≥0∞) :
    spectralRadiusVal qPlus qMinus p ^ 2 =
      sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus p := by
  have hqm_nn : 0 ≤ qmean qPlus qMinus := qmean_nonneg qPlus qMinus
  have hrhs : ((qPlus : ℝ) + qMinus + (qmean qPlus qMinus) ^ (2 / p.toReal) +
      (qmean qPlus qMinus) ^ (2 - 2 / p.toReal)) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) =
      sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus p := by
    rw [sigmaCenter_def, sigmaSemiMajor_def, ← add_div, ← rpow_two_div_add_two_sub_eq_tau]
    congr 1; ring
  have hnn : 0 ≤ sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus p := by
    rw [← hrhs]; positivity
  rw [spectralRadiusVal_def, hrhs, Real.sq_sqrt hnn]

/-- Hölder-conjugate expression using `(2 / p.toReal)` and `(2 / q.toReal)`. -/
theorem spectralRadiusVal_eq_holderConjugate (qPlus qMinus : ℕ) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] :
    spectralRadiusVal qPlus qMinus p =
      Real.sqrt (((qPlus : ℝ) + qMinus + (qmean qPlus qMinus) ^ (2 / p.toReal) +
        (qmean qPlus qMinus) ^ (2 / q.toReal)) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) := by
  have hconj : p⁻¹ + q⁻¹ = 1 := ENNReal.holderConjugate_iff.mp ‹_›
  have hexp : 2 - 2 / p.toReal = 2 / q.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp only [ENNReal.inv_top, zero_add] at hconj
      rw [ENNReal.inv_eq_one.mp hconj, ENNReal.toReal_top, ENNReal.toReal_one]
      norm_num
    rcases eq_or_ne q ∞ with rfl | hq_top
    · simp only [ENNReal.inv_top, add_zero] at hconj
      rw [ENNReal.inv_eq_one.mp hconj, ENNReal.toReal_top, ENNReal.toReal_one]
      norm_num
    have hreal := ENNReal.HolderConjugate.toReal_of_ne_top (p := p) (q := q) hp_top hq_top
    have hsum : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by simpa using hreal.inv_add_inv_eq_inv
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination -2 * hsum
  rw [spectralRadiusVal_def, hexp]

/-- Duality symmetry `spectralRadiusVal qPlus qMinus p = spectralRadiusVal qPlus qMinus q`
(`1/p ↔ 1 - 1/p`). -/
theorem spectralRadiusVal_holderConjugate (qPlus qMinus : ℕ) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] :
    spectralRadiusVal qPlus qMinus p = spectralRadiusVal qPlus qMinus q := by
  refine (sq_eq_sq₀ (spectralRadiusVal_nonneg qPlus qMinus p)
    (spectralRadiusVal_nonneg qPlus qMinus q)).mp ?_
  rw [spectralRadiusVal_sq_eq_add_sigmaSemiMajor, spectralRadiusVal_sq_eq_add_sigmaSemiMajor,
    sigmaSemiMajor_def, sigmaSemiMajor_def, tauExp_holderConjugate (p := p) (q := q)]

/-- At `p = 2`, `spectralRadiusVal qPlus qMinus 2` equals the outer band endpoint
`bandOuter qPlus qMinus`. -/
theorem spectralRadiusVal_two_eq_bandOuter {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    spectralRadiusVal qPlus qMinus 2 = bandOuter qPlus qMinus := by
  refine (sq_eq_sq₀ (spectralRadiusVal_nonneg qPlus qMinus 2)
    (bandOuter_pos (Or.inl hp)).le).mp ?_
  have hnn : 0 ≤ ((qPlus : ℝ) + qMinus + (qmean qPlus qMinus) ^ (2 / (2 : ℝ≥0∞).toReal) +
      (qmean qPlus qMinus) ^ (2 - 2 / (2 : ℝ≥0∞).toReal)) /
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) :=
    div_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (qmean_nonneg _ _) _)) (Real.rpow_nonneg (qmean_nonneg _ _) _))
      (by positivity)
  rw [spectralRadiusVal_def, Real.sq_sqrt hnn, ENNReal.toReal_ofNat, div_self two_ne_zero,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, bandOuter_sq, qmean_def,
    Real.sqrt_mul (Nat.cast_nonneg qPlus)]
  have hsq : (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 =
      (qPlus : ℝ) + qMinus + 2 * (Real.sqrt qPlus * Real.sqrt qMinus) := by
    rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg qPlus), Real.sq_sqrt (Nat.cast_nonneg qMinus)]; ring
  rw [hsq]; ring_nf

/-- At `p = 1`, `spectralRadiusVal qPlus qMinus 1 = 1`. -/
@[simp] theorem spectralRadiusVal_one_eq_one (qPlus qMinus : ℕ) :
    spectralRadiusVal qPlus qMinus 1 = 1 := by
  rw [spectralRadiusVal_def, ENNReal.toReal_one, div_one, sub_self, Real.rpow_zero,
    show (qmean qPlus qMinus) ^ (2 : ℝ) = (qPlus : ℝ) * qMinus by
      simpa using (Real.rpow_natCast (qmean qPlus qMinus) 2).trans (qmean_sq qPlus qMinus)]
  have hnum : (qPlus : ℝ) + qMinus + (qPlus : ℝ) * qMinus + 1 =
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by ring
  rw [hnum, div_self (by positivity), Real.sqrt_one]

/-- At `p = ∞`, `spectralRadiusVal qPlus qMinus ∞ = 1`. -/
@[simp] theorem spectralRadiusVal_top_eq_one (qPlus qMinus : ℕ) :
    spectralRadiusVal qPlus qMinus ∞ = 1 := by
  rw [spectralRadiusVal_def, ENNReal.toReal_top, div_zero, Real.rpow_zero, sub_zero,
    show (qmean qPlus qMinus) ^ (2 : ℝ) = (qPlus : ℝ) * qMinus by
      simpa using (Real.rpow_natCast (qmean qPlus qMinus) 2).trans (qmean_sq qPlus qMinus)]
  have hnum : (qPlus : ℝ) + qMinus + 1 + (qPlus : ℝ) * qMinus =
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by ring
  rw [hnum, div_self (by positivity), Real.sqrt_one]

private lemma sigmaSemiMajor_eq_sigmaSemiMajor_top (qPlus qMinus : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    sigmaSemiMajor qPlus qMinus p ≤ sigmaSemiMajor qPlus qMinus ∞ := by
  rcases eq_or_ne qPlus 0 with rfl | hp0
  · simp only [sigmaSemiMajor_def, qmean_def, Nat.cast_zero, zero_mul, Real.sqrt_zero,
      tauExp_top, sub_self, Real.rpow_zero]
    have h0a : (0 : ℝ) ^ (1 + tauExp p) = 0 := Real.zero_rpow (by linarith [tauExp_nonneg p])
    have h0b : (0 : ℝ) ^ (1 - tauExp p) ≤ 1 := by
      rcases eq_or_ne (1 - tauExp p) 0 with h | h <;> simp [h]
    have h0c : (0 : ℝ) ^ (1 + (1 : ℝ)) = 0 := by norm_num
    rw [h0a, h0c, zero_add, zero_add]
    exact div_le_div_of_nonneg_right h0b (by positivity)
  rcases eq_or_ne qMinus 0 with rfl | hm0
  · simp only [sigmaSemiMajor_def, qmean_def, Nat.cast_zero, mul_zero, Real.sqrt_zero,
      tauExp_top, sub_self, Real.rpow_zero]
    have h0a : (0 : ℝ) ^ (1 + tauExp p) = 0 := Real.zero_rpow (by linarith [tauExp_nonneg p])
    have h0b : (0 : ℝ) ^ (1 - tauExp p) ≤ 1 := by
      rcases eq_or_ne (1 - tauExp p) 0 with h | h <;> simp [h]
    have h0c : (0 : ℝ) ^ (1 + (1 : ℝ)) = 0 := by norm_num
    rw [h0a, h0c, zero_add, zero_add]
    exact div_le_div_of_nonneg_right h0b (by positivity)
  have hp_pos : 0 < qPlus := Nat.pos_of_ne_zero hp0
  have hm_pos : 0 < qMinus := Nat.pos_of_ne_zero hm0
  have hqm_ge1 : 1 ≤ qmean qPlus qMinus := by
    rw [qmean_def, Real.le_sqrt zero_le_one (by positivity), one_pow]
    exact_mod_cast le_trans hp_pos (Nat.le_mul_of_pos_right qPlus hm_pos)
  have hτ_le : tauExp p ≤ 1 := tauExp_le_one hp1
  have hτ_nn : 0 ≤ tauExp p := tauExp_nonneg p
  set a : ℝ := (qmean qPlus qMinus) ^ tauExp p
  set b : ℝ := qmean qPlus qMinus
  have ha_ge1 : 1 ≤ a := Real.one_le_rpow hqm_ge1 hτ_nn
  have ha_le_b : a ≤ b := Real.rpow_le_rpow_of_exponent_le hqm_ge1 hτ_le |>.trans_eq
    (Real.rpow_one b)
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge1
  have hb_pos : 0 < b := zero_lt_one.trans_le hqm_ge1
  have hdiff : (b + b⁻¹) - (a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hab_ge1 : 1 ≤ a * b := one_mul (1 : ℝ) ▸ mul_le_mul ha_ge1 hqm_ge1 zero_le_one ha_pos.le
  have hsum_le : a + a⁻¹ ≤ b + b⁻¹ := by
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr ha_le_b) (sub_nonneg.mpr hab_ge1))
      (mul_pos ha_pos hb_pos).le]
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos hp_pos hm_pos
  have h1 : (qmean qPlus qMinus) ^ (1 + tauExp p) = qmean qPlus qMinus * a := by
    rw [Real.rpow_add hqm_pos, Real.rpow_one]
  have h2 : (qmean qPlus qMinus) ^ (1 - tauExp p) = qmean qPlus qMinus * a⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hqm_pos, Real.rpow_one, Real.rpow_neg hqm_pos.le]
  have h3 : (qmean qPlus qMinus) ^ (1 + tauExp ∞) = qmean qPlus qMinus * b := by
    rw [tauExp_top, Real.rpow_add hqm_pos, Real.rpow_one]
  have h4 : (qmean qPlus qMinus) ^ (1 - tauExp ∞) = qmean qPlus qMinus * b⁻¹ := by
    rw [tauExp_top, sub_self, Real.rpow_zero, mul_inv_cancel₀ hqm_pos.ne']
  rw [sigmaSemiMajor_def, sigmaSemiMajor_def, h1, h2, h3, h4, ← mul_add, ← mul_add]
  gcongr

/-- Upper bound `spectralRadiusVal qPlus qMinus p ≤ 1` for all `1 ≤ p ≤ ∞`. -/
theorem spectralRadiusVal_le_one (qPlus qMinus : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    spectralRadiusVal qPlus qMinus p ≤ 1 := by
  refine (sq_le_sq₀ (spectralRadiusVal_nonneg qPlus qMinus p) zero_le_one).mp ?_
  rw [← spectralRadiusVal_top_eq_one qPlus qMinus,
    spectralRadiusVal_sq_eq_add_sigmaSemiMajor, spectralRadiusVal_sq_eq_add_sigmaSemiMajor]
  linarith [sigmaSemiMajor_eq_sigmaSemiMajor_top qPlus qMinus hp1]

/-- The real spectral radius value `spectralRadiusVal qPlus qMinus p` lies in
`spectrum ℂ (laplacianCLM h p)` (`eq:rho_p`). -/
theorem spectralRadiusVal_mem_spectrum_laplacianCLM
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (spectralRadiusVal qPlus qMinus p : ℂ) ∈ spectrum ℂ (laplacianCLM h p) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  rw [spectrum_laplacianCLM_eq h hp hm p]
  left
  have htau : (2 * qmean qPlus qMinus / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))) *
      Real.cosh ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) =
      sigmaSemiMajor qPlus qMinus p := by
    have hqm_pos := qmean_pos hp0 hm0
    have htau' : tauExp p = |1 - 2 / p.toReal| := by rw [tauExp_def, abs_sub_comm]
    rw [sigmaSemiMajor_def, htau', Real.cosh_eq,
      show Real.exp ((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus)) =
        (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) by rw [Real.rpow_def_of_pos hqm_pos, mul_comm],
      show Real.exp (-((1 - 2 / p.toReal) * Real.log (qmean qPlus qMinus))) =
        (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) by
          rw [Real.rpow_def_of_pos hqm_pos, neg_mul_eq_neg_mul, mul_comm]]
    rcases le_or_gt 0 (1 - 2 / p.toReal) with h1 | h1
    · rw [abs_of_nonneg h1]
      have ha : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) =
          (qmean qPlus qMinus) ^ (1 + (1 - 2 / p.toReal)) := by
        nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]; rw [← Real.rpow_add hqm_pos]
      have hb : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) =
          (qmean qPlus qMinus) ^ (1 - (1 - 2 / p.toReal)) := by
        nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]
        rw [← Real.rpow_add hqm_pos, ← sub_eq_add_neg]
      linear_combination (ha + hb) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))
    · rw [abs_of_neg h1]
      have ha : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (1 - 2 / p.toReal) =
          (qmean qPlus qMinus) ^ (1 - -(1 - 2 / p.toReal)) := by
        nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]
        rw [← Real.rpow_add hqm_pos]; congr 1; ring
      have hb : qmean qPlus qMinus * (qmean qPlus qMinus) ^ (-(1 - 2 / p.toReal)) =
          (qmean qPlus qMinus) ^ (1 + -(1 - 2 / p.toReal)) := by
        nth_rw 1 [← Real.rpow_one (qmean qPlus qMinus)]; rw [← Real.rpow_add hqm_pos]
      linear_combination (ha + hb) / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))
  have hcurve : (spectralRadiusVal qPlus qMinus p : ℂ) ^ 2 =
      sigmaBoundaryCurve qPlus qMinus p 0 := by
    apply Complex.ext
    · rw [← Complex.ofReal_pow, Complex.ofReal_re, spectralRadiusVal_sq_eq_add_sigmaSemiMajor,
        sigmaBoundaryCurve_re, Real.cos_zero, mul_one, htau]
    · rw [← Complex.ofReal_pow, Complex.ofReal_im, sigmaBoundaryCurve_im]
      simp
  change (spectralRadiusVal qPlus qMinus p : ℂ) ^ 2 ∈ sigmaEllipse qPlus qMinus p
  rw [hcurve]
  exact sigmaBoundaryCurve_mem_sigmaEllipse hp hm Fact.out 0

/-- Every spectral value `γ ∈ spectrum ℂ (laplacianCLM h p)` satisfies
`‖γ‖ ≤ spectralRadiusVal qPlus qMinus p`. -/
theorem norm_le_spectralRadiusVal_of_mem_spectrum
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : ℂ} (hγ : γ ∈ spectrum ℂ (laplacianCLM h p)) :
    ‖γ‖ ≤ spectralRadiusVal qPlus qMinus p := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  rw [spectrum_laplacianCLM_eq h hp hm p] at hγ
  rcases hγ with hsq | rfl
  · change γ ^ 2 ∈ sigmaEllipse qPlus qMinus p at hsq
    set w : ℂ := γ ^ 2
    have hnorm_sq : ‖γ‖ ^ 2 = ‖w‖ := by rw [← norm_pow]
    have hsq_le : ‖w‖ ^ 2 ≤ (spectralRadiusVal qPlus qMinus p ^ 2) ^ 2 := by
      rw [spectralRadiusVal_sq_eq_add_sigmaSemiMajor]
      by_cases hp2 : p = 2
      · subst hp2
        rw [sigmaEllipse_two_eq hp0 hm0] at hsq
        have hband : bandOuter qPlus qMinus ^ 2 =
            sigmaCenter qPlus qMinus + sigmaSemiMajor qPlus qMinus 2 := by
          rw [← spectralRadiusVal_two_eq_bandOuter hp0 hm0,
            spectralRadiusVal_sq_eq_add_sigmaSemiMajor]
        have ha_nn : 0 ≤ bandInner qPlus qMinus ^ 2 := sq_nonneg _
        have hw_nn : 0 ≤ w.re := ha_nn.trans hsq.2.1
        have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hsq.1
        have hw_norm : ‖w‖ = w.re := by
          calc ‖w‖ = ‖(w.re : ℂ)‖ := congrArg norm hw_eq
            _ = w.re := by rw [Complex.norm_real, Real.norm_of_nonneg hw_nn]
        rw [hw_norm]
        exact pow_le_pow_left₀ hw_nn (hsq.2.2.trans_eq hband) 2
      · rw [mem_sigmaEllipse_iff_cartesian hp hm Fact.out hp2] at hsq
        have hqm_pos := qmean_pos hp0 hm0
        set η := sigmaCenter qPlus qMinus
        set α := sigmaSemiMajor qPlus qMinus p
        set β := sigmaSemiMinor qPlus qMinus p
        have hη_pos : 0 < η := by dsimp [η]; rw [sigmaCenter_def]; positivity
        have hα_pos : 0 < α := by
          dsimp [α]; rw [sigmaSemiMajor_def]
          exact div_pos (add_pos (Real.rpow_pos_of_pos hqm_pos _)
            (Real.rpow_pos_of_pos hqm_pos _)) (by positivity)
        have hβ_pos : 0 < β := by
          have hqm_gt1 : 1 < qmean qPlus qMinus := by
            rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
            exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus hm0)
          dsimp [β]; rw [sigmaSemiMinor_def]
          exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hqm_gt1
            (by linarith [tauExp_pos_of_ne_two Fact.out hp2]))) (by positivity)
        have hβ_le_α : β ≤ α := by
          dsimp [α, β]; rw [sigmaSemiMajor_def, sigmaSemiMinor_def]
          exact div_le_div_of_nonneg_right
            (by linarith [Real.rpow_pos_of_pos hqm_pos (1 - tauExp p)]) (by positivity)
        set c := (w.re - η) / α
        have hc_sq : c ^ 2 ≤ 1 := by linarith [sq_nonneg (w.im / β)]
        have hc_ge : -1 ≤ c := by nlinarith
        have hc_le : c ≤ 1 := by nlinarith
        have hre_eq : w.re = η + α * c := by
          dsimp [c]; field_simp [hα_pos.ne']; ring
        have him_sq : w.im ^ 2 ≤ β ^ 2 * (1 - c ^ 2) := by
          have h1 : (w.im / β) ^ 2 ≤ 1 - c ^ 2 := by linarith
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hβ_pos)] at h1
          linarith
        have hnormSq : ‖w‖ ^ 2 = (η + α * c) ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_eq]; ring
        have hgap : (η + α) ^ 2 - ((η + α * c) ^ 2 + β ^ 2 * (1 - c ^ 2)) =
            (1 - c) * (2 * η * α + (α ^ 2 - β ^ 2) * (1 + c)) := by ring
        have hα2_β2 : 0 ≤ α ^ 2 - β ^ 2 := by nlinarith [hα_pos.le, hβ_pos.le, hβ_le_α]
        have hgap_nn : 0 ≤ (1 - c) * (2 * η * α + (α ^ 2 - β ^ 2) * (1 + c)) :=
          mul_nonneg (by linarith) (add_nonneg (by positivity) (mul_nonneg hα2_β2 (by linarith)))
        linarith
    have hnorm_w_le : ‖w‖ ≤ spectralRadiusVal qPlus qMinus p ^ 2 :=
      (abs_le_of_sq_le_sq' hsq_le (sq_nonneg _)).2
    rw [← hnorm_sq] at hnorm_w_le
    exact (abs_le_of_sq_le_sq' hnorm_w_le (spectralRadiusVal_nonneg qPlus qMinus p)).2
  · simp [spectralRadiusVal_nonneg]

/-- Exact `ℓ^p`-spectral radius theorem (`theo:spectral_radius_in_semi-homogeneous_lp`):
`spectralRadius ℂ (laplacianCLM h p) = ENNReal.ofReal (spectralRadiusVal qPlus qMinus p)`
for all `1 ≤ p ≤ ∞`. -/
theorem spectralRadius_laplacianCLM_eq
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spectralRadius ℂ (laplacianCLM h p) = ENNReal.ofReal (spectralRadiusVal qPlus qMinus p) := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun γ hγ ↦ ?_
    have hle := norm_le_spectralRadiusVal_of_mem_spectrum h hp hm hγ
    rw [ENNReal.ofReal_eq_coe_nnreal (spectralRadiusVal_nonneg qPlus qMinus p)]
    exact ENNReal.coe_le_coe.mpr hle
  · have hmem := spectralRadiusVal_mem_spectrum_laplacianCLM h hp hm p
    refine le_iSup₂_of_le (spectralRadiusVal qPlus qMinus p : ℂ) hmem ?_
    have hnn : 0 ≤ spectralRadiusVal qPlus qMinus p := spectralRadiusVal_nonneg qPlus qMinus p
    rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.coe_le_coe]
    change spectralRadiusVal qPlus qMinus p ≤ ‖(spectralRadiusVal qPlus qMinus p : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]

end SpectralRadiusFormula

/-! ### 2. Monotonicity on `[2, ∞]`, Minimum at `p = 2`, and Asymptotic Limit `1` -/

section MonotonicityAndAsymptotics

private lemma one_lt_qmean_sr {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    1 < qmean qPlus qMinus := by
  rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
  exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus (zero_lt_one.trans hm))

/-- Strict monotonicity of `spectralRadiusVal qPlus qMinus` on `[2, ∞]`
(`Fig:spectral_radius_for_p'=4.32`). -/
theorem strictMonoOn_spectralRadiusVal_Ici_two {qPlus qMinus : ℕ}
    (hp : 1 < qPlus) (hm : 1 < qMinus) :
    StrictMonoOn (spectralRadiusVal qPlus qMinus) (Set.Ici (2 : ℝ≥0∞)) := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm_gt1 := one_lt_qmean_sr hp hm
  have hqm_pos := qmean_pos hp0 hm0
  intro p₁ hp₁ p₂ hp₂ hlt
  have h1_top : p₁ ≠ ∞ := (hlt.trans_le le_top).ne
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hp₁_real : 2 ≤ p₁.toReal := by
    simpa using (ENNReal.toReal_le_toReal h2_ne_top h1_top).mpr hp₁
  have hp₁_pos : 0 < p₁.toReal := by linarith
  have hτ₁ : tauExp p₁ = 1 - 2 / p₁.toReal := by
    rw [tauExp_def, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hp₁_pos).mpr hp₁_real))]; ring
  have hτ₂ : tauExp p₂ = 1 - 2 / p₂.toReal := by
    rcases eq_or_ne p₂ ∞ with rfl | h2_top
    · simp
    · have hp₂_real : 2 ≤ p₂.toReal := by
        simpa using (ENNReal.toReal_le_toReal h2_ne_top h2_top).mpr hp₂
      rw [tauExp_def, abs_of_nonpos (sub_nonpos.mpr
        ((div_le_one (by linarith : 0 < p₂.toReal)).mpr hp₂_real))]; ring
  have hτ_lt : tauExp p₁ < tauExp p₂ := by
    rw [hτ₁, hτ₂]
    rcases eq_or_ne p₂ ∞ with rfl | h2_top
    · rw [ENNReal.toReal_top, div_zero]; linarith [div_pos two_pos hp₁_pos]
    · have hreal_lt : p₁.toReal < p₂.toReal := ENNReal.toReal_strict_mono h2_top hlt
      have hdiv : 2 / p₂.toReal < 2 / p₁.toReal :=
        div_lt_div_of_pos_left two_pos hp₁_pos hreal_lt
      linarith
  have hτ₁_nn : 0 ≤ tauExp p₁ := tauExp_nonneg p₁
  set a : ℝ := (qmean qPlus qMinus) ^ tauExp p₁
  set b : ℝ := (qmean qPlus qMinus) ^ tauExp p₂
  have ha_ge1 : 1 ≤ a := Real.one_le_rpow hqm_gt1.le hτ₁_nn
  have ha_lt_b : a < b := Real.rpow_lt_rpow_of_exponent_lt hqm_gt1 hτ_lt
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge1
  have hb_pos : 0 < b := ha_pos.trans ha_lt_b
  have hab_gt1 : 1 < a * b := one_mul (1 : ℝ) ▸ mul_lt_mul' ha_ge1 (ha_ge1.trans_lt ha_lt_b)
    zero_le_one ha_pos
  have hsum_lt : a + a⁻¹ < b + b⁻¹ := by
    have hdiff : (b + b⁻¹) - (a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']; ring
    linarith [div_pos (mul_pos (sub_pos.mpr ha_lt_b) (sub_pos.mpr hab_gt1)) (mul_pos ha_pos hb_pos)]
  have hMaj_lt : sigmaSemiMajor qPlus qMinus p₁ < sigmaSemiMajor qPlus qMinus p₂ := by
    have h1 : (qmean qPlus qMinus) ^ (1 + tauExp p₁) = qmean qPlus qMinus * a := by
      rw [Real.rpow_add hqm_pos, Real.rpow_one]
    have h2 : (qmean qPlus qMinus) ^ (1 - tauExp p₁) = qmean qPlus qMinus * a⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hqm_pos, Real.rpow_one, Real.rpow_neg hqm_pos.le]
    have h3 : (qmean qPlus qMinus) ^ (1 + tauExp p₂) = qmean qPlus qMinus * b := by
      rw [Real.rpow_add hqm_pos, Real.rpow_one]
    have h4 : (qmean qPlus qMinus) ^ (1 - tauExp p₂) = qmean qPlus qMinus * b⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hqm_pos, Real.rpow_one, Real.rpow_neg hqm_pos.le]
    rw [sigmaSemiMajor_def, sigmaSemiMajor_def, h1, h2, h3, h4, ← mul_add, ← mul_add]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsum_lt hqm_pos) (by positivity)
  have hsq_lt : spectralRadiusVal qPlus qMinus p₁ ^ 2 < spectralRadiusVal qPlus qMinus p₂ ^ 2 := by
    rw [spectralRadiusVal_sq_eq_add_sigmaSemiMajor, spectralRadiusVal_sq_eq_add_sigmaSemiMajor]
    linarith
  nlinarith [spectralRadiusVal_nonneg qPlus qMinus p₁, spectralRadiusVal_nonneg qPlus qMinus p₂]

/-- Strict antitonicity of `spectralRadiusVal qPlus qMinus` on `[1, 2]` by Hölder duality. -/
theorem strictAntiOn_spectralRadiusVal_Icc_one_two {qPlus qMinus : ℕ}
    (hp : 1 < qPlus) (hm : 1 < qMinus) :
    StrictAntiOn (spectralRadiusVal qPlus qMinus) (Set.Icc (1 : ℝ≥0∞) 2) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  let q₁ : ℝ≥0∞ := (1 - p₁⁻¹)⁻¹
  let q₂ : ℝ≥0∞ := (1 - p₂⁻¹)⁻¹
  have hp1inv : p₁⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp₁.1
  have hp2inv : p₂⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp₂.1
  have hconj₁ : ENNReal.HolderConjugate p₁ q₁ := ENNReal.holderConjugate_iff.mpr
    (by dsimp [q₁]; rw [inv_inv]; exact add_tsub_cancel_of_le hp1inv)
  have hconj₂ : ENNReal.HolderConjugate p₂ q₂ := ENNReal.holderConjugate_iff.mpr
    (by dsimp [q₂]; rw [inv_inv]; exact add_tsub_cancel_of_le hp2inv)
  have hq₂_ge2 : (2 : ℝ≥0∞) ≤ q₂ := by
    by_contra hlt2; push Not at hlt2
    have hq2inv : (2 : ℝ≥0∞)⁻¹ < q₂⁻¹ := ENNReal.inv_strictAnti hlt2
    have hp2inv' : (2 : ℝ≥0∞)⁻¹ ≤ p₂⁻¹ := ENNReal.inv_le_inv.mpr hp₂.2
    have hsum : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ < p₂⁻¹ + q₂⁻¹ :=
      lt_of_lt_of_le (ENNReal.add_lt_add_left (by norm_num) hq2inv) (add_le_add hp2inv' le_rfl)
    rw [ENNReal.holderConjugate_iff.mp hconj₂, ← two_mul,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)] at hsum
    exact lt_irrefl _ hsum
  have hq_lt : q₂ < q₁ := by
    rw [← ENNReal.inv_lt_inv]
    dsimp [q₁, q₂]; rw [inv_inv, inv_inv]
    have hinv_lt : p₂⁻¹ < p₁⁻¹ := ENNReal.inv_strictAnti hlt
    by_contra hle; push Not at hle
    have h1 : (1 : ℝ≥0∞) ≤ (1 - p₁⁻¹) + p₂⁻¹ := calc
      (1 : ℝ≥0∞) = (1 - p₂⁻¹) + p₂⁻¹ := (tsub_add_cancel_of_le hp2inv).symm
      _ ≤ (1 - p₁⁻¹) + p₂⁻¹ := add_le_add hle le_rfl
    have hlt1 : (1 - p₁⁻¹) + p₂⁻¹ < (1 - p₁⁻¹) + p₁⁻¹ :=
      ENNReal.add_lt_add_left (by simp) hinv_lt
    rw [tsub_add_cancel_of_le hp1inv] at hlt1
    exact lt_irrefl _ (hlt1.trans_le h1)
  have hq₁_ge2 : (2 : ℝ≥0∞) ≤ q₁ := hq₂_ge2.trans hq_lt.le
  rw [spectralRadiusVal_holderConjugate qPlus qMinus (p := p₁) (q := q₁),
    spectralRadiusVal_holderConjugate qPlus qMinus (p := p₂) (q := q₂)]
  exact strictMonoOn_spectralRadiusVal_Ici_two hp hm hq₂_ge2 hq₁_ge2 hq_lt

/-- Global minimum at `p = 2` (`Fig:spectral_radius_for_p'=4.32`): for all `1 ≤ p ≤ ∞`,
`bandOuter qPlus qMinus ≤ spectralRadiusVal qPlus qMinus p`. -/
theorem bandOuter_le_spectralRadiusVal {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) : bandOuter qPlus qMinus ≤ spectralRadiusVal qPlus qMinus p := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  rw [← spectralRadiusVal_two_eq_bandOuter hp0 hm0]
  rcases le_total p 2 with hp2 | hp2
  · exact (strictAntiOn_spectralRadiusVal_Icc_one_two hp hm).antitoneOn ⟨hp1, hp2⟩
      ⟨by norm_num, le_rfl⟩ hp2
  · exact (strictMonoOn_spectralRadiusVal_Ici_two hp hm).monotoneOn (by simp) hp2 hp2

/-- Real-exponent asymptotic limit (`Fig:spectral_radius_for_p'=4.32`): as `p → +∞` in `ℝ`,
`spectralRadiusVal qPlus qMinus (ENNReal.ofReal p) → 1`. -/
theorem tendsto_spectralRadiusVal_atTop {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    Tendsto (fun p : ℝ ↦ spectralRadiusVal qPlus qMinus (ENNReal.ofReal p)) atTop (𝓝 1) := by
  have hqm_pos := qmean_pos hp hm
  have h2p : Tendsto (fun p : ℝ ↦ 2 / (ENNReal.ofReal p).toReal) atTop (𝓝 0) := by
    have hev : (fun p : ℝ ↦ 2 / (ENNReal.ofReal p).toReal) =ᶠ[atTop] fun p : ℝ ↦ 2 / p := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp0
      rw [ENNReal.toReal_ofReal hp0]
    exact (tendsto_const_nhds.div_atTop tendsto_id).congr' hev.symm
  have hpow1 : Tendsto (fun p : ℝ ↦ (qmean qPlus qMinus) ^ (2 / (ENNReal.ofReal p).toReal))
      atTop (𝓝 1) := by
    have h0 := (Real.continuousAt_const_rpow (a := qmean qPlus qMinus) (b := 0)
      hqm_pos.ne').tendsto.comp h2p
    rw [Real.rpow_zero] at h0
    exact h0
  have hpow2 : Tendsto (fun p : ℝ ↦ (qmean qPlus qMinus) ^ (2 - 2 / (ENNReal.ofReal p).toReal))
      atTop (𝓝 ((qPlus : ℝ) * qMinus)) := by
    have hlim : Tendsto (fun p : ℝ ↦ 2 - 2 / (ENNReal.ofReal p).toReal) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub h2p
    have h2 := (Real.continuousAt_const_rpow (a := qmean qPlus qMinus) (b := 2)
      hqm_pos.ne').tendsto.comp hlim
    have hq2 : (qmean qPlus qMinus) ^ (2 : ℝ) = (qPlus : ℝ) * qMinus := by
      simpa using (Real.rpow_natCast (qmean qPlus qMinus) 2).trans (qmean_sq qPlus qMinus)
    rwa [hq2] at h2
  have hden : ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) ≠ 0 := by positivity
  have hrad : Tendsto (fun p : ℝ ↦ (((qPlus : ℝ) + qMinus +
      (qmean qPlus qMinus) ^ (2 / (ENNReal.ofReal p).toReal) +
      (qmean qPlus qMinus) ^ (2 - 2 / (ENNReal.ofReal p).toReal)) /
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)))) atTop (𝓝 1) := by
    have hnum := (((tendsto_const_nhds (x := (qPlus : ℝ) + qMinus)).add hpow1).add hpow2).div_const
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))
    have hid : ((qPlus : ℝ) + qMinus + 1 + (qPlus : ℝ) * qMinus) /
        (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) = 1 := by
      rw [div_eq_one_iff_eq hden]; ring
    rwa [hid] at hnum
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hrad
  rw [Real.sqrt_one] at hsqrt
  simp_rw [spectralRadiusVal_def]
  exact hsqrt

/-- Punctured `ℝ≥0∞` asymptotic limit as `p → ∞` from below:
`spectralRadiusVal qPlus qMinus p → 1`. -/
theorem tendsto_spectralRadiusVal_nhdsWithin_top {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) :
    Tendsto (spectralRadiusVal qPlus qMinus) (𝓝[<] (∞ : ℝ≥0∞)) (𝓝 1) := by
  have htoReal : Tendsto ENNReal.toReal (𝓝[<] (∞ : ℝ≥0∞)) atTop := by
    rw [tendsto_atTop]
    intro b
    refine Filter.Eventually.mono (Ioo_mem_nhdsLT (ENNReal.ofReal_lt_top (r := max b 1))) ?_
    intro p hp_mem
    have hge : ENNReal.ofReal (max b 1) ≤ p := hp_mem.1.le
    have htop : p ≠ ∞ := hp_mem.2.ne
    have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htop).mpr hge
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    exact (le_max_left b 1).trans hto
  have hcomp := (tendsto_spectralRadiusVal_atTop hp hm).comp htoReal
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp_lt : p < ∞)
  simp [ENNReal.ofReal_toReal hp_lt.ne]

end MonotonicityAndAsymptotics

/-! ### 3. Joint Non-Vacuity Witnesses on `semiHomogeneousTree` Models -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness on the infinite strictly semi-homogeneous tree
`semiHomogeneousTree 2 5` (`q_+ = 2 < q_- = 5`): exhibits `IsSemiHomogeneousTree`, infinitude,
non-regularity, disconnected `ℓ^2`-spectrum with `0 ∈ spectrum` isolated from `Σ_2`, and connected
`ℓ^4`-spectrum with `0 ∈ sigmaEllipse`. -/
theorem witness_semiHomogeneousTree_two_five :
    let G := semiHomogeneousTree 2 5
    let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
    let h := isSemiHomogeneousTree_two_five
    G.IsSemiHomogeneousTree o 2 5 ∧ Infinite (SemiHomogeneousVertex 2 5) ∧
      (∀ d : ℕ, ¬ G.IsRegularOfDegree d) ∧
      (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) ∧
      ¬ IsConnected (spectrum ℂ (laplacianCLM h 2)) ∧
      (0 : ℂ) ∉ closure (spectrum ℂ (laplacianCLM h 2) \ {0}) ∧
      (∀ [Fact ((1 : ℝ≥0∞) ≤ 4)], IsConnected (spectrum ℂ (laplacianCLM h 4))) ∧
      spectralRadius ℂ (laplacianCLM h 2) = ENNReal.ofReal (bandOuter 2 5) ∧
      bandOuter 2 5 < 1 := by
  let G := semiHomogeneousTree 2 5
  let o : SemiHomogeneousVertex 2 5 := SphericallySymmetricVertex.root (semiHomogeneousDeg 2 5)
  let h := isSemiHomogeneousTree_two_five
  have hp : 1 < (2 : ℕ) := by decide
  have hm : 1 < (5 : ℕ) := by decide
  have hpc1_lt : ENNReal.ofReal (pCrit (min 2 5) (max 2 5)) < (2 : ℝ≥0∞) := by
    have hp_lt : pCrit 2 5 < 2 := by
      rw [pCrit_eq_one_add (by decide) (by decide)]
      have hlog : Real.log 2 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith [(div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 5))).mpr hlog]
    simpa [min_eq_left, max_eq_right] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hp_lt
  have h2_lt_pc2 : (2 : ℝ≥0∞) < ENNReal.ofReal (pCrit (max 2 5) (min 2 5)) := by
    have h2_lt : 2 < pCrit 5 2 := by
      rw [pCrit_eq_one_add (by decide) (by decide)]
      have hlog : Real.log 2 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith [(one_lt_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog]
    simpa [min_eq_left, max_eq_right] using
      (ENNReal.ofReal_lt_ofReal_iff ((by norm_num : (0 : ℝ) < 2).trans h2_lt)).mpr h2_lt
  have hpc2_le4 : ENNReal.ofReal (pCrit (max 2 5) (min 2 5)) ≤ (4 : ℝ≥0∞) := by
    have hle : pCrit 5 2 ≤ 4 := by
      rw [pCrit_eq_one_add (by decide) (by decide)]
      have h58 : (5 : ℝ) < 2 ^ (3 : ℕ) := by norm_num
      have hlog5 : Real.log 5 < 3 * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_lt_log (by norm_num) h58
      have hdiv : Real.log 5 / Real.log 2 < 3 :=
        (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr (by linarith)
      linarith
    simpa [min_eq_left, max_eq_right] using
      (ENNReal.ofReal_le_ofReal hle : ENNReal.ofReal (pCrit 5 2) ≤ ENNReal.ofReal 4)
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) := by
    rw [spectrum_laplacianCLM_eq h hp hm 2]; exact Or.inr rfl
  have h0_not_ell : (0 : ℂ) ∉ sigmaEllipse 2 5 2 := by
    rw [zero_mem_sigmaEllipse_iff_pCrit hp hm (by norm_num)]
    exact not_or.mpr ⟨not_le.mpr hpc1_lt, not_le.mpr h2_lt_pc2⟩
  have hdisc : ¬ IsConnected (spectrum ℂ (laplacianCLM h 2)) := by
    rwa [isConnected_spectrum_laplacianCLM_iff h hp hm 2]
  have hisol := (isolated_zero_and_split_spectrum_laplacianCLM h hp hm hpc1_lt h2_lt_pc2).1
  have hconn4 : ∀ [Fact ((1 : ℝ≥0∞) ≤ 4)], IsConnected (spectrum ℂ (laplacianCLM h 4)) := by
    intro _
    rw [isConnected_spectrum_laplacianCLM_iff_pCrit h hp hm 4]
    exact Or.inr hpc2_le4
  have hrad : spectralRadius ℂ (laplacianCLM h 2) = ENNReal.ofReal (bandOuter 2 5) := by
    rw [spectralRadius_laplacianCLM_eq h hp hm 2, spectralRadiusVal_two_eq_bandOuter (by omega)
      (by omega)]
  have hb_lt1 : bandOuter 2 5 < 1 := by
    rw [← spectralRadiusVal_two_eq_bandOuter (by omega) (by omega)]
    have h4 : (2 : ℝ≥0∞) < 4 := by norm_num
    exact (strictMonoOn_spectralRadiusVal_Ici_two hp hm (by simp) (by simp; norm_num) h4).trans_le
      (spectralRadiusVal_le_one 2 5 (by norm_num))
  exact ⟨h, infinite_semiHomogeneousVertex_two_five,
    not_isRegularOfDegree_semiHomogeneousTree_two_five, h0_mem, hdisc, hisol, hconn4, hrad, hb_lt1⟩

/-- Joint non-vacuity witness on the swapped infinite tree `semiHomogeneousTree 5 2`
(`q_+ = 5 > q_- = 2`): `0 ∈ spectrum ℂ (laplacianCLM h 2)` holds while `0 ∈ sigmaEllipse` fails,
and `0` lies in `spectrum` on `V_-` (`laplacianSqMinusCLM`) but not `V_+` (`laplacianSqPlusCLM`). -/
theorem witness_semiHomogeneousTree_five_two :
    let G := semiHomogeneousTree 5 2
    let o : SemiHomogeneousVertex 5 2 := SphericallySymmetricVertex.root (semiHomogeneousDeg 5 2)
    let h := isSemiHomogeneousTree_semiHomogeneousTree 5 2
    G.IsSemiHomogeneousTree o 5 2 ∧ Infinite (SemiHomogeneousVertex 5 2) ∧
      (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) ∧
      (0 : ℂ) ∉ spectrum ℂ (laplacianSqPlusCLM h 2) ∧
      (0 : ℂ) ∈ spectrum ℂ (laplacianSqMinusCLM h 2) ∧
      ¬ IsConnected (spectrum ℂ (laplacianCLM h 2)) ∧
      spectralRadius ℂ (laplacianCLM h 2) = ENNReal.ofReal (bandOuter 5 2) := by
  let G := semiHomogeneousTree 5 2
  let o : SemiHomogeneousVertex 5 2 := SphericallySymmetricVertex.root (semiHomogeneousDeg 5 2)
  let h := isSemiHomogeneousTree_semiHomogeneousTree 5 2
  have hp : 1 < (5 : ℕ) := by decide
  have hm : 1 < (2 : ℕ) := by decide
  have hpc1_lt : ENNReal.ofReal (pCrit (min 5 2) (max 5 2)) < (2 : ℝ≥0∞) := by
    have hp_lt : pCrit 2 5 < 2 := by
      rw [pCrit_eq_one_add (by decide) (by decide)]
      have hlog : Real.log 2 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith [(div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 5))).mpr hlog]
    simpa [min_eq_right, max_eq_left] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hp_lt
  have h2_lt_pc2 : (2 : ℝ≥0∞) < ENNReal.ofReal (pCrit (max 5 2) (min 5 2)) := by
    have h2_lt : 2 < pCrit 5 2 := by
      rw [pCrit_eq_one_add (by decide) (by decide)]
      have hlog : Real.log 2 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith [(one_lt_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog]
    simpa [min_eq_right, max_eq_left] using
      (ENNReal.ofReal_lt_ofReal_iff ((by norm_num : (0 : ℝ) < 2).trans h2_lt)).mpr h2_lt
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) := by
    rw [spectrum_laplacianCLM_eq h hp hm 2]; exact Or.inr rfl
  have h0_not_ell : (0 : ℂ) ∉ sigmaEllipse 5 2 2 := by
    rw [zero_mem_sigmaEllipse_iff_pCrit hp hm (by norm_num)]
    exact not_or.mpr ⟨not_le.mpr hpc1_lt, not_le.mpr h2_lt_pc2⟩
  have h0_not_plus : (0 : ℂ) ∉ spectrum ℂ (laplacianSqPlusCLM h 2) := by
    rw [spectrum_laplacianSqPlusCLM_eq h hp hm 2]
    have hnot : ¬ (5 < 2 ∧ ENNReal.ofReal (pCrit 5 2) < 2) := by omega
    simpa [hnot] using h0_not_ell
  have h0_mem_minus : (0 : ℂ) ∈ spectrum ℂ (laplacianSqMinusCLM h 2) := by
    rw [spectrum_laplacianSqMinusCLM_eq h hp hm 2]
    right; simp [show ENNReal.ofReal (pCrit 2 5) < 2 by simpa [min_eq_right, max_eq_left]
      using hpc1_lt]
  have hdisc : ¬ IsConnected (spectrum ℂ (laplacianCLM h 2)) := by
    rwa [isConnected_spectrum_laplacianCLM_iff h hp hm 2]
  have hrad : spectralRadius ℂ (laplacianCLM h 2) = ENNReal.ofReal (bandOuter 5 2) := by
    rw [spectralRadius_laplacianCLM_eq h hp hm 2, spectralRadiusVal_two_eq_bandOuter (by omega)
      (by omega)]
  exact ⟨h, h.infinite (by decide) (by decide), h0_mem, h0_not_plus, h0_mem_minus, hdisc, hrad⟩

/-- Homogeneous specialization witness `semiHomogeneousTree 3 3` (`q_+ = q_- = 3`, `4`-regular):
connected `ℓ^p`-spectrum across all `1 ≤ p ≤ ∞` and Kesten spectral radius `√3 / 2`. -/
theorem witness_semiHomogeneousTree_three_three :
    let G := semiHomogeneousTree 3 3
    let o : SemiHomogeneousVertex 3 3 := SphericallySymmetricVertex.root (semiHomogeneousDeg 3 3)
    let h := isSemiHomogeneousTree_semiHomogeneousTree 3 3
    G.IsSemiHomogeneousTree o 3 3 ∧ G.IsRegularOfDegree 4 ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsConnected (spectrum ℂ (laplacianCLM h p))) ∧
      spectralRadius ℂ (laplacianCLM h 2) = ENNReal.ofReal (Real.sqrt 3 / 2) := by
  let G := semiHomogeneousTree 3 3
  let o : SemiHomogeneousVertex 3 3 := SphericallySymmetricVertex.root (semiHomogeneousDeg 3 3)
  let h := isSemiHomogeneousTree_semiHomogeneousTree 3 3
  have hp : 1 < (3 : ℕ) := by decide
  refine ⟨h, isRegularOfDegree_semiHomogeneousTree_diag 3, fun p _ ↦ ?_, ?_⟩
  · rw [isConnected_spectrum_laplacianCLM_iff h hp hp p, zero_mem_sigmaEllipse_iff (by omega)
      (by omega), min_self, qmean_diag]
    exact Real.rpow_le_self_of_one_le (by norm_num) (sub_le_self 1 (tauExp_nonneg p))
  · rw [spectralRadius_laplacianCLM_eq h hp hp 2,
      spectralRadiusVal_two_eq_bandOuter (by omega) (by omega), bandOuter_def]
    have h33 : (Real.sqrt ((3 : ℕ) : ℝ) + Real.sqrt ((3 : ℕ) : ℝ)) /
        Real.sqrt ((((3 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) + 1)) = Real.sqrt 3 / 2 := by
      have h16 : Real.sqrt ((((3 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) + 1)) = 4 := by
        rw [← sq, Real.sqrt_sq (by norm_num)]; norm_num
      rw [h16]; norm_num; ring
    rw [h33]

end NonVacuityWitnesses

end Papers.arxiv_2208_00910
