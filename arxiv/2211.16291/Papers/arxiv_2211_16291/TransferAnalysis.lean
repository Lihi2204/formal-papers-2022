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

public import Papers.arxiv_2211_16291.TransferNorms

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Matrix.Basis

/-!
# Asymptotic Limits, Continuity, Integrability, and Maximum Modulus for `RH_∞`

This module develops frequency-domain asymptotics (`limitAtInf`), continuity and boundedness of
`RL_∞` transfer matrices on `jℝ`, `L²` integrability of `RL_2` transfer matrices, and the
right-half-plane maximum modulus principle for `RH_∞` transfer matrices (`arxiv.tex` Section 1.3).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Asymptotics, Continuity, Boundedness, and Integrability -/

section RationalAsymptotics

/-- Leading real constant term at `s = ∞` for a rational function `f : RatFunc ℝ`. -/
def limitAtInfEntry (f : RatFunc ℝ) : ℝ :=
  if f.num.natDegree = f.denom.natDegree then f.num.leadingCoeff else 0

/-- Matrix of asymptotic limits `F(∞)` for a rational transfer matrix `F`. -/
def limitAtInf {p m : Type*} (F : Matrix p m (RatFunc ℝ)) : Matrix p m ℝ :=
  F.map limitAtInfEntry

theorem limitAtInf_def {p m : Type*} (F : Matrix p m (RatFunc ℝ)) :
    limitAtInf F = F.map limitAtInfEntry :=
  rfl

@[simp]
theorem limitAtInf_apply {p m : Type*} (F : Matrix p m (RatFunc ℝ)) (i : p) (j : m) :
    limitAtInf F i j = limitAtInfEntry (F i j) :=
  rfl

private lemma polynomial_continuous_eval (q : Polynomial ℂ) :
    Continuous fun z : ℂ ↦ q.eval z := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range]
  induction (Finset.range (q.natDegree + 1)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_pow a)).add ih

private lemma isStrictlyProperEntry_algebraMap_div {a b : Polynomial ℝ} (hb : b ≠ 0)
    (hlt : a.degree < b.degree) :
    IsStrictlyProperEntry (algebraMap ℝ[X] (RatFunc ℝ) a / algebraMap ℝ[X] (RatFunc ℝ) b) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [isStrictlyProperEntry_iff_degree_lt]
    set z : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) a / algebraMap ℝ[X] (RatFunc ℝ) b
    have hnd : z.num * b = a * z.denom :=
      (RatFunc.num_mul_eq_mul_denom_iff hb).mpr rfl
    have hnum0 : z.num ≠ 0 := RatFunc.num_ne_zero (div_ne_zero (RatFunc.algebraMap_ne_zero ha)
      (RatFunc.algebraMap_ne_zero hb))
    have hdeg_eq := congrArg Polynomial.degree hnd
    rw [Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hnum0,
      Polynomial.degree_eq_natDegree hb, Polynomial.degree_eq_natDegree ha,
      Polynomial.degree_eq_natDegree z.denom_ne_zero] at hdeg_eq
    rw [Polynomial.degree_eq_natDegree ha, Polynomial.degree_eq_natDegree hb] at hlt
    rw [Polynomial.degree_eq_natDegree hnum0, Polynomial.degree_eq_natDegree z.denom_ne_zero]
    norm_cast at hdeg_eq hlt ⊢
    omega

lemma isStrictlyProperEntry_sub_limitAtInfEntry {f : RatFunc ℝ} (hf : IsProperEntry f) :
    IsStrictlyProperEntry (f - RatFunc.C (limitAtInfEntry f)) := by
  by_cases hf0 : f = 0
  · simp [hf0, limitAtInfEntry]
  · have hnum0 : f.num ≠ 0 := RatFunc.num_ne_zero hf0
    have hnat : f.num.natDegree ≤ f.denom.natDegree := by
      rw [isProperEntry_iff_degree_le, Polynomial.degree_eq_natDegree hnum0,
        Polynomial.degree_eq_natDegree f.denom_ne_zero, Nat.cast_le] at hf
      exact hf
    by_cases heq : f.num.natDegree = f.denom.natDegree
    · set d : ℝ := f.num.leadingCoeff
      have hd_eq : limitAtInfEntry f = d := by
        simp only [limitAtInfEntry, heq, ↓reduceIte]; rfl
      rw [hd_eq]
      have hrepr : f - RatFunc.C d =
          algebraMap ℝ[X] (RatFunc ℝ) (f.num - Polynomial.C d * f.denom) /
            algebraMap ℝ[X] (RatFunc ℝ) f.denom := by
        conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.algebraMap_C]
        have hden0 : algebraMap ℝ[X] (RatFunc ℝ) f.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero f.denom_ne_zero
        field_simp [hden0]
        rw [← map_mul, ← map_sub, mul_comm f.denom]
      rw [hrepr]
      refine isStrictlyProperEntry_algebraMap_div f.denom_ne_zero ?_
      have hd0 : d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hnum0
      have hq_deg : (Polynomial.C d * f.denom).degree = f.denom.degree :=
        Polynomial.degree_C_mul hd0
      have hnum_deg : f.num.degree = f.denom.degree := by
        rw [Polynomial.degree_eq_natDegree hnum0,
          Polynomial.degree_eq_natDegree f.denom_ne_zero, heq]
      have hq_lc : (Polynomial.C d * f.denom).leadingCoeff = d := by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_C_mul hd0, Polynomial.coeff_C_mul,
          ← Polynomial.leadingCoeff, f.monic_denom.leadingCoeff, mul_one]
      exact (Polynomial.degree_sub_lt_left (hnum_deg.trans hq_deg.symm) hnum0 hq_lc.symm).trans_eq
        hnum_deg
    · have hd_eq : limitAtInfEntry f = 0 := by simp [limitAtInfEntry, heq]
      rw [hd_eq, map_zero, sub_zero, isStrictlyProperEntry_iff_degree_lt,
        Polynomial.degree_eq_natDegree hnum0, Polynomial.degree_eq_natDegree f.denom_ne_zero,
        Nat.cast_lt]
      omega

private lemma poly_norm_eval_le (q : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖(q.map Complex.ofRealHom).eval z‖ ≤ C * ‖z‖ ^ q.natDegree := by
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun z hz ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
  calc ‖∑ i ∈ Finset.range (q.natDegree + 1), (q.map Complex.ofRealHom).coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1),
          ‖(q.map Complex.ofRealHom).coeff i * z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * ‖z‖ ^ q.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, Polynomial.coeff_map, norm_pow]
        change ‖(q.coeff i : ℂ)‖ * ‖z‖ ^ i ≤ |q.coeff i| * ‖z‖ ^ q.natDegree
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hi_le) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|) * ‖z‖ ^ q.natDegree :=
        (Finset.sum_mul _ _ _).symm

private lemma monic_poly_norm_eval_lower {q : Polynomial ℝ} (hq : q.Monic) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      (1 / 2 : ℝ) * ‖z‖ ^ q.natDegree ≤ ‖(q.map Complex.ofRealHom).eval z‖ := by
  by_cases hdeg0 : q.natDegree = 0
  · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq hdeg0
    refine ⟨1, le_rfl, fun z _ ↦ ?_⟩
    simp [hq1]
    norm_num
  · set d := q.natDegree
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hdeg0
    set M₀ : ℝ := ∑ i ∈ Finset.range d, |q.coeff i|
    have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨max 1 (2 * M₀), le_max_left _ _, fun z hz ↦ ?_⟩
    have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 (2 * M₀)).trans hz
    have hzM : 2 * M₀ ≤ ‖z‖ := (le_max_right 1 (2 * M₀)).trans hz
    set qc := q.map Complex.ofRealHom
    have hq_split : qc.eval z = z ^ d + ∑ i ∈ Finset.range d, qc.coeff i * z ^ i := by
      rw [Polynomial.eval_eq_sum_range,
        Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective, Finset.sum_range_succ,
        add_comm]
      have hlc : qc.coeff d = 1 := by
        rw [Polynomial.coeff_map]
        change ((q.coeff d : ℝ) : ℂ) = 1
        have hq_lc : q.coeff d = 1 := hq.leadingCoeff
        rw [hq_lc, Complex.ofReal_one]
      rw [hlc, one_mul]
    have htail : ‖∑ i ∈ Finset.range d, qc.coeff i * z ^ i‖ ≤ M₀ * ‖z‖ ^ (d - 1) := by
      calc ‖∑ i ∈ Finset.range d, qc.coeff i * z ^ i‖
          ≤ ∑ i ∈ Finset.range d, ‖qc.coeff i * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range d, |q.coeff i| * ‖z‖ ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
            rw [norm_mul, Polynomial.coeff_map, norm_pow]
            change ‖(q.coeff i : ℂ)‖ * ‖z‖ ^ i ≤ |q.coeff i| * ‖z‖ ^ (d - 1)
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hi_le) (abs_nonneg _)
        _ = M₀ * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    calc (1 / 2 : ℝ) * ‖z‖ ^ d
        = (1 / 2 : ℝ) * ‖z‖ * ‖z‖ ^ (d - 1) := by rw [hpow]; ring
      _ ≤ (‖z‖ - M₀) * ‖z‖ ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ‖z ^ d‖ - M₀ * ‖z‖ ^ (d - 1) := by rw [norm_pow, hpow]; ring
      _ ≤ ‖z ^ d‖ - ‖-(∑ i ∈ Finset.range d, qc.coeff i * z ^ i)‖ := by
          rw [norm_neg]; exact sub_le_sub_left htail _
      _ ≤ ‖z ^ d - -(∑ i ∈ Finset.range d, qc.coeff i * z ^ i)‖ := norm_sub_norm_le _ _
      _ = ‖qc.eval z‖ := by rw [sub_neg_eq_add, hq_split]

lemma exists_norm_evalEntry_le_div_of_isStrictlyProper {r : RatFunc ℝ}
    (hr : IsStrictlyProperEntry r) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      (denomPolyℂ r).eval z ≠ 0 ∧ ‖evalEntry r z‖ ≤ C / ‖z‖ := by
  by_cases hr0 : r = 0
  · refine ⟨0, 1, le_rfl, le_rfl, fun z _ ↦ ?_⟩
    simp [hr0]
  · obtain ⟨C₁, hC₁, hnum⟩ := poly_norm_eval_le r.num
    obtain ⟨R, hR1, hden⟩ := monic_poly_norm_eval_lower r.monic_denom
    have hnat : r.num.natDegree < r.denom.natDegree := by
      rw [isStrictlyProperEntry_iff_degree_lt,
        Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hr0),
        Polynomial.degree_eq_natDegree r.denom_ne_zero, Nat.cast_lt] at hr
      exact hr
    refine ⟨2 * C₁, R, by positivity, hR1, fun z hz ↦ ?_⟩
    have hz1 : 1 ≤ ‖z‖ := hR1.trans hz
    have hz_pos : 0 < ‖z‖ := by positivity
    have hden_lb : (1 / 2 : ℝ) * ‖z‖ ^ r.denom.natDegree ≤ ‖(denomPolyℂ r).eval z‖ :=
      hden z hz
    have hden_pos : 0 < ‖(denomPolyℂ r).eval z‖ :=
      lt_of_lt_of_le (by positivity) hden_lb
    refine ⟨norm_pos_iff.mp hden_pos, ?_⟩
    rw [evalEntry_def, RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map,
      norm_div]
    change ‖(r.num.map Complex.ofRealHom).eval z‖ / ‖(denomPolyℂ r).eval z‖ ≤ (2 * C₁) / ‖z‖
    have hpow_le : ‖z‖ ^ (r.num.natDegree + 1) ≤ ‖z‖ ^ r.denom.natDegree :=
      pow_le_pow_right₀ hz1 hnat
    have hnum_le : ‖(r.num.map Complex.ofRealHom).eval z‖ * ‖z‖ ≤
        (2 * C₁) * ‖(denomPolyℂ r).eval z‖ := by
      calc ‖(r.num.map Complex.ofRealHom).eval z‖ * ‖z‖
          ≤ (C₁ * ‖z‖ ^ r.num.natDegree) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (hnum z hz1) hz_pos.le
        _ = C₁ * ‖z‖ ^ (r.num.natDegree + 1) := by rw [pow_succ]; ring
        _ ≤ C₁ * ‖z‖ ^ r.denom.natDegree := mul_le_mul_of_nonneg_left hpow_le hC₁
        _ = (2 * C₁) * ((1 / 2 : ℝ) * ‖z‖ ^ r.denom.natDegree) := by ring
        _ ≤ (2 * C₁) * ‖(denomPolyℂ r).eval z‖ :=
            mul_le_mul_of_nonneg_left hden_lb (by positivity)
    exact (div_le_div_iff₀ hden_pos hz_pos).mpr hnum_le

lemma tendsto_evalEntry_zero_of_isStrictlyProper {r : RatFunc ℝ}
    (hr : IsStrictlyProperEntry r) :
    ∀ ε > 0, ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      (denomPolyℂ r).eval z ≠ 0 ∧ ‖evalEntry r z‖ ≤ ε := by
  obtain ⟨C, R₀, hC, hR₀, hle⟩ := exists_norm_evalEntry_le_div_of_isStrictlyProper hr
  intro ε hε
  refine ⟨max R₀ (C / ε), le_max_of_le_left hR₀, fun z hz ↦ ?_⟩
  have hzR₀ : R₀ ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hzC : C / ε ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (hR₀.trans hzR₀)
  obtain ⟨hne, hdiv⟩ := hle z hzR₀
  refine ⟨hne, hdiv.trans ?_⟩
  rw [div_le_iff₀ hz_pos]
  calc C ≤ ‖z‖ * ε := (div_le_iff₀ hε).mp hzC
    _ = ε * ‖z‖ := mul_comm _ _

lemma tendsto_evalEntry_limitAtInf_of_isProper {f : RatFunc ℝ} (hf : IsProperEntry f) :
    ∀ ε > 0, ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      (denomPolyℂ f).eval z ≠ 0 ∧ ‖evalEntry f z - (limitAtInfEntry f : ℂ)‖ ≤ ε := by
  obtain ⟨R₁, hR₁, hden⟩ := monic_poly_norm_eval_lower f.monic_denom
  intro ε hε
  obtain ⟨R, _, hR_bd⟩ :=
    tendsto_evalEntry_zero_of_isStrictlyProper (isStrictlyProperEntry_sub_limitAtInfEntry hf) ε hε
  refine ⟨max R₁ R, le_max_of_le_left hR₁, fun z hz ↦ ?_⟩
  have hden1 : (denomPolyℂ f).eval z ≠ 0 := by
    have hz1 : R₁ ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (hR₁.trans hz1)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hden z hz1))
  have hC : (denomPolyℂ (RatFunc.C (limitAtInfEntry f))).eval z ≠ 0 := by
    simp
  have hsub : evalEntry (f - RatFunc.C (limitAtInfEntry f)) z =
      evalEntry f z - (limitAtInfEntry f : ℂ) := by
    rw [evalEntry_sub hden1 hC, ← RatFunc.algebraMap_eq_C, evalEntry_algebraMap_real]
  rw [← hsub]
  exact ⟨hden1, (hR_bd z ((le_max_right _ _).trans hz)).2⟩

theorem continuous_evalEntry_imagAxis {f : RatFunc ℝ}
    (hf : ∀ ω : ℝ, (denomPolyℂ f).eval (Complex.I * ω) ≠ 0) :
    Continuous fun ω : ℝ ↦ evalEntry f (Complex.I * ω) := by
  have h_eq : (fun ω : ℝ ↦ evalEntry f (Complex.I * ω)) =
      fun ω : ℝ ↦ (f.num.map Complex.ofRealHom).eval (Complex.I * ω) /
        (denomPolyℂ f).eval (Complex.I * ω) := by
    ext ω; simp [evalEntry_def, RatFunc.eval, Polynomial.eval₂_eq_eval_map, denomPolyℂ_def]
  rw [h_eq]
  have hline : Continuous fun ω : ℝ ↦ Complex.I * (ω : ℂ) :=
    continuous_const.mul Complex.continuous_ofReal
  exact ((polynomial_continuous_eval _).comp hline).div
    ((polynomial_continuous_eval _).comp hline) hf

theorem continuous_evalTransfer_imagAxis {p m : Type*} {F : Matrix p m (RatFunc ℝ)}
    (hF : HasNoImagPole F) :
    Continuous fun ω : ℝ ↦ evalTransfer F (Complex.I * ω) := by
  refine continuous_matrix fun i j ↦ ?_
  exact continuous_evalEntry_imagAxis (hF i j)

theorem bddAbove_norm_evalEntry_imagAxis {f : RatFunc ℝ}
    (hf : IsProperEntry f) (hpol : ∀ ω : ℝ, (denomPolyℂ f).eval (Complex.I * ω) ≠ 0) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖evalEntry f (Complex.I * ω)‖) := by
  obtain ⟨R, hR1, hbd⟩ := tendsto_evalEntry_limitAtInf_of_isProper hf 1 one_pos
  have hcont : Continuous fun ω : ℝ ↦ ‖evalEntry f (Complex.I * ω)‖ :=
    (continuous_evalEntry_imagAxis hpol).norm
  have hcpt : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hcpt.bddAbove_image hcont.continuousOn
  refine ⟨max M₁ (|limitAtInfEntry f| + 1), ?_⟩
  rintro _ ⟨ω, rfl⟩
  by_cases hω : ω ∈ Set.Icc (-R) R
  · exact le_trans (hM₁ ⟨ω, hω, rfl⟩) (le_max_left _ _)
  · have hR_abs : R ≤ |ω| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hω
      rcases hω with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnorm : R ≤ ‖Complex.I * (ω : ℂ)‖ := by
      simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hR_abs
    have hdiff := (hbd (Complex.I * ω) hnorm).2
    have htri : ‖evalEntry f (Complex.I * ω)‖ ≤
        ‖evalEntry f (Complex.I * ω) - (limitAtInfEntry f : ℂ)‖ +
          ‖(limitAtInfEntry f : ℂ)‖ :=
      norm_le_norm_sub_add _ _
    have hlim : ‖(limitAtInfEntry f : ℂ)‖ = |limitAtInfEntry f| := by
      simp [Complex.norm_real, Real.norm_eq_abs]
    linarith [le_max_right M₁ (|limitAtInfEntry f| + 1)]

theorem integrable_normSq_evalEntry_imagAxis {f : RatFunc ℝ}
    (hf : IsStrictlyProperEntry f) (hpol : ∀ ω : ℝ, (denomPolyℂ f).eval (Complex.I * ω) ≠ 0) :
    Integrable (fun ω : ℝ ↦ ‖evalEntry f (Complex.I * ω)‖ ^ 2) volume := by
  obtain ⟨C, R, hC, hR1, hle⟩ := exists_norm_evalEntry_le_div_of_isStrictlyProper hf
  have hcont : Continuous fun ω : ℝ ↦ ‖evalEntry f (Complex.I * ω)‖ ^ 2 :=
    ((continuous_evalEntry_imagAxis hpol).norm).pow 2
  have hcpt : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hcpt.bddAbove_image hcont.continuousOn
  have hM₁_nn : 0 ≤ M₁ :=
    le_trans (sq_nonneg _) (hM₁ ⟨0, ⟨by linarith, by linarith⟩, rfl⟩)
  let K : ℝ := max (M₁ * (1 + R ^ 2)) (2 * C ^ 2)
  have hK_nn : 0 ≤ K := le_max_of_le_right (by positivity)
  refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hω : ω ∈ Set.Icc (-R) R
  · have h1R : 1 + ω ^ 2 ≤ 1 + R ^ 2 := by
      have habs : |ω| ≤ R := abs_le.mpr hω
      nlinarith [sq_abs ω, abs_nonneg ω]
    have hpos : 0 < 1 + ω ^ 2 := by positivity
    calc ‖evalEntry f (Complex.I * ω)‖ ^ 2
        ≤ M₁ := hM₁ ⟨ω, hω, rfl⟩
      _ = M₁ * (1 + ω ^ 2) * (1 + ω ^ 2)⁻¹ := by field_simp
      _ ≤ M₁ * (1 + R ^ 2) * (1 + ω ^ 2)⁻¹ := by gcongr
      _ ≤ K * (1 + ω ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hR_abs : R ≤ |ω| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hω
      rcases hω with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnorm : R ≤ ‖Complex.I * (ω : ℂ)‖ := by
      simpa [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hR_abs
    have h1ω : 1 ≤ |ω| := hR1.trans hR_abs
    have hω_sq : 1 + ω ^ 2 ≤ 2 * ω ^ 2 := by nlinarith [sq_abs ω]
    have hdiv := (hle (Complex.I * ω) hnorm).2
    have hnorm_eq : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
      simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq] at hdiv
    have hnn_lhs : 0 ≤ ‖evalEntry f (Complex.I * (ω : ℂ))‖ + C / |ω| :=
      add_nonneg (norm_nonneg _) (div_nonneg hC (abs_nonneg ω))
    have hsq_le : ‖evalEntry f (Complex.I * (ω : ℂ))‖ ^ 2 ≤ C ^ 2 / ω ^ 2 := by
      calc ‖evalEntry f (Complex.I * (ω : ℂ))‖ ^ 2
          ≤ (C / |ω|) ^ 2 := sq_le_sq' (by linarith) hdiv
        _ = C ^ 2 / ω ^ 2 := by rw [div_pow, sq_abs]
    have hω_pos : 0 < ω ^ 2 := by nlinarith
    have hinv_le : (ω ^ 2)⁻¹ ≤ 2 * (1 + ω ^ 2)⁻¹ := by
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hω_pos (by positivity)]
      linarith
    calc ‖evalEntry f (Complex.I * (ω : ℂ))‖ ^ 2
        ≤ C ^ 2 / ω ^ 2 := hsq_le
      _ = C ^ 2 * (ω ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ C ^ 2 * (2 * (1 + ω ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv_le (sq_nonneg C)
      _ = (2 * C ^ 2) * (1 + ω ^ 2)⁻¹ := by ring
      _ ≤ K * (1 + ω ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma matrixOpNorm_le_sqrt_matrixFrobNormSq {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (M : Matrix p m ℂ) :
    matrixOpNorm M ≤ Real.sqrt (matrixFrobNormSq M) := by
  open scoped Matrix.Norms.L2Operator in
  change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ Real.sqrt (matrixFrobNormSq M)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin M).toContinuousLinearMap x‖ ^ 2 ≤
      matrixFrobNormSq M * ‖x‖ ^ 2 := by
    have hx_def : (Matrix.toEuclideanLin M).toContinuousLinearMap x =
        WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl
    rw [hx_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : p, ‖(M *ᵥ x.ofLp) i‖ ^ 2
        = ∑ i : p, ‖∑ j : m, M i j * x.ofLp j‖ ^ 2 := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : p, (∑ j : m, ‖M i j‖ * ‖x.ofLp j‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have htri : ‖∑ j : m, M i j * x.ofLp j‖ ≤ ∑ j : m, ‖M i j‖ * ‖x.ofLp j‖ := by
            simpa [norm_mul] using norm_sum_le (Finset.univ : Finset m) fun j ↦ M i j * x.ofLp j
          have hsum_nn : 0 ≤ ∑ j : m, ‖M i j‖ * ‖x.ofLp j‖ :=
            Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
          exact sq_le_sq' (by linarith [norm_nonneg (∑ j : m, M i j * x.ofLp j)]) htri
      _ ≤ ∑ i : p, (∑ j : m, ‖M i j‖ ^ 2) * (∑ j : m, ‖x.ofLp j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = matrixFrobNormSq M * ∑ j : m, ‖x.ofLp j‖ ^ 2 := by
          rw [matrixFrobNormSq_def, ← Finset.sum_mul]
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (matrixFrobNormSq_nonneg M), Real.sqrt_sq (norm_nonneg x)]

theorem bddAbove_lInfNorm_of_memRLInf {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {F : Matrix p m (RatFunc ℝ)} (hF : MemRLInf F) :
    BddAbove (Set.range fun ω : ℝ ↦ matrixOpNorm (evalTransfer F (Complex.I * ω))) := by
  have hbd : ∀ i : p, ∀ j : m, ∃ Cij : ℝ, 0 ≤ Cij ∧
      ∀ ω : ℝ, ‖evalEntry (F i j) (Complex.I * ω)‖ ^ 2 ≤ Cij := fun i j ↦ by
    obtain ⟨C, hC⟩ := bddAbove_norm_evalEntry_imagAxis (hF.1 i j) (hF.2 i j)
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC ⟨0, rfl⟩)
    exact ⟨C ^ 2, sq_nonneg C, fun ω ↦
      sq_le_sq' (by linarith [norm_nonneg (evalEntry (F i j) (Complex.I * ω))]) (hC ⟨ω, rfl⟩)⟩
  choose C hC_nn hC_le using hbd
  refine ⟨Real.sqrt (∑ i : p, ∑ j : m, C i j), ?_⟩
  rintro _ ⟨ω, rfl⟩
  refine (matrixOpNorm_le_sqrt_matrixFrobNormSq _).trans (Real.sqrt_le_sqrt ?_)
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hC_le i j ω

private lemma integrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) volume) :
    Integrable (fun ω : ℝ ↦ ∑ i ∈ s, g i ω) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

theorem integrable_matrixFrobNormSq_evalTransfer_of_memRL2 {p m : Type*} [Fintype p] [Fintype m]
    {F : Matrix p m (RatFunc ℝ)} (hF : MemRL2 F) :
    Integrable (fun ω : ℝ ↦ matrixFrobNormSq (evalTransfer F (Complex.I * ω))) volume := by
  simp only [matrixFrobNormSq_def, evalTransfer_apply]
  refine integrable_finset_sum _ _ fun i _ ↦ integrable_finset_sum _ _ fun j _ ↦ ?_
  exact integrable_normSq_evalEntry_imagAxis (hF.1 i j) (hF.2 i j)

end RationalAsymptotics

/-! ### 2. Right-Half-Plane Maximum Modulus Principle for `RH_∞` -/

section MaximumModulus

open scoped Matrix.Norms.L2Operator

private lemma differentiableAt_evalEntry {f : RatFunc ℝ} {s : ℂ}
    (hs : (denomPolyℂ f).eval s ≠ 0) :
    DifferentiableAt ℂ (evalEntry f) s := by
  have heq : evalEntry f = fun z : ℂ ↦
      (f.num.map Complex.ofRealHom).eval z / (denomPolyℂ f).eval z := by
    ext z; simp [evalEntry_def, RatFunc.eval, Polynomial.eval₂_eq_eval_map, denomPolyℂ_def]
  rw [heq]
  exact ((f.num.map Complex.ofRealHom).differentiableAt).div
    ((denomPolyℂ f).differentiableAt) hs

private lemma differentiableAt_evalTransfer {p m : Type*} [Finite p] [Finite m]
    {F : Matrix p m (RatFunc ℝ)} {s : ℂ}
    (hs : ∀ i j, (denomPolyℂ (F i j)).eval s ≠ 0) :
    DifferentiableAt ℂ (evalTransfer F) s := by
  have : Fintype p := Fintype.ofFinite p
  have : Fintype m := Fintype.ofFinite m
  classical
  have hdecomp : evalTransfer F = fun z : ℂ ↦
      ∑ i : p, ∑ j : m, evalEntry (F i j) z • Matrix.single i j (1 : ℂ) := by
    ext z a b
    simp only [evalTransfer_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    rw [Finset.sum_eq_single b (fun d _ hdb ↦ by simp [hdb])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp
  rw [hdecomp]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
  exact (differentiableAt_evalEntry (hs i j)).smul_const _

private lemma tendsto_evalTransfer_limitAtInf {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {F : Matrix p m (RatFunc ℝ)} (hF : IsProper F) :
    ∀ ε > 0, ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      (∀ i j, (denomPolyℂ (F i j)).eval z ≠ 0) ∧
        matrixOpNorm (evalTransfer F z - (limitAtInf F).map Complex.ofReal) ≤ ε := by
  intro ε hε
  by_cases hempty : IsEmpty p ∨ IsEmpty m
  · refine ⟨1, le_rfl, fun z _ ↦ ⟨fun i j ↦ ?_, ?_⟩⟩
    · rcases hempty with hp | hm
      · exact (hp.elim i)
      · exact (hm.elim j)
    · have hz : evalTransfer F z - (limitAtInf F).map Complex.ofReal = 0 := by
        ext i j
        rcases hempty with hp | hm
        · exact (hp.elim i)
        · exact (hm.elim j)
      rw [hz, matrixOpNorm_zero]
      exact hε.le
  · have hp : Nonempty p := not_isEmpty_iff.mp fun h ↦ hempty (Or.inl h)
    have hm : Nonempty m := not_isEmpty_iff.mp fun h ↦ hempty (Or.inr h)
    obtain ⟨i₀⟩ := hp
    obtain ⟨j₀⟩ := hm
    have hpm_pos : (0 : ℝ) < Fintype.card p * Fintype.card m :=
      mul_pos (Nat.cast_pos.mpr (@Fintype.card_pos p _ ⟨i₀⟩))
        (Nat.cast_pos.mpr (@Fintype.card_pos m _ ⟨j₀⟩))
    let δ : ℝ := ε / Real.sqrt (Fintype.card p * Fintype.card m)
    have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hpm_pos)
    have h_entry (i : p) (j : m) : ∃ Rij : ℝ, 1 ≤ Rij ∧ ∀ z : ℂ, Rij ≤ ‖z‖ →
        (denomPolyℂ (F i j)).eval z ≠ 0 ∧
          ‖evalEntry (F i j) z - (limitAtInfEntry (F i j) : ℂ)‖ ≤ δ :=
      tendsto_evalEntry_limitAtInf_of_isProper (hF i j) δ hδ
    choose R_mat hR1 hR_bd using h_entry
    have hne_univ : (Finset.univ : Finset (p × m)).Nonempty := ⟨(i₀, j₀), Finset.mem_univ _⟩
    let R : ℝ := Finset.univ.sup' hne_univ fun ij : p × m ↦ R_mat ij.1 ij.2
    have hR_ge1 : 1 ≤ R :=
      (hR1 i₀ j₀).trans (Finset.le_sup' (fun ij : p × m ↦ R_mat ij.1 ij.2)
        (Finset.mem_univ (i₀, j₀)))
    refine ⟨R, hR_ge1, fun z hz ↦ ⟨fun i j ↦ ?_, ?_⟩⟩
    · have hij : R_mat i j ≤ R :=
        Finset.le_sup' (fun ij : p × m ↦ R_mat ij.1 ij.2) (Finset.mem_univ (i, j))
      exact (hR_bd i j z (hij.trans hz)).1
    · refine (matrixOpNorm_le_sqrt_matrixFrobNormSq _).trans ?_
      have hfrob : matrixFrobNormSq (evalTransfer F z - (limitAtInf F).map Complex.ofReal) ≤
          (Fintype.card p * Fintype.card m : ℝ) * δ ^ 2 := by
        simp only [matrixFrobNormSq_def, Matrix.sub_apply, evalTransfer_apply, Matrix.map_apply,
          limitAtInf_apply]
        calc ∑ i : p, ∑ j : m, ‖evalEntry (F i j) z - (limitAtInfEntry (F i j) : ℂ)‖ ^ 2
            ≤ ∑ i : p, ∑ j : m, δ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hij : R_mat i j ≤ R :=
                Finset.le_sup' (fun ij : p × m ↦ R_mat ij.1 ij.2) (Finset.mem_univ (i, j))
              have hle := (hR_bd i j z (hij.trans hz)).2
              have hnn : 0 ≤ ‖evalEntry (F i j) z - (limitAtInfEntry (F i j) : ℂ)‖ + δ :=
                add_nonneg (norm_nonneg _) hδ.le
              exact sq_le_sq' (by linarith) hle
          _ = (Fintype.card p * Fintype.card m : ℝ) * δ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      refine (Real.sqrt_le_sqrt hfrob).trans_eq ?_
      rw [Real.sqrt_mul hpm_pos.le, Real.sqrt_sq hδ.le]
      dsimp [δ]
      field_simp

theorem matrixOpNorm_limitAtInf_le_lInfNorm {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {F : Matrix p m (RatFunc ℝ)} (hF : MemRLInf F) :
    matrixOpNorm ((limitAtInf F).map Complex.ofReal) ≤ lInfNorm F := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨R, hR1, hR⟩ := tendsto_evalTransfer_limitAtInf hF.1 ε hε
  have hω : R ≤ ‖Complex.I * (R : ℂ)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le hR1)]
  have hdiff := (hR (Complex.I * R) hω).2
  have hsup : matrixOpNorm (evalTransfer F (Complex.I * R)) ≤ lInfNorm F :=
    le_ciSup (bddAbove_lInfNorm_of_memRLInf hF) R
  calc matrixOpNorm ((limitAtInf F).map Complex.ofReal)
      = ‖(limitAtInf F).map Complex.ofReal‖ := rfl
    _ = ‖evalTransfer F (Complex.I * R) -
          (evalTransfer F (Complex.I * R) - (limitAtInf F).map Complex.ofReal)‖ := by
        simp
    _ ≤ ‖evalTransfer F (Complex.I * R)‖ +
          ‖evalTransfer F (Complex.I * R) - (limitAtInf F).map Complex.ofReal‖ := norm_sub_le _ _
    _ ≤ lInfNorm F + ε := add_le_add hsup hdiff

/-- **Right-half-plane maximum modulus principle for `RH_∞`**: for any `F ∈ RH_∞` and `s` with
`0 ≤ s.re`, `σ_max(F(s)) ≤ ‖F‖_{H_∞}`. -/
theorem matrixOpNorm_evalTransfer_le_hInfNorm {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {F : Matrix p m (RatFunc ℝ)} (hF : MemRHInf F) {s₀ : ℂ} (hs₀ : 0 ≤ s₀.re) :
    matrixOpNorm (evalTransfer F s₀) ≤ hInfNorm F := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨R₀, _, hlim⟩ := tendsto_evalTransfer_limitAtInf hF.1 ε hε
  set R : ℝ := max R₀ (‖s₀‖ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let U : Set ℂ := {z : ℂ | 0 < z.re} ∩ Metric.ball (0 : ℂ) R
  have hU_eq : U = {z : ℂ | 0 < z.re ∧ ‖z‖ < R} := by
    ext z; simp [U, Metric.mem_ball, dist_zero_right]
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_right
  have hU_sub : closure U ⊆ {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := by
    refine closure_minimal (fun z hz ↦ ?_) ?_
    · rw [hU_eq] at hz
      exact ⟨hz.1.le, hz.2.le⟩
    · exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const)
  have hs₀_cl : s₀ ∈ closure U := by
    by_cases hs_pos : 0 < s₀.re
    · refine subset_closure ?_
      rw [hU_eq]
      exact ⟨hs_pos, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    · have hs_re0 : s₀.re = 0 := le_antisymm (not_lt.mp hs_pos) hs₀
      rw [Metric.mem_closure_iff]
      intro δ hδ
      set t : ℝ := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      refine ⟨s₀ + (t : ℂ), ?_, ?_⟩
      · rw [hU_eq]
        refine ⟨by simp [hs_re0, ht_pos], ?_⟩
        calc ‖s₀ + (t : ℂ)‖ ≤ ‖s₀‖ + ‖(t : ℂ)‖ := norm_add_le _ _
          _ = ‖s₀‖ + t := by simp [Real.norm_of_nonneg ht_pos.le]
          _ < ‖s₀‖ + 1 := by linarith [min_le_right (δ / 2) (1 / 2)]
          _ ≤ R := le_max_right _ _
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
        linarith [min_le_left (δ / 2) (1 / 2)]
  have hdiff : DiffContOnCl ℂ (evalTransfer F) U := by
    refine ⟨fun z hz ↦ (differentiableAt_evalTransfer fun i j ↦
        hF.2 i j z (hU_sub (subset_closure hz)).1).differentiableWithinAt,
      fun z hz ↦ (differentiableAt_evalTransfer fun i j ↦
        hF.2 i j z (hU_sub hz).1).continuousAt.continuousWithinAt⟩
  have hfr : ∀ z ∈ frontier U, ‖evalTransfer F z‖ ≤ hInfNorm F + ε := by
    intro z hz
    have hz_cl : z ∈ closure U := hz.1
    have hz_not_int : z ∉ U := fun h ↦ hz.2 (by rwa [hU_open.interior_eq])
    have hz_bounds := hU_sub hz_cl
    have hcases : z.re = 0 ∨ ‖z‖ = R := by
      by_contra hcon
      push Not at hcon
      apply hz_not_int
      rw [hU_eq]
      exact ⟨lt_of_le_of_ne hz_bounds.1 hcon.1.symm, lt_of_le_of_ne hz_bounds.2 hcon.2⟩
    rcases hcases with hre0 | hnormR
    · have hz_imag : z = Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp [hre0]
      have h1 : ‖evalTransfer F z‖ ≤ hInfNorm F := by
        rw [hz_imag]
        exact le_ciSup (bddAbove_lInfNorm_of_memRLInf hF.memRLInf) z.im
      linarith
    · have hzR₀ : R₀ ≤ ‖z‖ := by rw [hnormR]; exact le_max_left _ _
      have hdiff_lim := (hlim z hzR₀).2
      have hD_le := matrixOpNorm_limitAtInf_le_lInfNorm hF.memRLInf
      calc ‖evalTransfer F z‖
          = ‖(limitAtInf F).map Complex.ofReal +
              (evalTransfer F z - (limitAtInf F).map Complex.ofReal)‖ := by simp
        _ ≤ ‖(limitAtInf F).map Complex.ofReal‖ +
              ‖evalTransfer F z - (limitAtInf F).map Complex.ofReal‖ := norm_add_le _ _
        _ ≤ hInfNorm F + ε := add_le_add hD_le hdiff_lim
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff hfr hs₀_cl

theorem hInfNorm_nonneg {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {F : Matrix p m (RatFunc ℝ)} (hF : MemRLInf F) : 0 ≤ lInfNorm F :=
  le_trans (matrixOpNorm_nonneg _) (le_ciSup (bddAbove_lInfNorm_of_memRLInf hF) (0 : ℝ))

theorem hInfNorm_eq_iSup_rhp {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {F : Matrix p m (RatFunc ℝ)} (hF : MemRHInf F) :
    hInfNorm F = ⨆ s : {s : ℂ // 0 ≤ s.re}, matrixOpNorm (evalTransfer F s.1) := by
  have : Nonempty {s : ℂ // 0 ≤ s.re} := ⟨⟨0, le_rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun ω ↦ ?_
    have hbd : BddAbove (Set.range fun s : {s : ℂ // 0 ≤ s.re} ↦
        matrixOpNorm (evalTransfer F s.1)) :=
      ⟨hInfNorm F, by rintro _ ⟨s, rfl⟩; exact matrixOpNorm_evalTransfer_le_hInfNorm hF s.2⟩
    exact le_ciSup hbd ⟨Complex.I * (ω : ℂ), by simp⟩
  · exact ciSup_le fun s ↦ matrixOpNorm_evalTransfer_le_hInfNorm hF s.2

end MaximumModulus

end Papers.arxiv_2211_16291
