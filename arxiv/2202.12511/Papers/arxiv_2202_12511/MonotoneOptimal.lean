module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v1),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12511.ShortTermGainAndInfo
public import PaperLib.Statistics.HypothesisTesting.GeneralizedNeymanPearson

/-!
# Optimal Monotone Tie-Breaker Designs (Proposition 2 and Appendix C)

Monotone covariance nonnegativity, zero-gain boundary uniqueness, interiority of monotone moment
images, and Proposition 2 (`pMaxMon`/`pMinMon` characterization, optimality, and a.e. uniqueness via
Appendix C) under standard Lean axioms.

## Source correspondence (`rev2.tex`)

- §3.2 (`1374-1383`): `exz_nonneg_of_monotone`, `monotone_feasible_zero_eq_const`.
- Moment interiors: `phi1_mem_interior_momentImage_monotone`,
  `phi2_mem_interior_momentImage_monotone`.
- Prop 2 (`\label{prop:pmax_pmin_prime}`, `\label{eq:gen_p_max_min_mon}`, `1440-1527`) & App C
  (`\label{app:uniqueness_mon}`, `2296-2333`): `IsMonotoneUpperForm`, `IsMonotoneLowerForm`,
  `isMaxOn_quad_monotone_iff_isMonotoneUpperForm`, `pMaxMon`, `pMinMon`, `IMonMax`, `IMonMin`,
  `isMax_ex2z_monotoneDesigns_iff`, `isMin_ex2z_monotoneDesigns_iff`,
  `isMonotoneUpperForm_unique_ae`, `isMonotoneLowerForm_unique_ae`,
  `attainableX2Z_monotoneDesigns_eq_Icc`.
-/

public section

namespace Papers.arxiv_2202_12511

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

/-! ### 1. Monotone Covariance, Zero Boundary, and Reflection Symmetry -/

section MonotoneCovarianceAndReflection

private lemma ae_eq_of_ae_ne_eq_of_integral_sub_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p q : ℝ → ℝ} (hp : Integrable p μ) (hq : Integrable q μ) (hint : ∫ x, (p x - q x) ∂μ = 0)
    (t : ℝ) (hae : ∀ᵐ x ∂μ, x ≠ t → p x = q x) : p =ᵐ[μ] q := by
  by_cases ht : μ {t} = 0
  · exact (hae.and (ae_iff.mpr (by simpa using ht))).mono fun _ h ↦ h.1 h.2
  have hc : ∫ x in ({t} : Set ℝ)ᶜ, (p x - q x) ∂μ = 0 := setIntegral_eq_zero_of_ae_eq_zero
    (hae.mono fun _ hx hm ↦ sub_eq_zero.mpr (hx (by simpa using hm)))
  have hsp := (integral_add_compl (measurableSet_singleton t) (hp.sub hq)).symm
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul] at hsp
  simp only [Pi.sub_apply] at hsp; rw [hint, hc, add_zero] at hsp
  have h0 := (mul_eq_zero.mp hsp.symm).resolve_left
    (ENNReal.toReal_pos ht (measure_ne_top μ {t})).ne'
  exact hae.mono fun x hx ↦ (eq_or_ne x t).elim (fun h ↦ by rw [h]; linarith) hx

private lemma integral_sub_mul_diff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p q : ℝ → ℝ} (hp : IsRandomizedTest p) (hq : IsRandomizedTest q) (t : ℝ)
    (hint : ∫ x, (p x - q x) ∂μ = 0) :
    Integrable (fun x ↦ (x - t) * (p x - q x)) μ ∧
      ∫ x, (x - t) * (p x - q x) ∂μ = (exz μ p - exz μ q) / 2 := by
  have _ := hμ.isProbabilityMeasure
  have h1 : Integrable (fun x ↦ x * p x - x * q x) μ :=
    (exz_integrable hμ hp).sub (exz_integrable hμ hq)
  have h2 : Integrable (fun x ↦ t * (p x - q x)) μ :=
    ((hp.integrable μ).sub (hq.integrable μ)).const_mul t
  have hr : (fun x ↦ (x - t) * (p x - q x)) = fun x ↦ (x * p x - x * q x) - t * (p x - q x) :=
    funext fun _ ↦ by ring
  refine ⟨hr ▸ h1.sub h2, ?_⟩
  rw [hr, integral_sub h1 h2, integral_const_mul, hint, mul_zero, sub_zero,
    integral_sub (exz_integrable hμ hp) (exz_integrable hμ hq),
    exz_eq_two_mul_integral hμ, exz_eq_two_mul_integral hμ]; ring

private lemma integral_Iio_sub_pos {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {t : ℝ}
    (ht : 0 < μ (Iio t)) : 0 < ∫ x in Iio t, (t - x) ∂μ := by
  have _ := hμ.isProbabilityMeasure
  refine lt_of_le_of_ne' (setIntegral_nonneg measurableSet_Iio fun _ hx ↦ sub_nonneg.mpr hx.le)
    fun heq ↦ ht.ne' (measure_mono_null (fun _ hx ↦ not_not.mpr hx) (ae_iff.mp
      (((ae_restrict_iff' measurableSet_Iio).mp ((integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Iio).mono fun _ hx ↦ sub_nonneg.mpr (mem_Iio.mp hx).le)
        ((integrable_const t).sub hμ.integrable_id).integrableOn).mp heq)).mono
        fun _ hx hm ↦ (mem_Iio.mp hm).ne' (sub_eq_zero.mp (hx hm)))))

private lemma exz_eq_max_of_ge {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {zBar : ℝ}
    (hz : zBar ∈ Icc (-1 : ℝ) 1) {p : ℝ → ℝ} (hpR : IsRandomizedTest p) (hpz : ez μ p = zBar)
    (t : ℝ) (hle : ∀ᵐ x ∂μ, t ≤ x) (h1 : ∀ᵐ x ∂μ, t < x → p x = 1) :
    exzMax μ zBar ≤ exz μ p := by
  have _ := hμ.isProbabilityMeasure; have hqR := genRdd_isRandomizedTest μ zBar
  obtain ⟨_, hv⟩ := integral_sub_mul_diff hμ hpR hqR t (by
    rw [integral_sub (hpR.integrable μ) (hqR.integrable μ)]
    have h2 := ez_genRdd μ hz; rw [ez_def] at hpz h2; linarith)
  have hnn : ∀ᵐ x ∂μ, 0 ≤ (x - t) * (p x - genRdd μ zBar x) := (hle.and h1).mono fun x ⟨htx, hx⟩ ↦
    (eq_or_lt_of_le htx).elim (fun h ↦ by simp [h]) fun h ↦
      by rw [hx h]; exact mul_nonneg (sub_nonneg.mpr htx) (sub_nonneg.mpr (hqR.le_one x))
  rw [← exzMax_def] at hv; linarith [hv, integral_nonneg_of_ae hnn]

theorem exz_const {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) (c : ℝ) :
    exz μ (fun _ ↦ c) = 0 := by
  rw [exz_eq_two_mul_integral hμ]; simp_rw [mul_comm _ c]
  rw [integral_const_mul, hμ.integral_id_eq_zero, mul_zero, mul_zero]

theorem ex2z_const {μ : Measure ℝ} (c : ℝ) :
    ex2z μ (fun _ ↦ c) = (2 * c - 1) * ∫ x, x ^ 2 ∂μ := by
  rw [ex2z_def]; simp_rw [mul_comm (_ ^ 2) c]; rw [integral_const_mul]; ring

private lemma monotone_cov_dichotomy {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ monotoneDesigns) :
    0 ≤ exz μ p ∧ (exz μ p = 0 → p =ᵐ[μ] fun _ ↦ ∫ y, p y ∂μ) := by
  have _ := hμ.isProbabilityMeasure
  have hpM := mem_monotoneDesigns_iff.mp hp; have hpR := hpM.isRandomizedTest
  set c : ℝ := ∫ y, p y ∂μ
  have hint_sub : ∫ x, (p x - c) ∂μ = 0 := by
    rw [integral_sub (hpR.integrable μ) (integrable_const c)]; simp [c]
  have hae_of {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) (hi : Integrable f μ) (hf0 : ∫ x, f x ∂μ = 0)
      (hiff : ∀ x, f x = 0 → p x = c) : 0 ≤ exz μ p ∧ (exz μ p = 0 → p =ᵐ[μ] fun _ ↦ c) :=
    let hae := ((integral_eq_zero_iff_of_nonneg hnn hi).mp hf0).mono hiff
    ⟨by rw [exz_ae_eq hae, exz_const hμ c], fun _ ↦ hae⟩
  by_cases hle : ∀ x, p x ≤ c
  · exact hae_of (fun x ↦ sub_nonneg.mpr (hle x)) ((integrable_const c).sub (hpR.integrable μ))
      (by rw [show (fun x ↦ c - p x) = fun x ↦ -(p x - c) by ext; ring, integral_neg,
        hint_sub, neg_zero]) fun _ _ ↦ by linarith
  by_cases hge : ∀ x, c ≤ p x
  · exact hae_of (fun x ↦ sub_nonneg.mpr (hge x)) ((hpR.integrable μ).sub (integrable_const c))
      hint_sub fun _ _ ↦ by linarith
  push Not at hle hge; obtain ⟨x₁, hx₁⟩ := hle; obtain ⟨x₀, hx₀⟩ := hge
  have hSbdd : BddAbove {x | p x ≤ c} := ⟨x₁, fun x hx ↦ by_contra fun hlt ↦
    absurd ((hx₁.trans_le (hpM.monotone (not_le.mp hlt).le)).trans_le hx) (lt_irrefl c)⟩
  let t₀ := sSup {x | p x ≤ c}
  have hnn (x : ℝ) : 0 ≤ (x - t₀) * (p x - c) := by
    rcases lt_trichotomy x t₀ with hlt | rfl | hgt
    · obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀.le⟩ hlt
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
        (sub_nonpos.mpr ((hpM.monotone hxy.le).trans hyS))
    · simp
    · exact mul_nonneg (sub_nonneg.mpr hgt.le)
        (sub_nonneg.mpr (not_le.mp fun hxS ↦ hgt.not_ge (le_csSup hSbdd hxS)).le)
  have hcR : IsRandomizedTest (fun _ : ℝ ↦ c) := isRandomizedTest_const
    ⟨integral_nonneg hpR.nonneg,
      (integral_mono (hpR.integrable μ) (integrable_const 1) hpR.le_one).trans_eq (by simp)⟩
  obtain ⟨hi_prod, hint_eq⟩ := integral_sub_mul_diff hμ hpR hcR t₀ hint_sub
  rw [exz_const hμ c, sub_zero] at hint_eq
  refine ⟨by linarith [integral_nonneg_of_ae (ae_of_all μ hnn)], fun hexz0 ↦
    ae_eq_of_ae_ne_eq_of_integral_sub_eq_zero (hpR.integrable μ) (integrable_const c) hint_sub t₀
      (((integral_eq_zero_iff_of_nonneg hnn hi_prod).mp (by rw [hint_eq, hexz0]; norm_num)).mono
        fun x hx hne ↦ (mul_eq_zero.mp hx).elim (fun h ↦ absurd (sub_eq_zero.mp h) hne)
          sub_eq_zero.mp)⟩

/-- Every monotone randomized design under a centered distribution has nonnegative short-term gain
`0 ≤ exz μ p`. -/
theorem exz_nonneg_of_monotone {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ monotoneDesigns) : 0 ≤ exz μ p := (monotone_cov_dichotomy hμ hp).1

/-- Boundary uniqueness at `xzBar = 0`: every monotone design with `ez μ p = zBar` and
`exz μ p = 0` agrees `μ`-almost everywhere with `(1 + zBar) / 2`. -/
theorem monotone_feasible_zero_eq_const {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ monotoneDesigns) {zBar : ℝ} (hpz : ez μ p = zBar)
    (hpxz : exz μ p = 0) : p =ᵐ[μ] fun _ ↦ (1 + zBar) / 2 := by
  have hc : ∫ y, p y ∂μ = (1 + zBar) / 2 := by rw [ez_def] at hpz; linarith
  simpa [hc] using (monotone_cov_dichotomy hμ hp).2 hpxz

private lemma reflect_measurable {p : ℝ → ℝ} (hp : IsRandomizedTest p) :
    Measurable fun x ↦ 1 - p (-x) := measurable_const.sub (hp.measurable.comp measurable_neg)

private lemma isCenteredFiniteVar_map_neg {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    IsCenteredFiniteVar (μ.map Neg.neg) := by
  have _ := hμ.isProbabilityMeasure
  have hid0 : ∫ x : ℝ, x ∂(μ.map Neg.neg) = 0 := by
    rw [integral_map measurable_neg.aemeasurable (f := fun x : ℝ ↦ x)
      measurable_id.aestronglyMeasurable, integral_neg, hμ.integral_id_eq_zero, neg_zero]
  refine isCenteredFiniteVar_iff.mpr ⟨⟨by rw [Measure.map_apply measurable_neg .univ]; simp⟩,
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_neg.aemeasurable).mpr
      hμ.memLp_two.neg, hid0, ?_⟩
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable hid0, integral_map
    measurable_neg.aemeasurable (f := fun x : ℝ ↦ id x ^ 2) (by fun_prop)]
  simpa using hμ.integral_sq_pos

private lemma map_neg_map_neg (μ : Measure ℝ) : (μ.map Neg.neg).map Neg.neg = μ := by
  rw [Measure.map_map measurable_neg measurable_neg]; simp

private lemma reflect_mem_monotoneDesigns {p : ℝ → ℝ} (hp : p ∈ monotoneDesigns) :
    (fun x ↦ 1 - p (-x)) ∈ monotoneDesigns :=
  let h := mem_monotoneDesigns_iff.mp hp
  mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_iff.mpr ⟨isRandomizedTest_iff.mpr
    ⟨reflect_measurable h.isRandomizedTest, fun x ↦ ⟨sub_nonneg.mpr (h.isRandomizedTest.le_one
      (-x)), by linarith [h.isRandomizedTest.nonneg (-x)]⟩⟩,
    fun _ _ hxy ↦ sub_le_sub_left (h.monotone (neg_le_neg hxy)) 1⟩)

private lemma exPowZ_reflect_map_neg {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {k : ℕ}
    (hk : Integrable (fun x : ℝ ↦ |x| ^ k) μ) {p : ℝ → ℝ} (hp : IsRandomizedTest p) :
    exPowZ (μ.map Neg.neg) k (fun x ↦ 1 - p (-x)) = -((-1 : ℝ) ^ k * exPowZ μ k p) := by
  have _ := hμ.isProbabilityMeasure
  rw [exPowZ_def, exPowZ_def, integral_map measurable_neg.aemeasurable
      (f := fun x : ℝ ↦ x ^ k * (1 - p (-x)))
      ((measurable_id.pow_const k).mul (reflect_measurable hp)).aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable (f := fun x : ℝ ↦ x ^ k) (by fun_prop),
    show (fun x : ℝ ↦ (-x) ^ k * (1 - p (- -x))) = fun x ↦ (-1 : ℝ) ^ k * (x ^ k - x ^ k * p x)
      by ext x; rw [neg_neg, neg_pow]; ring,
    show (fun x : ℝ ↦ (-x) ^ k) = fun x ↦ (-1 : ℝ) ^ k * x ^ k by ext x; rw [neg_pow],
    integral_const_mul, integral_const_mul,
    integral_sub (integrable_pow_of_integrable_abs_pow hk) (exPowZ_integrable hk hp)]
  ring

private lemma moments_reflect_map_neg {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : IsRandomizedTest p) :
    ez (μ.map Neg.neg) (fun x ↦ 1 - p (-x)) = -ez μ p ∧
      exz (μ.map Neg.neg) (fun x ↦ 1 - p (-x)) = exz μ p ∧
      ex2z (μ.map Neg.neg) (fun x ↦ 1 - p (-x)) = -ex2z μ p := by
  have _ := hμ.isProbabilityMeasure
  have _ := (isCenteredFiniteVar_map_neg hμ).isProbabilityMeasure
  exact ⟨by rw [← exPowZ_zero, ← exPowZ_zero, exPowZ_reflect_map_neg hμ (by simp) hp]; simp,
    by rw [← exPowZ_one, ← exPowZ_one,
      exPowZ_reflect_map_neg hμ (by simpa using hμ.integrable_id.abs) hp]; simp,
    by rw [← exPowZ_two, ← exPowZ_two,
      exPowZ_reflect_map_neg hμ (by simpa [sq_abs] using hμ.integrable_sq) hp]; simp⟩

private lemma exzMax_map_neg {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Icc (-1 : ℝ) 1) : exzMax (μ.map Neg.neg) (-zBar) = exzMax μ zBar := by
  have hle (ν : Measure ℝ) (hν : IsCenteredFiniteVar ν) {z : ℝ} (hz' : z ∈ Icc (-1 : ℝ) 1) :
      exzMax ν z ≤ exzMax (ν.map Neg.neg) (-z) := by
    have hνN := isCenteredFiniteVar_map_neg hν
    have _ := hν.isProbabilityMeasure; have _ := hνN.isProbabilityMeasure
    have hmom := moments_reflect_map_neg hν (genRdd_isRandomizedTest ν z)
    rw [exzMax_def, ← hmom.2.1]
    exact (exz_le_exzMax hνN ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
      (mem_allDesigns_iff.mpr (mem_monotoneDesigns_iff.mp (reflect_mem_monotoneDesigns
        (mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_genRdd ν z)))).isRandomizedTest)
      (hmom.1.trans (congrArg Neg.neg (ez_genRdd ν hz')))).1
  have h1 := hle (μ.map Neg.neg) (isCenteredFiniteVar_map_neg hμ)
    (⟨by linarith [hz.2], by linarith [hz.1]⟩ : -zBar ∈ Icc (-1 : ℝ) 1)
  rw [map_neg_map_neg, neg_neg] at h1; exact le_antisymm h1 (hle μ hμ hz)

end MonotoneCovarianceAndReflection

/-! ### 2. Interiors of Monotone Moment Images (`m = 2` and `m = 3`) -/

section MomentInteriors

private lemma integrable_randomized_mul_real {μ : Measure ℝ} {q f : ℝ → ℝ}
    (hq : IsRandomizedTest q) (hf : Integrable f μ) : Integrable (fun x ↦ q x * f x) μ :=
  hf.norm.mono' (hq.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all μ fun x ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_of_le_one_left
        (abs_nonneg _) (abs_le.mpr ⟨by linarith [hq.nonneg x], hq.le_one x⟩))

private lemma finset_combo_mem_monotoneDesigns {k : ℕ} {w : Fin k → ℝ} {q : Fin k → ℝ → ℝ}
    (hq : ∀ i, q i ∈ monotoneDesigns) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (fun x ↦ ∑ i, w i * q i x) ∈ monotoneDesigns :=
  let hqM (i) := mem_monotoneDesigns_iff.mp (hq i)
  mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_iff.mpr ⟨isRandomizedTest_iff.mpr
    ⟨Finset.measurable_sum _ fun i _ ↦ (hqM i).isRandomizedTest.measurable.const_mul (w i),
     fun x ↦ ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) ((hqM i).isRandomizedTest.nonneg x),
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((hqM i).isRandomizedTest.le_one x) (hw0 i)).trans_eq (by simp [hw1])⟩⟩,
    fun _ _ hxy ↦ Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((hqM i).monotone hxy) (hw0 i)⟩)

private lemma exPowZ_finset_combo {μ : Measure ℝ} {m k : ℕ}
    (hk : Integrable (fun x : ℝ ↦ |x| ^ m) μ) {w : Fin k → ℝ} (hw1 : ∑ i, w i = 1)
    {q : Fin k → ℝ → ℝ} (hq : ∀ i, IsRandomizedTest (q i)) :
    exPowZ μ m (fun x ↦ ∑ i, w i * q i x) = ∑ i, w i * exPowZ μ m (q i) := by
  have hrew : (fun x ↦ x ^ m * ∑ i, w i * q i x) = fun x ↦ ∑ i, w i * (x ^ m * q i x) := by
    ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : ∫ x, x ^ m * (∑ i, w i * q i x) ∂μ = ∑ i, w i * ∫ x, x ^ m * q i x ∂μ := by
    rw [hrew, integral_finsetSum _ fun i _ ↦ (exPowZ_integrable hk (hq i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  rw [exPowZ_def, hsum]
  simp_rw [exPowZ_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul,
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma tri_basis_mem_monotoneDesigns (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (zBar : ℝ) (i : Fin 3) :
    (![(0 : ℝ → ℝ), 1, genRdd μ zBar] : Fin 3 → ℝ → ℝ) i ∈ monotoneDesigns := by
  fin_cases i <;> exact mem_monotoneDesigns_iff.mpr (by
    first | exact isMonotoneRandomizedTest_const ⟨le_rfl, zero_le_one⟩ |
      exact isMonotoneRandomizedTest_const ⟨zero_le_one, le_rfl⟩ |
      exact isMonotoneRandomizedTest_genRdd μ zBar)

/-- Interior membership for `m = 2` monotone moments: every strictly feasible `(zBar, xzBar)`
maps under `phi1Homeo μ` into `interior (momentImage μ monotoneDesigns ![1, id])`. -/
theorem phi1_mem_interior_momentImage_monotone {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) (hxz : xzBar ∈ Ioo (0 : ℝ) (exzMax μ zBar)) :
    phi1Homeo μ (zBar, xzBar) ∈
      interior (momentImage μ monotoneDesigns ![fun _ : ℝ ↦ (1 : ℝ), id]) := by
  have _ := hμ.isProbabilityMeasure
  let M := exzMax μ zBar; have hM : 0 < M := hxz.1.trans hxz.2
  let q : Fin 3 → ℝ → ℝ := ![0, 1, genRdd μ zBar]
  have hqm := tri_basis_mem_monotoneDesigns μ zBar
  have hqR (i) := (mem_monotoneDesigns_iff.mp (hqm i)).isRandomizedTest
  let w2 (p : ℝ × ℝ) := p.2 / M
  let w1 (p : ℝ × ℝ) := (1 - p.2 / M + (p.1 - (p.2 / M) * zBar)) / 2
  let w0 (p : ℝ × ℝ) := (1 - p.2 / M - (p.1 - (p.2 / M) * zBar)) / 2
  let U : Set (ℝ × ℝ) := {p | 0 < w0 p ∧ 0 < w1 p ∧ 0 < w2 p}
  have hw0c : Continuous w0 := by dsimp [w0]; fun_prop
  have hw1c : Continuous w1 := by dsimp [w1]; fun_prop
  have hw2c : Continuous w2 := by dsimp [w2]; fun_prop
  have hU_open : IsOpen U := (isOpen_lt continuous_const hw0c).inter
    ((isOpen_lt continuous_const hw1c).inter (isOpen_lt continuous_const hw2c))
  have hzU : (zBar, xzBar) ∈ U := by
    have h1w : 0 < 1 - xzBar / M := sub_pos.mpr ((div_lt_one hM).mpr hxz.2)
    refine ⟨?_, ?_, div_pos hxz.1 hM⟩ <;> dsimp [w0, w1]
    · have := mul_pos h1w (sub_pos.mpr hz.2); linarith
    · have := mul_pos h1w (by linarith [hz.1] : 0 < 1 + zBar); linarith
  refine mem_interior.mpr ⟨phi1Homeo μ '' U, ?_, phi1Homeo_isOpenMap μ U hU_open,
    mem_image_of_mem _ hzU⟩
  rintro _ ⟨p, hpU, rfl⟩
  let w : Fin 3 → ℝ := ![w0 p, w1 p, w2 p]
  have hw1 : ∑ i, w i = 1 := by rw [Fin.sum_univ_three]; dsimp [w, w0, w1, w2]; ring
  refine mem_momentImage_iff.mpr ⟨fun x ↦ ∑ i, w i * q i x,
    finset_combo_mem_monotoneDesigns hqm (fun i ↦ by
      fin_cases i <;> [exact hpU.1.le; exact hpU.2.1.le; exact hpU.2.2.le]) hw1, ?_⟩
  have hez : ez μ (fun x ↦ ∑ i, w i * q i x) = p.1 := by
    rw [← exPowZ_zero, exPowZ_finset_combo (by simp) hw1 hqR]
    simp_rw [exPowZ_zero, Fin.sum_univ_three]
    dsimp [w, q]; rw [ez_zero, ez_one, ez_genRdd μ ⟨hz.1.le, hz.2.le⟩]; dsimp [w0, w1, w2]; ring
  have hexz : exz μ (fun x ↦ ∑ i, w i * q i x) = p.2 := by
    rw [← exPowZ_one, exPowZ_finset_combo (by simpa using hμ.integrable_id.abs) hw1 hqR]
    simp_rw [exPowZ_one, Fin.sum_univ_three]
    dsimp [w, q]; rw [exz_zero, exz_one, hμ.integral_id_eq_zero, neg_zero, ← exzMax_def]
    dsimp [w2, M]; rw [div_mul_cancel₀ _ hM.ne']; ring
  change momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x] _ = _
  rw [← phi1Homeo_moments, hez, hexz]

/-- Interior membership for `m = 3` monotone moments: if `(zBar, xzBar)` is strictly feasible
and `ex2z μ p_lo < a < ex2z μ p_hi` for feasible monotone `p_lo, p_hi`, then
`phi2Homeo μ (zBar, xzBar, a) ∈ interior (momentImage μ monotoneDesigns ![1, id, x^2])`. -/
theorem phi2_mem_interior_momentImage_monotone {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar a : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hxz : xzBar ∈ Ioo (0 : ℝ) (exzMax μ zBar)) {p_lo p_hi : ℝ → ℝ}
    (hlo : IsFeasibleFor μ monotoneDesigns zBar xzBar p_lo)
    (hhi : IsFeasibleFor μ monotoneDesigns zBar xzBar p_hi)
    (ha : a ∈ Ioo (ex2z μ p_lo) (ex2z μ p_hi)) :
    phi2Homeo μ (zBar, xzBar, a) ∈
      interior (momentImage μ monotoneDesigns ![fun _ : ℝ ↦ (1 : ℝ), id, fun x ↦ x ^ 2]) := by
  have _ := hμ.isProbabilityMeasure
  let M := exzMax μ zBar; have hM : 0 < M := hxz.1.trans hxz.2
  have h1w : 0 < 1 - xzBar / M := sub_pos.mpr ((div_lt_one hM).mpr hxz.2)
  let w2 := xzBar / M; let w1 := (1 - w2) * (1 + zBar) / 2; let w0 := (1 - w2) * (1 - zBar) / 2
  have hw0 : 0 < w0 := div_pos (mul_pos h1w (sub_pos.mpr hz.2)) (by norm_num)
  have hw1 : 0 < w1 := div_pos (mul_pos h1w (by linarith [hz.1])) (by norm_num)
  have hw2 : 0 < w2 := div_pos hxz.1 hM
  have hw_sum : w0 + w1 + w2 = 1 := by ring
  let pB : Fin 3 → ℝ → ℝ := ![0, 1, genRdd μ zBar]
  have hpBm := tri_basis_mem_monotoneDesigns μ zBar
  have hpBR (i) := (mem_monotoneDesigns_iff.mp (hpBm i)).isRandomizedTest
  have hploR := (mem_monotoneDesigns_iff.mp hlo.mem).isRandomizedTest
  let γ0 := w0 * ex2z μ (pB 0) + w1 * ex2z μ (pB 1) + w2 * ex2z μ (pB 2)
  have hbuild (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (p3 : ℝ → ℝ)
      (hp3 : IsFeasibleFor μ monotoneDesigns zBar xzBar p3)
      (hbtw : (1 - t) * γ0 + t * ex2z μ p_lo < a ∧ a < ex2z μ p3 ∨
        ex2z μ p3 < a ∧ a < (1 - t) * γ0 + t * ex2z μ p_lo) :
      phi2Homeo μ (zBar, xzBar, a) ∈ interior
        (momentImage μ monotoneDesigns ![fun _ : ℝ ↦ (1 : ℝ), id, fun x ↦ x ^ 2]) := by
    let q : Fin 4 → ℝ → ℝ := ![fun x ↦ (1 - t) * pB 0 x + t * p_lo x,
      fun x ↦ (1 - t) * pB 1 x + t * p_lo x, fun x ↦ (1 - t) * pB 2 x + t * p_lo x, p3]
    have hqm (i : Fin 4) : q i ∈ monotoneDesigns :=
      have hm (j) := convex_monotoneDesigns (hpBm j) hlo.mem
        (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
      by fin_cases i <;> [exact hm 0; exact hm 1; exact hm 2; exact hp3.mem]
    have hqR (i) := (mem_monotoneDesigns_iff.mp (hqm i)).isRandomizedTest
    have hqz0 : ez μ (q 0) = -(1 - t) + t * zBar := by
      change ez μ (fun x ↦ (1 - t) * pB 0 x + t * p_lo x) = _
      rw [ez_add_mix ((hpBR 0).integrable μ) (hploR.integrable μ) (sub_add_cancel 1 t),
        hlo.ez_eq]
      change (1 - t) * ez μ 0 + t * zBar = _
      rw [ez_zero]; ring
    have hqz1 : ez μ (q 1) = (1 - t) + t * zBar := by
      change ez μ (fun x ↦ (1 - t) * pB 1 x + t * p_lo x) = _
      rw [ez_add_mix ((hpBR 1).integrable μ) (hploR.integrable μ) (sub_add_cancel 1 t),
        hlo.ez_eq]
      change (1 - t) * ez μ 1 + t * zBar = _
      rw [ez_one]; ring
    have hqz2 : ez μ (q 2) = zBar := by
      change ez μ (fun x ↦ (1 - t) * pB 2 x + t * p_lo x) = _
      rw [ez_add_mix ((hpBR 2).integrable μ) (hploR.integrable μ) (sub_add_cancel 1 t),
        hlo.ez_eq]
      change (1 - t) * ez μ (genRdd μ zBar) + t * zBar = _
      rw [ez_genRdd μ ⟨hz.1.le, hz.2.le⟩]; ring
    have hqxz0 : exz μ (q 0) = t * xzBar := by
      change exz μ (fun x ↦ (1 - t) * pB 0 x + t * p_lo x) = _
      rw [exz_add_mix (exz_integrable hμ (hpBR 0)) (exz_integrable hμ hploR) (sub_add_cancel 1 t),
        hlo.exz_eq]
      change (1 - t) * exz μ 0 + t * xzBar = _
      rw [exz_zero, hμ.integral_id_eq_zero]; ring
    have hqxz1 : exz μ (q 1) = t * xzBar := by
      change exz μ (fun x ↦ (1 - t) * pB 1 x + t * p_lo x) = _
      rw [exz_add_mix (exz_integrable hμ (hpBR 1)) (exz_integrable hμ hploR) (sub_add_cancel 1 t),
        hlo.exz_eq]
      change (1 - t) * exz μ 1 + t * xzBar = _
      rw [exz_one, hμ.integral_id_eq_zero]; ring
    have hqxz2 : exz μ (q 2) = (1 - t) * M + t * xzBar := by
      change exz μ (fun x ↦ (1 - t) * pB 2 x + t * p_lo x) = _
      rw [exz_add_mix (exz_integrable hμ (hpBR 2)) (exz_integrable hμ hploR) (sub_add_cancel 1 t),
        hlo.exz_eq]
      change (1 - t) * exz μ (genRdd μ zBar) + t * xzBar = _
      rw [← exzMax_def]
    have hqx2 (i : Fin 3) : ex2z μ (q i.castSucc) = (1 - t) * ex2z μ (pB i) + t * ex2z μ p_lo := by
      fin_cases i
      · exact ex2z_add_mix (ex2z_integrable hμ (hpBR 0)) (ex2z_integrable hμ hploR)
          (sub_add_cancel 1 t)
      · exact ex2z_add_mix (ex2z_integrable hμ (hpBR 1)) (ex2z_integrable hμ hploR)
          (sub_add_cancel 1 t)
      · exact ex2z_add_mix (ex2z_integrable hμ (hpBR 2)) (ex2z_integrable hμ hploR)
          (sub_add_cancel 1 t)
    let γt := (1 - t) * γ0 + t * ex2z μ p_lo
    have hγt : w0 * ex2z μ (q 0) + w1 * ex2z μ (q 1) + w2 * ex2z μ (q 2) = γt := by
      have h0 := hqx2 0; have h1 := hqx2 1; have h2 := hqx2 2
      change ex2z μ (q 0) = _ at h0; change ex2z μ (q 1) = _ at h1; change ex2z μ (q 2) = _ at h2
      rw [h0, h1, h2]; dsimp [γt, γ0]; linear_combination t * ex2z μ p_lo * hw_sum
    have ⟨hs0, hs1, hden⟩ : 0 < (a - γt) / (ex2z μ p3 - γt) ∧
        (a - γt) / (ex2z μ p3 - γt) < 1 ∧ ex2z μ p3 - γt ≠ 0 := by
      rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
          by linarith⟩
      · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          by rw [← neg_div_neg_eq, div_lt_one (by linarith)]; linarith, by linarith⟩
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    let s₂ (u : ℝ × ℝ × ℝ) := (u.2.1 - xzBar) / ((1 - t) * M)
    let s₁ (u : ℝ × ℝ × ℝ) := (-s₂ u * (1 + zBar) + (u.1 - zBar) / (1 - t)) / 2
    let s₀ (u : ℝ × ℝ × ℝ) := (-s₂ u * (1 - zBar) - (u.1 - zBar) / (1 - t)) / 2
    let α₃ (u : ℝ × ℝ × ℝ) := (u.2.2 - γt -
      (s₀ u * ex2z μ (q 0) + s₁ u * ex2z μ (q 1) + s₂ u * ex2z μ (q 2))) / (ex2z μ p3 - γt)
    let α₂ (u : ℝ × ℝ × ℝ) := (1 - α₃ u) * w2 + s₂ u
    let α₁ (u : ℝ × ℝ × ℝ) := (1 - α₃ u) * w1 + s₁ u
    let α₀ (u : ℝ × ℝ × ℝ) := (1 - α₃ u) * w0 + s₀ u
    let U : Set (ℝ × ℝ × ℝ) := {u | 0 < α₀ u ∧ 0 < α₁ u ∧ 0 < α₂ u ∧ 0 < α₃ u}
    have hs2c : Continuous s₂ := by dsimp [s₂]; fun_prop
    have hs1c : Continuous s₁ := by dsimp [s₁]; fun_prop
    have hs0c : Continuous s₀ := by dsimp [s₀]; fun_prop
    have hα3c : Continuous α₃ := by dsimp [α₃]; fun_prop
    have hα2c : Continuous α₂ := by dsimp [α₂]; fun_prop
    have hα1c : Continuous α₁ := by dsimp [α₁]; fun_prop
    have hα0c : Continuous α₀ := by dsimp [α₀]; fun_prop
    have hU_open : IsOpen U := (isOpen_lt continuous_const hα0c).inter
      ((isOpen_lt continuous_const hα1c).inter
        ((isOpen_lt continuous_const hα2c).inter (isOpen_lt continuous_const hα3c)))
    have haU : (zBar, xzBar, a) ∈ U := by
      have hs : s₂ (zBar, xzBar, a) = 0 ∧ s₁ (zBar, xzBar, a) = 0 ∧ s₀ (zBar, xzBar, a) = 0 := by
        dsimp [s₂, s₁, s₀]; simp
      have ha3 : α₃ (zBar, xzBar, a) = (a - γt) / (ex2z μ p3 - γt) := by
        dsimp [α₃]; rw [hs.1, hs.2.1, hs.2.2]; ring
      refine ⟨?_, ?_, ?_, ha3 ▸ hs0⟩ <;> dsimp [α₀, α₁, α₂] <;>
        simp only [ha3, hs.1, hs.2.1, hs.2.2, add_zero] <;> exact mul_pos (sub_pos.mpr hs1) ‹_›
    refine mem_interior.mpr ⟨phi2Homeo μ '' U, ?_, phi2Homeo_isOpenMap μ U hU_open,
      mem_image_of_mem _ haU⟩
    rintro _ ⟨u, huU, rfl⟩
    let α : Fin 4 → ℝ := ![α₀ u, α₁ u, α₂ u, α₃ u]
    have hα1 : ∑ i, α i = 1 := by
      rw [Fin.sum_univ_four]; dsimp [α, α₀, α₁, α₂, s₀, s₁, s₂]; linear_combination hw_sum
    refine mem_momentImage_iff.mpr ⟨fun x ↦ ∑ i, α i * q i x,
      finset_combo_mem_monotoneDesigns hqm (fun i ↦ by fin_cases i <;>
        [exact huU.1.le; exact huU.2.1.le; exact huU.2.2.1.le; exact huU.2.2.2.le]) hα1, ?_⟩
    have hez : ez μ (fun x ↦ ∑ i, α i * q i x) = u.1 := by
      rw [← exPowZ_zero, exPowZ_finset_combo (by simp) hα1 hqR]; simp_rw [exPowZ_zero]
      rw [Fin.sum_univ_four]; dsimp [α]; rw [hqz0, hqz1, hqz2, show q 3 = p3 from rfl, hp3.ez_eq]
      dsimp [α₀, α₁, α₂, s₀, s₁, s₂, w0, w1, w2]; field_simp [h1t, hM.ne']; ring
    have hexz : exz μ (fun x ↦ ∑ i, α i * q i x) = u.2.1 := by
      rw [← exPowZ_one, exPowZ_finset_combo (by simpa using hμ.integrable_id.abs) hα1 hqR]
      simp_rw [exPowZ_one, Fin.sum_univ_four]
      dsimp [α]; rw [hqxz0, hqxz1, hqxz2, show q 3 = p3 from rfl, hp3.exz_eq]
      dsimp [α₀, α₁, α₂, s₀, s₁, s₂, w0, w1, w2]; field_simp [h1t, hM.ne']; ring
    have hex2z : ex2z μ (fun x ↦ ∑ i, α i * q i x) = u.2.2 := by
      rw [← exPowZ_two, exPowZ_finset_combo (by simpa [sq_abs] using hμ.integrable_sq) hα1 hqR]
      simp_rw [exPowZ_two, Fin.sum_univ_four]
      dsimp [α, α₀, α₁, α₂]; change _ + _ + _ + α₃ u * ex2z μ p3 = u.2.2
      dsimp [α₃] at *; rw [← hγt] at hden ⊢; field_simp [hden]; ring
    change momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x, fun x : ℝ ↦ x ^ 2] _ = _
    rw [← phi2Homeo_moments, hez, hexz, hex2z]
  rcases le_or_gt γ0 a with hle | hgt
  · exact hbuild (1 / 2) ⟨by norm_num, by norm_num⟩ p_hi hhi (Or.inl ⟨by linarith [ha.1], ha.2⟩)
  · exact hbuild 0 ⟨le_rfl, zero_lt_one⟩ p_lo hlo (Or.inr ⟨ha.1, by simpa using hgt⟩)

end MomentInteriors

/-! ### 3. Proposition 2: Upper and Lower Monotone Forms, Optimality, and Uniqueness -/

section MonotoneUpperLowerForms

/-- Monotone upper two-level form: `p` is `μ`-a.e. `ℓ` below `t` and `1` above `t`. -/
def IsMonotoneUpperForm (μ : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ ℓ ∈ Icc (0 : ℝ) 1, ∃ t : EReal,
    ∀ᵐ (x : ℝ) ∂μ, ((x : EReal) < t → p x = ℓ) ∧ (t < (x : EReal) → p x = 1)

theorem isMonotoneUpperForm_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    IsMonotoneUpperForm μ p = (∃ ℓ ∈ Icc (0 : ℝ) 1, ∃ t : EReal,
      ∀ᵐ (x : ℝ) ∂μ, ((x : EReal) < t → p x = ℓ) ∧ (t < (x : EReal) → p x = 1)) := by rfl

@[simp, grind =]
theorem isMonotoneUpperForm_iff {μ : Measure ℝ} {p : ℝ → ℝ} :
    IsMonotoneUpperForm μ p ↔ ∃ ℓ ∈ Icc (0 : ℝ) 1, ∃ t : EReal,
      ∀ᵐ (x : ℝ) ∂μ, ((x : EReal) < t → p x = ℓ) ∧ (t < (x : EReal) → p x = 1) := by rfl

/-- Monotone lower two-level form: `p` is `μ`-a.e. `0` below `s` and `u` above `s`. -/
def IsMonotoneLowerForm (μ : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ u ∈ Icc (0 : ℝ) 1, ∃ s : EReal,
    ∀ᵐ (x : ℝ) ∂μ, ((x : EReal) < s → p x = 0) ∧ (s < (x : EReal) → p x = u)

theorem isMonotoneLowerForm_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    IsMonotoneLowerForm μ p = (∃ u ∈ Icc (0 : ℝ) 1, ∃ s : EReal,
      ∀ᵐ (x : ℝ) ∂μ, ((x : EReal) < s → p x = 0) ∧ (s < (x : EReal) → p x = u)) := by rfl

@[simp, grind =]
theorem isMonotoneLowerForm_iff {μ : Measure ℝ} {p : ℝ → ℝ} :
    IsMonotoneLowerForm μ p ↔ ∃ u ∈ Icc (0 : ℝ) 1, ∃ s : EReal,
      ∀ᵐ (x : ℝ) ∂μ, ((x : EReal) < s → p x = 0) ∧ (s < (x : EReal) → p x = u) := by rfl

theorem isMonotoneUpperForm_ae_eq {μ : Measure ℝ} {p q : ℝ → ℝ} (hpq : p =ᵐ[μ] q)
    (hp : IsMonotoneUpperForm μ p) : IsMonotoneUpperForm μ q :=
  let ⟨ℓ, hℓ, t, h⟩ := hp
  ⟨ℓ, hℓ, t, (hpq.and h).mono fun _ ⟨h1, h2⟩ ↦ ⟨fun x ↦ h1 ▸ h2.1 x, fun x ↦ h1 ▸ h2.2 x⟩⟩

theorem isMonotoneLowerForm_ae_eq {μ : Measure ℝ} {p q : ℝ → ℝ} (hpq : p =ᵐ[μ] q)
    (hp : IsMonotoneLowerForm μ p) : IsMonotoneLowerForm μ q :=
  let ⟨u, hu, s, h⟩ := hp
  ⟨u, hu, s, (hpq.and h).mono fun _ ⟨h1, h2⟩ ↦ ⟨fun x ↦ h1 ▸ h2.1 x, fun x ↦ h1 ▸ h2.2 x⟩⟩

theorem isMonotoneUpperForm_const {μ : Measure ℝ} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsMonotoneUpperForm μ (fun _ ↦ c) :=
  ⟨c, hc, ⊤, ae_of_all μ fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd h not_top_lt⟩⟩

theorem isMonotoneLowerForm_const {μ : Measure ℝ} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsMonotoneLowerForm μ (fun _ ↦ c) :=
  ⟨c, hc, ⊥, ae_of_all μ fun _ ↦ ⟨fun h ↦ absurd h not_lt_bot, fun _ ↦ rfl⟩⟩

theorem isMonotoneUpperForm_genRdd (μ : Measure ℝ) (zBar : ℝ) :
    IsMonotoneUpperForm μ (genRdd μ zBar) :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, genRddThreshold μ zBar, ae_of_all μ fun x ↦
    ⟨(genRdd_eq_ite_threshold μ zBar x).2, (genRdd_eq_ite_threshold μ zBar x).1⟩⟩

theorem isMonotoneLowerForm_genRdd (μ : Measure ℝ) (zBar : ℝ) :
    IsMonotoneLowerForm μ (genRdd μ zBar) :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, genRddThreshold μ zBar, ae_of_all μ fun x ↦
    ⟨(genRdd_eq_ite_threshold μ zBar x).2, (genRdd_eq_ite_threshold μ zBar x).1⟩⟩

private lemma ae_witness_of_pos {μ : Measure ℝ} {T : Set ℝ} {P : ℝ → Prop}
    (hT : 0 < μ T) (hae : ∀ᵐ x ∂μ, P x) : ∃ x ∈ T, P x := by
  by_contra! hno; exact hT.ne' (measure_mono_null (fun x hx ↦ hno x hx) (ae_iff.mp hae))

private lemma ae_zero_mul_of_max {μ : Measure ℝ} {f p q : ℝ → ℝ}
    (hf : Integrable f μ) (hp : IsRandomizedTest p) (hq : q ∈ monotoneDesigns)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ (q x - p x) * f x)
    (hmax : ∀ r ∈ monotoneDesigns, ∫ x, r x * f x ∂μ ≤ ∫ x, p x * f x ∂μ) :
    ∀ᵐ x ∂μ, (q x - p x) * f x = 0 := by
  have hqi := integrable_randomized_mul_real (mem_monotoneDesigns_iff.mp hq).isRandomizedTest hf
  have hpi := integrable_randomized_mul_real hp hf
  have hrew : (fun x ↦ (q x - p x) * f x) = fun x ↦ q x * f x - p x * f x :=
    funext fun _ ↦ by ring
  exact (integral_eq_zero_iff_of_nonneg_ae hnn (hrew ▸ hqi.sub hpi)).mp (le_antisymm
    (by rw [hrew, integral_sub hqi hpi]; linarith [hmax q hq]) (integral_nonneg_of_ae hnn))

private lemma gnp_monotone_setup {μ : Measure ℝ} {m : ℕ}
    {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ} (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    (∀ φ ∈ monotoneDesigns, IsRandomizedTest φ) ∧ IsClosed (momentGraph μ monotoneDesigns h g) ∧
      Convex ℝ (momentGraph μ monotoneDesigns h g) :=
  let hF : ∀ φ ∈ monotoneDesigns, IsRandomizedTest φ :=
    fun _ hφ ↦ (mem_monotoneDesigns_iff.mp hφ).isRandomizedTest
  ⟨hF, monotoneDesigns_def ▸ isClosed_momentGraph_isMonotoneRandomizedTest hh hg,
    convex_momentGraph_of_convex hF convex_monotoneDesigns hh hg⟩

private lemma isMonotoneUpperForm_iff_reflect {μ : Measure ℝ} {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) :
    IsMonotoneUpperForm (μ.map Neg.neg) (fun x ↦ 1 - p (-x)) ↔ IsMonotoneLowerForm μ p := by
  have mk {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ) :
      MeasurableSet {x : ℝ | x ∈ S → 1 - p (-x) = c} :=
    (show {x | x ∈ S → 1 - p (-x) = c} = Sᶜ ∪ {x | 1 - p (-x) = c} by
      ext; simp [imp_iff_not_or]) ▸
      hS.compl.union (measurableSet_eq_fun (reflect_measurable hp) measurable_const)
  have hm (ℓ : ℝ) (t : EReal) : MeasurableSet
      {x : ℝ | ((x : EReal) < t → 1 - p (-x) = ℓ) ∧ (t < (x : EReal) → 1 - p (-x) = 1)} :=
    (mk (measurableSet_lt continuous_coe_real_ereal.measurable measurable_const) ℓ).inter
      (mk (measurableSet_lt measurable_const continuous_coe_real_ereal.measurable) 1)
  refine ⟨fun ⟨ℓ, hℓ, t, hae⟩ ↦ ⟨1 - ℓ, ⟨sub_nonneg.mpr hℓ.2, by linarith [hℓ.1]⟩, -t,
    ((ae_map_iff measurable_neg.aemeasurable (hm ℓ t)).mp hae).mono fun y hy ↦ by
      simp only [neg_neg] at hy
      exact ⟨fun h ↦ by linarith [hy.2 (EReal.coe_neg y ▸ neg_neg t ▸
        EReal.neg_lt_neg_iff.mpr h)], fun h ↦ by linarith [hy.1 (EReal.coe_neg y ▸ neg_neg t ▸
        EReal.neg_lt_neg_iff.mpr h)]⟩⟩,
    fun ⟨u, hu, s, hae⟩ ↦ ⟨1 - u, ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩, -s,
      (ae_map_iff measurable_neg.aemeasurable (hm (1 - u) (-s))).mpr (hae.mono fun y hy ↦ by
        simp only [neg_neg]
        exact ⟨fun h ↦ by linarith [hy.2 (EReal.neg_lt_neg_iff.mp (EReal.coe_neg y ▸ h))],
          fun h ↦ by linarith [hy.1 (EReal.neg_lt_neg_iff.mp (EReal.coe_neg y ▸ h))]⟩)⟩⟩

private lemma isMonotoneUpperForm_of_max_quad {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) {p : ℝ → ℝ} (hp : p ∈ monotoneDesigns)
    (hpz : ez μ p = zBar) {k₀ k₁ : ℝ}
    (hmax : ∀ q ∈ monotoneDesigns,
      ∫ x, q x * (x ^ 2 - k₁ * x - k₀) ∂μ ≤ ∫ x, p x * (x ^ 2 - k₁ * x - k₀) ∂μ) :
    IsMonotoneUpperForm μ p := by
  have _ := hμ.isProbabilityMeasure
  have hpM := mem_monotoneDesigns_iff.mp hp; have hpR := hpM.isRandomizedTest
  let f : ℝ → ℝ := fun x ↦ x ^ 2 - k₁ * x - k₀
  have hi_f : Integrable f μ :=
    (hμ.integrable_sq.sub (hμ.integrable_id.const_mul k₁)).sub (integrable_const k₀)
  rcases lt_or_ge (k₁ ^ 2 + 4 * k₀) 0 with hD | hD
  · have hpos (x : ℝ) : 0 < f x := by dsimp [f]; nlinarith [sq_nonneg (x - k₁ / 2)]
    have hae1 : p =ᵐ[μ] (1 : ℝ → ℝ) := (ae_zero_mul_of_max hi_f hpR
      (mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_const ⟨zero_le_one, le_rfl⟩))
      (ae_of_all μ fun x ↦ mul_nonneg (sub_nonneg.mpr (hpR.le_one x)) (hpos x).le) hmax).mono
      fun x hx ↦ (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (hpos x).ne')).symm
    exact absurd (hpz.symm.trans (by rw [ez_ae_eq hae1, ez_one])) hz.2.ne
  let r := (k₁ - Real.sqrt (k₁ ^ 2 + 4 * k₀)) / 2
  let t := (k₁ + Real.sqrt (k₁ ^ 2 + 4 * k₀)) / 2
  have hrt : r ≤ t := by dsimp [r, t]; linarith [Real.sqrt_nonneg (k₁ ^ 2 + 4 * k₀)]
  have hfac (x : ℝ) : f x = (x - r) * (x - t) := by
    rw [show (x - r) * (x - t) = (x - k₁ / 2) ^ 2 - (Real.sqrt (k₁ ^ 2 + 4 * k₀)) ^ 2 / 4 by
      dsimp [r, t]; ring, Real.sq_sqrt hD]; dsimp [f]; ring
  refine ⟨p r, hpR.mem_Icc r, (t : EReal), (ae_zero_mul_of_max hi_f hpR
    (mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_twoLevelDesign (hpR.mem_Icc r)
      ⟨zero_le_one, le_rfl⟩ (hpR.le_one r) (t : EReal))) (ae_of_all μ fun x ↦ by
      rw [hfac x, twoLevelDesign_coe]; split_ifs with hxt
      · rcases le_total x r with h | h
        · exact mul_nonneg (sub_nonneg.mpr (hpM.monotone h)) (by nlinarith [hxt.le])
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hpM.monotone h))
            (by nlinarith [hxt.le])
      · exact mul_nonneg (sub_nonneg.mpr (hpR.le_one x)) (by nlinarith [hrt, not_lt.mp hxt]))
    hmax).mono fun x hx ↦ ?_⟩
  rw [hfac x, twoLevelDesign_coe] at hx; simp only [EReal.coe_lt_coe_iff]
  refine ⟨fun hxt ↦ (eq_or_ne x r).elim (fun h ↦ h ▸ rfl) fun hxr ↦ ?_, fun htx ↦ ?_⟩
  · have hq0 := (mul_eq_zero.mp hx).resolve_right (mul_ne_zero (sub_ne_zero.mpr hxr)
      (sub_ne_zero.mpr hxt.ne))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxt h] at hq0; linarith
  · have hq0 := (mul_eq_zero.mp hx).resolve_right (mul_ne_zero
      (sub_ne_zero.mpr (hrt.trans_lt htx).ne') (sub_ne_zero.mpr htx.ne'))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd htx h.not_gt] at hq0; linarith

private lemma finite_threshold_and_Iio_pos_of_upperForm {μ : Measure ℝ}
    (hμ : IsCenteredFiniteVar μ) {zBar xzBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hxz : xzBar ∈ Ioo (0 : ℝ) (exzMax μ zBar)) {p : ℝ → ℝ}
    (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p) (hup : IsMonotoneUpperForm μ p) :
    ∃ ℓ t : ℝ, 0 < μ (Iio t) ∧ ∀ᵐ x ∂μ, (x < t → p x = ℓ) ∧ (t < x → p x = 1) := by
  have _ := hμ.isProbabilityMeasure
  have hpR := (mem_monotoneDesigns_iff.mp hp.mem).isRandomizedTest
  obtain ⟨ℓ, _, t, hae⟩ := hup
  cases t using EReal.rec with
  | bot =>
    refine absurd (hp.ez_eq.symm.trans ?_) hz.2.ne
    rw [ez_ae_eq (q := (1 : ℝ → ℝ)) (hae.mono fun _ h ↦ h.2 (EReal.bot_lt_coe _)), ez_one]
  | top => exact absurd (hp.exz_eq.symm.trans (by
      rw [exz_ae_eq (hae.mono fun _ h ↦ h.1 (EReal.coe_lt_top _)), exz_const hμ ℓ])) hxz.1.ne'
  | coe r =>
    have hr_pos : 0 < μ (Iio r) := by_contra fun h0 ↦
      (exz_eq_max_of_ge hμ ⟨hz.1.le, hz.2.le⟩ hpR hp.ez_eq r (ae_iff.mpr (by
        rw [show {x : ℝ | ¬r ≤ x} = Iio r by ext; simp]; exact le_antisymm (not_lt.mp h0) bot_le))
        (hae.mono fun _ hx h ↦ hx.2 (EReal.coe_lt_coe_iff.mpr h))).not_gt (hp.exz_eq ▸ hxz.2)
    exact ⟨ℓ, r, hr_pos, hae.mono fun _ hx ↦
      ⟨fun h ↦ hx.1 (EReal.coe_lt_coe_iff.mpr h), fun h ↦ hx.2 (EReal.coe_lt_coe_iff.mpr h)⟩⟩

private lemma max_quad_of_isMonotoneUpperForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) (hxz : xzBar ∈ Ioo (0 : ℝ) (exzMax μ zBar))
    {p : ℝ → ℝ} (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p)
    (hup : IsMonotoneUpperForm μ p) :
    ∃ k₀ k₁ : ℝ, ∀ q ∈ monotoneDesigns,
      ∫ x, q x * (x ^ 2 - k₁ * x - k₀) ∂μ ≤ ∫ x, p x * (x ^ 2 - k₁ * x - k₀) ∂μ := by
  have _ := hμ.isProbabilityMeasure
  obtain ⟨ℓ, t, ht_pos, hae⟩ := finite_threshold_and_Iio_pos_of_upperForm hμ hz hxz hp hup
  have hpR := (mem_monotoneDesigns_iff.mp hp.mem).isRandomizedTest
  let I₁ := ∫ x in Iio t, (t - x) ∂μ; let I₂ := ∫ x in Iio t, (x - t) ^ 2 ∂μ
  have hI₁_pos : 0 < I₁ := integral_Iio_sub_pos hμ ht_pos
  let r₁ := t - I₂ / I₁
  have hr₁_le : r₁ ≤ t := sub_le_self t
    (div_nonneg (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ sq_nonneg _) hI₁_pos.le)
  let f : ℝ → ℝ := fun x ↦ (x - r₁) * (x - t)
  have hi_f : Integrable f μ := ((hμ.integrable_sq.sub (hμ.integrable_id.const_mul (r₁ + t))).add
    (integrable_const (r₁ * t))).congr (ae_of_all μ fun _ ↦ by dsimp [f]; ring)
  have hint_g : ∫ x in Iio t, f x ∂μ = 0 := by
    have hi2 : IntegrableOn (fun x : ℝ ↦ (x - t) ^ 2) (Iio t) μ :=
      (((hμ.integrable_sq.sub (hμ.integrable_id.const_mul (2 * t))).add
        (integrable_const (t ^ 2))).congr (ae_of_all μ fun _ ↦ by dsimp; ring)).integrableOn
    have hi1 : IntegrableOn (fun x : ℝ ↦ (I₂ / I₁) * (t - x)) (Iio t) μ :=
      (((integrable_const t).sub hμ.integrable_id).const_mul _).integrableOn
    rw [show f = fun x ↦ (x - t) ^ 2 - (I₂ / I₁) * (t - x) by ext; dsimp [f, r₁]; ring,
      integral_sub hi2 hi1, integral_const_mul]
    change I₂ - (I₂ / I₁) * I₁ = 0; rw [div_mul_cancel₀ _ hI₁_pos.ne', sub_self]
  refine ⟨-(r₁ * t), r₁ + t, fun q hq ↦ ?_⟩
  have hqM := mem_monotoneDesigns_iff.mp hq; have hqR := hqM.isRandomizedTest
  simp_rw [show ∀ x, x ^ 2 - (r₁ + t) * x - -(r₁ * t) = f x from fun x ↦ by dsimp [f]; ring]
  have hi_p := integrable_randomized_mul_real hpR hi_f
  have hi_q := integrable_randomized_mul_real hqR hi_f
  have hrew : (fun x ↦ (p x - q x) * f x) = fun x ↦ p x * f x - q x * f x :=
    funext fun _ ↦ by ring
  have hi_diff : Integrable (fun x ↦ (p x - q x) * f x) μ := hrew ▸ hi_p.sub hi_q
  have hIci_nn : 0 ≤ ∫ x in (Iio t)ᶜ, (p x - q x) * f x ∂μ :=
    setIntegral_nonneg_ae measurableSet_Iio.compl (hae.mono fun x hx hmem ↦ by
      rcases eq_or_lt_of_le (not_lt.mp hmem) with rfl | hlt; · simp [f]
      · rw [hx.2 hlt]; exact mul_nonneg (sub_nonneg.mpr (hqR.le_one x))
          (by dsimp [f]; nlinarith [hr₁_le, hlt]))
  have hIio_nn : 0 ≤ ∫ x in Iio t, ((p x - q x) * f x - (ℓ - q r₁) * f x) ∂μ :=
    setIntegral_nonneg_ae measurableSet_Iio (hae.mono fun x hx hmem ↦ by
      rw [hx.1 hmem]
      have hdiff : 0 ≤ (q r₁ - q x) * f x := by
        dsimp [f]; rcases lt_trichotomy x r₁ with h1 | rfl | h2
        · exact mul_nonneg (sub_nonneg.mpr (hqM.monotone h1.le)) (by nlinarith [hmem.le])
        · simp
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hqM.monotone h2.le))
            (by nlinarith [hmem.le])
      linarith)
  rw [integral_sub hi_diff.integrableOn (hi_f.const_mul _).integrableOn, integral_const_mul,
    hint_g, mul_zero, sub_zero] at hIio_nn
  have htotal := (integral_add_compl (s := Iio t) measurableSet_Iio hi_diff) ▸
    add_nonneg hIio_nn hIci_nn
  rw [hrew, integral_sub hi_p hi_q] at htotal; linarith

private lemma isMonotoneUpperForm_unique_ordered {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) (hxz : xzBar ∈ Ioo (0 : ℝ) (exzMax μ zBar))
    {p p' : ℝ → ℝ} (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p)
    (hp' : IsFeasibleFor μ monotoneDesigns zBar xzBar p')
    (hup : IsMonotoneUpperForm μ p) (hup' : IsMonotoneUpperForm μ p') : p =ᵐ[μ] p' := by
  have _ := hμ.isProbabilityMeasure
  obtain ⟨ℓ, t, ht_pos, hae⟩ := finite_threshold_and_Iio_pos_of_upperForm hμ hz hxz hp hup
  obtain ⟨ℓ', t', ht'_pos, hae'⟩ := finite_threshold_and_Iio_pos_of_upperForm hμ hz hxz hp' hup'
  wlog hle : t ≤ t' generalizing p p' ℓ ℓ' t t'
  · exact (this hp' hp hup' hup ℓ' t' ht'_pos hae' ℓ t ht_pos hae (not_le.mp hle).le).symm
  have hpM := mem_monotoneDesigns_iff.mp hp.mem; have hpR := hpM.isRandomizedTest
  have hp'R := (mem_monotoneDesigns_iff.mp hp'.mem).isRandomizedTest
  have hint_sub : ∫ x, (p x - p' x) ∂μ = 0 := by
    rw [integral_sub (hpR.integrable μ) (hp'R.integrable μ)]
    have h1 := hp.ez_eq; have h2 := hp'.ez_eq; rw [ez_def] at h1 h2; linarith
  obtain ⟨hi_diff, hint_val⟩ := integral_sub_mul_diff hμ hpR hp'R t hint_sub
  have hint_prod : ∫ x, (x - t) * (p x - p' x) ∂μ = 0 := by
    rw [hint_val, hp.exz_eq, hp'.exz_eq, sub_self, zero_div]
  have hI₁_pos := integral_Iio_sub_pos hμ ht_pos
  have hIio_eq (h : ∀ᵐ x ∂μ, x ∈ Iio t → p' x = ℓ') :
      ∫ x in Iio t, (x - t) * (p x - p' x) ∂μ = (ℓ' - ℓ) * ∫ x in Iio t, (t - x) ∂μ := by
    rw [← integral_const_mul]; refine setIntegral_congr_ae measurableSet_Iio ?_
    filter_upwards [hae, h] with x hx₁ hx₂ hmem; rw [hx₁.1 hmem, hx₂ hmem]; ring
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hcompl : ∫ x in (Iio t)ᶜ, (x - t) * (p x - p' x) ∂μ = 0 :=
      setIntegral_eq_zero_of_ae_eq_zero ((hae.and hae').mono fun x ⟨hx₁, hx₂⟩ hmem ↦
        (eq_or_lt_of_le (not_lt.mp hmem)).elim (fun h ↦ by simp [h]) fun hxgt ↦ by
          rw [hx₁.2 hxgt, hx₂.2 hxgt, sub_self, mul_zero])
    have hsplit := (integral_add_compl (s := Iio t) measurableSet_Iio hi_diff).symm
    rw [hint_prod, hcompl, add_zero, hIio_eq (hae'.mono fun _ h m ↦ h.1 m)] at hsplit
    have hℓ_eq : ℓ = ℓ' := (mul_eq_zero.mp hsplit.symm).elim (fun _ ↦ by linarith)
      (fun h0 ↦ absurd h0 hI₁_pos.ne')
    exact ae_eq_of_ae_ne_eq_of_integral_sub_eq_zero (hpR.integrable μ) (hp'R.integrable μ)
      hint_sub t ((hae.and hae').mono fun _ ⟨hx₁, hx₂⟩ hne ↦ (lt_or_gt_of_ne hne).elim
        (fun h1 ↦ by rw [hx₁.1 h1, hx₂.1 h1, hℓ_eq]) fun h1 ↦ by rw [hx₁.2 h1, hx₂.2 h1])
  · by_cases hℓ_le : ℓ' ≤ ℓ
    · have hle_ae : ∀ᵐ x ∂μ, 0 ≤ p x - p' x := by
        filter_upwards [hae, hae'] with x hx₁ hx₂
        rcases lt_trichotomy x t with hxlt | rfl | hxgt
        · rw [hx₁.1 hxlt, hx₂.1 (hxlt.trans hlt)]; linarith
        · obtain ⟨x₀, hx₀_lt, hx₀⟩ := ae_witness_of_pos ht_pos hae
          rw [hx₂.1 hlt]; linarith [hx₀.1 (mem_Iio.mp hx₀_lt), hpM.monotone (mem_Iio.mp hx₀_lt).le]
        · rw [hx₁.2 hxgt]; exact sub_nonneg.mpr (hp'R.le_one x)
      exact ((integral_eq_zero_iff_of_nonneg_ae hle_ae
        ((hpR.integrable μ).sub (hp'R.integrable μ))).mp hint_sub).mono
        fun _ hx ↦ by dsimp only [Pi.zero_apply] at hx; linarith
    · have hcompl_nn : 0 ≤ ∫ x in (Iio t)ᶜ, (x - t) * (p x - p' x) ∂μ :=
        setIntegral_nonneg_ae measurableSet_Iio.compl (hae.mono fun x hx₁ hmem ↦
          (eq_or_lt_of_le (not_lt.mp hmem)).elim (fun h ↦ by simp [h]) fun hxgt ↦ by
            rw [hx₁.2 hxgt]; exact mul_nonneg (sub_nonneg.mpr hxgt.le)
              (sub_nonneg.mpr (hp'R.le_one x)))
      exact absurd hint_prod (by
        rw [← integral_add_compl (s := Iio t) measurableSet_Iio hi_diff,
          hIio_eq (hae'.mono fun _ h m ↦ h.1 (m.trans hlt))]
        exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (not_le.mp hℓ_le)) hI₁_pos)
          hcompl_nn).ne')

/-- Appendix C uniqueness: any two feasible monotone designs satisfying
`IsMonotoneUpperForm μ` agree `μ`-a.e. -/
theorem isMonotoneUpperForm_unique_ae {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p p' : ℝ → ℝ} (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p)
    (hp' : IsFeasibleFor μ monotoneDesigns zBar xzBar p')
    (hup : IsMonotoneUpperForm μ p) (hup' : IsMonotoneUpperForm μ p') : p =ᵐ[μ] p' := by
  rw [mem_feasibleInputSpace_iff] at hq
  rcases eq_or_lt_of_le hq.2.2.1 with h0 | hpos
  · exact (monotone_feasible_zero_eq_const hμ hp.mem hp.ez_eq (hp.exz_eq.trans h0.symm)).trans
      (monotone_feasible_zero_eq_const hμ hp'.mem hp'.ez_eq (hp'.exz_eq.trans h0.symm)).symm
  rcases eq_or_lt_of_le hq.2.2.2 with hmax | hlt
  · exact ((exz_le_exzMax hμ ⟨hq.1.le, hq.2.1.le⟩ (monotoneDesigns_subset_allDesigns hp.mem)
        hp.ez_eq).2.mp (hp.exz_eq.trans hmax)).trans
      ((exz_le_exzMax hμ ⟨hq.1.le, hq.2.1.le⟩ (monotoneDesigns_subset_allDesigns hp'.mem)
        hp'.ez_eq).2.mp (hp'.exz_eq.trans hmax)).symm
  exact isMonotoneUpperForm_unique_ordered hμ ⟨hq.1, hq.2.1⟩ ⟨hpos, hlt⟩ hp hp' hup hup'

/-- Equivalence between maximizing the quadratic multiplier functional over `monotoneDesigns` and
satisfying `IsMonotoneUpperForm μ` on the interior of `feasibleInputSpace μ`. -/
theorem isMaxOn_quad_monotone_iff_isMonotoneUpperForm {μ : Measure ℝ}
    (hμ : IsCenteredFiniteVar μ) {zBar xzBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1)
    (hxz : xzBar ∈ Ioo (0 : ℝ) (exzMax μ zBar)) {p : ℝ → ℝ}
    (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p) :
    (∃ k₀ k₁ : ℝ, ∀ q ∈ monotoneDesigns,
      ∫ x, q x * (x ^ 2 - k₁ * x - k₀) ∂μ ≤ ∫ x, p x * (x ^ 2 - k₁ * x - k₀) ∂μ) ↔
      IsMonotoneUpperForm μ p :=
  ⟨fun ⟨_, _, hmax⟩ ↦ isMonotoneUpperForm_of_max_quad hμ hz hp.mem hp.ez_eq hmax,
    max_quad_of_isMonotoneUpperForm hμ hz hxz hp⟩

private lemma two_moments_gnp_setup {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    let h : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, id]
    (∀ i, Integrable (h i) μ) ∧ (∀ φ ∈ monotoneDesigns, IsRandomizedTest φ) ∧
      IsClosed (momentGraph μ monotoneDesigns h fun x ↦ x ^ 2) ∧
      Convex ℝ (momentGraph μ monotoneDesigns h fun x ↦ x ^ 2) ∧
      (∀ q zBar xzBar, momentVec μ h q = phi1Homeo μ (zBar, xzBar) ↔
        ez μ q = zBar ∧ exz μ q = xzBar) := by
  have _ := hμ.isProbabilityMeasure
  have hh : ∀ j : Fin 2, Integrable ((![fun _ : ℝ ↦ (1 : ℝ), id] : Fin 2 → ℝ → ℝ) j) μ :=
    fun j ↦ by fin_cases j <;> [exact integrable_const 1; exact hμ.integrable_id]
  obtain ⟨hF, hclosed, hconv⟩ := gnp_monotone_setup hh hμ.integrable_sq
  refine ⟨hh, hF, hclosed, hconv, fun q zBar xzBar ↦ ?_⟩
  change momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x] q = phi1Homeo μ (zBar, xzBar) ↔ _
  rw [← phi1Homeo_moments]; exact (phi1Homeo μ).injective.eq_iff.trans Prod.ext_iff

/-- **Proposition 2 (existence for `pMaxMon`)**: for every `(zBar, xzBar) ∈ feasibleInputSpace μ`,
there exists a feasible monotone design of upper two-level form maximizing `ex2z μ`. -/
theorem exists_pMaxMon {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    ∃ p : ℝ → ℝ, IsFeasibleFor μ monotoneDesigns zBar xzBar p ∧ IsMonotoneUpperForm μ p ∧
      ∀ q, IsFeasibleFor μ monotoneDesigns zBar xzBar q → ex2z μ q ≤ ex2z μ p := by
  have _ := hμ.isProbabilityMeasure
  rw [mem_feasibleInputSpace_iff] at hq; rcases hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  rcases eq_or_lt_of_le hxz0 with h0 | hxz_pos
  · have hc : (1 + zBar) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact ⟨fun _ ↦ (1 + zBar) / 2, isFeasibleFor_iff.mpr ⟨mem_monotoneDesigns_iff.mpr
      (isMonotoneRandomizedTest_const hc), by rw [ez_const]; ring,
      by rw [exz_const hμ]; exact h0⟩, isMonotoneUpperForm_const hc, fun q hqf ↦ (ex2z_ae_eq
        (monotone_feasible_zero_eq_const hμ hqf.mem hqf.ez_eq (hqf.exz_eq.trans h0.symm))).le⟩
  rcases eq_or_lt_of_le hxz_max with hmax | hxz_lt
  · exact ⟨genRdd μ zBar, isFeasibleFor_iff.mpr ⟨mem_monotoneDesigns_iff.mpr
      (isMonotoneRandomizedTest_genRdd μ zBar), ez_genRdd μ ⟨hz1.le, hz2.le⟩,
      by rw [← exzMax_def]; exact hmax.symm⟩, isMonotoneUpperForm_genRdd μ zBar, fun q hqf ↦
      (ex2z_ae_eq ((exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩ (monotoneDesigns_subset_allDesigns hqf.mem)
        hqf.ez_eq).2.mp (hqf.exz_eq.trans hmax))).le⟩
  obtain ⟨hh, hF, hclosed, hconv, hmom⟩ := two_moments_gnp_setup hμ
  obtain ⟨pStar, hpStar_mem, k, hpStar_c, hpStar_max⟩ := generalizedNeymanPearson_exists hF hh
    hμ.integrable_sq hclosed hconv
    (phi1_mem_interior_momentImage_monotone hμ ⟨hz1, hz2⟩ ⟨hxz_pos, hxz_lt⟩)
  have hpStar_mom := (hmom pStar zBar xzBar).mp hpStar_c
  refine ⟨pStar, isFeasibleFor_iff.mpr ⟨hpStar_mem, hpStar_mom.1, hpStar_mom.2⟩,
    isMonotoneUpperForm_of_max_quad hμ ⟨hz1, hz2⟩ hpStar_mem hpStar_mom.1 (k₀ := k 0)
      (k₁ := k 1) (fun q hq ↦ by
        simp_rw [show ∀ x, x ^ 2 - k 1 * x - k 0 = x ^ 2 - ∑ i : Fin 2, k i *
          (![fun _ ↦ (1 : ℝ), id] : Fin 2 → ℝ → ℝ) i x from fun _ ↦
          by rw [Fin.sum_univ_two]; dsimp; ring]
        exact hpStar_max q hq), fun q hqf ↦ ?_⟩
  have hle := generalizedNeymanPearson_sufficiency hF hh hμ.integrable_sq hpStar_mem hpStar_c
    k hpStar_max q hqf.mem ((hmom q zBar xzBar).mpr ⟨hqf.ez_eq, hqf.exz_eq⟩)
  simp_rw [mul_comm _ (_ ^ 2)] at hle; rw [ex2z_def, ex2z_def]; linarith

/-- Upper optimal monotone design `pMaxMon μ zBar xzBar`. -/
noncomputable def pMaxMon (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ → ℝ :=
  @dite _ (IsCenteredFiniteVar μ ∧ (zBar, xzBar) ∈ feasibleInputSpace μ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose (exists_pMaxMon h.1 h.2)) (fun _ ↦ 0)

theorem pMaxMon_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    pMaxMon μ zBar xzBar = @dite _ (IsCenteredFiniteVar μ ∧ (zBar, xzBar) ∈ feasibleInputSpace μ)
      (Classical.propDecidable _) (fun h ↦ Classical.choose (exists_pMaxMon h.1 h.2))
      (fun _ ↦ 0) := by rfl

private lemma pMaxMon_spec {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsFeasibleFor μ monotoneDesigns zBar xzBar (pMaxMon μ zBar xzBar) ∧
      IsMonotoneUpperForm μ (pMaxMon μ zBar xzBar) ∧
      ∀ q, IsFeasibleFor μ monotoneDesigns zBar xzBar q →
        ex2z μ q ≤ ex2z μ (pMaxMon μ zBar xzBar) := by
  rw [pMaxMon_def]; split_ifs with h'
  exacts [Classical.choose_spec (exists_pMaxMon h'.1 h'.2), absurd ⟨hμ, hq⟩ h']

theorem pMaxMon_isFeasibleFor {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsFeasibleFor μ monotoneDesigns zBar xzBar (pMaxMon μ zBar xzBar) := (pMaxMon_spec hμ hq).1

theorem pMaxMon_isMonotoneUpperForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsMonotoneUpperForm μ (pMaxMon μ zBar xzBar) := (pMaxMon_spec hμ hq).2.1

theorem pMaxMon_le {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) {q : ℝ → ℝ}
    (hq_feas : IsFeasibleFor μ monotoneDesigns zBar xzBar q) :
    ex2z μ q ≤ ex2z μ (pMaxMon μ zBar xzBar) := (pMaxMon_spec hμ hq).2.2 q hq_feas

theorem pMaxMon_unique_ae {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p)
    (hup : IsMonotoneUpperForm μ p) : p =ᵐ[μ] pMaxMon μ zBar xzBar :=
  isMonotoneUpperForm_unique_ae hμ hq hp (pMaxMon_isFeasibleFor hμ hq) hup
    (pMaxMon_isMonotoneUpperForm hμ hq)

theorem pMaxMon_ae_eq_const_of_xz_zero {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) : pMaxMon μ zBar 0 =ᵐ[μ] fun _ ↦ (1 + zBar) / 2 :=
  have hf := pMaxMon_isFeasibleFor hμ (mem_feasibleInputSpace_iff.mpr
    ⟨hz.1, hz.2, le_rfl, (exzMin_lt_zero_lt_exzMax hμ hz).2.le⟩)
  monotone_feasible_zero_eq_const hμ hf.mem hf.ez_eq hf.exz_eq

theorem pMaxMon_ae_eq_genRdd_of_xz_eq_max {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    pMaxMon μ zBar (exzMax μ zBar) =ᵐ[μ] genRdd μ zBar :=
  have hf := pMaxMon_isFeasibleFor hμ (mem_feasibleInputSpace_iff.mpr
    ⟨hz.1, hz.2, (exzMin_lt_zero_lt_exzMax hμ hz).2.le, le_rfl⟩)
  (exz_le_exzMax hμ ⟨hz.1.le, hz.2.le⟩ (monotoneDesigns_subset_allDesigns hf.mem) hf.ez_eq).2.mp
    hf.exz_eq

/-- Characterization of `pMaxMon` optimality: a feasible monotone design maximizes `ex2z μ` over
feasible monotone designs if and only if it satisfies `IsMonotoneUpperForm μ`. -/
theorem isMax_ex2z_monotoneDesigns_iff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p) :
    (∀ q, IsFeasibleFor μ monotoneDesigns zBar xzBar q → ex2z μ q ≤ ex2z μ p) ↔
      IsMonotoneUpperForm μ p := by
  have _ := hμ.isProbabilityMeasure; have hq' := hq; rw [mem_feasibleInputSpace_iff] at hq
  rcases hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  refine ⟨fun hmax ↦ ?_, fun hup q hqf ↦
    by rw [ex2z_ae_eq (pMaxMon_unique_ae hμ hq' hp hup)]; exact pMaxMon_le hμ hq' hqf⟩
  rcases eq_or_lt_of_le hxz0 with h0 | hpos
  · exact isMonotoneUpperForm_ae_eq (monotone_feasible_zero_eq_const hμ hp.mem hp.ez_eq
      (hp.exz_eq.trans h0.symm)).symm (isMonotoneUpperForm_const ⟨by linarith, by linarith⟩)
  rcases eq_or_lt_of_le hxz_max with htop | hlt
  · exact isMonotoneUpperForm_ae_eq ((exz_le_exzMax hμ ⟨hz1.le, hz2.le⟩
      (monotoneDesigns_subset_allDesigns hp.mem) hp.ez_eq).2.mp (hp.exz_eq.trans htop)).symm
      (isMonotoneUpperForm_genRdd μ zBar)
  obtain ⟨hh, hF, _, hconv, hmom⟩ := two_moments_gnp_setup hμ
  obtain ⟨k, hk⟩ := (isMaxOn_momentObjective_iff_exists_multipliers hF hh hμ.integrable_sq
    hconv (phi1_mem_interior_momentImage_monotone hμ ⟨hz1, hz2⟩ ⟨hpos, hlt⟩) hp.mem
    ((hmom p zBar xzBar).mpr ⟨hp.ez_eq, hp.exz_eq⟩)).mp fun q hqm hqc ↦ by
      have hqm_eq := (hmom q zBar xzBar).mp hqc
      have hle := hmax q (isFeasibleFor_iff.mpr ⟨hqm, hqm_eq.1, hqm_eq.2⟩)
      simp_rw [mul_comm _ (_ ^ 2)]; rw [ex2z_def, ex2z_def] at hle; linarith
  exact (isMaxOn_quad_monotone_iff_isMonotoneUpperForm hμ ⟨hz1, hz2⟩ ⟨hpos, hlt⟩ hp).mp
    ⟨k 0, k 1, fun q hq ↦ by
      simp_rw [show ∀ x, x ^ 2 - k 1 * x - k 0 = x ^ 2 - ∑ i : Fin 2, k i *
        (![fun _ ↦ (1 : ℝ), id] : Fin 2 → ℝ → ℝ) i x from fun _ ↦
        by rw [Fin.sum_univ_two]; dsimp; ring]
      exact hk q hq⟩

/-- Lower optimal monotone design `pMinMon μ zBar xzBar`, via reflection symmetry. -/
noncomputable def pMinMon (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ → ℝ :=
  fun x ↦ 1 - pMaxMon (μ.map Neg.neg) (-zBar) xzBar (-x)

theorem pMinMon_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    pMinMon μ zBar xzBar = fun x ↦ 1 - pMaxMon (μ.map Neg.neg) (-zBar) xzBar (-x) := by rfl

@[simp, grind =]
theorem pMinMon_apply (μ : Measure ℝ) (zBar xzBar x : ℝ) :
    pMinMon μ zBar xzBar x = 1 - pMaxMon (μ.map Neg.neg) (-zBar) xzBar (-x) := by rfl

private lemma feasible_map_neg_iff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {zBar xzBar : ℝ} :
    (zBar, xzBar) ∈ feasibleInputSpace μ ↔
      (-zBar, xzBar) ∈ feasibleInputSpace (μ.map Neg.neg) := by
  rw [mem_feasibleInputSpace_iff, mem_feasibleInputSpace_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    [rw [exzMax_map_neg hμ ⟨h1.le, h2.le⟩];
      rw [exzMax_map_neg hμ ⟨by linarith, by linarith⟩] at h4] <;>
    exact ⟨by linarith, by linarith, h3, h4⟩

private lemma reflect_isFeasibleFor {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} {q : ℝ → ℝ} (hq : IsFeasibleFor μ monotoneDesigns zBar xzBar q) :
    IsFeasibleFor (μ.map Neg.neg) monotoneDesigns (-zBar) xzBar (fun x ↦ 1 - q (-x)) :=
  let hm := moments_reflect_map_neg hμ (mem_monotoneDesigns_iff.mp hq.mem).isRandomizedTest
  isFeasibleFor_iff.mpr ⟨reflect_mem_monotoneDesigns hq.mem,
    hm.1.trans (congrArg Neg.neg hq.ez_eq), hm.2.1.trans hq.exz_eq⟩

private lemma ex2z_reflect {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {q : ℝ → ℝ}
    (hq : q ∈ monotoneDesigns) :
    ex2z (μ.map Neg.neg) (fun x ↦ 1 - q (-x)) = -ex2z μ q :=
  (moments_reflect_map_neg hμ (mem_monotoneDesigns_iff.mp hq).isRandomizedTest).2.2

private lemma reflect_pMinMon (μ : Measure ℝ) (zBar xzBar : ℝ) :
    (fun x ↦ 1 - pMinMon μ zBar xzBar (-x)) = pMaxMon (μ.map Neg.neg) (-zBar) xzBar := by
  ext x; simp [pMinMon_apply]

theorem pMinMon_isFeasibleFor {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsFeasibleFor μ monotoneDesigns zBar xzBar (pMinMon μ zBar xzBar) := by
  have hμN := isCenteredFiniteVar_map_neg hμ
  have hf := reflect_isFeasibleFor hμN
    (pMaxMon_isFeasibleFor hμN ((feasible_map_neg_iff hμ).mp hq))
  rw [map_neg_map_neg, neg_neg] at hf; exact hf

theorem pMinMon_isMonotoneLowerForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IsMonotoneLowerForm μ (pMinMon μ zBar xzBar) :=
  (isMonotoneUpperForm_iff_reflect (mem_monotoneDesigns_iff.mp
    (pMinMon_isFeasibleFor hμ hq).mem).isRandomizedTest).mp (reflect_pMinMon μ zBar xzBar ▸
      pMaxMon_isMonotoneUpperForm (isCenteredFiniteVar_map_neg hμ)
        ((feasible_map_neg_iff hμ).mp hq))

theorem pMinMon_le {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {q : ℝ → ℝ} (hq_feas : IsFeasibleFor μ monotoneDesigns zBar xzBar q) :
    ex2z μ (pMinMon μ zBar xzBar) ≤ ex2z μ q := by
  have hm := pMaxMon_le (isCenteredFiniteVar_map_neg hμ) ((feasible_map_neg_iff hμ).mp hq)
    (reflect_isFeasibleFor hμ hq_feas)
  have h1 := ex2z_reflect hμ (pMinMon_isFeasibleFor hμ hq).mem
  rw [reflect_pMinMon] at h1; linarith [ex2z_reflect hμ hq_feas.mem]

theorem isMonotoneLowerForm_unique_ae {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p p' : ℝ → ℝ} (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p)
    (hp' : IsFeasibleFor μ monotoneDesigns zBar xzBar p')
    (hlo : IsMonotoneLowerForm μ p) (hlo' : IsMonotoneLowerForm μ p') : p =ᵐ[μ] p' := by
  have hpR := (mem_monotoneDesigns_iff.mp hp.mem).isRandomizedTest
  have hp'R := (mem_monotoneDesigns_iff.mp hp'.mem).isRandomizedTest
  have haeF := isMonotoneUpperForm_unique_ae (isCenteredFiniteVar_map_neg hμ)
    ((feasible_map_neg_iff hμ).mp hq) (reflect_isFeasibleFor hμ hp)
    (reflect_isFeasibleFor hμ hp') ((isMonotoneUpperForm_iff_reflect hpR).mpr hlo)
    ((isMonotoneUpperForm_iff_reflect hp'R).mpr hlo')
  rw [Filter.EventuallyEq, ae_map_iff measurable_neg.aemeasurable
    (measurableSet_eq_fun (reflect_measurable hpR) (reflect_measurable hp'R))] at haeF
  exact haeF.mono fun _ hx ↦ by simp only [neg_neg] at hx; linarith

theorem pMinMon_unique_ae {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p)
    (hlo : IsMonotoneLowerForm μ p) : p =ᵐ[μ] pMinMon μ zBar xzBar :=
  isMonotoneLowerForm_unique_ae hμ hq hp (pMinMon_isFeasibleFor hμ hq) hlo
    (pMinMon_isMonotoneLowerForm hμ hq)

theorem pMinMon_ae_eq_const_of_xz_zero {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) : pMinMon μ zBar 0 =ᵐ[μ] fun _ ↦ (1 + zBar) / 2 :=
  have hf := pMinMon_isFeasibleFor hμ (mem_feasibleInputSpace_iff.mpr
    ⟨hz.1, hz.2, le_rfl, (exzMin_lt_zero_lt_exzMax hμ hz).2.le⟩)
  monotone_feasible_zero_eq_const hμ hf.mem hf.ez_eq hf.exz_eq

theorem pMinMon_ae_eq_genRdd_of_xz_eq_max {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    pMinMon μ zBar (exzMax μ zBar) =ᵐ[μ] genRdd μ zBar :=
  have hf := pMinMon_isFeasibleFor hμ (mem_feasibleInputSpace_iff.mpr
    ⟨hz.1, hz.2, (exzMin_lt_zero_lt_exzMax hμ hz).2.le, le_rfl⟩)
  (exz_le_exzMax hμ ⟨hz.1.le, hz.2.le⟩ (monotoneDesigns_subset_allDesigns hf.mem) hf.ez_eq).2.mp
    hf.exz_eq

theorem isMin_ex2z_monotoneDesigns_iff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {p : ℝ → ℝ} (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p) :
    (∀ q, IsFeasibleFor μ monotoneDesigns zBar xzBar q → ex2z μ p ≤ ex2z μ q) ↔
      IsMonotoneLowerForm μ p := by
  refine ⟨fun hmin ↦ ?_, fun hlo q hqf ↦
    by rw [ex2z_ae_eq (pMinMon_unique_ae hμ hq hp hlo)]; exact pMinMon_le hμ hq hqf⟩
  have hμN := isCenteredFiniteVar_map_neg hμ
  have hpR := (mem_monotoneDesigns_iff.mp hp.mem).isRandomizedTest
  refine (isMonotoneUpperForm_iff_reflect hpR).mp ((isMax_ex2z_monotoneDesigns_iff hμN
    ((feasible_map_neg_iff hμ).mp hq) (reflect_isFeasibleFor hμ hp)).mp fun r hr ↦ ?_)
  have hrF := reflect_isFeasibleFor hμN hr; rw [map_neg_map_neg, neg_neg] at hrF
  have h1 := ex2z_reflect hμN hr.mem; rw [map_neg_map_neg] at h1
  linarith [hmin _ hrF, h1, ex2z_reflect hμ hp.mem]

/-- Maximum attainable `ex2z μ p` among feasible monotone designs. -/
noncomputable def IMonMax (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ := ex2z μ (pMaxMon μ zBar xzBar)

/-- Minimum attainable `ex2z μ p` among feasible monotone designs. -/
noncomputable def IMonMin (μ : Measure ℝ) (zBar xzBar : ℝ) : ℝ := ex2z μ (pMinMon μ zBar xzBar)

theorem IMonMax_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    IMonMax μ zBar xzBar = ex2z μ (pMaxMon μ zBar xzBar) := by rfl

theorem IMonMin_def (μ : Measure ℝ) (zBar xzBar : ℝ) :
    IMonMin μ zBar xzBar = ex2z μ (pMinMon μ zBar xzBar) := by rfl

theorem IMonMin_le_IMonMax {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    IMonMin μ zBar xzBar ≤ IMonMax μ zBar xzBar := by
  rw [IMonMin_def, IMonMax_def]; exact pMinMon_le hμ hq (pMaxMon_isFeasibleFor hμ hq)

/-- Exact closed interval characterization of `attainableX2Z μ monotoneDesigns zBar xzBar`. -/
theorem attainableX2Z_monotoneDesigns_eq_Icc {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    attainableX2Z μ monotoneDesigns zBar xzBar =
      Icc (IMonMin μ zBar xzBar) (IMonMax μ zBar xzBar) :=
  Subset.antisymm (fun _ hγ ↦ let ⟨_, hf, h⟩ := mem_attainableX2Z_iff.mp hγ
    h ▸ ⟨pMinMon_le hμ hq hf, pMaxMon_le hμ hq hf⟩)
    (fun _ hγ ↦ mem_attainableX2Z_iff.mpr (lemma_convex_combinations hμ
      monotoneDesigns_subset_allDesigns convex_monotoneDesigns
      (pMinMon_isFeasibleFor hμ hq) (pMaxMon_isFeasibleFor hμ hq) hγ.1 hγ.2))

end MonotoneUpperLowerForms

end Papers.arxiv_2202_12511
